use crate::{
    HasSettings,
    action::{BorrowPcgAction, OwnedPcgAction},
    borrow_checker::r#impl::get_reserve_location,
    borrow_pcg::{
        borrow_pcg_edge::{BorrowPcgEdge, BorrowPcgEdgeLike},
        borrow_pcg_expansion::{BorrowPcgExpansion, PlaceExpansion},
        edge::{
            borrow_flow::{BorrowFlowEdge, BorrowFlowEdgeKind, private::FutureEdgeKind},
            deref::DerefEdge,
            kind::BorrowPcgEdgeKind,
            rawptr_deref::RawPtrDerefEdge,
        },
        edge_data::{LabelEdgeLifetimeProjections, LabelNodePredicate},
        graph::BorrowsGraph,
        region_projection::{LifetimeProjection, LocalLifetimeProjection},
        validity_conditions::ValidityConditions,
        visitor::GeneralizedLifetime,
    },
    error::PcgError,
    owned_pcg::{ExpandedPlace, RepackGuide, RepackOp},
    pcg::{
        CapabilityKind, PcgNodeLike,
        obtain::{
            ActionApplier, HasSnapshotLocation, LabelForLifetimeProjection, ObtainType,
            RenderDebugGraph,
        },
        place_capabilities::BlockType,
    },
    rustc_interface::middle::mir,
    utils::{
        CompilerCtxt, HasBorrowCheckerCtxt, HasCompilerCtxt, OwnedPlace, Place, ProjectionKind,
        ShallowExpansion, SnapshotLocation, display::DisplayWithCompilerCtxt,
        maybe_old::MaybeLabelledPlace,
    },
};

pub(crate) trait PlaceExpander<'a, 'tcx: 'a>:
    HasSnapshotLocation + ActionApplier<'tcx> + RenderDebugGraph
{
    fn contains_owned_expansion_to(&self, target: Place<'tcx>) -> bool;

    fn update_capabilities_for_borrow_expansion(
        &mut self,
        expansion: &BorrowPcgExpansion<'tcx>,
        block_type: BlockType,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> bool;

    fn update_capabilities_for_deref(
        &mut self,
        ref_place: Place<'tcx>,
        capability: CapabilityKind,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> bool;

    /// Gives `ref_place`, a mutable reference whose dereference is already
    /// expanded, the capability that an exclusive dereference leaves it, if
    /// it has no capability (a reference that kept a capability, e.g. for a
    /// two-phase reservation, keeps it).
    fn update_capabilities_for_exclusive_deref_of_expanded(
        &mut self,
        ref_place: Place<'tcx>,
    ) -> Result<(), PcgError>;

    #[tracing::instrument(skip(self, obtain_type, ctxt))]
    fn expand_to(
        &mut self,
        place: Place<'tcx>,
        obtain_type: ObtainType,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx> + HasSettings<'a>,
    ) -> Result<(), PcgError> {
        // Obtains at a loop head stand for the whole loop body, which may also
        // change projections through borrows held in other locals.
        let changed = if matches!(obtain_type, ObtainType::LoopInvariant { .. }) {
            None
        } else {
            lifetimes_changed_through(place, ctxt)
        };
        let changed = changed.as_deref();
        for (base, _) in place.iter_projections() {
            let base: Place = base.into();
            let base = base.with_inherent_region(ctxt);
            let expansion = base.expand_one_level(place, ctxt)?;
            if self.expand_place_one_level(base, &expansion, None, obtain_type, ctxt)? {
                tracing::debug!(
                    "expand region projections for {} one level",
                    base.display_string(ctxt.ctxt())
                );
                self.expand_lifetime_projections_one_level(
                    base,
                    &expansion,
                    changed,
                    obtain_type,
                    ctxt,
                )?;
            } else {
                self.snapshot_unlabelled_expanded_lifetime_projections(
                    base,
                    changed,
                    obtain_type,
                    ctxt,
                )?;
            }
        }
        Ok(())
    }

    /// `base` is already expanded. Snapshots each of its projections that this
    /// obtain may change and that is still the unlabelled base of its
    /// expansion (an earlier obtain that could not change it left it
    /// unlabelled). The snapshot's future is made of the expansion's parts.
    fn snapshot_unlabelled_expanded_lifetime_projections(
        &mut self,
        base: Place<'tcx>,
        changed: Option<&[GeneralizedLifetime<'tcx>]>,
        obtain_type: ObtainType,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> Result<(), PcgError> {
        let mut to_snapshot = base
            .lifetime_projections(ctxt)
            .into_iter()
            .filter(|rp| {
                obtain_type.should_label_rp(rp.base, ctxt)
                    && may_change(rp.region(ctxt.ctxt()), changed)
            })
            .map(|rp| (rp, vec![]))
            .collect::<Vec<_>>();
        if to_snapshot.is_empty() {
            return Ok(());
        }
        let graph = self.borrows_graph();
        for edge in graph.edges() {
            if let BorrowPcgEdgeKind::BorrowPcgExpansion(BorrowPcgExpansion::LifetimeProjection(
                expansion,
            )) = edge.kind
            {
                for (rp, parts) in &mut to_snapshot {
                    if expansion.base == (*rp).into() {
                        // The expansion may hold earlier versions of the parts
                        // (e.g. one labelled by a write). The snapshot's
                        // future is made of each part's placeholder if the
                        // graph has one, and otherwise of its current version.
                        parts.extend(expansion.expansion().iter().map(|node| {
                            let current = node
                                .with_base(MaybeLabelledPlace::Current(node.base.place()))
                                .with_label(None, ctxt);
                            let future = current.with_placeholder_label(ctxt);
                            if graph.contains(future, ctxt) {
                                future
                            } else {
                                current
                            }
                            .to_pcg_node(ctxt.bc_ctxt())
                            .expect_lifetime_projection()
                        }));
                    }
                }
            }
        }
        to_snapshot.retain(|(_, parts)| !parts.is_empty());
        // Snapshotting a projection of `*base` acts like an exclusive
        // dereference of `base`: when the snapshot's future expires, `base` gets
        // its capability back, so it needs the capability such a dereference
        // leaves it.
        if base.is_mut_ref(ctxt) && !to_snapshot.is_empty() {
            self.update_capabilities_for_exclusive_deref_of_expanded(base)?;
        }
        for (rp, parts) in to_snapshot {
            self.snapshot_expanded_lifetime_projection(
                base,
                rp,
                self.prev_snapshot_location(),
                &parts,
                ctxt,
            )?;
        }
        Ok(())
    }

    /// `rp` is a lifetime projection of a place that is expanded on the way to
    /// the place being obtained, and `changed` are the lifetimes that the
    /// obtained capability may change (see [`lifetimes_changed_through`];
    /// `None` for all of them). If `obtain_type` labels `rp` at all, `rp` gets
    /// a new label only if the obtain may change it, or if the graph holds its
    /// placeholder: then `rp` has no current version, and expanding it
    /// unlabelled would bring one back.
    fn label_for_rp(
        &self,
        rp: LifetimeProjection<'tcx, Place<'tcx>>,
        changed: Option<&[GeneralizedLifetime<'tcx>]>,
        obtain_type: ObtainType,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> LabelForLifetimeProjection {
        use LabelForLifetimeProjection::{
            ExistingLabelOfTwoPhaseReservation, NewLabelAtCurrentLocation, NoLabel,
        };
        if obtain_type.should_label_rp(rp.base, ctxt) {
            let rp_node: LocalLifetimeProjection<'tcx> = rp.into();
            if may_change(rp.region(ctxt.ctxt()), changed)
                || self
                    .borrows_graph()
                    .contains(rp_node.with_placeholder_label(ctxt), ctxt)
            {
                NewLabelAtCurrentLocation(self.prev_snapshot_location())
            } else {
                NoLabel
            }
        } else {
            match self.label_for_shared_expansion_of_rp(rp, ctxt) {
                Some(label) => ExistingLabelOfTwoPhaseReservation(label),
                None => NoLabel,
            }
        }
    }

    /// If the base of `rp` is blocked by a two-phase borrow, we want to use the
    /// existing label of its expansion
    fn label_for_shared_expansion_of_rp(
        &self,
        rp: LifetimeProjection<'tcx, Place<'tcx>>,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> Option<SnapshotLocation> {
        ctxt.bc()
            .borrows_blocking(rp.base, self.location(), ctxt.bc_ctxt())
            .first()
            .map(|borrow| {
                let borrow_reserve_location = get_reserve_location(borrow);
                SnapshotLocation::after_statement_at(borrow_reserve_location, ctxt)
            })
    }

    fn capability_for_expand(
        &self,
        base_place: Place<'tcx>,
        obtain_type: ObtainType,
        ctxt: impl HasCompilerCtxt<'a, 'tcx>,
    ) -> CapabilityKind;

    fn expand_owned_place_one_level(
        &mut self,
        base: OwnedPlace<'tcx>,
        expansion: &ShallowExpansion<'tcx>,
        obtain_type: ObtainType,
        ctxt: impl HasCompilerCtxt<'a, 'tcx>,
    ) -> Result<bool, PcgError> {
        tracing::debug!(
            "New owned expansion from {}",
            base.display_string(ctxt.ctxt())
        );
        if expansion.kind.is_deref_box()
            && obtain_type
                .capability(base.place(), ctxt)
                .is_shallow_exclusive()
        {
            self.apply_action(
                OwnedPcgAction::new(
                    RepackOp::DerefShallowInit(expansion.base_place(), expansion.target_place),
                    None,
                )
                .into(),
            )?;
        } else if !base.is_raw_ptr(ctxt) {
            self.apply_action(
                OwnedPcgAction::new(
                    RepackOp::expand(
                        expansion.base_place(),
                        expansion.guide(),
                        self.capability_for_expand(expansion.base_place(), obtain_type, ctxt),
                        ctxt,
                    ),
                    Some(format!("Expand owned place one level ({obtain_type:?})").into()),
                )
                .into(),
            )?;
        }
        Ok(true)
    }

    /// Whether the PCG already contains `expansion` of `base`, in which case
    /// [`Self::expand_place_one_level`] leaves the PCG unchanged.
    fn contains_expansion(
        &self,
        base: Place<'tcx>,
        expansion: &ShallowExpansion<'tcx>,
        guide: Option<RepackGuide>,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> Result<bool, PcgError> {
        match expansion.kind {
            ProjectionKind::DerefRef(_) => Ok(self
                .borrows_graph()
                .contains_deref_edge_to(base.project_deref(ctxt))),
            ProjectionKind::DerefRawPtr(_) => Ok(false),
            _ if base.as_owned_place(ctxt).is_some() => {
                Ok(self.contains_owned_expansion_to(expansion.target_place))
            }
            _ => self
                .borrows_graph()
                .contains_borrow_pcg_expansion(
                    &ExpandedPlace {
                        place: base,
                        expansion: PlaceExpansion::from_places(expansion.expansion(), ctxt)
                            .with_guide(guide),
                    },
                    ctxt.bc_ctxt(),
                )
                .map_err(Into::into),
        }
    }

    fn expand_place_one_level(
        &mut self,
        base: Place<'tcx>,
        expansion: &ShallowExpansion<'tcx>,
        guide: Option<RepackGuide>,
        obtain_type: ObtainType,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx> + HasSettings<'a>,
    ) -> Result<bool, PcgError> {
        if self.contains_expansion(base, expansion, guide, ctxt)? {
            return Ok(false);
        }
        let place_expansion =
            PlaceExpansion::from_places(expansion.expansion(), ctxt).with_guide(guide);
        if matches!(expansion.kind, ProjectionKind::DerefRef(_)) {
            let blocked_lifetime_projection_label =
                if base.is_mut_ref(ctxt) && obtain_type.should_label_rp(base, ctxt) {
                    Some(self.prev_snapshot_location())
                } else {
                    self.label_for_shared_expansion_of_rp(
                        base.base_lifetime_projection(ctxt).unwrap(),
                        ctxt,
                    )
                };
            let deref = DerefEdge::new(base, blocked_lifetime_projection_label, ctxt);
            self.render_debug_graph(None, "expand_place_one_level: before apply action");
            let action = BorrowPcgAction::add_edge(
                BorrowPcgEdge::new(deref.into(), self.path_conditions()),
                "expand_place_one_level: add deref edge",
            );
            self.apply_action(action.into())?;
            self.render_debug_graph(None, "expand_place_one_level: after apply action");
            self.update_capabilities_for_deref(
                base,
                obtain_type.capability(base, ctxt),
                ctxt.bc_ctxt(),
            );
            self.render_debug_graph(
                None,
                "expand_place_one_level: after update_capabilities_for_deref",
            );
            if deref.blocked_lifetime_projection.label().is_some() {
                self.apply_action(
                    BorrowPcgAction::label_lifetime_projection(
                        LabelNodePredicate::equals_lifetime_projection(
                            deref.blocked_lifetime_projection.with_label(None, ctxt),
                        ),
                        deref.blocked_lifetime_projection.label(),
                        "block deref",
                    )
                    .into(),
                )?;
                self.apply_action(
                    BorrowPcgAction::add_edge(
                        BorrowPcgEdge::new(
                            BorrowFlowEdge::new(
                                deref.blocked_lifetime_projection.into(),
                                deref
                                    .blocked_lifetime_projection
                                    .with_placeholder_label(ctxt),
                                BorrowFlowEdgeKind::Future(FutureEdgeKind::ToFutureSelf),
                            )
                            .into(),
                            self.path_conditions(),
                        ),
                        "block deref: placeholder bookkeeping",
                    )
                    .into(),
                )?;
            }
            Ok(true)
        } else if matches!(expansion.kind, ProjectionKind::DerefRawPtr(_)) {
            let deref = RawPtrDerefEdge::new(base, ctxt);
            let action = BorrowPcgAction::add_edge(
                BorrowPcgEdge::new(deref.into(), self.path_conditions()),
                "expand_place_one_level: add rawptr deref edge",
            );
            self.apply_action(action.into())?;
            self.render_debug_graph(None, "expand_place_one_level: after apply action");
            let _ = self.update_capabilities_for_deref(
                base,
                obtain_type.capability(base, ctxt),
                ctxt.bc_ctxt(),
            );
            Ok(true)
        } else if let Some(owned_base) = base.as_owned_place(ctxt) {
            self.expand_owned_place_one_level(owned_base, expansion, obtain_type, ctxt)
        } else {
            self.add_borrow_pcg_expansion(base, place_expansion, obtain_type, ctxt)
        }
    }

    fn location(&self) -> mir::Location;

    fn borrows_graph(&self) -> &BorrowsGraph<'tcx>;

    fn path_conditions(&self) -> ValidityConditions;

    fn add_borrow_pcg_expansion(
        &mut self,
        base: Place<'tcx>,
        place_expansion: PlaceExpansion<'tcx>,
        obtain_type: ObtainType,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx> + HasSettings<'a>,
    ) -> Result<bool, PcgError>
    where
        'tcx: 'a,
    {
        let expanded_place = ExpandedPlace {
            place: base,
            expansion: place_expansion,
        };
        tracing::debug!(
            "Create expansion from {}",
            base.display_string(ctxt.bc_ctxt())
        );
        let block_type = expanded_place.expansion.block_type(base, obtain_type, ctxt);
        tracing::debug!(
            "Block type for {} is {:?}",
            base.display_string(ctxt.bc_ctxt()),
            block_type
        );
        if base.is_raw_ptr(ctxt) {
            return Ok(true); // We have no aliasing information, PCG should not expand anything
        }
        let expansion: BorrowPcgExpansion<'tcx> =
            BorrowPcgExpansion::new_place_expansion(base, &expanded_place.expansion, ctxt)?;

        self.render_debug_graph(
            None,
            &format!(
                "add_borrow_pcg_expansion: before update_capabilities_for_borrow_expansion {}",
                expansion.display_string(ctxt.bc_ctxt())
            ),
        );
        self.update_capabilities_for_borrow_expansion(&expansion, block_type, ctxt.bc_ctxt());
        self.render_debug_graph(
            None,
            "add_borrow_pcg_expansion: after update_capabilities_for_borrow_expansion",
        );
        let action = BorrowPcgAction::add_edge(
            BorrowPcgEdge::new(
                BorrowPcgEdgeKind::BorrowPcgExpansion(expansion),
                self.path_conditions(),
            ),
            "add_borrow_pcg_expansion",
        );
        self.apply_action(action.into())?;
        Ok(true)
    }

    #[tracing::instrument(skip(self, base, expansion, ctxt))]
    fn expand_lifetime_projections_one_level(
        &mut self,
        base: Place<'tcx>,
        expansion: &ShallowExpansion<'tcx>,
        changed: Option<&[GeneralizedLifetime<'tcx>]>,
        obtain_type: ObtainType,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx> + HasSettings<'a>,
    ) -> Result<(), PcgError> {
        for base_rp in base.lifetime_projections(ctxt) {
            if let Some(place_expansion) =
                expansion.place_expansion_for_region(base_rp.region(ctxt.ctxt()), ctxt)
            {
                tracing::debug!("Expand {}", base_rp.display_string(ctxt.bc_ctxt()));
                let mut expansion = BorrowPcgExpansion::new_lifetime_projection_expansion(
                    base_rp,
                    &place_expansion,
                    ctxt,
                )?;
                let expansion_label = self.label_for_rp(base_rp, changed, obtain_type, ctxt);
                if let Some(label) = expansion_label.label() {
                    expansion.label_lifetime_projections(
                        &LabelNodePredicate::equals_lifetime_projection(base_rp.into()),
                        Some(label.into()),
                        ctxt.bc_ctxt(),
                    );
                }
                self.apply_action(
                    BorrowPcgAction::add_edge(
                        BorrowPcgEdge::new(
                            BorrowPcgEdgeKind::BorrowPcgExpansion(expansion.clone()),
                            self.path_conditions(),
                        ),
                        "expand_region_projections_one_level",
                    )
                    .into(),
                )?;
                if let LabelForLifetimeProjection::NewLabelAtCurrentLocation(label) =
                    expansion_label
                {
                    let expansion_rps = expansion
                        .expansion()
                        .iter()
                        .map(|node| {
                            node.to_pcg_node(ctxt.bc_ctxt())
                                .expect_lifetime_projection()
                        })
                        .collect::<Vec<_>>();
                    self.snapshot_expanded_lifetime_projection(
                        base,
                        base_rp,
                        label,
                        &expansion_rps,
                        ctxt,
                    )?;
                }
            }
        }
        Ok(())
    }

    /// Labels `base_rp`, which is expanded into `expansion_rps`, as a snapshot
    /// at `label`, and, for a borrowed place or a mutable reference, connects
    /// the snapshot to the parts through placeholder edges.
    fn snapshot_expanded_lifetime_projection(
        &mut self,
        base: Place<'tcx>,
        base_rp: LifetimeProjection<'tcx, Place<'tcx>>,
        label: SnapshotLocation,
        expansion_rps: &[LifetimeProjection<'tcx>],
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> Result<(), PcgError> {
        self.apply_action(
            BorrowPcgAction::label_lifetime_projection(
                LabelNodePredicate::equals_lifetime_projection(base_rp.into()),
                Some(label.into()),
                "snapshot an expanded lifetime projection",
            )
            .into(),
        )?;

        // Don't add placeholder edges for owned expansions, unless it's a deref
        if base.as_borrowed_place(ctxt).is_some() || base.is_mut_ref(ctxt) {
            let old_rp_base = base_rp.with_label(Some(label.into()), ctxt);
            self.add_and_update_placeholder_edges(
                old_rp_base.into(),
                expansion_rps,
                "obtain",
                ctxt,
            )?;
        }
        Ok(())
    }

    /// Performs bookkeeping for future nodes in the case where capability from
    /// (generally labelled) `origin_rp` is temporarily transferred to
    /// (unlabelled) `expansion_rps`, but will eventually be transferred back to
    /// `origin_rp`.
    ///
    /// This happens in the case of borrows and expansions of borrowed places,
    /// in which case `origin_rp` is labelled.
    /// We also use this for constructing loop abstractions where `origin_rp`
    /// is unlabelled (the labels are added in a later stage).
    ///
    /// The logic is as follows:
    ///
    /// Adds a node `future_rp` which is the future node for `origin_rp`.
    ///
    /// 1. Add a Future edge from `origin_rp` to `future_rp`
    /// 2. Add Future edges from each `expansion_rp` to `future_rp`
    /// 3. All Future edges with source `origin_rp` (except for the one
    ///    created in step 1) are modified to now have source `future_rp`
    ///
    fn add_and_update_placeholder_edges(
        &mut self,
        origin_rp: LocalLifetimeProjection<'tcx>,
        expansion_rps: &[LifetimeProjection<'tcx>],
        context: &str,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> Result<(), PcgError> {
        if expansion_rps.is_empty() {
            return Ok(());
        }
        let future_rp = origin_rp.with_placeholder_label(ctxt);

        // Add edge {origin|r'a at l} -> {origin|r'a at FUTURE}
        self.apply_action(
            BorrowPcgAction::add_edge(
                BorrowPcgEdge::new(
                    BorrowFlowEdge::new(
                        origin_rp.into(),
                        future_rp,
                        BorrowFlowEdgeKind::Future(FutureEdgeKind::ToFutureSelf),
                    )
                    .into(),
                    self.path_conditions(),
                ),
                format!("{context}: placeholder bookkeeping"),
            )
            .into(),
        )?;

        // For each field F add edge {origin.F|'a} -> {origin|r'a at FUTURE}
        for expansion_rp in expansion_rps {
            self.apply_action(
                BorrowPcgAction::add_edge(
                    BorrowPcgEdge::new(
                        BorrowFlowEdge::new(
                            *expansion_rp,
                            future_rp,
                            BorrowFlowEdgeKind::Future(FutureEdgeKind::FromExpansion),
                        )
                        .into(),
                        self.path_conditions(),
                    ),
                    format!("{context}: placeholder bookkeeping"),
                )
                .into(),
            )?;
        }
        self.redirect_source_of_future_edges(origin_rp, future_rp, ctxt)
    }

    fn redirect_source_of_future_edges(
        &mut self,
        old_source: LocalLifetimeProjection<'tcx>,
        new_source: LocalLifetimeProjection<'tcx>,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx>,
    ) -> Result<(), PcgError> {
        let to_replace = self
            .borrows_graph()
            .edges_blocking(old_source.into(), ctxt.bc_ctxt())
            .filter_map(|edge| {
                if let BorrowPcgEdgeKind::BorrowFlow(BorrowFlowEdge {
                    kind: kind @ BorrowFlowEdgeKind::Future(_),
                    target: short,
                    ..
                }) = edge.kind
                    && *short != new_source
                {
                    return Some((
                        edge.to_owned_edge(),
                        BorrowPcgEdge::new(
                            BorrowFlowEdge::new(new_source.into(), *short, *kind).into(),
                            edge.conditions.clone(),
                        ),
                    ));
                }
                None
            })
            .collect::<Vec<_>>();
        for (to_remove, to_insert) in to_replace {
            self.apply_action(
                BorrowPcgAction::remove_edge(to_remove, "placeholder bookkeeping").into(),
            )?;
            self.apply_action(
                BorrowPcgAction::add_edge(to_insert, "placeholder bookkeeping").into(),
            )?;
        }
        Ok(())
    }
}

/// The lifetimes whose projections a capability to `place` may change: those
/// in `place`'s type, and those of the references that `place` is reached
/// through, since writing through a dereference changes what the reference's
/// lifetime stands for. The other parts of the places that contain `place`
/// cannot change through it, except in a union, whose fields share storage.
///
/// This compares lifetimes by region, which identifies a lifetime of `place`
/// with that of a place containing it only if each place on the path has only
/// lifetimes of the place it is a part of. That is not so for a field whose
/// type contains an associated type that does not normalize to the
/// container's regions, e.g. `I::Item` for a type parameter `I`. If a place on
/// the path has another lifetime, or `place` is reached through a union, it
/// returns `None`: every lifetime may change.
fn lifetimes_changed_through<'a, 'tcx: 'a>(
    place: Place<'tcx>,
    ctxt: impl HasCompilerCtxt<'a, 'tcx>,
) -> Option<Vec<GeneralizedLifetime<'tcx>>> {
    let bases = place
        .iter_projections()
        .map(|(base, _)| Place::from(base))
        .collect::<Vec<_>>();
    if bases.iter().any(|base| base.ty(ctxt).ty.is_union()) {
        return None;
    }
    let mut lifetimes = bases
        .iter()
        .chain([&place])
        .map(|place| {
            place
                .lifetime_projections(ctxt)
                .into_iter()
                .map(|rp| rp.region(ctxt.ctxt()))
                .collect::<Vec<_>>()
        })
        .collect::<Vec<_>>();
    if lifetimes
        .windows(2)
        .any(|pair| !pair[1].iter().all(|lifetime| pair[0].contains(lifetime)))
    {
        return None;
    }
    let mut changed = lifetimes.pop().unwrap();
    let of_dereferenced = place
        .iter_projections()
        .filter(|(_, elem)| matches!(elem, mir::ProjectionElem::Deref))
        .filter_map(|(base, _)| Place::from(base).with_inherent_region(ctxt).ty_region(ctxt))
        .map(GeneralizedLifetime::Region);
    changed.extend(of_dereferenced);
    Some(changed)
}

/// Whether an obtain that may change the lifetimes in `changed` (all of them
/// if `None`) may change the projections with `lifetime`.
fn may_change<'tcx>(
    lifetime: GeneralizedLifetime<'tcx>,
    changed: Option<&[GeneralizedLifetime<'tcx>]>,
) -> bool {
    changed.is_none_or(|changed| changed.contains(&lifetime))
}
