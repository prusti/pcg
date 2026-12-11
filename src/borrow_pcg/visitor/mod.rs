use derive_more::From;
use std::{collections::HashMap, hash::Hash};

use crate::{
    rustc_interface::{
        index::IndexVec,
        middle::ty::{self, TypeSuperVisitable, TypeVisitable, TypeVisitor},
    },
    utils::{
        HasTyCtxt,
        display::{DisplayCtxtFor, DisplayOutput, DisplayWithCtxt, OutputMode},
    },
};

use super::region_projection::{Generalized, LifetimeProjectionIdx, PcgRegion, Region};

/// Trait abstracting over lifetimes
///
/// Implementors define which "lifetime-like" values are extracted from a type
/// and which [`LifetimeProjectionIdx`] kind they correspond to. The two
/// implementations are:
///
/// - [`PcgRegion`]: extracts concrete regions (lifetime projections).
/// - [`GeneralizedLifetime`]: extracts regions *and* `RegionsIn(τ)` for opaque
///   types (generalized lifetime projections).
pub trait LifetimeKind<'tcx>: Sized + Copy + PartialEq + Eq + std::fmt::Debug + Hash {
    /// The index kind: [`Region`] for lifetime projections, [`Generalized`]
    /// for generalized lifetime projections.
    type IdxMarker: super::region_projection::RegionIdxMarker;
}

pub(crate) trait LifetimeDataCtxt<'tcx, Kind: LifetimeKind<'tcx>> {
    /// Whether this lifetime appears in an invariant (mutable) position in `ty`.
    fn is_invariant_in_type(&self, kind: Kind, ty: ty::Ty<'tcx>) -> bool;
}

impl<'tcx> LifetimeKind<'tcx> for PcgRegion<'tcx> {
    type IdxMarker = Region;
}

impl<'tcx, Ctxt: Copy + HasTyCtxt<'tcx>> LifetimeDataCtxt<'tcx, PcgRegion<'tcx>> for Ctxt {
    fn is_invariant_in_type(&self, kind: PcgRegion<'tcx>, ty: ty::Ty<'tcx>) -> bool {
        region_is_invariant_in_type(self.tcx(), kind, ty)
    }
}

impl<'tcx> LifetimeKind<'tcx> for GeneralizedLifetime<'tcx> {
    type IdxMarker = Generalized;
}

impl<'tcx> From<ty::Region<'tcx>> for GeneralizedLifetime<'tcx> {
    fn from(region: ty::Region<'tcx>) -> GeneralizedLifetime<'tcx> {
        GeneralizedLifetime::Region(region.into())
    }
}

impl<'tcx, Ctxt: Copy + HasTyCtxt<'tcx>> LifetimeDataCtxt<'tcx, GeneralizedLifetime<'tcx>>
    for Ctxt
{
    fn is_invariant_in_type(&self, kind: GeneralizedLifetime<'tcx>, ty: ty::Ty<'tcx>) -> bool {
        generalized_lifetime_is_invariant_in_type(self.tcx(), kind, ty)
    }
}

struct LifetimeExtractor<'tcx> {
    lifetimes: Vec<ty::Region<'tcx>>,
}

impl<'tcx> TypeVisitor<ty::TyCtxt<'tcx>> for LifetimeExtractor<'tcx> {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>) {
        match ty.kind() {
            ty::TyKind::Dynamic(_, region, ..) => {
                // TODO: predicates?
                self.visit_region(*region);
            }
            //  TODO: Justify why function pointers are ignored
            ty::TyKind::FnPtr(_, _) => {}
            ty::TyKind::Closure(_, args) => {
                let closure_args = args.as_closure();
                let upvar_tys = closure_args.upvar_tys();
                for ty in upvar_tys {
                    self.visit_ty(ty);
                }
            }
            _ => {
                ty.super_visit_with(self);
            }
        }
    }
    fn visit_region(&mut self, rr: ty::Region<'tcx>) {
        if !self.lifetimes.contains(&rr) {
            self.lifetimes.push(rr);
        }
    }
}

/// Returns all of the (possibly nested) regions in `ty` that could be part of
/// its region projection. In particular, the intention of this function is to
/// *only* return regions that correspond to data borrowed in a type. In
/// particular, for closures / functions, we do not include regions in the input
/// or argument types.
/// If this type is a reference type, e.g. `&'a mut T`, then this will return
/// `'a` and the regions within `T`.
///
/// The resulting list does not contain duplicates, e.g. T<'a, 'a> will return
/// `['a]`. Note that the order of the returned regions is arbitrary, but
/// consistent between calls to types with the same "shape". E.g T<'a, 'b> and
/// T<'c, 'd> will return `['a, 'b]` and `['c, 'd]` respectively. This enables
/// substitution of regions to handle moves in the PCG e.g for the statement
/// `let x: T<'a, 'b> = move c: T<'c, 'd>`.
pub(crate) fn extract_regions(
    ty: ty::Ty<'_>,
) -> IndexVec<LifetimeProjectionIdx<Region>, PcgRegion<'_>> {
    let mut visitor = LifetimeExtractor { lifetimes: vec![] };
    ty.visit_with(&mut visitor);
    visitor.lifetimes.iter().map(|r| (*r).into()).collect()
}

/// `ty` with all regions erased and bound regions anonymized.
#[rustversion::since(2025-12-01)]
pub(crate) fn erase_regions<'tcx>(ty: ty::Ty<'tcx>, tcx: ty::TyCtxt<'tcx>) -> ty::Ty<'tcx> {
    tcx.erase_and_anonymize_regions(ty)
}

/// `ty` with all regions erased and bound regions anonymized.
#[rustversion::before(2025-12-01)]
pub(crate) fn erase_regions<'tcx>(ty: ty::Ty<'tcx>, tcx: ty::TyCtxt<'tcx>) -> ty::Ty<'tcx> {
    tcx.erase_regions(ty)
}

/// An opaque type whose internal structure is not visible for lifetime
/// extraction: either a type parameter (`T`, `Self`) or a non-normalizable
/// associated type (`<Self as Deref>::Target`).
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash)]
pub enum OpaqueTy<'tcx> {
    /// A type parameter (e.g., `T`, `Self`).
    Param(ty::ParamTy),
    /// A non-normalizable alias type (e.g., `<Self as Deref>::Target`).
    Alias(ty::Ty<'tcx>),
}

impl<'tcx> TryFrom<ty::Ty<'tcx>> for OpaqueTy<'tcx> {
    type Error = ();

    fn try_from(ty: ty::Ty<'tcx>) -> Result<Self, Self::Error> {
        match ty.kind() {
            ty::TyKind::Param(param_ty) => Ok(Self::Param(*param_ty)),
            ty::TyKind::Alias(..) => Ok(Self::Alias(ty)),
            _ => Err(()),
        }
    }
}

impl<'tcx> OpaqueTy<'tcx> {
    /// Returns the underlying type as a `ty::Ty`.
    pub fn ty(self, tcx: ty::TyCtxt<'tcx>) -> ty::Ty<'tcx> {
        match self {
            Self::Param(param_ty) => ty::Ty::new_param(tcx, param_ty.index, param_ty.name),
            Self::Alias(alias_ty) => alias_ty,
        }
    }

    /// Returns `true` if this is a type parameter.
    pub fn is_param(self) -> bool {
        matches!(self, Self::Param(_))
    }
}

impl std::fmt::Display for OpaqueTy<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Param(param_ty) => write!(f, "{}", param_ty.name),
            Self::Alias(alias_ty) => write!(f, "{alias_ty}"),
        }
    }
}

/// A generalized lifetime: either a region or `RegionsIn(τ)` for an opaque
/// type (type parameter or non-normalizable alias).
///
/// See the [_generalized lifetime_ definition](https://prusti.github.io/pcg-docs/function-shapes.html#lifetime-projections).
#[derive(PartialEq, Eq, Clone, Copy, Debug, Hash, From)]
pub enum GeneralizedLifetime<'tcx> {
    Region(PcgRegion<'tcx>),
    RegionsIn(OpaqueTy<'tcx>),
}

impl<'tcx, Ctxt: HasTyCtxt<'tcx> + DisplayCtxtFor<ty::RegionVid>> DisplayWithCtxt<Ctxt>
    for GeneralizedLifetime<'tcx>
{
    fn display_output(&self, ctxt: Ctxt, mode: OutputMode) -> DisplayOutput {
        match self {
            GeneralizedLifetime::Region(region) => region.display_output(ctxt, mode),
            GeneralizedLifetime::RegionsIn(opaque_ty) => format!("RegionsIn({opaque_ty})").into(),
        }
    }
}

struct GeneralizedLifetimeExtractor<'a, 'tcx> {
    lifetimes: Vec<GeneralizedLifetime<'tcx>>,
    /// When provided, trait-bound regions for type parameters are included
    /// as separate `Region(r)` entries after the `RegionsIn(T)` entry.
    trait_bound_regions: Option<&'a HashMap<OpaqueTy<'tcx>, Vec<ty::Region<'tcx>>>>,
    /// The visitor stops visiting once it has found at least this many
    /// lifetimes. The lifetimes found are then the first ones of the full
    /// list.
    limit: usize,
}

impl<'tcx> GeneralizedLifetimeExtractor<'_, 'tcx> {
    fn is_full(&self) -> bool {
        self.lifetimes.len() >= self.limit
    }

    fn push_if_absent(&mut self, gl: GeneralizedLifetime<'tcx>) {
        if !self.lifetimes.contains(&gl) {
            self.lifetimes.push(gl);
        }
    }

    /// After pushing `RegionsIn(opaque_ty)` for a type parameter or alias,
    /// also push any trait-bound regions as separate `Region(r)` entries.
    fn push_trait_bound_regions_for(&mut self, opaque_ty: OpaqueTy<'tcx>) {
        if let Some(tbr) = self.trait_bound_regions
            && let Some(regions) = tbr.get(&opaque_ty)
        {
            for &r in regions {
                self.push_if_absent(GeneralizedLifetime::Region(r.into()));
            }
        }
    }
}

impl<'tcx> TypeVisitor<ty::TyCtxt<'tcx>> for GeneralizedLifetimeExtractor<'_, 'tcx> {
    fn visit_ty(&mut self, ty: ty::Ty<'tcx>) {
        if self.is_full() {
            return;
        }
        match ty.kind() {
            ty::TyKind::Param(param_ty) => {
                let opaque = OpaqueTy::Param(*param_ty);
                self.push_if_absent(GeneralizedLifetime::RegionsIn(opaque));
                self.push_trait_bound_regions_for(opaque);
            }
            ty::TyKind::Alias(..) => {
                let opaque = OpaqueTy::Alias(ty);
                self.push_if_absent(GeneralizedLifetime::RegionsIn(opaque));
                self.push_trait_bound_regions_for(opaque);
            }
            ty::TyKind::Dynamic(_, region, ..) => {
                self.visit_region(*region);
            }
            ty::TyKind::FnPtr(_, _) => {}
            ty::TyKind::Closure(_, args) => {
                let closure_args = args.as_closure();
                for ty in closure_args.upvar_tys() {
                    self.visit_ty(ty);
                }
            }
            _ => {
                ty.super_visit_with(self);
            }
        }
    }
    fn visit_region(&mut self, rr: ty::Region<'tcx>) {
        if !self.is_full() {
            self.push_if_absent(GeneralizedLifetime::Region(rr.into()));
        }
    }
}

/// Returns the generalized lifetime list for `ty`: all regions and
/// `RegionsIn(τ)` for opaque types (type parameters, non-normalizable
/// aliases), in the order they appear, with duplicates removed.
///
/// See the [`glfts(τ)` definition](https://prusti.github.io/pcg-docs/function-shapes.html#lifetime-projections).
pub(crate) fn extract_generalized_lifetimes<'tcx>(
    ty: ty::Ty<'tcx>,
    trait_bound_regions: Option<&HashMap<OpaqueTy<'tcx>, Vec<ty::Region<'tcx>>>>,
) -> IndexVec<LifetimeProjectionIdx<Generalized>, GeneralizedLifetime<'tcx>> {
    let mut visitor = GeneralizedLifetimeExtractor {
        lifetimes: vec![],
        trait_bound_regions,
        limit: usize::MAX,
    };
    ty.visit_with(&mut visitor);
    visitor.lifetimes.into_iter().collect()
}

/// Whether `ty` has more than `idx` generalized lifetimes, i.e. whether `idx`
/// indexes [`extract_generalized_lifetimes`]`(ty, None)`.
pub(crate) fn has_generalized_lifetime_at(ty: ty::Ty<'_>, idx: usize) -> bool {
    let mut visitor = GeneralizedLifetimeExtractor {
        lifetimes: vec![],
        trait_bound_regions: None,
        limit: idx.saturating_add(1),
    };
    ty.visit_with(&mut visitor);
    visitor.lifetimes.len() > idx
}

fn ty_contains_lifetime<'tcx>(ty: ty::Ty<'tcx>, target: GeneralizedLifetime<'tcx>) -> bool {
    match target {
        GeneralizedLifetime::Region(region) => extract_regions(ty).raw.contains(&region),
        GeneralizedLifetime::RegionsIn(_) => extract_generalized_lifetimes(ty, None)
            .raw
            .contains(&target),
    }
}

struct TyVarianceVisitor<'tcx> {
    tcx: ty::TyCtxt<'tcx>,
    target: GeneralizedLifetime<'tcx>,
    found: bool,
}

impl<'tcx> TypeVisitor<ty::TyCtxt<'tcx>> for TyVarianceVisitor<'tcx> {
    fn visit_ty(&mut self, t: ty::Ty<'tcx>) {
        if self.found {
            return;
        }
        match t.kind() {
            ty::TyKind::Param(param_ty) => {
                if self.target == GeneralizedLifetime::RegionsIn(OpaqueTy::Param(*param_ty)) {
                    self.found = true;
                }
            }
            ty::TyKind::Alias(..) => {
                if self.target == GeneralizedLifetime::RegionsIn(OpaqueTy::Alias(t)) {
                    self.found = true;
                } else if matches!(self.target, GeneralizedLifetime::Region(_)) {
                    // Only recurse into alias args for concrete regions, so
                    // e.g. `(&X, <X as Trait>::Assoc)` does not treat
                    // `RegionsIn(X)` as invariant via the alias's self type.
                    t.super_visit_with(self);
                }
            }
            ty::TyKind::Adt(def_id, substs) => {
                let variances = self.tcx.variances_of(def_id.did());
                for (arg, &variance) in substs.iter().zip(variances.iter()) {
                    if let Some(region) = arg.as_region() {
                        if variance == ty::Variance::Invariant
                            && self.target == GeneralizedLifetime::Region(region.into())
                        {
                            self.found = true;
                            return;
                        }
                    } else if let Some(arg_ty) = arg.as_type() {
                        if variance == ty::Variance::Invariant {
                            if ty_contains_lifetime(arg_ty, self.target) {
                                self.found = true;
                                return;
                            }
                        } else {
                            self.visit_ty(arg_ty);
                            if self.found {
                                return;
                            }
                        }
                    }
                }
            }
            ty::TyKind::RawPtr(ty, mutbl) | ty::TyKind::Ref(_, ty, mutbl) => {
                if mutbl.is_mut() && ty_contains_lifetime(*ty, self.target) {
                    self.found = true;
                }
                // Shared references and const raw pointers cannot mutate what
                // lies behind them, so do not recurse into `ty`.
            }
            ty::TyKind::FnPtr(_, _) => {}
            ty::TyKind::Closure(_, args) => {
                for upvar_ty in args.as_closure().upvar_tys() {
                    self.visit_ty(upvar_ty);
                    if self.found {
                        return;
                    }
                }
            }
            _ => {
                t.super_visit_with(self);
            }
        }
    }
}

pub(crate) fn generalized_lifetime_is_invariant_in_type<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    lifetime: GeneralizedLifetime<'tcx>,
    ty: ty::Ty<'tcx>,
) -> bool {
    let mut visitor = TyVarianceVisitor {
        tcx,
        target: lifetime,
        found: false,
    };
    ty.visit_with(&mut visitor);
    visitor.found
}

pub(crate) fn region_is_invariant_in_type<'tcx>(
    tcx: ty::TyCtxt<'tcx>,
    region: PcgRegion<'tcx>,
    ty: ty::Ty<'tcx>,
) -> bool {
    generalized_lifetime_is_invariant_in_type(tcx, region.into(), ty)
}
