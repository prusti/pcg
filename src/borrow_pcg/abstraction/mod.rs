use std::{
    collections::{BTreeSet, HashSet},
    marker::PhantomData,
};

use derive_more::{Deref, From};

use crate::{
    HasSettings,
    borrow_pcg::{
        edge::abstraction::{
            AbstractionBlockEdge,
            function::{
                DefinedFnCall, DefinedFnCallShapeDataSource, DefinedFnCallWithCallTys,
                DefinedFnSigShapeDataSource, FnCallDataSource,
            },
        },
        region_projection::{
            ExtractRegionsCtxt, Generalized, HasTy, LifetimeProjection, LifetimeProjectionIdx,
            PcgRegion, Region, RegionIdxMarker, default_region_display_output,
        },
        visitor::{GeneralizedLifetime, LifetimeDataCtxt, LifetimeKind},
    },
    coupling::{CoupleAbstractionError, CoupledEdgesData},
    rustc_interface::{
        index::{Idx, IndexVec},
        middle::{
            mir,
            ty::{self, GenericArgsRef},
        },
        span::def_id::DefId,
    },
    utils::{
        self, HasBorrowCheckerCtxt, HasCompilerCtxt, HasTyCtxt,
        display::{DisplayOutput, DisplayWithCtxt, OutputMode},
    },
};

#[derive(Deref, From, Copy, Clone, Debug, Hash, Eq, PartialEq, PartialOrd, Ord)]
pub struct ArgIdx(usize);

impl crate::Sealed for ArgIdx {}

impl<'tcx, Ctxt: HasTyCtxt<'tcx>> HasTy<'tcx, (FunctionData<'tcx>, Ctxt)> for ArgIdx {
    fn rust_ty(&self, (function_data, ctxt): (FunctionData<'tcx>, Ctxt)) -> ty::Ty<'tcx> {
        function_data.identity_fn_sig(ctxt.tcx()).inputs()[self.0]
    }
}

impl<Ctxt> DisplayWithCtxt<Ctxt> for ArgIdx {
    fn display_output(&self, _ctxt: Ctxt, _mode: OutputMode) -> DisplayOutput {
        self.to_string().into()
    }
}

#[derive(Copy, Clone, Debug, Hash, Eq, PartialEq, PartialOrd, Ord)]
pub enum ArgIdxOrResult {
    Argument(ArgIdx),
    Result,
}

impl crate::Sealed for ArgIdxOrResult {}

impl<'tcx> DisplayWithCtxt<(FunctionData<'tcx>, ty::TyCtxt<'tcx>)> for ty::RegionVid {
    fn display_output(
        &self,
        _ctxt: (FunctionData<'tcx>, ty::TyCtxt<'tcx>),
        _mode: OutputMode,
    ) -> DisplayOutput {
        default_region_display_output(*self)
    }
}

impl<'tcx, Ctxt: HasTyCtxt<'tcx>> HasTy<'tcx, (FunctionData<'tcx>, Ctxt)> for ArgIdxOrResult {
    fn rust_ty(&self, (function_data, ctxt): (FunctionData<'tcx>, Ctxt)) -> ty::Ty<'tcx> {
        match self {
            ArgIdxOrResult::Argument(arg) => arg.rust_ty((function_data, ctxt.tcx())),
            ArgIdxOrResult::Result => function_data.identity_fn_sig(ctxt.tcx()).output(),
        }
    }
}

impl<Ctxt> DisplayWithCtxt<Ctxt> for ArgIdxOrResult {
    fn display_output(&self, ctxt: Ctxt, mode: OutputMode) -> DisplayOutput {
        match self {
            ArgIdxOrResult::Argument(arg) => arg.display_output(ctxt, mode),
            ArgIdxOrResult::Result => "result".into(),
        }
    }
}

#[derive(Copy, Clone)]
pub(crate) struct FunctionCall<'a, 'tcx> {
    pub(crate) defined: Option<DefinedFnCall<'tcx>>,
    pub(crate) location: mir::Location,
    pub(crate) inputs: &'a [&'a mir::Operand<'tcx>],
    pub(crate) output: utils::Place<'tcx>,
}

impl<'ops, 'tcx: 'ops> FunctionCall<'ops, 'tcx> {
    pub(crate) fn defined_fn_call_with_call_tys<'a>(
        self,
        ctxt: impl HasCompilerCtxt<'a, 'tcx>,
    ) -> Option<DefinedFnCallWithCallTys<'tcx>>
    where
        'tcx: 'a,
    {
        self.defined.map(|defined| {
            DefinedFnCallWithCallTys::new(
                defined,
                self.inputs
                    .iter()
                    .map(|input| input.ty(ctxt.body(), ctxt.tcx()))
                    .collect(),
                self.output.ty(ctxt).ty,
            )
        })
    }

    fn defined_fn_call_shape<'a, Ctxt: HasBorrowCheckerCtxt<'a, 'tcx> + HasSettings<'a>>(
        self,
        ctxt: Ctxt,
    ) -> Option<FunctionShape>
    where
        'tcx: 'a,
    {
        let defined = self.defined_fn_call_with_call_tys(ctxt)?;
        let data_source = DefinedFnCallShapeDataSource::new(defined, self.location, ctxt).ok()?;
        Some(FunctionShape::new(&data_source, ctxt))
    }

    /// Computes the shape for this function call. For calls to defined
    /// functions, uses the signature-derived call shape: it computes the
    /// signature shape using the instantiated signature types, then remaps
    /// region indices to the call-site types (handling unnormalized alias types
    /// in the sig).  For other calls (e.g. calls to a function pointer), the
    /// shape is computed by [`FnCallDataSource`], which queries the borrow
    /// checker for outlives constraints between the regions in the call site
    /// operands and return place directly.
    ///
    /// See <https://prusti.github.io/pcg-docs/function-shapes.html> for more info.
    pub(crate) fn shape<'a>(
        self,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx> + HasSettings<'a>,
    ) -> FunctionShape
    where
        'tcx: 'a,
    {
        let input_tys = self
            .inputs
            .iter()
            .map(|input| input.ty(ctxt.body(), ctxt.tcx()))
            .collect();
        let output_ty = self.output.ty(ctxt).ty;
        self.defined_fn_call_shape(ctxt).unwrap_or_else(|| {
            FunctionShape::new(
                &FnCallDataSource::new(self.location, input_tys, output_ty),
                ctxt,
            )
        })
    }
    pub(crate) fn new(
        location: mir::Location,
        inputs: &'ops [&'ops mir::Operand<'tcx>],
        output: utils::Place<'tcx>,
        defined: Option<DefinedFnCall<'tcx>>,
    ) -> Self {
        Self {
            defined,
            location,
            inputs,
            output,
        }
    }
}

pub(crate) trait FunctionShapeDataSource<'tcx, Ctxt: HasTyCtxt<'tcx> + Copy> {
    /// The lifetime representation used by this data source: [`PcgRegion`] for
    /// lifetime projections (call shapes), [`GeneralizedLifetime`] for
    /// generalized lifetime projections (signature shapes).
    type Lifetime: LifetimeKind<'tcx>;

    fn input_tys(&self, ctxt: Ctxt) -> Vec<ty::Ty<'tcx>>;
    fn output_ty(&self, ctxt: Ctxt) -> ty::Ty<'tcx>;
    fn outlives(&self, sup: Self::Lifetime, sub: Self::Lifetime, ctxt: Ctxt) -> bool;

    fn input_arg_projections(&self, ctxt: Ctxt) -> Vec<ProjectionData<'tcx, ArgIdx, Self::Lifetime>>
    where
        Ctxt: ExtractRegionsCtxt<'tcx, ty::Ty<'tcx>, Self::Lifetime>,
    {
        self.input_tys(ctxt)
            .into_iter()
            .enumerate()
            .flat_map(|(i, ty)| ProjectionData::nodes_for_ty(i.into(), ty, ctxt))
            .collect()
    }

    fn result_projections(
        &self,
        ctxt: Ctxt,
    ) -> Vec<ProjectionData<'tcx, ArgIdxOrResult, Self::Lifetime>>
    where
        Ctxt: ExtractRegionsCtxt<'tcx, ty::Ty<'tcx>, Self::Lifetime>,
    {
        ProjectionData::nodes_for_ty(ArgIdxOrResult::Result, self.output_ty(ctxt), ctxt)
    }

    fn inputs(
        &self,
        ctxt: Ctxt,
    ) -> Vec<FunctionShapeInput<<Self::Lifetime as LifetimeKind<'tcx>>::IdxMarker>>
    where
        Ctxt: ExtractRegionsCtxt<'tcx, ty::Ty<'tcx>, Self::Lifetime>,
    {
        self.input_arg_projections(ctxt)
            .into_iter()
            .map(|pd| FunctionShapeInput::from_index(pd.base, pd.region_idx))
            .collect()
    }

    fn outputs(
        &self,
        ctxt: Ctxt,
    ) -> Vec<FunctionShapeOutput<<Self::Lifetime as LifetimeKind<'tcx>>::IdxMarker>>
    where
        Ctxt: ExtractRegionsCtxt<'tcx, ty::Ty<'tcx>, Self::Lifetime>,
    {
        self.result_projections(ctxt)
            .into_iter()
            .map(|pd| FunctionShapeOutput::from_index(pd.base, pd.region_idx))
            .collect()
    }
}

#[derive(Copy, PartialEq, Eq, Clone, Debug, Hash)]
pub(crate) struct ProjectionData<'tcx, T, L: LifetimeKind<'tcx> = PcgRegion<'tcx>> {
    base: T,
    ty: ty::Ty<'tcx>,
    region_idx: LifetimeProjectionIdx<L::IdxMarker>,
    region: L,
}

impl<'tcx, T: Copy, L: LifetimeKind<'tcx>> ProjectionData<'tcx, T, L> {
    fn nodes_for_ty<Ctxt: ExtractRegionsCtxt<'tcx, ty::Ty<'tcx>, L>>(
        base: T,
        ty: ty::Ty<'tcx>,
        ctxt: Ctxt,
    ) -> Vec<Self> {
        ctxt.extract_regions(ty)
            .into_iter()
            .enumerate()
            .map(|(region_idx, region)| Self {
                base,
                ty,
                region,
                region_idx: region_idx.into(),
            })
            .collect()
    }

    /// Like [`Self::nodes_for_ty`], but uses pre-extracted lifetimes instead of
    /// calling [`LifetimeKind::extract`].
    pub(crate) fn nodes_for_extracted(
        base: T,
        ty: ty::Ty<'tcx>,
        lifetimes: IndexVec<LifetimeProjectionIdx<L::IdxMarker>, L>,
    ) -> Vec<Self> {
        lifetimes
            .into_iter()
            .enumerate()
            .map(|(region_idx, region)| Self {
                base,
                ty,
                region,
                region_idx: region_idx.into(),
            })
            .collect()
    }
}

impl<'tcx, T: std::fmt::Display, L: LifetimeKind<'tcx>> std::fmt::Display
    for ProjectionData<'tcx, T, L>
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "({}|{:?}) ({:?}) in type {:?}",
            self.base, self.region_idx, self.region, self.ty
        )
    }
}

impl<'tcx, T: Copy + std::fmt::Debug> From<ProjectionData<'tcx, T, PcgRegion<'tcx>>>
    for LifetimeProjection<'static, T, Region>
{
    fn from(data: ProjectionData<'tcx, T, PcgRegion<'tcx>>) -> Self {
        LifetimeProjection::from_index(data.base, data.region_idx)
    }
}

impl<'tcx> From<ProjectionData<'tcx, ArgIdx, PcgRegion<'tcx>>>
    for LifetimeProjection<'static, ArgIdxOrResult, Region>
{
    fn from(data: ProjectionData<'tcx, ArgIdx, PcgRegion<'tcx>>) -> Self {
        LifetimeProjection::from_index(ArgIdxOrResult::Argument(data.base), data.region_idx)
    }
}

impl<'tcx, T: Copy + std::fmt::Debug> From<ProjectionData<'tcx, T, GeneralizedLifetime<'tcx>>>
    for LifetimeProjection<'static, T, Generalized>
{
    fn from(data: ProjectionData<'tcx, T, GeneralizedLifetime<'tcx>>) -> Self {
        LifetimeProjection::from_index(data.base, data.region_idx)
    }
}

impl<'tcx> From<ProjectionData<'tcx, ArgIdx, GeneralizedLifetime<'tcx>>>
    for LifetimeProjection<'static, ArgIdxOrResult, Generalized>
{
    fn from(data: ProjectionData<'tcx, ArgIdx, GeneralizedLifetime<'tcx>>) -> Self {
        LifetimeProjection::from_index(ArgIdxOrResult::Argument(data.base), data.region_idx)
    }
}

pub type FunctionShapeInput<Kind = Generalized> = LifetimeProjection<'static, ArgIdx, Kind>;

impl<Kind: RegionIdxMarker> FunctionShapeInput<Kind> {
    #[must_use]
    pub fn to_function_shape_node(self) -> FunctionShapeNode<Kind> {
        self.with_base(ArgIdxOrResult::Argument(self.base))
    }

    #[must_use]
    pub fn mir_local(self) -> mir::Local {
        self.to_function_shape_node().mir_local()
    }
}

pub type FunctionShapeOutput<Kind = Generalized> =
    LifetimeProjection<'static, ArgIdxOrResult, Kind>;

/// Either an input or output in the shape of the function.
pub type FunctionShapeNode<Kind = Generalized> = LifetimeProjection<'static, ArgIdxOrResult, Kind>;

impl<Kind: RegionIdxMarker> From<FunctionShapeInput<Kind>> for FunctionShapeNode<Kind> {
    fn from(value: FunctionShapeInput<Kind>) -> Self {
        value.to_function_shape_node()
    }
}

impl<Kind: RegionIdxMarker> FunctionShapeNode<Kind> {
    #[must_use]
    pub fn mir_local(self) -> mir::Local {
        match self.base {
            ArgIdxOrResult::Argument(arg) => (*arg + 1).into(),
            ArgIdxOrResult::Result => mir::RETURN_PLACE,
        }
    }

    #[must_use]
    pub fn ty(self, sig: ty::FnSig<'_>) -> ty::Ty<'_> {
        match self.base {
            ArgIdxOrResult::Argument(arg) => sig.inputs()[*arg],
            ArgIdxOrResult::Result => sig.output(),
        }
    }
}

/// A bipartite graph describing the shape of a function. Note that *outputs*
/// include lifetime projections of nested lifetimes in the function arguments.
///
/// The `Kind` parameter distinguishes between shapes built from lifetime
/// projections ([`Region`], the default, used for call shapes) and generalized
/// lifetime projections ([`Generalized`], used for signature shapes).
#[derive(PartialEq, Eq, Clone, Debug, Hash)]
pub struct FunctionShape<Kind: RegionIdxMarker = Generalized> {
    inputs: Vec<FunctionShapeInput<Kind>>,
    outputs: Vec<FunctionShapeOutput<Kind>>,
    edges: BTreeSet<
        AbstractionBlockEdge<'static, FunctionShapeInput<Kind>, FunctionShapeOutput<Kind>>,
    >,
}

impl<Kind: RegionIdxMarker> FunctionShape<Kind> {
    pub fn edges(
        &self,
    ) -> impl Iterator<
        Item = AbstractionBlockEdge<'static, FunctionShapeInput<Kind>, FunctionShapeOutput<Kind>>,
    > + '_ {
        self.edges.iter().copied()
    }

    #[must_use]
    pub fn take_inputs_and_outputs(
        self,
    ) -> (
        Vec<FunctionShapeInput<Kind>>,
        Vec<FunctionShapeOutput<Kind>>,
    ) {
        (self.inputs, self.outputs)
    }

    /// Constructs a `FunctionShape` from explicit inputs, outputs, and edges.
    #[must_use]
    pub fn from_raw(
        inputs: Vec<(ArgIdx, usize)>,
        outputs: Vec<(ArgIdxOrResult, usize)>,
        edges: HashSet<((ArgIdx, usize), (ArgIdxOrResult, usize))>,
    ) -> Self {
        let inputs = inputs
            .into_iter()
            .map(|(base, region)| FunctionShapeInput::from_index(base, region.into()))
            .collect();
        let outputs = outputs
            .into_iter()
            .map(|(base, region)| FunctionShapeOutput::from_index(base, region.into()))
            .collect();
        let edges = edges
            .into_iter()
            .map(|((in_base, in_region), (out_base, out_region))| {
                AbstractionBlockEdge::new(
                    FunctionShapeInput::from_index(in_base, in_region.into()),
                    FunctionShapeOutput::from_index(out_base, out_region.into()),
                )
            })
            .collect();
        Self {
            inputs,
            outputs,
            edges,
        }
    }
}

impl FunctionShape {
    pub fn for_fn_call<'a, 'tcx: 'a>(
        call: DefinedFnCallWithCallTys<'tcx>,
        location: mir::Location,
        ctxt: impl HasBorrowCheckerCtxt<'a, 'tcx> + Copy,
    ) -> Result<Self, MakeFunctionShapeError> {
        Ok(FunctionShape::new(
            &DefinedFnCallShapeDataSource::new(call, location, ctxt)?,
            ctxt,
        ))
    }
}

impl FunctionShape<Generalized> {
    pub fn for_fn_sig<'tcx, Ctxt: HasTyCtxt<'tcx> + Copy>(
        def_id: DefId,
        ctxt: Ctxt,
    ) -> Result<Self, MakeFunctionShapeError>
    where
        PcgRegion<'tcx>: DisplayWithCtxt<Ctxt>,
    {
        FunctionData::new(def_id).shape(ctxt)
    }
}

#[derive(Copy, PartialEq, Eq, Clone, Debug, Hash)]
pub struct FunctionData<'tcx> {
    pub(crate) def_id: DefId,
    _marker: PhantomData<&'tcx ()>,
}

impl<'tcx, Ctxt: HasTyCtxt<'tcx>> DisplayWithCtxt<Ctxt> for FunctionData<'tcx> {
    fn display_output(&self, ctxt: Ctxt, _mode: OutputMode) -> DisplayOutput {
        ctxt.tcx().def_path_str(self.def_id).into()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MakeFunctionShapeError {
    ContainsAliasType,
    UnsupportedRustVersion,
    NoFunctionData,
}

impl<'tcx> FunctionData<'tcx> {
    #[must_use]
    pub fn new(def_id: DefId) -> Self {
        Self {
            def_id,
            _marker: PhantomData,
        }
    }

    #[must_use]
    pub fn identity_substs(self, tcx: ty::TyCtxt<'tcx>) -> GenericArgsRef<'tcx> {
        ty::GenericArgs::identity_for_item(tcx, self.def_id)
    }

    #[must_use]
    pub fn param_env(self, tcx: ty::TyCtxt<'tcx>) -> ty::ParamEnv<'tcx> {
        tcx.param_env(self.def_id)
    }

    #[must_use]
    pub fn def_id(self) -> DefId {
        self.def_id
    }

    pub(crate) fn shape_data_source(
        self,
        tcx: ty::TyCtxt<'tcx>,
    ) -> Result<DefinedFnSigShapeDataSource<'tcx>, MakeFunctionShapeError> {
        DefinedFnSigShapeDataSource::new(self.def_id, tcx)
    }

    pub fn shape<Ctxt: HasTyCtxt<'tcx> + Copy>(
        self,
        ctxt: Ctxt,
    ) -> Result<FunctionShape<Generalized>, MakeFunctionShapeError>
    where
        PcgRegion<'tcx>: DisplayWithCtxt<Ctxt>,
    {
        Ok(FunctionShape::new(
            &self.shape_data_source(ctxt.tcx())?,
            ctxt,
        ))
    }

    pub fn coupled_edges(
        self,
        tcx: ty::TyCtxt<'tcx>,
    ) -> Result<FunctionShapeCoupledEdges<Generalized>, CoupleAbstractionError> {
        let source = DefinedFnSigShapeDataSource::new(self.def_id, tcx)?;
        let shape = FunctionShape::new(&source, tcx);
        Ok(shape.coupled_edges())
    }
}

impl std::fmt::Display for ArgIdx {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "a{}", self.0)
    }
}

impl std::fmt::Display for ArgIdxOrResult {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ArgIdxOrResult::Argument(arg) => write!(f, "{arg}"),
            ArgIdxOrResult::Result => write!(f, "result"),
        }
    }
}
impl<Kind: RegionIdxMarker, Ctxt: Copy> DisplayWithCtxt<Ctxt> for FunctionShape<Kind>
where
    FunctionShapeInput<Kind>: DisplayWithCtxt<Ctxt>,
    FunctionShapeOutput<Kind>: DisplayWithCtxt<Ctxt>,
    AbstractionBlockEdge<'static, FunctionShapeInput<Kind>, FunctionShapeOutput<Kind>>:
        DisplayWithCtxt<Ctxt>,
{
    fn display_output(&self, ctxt: Ctxt, mode: OutputMode) -> DisplayOutput {
        DisplayOutput::Seq(vec![
            "Inputs: ".into(),
            self.inputs.display_output(ctxt, mode),
            "\nOutputs: ".into(),
            self.outputs.display_output(ctxt, mode),
            "\nEdges: ".into(),
            self.edges().collect::<Vec<_>>().display_output(ctxt, mode),
        ])
    }
}

impl<Kind: RegionIdxMarker> std::fmt::Display for FunctionShape<Kind> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        fn fmt_input<K: RegionIdxMarker>(
            f: &mut std::fmt::Formatter<'_>,
            input: &FunctionShapeInput<K>,
        ) -> std::fmt::Result {
            write!(f, "Arg({})↓{}", *input.base, input.region_idx.index())
        }

        fn fmt_output<K: RegionIdxMarker>(
            f: &mut std::fmt::Formatter<'_>,
            output: &FunctionShapeOutput<K>,
        ) -> std::fmt::Result {
            match output.base {
                ArgIdxOrResult::Argument(arg) => {
                    write!(f, "Arg({})↓{}", *arg, output.region_idx.index())
                }
                ArgIdxOrResult::Result => {
                    write!(f, "Result↓{}", output.region_idx.index())
                }
            }
        }

        write!(f, "Inputs: [")?;
        for (i, input) in self.inputs.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            fmt_input(f, input)?;
        }
        write!(f, "]\nOutputs: [")?;
        for (i, output) in self.outputs.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            fmt_output(f, output)?;
        }
        write!(f, "]\nEdges: [")?;
        for (i, edge) in self.edges.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            fmt_input(f, &edge.input)?;
            write!(f, " -> ")?;
            fmt_output(f, &edge.output)?;
        }
        write!(f, "]")
    }
}

impl<Kind: RegionIdxMarker> FunctionShape<Kind> {
    #[allow(unused)]
    pub(crate) fn is_specialization_of(&self, other: &Self) -> bool {
        self.edges.is_subset(&other.edges)
    }

    pub(crate) fn new<
        'tcx,
        Ctxt,
        ShapeData: FunctionShapeDataSource<'tcx, Ctxt, Lifetime: LifetimeKind<'tcx, IdxMarker = Kind>>,
    >(
        shape_data: &ShapeData,
        ctxt: Ctxt,
    ) -> Self
    where
        Ctxt: HasTyCtxt<'tcx>
            + Copy
            + ExtractRegionsCtxt<'tcx, ty::Ty<'tcx>, ShapeData::Lifetime>
            + LifetimeDataCtxt<'tcx, ShapeData::Lifetime>,
    {
        let mut shape: BTreeSet<
            AbstractionBlockEdge<'static, FunctionShapeInput<Kind>, FunctionShapeOutput<Kind>>,
        > = BTreeSet::default();
        let arg_projections = shape_data.input_arg_projections(ctxt);
        let result_projections = shape_data.result_projections(ctxt);
        let to_input =
            |pd: &ProjectionData<'tcx, ArgIdx, ShapeData::Lifetime>| -> FunctionShapeInput<Kind> {
                FunctionShapeInput::from_index(pd.base, pd.region_idx)
            };
        let to_output_from_arg =
            |pd: &ProjectionData<'tcx, ArgIdx, ShapeData::Lifetime>| -> FunctionShapeOutput<Kind> {
                FunctionShapeOutput::from_index(ArgIdxOrResult::Argument(pd.base), pd.region_idx)
            };
        let to_output = |pd: &ProjectionData<'tcx, ArgIdxOrResult, ShapeData::Lifetime>| -> FunctionShapeOutput<Kind> {
            FunctionShapeOutput::from_index(pd.base, pd.region_idx)
        };
        for input in &arg_projections {
            for output in &arg_projections {
                if ctxt.possibly_nested_under_mut(output.region, output.ty)
                    && shape_data.outlives(input.region, output.region, ctxt)
                {
                    tracing::debug!("{input} outlives {output}");
                    shape.insert(AbstractionBlockEdge::new(
                        to_input(input),
                        to_output_from_arg(output),
                    ));
                }
            }
            for rp in &result_projections {
                if shape_data.outlives(input.region, rp.region, ctxt) {
                    tracing::debug!("{input} outlives {rp}");
                    shape.insert(AbstractionBlockEdge::new(to_input(input), to_output(rp)));
                }
            }
        }

        let inputs = shape_data.inputs(ctxt);
        let outputs = shape_data.outputs(ctxt);
        FunctionShape {
            inputs,
            outputs,
            edges: shape,
        }
    }

    #[must_use]
    pub fn coupled_edges(&self) -> FunctionShapeCoupledEdges<Kind> {
        CoupledEdgesData::new(self.edges.iter().copied())
    }
}

pub type FunctionShapeCoupledEdges<Kind = Generalized> =
    CoupledEdgesData<FunctionShapeInput<Kind>, FunctionShapeOutput<Kind>>;

#[cfg(test)]
mod tests {
    use crate::rustc_interface::index::IndexVec;

    use super::*;

    #[test]
    fn test_max_function_shape() {
        // fn max<'a>(rx: &'a mut i32, ry: &'a mut i32) -> &'a mut i32

        let tick_a: PcgRegion = PcgRegion::RegionVid(0u32.into());
        #[derive(Clone, Copy)]
        struct TestCtxt(PcgRegion<'static>);

        impl ExtractRegionsCtxt<'static, ArgIdx, PcgRegion<'static>> for TestCtxt {
            fn extract_regions(
                self,
                _data: ArgIdx,
            ) -> IndexVec<LifetimeProjectionIdx<Region>, PcgRegion<'static>> {
                IndexVec::from_raw(vec![self.0])
            }
        }

        impl ExtractRegionsCtxt<'static, ArgIdxOrResult, PcgRegion<'static>> for TestCtxt {
            fn extract_regions(
                self,
                _data: ArgIdxOrResult,
            ) -> IndexVec<LifetimeProjectionIdx<Region>, PcgRegion<'static>> {
                IndexVec::from_raw(vec![self.0])
            }
        }

        impl DisplayWithCtxt<TestCtxt> for PcgRegion<'_> {
            fn display_output(&self, _ctxt: TestCtxt, _mode: OutputMode) -> DisplayOutput {
                format!("{self:?}").into()
            }
        }

        let rx = FunctionShapeInput::new(0.into(), tick_a, None, TestCtxt(tick_a)).unwrap();
        let ry = FunctionShapeInput::new(1.into(), tick_a, None, TestCtxt(tick_a)).unwrap();
        let result =
            FunctionShapeOutput::new(ArgIdxOrResult::Result, tick_a, None, TestCtxt(tick_a))
                .unwrap();
        let shape = FunctionShape {
            inputs: vec![rx, ry],
            outputs: vec![result],
            edges: BTreeSet::from([
                AbstractionBlockEdge::new(rx, result),
                AbstractionBlockEdge::new(ry, result),
            ]),
        };
        let coupled_edges = shape.coupled_edges();
        assert_eq!(coupled_edges.len(), 1);
        let edge = &coupled_edges.0[0];
        assert_eq!(edge.inputs(), &[rx, ry]);
        assert_eq!(edge.outputs(), &[result]);
    }
}
