//! Data structures and algorithms related to [`UnblockGraph`].
use std::marker::PhantomData;

use derive_more::From;
use petgraph::{algo::toposort, graph::DiGraph};

use crate::{
    borrow_pcg::{
        borrow_pcg_edge::{BlockedNode, BorrowPcgEdge, BorrowPcgEdgeLike},
        state::BorrowsState,
    },
    error::PcgInternalError,
    utils::{CompilerCtxt, HasBorrowCheckerCtxt, data_structures::HashMap},
};

type UnblockEdge<'tcx> = BorrowPcgEdge<'tcx>;

/// A subgraph of the Borrow PCG including the edges that should be removed
/// in order to unblock a given node.
#[derive(Clone, Debug)]
pub struct UnblockGraph<'tcx, Edge = UnblockEdge<'tcx>> {
    /// Each arc points from a PCG edge to one that must be removed after it.
    dependencies: DiGraph<Edge, ()>,
    _marker: PhantomData<&'tcx ()>,
}

/// An action that removes an edge from the Borrow PCG
#[derive(Clone, Debug, Eq, PartialEq, From)]
pub struct BorrowPcgUnblockAction<'tcx, Edge = BorrowPcgEdge<'tcx>> {
    pub(super) edge: Edge,
    _marker: PhantomData<&'tcx ()>,
}

impl<Edge> BorrowPcgUnblockAction<'_, Edge> {
    pub fn new(edge: Edge) -> Self {
        Self {
            edge,
            _marker: PhantomData,
        }
    }
    pub fn edge(&self) -> &Edge {
        &self.edge
    }
}

impl<'tcx, Edge: std::fmt::Debug + Clone> UnblockGraph<'tcx, Edge> {
    /// Returns the actions in removal dependency order.
    pub fn actions<'a, Ctxt: HasBorrowCheckerCtxt<'a, 'tcx>>(
        self,
        _ctxt: Ctxt,
    ) -> Result<Vec<BorrowPcgUnblockAction<'tcx, Edge>>, PcgInternalError>
    where
        'tcx: 'a,
    {
        let order = toposort(&self.dependencies, None).map_err(|cycle| {
            PcgInternalError::new(format!(
                "Cyclic removal dependency involving {:?}",
                self.dependencies[cycle.node_id()]
            ))
        })?;
        Ok(order
            .into_iter()
            .map(|id| BorrowPcgUnblockAction::new(self.dependencies[id].clone()))
            .collect())
    }
}

impl<'tcx> UnblockGraph<'tcx> {
    pub fn for_node(
        node: impl Into<BlockedNode<'tcx>>,
        state: &BorrowsState<'_, 'tcx>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Self {
        Self::for_nodes([node], state, ctxt)
    }

    pub fn for_nodes(
        nodes: impl IntoIterator<Item = impl Into<BlockedNode<'tcx>>>,
        state: &BorrowsState<'_, 'tcx>,
        ctxt: CompilerCtxt<'_, 'tcx>,
    ) -> Self {
        let graph = state.graph().frozen_graph();
        let mut dependencies = DiGraph::new();
        let mut indices = HashMap::default();
        let mut pending = nodes
            .into_iter()
            .flat_map(|node| graph.get_edges_blocking(node.into(), ctxt))
            .map(|edge| (edge, None))
            .collect::<Vec<_>>();
        while let Some((edge, dependent)) = pending.pop() {
            let id = *indices.entry(edge).or_insert_with(|| {
                let id = dependencies.add_node(edge.to_owned_edge());
                pending.extend(
                    graph
                        .removal_predecessors(edge.kind, ctxt)
                        .map(|predecessor| (predecessor, Some(id))),
                );
                id
            });
            if let Some(dependent) = dependent {
                dependencies.add_edge(id, dependent, ());
            }
        }
        Self {
            dependencies,
            _marker: PhantomData,
        }
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.dependencies.node_count() == 0
    }

    pub(crate) fn edges(&self) -> impl Iterator<Item = &UnblockEdge<'tcx>> {
        self.dependencies.node_weights()
    }
}
