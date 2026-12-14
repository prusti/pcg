use crate::{
    PcgCtxtCreator,
    borrow_pcg::{
        borrow_pcg_edge::BorrowPcgEdgeLike, edge::kind::BorrowPcgEdgeKind, state::BorrowsState,
        unblock_graph::UnblockGraph,
    },
    pcg::EvalStmtPhase,
    run_pcg,
    rustc_interface::{
        borrowck::{ConsumerOptions, get_bodies_with_borrowck_facts},
        driver::{Callbacks, Compilation, run_compiler},
        interface::interface::Compiler,
        middle::{
            mir::{START_BLOCK, StatementKind},
            ty::TyCtxt,
        },
    },
};

#[test]
fn nested_borrow_blocks_parent_after_projection_flows_expire() {
    struct CheckLeaves;

    impl Callbacks for CheckLeaves {
        fn after_expansion(&mut self, _: &Compiler, tcx: TyCtxt<'_>) -> Compilation {
            let def_id = tcx.hir_body_owners().next().unwrap();
            let bodies =
                get_bodies_with_borrowck_facts(tcx, def_id, ConsumerOptions::PoloniusInputFacts);
            let (_, body) = bodies.into_iter().find(|(id, _)| *id == def_id).unwrap();
            let creator = PcgCtxtCreator::new(tcx);
            let mut analysis = run_pcg(creator.new_nll_ctxt(&body));
            let ctxt = analysis.ctxt();
            let [root, parent, child] = ["x", "y", "z"].map(|name| ctxt.local_place(name).unwrap());
            let assignment = ctxt.body().basic_blocks[START_BLOCK]
                .statements
                .iter()
                .position(|stmt| {
                    matches!(&stmt.kind, StatementKind::Assign(pair) if pair.0 == child.to_rust_place(ctxt))
                })
                .unwrap();
            let block = analysis.get_all_for_bb(START_BLOCK).unwrap().unwrap();
            let state = &block.statements[assignment].states[EvalStmtPhase::PostMain];

            // Reproduce the intermediate packing state in which both
            // lifetime projections are leaves but z still holds the capability to y.
            let mut borrows = BorrowsState::default();
            for edge in state.borrow_pcg().graph().edges() {
                if matches!(edge.kind, BorrowPcgEdgeKind::Borrow(_)) {
                    borrows.graph.insert(edge.to_owned_edge(), ctxt);
                }
            }
            assert_eq!(borrows.graph().frozen_graph().leaf_edges(ctxt).len(), 2);
            let actions = UnblockGraph::for_node(root, &borrows, ctxt)
                .actions(ctxt)
                .unwrap();
            let [end_child, end_parent] = actions.as_slice() else {
                panic!("Expected both borrows to be removed, got {actions:?}");
            };
            for (expected, action) in [(child, end_child), (parent, end_parent)] {
                let candidates = borrows.graph().frozen_graph().removable_edges(ctxt);
                let [leaf] = candidates.as_slice() else {
                    panic!("Expected a single removable borrow, got {candidates:?}");
                };
                let BorrowPcgEdgeKind::Borrow(borrow) = leaf.kind else {
                    unreachable!()
                };
                assert_eq!(borrow.assigned_ref().as_current_place(), Some(expected));
                assert_eq!(leaf.kind, action.edge().kind());
                borrows.graph.remove(action.edge().kind()).unwrap();
            }
            assert!(borrows.graph().edges().next().is_none());
            Compilation::Stop
        }
    }

    run_compiler(
        &[
            "rustc".into(),
            "test-files/060_pointer_reborrow_nested.rs".into(),
            "--cap-lints=allow".into(),
        ],
        &mut CheckLeaves,
    );
}
