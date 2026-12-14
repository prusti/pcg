use crate::{
    PcgCtxtCreator,
    borrow_pcg::edge::kind::BorrowPcgEdgeKind,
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
            let [parent, child] = ["y", "z"].map(|name| ctxt.local_place(name).unwrap());
            let assignment = ctxt.body().basic_blocks[START_BLOCK]
                .statements
                .iter()
                .position(|stmt| {
                    matches!(&stmt.kind, StatementKind::Assign(pair) if pair.0 == child.to_rust_place(ctxt))
                })
                .unwrap();
            let block = analysis.get_all_for_bb(START_BLOCK).unwrap().unwrap();
            let state = &block.statements[assignment].states[EvalStmtPhase::PostMain];
            let mut graph = state.borrow_pcg().graph().clone();

            // Reproduce the intermediate packing state in which both
            // lifetime projections are leaves but z still owns y.
            graph
                .edges
                .retain(|edge, _| matches!(edge, BorrowPcgEdgeKind::Borrow(_)));
            for expected in [child, parent] {
                let leaves = graph.frozen_graph().leaf_edges(ctxt);
                let [leaf] = leaves.as_slice() else {
                    panic!("Expected a single removable borrow, got {leaves:?}");
                };
                let BorrowPcgEdgeKind::Borrow(borrow) = leaf.kind else {
                    unreachable!()
                };
                assert_eq!(borrow.assigned_ref().as_current_place(), Some(expected));
                let kind = leaf.kind.clone();
                graph.remove(&kind).unwrap();
            }
            assert!(graph.edges.is_empty());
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
