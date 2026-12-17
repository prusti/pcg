#![feature(rustc_private)]

use pcg::{
    borrow_pcg::{
        action::BorrowPcgActionKind,
        edge::kind::BorrowPcgEdgeKind,
        state::BorrowsState,
        unblock_graph::{BorrowPcgUnblockAction, UnblockGraph},
    },
    pcg::{CapabilityKind, EvalStmtPhase},
    results::PcgBasicBlock,
    rustc_interface::middle::mir::START_BLOCK,
    utils::{HasPlace, Place, maybe_old::MaybeLabelledPlace},
};
use pcg_tests::{BodySelector, run_pcg_on_str};

fn check_borrows<const N: usize>(
    input: &str,
    names: [&'static str; N],
    check: for<'tcx> fn(&PcgBasicBlock<'_, 'tcx>, [Place<'tcx>; N]),
) {
    run_pcg_on_str(
        input,
        BodySelector::FirstFunction,
        true,
        move |mut analysis| {
            let ctxt = analysis.ctxt();
            let locals = names.map(|name| ctxt.local_place(name).unwrap());
            let block = analysis.get_all_for_bb(START_BLOCK).unwrap().unwrap();
            check(&block, locals);
        },
    );
}

fn state_after_borrow<'block, 'a, 'tcx: 'a>(
    block: &'block PcgBasicBlock<'a, 'tcx>,
    assigned: Place<'tcx>,
) -> Option<&'block BorrowsState<'a, 'tcx>> {
    block
        .statements
        .iter()
        .map(|stmt| stmt.states[EvalStmtPhase::PostMain].borrow_pcg())
        .find(|state| {
            state.graph().edges().any(|edge| {
                matches!(edge.kind(), BorrowPcgEdgeKind::Borrow(borrow)
                    if borrow.assigned_ref().as_current_place() == Some(assigned))
            })
        })
}

fn mutable_borrow<'tcx>(
    action: BorrowPcgUnblockAction<'tcx>,
) -> Option<(MaybeLabelledPlace<'tcx>, MaybeLabelledPlace<'tcx>)> {
    match action.edge().kind() {
        BorrowPcgEdgeKind::Borrow(borrow) if borrow.is_mut() => {
            Some((borrow.assigned_ref(), borrow.blocked_place()))
        }
        _ => None,
    }
}

fn removed_mutable_borrows<'tcx>(
    block: &PcgBasicBlock<'_, 'tcx>,
) -> Vec<(MaybeLabelledPlace<'tcx>, MaybeLabelledPlace<'tcx>)> {
    block
        .statements
        .iter()
        .flat_map(|stmt| {
            EvalStmtPhase::phases()
                .into_iter()
                .flat_map(|phase| stmt.actions(phase).borrow_pcg_unblock_actions())
        })
        .filter_map(mutable_borrow)
        .collect()
}

#[test]
fn nested_mutable_borrows_end_child_first() {
    let input = r#"
        struct D<'a>(&'a i32);
        fn example(value: &i32) {
            let mut a = D(value);
            let mut b = &mut a;
            let mut c = &mut b;
            let _d = &mut c;
        }
    "#;
    check_borrows(input, ["a", "b", "c", "_d"], |block, [a, b, c, d]| {
        let mut removed = removed_mutable_borrows(block);
        removed.retain(|(assigned, _)| [b, c, d].contains(&assigned.place()));
        assert_eq!(
            removed,
            [(d, c), (c, b), (b, a)].map(|(r, p)| (r.into(), p.into()))
        );

        // Even the first reference released keeps its capability until
        // the whole chain has been removed.
        let mut parent_removed = false;
        let mut child_weakenings = 0;
        for stmt in &block.statements {
            for phase in EvalStmtPhase::phases() {
                for action in stmt.actions(phase).borrow_pcg_actions().actions() {
                    match action.kind() {
                        BorrowPcgActionKind::RemoveEdge(edge)
                            if matches!(edge.kind(), BorrowPcgEdgeKind::Borrow(borrow)
                                if borrow.assigned_ref().as_current_place() == Some(b)) =>
                        {
                            parent_removed = true;
                        }
                        BorrowPcgActionKind::Weaken(weaken) if weaken.place() == d => {
                            assert!(parent_removed);
                            assert_eq!(weaken.to_cap(), Some(CapabilityKind::ShallowExclusive));
                            child_weakenings += 1;
                        }
                        _ => {}
                    }
                }
            }
        }
        assert_eq!(child_weakenings, 1);
    });
}

#[test]
fn borrowing_a_reassigned_reference_does_not_block_its_old_value() {
    let input = r#"
        fn example(mut first: i32, mut second: i32) {
            let mut b = &mut first;
            let old = b;
            b = &mut second;
            let c = &mut b;
            *old = 1;
            first = 2;
            **c = 3;
        }
    "#;
    check_borrows(input, ["first", "b", "c"], |block, [first, b, c]| {
        let graph = state_after_borrow(block, c).unwrap().graph();
        let old = graph
            .edges()
            .find_map(|edge| match edge.kind() {
                BorrowPcgEdgeKind::Borrow(borrow)
                    if borrow.blocked_place().as_current_place() == Some(first) =>
                {
                    Some(borrow.assigned_ref())
                }
                _ => None,
            })
            .unwrap();
        assert_eq!(old.place(), b);
        assert!(old.is_old());
        let mut removed = removed_mutable_borrows(block);
        removed.retain(|(_, p)| [first, b].contains(&p.place()));
        assert_eq!(removed, [(old, first.into()), (c.into(), b.into())]);
    });
}

#[test]
fn reborrow_after_call_uses_the_same_place_across_projection_snapshots() {
    let input = include_str!("../../test-files/107_swap2.rs");
    run_pcg_on_str(
        input,
        BodySelector::DefPath("client"),
        true,
        |mut analysis| {
            let ctxt = analysis.ctxt();
            let [s, x, z] = ["s", "x", "z"].map(|name| ctxt.local_place(name).unwrap());
            let blocks = analysis.results_for_all_blocks().unwrap();
            let (block, state) = blocks
                .iter()
                .flatten()
                .find_map(|block| Some((block, state_after_borrow(block, z)?)))
                .unwrap();

            // The earlier reborrow through x labelled its projection before the
            // call. The flow created by z starts at a later snapshot of x.
            let unblocking = UnblockGraph::for_node(s, state, ctxt)
                .actions(ctxt)
                .unwrap();
            let expected = [(z.into(), x.into()), (x.into(), s.into())];
            for mut removed in [
                unblocking.into_iter().filter_map(mutable_borrow).collect(),
                removed_mutable_borrows(block),
            ] {
                removed.retain(|(assigned, _)| [x, z].contains(&assigned.place()));
                assert_eq!(removed, expected);
            }
        },
    );
}
