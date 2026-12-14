#![feature(rustc_private)]

use pcg::{
    borrow_pcg::{edge::kind::BorrowPcgEdgeKind, graph::BorrowsGraph},
    pcg::EvalStmtPhase,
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

fn graph_after_borrow<'graph, 'tcx>(
    block: &'graph PcgBasicBlock<'_, 'tcx>,
    assigned: Place<'tcx>,
) -> &'graph BorrowsGraph<'tcx> {
    block
        .statements
        .iter()
        .map(|stmt| stmt.states[EvalStmtPhase::PostMain].borrow_pcg().graph())
        .find(|graph| {
            graph.edges().any(|edge| {
                matches!(edge.kind(), BorrowPcgEdgeKind::Borrow(borrow)
                    if borrow.assigned_ref().as_current_place() == Some(assigned))
            })
        })
        .unwrap()
}

fn removed_mutable_borrows<'tcx>(
    block: &PcgBasicBlock<'_, 'tcx>,
) -> Vec<(MaybeLabelledPlace<'tcx>, MaybeLabelledPlace<'tcx>)> {
    let mut removed = Vec::new();
    for stmt in &block.statements {
        for phase in EvalStmtPhase::phases() {
            for action in stmt.actions(phase).borrow_pcg_unblock_actions() {
                if let BorrowPcgEdgeKind::Borrow(borrow) = action.edge().kind()
                    && borrow.is_mut()
                {
                    removed.push((borrow.assigned_ref(), borrow.blocked_place()));
                }
            }
        }
    }
    removed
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
        let graph = graph_after_borrow(block, c);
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
