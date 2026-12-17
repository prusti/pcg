#![feature(rustc_private)]

use pcg::{
    borrow_pcg::{action::BorrowPcgActionKind, edge::kind::BorrowPcgEdgeKind},
    pcg::{CapabilityKind, EvalStmtPhase},
    rustc_interface::middle::mir::{StatementKind, TerminatorKind},
};
use pcg_tests::{BodySelector, run_pcg_on_str};

#[test]
fn retain_field_permission_until_parent_collapses() {
    // The sibling borrow keeps the outer expansion open across the end of
    // packing, regardless of which leaf edge is removed first.
    let input = r#"
        struct List<T> { head: T }
        struct Iter<T>(List<T>, bool);

        fn replace<T>(iter: &mut Iter<T>, next: T) {
            let flag = &mut iter.1;
            iter.0.head = next;
            *flag = true;
        }
    "#;
    run_pcg_on_str(input, BodySelector::FirstFunction, true, |mut analysis| {
        let ctxt = analysis.ctxt();
        let iter = ctxt.local_place("iter").unwrap();
        let wrapper = iter.project_deref(ctxt);
        let list = wrapper.expand_field(None, ctxt).unwrap()[0];
        let head = list.expand_field(None, ctxt).unwrap()[0];
        let target = head.to_rust_place(ctxt);
        let (block, assignment) = ctxt
            .body()
            .basic_blocks
            .iter_enumerated()
            .filter(|(_, data)| !data.is_cleanup)
            .find_map(|(block, data)| {
                let index = data.statements.iter().position(|stmt| {
                    matches!(&stmt.kind, StatementKind::Assign(assign) if assign.0 == target)
                })?;
                Some((block, index))
            })
            .expect("replacement of iter.0.head");
        let statements = std::iter::successors(Some(block), |&block| {
            match &ctxt.body()[block].terminator().kind {
                TerminatorKind::Drop { target, .. } | TerminatorKind::Goto { target } => {
                    Some(*target)
                }
                TerminatorKind::Return => None,
                other => panic!("unexpected terminator after replacement: {other:?}"),
            }
        })
        .flat_map(|block| analysis.get_all_for_bb(block).unwrap().unwrap().statements)
        .skip(assignment + 1)
        .collect::<Vec<_>>();
        let mut folds = Vec::new();
        let mut after_projection_death = None;
        for stmt in &statements {
            for phase in EvalStmtPhase::phases() {
                let actions = stmt.actions(phase).borrow_pcg_actions();
                for action in actions.actions() {
                    if let BorrowPcgActionKind::Weaken(weaken) = action.kind() {
                        assert_ne!(
                            weaken.place(),
                            list,
                            "premature weaken at {:?}",
                            stmt.location
                        );
                    }
                    let BorrowPcgActionKind::RemoveEdge(edge) = action.kind() else {
                        continue;
                    };
                    match edge.kind() {
                        BorrowPcgEdgeKind::BorrowPcgExpansion(expansion) => {
                            if let Some(base) = expansion.base().as_current_place()
                                && (base == list || base == wrapper)
                            {
                                folds.push(base);
                            }
                        }
                        BorrowPcgEdgeKind::BorrowFlow(flow)
                            if flow.short().base().as_current_place() == Some(list) =>
                        {
                            let projection = flow.short().into();
                            assert!(ctxt.borrow_checker().is_dead(projection, stmt.location));
                            after_projection_death = Some(&stmt.states[phase]);
                        }
                        _ => {}
                    }
                }
            }
        }
        assert_eq!(folds, [list, wrapper]);
        let state =
            after_projection_death.expect("removal of a flow into iter.0's dead projection");
        assert_eq!(state.place_capability(head, ctxt), None);
        assert_eq!(
            state.place_capability(list, ctxt),
            Some(CapabilityKind::Exclusive)
        );
        let final_state = &statements.last().unwrap().states[EvalStmtPhase::PostMain];
        assert_eq!(
            final_state.place_capability(iter, ctxt),
            Some(CapabilityKind::ShallowExclusive)
        );
        for place in [head, list, wrapper] {
            assert_eq!(final_state.place_capability(place, ctxt), None);
        }
    });
}
