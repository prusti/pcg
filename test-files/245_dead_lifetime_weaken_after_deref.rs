// Collapsing the dereference restores E on x. Its dead lifetime projection
// then causes a single weakening to e.
fn write_inner<'a, 'b>(x: &'a mut &'b mut i32) {
    // PCG: bb0[1] pre_operands: Weaken x from E to e
    // ~PCG: bb0[1] pre_operands: Weaken x from e to W
    **x = 5;
}

// Removing `{x} -> {*x}` labels `*x` (Collapse), which also labels the target
// of the expansion of the lifetime projection of `x`. That expansion is then
// removed with its labelled target.
fn read_inner(x: &mut &mut i32) -> i32 {
    // PCG: bb0[1] pre_operands: Remove Edge {x↓'?5} -> {*x before bb0[1]:PreOperands↓'?5}
    // ~PCG: bb0[1] pre_operands: Remove Edge {x↓'?5} -> {*x↓'?5}
    **x
}

fn main() {}
