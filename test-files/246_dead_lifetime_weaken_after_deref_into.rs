// The borrowed referent must keep E until the dereference collapses.
// Only the owned reference weakens to e.
fn triple<'a, 'b, 'c>(x: &'a mut &'b mut &'c mut i32) {
    // PCG: bb0[1] pre_operands: Weaken x from E to e
    // ~PCG: bb0[1] pre_operands: Weaken *x from E to e
    // ~PCG: bb0[1] pre_operands: Weaken *x from E to W
    ***x = 9;
}

struct Holder<'b> {
    r: &'b mut i32,
}

fn through_struct<'a, 'b>(h: &'a mut Holder<'b>) {
    // PCG: bb0[1] pre_operands: Weaken h from E to e
    // ~PCG: bb0[1] pre_operands: Weaken *h from E to e
    // ~PCG: bb0[1] pre_operands: Weaken *h from E to W
    *h.r = 3;
}

fn main() {}
