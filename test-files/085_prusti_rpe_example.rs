fn f<T>(pair: (T, T)) {
    // ~PCG: bb0[3] pre_operands: Expand(_1, _1.0, E)
    // Removing the lifetime projection expansion after moving pair.0
    // must preserve the initialized pair.1 for its drop.
    // ~PCG: bb0[3] pre_operands: Weaken pair.1 from E to W
    let fst = pair.0;
}

fn main(){

}
