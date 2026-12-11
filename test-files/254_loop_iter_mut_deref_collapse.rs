// When a dereferenced struct is collapsed before a loop over `&mut field`,
// `get_borrow_roots` must not stop at collapsed field projections that are no
// longer in the owned PCG or borrow graph.

struct BindingInfo<'a> {
    ast: &'a i32,
    style: u32,
}

struct VariantInfo<'a> {
    bindings: Vec<BindingInfo<'a>>,
}

impl<'a> VariantInfo<'a> {
    fn bind_with<F>(&mut self, mut f: F) -> &mut Self
    where
        F: FnMut(&BindingInfo<'_>) -> u32,
    {
        for binding in &mut self.bindings {
            binding.style = f(binding);
        }
        self
    }
}

struct Field<'a> {
    ast: &'a i32,
}

struct Container<'a> {
    original: &'a i32,
    data: Vec<Field<'a>>,
}

fn check_transparent<'a>(cont: &mut Container<'a>) -> Option<&'a i32> {
    let mut found = None;
    for field in &mut cont.data {
        found = Some(field);
    }
    match found {
        Some(f) => Some(f.ast),
        None => Some(cont.original),
    }
}

fn main() {
    let n = 0;
    let mut v = VariantInfo {
        bindings: vec![BindingInfo { ast: &n, style: 0 }],
    };
    let _ = v.bind_with(|b| *b.ast as u32);

    let mut c = Container {
        original: &n,
        data: vec![Field { ast: &n }],
    };
    let _ = check_transparent(&mut c);
}
