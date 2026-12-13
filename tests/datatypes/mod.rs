use std::cell::Cell;

thread_local! {
    static CLONES: Cell<usize> = const { Cell::new(0) };
}

#[derive(PartialEq, Eq, Debug)]
pub struct Tracked(pub u32);

impl Clone for Tracked {
    fn clone(&self) -> Self {
        CLONES.with(|c| c.set(c.get() + 1));
        Self(self.0)
    }
}

pub fn count_clones<R>(f: impl FnOnce() -> R) -> (R, usize) {
    let before = CLONES.with(Cell::get);
    let r = f();
    (r, CLONES.with(Cell::get) - before)
}

pub mod test_lens;
pub mod test_prism;
pub mod test_validated_glob_import;
