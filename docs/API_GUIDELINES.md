# Rustica API Guidelines: Naming and Receiver Conventions

Method naming conventions and receiver standards for Rustica, aligning the [Rust API Guidelines](https://rust-lang.github.io/api-guidelines/) with functional and persistent data structure semantics.

---

## 1. Governing API Laws

1. **Rust API Guidelines Baseline:** Rustica follows the [Rust API Guidelines](https://rust-lang.github.io/api-guidelines/) for conversions (`C-CONV`: `as_*` borrowed view, `to_*` cloned/allocated owned, `into_*` move-consuming), getters (`C-GETTER`: omit `get_` prefix via `field(&self)` / `field_mut(&mut self)`, reserving `get` / `try_get` for key/index, atomic, or fallible lookups), iterators (`C-ITER`: `iter` / `iter_mut` / `into_iter`), and predicates (`C-PREDICATE`: `&self` with `is_*` / `has_*` / `can_*` / `contains`).
2. **Least-Privilege Receiver & Zero-Unnecessary-Clone Law:**
   - `&self`: pure inspection, queries, borrowed views (`as_*`), and cloned conversions (`to_*`), without forcing unnecessary `Clone` bounds.
   - `&mut self`: in-place mutation and buffer reuse.
   - `self`: ownership transfer (`into_*`), structural transforms (`try_flatten`, `filter`), repeated combining (`repeat(value, n)`), and single-shot consumption — avoiding trailing `.clone()` and `T: Clone` bounds.

---

## 2. Rustica-Specific Deltas and Contracts

- **Builders & Setters (`C-BUILDER`):**
  - `with_*` (`mut self -> Self`): consuming builder chaining (e.g., `ContextError::with_context`).
  - `set_*` (`&mut self -> ()`): in-place field mutators (e.g., `Configuration::set_timeout`).
  - `&mut self -> &mut Self`: reserved for large buffers or FFI assemblers.
- **Domain Iterators:** `iter_errors(&self) -> core::slice::Iter<'_, E>`, `iter_errors_mut(&mut self) -> core::slice::IterMut<'_, E>`.
- **Execution Runners vs. Getters:** Evaluation triggers use `run` / `try_run` (never `get` / `try_get`):
  - *Single-shot (`self`):* `Program::run(self, handler: &mut H) -> A`, `TryProgram::try_run(self, handler: &mut H) -> Result<A, E>`.
  - *Multi-shot exception (`&self`):* `Free::run(&self, interp: Interp) -> A`, `Free::try_run(&self, interp: Interp) -> Result<A, FreeError<E>>` when wrapped in `Arc<dyn Fn...>` for continuation reuse; must document receiver rationale under **Receiver Semantics** in rustdoc.
- **Optics (`Lens`, `Prism`):**
  - Access and updates borrow `&self` (`Lens::view(&self, source: &S) -> &A`, `Lens::to_value(&self, source: &S) -> A`, `Lens::set(&self, source: S, value: A) -> S`).
  - Composition transfers unboxed closures via `self` (`Lens::then(self, other: Lens<A, B>) -> Lens<S, B>`).
  - `modify` requires `A: PartialEq` and accepts `FnOnce(&A) -> A`.
  - Omit `PartialEq` derive (closures lack mathematical equality) and provide manual `Debug` formatting.
