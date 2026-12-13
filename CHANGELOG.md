# CHANGELOG

## [Unreleased]

### Added

- **`NonEmptyErrors` & `Validated` `Arbitrary` Shrinking**: Implemented `quickcheck::Arbitrary` (including `shrink`) for `NonEmptyErrors<E>` and added `shrink` for `Validated<T, E>` under the `quickcheck` feature, generating and shrinking multi-error values while preserving the non-empty error invariant.

### Changed

- **`Free::zip_with` Pure Right-Operand Short-Circuiting**: When `other` is `Pure`, `Free::zip_with` now maps `self` directly instead of constructing a `Zip` AST node, matching the existing `self` pure fast path.
- **`Free` & `TryProgram` Trampoline Dispatch**: `Free` evaluation dispatches `Node::Then` roots directly onto the trampoline stack without `to_any()` conversion and replaces the custom `unwrap_arc` helper with `Arc::unwrap_or_clone`; `TryProgram::try_run` returns `Node::Pure` roots directly without `into_any()` or stack allocation.
- **Internal Simplification & Module Consolidation**:
  - Unified `Choice::try_each` and `Choice::try_each_validated` via `try_each_with`; delegated `Choice::{iter, try_flatten, Default}` and `Validated::{map_err, unwrap_or, recover_with}` to existing primitives; simplified `Validated::FromIterator` to a single `Result<Vec<T>, NonEmptyErrors<E>>` accumulator and `TryProgram` `Drop` to reuse a single `pending` stack.
  - Consolidated `operational::{program, debug}` into `operational/{mod, eval}.rs`, `traits/{semigroup, monoid}` into `traits/mod.rs`, and `tests/context_error_tests.rs` into `src/error/mod.rs` unit tests; streamlined `benches/support/harness.rs` and repository configuration files (`Cargo.toml`, `clippy.toml`, `deny.toml`, `rustfmt.toml`, `book.toml`).

### Fixed

- **`serde` Feature `no_std` Compatibility**: Configured `serde` with `default-features = false` and `features = ["alloc", "derive"]`, and removed unused `serde/rc`, so `--no-default-features --features serde` compiles in `#![no_std]` environments.

## [0.22.0]

> **API Stability (0.22.0+):** This release completes the multi-release API surface consolidation (0.14.0–0.22.0). Starting with 0.22.0, no further sweeping API removals or big-bang breaking patches are planned.

### Changed

- **`Free` Direct Root Trampoline Dispatch**: `Free::run` and `Free::try_run` evaluate `Pure`/`Suspend` roots directly; other roots go through `into_any()`. Direct evaluation of `Pure` and `Suspend` roots avoids trampoline stack allocations, closure adapters, and `AnyValue` downcasting.
- **`Validated::map` & `bimap` Closure Bounds**: `map` and the value closure of `bimap` take `FnOnce` instead of `FnMut`, since each calls its closure at most once. Closures that move captured values, such as `move |n| (n, name)`, are now accepted. No breaking change.
- **Operational `Suspend` Node**: The node stores only the erased command runner; the per-command output continuation and its downcast were removed. Internal only; behavior is unchanged.
- **Internal Refactor**: `Operational` `Then` nodes store a non-empty prefix type (`Steps`) so an empty prefix is unrepresentable; `Choice::try_each_validated`, `monoid::combine_all`, and the `Free` debug spine counting were simplified. The `operational` module is split into the `operational/` directory with no public API change. Behavior is unchanged.

### Removed

- **Deprecated Validated & Free Combinators (Breaking)**: Removed `Validated::lift2`, `Validated::lift3`, and `Free::lift2`. Use `zip_with` / `zip_with3` method syntax. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).
- **`Validated::collect` & `Validated::sequence` (Breaking)**: Removed the inherent associated functions. Use `FromIterator` (`iter.into_iter().collect::<Validated<C, E>>()`) and `values.into_iter().collect::<Validated<Vec<_>, _>>().map(f)`. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).
- **Operational Standalone Functions (Breaking)**: Removed `operational::suspend` and `operational::try_suspend`. Use `Command::suspend` / `Command::try_suspend` or `Program::suspend` / `TryProgram::suspend`. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).
- **`ContextError::context_iter` (Breaking)**: Removed. Use `contexts().iter()`. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).
- **`error::context_fn` (Breaking)**: Removed, along with its `prelude::error` re-export. Use `with_context(e, c)` or `ContextError::new(e).with_context(c)`. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).
- **`Prism::set_with` & `Prism::modify_with` (Breaking)**: Removed. Use `set_always` / `modify_always` (or `set` / `modify`). Non-focus fields are no longer preserved by the prism; the whole variant payload is the focus. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).
- **`Choice::flatten` (Breaking)**: Removed. Use `try_flatten().ok()` or `try_flatten()` to keep the `ChoiceError`. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).
- **`datatypes::error` Module (Breaking)**: Removed the backward-compatibility alias. Use `rustica::datatypes::{ChoiceError, FreeError}` or `rustica::prelude::*`. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).
- **`validated::core` Module Path (Breaking)**: Made private without deprecation. A public module named `core` shadows the `core` crate under `use rustica::datatypes::validated::*`, so `core::mem::…` stops compiling; a deprecated module still shadows it. Use `rustica::datatypes::validated::{Validated, NonEmptyErrors}`. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).
- **`Program` Tuple Struct Replaced by Alias (Breaking)**: `Program<H, A>` is now `pub type Program<H, A> = TryProgram<H, A, Infallible>`. The `Program(..)` constructor, the public `.0` field, and the wrapper's forwarding methods and `Debug` impl were removed; `Program` exposes the same API through `TryProgram`. See [`MIGRATION_v0.22.0.md`](docs/migration/MIGRATION_v0.22.0.md).

### Fixed

- **`Free::map` Stack Safety on Suspend**: `Free::map` now delegates to `self.and_then(move |a| Free::pure(f(a)))` instead of nesting closures recursively inside `Node::Suspend`. Evaluating (`run`/`try_run`), dropping, and debugging deep `.map` chains on suspended effects (tested at 25,000 run and 50,000 drop levels) no longer overflows the call stack.
- **`Free` Zip Drop Stack Overflow**: `zip_with` and `apply` on non-pure operands now build a dedicated `Zip` AST node instead of capturing the right-hand computation in a continuation. Dropping deep right-nested `zip_with`/`apply` chains (tested at 50,000 levels) no longer overflows the stack. `Free` `Debug` output renders these nodes as `Zip(..)` instead of `Bind(..)`. No public API change. Deep ASTs captured inside user `and_then` continuations can still overflow on drop; see [`free.md`](docs/datatypes/free.md).

## [0.21.0]

### Changed

- **Lens & Prism `modify` Closure Signatures (Breaking)**: Changed transformation closure from `FnOnce(A) -> A` to `FnOnce(&A) -> A` across `Lens::modify`, `Lens::modify_always`, `Prism::modify`, `Prism::modify_always`, and `Prism::modify_with`. Eliminates mandatory focus cloning before closure invocation. Removes `A: Clone` bounds from `modify_always`/`modify_with` and relaxes `modify` bounds to `A: PartialEq`. See [`MIGRATION_v0.21.0.md`](docs/migration/MIGRATION_v0.21.0.md).
- **`Validated::collect` Parameter Bounds**: Generalized input parameter from `I: Iterator` to `I: IntoIterator`.
- **`NonEmptyErrors` `DerefMut` Implementation & Inherent Methods**: Implemented `core::ops::DerefMut<Target = [E]>` for `NonEmptyErrors<E>` and removed inherent `iter()` and `iter_mut()` methods in favor of slice deref coercion. See [`MIGRATION_v0.21.0.md`](docs/migration/MIGRATION_v0.21.0.md).
- **`Validated::recover_all_at_once` Callback (Breaking)**: Changed the callback input from `Vec<E>` to `NonEmptyErrors<E>` so the non-empty error invariant is preserved at the recovery boundary. See [`MIGRATION_v0.21.0.md`](docs/migration/MIGRATION_v0.21.0.md) for updating explicitly typed closures.
- **`Validated` Error Mapping**: `map_err` and `bimap` now map errors through `NonEmptyErrors` directly, preserving non-emptiness without reconstructing and revalidating the collection.
- **Operational Chain Performance**: Improved performance when composing longer chains.
- **`ContextError` Buffer & Accumulator Optimizations**: Preallocated capacity in `with_contexts` using `size_hint` and existing context length; pre-reversed contexts once at `context_accumulator` construction to eliminate runtime reversals; precalculated `String::with_capacity` in `error_chain` to avoid step-wise string reallocations.
- **Benchmark Suite ContextError Migration**: Renamed `lazy_error.rs` to `context_error.rs` and added benchmark cases covering `ContextError` allocation and context traversal.
- **`Validated` Allocation Optimizations**:
  - `Validated::collect`: Made value buffer reservation lazy upon encountering the first `Valid` item to eliminate transient memory churn on early error paths (`iter.size_hint().0` allocation wasted when result is `Invalid`); drops value accumulator immediately upon first error; moves first error buffer into `errors` without copying.
  - `NonEmptyErrors::from_first_and_iter`: Preallocated `Vec` capacity with `1 + lower` using `size_hint().0` to eliminate step-wise reallocations from capacity 4.
  - `Validated::zip_with3`: Replaced nested `zip` composition with direct pattern matching and single-pass error buffer reservation (`base.reserve(total - base.len())`), reducing multi-error combine reallocations to at most 1.
  - `NonEmptyErrors::combine_multiple`: Added internal helper for single-reallocation consolidation across multiple non-empty error collections.
  - Unified pairwise error combinations across `Semigroup for Validated`, `Validated::zip_with`, and `Validated::combine_errors` to delegate through `NonEmptyErrors::combine`.

### Deprecated

- **`Validated` Combinators**: Deprecated `Validated::lift2` and `Validated::lift3` in favor of direct method syntax (`v1.zip_with(v2, f)`, `v1.zip_with3(v2, v3, f)`).
- **`Free` Combinators**: Deprecated `Free::lift2` in favor of direct method syntax (`fa.zip_with(fb, f)`).
- **`Operational` Standalone Functions**: Deprecated standalone functions `operational::suspend` and `operational::try_suspend` in favor of `Command::suspend`/`try_suspend` or `Program::suspend`/`TryProgram::suspend`.
- **`ContextError` Accessors**: Deprecated `ContextError::context_iter` in favor of `contexts().iter()`.
- **`Validated::collect` & `Validated::sequence`**: Deprecated the inherent associated functions in favor of the `FromIterator` implementation (`iter.into_iter().collect::<Validated<C, E>>()`) and `values.into_iter().collect::<Validated<Vec<_>, _>>().map(f)`. Behavior is unchanged; the inherent `collect` now delegates to `FromIterator`.
- **`Prism::set_with` & `Prism::modify_with`**: Deprecated. Focus the whole variant payload and use `set_always` / `modify_always` (or `set` / `modify`) instead. Behavior is unchanged.
- **`Choice::flatten`**: Deprecated in favor of `try_flatten().ok()` or `try_flatten()` (which keeps the `ChoiceError`).
- **`error::context_fn`**: Deprecated in favor of `with_context` / `ContextError::new(e).with_context(c)`.
- **`datatypes::error` module**: Deprecated the backward-compatibility alias in favor of `rustica::datatypes::{ChoiceError, FreeError}` or `rustica::prelude::*`.

### Removed

- **`free::ContFn` (Breaking)**: Made the trampoline continuation alias private. Downstream code that names it must define a local alias or spell out the function type.
- **Deprecated Compatibility Accessors (Breaking)**: Removed `ContextError::{context, contexts_raw}` and `Lens::get`. Use `to_contexts()` / `contexts()` and `view(&s)` / `to_value(&s)`, respectively. See [`MIGRATION_v0.21.0.md`](docs/migration/MIGRATION_v0.21.0.md).
- **`Validated::recover_all` (Breaking)**: Removed because it stops at the first successful recovery and can discard remaining errors. Use `recover_all_at_once` to inspect all errors, `recover_with` for a fixed fallback, or `map_err` to transform errors while preserving the invalid result. See [`MIGRATION_v0.21.0.md`](docs/migration/MIGRATION_v0.21.0.md).

## [0.20.0]

### Added

- **`Choice` Indexing & Extension**: Implemented `core::ops::Index<usize>`, `Extend<T>`, and `Extend<&'a T>` for `Choice<T>`, enabling standard index access (`choice[0]`, `choice[1]`) and collection extension.
- **`NonEmptyErrors` Display & Error Trait**: Implemented `core::fmt::Display` (semicolon-delimited formatting) and `core::error::Error` for `NonEmptyErrors<E>`, providing standard error trait integration (`source() == None` as accumulated errors are peers).
- **`ContextError` Standard Getters**: Added `ContextError::contexts` (borrowed slice) and `ContextError::to_contexts` (cloned `Vec`) adhering to Rust API naming conventions.
- **Reference-First Optics & `C-CONV` Accessors**: Added `Lens::view` (`&A`), `Prism::preview` (`Option<&A>`), `Lens::to_value` (`A`), and `Prism::to_value` (`Option<A>`) providing zero-allocation borrowed inspection by default alongside explicit owned extraction.

### Changed

- **`no_std` Support**: Unconditional `#![no_std]` with `extern crate alloc`. Replaced internal `std::` paths with `core::` and `alloc::`. Direct zero-config interop with both `std` and `no_std` targets.
- **`ContextError::Display` & `error_chain()` Output (Breaking)**: `Display` and `error_chain()` format only the context chain (`ctx1 -> ctx2`), delegating root error presentation to `Error::source()` or `err.error()`.
- **`Lens` & `Prism` Reference-First Architecture (Breaking)**: Standardized `Lens<S, A, ViewFn, SetFn>` and `Prism<S, A, PreviewFn, ReviewFn>` on pure reference closures (`Fn(&S) -> &A` and `Fn(&S) -> Option<&A>`), eliminating `NoView`/`View<F>` wrappers and reducing type parameters to 4. Inherent zero-allocation short-circuiting in `set` and `modify` when `A: PartialEq`.
- **`Prism::then` Closure `Clone` Bounds (Breaking)**: Added `+ Clone` bounds to input functions and returned closures in `Prism::then`, matching `Lens::then` and ensuring composed prisms implement `Clone`.
- **`Validated::sequence` Collection Input**: Generalized input from `Vec<Self>` to generic `IntoIterator<Item = Self>`.

### Deprecated

- **`Validated::recover_all`**: Deprecated due to semantic conflict with applicative validation (short-circuits on first success, dropping other errors). Use `recover_all_at_once` or `recover_with`.
- **`ContextError::{context, contexts_raw}`**: Deprecated in favor of `to_contexts()` and `contexts()`.
- **`Lens::get`**: Deprecated in favor of `Lens::view(&s)` (zero-allocation borrowed access) or `Lens::to_value(&s)` (explicit owned extraction per `C-CONV`).

### Fixed

- **`Free::run` Command Move Optimization**: Passed owned commands directly to interpreter closures (`interp(cmd)`), eliminating redundant per-step clones on uniquely owned AST nodes.
- **Benchmark Suite Harness & Profiling**: Added cumulative heap allocation delta tracking (`bench_memory`) across `Free`, `Operational`, and `MonadComparison`; migrated benchmark depth arrays to `static` storage to satisfy CI quality gates; removed obsolete `SmallVec` 4/5-split benchmarks from `Validated`.
- **`Validated::collect` Redundant Allocation**: Guarded value accumulator to skip pushing valid items once an invalid result is encountered.
- **`Validated::recover_all_at_once` Allocation**: Replaced `errors.into_iter().collect()` with direct `errors.into_vec()`.
- **`Choice::combine` Simplification**: Simplified `Choice::combine` to `self.alternatives.extend(other)` via existing `IntoIterator`.
- **`repeat` Standard Library Unification**: Replaced manual duplication loop in `traits::monoid::repeat` with `core::iter::repeat_n` and `reduce`, maintaining optimal $n-1$ clone efficiency for $n \ge 1$ and $0$ for $n=0, 1$.
- **`BTreeMap::combine` Entry Optimization**: Applied `alloc::collections::btree_map::Entry` API in `BTreeMap::combine` to insert vacant keys in a single tree traversal.
- **Prelude Error Example**: The `prelude::error` quick-start example asserted against the deprecated `ContextError::context()`; it now uses the zero-allocation `ContextError::contexts()`.

### Removed

- **`Lens::iso_map` (Breaking)**: Removed `Lens::iso_map` as reference lenses borrow directly from `S` and cannot return borrowed references to newly computed values. Perform value transformations directly after calling `view(&s)` or `to_value(&s)`.
- **Deprecated Aliases (Breaking)**: Removed `fmap`, `bind`, `flat_map` across all datatypes (`Choice`, `Validated`, `Free`, `Program`, `TryProgram`), `Lens::fmap`, `Choice::{flatten_cloned, try_flatten_cloned}`, and `Validated::to_option`.
- **`async` Feature & Combinators (Breaking)**: Removed `async` feature, `Validated::{map_async, map_err_async, and_then_async}`, and `tokio` dev-dependency. Use native `match` / `async`/`await`.
- **`HashMap` / `HashSet` Semigroup (Breaking)**: Removed `Semigroup for HashMap` and `Semigroup for HashSet` for pure `no_std` compliance. Migrate to `BTreeMap` / `BTreeSet` or local wrappers (see [`MIGRATION_v0.20.0.md`](MIGRATION_v0.20.0.md)).

## Archive

- [0.10.0 - 0.19.0](docs/archive/changelog/0.10.0-0.19.0.md)
- [0.1.0 - 0.9.0](docs/archive/changelog/0.1.0-0.9.0.md)
