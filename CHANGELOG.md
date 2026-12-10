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

## [0.19.0]

### Added

- **Inherent `map` & `and_then` on Operational Monads**: Added inherent `map` and `and_then` on `Program` and `TryProgram` matching standard Rust monadic chaining conventions.
- **`Free` Primary `map` & `and_then`**: Elevated `map` and `and_then` to primary inherent methods on `Free`.
- **`Free` Structural `Then` AST Node**: Added explicit `Node::Then` variant and `then()` constructor for structural AST sequencing instead of closure capture.
- **`Free` Inspectability Accessors**: Added `Free::is_then`, `Free::as_then`, and `Free::as_suspend`, completing structural inspection alongside `is_pure`, `is_suspend`, `is_bind`, and `as_pure`.
- **Const Evaluation on `Free` Accessors**: Restored `pub const fn` on `Free::is_pure`, `Free::is_suspend`, `Free::is_bind`, `Free::is_then`, `Free::as_pure`, and `Free::as_suspend`.
- **`const fn` on Inherent Accessors**: Marked `Choice::alternatives`, `NonEmptyErrors::as_slice`, `NonEmptyErrors::len`, `Validated::error_slice`, and `ContextError::contexts_raw` as `pub const fn`.
- **`repr(transparent)` on `Free` and `TryProgram`**: Applied `#[repr(transparent)]` to `Free<F, A>` and `TryProgram<H, A, E>`, specifying layout identity with their single inner field.
- **`Lens` Inherent `iso_map`**: Added inherent `Lens::iso_map` for bidirectional type transformations.

### Changed

- **`Free<F, A>` Public Representation (Breaking)**: Converted `Free` from `pub enum` to opaque `struct Free<F, A>` backed by private `Node`. Replaced pattern matching on `Pure`, `Suspend`, and `Bind` with constructors (`pure`, `suspend`, `suspend_with`) and accessors (`is_pure`, `is_suspend`, `is_bind`, `is_then`, `as_pure`, `as_suspend`, `as_then`).
- **`Free::then` Pure Short-Circuiting**: `Pure(_).then(next)` short-circuits directly to `next` without allocating an intermediate `Then` node.
- **`Free::into_any` Internalization (Breaking)**: Made `Free::into_any` private with an $O(1)$ fast-path clone for erased `Free<F, AnyValue>` computations, preventing external double-erasure.
- **`Free` Trampoline Frame Separation**: Split continuation evaluation and static AST traversal into explicit `Frame::BindCont` and `Frame::ThenNext` frames.
- **Operational Monad `Send + Sync` Decoupling (Breaking)**: Removed `Send + Sync` constraints from `Command`, `Command::Output`, `Program<H, A>`, `TryProgram<H, A, E>`, and internal continuation closures. `Program` and `TryProgram` are now single-threaded, local execution pipelines (`Box`-backed) supporting `Rc` and `RefCell` without concurrency overhead. Cross-thread AST sharing remains supported via `Free` (`Arc`-backed).
- **`Lens::modify` & `modify_always` `FnOnce` Support**: Relaxed closures from `Fn(A) -> A` to `FnOnce(A) -> A` to allow move closures. Focus bound on `modify` remains `A: PartialEq` (relaxing 0.18.0 `Clone + PartialEq`).
- **`Lens` Manual `Clone` Implementation**: Replaced `#[derive(Clone)]` with manual `impl Clone for Lens` requiring only `GetFn: Clone, SetFn: Clone`, allowing lenses targeting non-`Clone` structs or targets to be cloned.
- **`Lens` `PhantomData` Auto-Trait Decoupling**: Changed `_phantom: PhantomData<(S, A)>` to `PhantomData<fn(S) -> A>`, preventing `!Send`/`!Sync` auto-trait leakage from `S` or `A`.
- **`NonEmptyErrors` Standard `Vec` Storage (Breaking for `smallvec` consumers)**: Removed the `smallvec` dependency; `NonEmptyErrors<E>` now stores errors in `std::vec::Vec<E>`, shrinking its stack size and using the standard `std::vec::IntoIter`. `Validated::sequence` now delegates to `Validated::collect`.

### Fixed

- **`Free` Stack Safety on Arbitrary Mixed / Zigzag Spines**: Replaced per-variant linear recursion in `Debug` with bounded budget (`MAX_DEBUG_RECURSION = 8`), preventing `STATUS_STACK_OVERFLOW` on alternating `Then`/`Bind` chains (50k+) or zigzag trees (25k+) while preserving $O(1)$ depth summaries for homogeneous spines.
- **`Free` Double-Erasure Elimination**: Eliminated double boxing (`Arc<Arc<dyn Any>>`) when nesting `Free<F, AnyValue>` sequencing chains.
- **`Free` Iterative Drop & Construction Complexity**: Implemented stack-safe iterative traversal for `Bind` and `Then` spines using `Arc::into_inner`, ensuring $O(n)$ construction for right-nested `then()` sequences.
- **Operational Monad Stack Safety**: Represented `then` sequencing explicitly so deep left- and right-associated `Program` and `TryProgram` chains evaluate and drop without recursive stack growth.
- **`const fn` Verification Tests**: Added unit tests verifying `pub const fn` evaluation on `Operational`, `Choice`, `NonEmptyErrors`, `Validated`, and `ContextError`.
- **`Lens::then` Closure `Clone` Bounds**: Removed `Arc` and heap allocation from `Lens::then`. Composition now requires `Clone` on getters/setters and returns `impl Fn(...) + Clone`.
- **`Lens::iso_map` & `fmap` Pipeline Composability**: Added `+ Clone` bounds and return types to `Lens::iso_map` and `Lens::fmap` (`F: Clone`, `G: Clone`, `GetFn: Clone`, `SetFn: Clone`), enabling composition with `Lens::then`.

### Deprecated

- **Redundant Functional Aliases & Cloned Forwarders**: Deprecated `fmap` (`Choice`, `Validated`, `Free`, `Program`, `TryProgram`; `Lens::fmap` in favor of `Lens::iso_map`), `bind` and `flat_map` (`Free`, `Program`, `TryProgram`), and `try_flatten_cloned` and `flatten_cloned` (`Choice`) in favor of idiomatic Rust conventions (`map`, `and_then`, and explicit `.clone()`; removal in `0.20.0`; see [`MIGRATION_v0.19.0.md`](MIGRATION_v0.19.0.md)).
- **`Validated::to_option`**: Deprecated in favor of `as_option().cloned()` (removal in `0.20.0`; see [`MIGRATION_v0.19.0.md`](MIGRATION_v0.19.0.md)).
- **`async` Feature & `Validated` Async Combinators**: Deprecated `async` Cargo feature flag and `Validated::map_async`, `Validated::map_err_async`, and `Validated::and_then_async` in favor of native `async`/`await` and pattern matching (removal in `0.20.0`; see [`MIGRATION_v0.19.0.md`](MIGRATION_v0.19.0.md)).
- **`tokio` Dev-Dependency**: Deprecated `tokio` in `[dev-dependencies]` (removal in `0.20.0` alongside async combinator tests).

### Removed

- **`Free::into_any` Public Method (Breaking)**: Removed from public API to protect internal type-erasure invariants.
- **`ContStack<F>` Type Alias (Breaking)**: Removed orphaned continuation stack type alias.
- **Persistent Collections (`pvec`)**: Removed `rustica::pvec` module, `PersistentVector<T>`, `pvec!` macro, and `pvec` Cargo feature flag. Migrate to external crates like `imbl` (`imbl::Vector`) or standard `Vec<T>` (see [`MIGRATION_v0.19.0.md`](MIGRATION_v0.19.0.md)).
- **Pseudo-HKT & Categorical Simulation Traits**: Removed `HKT`, `Functor`, `Pure`, `Applicative`, `Monad`, and `Foldable` traits from `rustica::traits`. Concrete types (`Validated`, `Choice`, `Free`, etc.) exclusively provide inherent methods (`map`, `zip_with`, `lift2`, etc.) and standard `Iterator`/`FromIterator` implementations. Core algebraic traits `Semigroup` and `Monoid` remain fully supported.
- **`Prism::set_if_different`**: Removed in favor of unconditional $O(1)$ variant reconstruction via `Prism::set`.

## [0.18.0]

### Deprecations

- **`Prism::set_if_different`**: Deprecated in favor of unconditional `Prism::set`. Sum-type reconstruction via `review` is $O(1)$; equality checks incur redundant clones.
- **Pseudo-HKT & Categorical Traits**: Deprecated `Functor`, `Applicative`, `Monad`, `Pure`, `Foldable`, and `HKT` in favor of inherent methods, standard iterators, and `FromIterator` (scheduled for removal in `v0.19.0`). `Semigroup` and `Monoid` remain supported.
- **`PersistentVector`**: Deprecated `pvec::PersistentVector` and the `pvec` module/macro in favor of external crates like `imbl` (scheduled for removal in `v0.19.0`).

### Added

- **`Prism::set`**: Unconditional variant update `Prism::set(&self, source: S, new_value: A) -> S` without equality comparison overhead.
- **`Validated` `FromIterator`**: `impl<T, E, C> FromIterator<Validated<T, E>> for Validated<C, E>`, enabling `iter.collect::<Validated<Vec<T>, E>>()` with error accumulation.
- **`Validated` Inherent Combinators**: Inherent sync `and_then`, `map`, `map_err`, `zip`, `zip_with`, `zip3`, `zip_with3`, `lift2`, and `lift3` without `Clone` bounds.
- **`Choice::map`**: Inherent mapping method.
- **Optics & Law Verification**: Law verification test suites for `Prism` and `Lens` (preview/review consistency, GetSet/SetGet/SetSet, non-`Clone` support, sequential composition) in `tests/datatypes/test_prism.rs` and `tests/datatypes/test_lens.rs`, plus functor, applicative, and monad laws.
- **`NonEmptyErrors` Algebraic & Comparison Traits**: `Semigroup` implementation and `PartialEq` across `[E]`, `&[E]`, `Vec<E>`, and `[E; N]`.
- **CI / Miri**: `test_operational_miri_ownership_and_drop` verifying trampoline evaluation soundness under Miri.

### Fixed

- **Free Monad Downcast**: `Free::into_any` in `free.rs` preserves outer boxes during speculative `AnyValue` downcasts on `Free::Suspend`, symmetrically boxing node payloads into `AnyValue` with direct `Free::suspend` support.
- **Operational Monad Downcast**: `TryProgram::into_any` in `operational.rs` preserves outer boxes during speculative downcasts on `Box<dyn Any + Send + Sync>` payloads (`Node::Pure`, `Node::Suspend`), symmetrically boxing node payloads into `AnyBox`.

### Changed

- **`Prism` Bounds & Owned Review (Breaking)**:
  - Migrated `ReviewFn` to `Fn(A) -> S` and `review` to `review(&self, a: A) -> S`, enabling direct enum constructors and eliminating forced clones in `review`, `modify`, `set_if_different`, and `Prism::then`.
  - Removed `A: Clone + PartialEq` bounds from `Prism::modify` and spurious `A: Clone, B: Clone` bounds from `Prism::then`.
  - Removed `#[derive(PartialEq)]` and replaced derived `Debug` with manual `std::fmt::Debug`.
  - Corrected doc comments and law signatures to `review(a)`.
- **`Lens` Bounds & Single-Evaluation**:
  - Removed spurious `S: Clone, A: Clone` bounds from `Lens` and `B: Clone` bounds from `fmap`/`then`.
  - `Lens::modify` evaluates the getter once per call. Scoped `modify` to `A: Clone + PartialEq`; non-`Clone` types use `modify_always`.
  - Removed `#[derive(PartialEq)]` and replaced derived `Debug` with manual `std::fmt::Debug`.
- **Clone Overhead Optimizations**:
  - `traits::monoid::repeat`: Consumes owned initial value on final combination step, reducing clone count from $n$ to $n - 1$ ($n \ge 1$).
  - `Free::run_internal`: Optimized trampoline with `std::mem::replace` and `Arc::try_unwrap`, eliminating deep AST clones on unshared `Free::Bind` nodes during `run`/`try_run`.
  - Cleaned up redundant clones across `choice`, `free`, `prism`, `validated`, examples, and benchmarks.
- **`Validated` Alignment & Contracts (Breaking)**:
  - Reordered type parameters to `Validated<T, E>` (matching `Result<T, E>`) and aligned `bimap(f_val, g_err)` argument order with `(T, E)`.
  - Removed `'static` constraints on async methods.
  - `combine_errors` returns `Option<NonEmptyErrors<E>>` instead of `Option<Validated<T, E>>`.
  - `NonEmptyErrors::into_vec` returns `Vec<E>` instead of `SmallVec<[E; 4]>`; `try_from_slice` constructs inline without heap allocations.
  - `Applicative::lift2` delegates directly to `fa.zip_with(fb, f)`.
- **`Choice` Optimizations & Semantics (Breaking)**:
  - `Choice<T>::alternatives` stores `Vec<T>` instead of `SmallVec<[T; 7]>`, reducing stack size.
  - `Display` streams directly without intermediate vector allocation.
  - `Choice::filter` operates in-place via `retain`, `position`, and prefix draining.
  - `TryFrom<Vec<T>>` preserves allocated capacity; `sequence` collects into `Option<Vec<T>>`.
  - `flatten`/`try_flatten` concatenate non-empty inner iterables in priority order, falling back to alternatives. Renamed `ChoiceError::EmptyPrimaryIterator` to `EmptyFlatten`.
  - `quickcheck::Arbitrary` chains primary before alternative shrink candidates.
- **Minimal Trait Bounds**:
  - Removed `E: Clone` bound from `Result<T, E>` implementations of `Pure`, `Functor`, `Applicative`, `Monad`, and `Foldable`.
  - Removed `T: Clone` bound from `Monoid for Vec<T>`.
- **`ContextError` Newest-First Ordering (Breaking)**:
  - Standardized storage and iteration to newest-first (`contexts_raw`, `context_iter`, `context`), matching `Display` and `error_chain()`.
  - `ContextError::with_contexts` accepts any `IntoIterator<Item: IntoErrorContext>`, streaming directly into the context stack.
  - `IntoErrorContext::into_error_context` returns `String` directly; added `&String` support.
  - `context_accumulator` pre-evaluates context strings on construction.
- **Prelude Exports**: Removed `Command` from prelude to avoid shadowing `std::process::Command` (available via `rustica::datatypes::operational::Command`). Restored `Handler` alongside `Program`, `TryHandler`, and `TryProgram`.

### Removed (Breaking Changes)

- **Error Compatibility Stubs**: Removed `rustica::error::{context, convert, core}` and `ErrorContext`.
- **`Validated` Helpers**: Removed `collect_errors`, `split_validated_errors`, and `traverse_validated` from `rustica::error` and `rustica::prelude::error`. Use `Validated::try_invalid_many`, `FromIterator` collection, or `into_result_first_error`.
- **`Prism::for_case`**: Removed dead `Prism::for_case<P, R>` constructor. Use `Prism::new`.
- **Monad Transformers**: Removed `transformers/` module (`StateT`, `ReaderT`, `ContT`, `MonadTransformer`, `lift`). Use native Rust control flow, `&mut S`, context passing, or `async`/`await`.
- **Effect Monads**: Removed `Id`, `State`, `Reader`, `Writer`, `Cont`, and `IO`. Use standard primitives (`&mut S`, `&Context`, standard I/O, closures).
- **Category Abstractions**: Removed `category/` module (`FunctionCategory`, `FunctionMorphism`, `PairMorphism`, `function!`, `pipe!`, `compose!`). Use closures and iterator combinators.
- **Monoidal Wrappers**: Removed `datatypes/wrapper/` (`First`, `Last`, `Min`, `Max`, `Sum`, `Product`, `Predicate`). Use standard types and iterators (`Option::or`, `cmp::min`/`max`, `Iterator::sum`/`product`).
- **`AsyncM`**: Removed `AsyncM<A>`. Use native `async`/`await` and `Future` combinators (`async` feature preserved for `Validated`).
- **Legacy Error Types**: Removed `ComposableError`, `ComposableResult`, `BoxedComposableError`, `BoxedComposableResult`, `WithError`, `sequence_with_error`, `format_error_chain`, and `extract_context`. Use `ContextError` and `Result`.
- **Redundant Traits**: Removed `Alternative`, `Bifunctor`, `BinaryHKT`, `Iso`, `MonadError`, and `One`.
- **Optics from_iso**: Removed `Lens::from_iso`, `Prism::from_iso`, and `Prism::from_option_iso`. Construct via closures or inherent constructors.
- **`Free` Methods**: Removed `Free::fold_map` and `Free::into_pure`. Use `Free::run`/`Free::try_run` and `Free::to_pure`.
- **`Choice` Legacy APIs**: Removed `Choice::first`, `Choice::filter_values`, `Choice::first_match`, `Choice::bind`, `Choice::apply`, and `Pure`/`Applicative`/`Monad` implementations. Use `Choice::primary`, `Choice::filter`, `Choice::try_each`, or `Iterator::find_map`.
- **Extension Traits**: Removed `FunctorExt`, `SemigroupExt`, `MonoidExt`, `PureExt`, `FoldableExt`, and `prelude::traits_ext`. `fold_option` is a default method on [`Foldable`](crate::traits::foldable::Foldable).
- **`Validated` Iterators & Deprecated Methods**: Removed `Validated::errors`, `ErrorsIter`, `ErrorsIterMut`, `Validated::map_valid` (use `map`), and `Validated::fmap_invalid` (use `map_err`).
- **`Validated` Lossy Unwrappers & `ValidatedError`**: Removed `Validated::try_unwrap`, `try_unwrap_invalid`, `try_valid_ref`, and `ValidatedError`. Extraction uses non-lossy accessors (`into_value`, `into_error_payload`, `as_option`).
- **`Vec` Monad**: Omitted `impl<T> Monad for Vec<T>` to prevent conflict with standard `[T]::join`.
- **Tests & Benchmarks**: Removed `tests/migration_std_replacements.rs`, `tests/integration/categorical_utils_pipeline.rs`, and `benches/datatypes/io.rs`.

See [`MIGRATION_v0.18.0.md`](MIGRATION_v0.18.0.md) for detailed replacement mappings and migration examples.

## [0.17.0]

### Deprecations

- **Monad Transformers**: Deprecated `StateT`, `ReaderT`, `ContT`, `MonadTransformer`, and `lift` in favor of standard primitives (`&mut S`, `&Context`, `async`/`await`, closures). Removal in `0.18.0`.
- **Effect Monads**: Deprecated `State`, `Reader`, and `Cont` in favor of native Rust patterns (`&mut S`, `&Context`, closures). Removal in `0.18.0`.
- **Category Abstractions**: Deprecated `FunctionCategory`, `FunctionMorphism`, and `PairMorphism` in favor of closures and iterator pipelines. Removal in `0.18.0`.
- **Side-Effect & Logging Types**: Deprecated `IO<A>` (`IOMorphism`, `IOError`) and `Writer<W, A>` in favor of native execution, `&mut Buffer`, and `tracing`. Removal in `0.18.0`.
- **Monoidal Wrappers & Utilities**: Deprecated `Id`, `First`, `Last`, `Min`, `Max`, `Sum`, `Product`, `Predicate`, and `One` in favor of std equivalents (`Option::or`, `cmp::min`/`max`, `iter::Sum`/`Product`, closures/bool operators, numeric literals). Removal in `0.18.0`.
- **Redundant Traits & Combinators**: Deprecated `MonadError` (use `Result::or_else`/`?`), `Alternative` (use `Option::or`/`Vec::extend`/`bool::then_some`), `Choice::first_match` (use `Iterator::find_map`), and `FoldableExt` reduction helpers (use `Iterator` methods). Removal in `0.18.0`.
- **`AsyncM`**: Deprecated `AsyncM<A>` in favor of `async`/`await` and `Future` (removal in `0.18.0`; see [`MIGRATION_v0.17.0.md`](MIGRATION_v0.17.0.md)).
- **`Free::into_pure`**: Deprecated in favor of `Free::to_pure` to align with API Guidelines (C-CONV) for borrowing `&self` with cloned inner values. Removal in `0.18.0`.
- **Benchmarks**: Removed `benches/datatypes/async_monad.rs` after benchmarks confirmed native `async`/`await` is 2.3x–6.1x faster than boxed monadic chains.
- **`ErrorsIter` / `ErrorsIterMut`**: Deprecated public enums in favor of standard slice iterators (`std::slice::Iter`, `std::slice::IterMut`). Removal in `0.18.0`.

### Validated Improvements

- **Single-Pass `sequence`**: Optimized `Validated::sequence` to partition into valid values and errors in a single pass, eliminating double-iteration and redundant intermediate allocations on the happy path.
- **Slice Iterators for `iter_errors`**: Updated `Validated::iter_errors` and `Validated::iter_errors_mut` to return `std::slice::Iter` and `std::slice::IterMut` directly instead of custom `ErrorsIter`/`ErrorsIterMut` enums with empty variants.
- **`ErrorAccumulator` Elimination**: Removed the internal zero-invariant `ErrorAccumulator` wrapper in favor of direct `ErrorVec<E>` usage with `NonEmptyErrors::try_from_vec`.
- **`map_valid` Functor Delegation**: Delegated `Validated::map_valid` to `Functor::fmap` to eliminate duplicate pattern-matching logic.
- **Allocation Optimization in `recover_all`**: Replaced intermediate `Vec<E>` in `Validated::recover_all` with stack-allocated `ErrorVec<E>` inline storage.

## [0.16.0]

### Priority & Fallback Semantics (`Choice<T>`)

- **Semantic Fallback Execution**: Added `Choice::try_each`, `Choice::try_each_validated`, and `Choice::first_match` fallback execution primitives.
- **Error Accumulation Synergy**: `Choice::try_each_validated` accumulates errors across all alternatives into `Validated<E, R>` upon total failure.
- **Category-Theory Deprecations**: Deprecated `Choice::bind`, `Choice::apply`, and `Pure`, `Applicative`, and `Monad` implementations for `Choice<T>` to align with priority/fallback semantics.
- **Documentation Overhaul**: Updated `Choice<T>` rustdoc with primary/fallback domain guidance and runnable doctests.

### Bug Fixes & Soundness

- **AsRef Panic Removal**: Removed panicking `AsRef` implementations from `First` and `Last` in favor of non-panicking `get()` and `into_value()`.
- **IO::delay Reactor Nesting**: Resolved Tokio thread panics caused by nested `block_on` runtime invocations in `IO::delay`.
- **PVec Reversal and Height Reset**: Fixed order reversal and height loss bugs in `pop_front_from_tree` within `src/pvec/tree.rs`.
- **PVec Single-Pass Tree Pop**: Optimized `pop_from_tree` in `src/pvec/tree.rs` to consume popped values directly from `root.pop_back()`, removing redundant $O(\log n)$ tree lookups and duplicate clones.
- **PVec Structural Sharing in `Extend`**: Preserved structural sharing in `Extend::extend` via amortized $O(1)$ tail pushes (`push_back`), eliminating full-vector heap reallocations and tree rebuilds.
- **PVec Debug Trait Bound & Formatting**: Relaxed `Debug` bound on `PersistentVector<T>` from `T: Clone + Debug` to `T: Debug`, enabling non-clone element formatting and standardizing output to list format (`[...]`).
- **PVec Invariants & Inline Fast-Paths**: Enforced uniform branch height in `concat_nodes` via `unreachable!`, and added direct in-place `SmallVec` fast-paths for `insert` and `remove` on `Inline` vectors ($\le 64$ elements).
- **PVec Projection Bound Relaxation**: Removed unnecessary `U: Clone` bound from `PersistentVector::map`, `filter_map`, and `flat_map`.
- **PVec Lazy Value Iteration**: Replaced eager full-vector heap allocation in `PersistentVectorIntoIter` with on-demand leaf streaming.
- **PVec Equivalence and Removal Fast-Paths**: Added length and `Arc::ptr_eq` short-circuits to `PartialEq::eq`, $O(1)$ boundary removal (`pop_front`/`pop_back`) in `PersistentVector::remove`, and direct collection in `PersistentVector::chunk`.
- **PVec Internal Derives & Error Cleanup**: Removed unused `PartialEq, Eq, PartialOrd, Ord, Hash` derives from internal `VectorImpl`, `RRBTree`, and `RRBNode`; deprecated `PVecError::is_index_out_of_bounds` in favor of pattern matching.
- **Vec Alternative Monoidal Semantics**: Changed `<Vec<T> as Alternative>::alt` from first-non-empty semantics to monoidal concatenation (`self.extend(other)`).
- **Prism SetSet Law Compliance**: Corrected `Prism::set_if_different` to return `source` unchanged when focus is absent, adhering to optics laws.
- **PVec Split Data Conservation**: Fixed data loss in `split_along_path` when encountering an empty path at a branch node, properly including sibling children in the right split branch.
- **PVec Height Invariant**: Fixed `push_back_leaf_recursive` and `push_front_leaf_recursive` to recursively construct intermediate branch levels to maintain exact height invariants for target height $\ge 3$.
- **PVec Branch Inline Capacity**: Raised branch node inline storage (`SMALL_BRANCH_SIZE` and `SMALL_SIZE_TABLE_SIZE`) from 8 to 32 to match `BRANCHING_FACTOR`.
- **Free Stack-Safe Drop**: Optimized iterative `Drop` in `Free` using `std::mem::replace` to avoid reference churn and prevent recursive fallback on shared chains.
- **Validated Inherent Mapping**: Added inherent `bimap`, `map_valid`, and `map_err` methods to `Validated<E, A>`; deprecated `BinaryHKT` and `Bifunctor`.
- **IO Delay Guidance & Deprecation**: Documented OS thread-blocking behavior of `IO::delay` and deprecated it (scheduled for removal in 0.18.0) in favor of explicit `IO::delay_sync`.

### Free Monad (`Free<F, A>`)

- Added `Free<F, A>` to separate program description from execution.
- Renamed internal AST variants to `Free::Suspend` and `Free::Bind`, aligning with `Monad::bind` trait conventions.
- Standardized effect constructor to `Free::suspend` (removed `lift_f`), and provided `is_suspend` and `is_bind` state predicates.
- Evaluated left-associated chains iteratively in `run` and `try_run` to prevent stack overflows.
- Added `FreeError<E>` to handle interpreter errors and downcast mismatches without panicking in `try_run`.
- Made `Drop` and `fmt::Debug` iterative to prevent stack overflows on deep trees.
- Added `Free::fold_map` to convert a `Free` program into `IO<A>`.

### Operational Monad (`Program<H, A>`, `TryProgram<H, A, E>`)

- Added statically-typed operational monads in `rustica::datatypes::operational` (`Program`, `TryProgram`).
- Bound each `Command` to its exact output type (`Command::Output`), enforcing 100% compile-time type safety on interpreter handlers (`Handler<C>`, `TryHandler<C, E>`) with zero dynamic downcasting (`AnyValue`).
- Unified execution engine on `TryProgram` with `Program` providing a zero-cost infallible wrapper.
- Implemented stack-safe trampoline execution (`run`, `try_run`) and custom iterative `Drop` preventing stack overflows on deep un-evaluated chains.
- Added constructor extension methods on `Command` (`cmd.suspend::<H>()`, `cmd.try_suspend::<H, E>()`) and freestanding helpers (`operational::suspend`, `operational::try_suspend`).
- Re-exported `Command`, `Handler`, `Program`, `TryHandler`, and `TryProgram` in `rustica::prelude::datatypes`.

### Trait Bounds & Structural Cleanup

- **Feature Flag Isolation (`pvec`)**: Gated `PersistentVector` behind the optional `pvec` Cargo feature flag (disabled by default, included in `full` and `develop`) to minimize baseline compile times and dependencies.
- **Over-Constrained Bounds Relaxed**: Removed unnecessary `E: Debug`, `E: Clone`, and `S: Default` bounds from `Result`, `State`, and `PersistentVector`.
- **Applicative Polarity Rectified**: Inverted `apply` argument polarity on `ContT` and `ReaderT` (`fn.apply(val)`) to match standard functional programming Applicative conventions.
- **Rust API Guidelines Receiver Alignment**: Aligned method receivers with official Rust API Guidelines (C-CONV, C-BUILDER, C-GETTER). Renamed consuming conversions to `into_*` (`StateT::into_state`, `ContT::into_cont`, `WithError::into_result`), builder method to `with_error_code`, and consuming execution runners to `IO::try_run*`. Converted `Writer::log` from consuming to borrowed `&self` (breaking; use `Writer::into_log(self)` to consume). Converted `Choice::flatten` and `Choice::try_flatten` from borrowed `&self` to consuming `self` (breaking; eliminates `T: Clone` requirement; use `.clone().flatten()` or `flatten_cloned` for borrows). Added consuming `Choice::filter`.
- **Prelude Exports**: Added missing prelude exports for `BinaryHKT`, `ChoiceError`, `ValidatedError`, `Free`, `FreeError`, and the `context!` macro.
- **Ergonomic Aliases**: Added `Id::get`, `Id::into_value`, `into_value` on wrappers (`First`, `Last`, `Min`, `Max`, `Product`, `Sum`), `eval` on `Predicate`, `single` on `PersistentVector`, and `AsyncM::join`.

### Deprecations (Planned for Removal in 0.17.0)

- **`Iso` Family**: Deprecated `Iso`, `IsoExt`, `ComposedIso`, `InverseIso`, and `ResultValidatedIso` in favor of standard `From`/`Into` and `TryFrom`/`TryInto`.
- **`Bifunctor` & `BinaryHKT`**: Deprecated single-implementor traits in favor of inherent `bimap`, `map_valid`, and `map_err` methods on `Validated` and standard pattern matching.
- **`FoldableExt` Search Methods**: Deprecated non-short-circuiting linear traversal methods on `FoldableExt` (`find`, `all`, `any`, `contains`, `is_sorted`) in favor of Rust's standard `Iterator` equivalents.
- **`Alternative::many`**: Deprecated `Alternative::many` in favor of standard iterator combinators or explicit repetition.
- **`FunctorExt` Combinators**: Deprecated `filter_map`, `try_map_or`, and `try_map_or_else` on `FunctorExt` in favor of standard `Iterator::filter_map` or `fmap` with `unwrap_or`/`unwrap_or_else`.
- **`PureExt` Combinators**: Deprecated `pair_with`, `lift_other`, and `combine_with` on `PureExt` in favor of direct value construction and `Pure::pure`.
- **`Monad` Methods**: Deprecated `map_and_pure` and `try_bind` on `Monad` in favor of `Functor::fmap` or explicit error handling inside `bind`.
- **`SemigroupExt` / Helpers**: Deprecated `SemigroupExt::combine_all`, `combine_n` and standalone functions `combine_all_values`, `combine_values` in favor of standard iterator folds with `combine`.
- **`MonoidExt` / Helpers**: Deprecated `MonoidExt::is_empty_monoid`, `monoid::mconcat`, and `monoid::power` in favor of comparison with `Monoid::empty()`, `monoid::combine_all`, and `monoid::repeat`.
- **Type Construction & Accessor Renames**:
  - Deprecated `PersistentVector::unit` in favor of `PersistentVector::single`.
  - Deprecated `Choice::first` in favor of `Choice::primary`.
  - Deprecated `StateT::to_state` in favor of `StateT::into_state` (C-CONV).
  - Deprecated `ContT::to_cont` in favor of `ContT::into_cont` (C-CONV).
  - Deprecated `WithError::to_result` in favor of `WithError::into_result` (C-CONV).
  - Deprecated `ComposableError::set_code` in favor of `ComposableError::with_error_code` (C-BUILDER).
  - Deprecated `IO::try_get*` runner family in favor of `IO::try_run*` (C-GETTER).
  - Deprecated `Choice::filter_values` in favor of consuming `Choice::filter`.
  - Deprecated `Validated::errors` in favor of `Validated::error_slice` or `iter_errors`.
  - Deprecated `ComposableError<E>` in favor of `ContextError<E>` (scheduled for removal in 0.18.0).
  - Deprecated `ComposableResult<T, E>` in favor of standard `Result<T, ContextError<E>>` (scheduled for removal in 0.18.0).
  - Deprecated `BoxedComposableError<E>` and `BoxedComposableResult<T, E>` in favor of standard `Result<T, Box<ContextError<E>>>` (scheduled for removal in 0.18.0).
  - Deprecated `WithError<E>` and `sequence_with_error` in favor of standard `Result` combinators and `Iterator::collect` (scheduled for removal in 0.18.0).
  - Deprecated `IO::run_async` in favor of runtime task spawning APIs (scheduled for removal in 0.18.0).

### Error System Slimdown

- **Standard Rust Result & Error First**: Adopted `Result<T, E>` and `std::error::Error` as primary error primitives.
- **Introduced `ContextError<E>`**: A minimal context accumulation wrapper replacing `ComposableError<E>` without HKT, `SmallVec`, or application-specific error code metadata.
- **Context API Updates**: `with_context_result` returns standard `Result<T, ContextError<E>>` directly. Preserved lazy context evaluation via `context!` macro and `accumulate_context`.
- **Modernized Effect Runners**: `IO::try_run*`, `State::try_*_state*`, `StateT::try_*_state*`, and `ReaderT::try_run_reader*` return standard `Result` and provide `_context` methods for attaching context, deprecating old composable error runner variants.

### Async Primitives & Dependency Decoupling

- **Eliminated `futures` Dependency**: Removed `futures` and sub-crates from production dependencies; `AsyncM` and `Validated` async combinators now use standard library async primitives (`std::future::Future`, `Box::pin`, `std::panic::catch_unwind`).
- **Executor-Agnostic Core Async**: Replaced `tokio::join!` in `AsyncM::apply` and `AsyncM::zip_with` with a zero-dependency, cooperative standard future join (`Join2`).
- **Sequential Error Mapping**: `Validated::fmap_invalid_async` now executes error transformations sequentially without external concurrency dependencies.
- **`IO::run_async` Deprecation**: Deprecated `IO::run_async` (scheduled for removal in 0.18.0). Tokio production dependency is trimmed to `rt` feature only for this method.
- **NOTICE Cleanup**: Removed obsolete third-party entries (`futures`, `rayon`, `lazy_static`) from `NOTICE`.

## [0.15.0]

### Bug Fixes

- **IO::delay Tokio Reactor Panic**: Fixed `IO::delay` to construct `tokio::time::sleep` inside an `async` block evaluated by `TOKIO_RUNTIME.block_on`, eliminating reactor panics outside an active Tokio runtime.
- **PVec Uniform-Height Tree Invariant**: Implemented recursive, height-aware front and back leaf insertion (`push_front_leaf_recursive`, `push_back_leaf_recursive`) and height-aligned concatenation in `RRBTree`, eliminating depth corruption and data loss on height $\ge 2$ trees.
- **PVec Index Routing**: Fixed capacity calculation in `calculate_adjusted_index` to properly scale by tree height (`LEAF_CAPACITY * BRANCHING_FACTOR.pow(height)`), preventing tree corruption for vectors with >2048 elements.
- **PVec Branch Traversal**: Made `RRBNode::update` height-aware using relaxed/regular branch navigation; deleted height-blind `find_child` and dead `RRBNode::get`; routed `pop_from_tree` to `get_from_tree`.
- **Differential QuickCheck Suite**: Added `tests/pvec_differential.rs` verifying arbitrary sequences of `push`, `pop`, `update`, `split_at`, and `concat` against `std::vec::Vec`.
- **Validated Panic Context**: `unwrap()` and `unwrap_invalid()` now preserve and format inner error and success payloads in panic messages.
- **Trait Generic Bounds**: Aligned `Fn` and `Clone` bounds between trait declarations and implementations for `Functor` and `Monad` across `Vec`, `Option`, and `Result`.

### Contract Integrity & Laws

- **Receiver Unification & Move Semantics**:
  - Consolidated dual borrowed/owned APIs into unified owned `self` signatures (`foo(self)`).
  - Deprecated `*_owned` variants on core effect types (`IO::run_owned`, `IO::run_async_owned`, `Writer::run_owned`, `Writer::unwrap_owned`, `State::run_state_owned`, `State::eval_state_owned`, `State::exec_state_owned`, `Reader::run_reader_owned`, `Validated::unwrap_owned`, `Validated::unwrap_invalid_owned`, `Validated::combine_errors_owned`, `Validated::sequence_owned`, `Validated::collect_owned`, `Validated::from_option_owned`, `Validated::from_option_with_owned`, `Validated::fmap_invalid_owned`, `MonadError::catch_owned`), forwarding to unified counterparts.
  - Generalized `Alternative::alt`, `Alternative::many`, `Bifunctor` methods (`first`, `second`, `bimap`), `StateT`, `ReaderT`, and `Validated` methods (`combine_errors`, `fmap_invalid`, `sequence`, `unwrap`, `unwrap_invalid`, `unwrap_or`, and async methods) to owned receivers, eliminating spurious `Clone` bounds.
  - Generalized `Foldable::fold_left` and `fold_right` to consume the accumulator by value, enabling zero-copy folding over non-`Clone` accumulators (`U: !Clone`).
  - Generalized `Iso::forward` and `backward` to accept values by move.
  - Effect types: `IO::run(self)` and `IO::run_async(self)` support move-only types; `State::run_state(self, s)`, `eval_state`, `exec_state`, `Reader::run_reader(self, env)`, `Writer::run(self)`, and `into_value(self)` consume `self`.
  - Stripped unnecessary `Clone` bounds from `Functor::fmap` result type `B`, `Monad::bind` target type `U`, and `IO::run`/`Writer::unwrap` output types.
- **Validated Semigroup Accumulation**: `Validated<E, A>: Semigroup` now requires `A: Semigroup` and accumulates valid components `(Valid(a1), Valid(a2)) => Valid(a1.combine(a2))`, with errors taking precedence. `Alternative` is omitted because `NonEmptyErrors` lacks an empty identity element.
- **Product Monoid Law**: Introduced `One` trait (`rustica::traits::one::One`) implemented for all numeric primitives (`u8`..`u128`, `usize`, `i8`..`i128`, `isize`, `f32`, `f64`), enabling `Product<i8>: Monoid`.
- **IO Cold Computation**: Eliminated `IO::new_async` cold-computation caching bug; made `IO::delay` instantiate fresh sleep operations per run. Pure `fmap`, `bind`, and `apply` paths defer callbacks until each run (always producing `Effect` representation).
- **AsyncM Cold Computation**: Pure `apply` and `zip_with` paths defer callbacks until each `try_get` evaluation and remain repeatable.
- **Choice Flattening**: `Choice::flatten` returns `Option<Choice<I>>` instead of panicking on empty iterators.
- **Prelude Exports**: Re-exported `compose` macro in `prelude::category` and `lift` function in `prelude::transformers`.
- **BinaryHKT Separation**: Removed runtime mapping methods `map_second` and `map_second_owned` from `BinaryHKT` to preserve pure type-constructor boundaries.

### Structural Pruning & Cleanup

- **Wrapper & Value Accessors**: Added idiomatic `into_inner()` and `get()` accessors across wrapper types (`Sum`, `Product`, `Min`, `Max`, `First`, `Last`), deprecating `unwrap()` and `unwrap_or()`; added `into_value()` on `Writer`, deprecating `unwrap()`; deprecated `Thunk` in favor of closures; removed unused `A: Debug` bound from `IO::sequence_composable`.
- **Transformer Simplification**: Removed manual `*_with` forwarding combinators (`fmap_with`, `bind_with`, `combine_with`, `apply_with`) from `StateT` and `ReaderT`; deprecated `ReaderT::unwrap_with` in favor of `run_reader`; made `ReaderT::lift2` an associated function.
- **Hollow Traits Deprecation**: Deprecated `MonadPlus` (migrated to `Alternative`) and `ErrorMapper` (migrated to `Result::map_err` / `Option::ok_or`).
- **Applicative / Bifunctor / Foldable**: Deprecated `Applicative::ap2` in favor of `lift2`; added default implementations for `Bifunctor::first` and `second` via `bimap`; simplified `Monad::map_and_pure` to delegate to `fmap`; simplified `Foldable::fold_monoid` to delegate to `fold_map`.
- **PVec Optimization**: Replaced $O(n \log n)$ shared-tree fallback in `into_vec` with $O(n)$ iterator collect; generalized `update_size_table_after_removal`; bounded concatenation branches to 32 children while preserving structural sharing.
- **Optics & Predicate**: Replaced `IsoLens`/`IsoPrism` with `Lens::from_iso`/`Prism::from_iso`; deprecated `compose` on `Lens` and `Prism` in favor of `then`; stored thread-safe closures in `Predicate` via `Arc`.
- **Redundant API Removal & Deprecation**: Removed `FunctionCategory::lift` in favor of `FunctionCategory::arrow`; deprecated `Id::unwrap`, `Id::unwrap_or`, and `Writer::exec` in favor of `Id::into_inner` and `Writer::log`.
- **Utils Deprecation**: Deprecated `rustica::utils` module and its helpers (`pipeline_option`, `pipeline_result`, `transform_chain`) in favor of standard `Iterator::try_fold` and `Option::map` / `Functor::fmap`.

## [0.14.0]

### Documentation Correctness

- Documented `Min<T>` and `Max<T>` as `Semigroup` wrappers without a generic `Monoid` identity. Use `semigroup::combine_all_values` for empty-capable reductions or provide a domain-specific extremum.

### Bug Fixes

- Fixed `PersistentVector::concat` ordering across unequal-height RRB trees.
- Fixed `PersistentVector::pop_back` to drain the front head buffer after the tree is exhausted.

### Tests

- Added regressions for unequal-height `PersistentVector::concat`, full head/tree `pop_back` draining, and `FoldableExt::fold_option` short-circuiting.
- Added compile-fail contracts for removed unlawful implementations and phantom marker wrappers.

### Changed

- Generalized `pipeline_result` from `Vec<Func>` to any `IntoIterator<Item = Func>`, matching `pipeline_option`.

### CI/CD and Security

- Added least-privilege workflow permissions, pinned external actions, and `actionlint`/`zizmor` checks.
- Declared MSRV through `package.rust-version` with a dedicated CI check.
- Hardened releases with locked packaging, exact CHANGELOG validation, a protected crates.io environment, and verified SLSA verifier downloads.
- Added trusted benchmark regression reporting with a 20% slowdown threshold.
- Added repository ownership, security reporting, pull-request, and issue templates under `.github/`.

### Breaking Changes

- **Lawful Algebraic Trait Surface**:
  - Removed `Monoid` for `Min<T>`/`Max<T>`; use `Semigroup::combine` with an explicit extremum or `combine_all_values` for empty-capable reductions.
  - Removed `MonadPlus` for `Result<T, E>` because arbitrary `E` has no lawful zero; use `Result::or_else`.
  - Removed unused `HKTType`/`PureType` phantom wrappers; use `HKT`, `Pure`, or `PureExt`.
- **Transformer State and Type Invariants**:
  - `ReaderT<E, M, A>` requires `M: HKT<Source = A>`; type-changing operations return `M::Output<B>`, and the unsafe bind conversion was removed.
  - `StateT<S, M, A>` has one executable representation, requires `M: HKT<Source = (S, A)>`, and threads state left-to-right.
  - `StateT` no longer exposes `Pure` or `LiftM`; `MonadTransformer::BaseMonad` is the base family containing `A`, not `(S, A)`.
- **Error and Conversion API**:
  - Removed impossible `ChoiceError::EmptyChoice`, `PVecError::InvalidRange`, and `IOError::ValueNotSet` variants.
  - Removed `ErrorOps`, `sequence`, `traverse`, and redundant free error-conversion functions; use `Result`/`Iterator` methods and `From`.
  - `Validated` converts from owned or borrowed `Result` through `From`; lossy conversion is `into_result_first_error`.
  - Replaced panicking `NonEmptyErrors` `FromIterator` with `NonEmptyErrors::try_from_iter`, returning `Option` for empty-capable input.
  - Removed panicking `Choice` conversions from `Vec`, slices, and iterators. Use `Choice::of_many` for `Option` or `TryFrom` for `Result<Choice<T>, ChoiceError>`; empty input returns `ChoiceError::EmptyInput`.
- **Dead Utilities Removed**:
  - Removed empty `utils::categorical_utils`, the `utils::functions::id` alias, and unused `ReaderCombineFn`/`ContFn` aliases.
- **Duplicate Functional Data Types Removed**:
  - Removed `Maybe<T>` in favor of standard `Option<T>`.
  - Removed `Either<L, R>`, `EitherError`, `ResultEitherIso`, and `Either` conversion helpers in favor of `Result<R, L>` or the external `either` crate.
- **Single-Implementation Traits Removed**:
  - Removed `Category`/`Arrow`; `FunctionCategory` exposes morphism operations as inherent associated functions: `identity_morphism`, `compose_morphisms`, `arrow`, `first`, `second`, `split`, and `combine_morphisms`. `function!`, `compose!`, and `pipe!` no longer require trait imports.
  - Removed `Comonad`; `Id<T>` provides `extract`, `duplicate`, and `extend` inherently.
  - Removed `Evaluate`/`EvaluateExt`; `Thunk` and `IO` expose `Thunk::evaluate` and `IO::run` inherently.
- **Redundant Wrappers & Pipelines Removed**:
  - Removed `ErrorPipeline`/`error_pipeline` in favor of standard `Result` combinators, `ErrorCategory` in favor of `Result`/`Validated`, `Pipeline<T>` from `rustica::utils::transform_utils`, and `Memoizer` in favor of dedicated caching crates (`lru`, `moka`).
- **Collection Iterator Helpers Removed**:
  - Removed `PersistentVector::take`/`skip`; use iterator adapters or `PersistentVector::split_at`.

### Maintenance

- Added central compile-fail removal contract doctests in `src/lib.rs`.
- Updated all doc examples and benchmarks to the 0.14.0 API.
- Persistent vectors derive length from their representation and compare/hash by logical element sequence; removed the unused generation counter.
- Added a targeted Miri CI test for owning `ReaderT::bind` values, removed redundant phantom fields, and removed the unused futures `thread-pool` feature.

## [0.13.0]

### Maintenance

- Relaxed owned error-conversion helpers to accept non-`Clone` values and simplified `Result` sequencing/pipelines with iterator combinators.
- Kept `ErrorPipeline` behavior unchanged; migrate to native `Result` combinators before its planned 0.14.0 removal.

### Breaking Changes

- **`Choice<T>` Impossible-State Elimination**:
  - Redesigned `Choice<T>` as `{ primary: T, alternatives: SmallVec<[T; 7]> }`, making empty choices impossible at compile time. `first()` returns `&T`; removed `new_empty()`; added `single()`, `of_many()` (`Option<Choice<T>>`), and `filter_values()`.
  - Implemented `Pure`, `Functor`, `Applicative`, `Monad`, `Semigroup`, `IntoIterator`, and `Foldable` for `Choice<T>`.
- **`NonEmptyErrors<E>` Invariant Preservation**:
  - Removed `NonEmptyErrors::remove()` so error collections cannot become empty.
- **Dead Code and Speculative Helpers Removed**:
  - Removed 0-impl `Traversable` trait and dead utilities: `const_fn`, `compose`, `pipe`, `flip`, `fold_with`, `bimap_result`, `fan_out`, `compose_all`, `lift_option`, and `transform_all`.
  - Re-exported `id` directly from `std::convert::identity`.
- **Deprecations (0.14.0 Removal Notice)**:
  - Deprecated `Maybe<T>` (use `Option<T>`), `Either<L, R>` (use `Result<R, L>` or `either`), one-implementation traits (`Comonad`, `Arrow`, `Category`, `Evaluate`, `EvaluateExt`), speculative wrappers (`ErrorCategory`, `ErrorPipeline`, `Pipeline<T>`, `Memoizer`), and `PersistentVector::{take, skip}`.
- **`Validated<E, A>` Non-Empty Error Invariant**:
  - `Invalid` stores `NonEmptyErrors<E>`; `invalid_many` rejects empty input, while `try_invalid_many` supports it. Serde rejects empty invalid arrays without changing the JSON representation. Removed `invalid_vec` and `error_buffer_mut`.
- **Legacy and Redundant APIs Removed**:
  - Removed legacy `Choice` mutation/iteration helpers, `PersistentVector` cache-policy constructors, `ResultExt`, `try_pipeline`, `compose_when`, stdlib-equivalent categorical collection helpers, `SemigroupExtAdapter`, and `combine_all_owned`.
- **Semigroup Repetition Contract**:
  - `SemigroupExt::combine_n` and `combine_n_owned` require `NonZeroUsize`, eliminating zero-count states.

### Changed

- Eliminated redundant clones across all targets; strict `clippy::redundant_clone` passes. `FoldableExt::to_vec` appends into one accumulator ($O(n)$, formerly $O(n^2)$).
- `PersistentVector` builds owned trees leaf-by-leaf, shares one recursive builder, and moves uniquely owned leaves during consuming conversion. Vec/Choice applicatives write directly to final collections; error display and owned panic payloads avoid clones.
- `ReaderT`/`StateT` callback adapters borrow `dyn Fn` callbacks; `ReaderT::lift2` returns an opaque callable. Memoizer insertion uses move replacement, named `InsertOutcome`, and limits `V: Clone` to owned-copy APIs; zero-capacity caches stay disabled.
- Validated paths share an `ErrorAccumulator` while preserving error order/accumulation; `traverse_validated` no longer requires `E: Clone`.
- Single-value `Either`/`Validated` iterators use `Option::IntoIter`; Tokio uses `std::sync::LazyLock`; `rayon`/`lazy_static` removed from runtime dependencies, `quickcheck` is optional, and `serde_json` is dev-only.

### Fixed

- Fixed owned semigroup repetition that duplicated accumulated values and owned `Validated` conversion that mishandled singleton errors.

See [MIGRATION_v0.13.0.md](MIGRATION_v0.13.0.md) for migration details.

## [0.12.0]

### Breaking Changes

- **`Choice<T>` Typeclass Cleanup**: Removed deprecated methods and functions.

## [0.11.1]

### Added

- **`Lens<S, A>` Composition**: Added `compose()` and fluent `then()` for type-safe nested lens access (e.g. `address_lens.compose(street_lens)`).
- **`Prism<S, A>` Composition**: Added `compose()` and fluent `then()` for type-safe nested sum-type access (e.g. `outer_prism.compose(inner_prism)`).

### Performance Optimizations

- **`Validated<E, A>` SmallVec Capacity**: Changed inline error storage from `SmallVec<[E; 8]>` to `[E; 4]`, halving stack usage while preserving common-case performance.

### Fixed

- **Memoizer Zero Capacity**: `Memoizer::with_capacity(0)` creates a disabled cache instead of an unbounded one.

## [0.11.0]

### Breaking Changes

- **`utils::hkt_utils::map_result` Consolidated**: Consolidated into `categorical_utils` (which accepts `FnOnce` instead of `Fn`); `hkt_utils::map_result` remains a backward-compatible re-export.
- **`Validated<E, A>` Typeclass Cleanup**: Removed `Monoid` (no lawful identity for accumulation), `AsRef<A>` (panicked on `Invalid`), `MonadPlus`, and `Alternative`; use `Validated::valid(...)`, `Validated::as_ref()`/pattern matching, or `recover_all`, `recover_all_at_once`, and `sequence_owned`.
- **`Either<L, R>` Typeclass Cleanup**: Removed `MonadPlus`; use `Alternative` for choice semantics.
- **`Choice<T>` Typeclass Cleanup**: Removed duplicate `MonadPlus`; migrate `mzero()` → `Alternative::empty_alt()` and `mplus()` → `alt()`. `Foldable` no longer requires `T: Clone`.
- **`utils::error_utils` Module Relocated**: Moved `WithError`, `ResultExt`, `sequence`, `traverse`, and related utilities to `crate::error`; migrate imports to `rustica::error::*` or `rustica::prelude::error::*`.
- **Identity Trait Removed**: Removed deprecated `Identity` and `traits::identity`, including implementations for `Id`, `Maybe`, `Either`, `Validated`, `Choice`, `PersistentVector`, `First`, `Last`, `Max`, `Min`, `Product`, `Sum`, and `Writer`.
- **Legacy `AppError` Utilities Removed**: Removed `AppError`, `error()`, and `error_with_context()`; route error construction through `crate::error::ComposableError` and context helpers.

### Changed

- **Core Error Helper Cleanup**: `Either::to_result` / `from_result` delegate to `crate::error::{either_to_result, result_to_either}`. `IO::try_get`, `IO::try_get_with_context`, and `Maybe::try_unwrap` return `ComposableResult`.
- **Error Prelude Consolidation**: `prelude::error` re-exports unified error module: `ComposableError`, `ComposableResult`, boxed variants, context utilities, `WithError`, `ResultExt`.
- **`Choice<T>` Clarifications & Signatures**: Documented that `Semigroup::combine` and `Alternative::alt` share the same "merge alternatives" behavior. `flatten()` panics on empty primary iterators (use `try_flatten()` for safe alternative). `try_remove_alternative()`, `try_flatten()`, and `try_swap_with_alternative()` return `Result<_, ChoiceError>`; added non-panicking `try_first()`.
- **Safe Extraction Methods Added**:
  - `Either<L, R>`: Added `try_unwrap_left()`, `try_unwrap_right()`, `try_left_ref()`, and `try_right_ref()`, returning `Result<_, EitherError>`.
  - `Validated<E, A>`: Added `try_unwrap()`, `try_unwrap_invalid()`, and `try_valid_ref()`, returning `Result<_, ValidatedError>`.
- **New Structured Error Types**: Added `ChoiceError` (`NoAlternatives`, `IndexOutOfBounds`, `EmptyPrimaryIterator`, `EmptyChoice`), `EitherError` (`ExpectedLeft`, `ExpectedRight`), and `ValidatedError` (`ExpectedValid`, `ExpectedInvalid`) in `datatypes::error`.
- **Unused Placeholder Modules Removed**: Removed `contravariant_functor`, `natural_transformation`, `profunctor`, and `representable`.
- **`Validated<E, A>` Optimizations**: Aligned `iter_errors()` with `iter_errors_mut()` using `ErrorsIter`; `collect()`/`collect_owned()` require only `C: FromIterator<A>`; direct `extend()` removes iterator overhead; added zero-copy `as_option()`/`into_option()`; added async owned `fmap_valid_async_owned()`, `fmap_invalid_async_owned()`, and `and_then_async_owned()` using `FnOnce`.
- **`PersistentVector<T>` Optimizations**: Reduced full iteration from $O(n \log n)$ to $O(n)$ via stack traversal; `fold_right` uses `DoubleEndedIterator`; removed `T: Clone` requirement from `get()`, indexing, borrowed iteration, and `Foldable`; added bidirectional front/back cursors.
- **`Memoizer` Improvements**: Added bounded $O(1)$ LRU eviction via `with_capacity(max)`, statistics (`stats`, `hit_rate`, `reset_stats`, `max_capacity`), manual/fallible operations (`insert`/`try_insert`, `get_or_try_compute`, `touch`/`try_touch`), map methods (`len`, `contains_key`, `remove`, `get`, `reserve`, `shrink_to_fit`, `keys`, `values`, `capacity`, `clear` and fallible `try_*` variants for lock poisoning). Fixed optimistic computation and clarified `get()` vs `peek()` LRU semantics.

## [0.10.2]

### Deprecated

- **`Choice<T>` Utility Methods**: Deprecated until v0.12.0: `has_alternatives()` (use `!alternatives().is_empty()`), `to_vec()` (use `Into::<Vec<T>>::into()` or `.iter().cloned().collect()`), `find_first()` (use `iter().find()`), `dedup()`/`dedup_by_key()` (use external iteration), `fold()` (use `Foldable::fold_left`/`fold_right`), `to_map_with_key()` (use `iter().map().collect()`), `add_alternatives()` (use `Semigroup::combine()` or Monoid operations), `remove_alternative()`/`try_remove_alternative()` (use `filter_values()`), `filter()` (use `filter_values()`), `fmap_alternatives()` (use `fmap()` or external iteration), `flatten_sorted()` (use `flatten()` then sort), `iter_alternatives()` (use `alternatives().iter()`), `swap_with_alternative()`/`try_swap_with_alternative()` (use external patterns), and `bind_lazy()` (use `bind()` with `into_iter()` or `flat_map`).
- **Legacy Error Utilities (`utils::error_utils`)**: Deprecated in favor of `crate::error`: `result_to_either()` → `crate::error::result_to_either()`, `either_to_result()` → `crate::error::either_to_result()`, `ResultExt::to_validated()` → `crate::error::result_to_validated()`, `ResultExt::to_either()` → `crate::error::result_to_either()`, and `ResultExt::bimap()` → `crate::error::ErrorOps::bimap_result()`. Deprecated `AppError<M, C>` and `error()`/`error_with_context()` in favor of `ComposableError`.

### Breaking Changes

- **Composable Error Helpers**: `State`, `Maybe`, `IO`, `ReaderT`, and `StateT` `try_*` helpers return `ComposableResult`/`ComposableError`. Removed legacy types, constructors, and examples; migrate to `core_error()` and `context()`.
- **`src/error` Module API Changes**: Removed redundant `with_context_result_boxed()` in favor of `with_context_result()`. `ErrorPipeline::finish()` returns `Result<T, Box<ComposableError<E>>>` instead of `Result<T, ComposableError<E>>`.
- **`Validated` Error Handling**: Removed `ErrorOps` implementation due to accumulation conflict; use `recover_all` or `recover_all_at_once`.

### Changed

- **`Choice<T>` Categorical API Focus**: Retained essential Functor/Applicative/Monad/MonadPlus API (`new`, `new_empty`, `first`, `alternatives`, `len`, `is_empty`, `filter_values`, `flatten`, `try_flatten`, `of_many`, `iter`); deprecated auxiliary utility methods.
- **`Choice<T>` Memory Optimization**: Replaced `Arc<SmallVec<[T; 8]>>` with owned `SmallVec<[T; 8]>`, removing reference-counting overhead and broken `try_unwrap` paths while reducing small-choice memory by ~40%.
- **`AsyncM` Optimization**: Added Pure and Pure+Pure fast paths (including `apply`/`zip_with`), inlining, and `AsyncMInner` Pure/Lazy enum, reducing `Arc` cloning.
- **`IO` Applicative Signature & Optimization**:
  - **Breaking**: Changed `apply` to standard Applicative `IO<A>.apply(IO<Fn(A) -> B>) -> IO<B>`, removing former `bind` alias `IO<A>.apply(Fn(A) -> IO<B>)`.
  - Added Pure+Pure and mixed Pure/Effect fast paths, inlining, and optimized runners.
- **Error Performance**: Inline context matching and buffering in `SmallVec<[String; 4]>` in `src/error`; standardized context inputs on `Into<String>`.
- **`Validated` Accumulation Optimization**: Reusable `ErrorAccumulator` backed by `SmallVec<[E; 8]>`, owned `combine_errors_owned`/`sequence_owned`/`collect_owned` variants, zero-copy `error_slice`/`error_buffer_mut` accessors, and non-`Clone` iterators.

## [0.10.1]

### Breaking Changes

- **Identity Trait Deprecation**: Deprecated `Identity` in favor of `Functor` directly extending `HKT`; moved `id()` to `utils::functions` (scheduled for removal in v0.12.0; use `unwrap()`, `as_ref()`, or `Comonad::extract()`). Added `MIGRATION_v0.11.0.md`.

### Added

- Added `utils::functions::{id, const_fn}`.
- Documented `PersistentVector`, added `pipe` to `utils::transform_utils`, and added migration guide.
- Integrated `src/error` with `IO`: added `try_get_composable()`, `try_get_composable_with_context()`, `into_error_pipeline()`, `recover()`, `recover_with()`, and `sequence_composable()`. Full error chains and context are preserved through IO.

### Changed

- Updated `ComposableError` documentation, recovery guidance, and Quick Start examples.

### Fixed

- Category Theory Compliance: `Functor` extends only `HKT`, separating value extraction from functor operations.
- Fixed compose function order in tests.
- Fixed `map_error` doctests by removing problematic methods.

## [0.10.0]

### Added

- Added `From<T>`/`Into<T>` for `Sum<T>`, `Product<T>`, `Min<T>`, `Max<T>`, and `Value<T>`, plus `From<Option<T>>` for `First<T>` and `Last<T>`.
- Added `fold_with` monoid utility converting iterator items via `From<T>` (falling back to `Monoid::empty()`).
- Added `FunctionCategory` implementing `Category` and `Arrow` for Rust functions.

### Changed

- Separated `Category` morphism composition from `HKT` type constructors.
- Increased default stack size for `Validated` from 4 to 8 elements to reduce heap allocations.
- Simplified `PersistentVector`: removed `with_cache_policy`, `from_slice_with_cache_policy`, `with_chunk_size`, `ChunkIter`, and the `pvec` feature; chunk size is fixed at 64.
- Updated MSRV to 1.88.0.

### Removed

- **[Breaking]**: Removed `Foldable` implementations from monoid wrappers, `Composable`, `Value`, and `PersistentVector::to_arc()`; use `Arc::new(vector)` directly.

## [0.9.0]

### Added

- Added `modify` and `set_if_different` to `Prism` for structural sharing optimization (requires `S: Clone` and `A: PartialEq`).

### Breaking Changes

- Redesigned `Applicative` trait to align with category theory:
  - `apply<T, B>(&self, value: &Self::Output<T>) -> Self::Output<B>` where `Self::Source: Fn(&T) -> B` (function is in applicative context `F(A -> B)`).
  - `lift2<B, C, F>(&self, f: F, fb: &Self::Output<B>) -> Self::Output<C>` (function parameter comes first).
  - `lift3<B, C, D, F>(&self, f: F, fb: &Self::Output<B>, fc: &Self::Output<C>) -> Self::Output<D>` (function parameter comes first).

### Removed

- Removed `quickcheck` from `full` feature flag.

## [0.8.0]

### Changed

- Upgraded to Rust 2024 edition (MSRV 1.87.0).
- Clarified `Choice` filter semantics: `filter` applies only to alternatives (preserving primary), while `filter_value` applies to all values including primary.

### Removed

- Removed `IdentityExt` trait from `traits/identity.rs`.

### Fixed

- Fixed `Choice::flatten()` ordering: alternatives consist of remaining items from primary iterator followed by items from alternatives' iterators.
- Refined `IsoLens`: changed `set` signature to `set(&self, a: &A) -> S` (removing redundant `_s`), moved `Clone` bounds to impl block, corrected `modify` closure to `FnOnce(A) -> A`, and added `set_focus` and `modify_focus` helpers.
- Enhanced `Validated`: added safe `into_value()` and `into_error_payload()` accessors, panicking `unwrap_invalid_owned()`, zero-copy `fmap_invalid_owned()`, and non-cloning `value()` and `error_payload()`; removed `std_error` feature and source helpers.
- Modularized `Validated` test suite (`tests/datatypes/test_validated.rs`) into distinct trait law, panic, scenario, and property test modules.
- Encapsulated `Sum` wrapper internals: removed direct `new` and `inner` access in favor of monoid trait operations.

## [0.7.1]

### Added

- **Thread-safe Memoizer**: Introduced `Memoizer<K, V>` in `wrapper/memoizer.rs` using `RwLock<HashMap<K, V>>` (`get_or_compute`, `clear`), deprecating `ThreadSafeMemoizeFn`.
- **PersistentVector Path Caching**: Implemented path/range caching in RRB tree via `Node::get_with_path` and `get_by_path`; `get_with_cache` reuses traversal paths and invalidates cache on tree modifications.

### Changed

- **Writer Monad Refactoring**: Replaced recursive `LogThunk` with direct log accumulation in `Writer`, eliminating stack overflow risks and using immediate `Monoid` combination.

### Fixed

- Added `validate_cache_path` to `PersistentVector` tree to verify cached path and ranges against tree structure, safely treating stale entries as cache misses.

## [0.7.0]

### Added

- Added `iso_lens.rs` and `iso_prism.rs` for Iso-based optics (`Lens`/`Prism`) with lawful composition.
- Implemented `MonadPlus` and `Alternative` for `Maybe<T>`, `Either<L, R>`, `Validated<E, A>`, and `Choice<T>`.
- Added `Choice<T>::flatten_sorted()` to flatten and sort alternatives.
- Implemented `IntoIterator` for `Maybe`, `Validated`, `Id`, `Writer`, and `Either`.
- Enhanced `NaturalTransformation` trait with documentation, `transform_owned`, and `identity_nat`.

### Breaking Changes

- **Unified Transformer-to-Base Conversions via `From`**:
  - Removed `to_state`, `to_state_t`, `from_state_t`, `to_reader`, `from_reader`, `to_cont`, `from_cont` from `State`, `Reader`, and `Cont`.
  - Standardized conversions via `From`/`Into`:
    - `From<ReaderT<E, Id<A>, A>> for Reader<E, A>`
    - `From<StateT<S, Id<(A, S)>, A>> for State<S, A>`
    - `From<ContT<R, Id<R>, A>> for Cont<R, A>`
  - Migration example:

    ```rust
    let base: State<i32, i32> = State::from(state_t);
    let cont: Cont<i32, i32> = cont_t.into();
    let reader: Reader<i32, i32> = reader_t.into();
    ```

- Changed `Choice<T>::flatten()` to preserve original order (use `flatten_sorted()` for sorting).
- Refactored `Validated` to unify invalid cases using iterator-based error accumulation.
- Removed `WriterT` transformer.
- Refactored `prelude` into submodules (`traits`, `traits_ext`, `datatypes`, `wrapper`, `transformer`, `utils`).

## [0.6.4] - 2025-04-18

### Changed

- Reimplemented `Cont` as a thin wrapper delegating core operations (`new`, `run`, `pure`, `bind`, `fmap`, `apply`, `call_cc`) to `ContT`; updated closure signatures for `Cont::new` to match transformer conventions.

## [0.6.3] - 2025-04-17

### Added

- Introduced `ContT<R, M, A>` (Continuation Monad Transformer) with core methods (`new`, `run`, `pure`, `bind`, `fmap`, `apply`, `call_cc`, `lift`) and `MonadTransformer` implementation.

## [0.6.2] - 2025-04-17

### Added

- Added `CachePolicy` (`AlwaysCache`, `NeverCache`, `EvenIndexCache`) and dynamic cache policy constructors (`with_cache_policy`, `from_slice_with_cache_policy`) for `PersistentVector`.
- Added `is_empty_monoid()`, `repeat`, `mconcat`, and `power` to `Monoid`; implemented `Comonad` for `Option`, `Result`, and `Maybe`.
- Added `ResultValidatedIso` and converted `Iso` static methods to instance methods.

### Changed

- Optimized `PersistentVector` memory and performance; added `Index<usize>` and `IntoIterator`.
- Standardized error handling around `AppError` from `error_utils.rs`, replacing panics with composable `Result`s.
- Refactored `IO<A>` around `Arc<dyn Fn()>`; `delay` uses `std::thread::sleep` and `delay_efficient` uses `spin_sleep`.
- Consolidated `cache`, `chunk`, and `memory` into `memory.rs`.

### Fixed

- Fixed `SmallVec` slice initialization with compatibility-preserving loop.

## [0.6.1]

### Added

- Added inline storage for `PersistentVector` with $\le 8$ elements, `pop_back`, `to_arc`, and Rayon-based `par_map`.

## [0.6.0]

### Added

- Added `pvec` and `wrapper::memoize` modules (`MemoizeFn`, `MemoizeReader`); added `Identity`/`Functor` for `First`, `Last`, `Max`, `Min`, `Product`, `Sum`, `Value`; added `Monoid` for `Min`/`Max`.
- Added `DOCTEST_GUIDELINE.md`, `PERFORMANCE.md`, and `TUTORIAL.md`.
- Added `MaybeError`, `WithError`/`MaybeExt`, `to_standard_result()`, `try_unwrap()`, and `to_result<E>()`.
- Added Cats-style Reader/ReaderT conversions: `to_reader_t`, `to_reader`, `from_reader`, and `pure`.

### Changed

- Removed `transformers` and `advanced` feature flags; refactored `Reader` over `ReaderT`; removed `Id::map`; removed `Arc` from `Lens`/`Prism`.
- Simplified `Maybe`: removed `map`/`map_or_else`, renamed `map_or` to `fmap_or`; renamed `Either::map_left`/`map_right` to `fmap_left`/`fmap_right`.
- Simplified `Choice` around ownership operations: removed duplicate/reference variants, made `swap_with_alternative`/`add_alternative` defaults, and removed `change_first`, `all_values`, `find_alternative`, and `from_iterator`.

### Removed

- Removed `BoxedFn` (`wrapper/boxed_fn.rs`) and `Choice` helpers (`replace_alternatives_with_first`, `with_ordered_alternatives`/`_owned`, `with_unique_alternatives`/`_owned`, `partition`, `group_by`, `match_choice`/`_owned`, `zip`).

## [0.5.4] - 2025-03-24

### Added

- Implemented `StateT` with `get`/`put`/`modify`, `bind_with`/`fmap_with`, type aliases (`StateValueMapper`, `StateCombiner`), tests, and documentation.
- Added `Alternative`, `Distributive`, `Divisible`, `Iso`, `NaturalTransform`, and `Representable` traits.

### Changed

- Optimized `Choice` with `Arc`-based shared structure to reduce cloning.

## [0.5.3] - 2025-03-16

### Changed

- **`Choice` Enhancements**:
  - Changed `first()` to return `Option<&T>` instead of `&T` to safely handle empty choices.
  - Added `add_alternatives_owned`, `filter`, `change_first`, `swap_with_alternative`, `swap_with_alternative_owned`, `replace_alternatives_with_first`, and `replace_alternatives_with_first_owned`.

## [0.5.2] - 2025-03-09

### Changed

- Configured docs.rs with `all-features = true`.

## [0.5.1] - 2025-03-09

### Added

- Implemented `From`/`Into`, `Semigroup`, `Monoid`, `Foldable`, and `Composable` for `Id`.
- Added docs.rs configuration to display documentation for all features (`full`).

## [0.5.0] - 2025-03-09

### Added

- Added wrapper types: `boxed_fn`, `first`, `last`, `product`, `sum`, `value`, `thunk`, `min`, `max`.
- Added utilities: `hkt_utils`, `transform_utils`.
- Implemented functional traits for standard types (`Option`, `Result`, `Vec`).
- Added ownership-based trait methods (`fmap_owned`, `bind_owned`, `join_owned`, etc.).
- Added feature flags: `async`, `advanced`, `transformers`, and `full`.

## [0.4.0] - 2025-02-26

### Added

- Implemented `StateT` with `get`/`put`/`modify`, `bind_with`/`fmap_with`, type aliases (`StateValueMapper`, `StateCombiner`), tests, and documentation.
- Added `Alternative`, `Distributive`, `Divisible`, `Iso`, `NaturalTransform`, and `Representable` traits.

### Changed

- Optimized `Choice` with `Arc`-based shared structure to reduce cloning.

## [0.3.2] - 2025-02-18

### Added

- Added `Choice` data type for alternative computations.
- Added property-based tests for Applicative and Bifunctor laws.

### Changed

- Reorganized project structure: renamed `monads/` to `datatypes/` and `category/` to `traits/`.

## [0.3.1] - 2025-02-13

### Changed

- Modified `lift2` and `lift3` to accept tuples for function types.
- Updated category morphism definitions.
- Marked `Free` monad as work in progress.
- Refactored `FnType` methods into `FnTrait`.

### Removed

- Removed unnecessary function types.

## [0.3.0] - 2025-02-10

### Added

- Implemented Free Monad.
- Integrated `SendSyncFn`, `SendSyncFnTrait`, `ContravariantFn`, `ExtendFn`, `MonadFn`, and `ApplyFn` with `FnType` and `FnTrait`.
- Implemented `Arrow` and `Category`.
