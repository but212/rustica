# Rustica Design Philosophy and Architectural Principles

Architectural laws reconciling functional abstractions with idiomatic, zero-cost Rust.

---

## 1. Governing Architectural Laws

1. **Language-Native Precedence (Zero-Cost & Affine Law):** Where Rust's ownership/borrowing (`&mut S`, `&Context`, `&mut Buffer`), control flow (`?`, `async`/`await`, pattern matching), or standard vocabulary (`Option`, `Result`, `Iterator`, closures) expresses an effect or combinator at zero cost, bespoke functional wrappers are forbidden. Rustica does not provide `State`, `Reader`, `Writer`, `IO`, `Predicate`, `Sum`/`Product`/`Min`/`Max`, `Maybe`/`Either`/`Id`, or categorical simulation traits (`HKT`, `Functor`, `Monad`, removed in 0.19.0).
2. **Algebraic Gap & Reification Law:** Rustica exists strictly where `std` lacks:
   - **Closed algebraic combination & non-empty invariants:** `Semigroup`/`Monoid`, `Validated<T, E>` (multi-error accumulation), and `Choice<T>` (prioritized non-empty fallback).
   - **Composable immutable structural access:** `Lens` and `Prism` for pure, reusable paths into nested structs and enum variants.
   - **Reified computation trees:** `Free<F, A>` and `Program<H, A>` where execution must be data-reified for multi-pass inspection or static handler pipelines—properties native closures cannot provide.
3. **Bounded Iterative Evaluation (Stack Safety):** Rust does not guarantee Tail Call Optimization (TCO). Evaluators over recursive ASTs or monadic pipelines (`Free`, `Program`) must execute via iterative loops or explicit trampolines to prevent stack exhaustion.

---

## 2. Domain Selection Matrix

Use native Rust idioms by default; select a Rustica domain type only for the gaps below:

| Domain Problem | Native Rust Baseline | Rustica Domain Solution | Key Distinction / Guarantee |
| :--- | :--- | :--- | :--- |
| **Multi-field validation** | `Result<T, E>` with `?` (early bail) | `Validated<T, E>` | Accumulates all constraint violations via `Semigroup` instead of short-circuiting. |
| **Primary / fallback tasks** | `Iterator::find_map` | `Choice::try_each` | Statically non-empty target sequence with prioritized fallback. |
| **Fallback with full audit** | Explicit error vectors | `Choice::try_each_validated` | Integrated multi-target error diagnostics. |
| **Reusable DSL AST / Multi-run** | Ad-hoc enum AST parser | `Free<F, A>` | Multi-pass inspectable computation tree with explicit `Then` sequencing and encapsulated type erasure. |
| **Static operational pipeline** | Match loops over enums | `Program<H, A>` / `TryProgram<H, A, E>` | Single-threaded (`Box`-backed) handler pipeline with compile-time command-to-output enforcement, `Rc`/`RefCell` support, and trampoline evaluation. |
| **Nested struct updates** | In-place `&mut` setters | `Lens::set`, `Lens::then` | Composable pure updates without manual clone-and-assign. |
| **Deep enum branching** | `if let` / `match` | `Prism::preview`, `Prism::then` | Composable partial optics for enum variants. |
| **Generic combination** | Ad-hoc traits / `Iterator` folds | `Semigroup`, `Monoid` | Associative combination (`combine`) and identity (`empty`) powering `Validated` and `Choice`. |
