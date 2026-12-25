// Keep Features, Feature Flags, and Documentation links in sync with README.md.
// (Inline docs allow rustdoc intra-doc links while `_readme_doctests` still tests README.md.)
//! Zero-cost functional abstractions for idiomatic Rust, targeting domain gaps absent from `std`
//! while delegating state, side effects, and control flow to `&mut`, `&`, `?`, and `async`.
//! `#![no_std]` (`alloc` required), Rust 1.88.0+ (Edition 2024).
//!
//! # Features
//!
//! - **Algebraic Traits**: [`Semigroup`](traits::semigroup::Semigroup) and
//!   [`Monoid`](traits::monoid::Monoid) for associative combination and identity values.
//! - **Validation & Fallback**: [`Validated`](datatypes::validated::Validated) for multi-error
//!   accumulation and [`Choice`](datatypes::choice::Choice) for non-empty prioritized fallback.
//! - **Interpreter ASTs**: [`Free`](datatypes::free::Free) for reusable multi-pass ASTs and
//!   [`Program`](datatypes::operational::Program) / [`TryProgram`](datatypes::operational::TryProgram)
//!   for statically typed operational monads.
//! - **Optics**: [`Lens`](datatypes::lens::Lens) and [`Prism`](datatypes::prism::Prism) for
//!   composable, focused data access.
//! - **Error Context**: Context-accumulating error utilities in [`error`].
//!
//! # Feature Flags
//!
//! - `serde`: `serde` serialization/deserialization (`no_std` + `alloc`).
//! - `quickcheck`: `Arbitrary` implementations for property-based testing.
//! - `full`: `serde` + `quickcheck`.
//!
//! # Documentation & Examples
//!
//! - [Design Rationale](https://github.com/but212/rustica/blob/main/docs/DESIGN_RATIONALE.md)
//! - [API Guidelines](https://github.com/but212/rustica/blob/main/docs/API_GUIDELINES.md)
//! - [Migration Guides](https://github.com/but212/rustica/blob/main/docs/migration/README.md)
//! - [Changelog](https://github.com/but212/rustica/blob/main/CHANGELOG.md)
//! - Runnable examples:
//!   [`examples/form_validation.rs`](https://github.com/but212/rustica/blob/main/examples/form_validation.rs),
//!   [`examples/dsl_interpretation.rs`](https://github.com/but212/rustica/blob/main/examples/dsl_interpretation.rs)

#![no_std]

extern crate alloc;

/// Core algebraic abstractions ([`Semigroup`](traits::semigroup::Semigroup), [`Monoid`](traits::monoid::Monoid)).
pub mod traits;

/// Functional data types, optics, and operational monads.
pub mod datatypes;

/// Context-accumulating error handling.
pub mod error;

/// Convenient re-exports of essential types, traits, and utilities.
pub mod prelude;

#[cfg(doctest)]
#[doc = include_str!("../README.md")]
pub mod _readme_doctests {}
