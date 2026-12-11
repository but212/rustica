//! Essential types, traits, and error utilities.
//!
//! # Included Modules
//!
//! - [`datatypes`]: Core functional types and optics (`Validated`, `Choice`, `Free`, `Lens`, `Prism`, `Program`, `TryProgram`)
//! - [`traits`]: Algebraic traits (`Semigroup`, `Monoid`)
//! - [`error`]: Context-accumulating error handling
//!
//! # Examples
//!
//! ```rust
//! use rustica::prelude::*;
//!
//! let a = vec![1, 2];
//! let b = vec![3, 4];
//! assert_eq!(a.combine(b), vec![1, 2, 3, 4]);
//!
//! let v1: Validated<i32, &str> = Validated::valid(10);
//! let v2: Validated<i32, &str> = Validated::valid(20);
//! assert_eq!(v1.zip_with(v2, |x, y| x + y), Validated::valid(30));
//!
//! let results = vec![Ok(1), Ok(2), Ok(3)];
//! let ok: Result<Vec<i32>, &str> = results.into_iter().collect();
//! assert_eq!(ok, Ok(vec![1, 2, 3]));
//! ```

/// Core functional data types prelude.
///
/// Re-exports primary functional data types for validation, optics, DSLs, and deferred evaluation.
///
/// # Included Types
///
/// - [`Validated`], [`NonEmptyErrors`]: Error-accumulating validation
/// - [`Choice`], [`ChoiceError`]: Non-empty collection with prioritized alternatives
/// - [`Free`], [`FreeError`]: Free monad DSLs and stack-safe trampoline evaluation
/// - [`Program`], [`TryProgram`]: Typed operational monads
/// - [`Lens`], [`Prism`]: Optics for focused data access
///
/// # Examples
///
/// ```rust
/// use rustica::prelude::datatypes::*;
///
/// let v: Validated<i32, &str> = Validated::valid(5);
/// assert!(v.is_valid());
/// ```
pub mod datatypes {
    pub use crate::datatypes::choice::Choice;
    pub use crate::datatypes::free::Free;
    pub use crate::datatypes::lens::Lens;
    pub use crate::datatypes::operational::{Handler, Program, TryHandler, TryProgram};
    pub use crate::datatypes::prism::Prism;
    pub use crate::datatypes::validated::{NonEmptyErrors, Validated};
    pub use crate::datatypes::{ChoiceError, FreeError};
}

/// Context-accumulating error handling prelude.
///
/// Re-exports primary error types, macros, and context utilities from [`crate::error`].
///
/// # Examples
///
/// ```
/// use rustica::prelude::error::*;
///
/// fn fallible() -> Result<(), &'static str> {
///     Err("boom")
/// }
///
/// let result = with_context_result(fallible(), "while running example");
/// assert!(result.is_err());
/// assert_eq!(
///     result.unwrap_err().contexts(),
///     ["while running example"].as_slice()
/// );
/// ```
pub mod error {
    pub use crate::context;
    pub use crate::error::{
        ContextError, IntoErrorContext, LazyContext, accumulate_context, context_accumulator,
        with_context, with_context_result,
    };
}

/// Core algebraic traits prelude.
///
/// Re-exports combination and identity traits.
///
/// # Included Traits
///
/// - [`Semigroup`]: Associative binary combination
/// - [`Monoid`]: Associative combination with identity element
///
/// # Examples
///
/// ```rust
/// use rustica::prelude::traits::*;
///
/// let a = vec![1, 2];
/// let b = vec![3, 4];
/// assert_eq!(a.combine(b), vec![1, 2, 3, 4]);
///
/// let empty: Vec<i32> = Monoid::empty();
/// assert!(empty.is_empty());
/// ```
pub mod traits {
    pub use crate::traits::monoid::Monoid;
    pub use crate::traits::semigroup::Semigroup;
}

pub use datatypes::*;
pub use error::*;
pub use traits::*;
