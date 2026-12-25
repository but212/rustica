# Rustica

[![Crates.io](https://img.shields.io/crates/v/rustica.svg)](https://crates.io/crates/rustica)
[![Documentation](https://docs.rs/rustica/badge.svg)](https://docs.rs/rustica)
[![CI](https://github.com/but212/rustica/actions/workflows/rust.yml/badge.svg?branch=main)](https://github.com/but212/rustica/actions/workflows/rust.yml)
[![License](https://img.shields.io/badge/license-Apache--2.0-blue.svg)](./LICENSE)
[![Ask DeepWiki](https://deepwiki.com/badge.svg)](https://deepwiki.com/but212/rustica)

Zero-cost functional abstractions for idiomatic Rust, targeting domain gaps absent from `std` while delegating state, side effects, and control flow to `&mut`, `&`, `?`, and `async`. `#![no_std]` (`alloc` required), Rust 1.88.0+ (Edition 2024).

## Features

- **Algebraic Traits**: [`Semigroup`](docs/traits/semigroup.md) and [`Monoid`](docs/traits/monoid.md) for associative combination and identity values.
- **Validation & Fallback**: [`Validated`](docs/datatypes/validated.md) for multi-error accumulation and [`Choice`](docs/datatypes/choice.md) for non-empty prioritized fallback.
- **Interpreter ASTs**: [`Free`](docs/datatypes/free.md) for reusable multi-pass ASTs and [`Program` / `TryProgram`](docs/datatypes/operational.md) for statically typed operational monads.
- **Optics**: [`Lens`](docs/datatypes/lens.md) and [`Prism`](docs/datatypes/prism.md) for composable, focused data access.
- **Error Context**: Context-accumulating error utilities in `rustica::error`.

## Installation

```bash
cargo add rustica
```

Or in `Cargo.toml` with optional features:

```toml
[dependencies]
rustica = { version = "0.22.1", features = ["full"] }
```

### Feature Flags

- `serde`: `serde` serialization/deserialization (`no_std` + `alloc`).
- `quickcheck`: `Arbitrary` implementations for property-based testing.
- `full`: `serde` + `quickcheck`.

## Examples

### Error Accumulation & Audited Fallback

```rust
use rustica::prelude::*;

// Multi-error accumulation with Validated (Result + ? short-circuits on the first error)
let v1: Validated<i32, &str> = Validated::invalid("invalid name");
let v2: Validated<i32, &str> = Validated::invalid("invalid age");
if let Validated::Invalid(errs) = v1.zip_with(v2, |a, b| a + b) {
    let all: Vec<_> = errs.into_iter().collect();
    assert_eq!(all, vec!["invalid name", "invalid age"]);
}

// Non-empty prioritized fallback with full failure audit via Choice
let endpoints = Choice::new("primary.api.com", ["backup1.api.com", "backup2.api.com"]);
if let Validated::Invalid(errs) = endpoints.try_each_validated(|ep| Err::<(), _>(*ep)) {
    let tried: Vec<_> = errs.into_iter().collect();
    assert_eq!(tried, vec!["primary.api.com", "backup1.api.com", "backup2.api.com"]);
}
```

Runnable examples: [`examples/form_validation.rs`](examples/form_validation.rs), [`examples/dsl_interpretation.rs`](examples/dsl_interpretation.rs).

## Documentation

- [API Documentation](https://docs.rs/rustica)
- [Design Rationale](docs/DESIGN_RATIONALE.md) — architectural trade-offs and domain selection matrix
- [API Guidelines](docs/API_GUIDELINES.md) — naming, receiver, and trait conventions
- [Migration Guides](docs/migration/README.md) — upgrading across releases
- [Changelog](./CHANGELOG.md)

## Security

Report vulnerabilities via [SECURITY.md](.github/SECURITY.md).

## License

Licensed under the [Apache License, Version 2.0](./LICENSE).
