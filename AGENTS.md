# AGENTS.md

Repository-specific invariants for `rustica` (governed by global Agent Operating Rules for general engineering, TDD, git safety, and review protocols).

## Architectural Primacy & Surface Containment

- **Toolchain & Precedence**: Rust Edition 2024, MSRV 1.88.0. [docs/DESIGN_RATIONALE.md](docs/DESIGN_RATIONALE.md) and [docs/API_GUIDELINES.md](docs/API_GUIDELINES.md) take strict precedence over generic category theory habits.
- **Surface Containment**: Preserve core library boundaries and `#![no_std]` compatibility (`extern crate alloc;`). Never add external dependencies, reintroduce abstractions banned by [docs/DESIGN_RATIONALE.md §1.1](docs/DESIGN_RATIONALE.md#1-governing-architectural-laws), or expose internal machinery in `rustica::prelude` without explicit instruction.
- **SKILL.md Frontmatter**: Emit only single-line scalar strings or inline JSON arrays in frontmatter; never use multiline block scalars (`|` or `>`) or indented list items.

## Domain Invariants & SSOT References

- **Selection & Stack Safety**: Follow [docs/DESIGN_RATIONALE.md §2 (Domain Selection Matrix)](docs/DESIGN_RATIONALE.md#2-domain-selection-matrix) for Rust idiom vs. Rustica selection and [§1.3](docs/DESIGN_RATIONALE.md#1-governing-architectural-laws) for iterative/trampoline evaluation across ASTs (`Free`, `Program`).
- **Data Types & Traits**:
  - Multi-error accumulation: [docs/datatypes/validated.md](docs/datatypes/validated.md) (`Validated<T, E>` / `NonEmptyErrors<E>`)
  - Prioritized fallback: [docs/datatypes/choice.md](docs/datatypes/choice.md) (`Choice<T>`)
  - Pure DSL interpretation AST: [docs/datatypes/free.md](docs/datatypes/free.md) (`Free<F, A>`)
  - Operational monad pipelines: [docs/datatypes/operational.md](docs/datatypes/operational.md) (`Program<H, A>` / `TryProgram<H, A, E>`)
  - Optics: [docs/datatypes/lens.md](docs/datatypes/lens.md) (`Lens`) and [docs/datatypes/prism.md](docs/datatypes/prism.md) (`Prism`)
  - Algebraic combination: [docs/traits/semigroup.md](docs/traits/semigroup.md) and [docs/traits/monoid.md](docs/traits/monoid.md)
- **API & Receiver Conventions**: Follow [docs/API_GUIDELINES.md](docs/API_GUIDELINES.md) (`&self`/`&mut self`/`self`, `as_*`/`to_*`/`into_*`, no `get_` prefix, `run`/`try_run`, `with_*`/`set_*`).

## Repo-Native Verification Commands

Run narrowest-first ([.github/workflows/](.github/workflows/)):

- Unit / targeted test: `cargo test <test_name> --locked`
- Full test suite: `cargo test --all-features --locked`
- Formatting check: `cargo fmt --all -- --check`
- Clippy lints: `cargo clippy --all-targets --all-features --locked -- -D warnings`
- Documentation links: `RUSTDOCFLAGS="-D warnings -D rustdoc::broken_intra_doc_links --cfg docsrs" cargo doc --all-features --no-deps --locked`
- Package validation: `cargo package --all-features --locked`

## Rustica-Specific Review Focus

Extends global Adversarial Review severity with domain-specific failure modes:

- `[P1]`: `no_std` boundary breaks, unsafety leaks, empty `NonEmptyErrors`.
- `[P2]`: Optic law violations, unbounded recursion/stack overflow, broken fallback guarantees.
- `[P3]`: Indirection without polymorphism, emulating Haskell monads where native Rust primitives suffice.
