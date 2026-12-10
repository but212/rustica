# Datatypes

Functional data types and containers with core algebraic trait implementations.

## Available Data Types

### Error Handling & Fallback

- `validated`: Accumulating error handling.
- `choice`: Non-empty ordered collection with fallback semantics.

### Monadic & DSL Types

- `free`: Free monad for DSL construction and deferred interpretation.
- `operational`: Statically-typed operational monad with command-handler dispatch.

### Optics

- `lens`: Bidirectional accessors for product types (structs).
- `prism`: Bidirectional accessors for sum types (enums).
