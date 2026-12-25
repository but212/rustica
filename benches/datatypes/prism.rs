// Wildcard arms match closed, bench-local enums, keeping the measured match shape unchanged.
#![allow(clippy::match_wildcard_for_single_variants)]

use crate::harness::BenchGroup;
use rustica::datatypes::prism::Prism;
use std::hint::black_box;

#[derive(Clone, Debug, PartialEq)]
enum Status {
    Active(String),
    Inactive,
}

#[derive(Clone, Debug, PartialEq)]
#[allow(dead_code)]
enum Level1 {
    Next(Level2),
    Other,
}

#[derive(Clone, Debug, PartialEq)]
#[allow(dead_code)]
enum Level2 {
    Next(Level3),
    Other,
}

#[derive(Clone, Debug, PartialEq)]
enum Level3 {
    Value(String),
    #[allow(dead_code)]
    Other,
}

// `Prism::set`/`set_always` delegate to `modify`/`modify_always`, so the set benchmarks
// cover both code paths.
pub fn prism_benchmarks() {
    let mut group = BenchGroup::new("Prism");

    let active_status = Status::Active("Alice".to_string());
    let inactive_status = Status::Inactive;

    let active_prism = Prism::new(
        |s: &Status| match s {
            Status::Active(name) => Some(name),
            _ => None,
        },
        Status::Active,
    );

    let l1_prism = Prism::new(
        |l: &Level1| match l {
            Level1::Next(l2) => Some(l2),
            _ => None,
        },
        Level1::Next,
    );

    let l2_prism = Prism::new(
        |l: &Level2| match l {
            Level2::Next(l3) => Some(l3),
            _ => None,
        },
        Level2::Next,
    );

    let l3_prism = Prism::new(
        |l: &Level3| match l {
            Level3::Value(val) => Some(val),
            _ => None,
        },
        Level3::Value,
    );

    let deep_prism = l1_prism.then(l2_prism).then(l3_prism);

    let deep_target = Level1::Next(Level2::Next(Level3::Value("nested_leaf".to_string())));

    // Timing: preview operations
    group.bench_fn("direct_borrow_baseline", || {
        black_box(match &active_status {
            Status::Active(name) => Some(name.as_str()),
            _ => None,
        });
    });

    group.bench_fn("preview_hit", || {
        black_box(active_prism.preview(black_box(&active_status)));
    });

    group.bench_fn("preview_miss", || {
        black_box(active_prism.preview(black_box(&inactive_status)));
    });

    group.bench_fn("to_value_hit", || {
        black_box(active_prism.to_value(black_box(&active_status)));
    });

    // Timing: set operations
    group.bench_batched(
        "set_same_value",
        || (active_status.clone(), "Alice".to_string()),
        |(s, val)| active_prism.set(s, val),
    );

    group.bench_batched(
        "set_always_same_value",
        || (active_status.clone(), "Alice".to_string()),
        |(s, val)| active_prism.set_always(s, val),
    );

    group.bench_batched(
        "set_hit",
        || (active_status.clone(), "Bob".to_string()),
        |(s, val)| active_prism.set(s, val),
    );

    group.bench_batched(
        "set_miss",
        || (inactive_status.clone(), "Bob".to_string()),
        |(s, val)| active_prism.set(s, val),
    );

    // Timing: 3-level composition
    group.bench_fn("composed_3level_preview_hit", || {
        black_box(deep_prism.preview(black_box(&deep_target)));
    });

    group.bench_batched(
        "composed_3level_set_same_value",
        || (deep_target.clone(), "nested_leaf".to_string()),
        |(s, val)| deep_prism.set(s, val),
    );

    group.bench_batched(
        "composed_3level_set_hit",
        || (deep_target.clone(), "updated_leaf".to_string()),
        |(s, val)| deep_prism.set(s, val),
    );

    // Memory
    group.bench_memory(
        "mem_preview_hit",
        || active_status.clone(),
        |s| {
            black_box(active_prism.preview(&s));
        },
    );

    group.bench_memory(
        "mem_to_value_hit",
        || active_status.clone(),
        |s| active_prism.to_value(&s),
    );

    group.bench_memory(
        "mem_set_same_value",
        || (active_status.clone(), "Alice".to_string()),
        |(s, val)| active_prism.set(s, val),
    );

    group.bench_memory(
        "mem_set_always_same_value",
        || (active_status.clone(), "Alice".to_string()),
        |(s, val)| active_prism.set_always(s, val),
    );

    group.bench_memory(
        "mem_set_hit",
        || (active_status.clone(), "Bob".to_string()),
        |(s, val)| active_prism.set(s, val),
    );

    group.bench_memory(
        "mem_composed_3level_preview_hit",
        || deep_target.clone(),
        |s| {
            black_box(deep_prism.preview(&s));
        },
    );

    group.bench_memory(
        "mem_composed_3level_set_same_value",
        || (deep_target.clone(), "nested_leaf".to_string()),
        |(s, val)| deep_prism.set(s, val),
    );
}
