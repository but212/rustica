//! End-to-end (build + run) comparison of `Free`, `Program`, and a hand-written DSL loop.
//!
//! Fixtures are shared with the `free` and `operational` benchmark modules so that each
//! interpreter executes the same `Add`/`Get` workload.

use crate::datatypes::free::{build_then_chain, run_calc};
use crate::datatypes::operational::{Calculator, build_operational_chain};
use crate::harness::{BenchGroup, MEMORY_DEPTHS};
use std::hint::black_box;

fn run_free(depth: usize) -> i32 {
    run_calc(&build_then_chain(depth))
}

fn run_operational(depth: usize) -> i32 {
    build_operational_chain(depth).run(&mut Calculator::new())
}

#[derive(Clone, Copy)]
enum DslOp {
    Add(i32),
    Get,
}

fn run_dsl_loop(depth: usize) -> i32 {
    let mut ops = Vec::with_capacity(depth);
    for _ in 0..depth.saturating_sub(1) {
        ops.push(DslOp::Add(1));
    }
    ops.push(DslOp::Get);

    let mut state = 0;
    for op in ops {
        match op {
            DslOp::Add(n) => state += n,
            DslOp::Get => return state,
        }
    }
    state
}

/// Compares cumulative heap allocation (build + run) between Free, Program, and DSL loop.
fn bench_monad_memory_churn(group: &mut BenchGroup) {
    for &depth in &MEMORY_DEPTHS {
        group.bench_memory(&format!("free_alloc/{depth}"), || depth, run_free);
        group.bench_memory(&format!("program_alloc/{depth}"), || depth, run_operational);
        group.bench_memory(&format!("dsl_loop_alloc/{depth}"), || depth, run_dsl_loop);
    }
}

pub fn monad_comparison_benchmarks() {
    let mut group = BenchGroup::new("MonadComparison");

    for depth in [10, 100] {
        group.bench_fn(&format!("free_build_and_run/{depth}"), || {
            black_box(run_free(black_box(depth)));
        });

        group.bench_fn(&format!("program_build_and_run/{depth}"), || {
            black_box(run_operational(black_box(depth)));
        });

        group.bench_fn(&format!("dsl_loop/{depth}"), || {
            black_box(run_dsl_loop(black_box(depth)));
        });
    }

    bench_monad_memory_churn(&mut group);
}
