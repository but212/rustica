use crate::harness::{BenchGroup, MEMORY_DEPTHS, SCALING_DEPTHS};
use rustica::datatypes::free::{AnyValue, Free};
use std::hint::black_box;
use std::sync::Arc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum CalcOp {
    Add(i32),
    Get,
}

impl CalcOp {
    fn add(n: i32) -> Free<Self, ()> {
        Free::suspend(Self::Add(n))
    }

    fn get() -> Free<Self, i32> {
        Free::suspend(Self::Get)
    }
}

pub(crate) fn build_then_chain(depth: usize) -> Free<CalcOp, i32> {
    let mut program: Free<CalcOp, ()> = CalcOp::add(1);
    for _ in 1..depth.saturating_sub(1) {
        program = program.then(CalcOp::add(1));
    }
    program.then(CalcOp::get())
}

fn build_bind_chain(depth: usize) -> Free<CalcOp, i32> {
    let mut program: Free<CalcOp, ()> = CalcOp::add(1);
    for _ in 1..depth.saturating_sub(1) {
        program = program.and_then(|()| CalcOp::add(1));
    }
    program.and_then(|()| CalcOp::get())
}

pub(crate) fn run_calc(program: &Free<CalcOp, i32>) -> i32 {
    let mut state = 0;
    program.run(|op| match op {
        CalcOp::Add(n) => {
            state += n;
            Arc::new(()) as AnyValue
        },
        CalcOp::Get => Arc::new(state) as AnyValue,
    })
}

fn configure_depth(group: &mut BenchGroup, depth: usize) {
    group.sample_for_depth(depth).throughput(depth as u64);
}

/// Compares construction and execution scaling between `then` and `and_then` chains.
fn bench_sequencing_scaling(group: &mut BenchGroup) {
    for &depth in &SCALING_DEPTHS {
        configure_depth(group, depth);

        group.bench_fn(&format!("build_then/{depth}"), || {
            black_box(build_then_chain(depth));
        });

        group.bench_fn(&format!("build_bind/{depth}"), || {
            black_box(build_bind_chain(depth));
        });
    }

    for &depth in &SCALING_DEPTHS {
        configure_depth(group, depth);

        let then_program = build_then_chain(depth);
        let bind_program = build_bind_chain(depth);

        group.bench_fn(&format!("run_then/{depth}"), || {
            black_box(run_calc(&then_program));
        });

        group.bench_fn(&format!("run_bind/{depth}"), || {
            black_box(run_calc(&bind_program));
        });
    }
}

/// Measures heap allocation of `run` across tree depths, excluding construction.
fn bench_memory_churn(group: &mut BenchGroup) {
    for &depth in &MEMORY_DEPTHS {
        group.bench_memory(
            &format!("memory_churn/{depth}"),
            || build_then_chain(depth),
            |program| run_calc(&program),
        );
    }
}

pub fn free_benchmarks() {
    let mut group = BenchGroup::new("Free");

    bench_sequencing_scaling(&mut group);
    bench_memory_churn(&mut group);
}
