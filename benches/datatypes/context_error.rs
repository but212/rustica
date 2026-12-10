use crate::harness::BenchGroup;
use rustica::context;
use rustica::error::{ContextError, context_accumulator, with_context_result};
use std::hint::black_box;

static DEPTH_COUNTS: [usize; 3] = [5, 20, 50];

fn bench_context_operations(group: &mut BenchGroup) {
    for count in [2, 3, 50] {
        group.bench_fn(&format!("context_accumulation/{count}"), || {
            let mut error = ContextError::new("core error");
            for index in 0..count {
                error = error.with_context(context!("context {index}"));
            }
            black_box(error);
        });
    }

    for count in [3, 50] {
        let mut error = ContextError::new("core error");
        for index in 0..count {
            error = error.with_context(context!("context {index}"));
        }
        group.bench_fn(&format!("error_chain_formatting/{count}"), || {
            black_box(error.error_chain());
        });
    }
}

fn bench_lazy_context(group: &mut BenchGroup) {
    group.bench_fn("happy_path_lazy", || {
        let result: Result<i32, &str> = Ok(black_box(42));
        let step = black_box(1);
        let _ = black_box(with_context_result(
            result,
            context!("step {} failed", step),
        ));
    });

    group.bench_fn("happy_path_eager", || {
        let result: Result<i32, &str> = Ok(black_box(42));
        let step = black_box(1);
        let _ = black_box(with_context_result(result, format!("step {step} failed")));
    });

    group.bench_fn("error_path_lazy", || {
        let result: Result<i32, &str> = Err(black_box("failed"));
        let step = black_box(1);
        let _ = black_box(with_context_result(
            result,
            context!("step {} failed", step),
        ));
    });

    group.bench_fn("error_path_eager", || {
        let result: Result<i32, &str> = Err(black_box("failed"));
        let step = black_box(1);
        let _ = black_box(with_context_result(result, format!("step {step} failed")));
    });
}

// `sample_contexts` holds 50 `&str` values (800 bytes), far below any stack concern.
#[allow(clippy::large_stack_arrays)]
fn bench_bottlenecks_timing(
    group: &mut BenchGroup, accumulator: &impl Fn(&'static str) -> ContextError<&'static str>,
) {
    // 1. with_contexts batch allocation & reverse overhead
    let sample_contexts = ["layer context"; 50];
    for &count in &DEPTH_COUNTS {
        group.bench_fn(&format!("with_contexts_batch/{count}"), || {
            let err = ContextError::new("core error")
                .with_contexts(sample_contexts[..count].iter().copied());
            black_box(err);
        });
    }

    // 2. Static &str to_string() allocation vs moving an already-owned String
    group.bench_fn("with_context_str_literal", || {
        let err = ContextError::new("core error").with_context(black_box("static error context"));
        black_box(err);
    });

    let pre_allocated = String::from("preallocated error context");
    group.bench_batched(
        "with_context_owned_string",
        || pre_allocated.clone(),
        |context| ContextError::new("core error").with_context(context),
    );

    // 3. context_accumulator invocation deep-cloning all context strings
    group.bench_fn("context_accumulator_invoke", || {
        black_box(accumulator(black_box("query timeout")));
    });
}

fn bench_bottlenecks_memory(
    group: &mut BenchGroup, accumulator: &impl Fn(&'static str) -> ContextError<&'static str>,
) {
    // Heap churn for with_contexts batch (50 items)
    let contexts: Vec<&'static str> = (0..50).map(|_| "diagnostic context layer").collect();
    group.bench_memory(
        "mem_with_contexts_batch_50",
        || (),
        |()| ContextError::new("core error").with_contexts(contexts.iter().copied()),
    );

    // Heap churn for context_accumulator reuse
    group.bench_memory(
        "mem_context_accumulator_invoke",
        || (),
        |()| accumulator("query timeout"),
    );

    // Heap churn for error_chain formatting (50 layers)
    let mut err = ContextError::new("core error");
    for _ in 0..50 {
        err = err.with_context("diagnostic context layer");
    }
    group.bench_memory(
        "mem_error_chain_formatting_50",
        || err.clone(),
        |state| state.error_chain(),
    );
}

pub fn context_error_benchmarks() {
    let mut group = BenchGroup::new("ContextError");
    let accumulator = context_accumulator([
        "database connection layer",
        "sql query execution",
        "transaction coordinator",
        "connection pool checkout",
        "network socket transport",
    ]);

    bench_context_operations(&mut group);
    bench_lazy_context(&mut group);
    bench_bottlenecks_timing(&mut group, &accumulator);
    bench_bottlenecks_memory(&mut group, &accumulator);
}
