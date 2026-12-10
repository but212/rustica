// Casts convert small loop indices and element counts, which cannot reach the lossy thresholds.
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss
)]

use crate::harness::BenchGroup;
use rustica::datatypes::validated::Validated;
use rustica::traits::semigroup::Semigroup;
use std::hint::black_box;

fn bench_basic_operations(group: &mut BenchGroup) {
    group.bench_fn("validated_map", || {
        let value = Validated::<i32, String>::valid(black_box(42));
        black_box(value.map(|value| value + 1));
    });

    group.bench_fn("result_map", || {
        let value = Result::<i32, String>::Ok(black_box(42));
        let _ = black_box(value.map(|value| value + 1));
    });

    // Interleaved errors: accumulates size / 2 owned error messages.
    for size in [10_usize, 100_usize] {
        group.bench_batched(
            &format!("sequence_mixed/{size}"),
            || {
                (0..size)
                    .map(|i| {
                        if i % 2 == 0 {
                            Validated::valid(i as i32)
                        } else {
                            Validated::invalid(format!("err_{i}"))
                        }
                    })
                    .collect::<Vec<_>>()
            },
            |values| {
                values
                    .into_iter()
                    .collect::<Validated<Vec<i32>, String>>()
                    .map(|items| items.iter().sum::<i32>())
            },
        );
    }

    // Benchmark iter_errors slice traversal
    let invalid_sample =
        Validated::<i32, String>::invalid_many((0..10).map(|i| format!("err_{i}")));
    group.bench_fn("iter_errors_slice/10", || {
        let mut count = 0;
        for err in invalid_sample.iter_errors() {
            count += err.len();
        }
        black_box(count);
    });
}

fn all_valid(size: usize) -> Vec<Validated<i32, &'static str>> {
    (0..size).map(|i| Validated::valid(i as i32)).collect()
}

fn early_error(size: usize) -> Vec<Validated<i32, &'static str>> {
    let mut v = Vec::with_capacity(size);
    v.push(Validated::invalid("early_error"));
    v.extend((1..size).map(|i| Validated::valid(i as i32)));
    v
}

fn late_error(size: usize) -> Vec<Validated<i32, &'static str>> {
    let mut v = Vec::with_capacity(size);
    v.extend((0..size - 1).map(|i| Validated::valid(i as i32)));
    v.push(Validated::invalid("late_error"));
    v
}

fn early_error_large_payload() -> Vec<Validated<[u64; 16], &'static str>> {
    let mut v = Vec::with_capacity(1000);
    v.push(Validated::invalid("early_error"));
    v.extend((1..1000).map(|i| Validated::valid([i as u64; 16])));
    v
}

fn collect_vec<T, E>(items: Vec<Validated<T, E>>) -> Validated<Vec<T>, E> {
    items.into_iter().collect()
}

type ErrVec = Validated<Vec<i32>, &'static str>;

/// Returns `(small, large)`: one error versus 100 accumulated errors.
fn single_and_bulk_errors() -> (ErrVec, ErrVec) {
    (
        Validated::invalid("err_single"),
        Validated::invalid_many((0..100).map(|_| "err_bulk")),
    )
}

fn bench_bottlenecks_timing(group: &mut BenchGroup) {
    // 1. collect/from_iter overhead: early error vs all valid vs late error
    for size in [10_usize, 100_usize] {
        group.bench_batched(
            &format!("collect_all_valid/{size}"),
            || all_valid(size),
            collect_vec,
        );

        // Early error at index 0: values buffer allocated but abandoned
        group.bench_batched(
            &format!("collect_early_error/{size}"),
            || early_error(size),
            collect_vec,
        );

        // Late error at the last index: accumulates size - 1 valid values first then discards
        group.bench_batched(
            &format!("collect_late_error/{size}"),
            || late_error(size),
            collect_vec,
        );
    }

    // Regression check: early error with large N (1000) and large payload size ([u64; 16] = 128 bytes)
    group.bench_batched(
        "collect_early_error_1000_large_payload",
        early_error_large_payload,
        collect_vec,
    );

    // 2. zip3 composition
    group.bench_fn("zip3_all_valid", || {
        let v1 = Validated::<i32, &'static str>::valid(black_box(1));
        let v2 = Validated::<i32, &'static str>::valid(black_box(2));
        let v3 = Validated::<i32, &'static str>::valid(black_box(3));
        black_box(v1.zip3(v2, v3));
    });

    group.bench_fn("zip3_all_invalid", || {
        let v1 = Validated::<i32, &'static str>::invalid("err1");
        let v2 = Validated::<i32, &'static str>::invalid("err2");
        let v3 = Validated::<i32, &'static str>::invalid("err3");
        black_box(v1.zip3(v2, v3));
    });

    // 3. Semigroup combine asymmetry: small (capacity 1) combined with large (capacity 100) vs large with small
    group.bench_batched(
        "combine_asymmetric_small_into_large",
        single_and_bulk_errors,
        |(small, large)| small.combine(large),
    );

    group.bench_batched(
        "combine_asymmetric_large_into_small",
        single_and_bulk_errors,
        |(small, large)| large.combine(small),
    );

    // 4. from_first_and_iter re-allocation overhead vs single invalid
    group.bench_fn("invalid_single", || {
        black_box(Validated::<i32, &'static str>::invalid("single_error"));
    });

    group.bench_fn("invalid_many_from_exact_iter_10", || {
        let iter = ["e0", "e1", "e2", "e3", "e4", "e5", "e6", "e7", "e8", "e9"];
        black_box(Validated::<i32, &'static str>::invalid_many(iter));
    });
}

fn bench_bottlenecks_memory(group: &mut BenchGroup) {
    // 1. Memory churn for collect with late error (discards collected valid values)
    group.bench_memory(
        "mem_collect_late_error_100",
        || late_error(100),
        collect_vec,
    );

    // 2. Memory churn for single error allocation
    group.bench_memory(
        "mem_invalid_single",
        || (),
        |()| Validated::<i32, &'static str>::invalid("single_error"),
    );

    // 3. Memory churn for asymmetric combine: small.combine(large)
    group.bench_memory(
        "mem_combine_small_into_large",
        single_and_bulk_errors,
        |(small, large)| small.combine(large),
    );

    // 4. Memory churn for zip3 with errors
    group.bench_memory(
        "mem_zip3_all_invalid",
        || (),
        |()| {
            let v1 = Validated::<i32, &'static str>::invalid("err1");
            let v2 = Validated::<i32, &'static str>::invalid("err2");
            let v3 = Validated::<i32, &'static str>::invalid("err3");
            v1.zip3(v2, v3)
        },
    );

    // 5. Memory churn for early error with large payload (verifies lazy values reservation)
    group.bench_memory(
        "mem_collect_early_error_1000_large_payload",
        early_error_large_payload,
        collect_vec,
    );
}

pub fn validated_benchmarks() {
    let mut group = BenchGroup::new("Validated");
    bench_basic_operations(&mut group);
    bench_bottlenecks_timing(&mut group);
    bench_bottlenecks_memory(&mut group);
}
