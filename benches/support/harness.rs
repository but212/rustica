//! Minimalist zero-dependency benchmark harness for benchmarks.
//!
//! Provides lightweight benchmarking functionality measuring execution time
//! using standard library primitives (`std::time::Instant` and `std::hint::black_box`).

// Casts operate on iteration counts, sample sizes, and byte totals far below the lossy thresholds.
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_precision_loss,
    clippy::cast_sign_loss
)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::fs::{File, OpenOptions};
use std::hint::black_box;
use std::io::Write;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::{Duration, Instant};

/// Default number of warmup iterations before measurement.
pub const DEFAULT_WARMUP_ITERS: usize = 10;
/// Default number of measurement iterations.
pub const DEFAULT_MEASURE_ITERS: usize = 1000;
/// Default number of routine repetitions per timing sample to amortize timer overhead.
pub const DEFAULT_BATCH_ITERS: usize = 10;

/// Chain depths for construction/execution scaling benchmarks.
pub const SCALING_DEPTHS: [usize; 4] = [10, 100, 1000, 5000];
/// Chain depths for heap allocation benchmarks.
pub const MEMORY_DEPTHS: [usize; 3] = [10, 100, 1000];

/// A global tracking allocator to measure heap memory allocations.
pub struct TrackingAllocator;
static TOTAL_ALLOCATED: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for TrackingAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        TOTAL_ALLOCATED.fetch_add(layout.size(), Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }
}

fn total_allocated_bytes() -> usize {
    TOTAL_ALLOCATED.load(Ordering::Relaxed)
}

/// A collection of benchmark measurements for a single benchmark group.
pub struct BenchGroup<'a> {
    name: &'a str,
    warmup_iters: usize,
    measure_iters: usize,
    batch_iters: usize,
    /// Elements processed per operation, reported as throughput when set.
    throughput: Option<u64>,
    markdown_rows: Vec<String>,
}

impl<'a> BenchGroup<'a> {
    /// Creates a new benchmark group with the given name.
    #[must_use]
    pub const fn new(name: &'a str) -> Self {
        Self {
            name,
            warmup_iters: DEFAULT_WARMUP_ITERS,
            measure_iters: DEFAULT_MEASURE_ITERS,
            batch_iters: DEFAULT_BATCH_ITERS,
            throughput: None,
            markdown_rows: Vec::new(),
        }
    }

    /// Resets sampling to defaults, reducing it for deep chains (`depth >= 1000`)
    /// whose single iteration already dominates timer overhead.
    pub const fn sample_for_depth(&mut self, depth: usize) -> &mut Self {
        if depth >= 1000 {
            self.batch_iters = 1;
            self.measure_iters = 100;
        } else {
            self.batch_iters = DEFAULT_BATCH_ITERS;
            self.measure_iters = DEFAULT_MEASURE_ITERS;
        }
        self.warmup_iters = DEFAULT_WARMUP_ITERS;
        self
    }

    /// Sets the elements-per-operation throughput annotation for subsequent benchmarks.
    pub const fn throughput(&mut self, elements: u64) -> &mut Self {
        self.throughput = Some(elements);
        self
    }

    /// Runs a benchmark function measuring the closure execution.
    pub fn bench_fn<F>(&mut self, bench_name: &str, mut routine: F)
    where
        F: FnMut(),
    {
        for _ in 0..self.warmup_iters {
            for _ in 0..self.batch_iters {
                routine();
            }
        }

        let mut durations = Vec::with_capacity(self.measure_iters);
        let batch_u32 = self.batch_iters as u32;
        for _ in 0..self.measure_iters {
            let start = Instant::now();
            for _ in 0..self.batch_iters {
                routine();
            }
            durations.push(start.elapsed() / batch_u32);
        }

        self.report_results(bench_name, &durations);
    }

    /// Runs a batched benchmark where `setup` builds fresh owned input outside the timed
    /// interval and `routine` consumes it. Outputs are dropped outside the timed interval.
    pub fn bench_batched<I, O, S, R>(&mut self, bench_name: &str, mut setup: S, mut routine: R)
    where
        S: FnMut() -> I,
        R: FnMut(I) -> O,
    {
        for _ in 0..self.warmup_iters {
            for _ in 0..self.batch_iters {
                black_box(routine(setup()));
            }
        }

        let mut durations = Vec::with_capacity(self.measure_iters);
        let batch_u32 = self.batch_iters as u32;
        for _ in 0..self.measure_iters {
            let states: Vec<I> = (0..self.batch_iters).map(|_| setup()).collect();
            let mut outputs: Vec<O> = Vec::with_capacity(self.batch_iters);
            let start = Instant::now();
            for state in states {
                outputs.push(routine(state));
            }
            let elapsed = start.elapsed();
            black_box(&outputs);
            drop(outputs);
            durations.push(elapsed / batch_u32);
        }

        self.report_results(bench_name, &durations);
    }

    /// Measures the heap bytes allocated by `routine` consuming the input built by `setup`.
    ///
    /// Allocation volume is deterministic, so one warmup run (absorbing lazy initialization)
    /// is followed by a single measured run.
    pub fn bench_memory<I, O, S, R>(&mut self, bench_name: &str, mut setup: S, mut routine: R)
    where
        S: FnMut() -> I,
        R: FnMut(I) -> O,
    {
        black_box(routine(setup()));

        let state = setup();
        let before = total_allocated_bytes();
        let output = routine(state);
        let bytes = total_allocated_bytes().saturating_sub(before);
        black_box(&output);
        drop(output);

        println!(
            "{}/{:<30} ... mean: {:>9} B  median: {:>9} B  p95: {:>9} B  min: {:>9} B  max: {:>9} B  (1 iters)",
            self.name, bench_name, bytes, bytes, bytes, bytes, bytes
        );
        self.push_markdown_row(
            bench_name,
            &format!("{bytes} B"),
            &format!("{bytes} B"),
            &format!("{bytes} B"),
            &format!("{bytes} B"),
            &format!("{bytes} B"),
            1,
            "-",
        );
    }

    fn report_results(&mut self, bench_name: &str, durations: &[Duration]) {
        let Some(stats) = summarize(durations) else {
            return;
        };

        let throughput_str = match self.throughput {
            Some(elements) if stats.mean > Duration::ZERO => {
                let elem_per_sec = elements as f64 / stats.mean.as_secs_f64();
                format!("{:.2} M elem/s", elem_per_sec / 1_000_000.0)
            },
            _ => String::new(),
        };
        let throughput_suffix = if throughput_str.is_empty() {
            String::new()
        } else {
            format!(" [{throughput_str}]")
        };

        println!(
            "{}/{:<30} ... mean: {:>9?} median: {:>9?} p95: {:>9?} min: {:>9?} max: {:>9?} ({} iters){}",
            self.name,
            bench_name,
            stats.mean,
            stats.median,
            stats.p95,
            stats.min,
            stats.max,
            stats.count,
            throughput_suffix
        );
        self.push_markdown_row(
            bench_name,
            &format!("{:?}", stats.mean),
            &format!("{:?}", stats.median),
            &format!("{:?}", stats.p95),
            &format!("{:?}", stats.min),
            &format!("{:?}", stats.max),
            stats.count,
            if throughput_str.is_empty() {
                "-"
            } else {
                &throughput_str
            },
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn push_markdown_row(
        &mut self, bench_name: &str, mean: &str, median: &str, p95: &str, min: &str, max: &str,
        iters: usize, throughput: &str,
    ) {
        if report_path().is_some() {
            self.markdown_rows.push(format!(
                "| `{bench_name}` | {mean} | {median} | {p95} | {min} | {max} | {iters} | {throughput} |"
            ));
        }
    }
}

impl Drop for BenchGroup<'_> {
    fn drop(&mut self) {
        if self.markdown_rows.is_empty() {
            return;
        }
        let Some(path) = report_path() else {
            return;
        };
        let Ok(mut state) = report_lock().lock() else {
            return;
        };
        let mut file = if *state {
            OpenOptions::new().create(true).append(true).open(path)
        } else {
            if let Some(parent) = path.parent().filter(|p| !p.as_os_str().is_empty()) {
                let _ = std::fs::create_dir_all(parent);
            }
            *state = true;
            File::create(path).and_then(|mut f| {
                writeln!(f, "# Benchmark Results\n")?;
                Ok(f)
            })
        };
        if let Ok(ref mut f) = file {
            let _ = writeln!(f, "## {}\n", self.name);
            let _ = writeln!(
                f,
                "| Benchmark | Mean | Median | P95 | Min | Max | Iterations | Throughput |"
            );
            let _ = writeln!(
                f,
                "| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |"
            );
            for row in &self.markdown_rows {
                let _ = writeln!(f, "{row}");
            }
            let _ = writeln!(f);
        }
    }
}

fn report_path() -> Option<&'static PathBuf> {
    static PATH: OnceLock<Option<PathBuf>> = OnceLock::new();
    PATH.get_or_init(|| {
        std::env::var_os("RUSTICA_BENCH_REPORT")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    })
    .as_ref()
}

fn report_lock() -> &'static Mutex<bool> {
    static INITIALIZED: OnceLock<Mutex<bool>> = OnceLock::new();
    INITIALIZED.get_or_init(|| Mutex::new(false))
}

/// Statistical summary of timing samples.
struct Summary {
    mean: Duration,
    median: Duration,
    p95: Duration,
    min: Duration,
    max: Duration,
    count: usize,
}

fn summarize(durations: &[Duration]) -> Option<Summary> {
    if durations.is_empty() {
        return None;
    }
    let count = durations.len();
    let total: Duration = durations.iter().copied().sum();
    let mean = total / count as u32;

    let mut sorted = durations.to_vec();
    sorted.sort_unstable();

    let median = if count % 2 == 1 {
        sorted[count / 2]
    } else {
        (sorted[count / 2 - 1] + sorted[count / 2]) / 2
    };
    let p95_idx = ((count as f64 * 0.95).ceil() as usize)
        .saturating_sub(1)
        .min(count - 1);

    Some(Summary {
        mean,
        median,
        p95: sorted[p95_idx],
        min: sorted[0],
        max: sorted[count - 1],
        count,
    })
}
