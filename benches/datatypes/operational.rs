use crate::harness::{BenchGroup, MEMORY_DEPTHS, SCALING_DEPTHS};
use rustica::datatypes::operational::{Command, Handler, Program};

pub(crate) struct Add(i32);
impl Command for Add {
    type Output = ();
}

pub(crate) struct Get;
impl Command for Get {
    type Output = i32;
}

pub(crate) struct Calculator {
    current: i32,
}

impl Calculator {
    pub(crate) const fn new() -> Self {
        Self { current: 0 }
    }
}

impl Handler<Add> for Calculator {
    fn handle(&mut self, cmd: Add) {
        self.current += cmd.0;
    }
}

impl Handler<Get> for Calculator {
    fn handle(&mut self, _cmd: Get) -> i32 {
        self.current
    }
}

pub(crate) fn build_operational_chain(depth: usize) -> Program<Calculator, i32> {
    let mut program: Program<Calculator, ()> = Add(1).suspend();
    for _ in 1..depth.saturating_sub(1) {
        program = program.then(Add(1).suspend());
    }
    program.then(Get.suspend())
}

fn build_mixed_operational_chain(depth: usize) -> Program<Calculator, ()> {
    let mut program: Program<Calculator, ()> = Add(1).suspend();
    // Each level wraps the accumulated chain on both sides to reproduce mixed association.
    for _ in 1..depth {
        program = Add(1).suspend().then(program.then(Add(1).suspend()));
    }
    program
}

/// Measures heap allocation of `Program::run` across tree depths, excluding construction.
fn bench_memory_churn(group: &mut BenchGroup) {
    for &depth in &MEMORY_DEPTHS {
        group.bench_memory(
            &format!("memory_churn/{depth}"),
            || build_operational_chain(depth),
            |program| program.run(&mut Calculator::new()),
        );
    }
}

pub fn operational_benchmarks() {
    let mut group = BenchGroup::new("Operational");

    for &depth in &SCALING_DEPTHS {
        group.sample_for_depth(depth);

        group.bench_batched(
            &format!("build_only/{depth}"),
            || (),
            |()| build_operational_chain(depth),
        );

        group.bench_batched(
            &format!("run_chain/{depth}"),
            || build_operational_chain(depth),
            |program| program.run(&mut Calculator::new()),
        );

        group.bench_batched(
            &format!("drop_chain/{depth}"),
            || build_operational_chain(depth),
            drop,
        );

        group.bench_batched(
            &format!("mixed_build_only/{depth}"),
            || (),
            |()| build_mixed_operational_chain(depth),
        );

        group.bench_batched(
            &format!("mixed_run_chain/{depth}"),
            || build_mixed_operational_chain(depth),
            |program| program.run(&mut Calculator::new()),
        );

        group.bench_batched(
            &format!("mixed_drop_chain/{depth}"),
            || build_mixed_operational_chain(depth),
            drop,
        );
    }

    bench_memory_churn(&mut group);
}
