#[path = "support/harness.rs"]
pub mod harness;

use harness::TrackingAllocator;

#[global_allocator]
static GLOBAL: TrackingAllocator = TrackingAllocator;

mod datatypes {
    pub mod choice;
    pub mod context_error;
    pub mod free;
    pub mod lens;
    pub mod monad_comparison;
    pub mod operational;
    pub mod prism;
    pub mod validated;
}

use datatypes::choice::choice_benchmarks;
use datatypes::context_error::context_error_benchmarks;
use datatypes::free::free_benchmarks;
use datatypes::lens::lens_benchmarks;
use datatypes::monad_comparison::monad_comparison_benchmarks;
use datatypes::operational::operational_benchmarks;
use datatypes::prism::prism_benchmarks;
use datatypes::validated::validated_benchmarks;

fn main() {
    validated_benchmarks();
    lens_benchmarks();
    prism_benchmarks();
    free_benchmarks();
    operational_benchmarks();
    choice_benchmarks();
    monad_comparison_benchmarks();
    context_error_benchmarks();
}
