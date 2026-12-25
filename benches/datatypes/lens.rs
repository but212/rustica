use crate::harness::BenchGroup;
use rustica::datatypes::lens::Lens;
use std::hint::black_box;

#[derive(Clone, Debug, PartialEq)]
struct Person {
    name: String,
    age: u32,
}

#[derive(Clone, Debug, PartialEq)]
struct ZipCode {
    code: u32,
}

#[derive(Clone, Debug, PartialEq)]
struct Address {
    city: String,
    zip: ZipCode,
}

#[derive(Clone, Debug, PartialEq)]
struct Company {
    name: String,
    address: Address,
}

// `Lens::set`/`set_always` delegate to `modify`/`modify_always`, so the set benchmarks
// cover both code paths.
pub fn lens_benchmarks() {
    let mut group = BenchGroup::new("Lens");

    let person = Person {
        name: "Alice".to_string(),
        age: 30,
    };

    let name_lens = Lens::new(
        |person: &Person| &person.name,
        |person: Person, name: String| Person { name, ..person },
    );

    let company = Company {
        name: "Acme Corp".to_string(),
        address: Address {
            city: "Metropolis".to_string(),
            zip: ZipCode { code: 10001 },
        },
    };

    let company_lens = Lens::new(
        |c: &Company| &c.address,
        |c, address| Company { address, ..c },
    );
    let address_lens = Lens::new(|a: &Address| &a.zip, |a, zip| Address { zip, ..a });
    let zip_lens = Lens::new(|z: &ZipCode| &z.code, |_z, code| ZipCode { code });

    let code_lens = company_lens.then(address_lens).then(zip_lens);

    // Timing: getter overhead (direct borrow vs view vs to_value)
    group.bench_fn("direct_borrow_baseline", || {
        black_box(&person.name);
    });

    group.bench_fn("view_borrow", || {
        black_box(name_lens.view(black_box(&person)));
    });

    group.bench_fn("to_value_owned", || {
        black_box(name_lens.to_value(black_box(&person)));
    });

    // Timing: set operations
    group.bench_batched(
        "set_same_value",
        || (person.clone(), "Alice".to_string()),
        |(p, val)| name_lens.set(p, val),
    );

    group.bench_batched(
        "set_always_same_value",
        || (person.clone(), "Alice".to_string()),
        |(p, val)| name_lens.set_always(p, val),
    );

    group.bench_batched(
        "set_different_value",
        || (person.clone(), "Bob".to_string()),
        |(p, val)| name_lens.set(p, val),
    );

    // Timing: 3-level composition
    group.bench_fn("composed_3level_view", || {
        black_box(code_lens.view(black_box(&company)));
    });

    group.bench_batched(
        "composed_3level_set_same_value",
        || company.clone(),
        |c| code_lens.set(c, 10001),
    );

    group.bench_batched(
        "composed_3level_set_different_value",
        || company.clone(),
        |c| code_lens.set(c, 90210),
    );

    // Memory
    group.bench_memory(
        "mem_view_borrow",
        || person.clone(),
        |p| {
            black_box(name_lens.view(&p));
        },
    );

    group.bench_memory(
        "mem_to_value_owned",
        || person.clone(),
        |p| name_lens.to_value(&p),
    );

    group.bench_memory(
        "mem_set_same_value",
        || (person.clone(), "Alice".to_string()),
        |(p, val)| name_lens.set(p, val),
    );

    group.bench_memory(
        "mem_set_always_same_value",
        || (person.clone(), "Alice".to_string()),
        |(p, val)| name_lens.set_always(p, val),
    );

    group.bench_memory(
        "mem_set_different_value",
        || (person.clone(), "Bob".to_string()),
        |(p, val)| name_lens.set(p, val),
    );

    group.bench_memory(
        "mem_composed_3level_view",
        || company.clone(),
        |c| {
            black_box(code_lens.view(&c));
        },
    );

    group.bench_memory(
        "mem_composed_3level_set_same_value",
        || company.clone(),
        |c| code_lens.set(c, 10001),
    );
}
