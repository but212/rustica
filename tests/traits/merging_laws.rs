use quickcheck_macros::quickcheck;
use rustica::traits::monoid::Monoid;
use rustica::traits::semigroup::Semigroup;
use std::collections::{BTreeMap, BTreeSet};

fn check_semigroup_associativity<T: Semigroup + PartialEq + Clone>(a: T, b: T, c: T) -> bool {
    a.clone().combine(b.clone()).combine(c.clone()) == a.combine(b.combine(c))
}

fn check_monoid_laws<T: Monoid + PartialEq + Clone>(a: T, b: T, c: T) -> bool {
    let identity = T::empty().combine(a.clone()) == a && a.clone().combine(T::empty()) == a;
    identity && check_semigroup_associativity(a, b, c)
}

#[quickcheck]
fn string_monoid_laws(a: String, b: String, c: String) -> bool {
    check_monoid_laws(a, b, c)
}

#[quickcheck]
fn vec_monoid_laws(a: Vec<i32>, b: Vec<i32>, c: Vec<i32>) -> bool {
    check_monoid_laws(a, b, c)
}

#[quickcheck]
fn btree_map_semigroup_laws(
    a: BTreeMap<u8, String>, b: BTreeMap<u8, String>, c: BTreeMap<u8, String>,
) -> bool {
    check_semigroup_associativity(a, b, c)
}

#[quickcheck]
fn btree_set_semigroup_laws(a: BTreeSet<i32>, b: BTreeSet<i32>, c: BTreeSet<i32>) -> bool {
    check_semigroup_associativity(a, b, c)
}

#[quickcheck]
fn tuple_semigroup_laws(
    a: (String, Vec<i32>), b: (String, Vec<i32>), c: (String, Vec<i32>),
) -> bool {
    check_semigroup_associativity(a, b, c)
}

#[quickcheck]
fn option_semigroup_laws(a: Option<String>, b: Option<String>, c: Option<String>) -> bool {
    a.clone().combine(None) == a
        && None.combine(a.clone()) == a
        && check_semigroup_associativity(a, b, c)
}

#[test]
fn btree_map_combines_overlapping_keys() {
    let a = BTreeMap::from([("k", "v1".to_string())]);
    let b = BTreeMap::from([("k", "v2".to_string())]);
    assert_eq!(a.combine(b).get("k").map(String::as_str), Some("v1v2"));
}
