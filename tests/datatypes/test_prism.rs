use std::rc::Rc;

use quickcheck_macros::quickcheck;
use rustica::datatypes::prism::Prism;

use super::{Tracked, clone_count, reset_clones};

#[derive(Clone, Debug, PartialEq, Eq)]
enum TestStatus {
    Pending,
    Active(i32),
    Completed(String),
}

impl quickcheck::Arbitrary for TestStatus {
    fn arbitrary(g: &mut quickcheck::Gen) -> Self {
        match u8::arbitrary(g) % 3 {
            0 => Self::Pending,
            1 => Self::Active(i32::arbitrary(g)),
            _ => Self::Completed(String::arbitrary(g)),
        }
    }
}

fn active_prism() -> Prism<
    TestStatus,
    i32,
    impl Fn(&TestStatus) -> Option<&i32> + Clone,
    impl Fn(i32) -> TestStatus + Clone,
> {
    Prism::new(
        |s: &TestStatus| match s {
            TestStatus::Active(n) => Some(n),
            _ => None,
        },
        TestStatus::Active,
    )
}

// Law 1: Review-Preview (Reviewing and then previewing yields the exact same focus)
// preview(review(a)) == Some(&a)
#[quickcheck]
fn test_prism_review_preview_law(a: i32) -> bool {
    let p = active_prism();
    let constructed = p.review(a);
    p.preview(&constructed) == Some(&a)
}

// Law 2: Preview-Review (If preview succeeds, reviewing yields the original structure)
// If preview(s) == Some(a) then review(*a) == s
#[quickcheck]
fn test_prism_preview_review_law(s: TestStatus) -> bool {
    let p = active_prism();
    match (p.preview(&s), &s) {
        (Some(focus), _) => p.review(*focus) == s,
        (None, TestStatus::Active(_)) => false,
        (None, _) => true,
    }
}

#[derive(Clone, PartialEq, Debug)]
enum TrackedEnum {
    Active(Tracked),
    Inactive,
}

#[derive(Clone, PartialEq, Debug)]
enum RcEnum {
    Active(Rc<String>),
    Inactive,
}

#[test]
fn test_prism_set_preserves_sharing() {
    let prism = Prism::new(
        |s: &TrackedEnum| match s {
            TrackedEnum::Active(t) => Some(t),
            TrackedEnum::Inactive => None,
        },
        TrackedEnum::Active,
    );

    let active = TrackedEnum::Active(Tracked(42));
    let inactive = TrackedEnum::Inactive;

    // Contract C-08 & Law L-06: Zero-clone set on same value
    let a1 = active.clone();
    reset_clones();
    let same = prism.set(a1, Tracked(42));
    assert_eq!(
        clone_count(),
        0,
        "set on unchanged value must perform 0 clones"
    );
    assert_eq!(same, TrackedEnum::Active(Tracked(42)));

    // Zero-clone set on variant miss
    let inact1 = inactive.clone();
    reset_clones();
    let miss = prism.set(inact1, Tracked(99));
    assert_eq!(
        clone_count(),
        0,
        "set on non-matching variant must perform 0 clones"
    );
    assert_eq!(miss, TrackedEnum::Inactive);

    // Mutation on different value moves new value and does not clone source focus
    let a2 = active.clone();
    reset_clones();
    let updated = prism.set(a2, Tracked(7));
    assert_eq!(
        clone_count(),
        0,
        "set on different value moves new value and does not clone source focus"
    );
    assert_eq!(updated, TrackedEnum::Active(Tracked(7)));

    // set_always unconditionally reconstructs via review
    let a3 = active.clone();
    reset_clones();
    let always = prism.set_always(a3, Tracked(42));
    assert_eq!(always, TrackedEnum::Active(Tracked(42)));

    // Contract C-09: Exactly 1 clone on modify identity (0 for comparison)
    let a4 = active.clone();
    reset_clones();
    let same_mod = prism.modify(a4, Clone::clone);
    assert_eq!(
        clone_count(),
        1,
        "modify on unchanged value must perform exactly 1 clone for f(current)"
    );
    assert_eq!(same_mod, TrackedEnum::Active(Tracked(42)));

    // modify on non-matching variant: 0 clones
    let inact2 = inactive;
    reset_clones();
    let miss_mod = prism.modify(inact2, Clone::clone);
    assert_eq!(
        clone_count(),
        0,
        "modify on non-matching variant must perform 0 clones"
    );
    assert_eq!(miss_mod, TrackedEnum::Inactive);

    // modify_always unconditionally reconstructs via review
    let a5 = active;
    reset_clones();
    let always_mod = prism.modify_always(a5, Clone::clone);
    assert_eq!(
        clone_count(),
        1,
        "modify_always performs exactly 1 clone for f(current)"
    );
    assert_eq!(always_mod, TrackedEnum::Active(Tracked(42)));

    // Pointer equality preservation
    let rc_prism = Prism::new(
        |s: &RcEnum| match s {
            RcEnum::Active(rc) => Some(rc),
            RcEnum::Inactive => None,
        },
        RcEnum::Active,
    );
    let original_rc = Rc::new("shared-data".to_string());
    let rc_instance = RcEnum::Active(Rc::clone(&original_rc));

    assert_eq!(rc_prism.preview(&RcEnum::Inactive), None);

    let same_rc = rc_prism.set(rc_instance.clone(), Rc::clone(&original_rc));
    match (&rc_instance, &same_rc) {
        (RcEnum::Active(a), RcEnum::Active(b)) => {
            assert!(
                Rc::ptr_eq(a, b),
                "set on same Rc value must preserve pointer equality"
            );
        },
        _ => panic!("expected Active variant"),
    }

    let same_rc_mod = rc_prism.modify(rc_instance.clone(), Rc::clone);
    match (&rc_instance, &same_rc_mod) {
        (RcEnum::Active(a), RcEnum::Active(b)) => {
            assert!(
                Rc::ptr_eq(a, b),
                "modify with identity must preserve pointer equality"
            );
        },
        _ => panic!("expected Active variant"),
    }
}

// Slice 3: 3-Level Composed Chaining (Contract C-10 & Law L-07)
#[derive(Clone, PartialEq, Debug)]
enum Level1 {
    Next(Level2),
    Stop,
}

#[derive(Clone, PartialEq, Debug)]
enum Level2 {
    Next(Level3),
    Stop,
}

#[derive(Clone, PartialEq, Debug)]
enum Level3 {
    Value(Tracked),
    Stop,
}

#[test]
fn test_prism_composed_view() {
    let p1 = Prism::new(
        |s: &Level1| match s {
            Level1::Next(l2) => Some(l2),
            Level1::Stop => None,
        },
        Level1::Next,
    );
    let p2 = Prism::new(
        |s: &Level2| match s {
            Level2::Next(l3) => Some(l3),
            Level2::Stop => None,
        },
        Level2::Next,
    );
    let p3 = Prism::new(
        |s: &Level3| match s {
            Level3::Value(t) => Some(t),
            Level3::Stop => None,
        },
        Level3::Value,
    );

    let target = Level1::Next(Level2::Next(Level3::Value(Tracked(100))));
    let p12 = p1.clone().then(p2.clone());
    let deep = p12.then(p3.clone());

    // 3-level view chaining extracts leaf without cloning
    reset_clones();
    assert_eq!(deep.preview(&target), Some(&Tracked(100)));
    assert_eq!(
        clone_count(),
        0,
        "preview across 3 levels must perform 0 clones"
    );
    assert_eq!(deep.to_value(&target), Some(Tracked(100)));
    assert_eq!(deep.preview(&Level1::Stop), None);
    assert_eq!(deep.preview(&Level1::Next(Level2::Stop)), None);
    assert_eq!(
        deep.preview(&Level1::Next(Level2::Next(Level3::Stop))),
        None
    );
    assert_eq!(p2.preview(&Level2::Stop), None);
    assert_eq!(p3.preview(&Level3::Stop), None);
    assert_eq!(deep.set(Level1::Stop, Tracked(1)), Level1::Stop);

    // Unchanged set performs 0 clones
    let t1 = target.clone();
    reset_clones();
    let same = deep.set(t1, Tracked(100));
    assert_eq!(
        clone_count(),
        0,
        "set with unchanged value across 3 levels must perform 0 clones"
    );
    assert_eq!(same, target);

    // Mutated set reconstructs target
    let t2 = target;
    reset_clones();
    let mutated = deep.set(t2, Tracked(999));
    assert_eq!(
        mutated,
        Level1::Next(Level2::Next(Level3::Value(Tracked(999))))
    );
}

#[derive(Clone, Debug, PartialEq)]
struct Pair<'a> {
    x: &'a str,
}

#[derive(Clone, Debug, PartialEq)]
enum BorrowedEnum<'a> {
    Case(Pair<'a>),
    Empty,
}

#[test]
fn test_borrowed_focus_prism() {
    let p_borrowed = Prism::new(
        |s: &BorrowedEnum<'_>| match s {
            BorrowedEnum::Case(p) => Some(p),
            BorrowedEnum::Empty => None,
        },
        BorrowedEnum::Case,
    );

    let item = BorrowedEnum::Case(Pair { x: "hello" });
    assert_eq!(p_borrowed.preview(&item), Some(&Pair { x: "hello" }));
    assert_eq!(p_borrowed.preview(&BorrowedEnum::Empty), None);
    assert_eq!(p_borrowed.to_value(&item), Some(Pair { x: "hello" }));
}

#[test]
fn test_prism_float_equality_semantics() {
    #[derive(Clone, Debug, PartialEq)]
    enum Number {
        Float(f64),
    }
    let prism = Prism::new(
        |n: &Number| match n {
            Number::Float(f) => Some(f),
        },
        Number::Float,
    );

    let s = Number::Float(-0.0);
    let cases = [
        (prism.set(s.clone(), 0.0), (-0.0f64).to_bits()),
        (prism.set_always(s.clone(), 0.0), (0.0f64).to_bits()),
        (prism.modify(s.clone(), |_| 0.0), (-0.0f64).to_bits()),
        (prism.modify_always(s, |_| 0.0), (0.0f64).to_bits()),
    ];
    for (Number::Float(f), expected_bits) in cases {
        assert_eq!(f.to_bits(), expected_bits);
    }
}

#[derive(Clone, Debug, PartialEq)]
enum TaggedItem {
    Entry { id: u32, tag: String },
    None,
}

#[test]
fn test_prism_always_variants_rebuild_payload_and_return_source_when_absent() {
    let prism = Prism::new(
        |item: &TaggedItem| match item {
            TaggedItem::Entry { id, .. } => Some(id),
            TaggedItem::None => None,
        },
        |id| TaggedItem::Entry {
            id,
            tag: String::new(),
        },
    );

    // Focus is the whole variant payload: review rebuilds it, so `tag` is reset.
    let item = TaggedItem::Entry {
        id: 10,
        tag: "rebuilt".into(),
    };
    let TaggedItem::Entry { id, tag } = prism.set_always(item.clone(), 99) else {
        panic!("focus must stay matched after set_always");
    };
    assert_eq!((id, tag.as_str()), (99, ""));

    let TaggedItem::Entry { id, tag } = prism.modify_always(item, |id| id + 5) else {
        panic!("focus must stay matched after modify_always");
    };
    assert_eq!((id, tag.as_str()), (15, ""));

    let absent = TaggedItem::None;
    assert_eq!(prism.set_always(absent.clone(), 100), TaggedItem::None);
    assert_eq!(prism.modify_always(absent, |id| id + 1), TaggedItem::None);
}

#[test]
fn test_prism_is_send_and_sync() {
    fn assert_send<T: Send>() {}
    fn assert_sync<T: Sync>() {}

    type SimplePrism =
        Prism<TestStatus, i32, fn(&TestStatus) -> Option<&i32>, fn(i32) -> TestStatus>;

    fn assert_send_sync_val<T: Send + Sync>(_: &T) {}

    assert_send::<SimplePrism>();
    assert_sync::<SimplePrism>();
    // Closure-backed prism: the opaque `impl Fn` type must be Send + Sync too.
    assert_send_sync_val(&active_prism());
}
