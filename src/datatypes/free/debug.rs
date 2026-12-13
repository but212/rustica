use core::fmt;

use alloc::sync::Arc;

use super::{AnyValue, Free, Node};

const MAX_DEBUG_RECURSION: usize = 8;
const MAX_SPINE_DEPTH: usize = 10;

struct DebugFree<'a, F, A>(&'a Free<F, A>, usize);

type SpineLink<F> = fn(&Node<F, AnyValue>) -> Option<&Arc<Free<F, AnyValue>>>;

// Counts consecutive `link` nodes starting at `cur`.
fn spine_len<F>(mut cur: &Free<F, AnyValue>, link: SpineLink<F>) -> usize {
    let mut len = 0;
    while let Some(next) = cur.node.as_ref().and_then(link) {
        len += 1;
        cur = next;
    }
    len
}

impl<F: fmt::Debug, A: fmt::Debug> fmt::Debug for DebugFree<'_, F, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_free(self.0, f, self.1)
    }
}

/// Formats a `Free` node recursively.
///
/// # Errors
///
/// Returns [`fmt::Error`] if formatting fails.
fn fmt_free<F: fmt::Debug, A: fmt::Debug>(
    free: &Free<F, A>, f: &mut fmt::Formatter<'_>, depth: usize,
) -> fmt::Result {
    let node = free.node();
    if depth >= MAX_DEBUG_RECURSION {
        return match node {
            Node::Pure(_) => write!(f, "Pure(..)"),
            Node::Suspend(cmd, _) => f.debug_tuple("Suspend").field(cmd).field(&"..").finish(),
            Node::Bind(_, _) => write!(f, "Bind(..)"),
            Node::Then(_, _) => write!(f, "Then(..)"),
            Node::Zip(_, _, _) => write!(f, "Zip(..)"),
        };
    }

    match node {
        Node::Pure(a) => f.debug_tuple("Pure").field(a).finish(),
        Node::Suspend(cmd, _) => f
            .debug_tuple("Suspend")
            .field(cmd)
            .field(&"<continuation>")
            .finish(),
        Node::Bind(sub, _) => {
            let spine_depth = 1 + spine_len(sub, |node| match node {
                Node::Bind(next, _) => Some(next),
                _ => None,
            });
            if spine_depth > MAX_SPINE_DEPTH {
                f.debug_tuple("Bind")
                    .field(&format_args!("depth: {spine_depth}"))
                    .field(&"<continuation>")
                    .finish()
            } else {
                f.debug_tuple("Bind")
                    .field(&DebugFree(sub, depth + 1))
                    .field(&"<continuation>")
                    .finish()
            }
        },
        Node::Then(left, right) => {
            let left_depth = 1 + spine_len(left, |node| match node {
                Node::Then(next, _) => Some(next),
                _ => None,
            });
            let right_depth = 1 + spine_len(right, |node| match node {
                Node::Then(_, next) => Some(next),
                _ => None,
            });

            let max_depth = left_depth.max(right_depth);
            if max_depth > MAX_SPINE_DEPTH {
                f.debug_tuple("Then")
                    .field(&format_args!("depth: {max_depth}"))
                    .finish()
            } else {
                f.debug_tuple("Then")
                    .field(&DebugFree(left, depth + 1))
                    .field(&DebugFree(right, depth + 1))
                    .finish()
            }
        },
        Node::Zip(left, right, _) => f
            .debug_tuple("Zip")
            .field(&DebugFree(left, depth + 1))
            .field(&DebugFree(right, depth + 1))
            .field(&"<combiner>")
            .finish(),
    }
}

impl<F: fmt::Debug, A: fmt::Debug> fmt::Debug for Free<F, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_free(self, f, 0)
    }
}

#[cfg(test)]
#[allow(clippy::missing_panics_doc)]
mod tests {
    use alloc::format;

    use super::*;
    use crate::datatypes::free::fixtures::*;

    #[test]
    fn test_debug_format_contracts() {
        let pure_val: Free<TestCmd, i32> = Free::pure(99);
        assert_eq!(format!("{pure_val:?}"), "Pure(99)");

        let first: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(1));
        assert_eq!(
            format!("{first:?}"),
            "Suspend(Increment(1), \"<continuation>\")"
        );

        let bind: Free<TestCmd, ()> = first.and_then(|()| Free::suspend(TestCmd::Increment(2)));
        assert_eq!(
            format!("{bind:?}"),
            "Bind(Suspend(Increment(1), \"<continuation>\"), \"<continuation>\")"
        );

        let then: Free<TestCmd, ()> = first.then(Free::suspend(TestCmd::Increment(2)));
        assert_eq!(
            format!("{then:?}"),
            "Then(Suspend(Increment(1), \"<continuation>\"), Suspend(Increment(2), \"<continuation>\"))"
        );

        let zipped: Free<TestCmd, i32> = Free::<TestCmd, i32>::suspend(TestCmd::Fetch).zip_with(
            Free::<TestCmd, i32>::suspend(TestCmd::Increment(2)),
            |a, b| a + b,
        );
        assert_eq!(
            format!("{zipped:?}"),
            "Zip(Suspend(Fetch, \"<continuation>\"), Suspend(Increment(2), \"<continuation>\"), \"<combiner>\")"
        );
    }

    #[test]
    fn test_debug_long_spines_report_depth() {
        let mut bind_p: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(1));
        for _ in 0..25 {
            bind_p = bind_p.and_then(|()| Free::suspend(TestCmd::Increment(1)));
        }
        assert_eq!(format!("{bind_p:?}"), "Bind(depth: 25, \"<continuation>\")");

        let mut then_p: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(1));
        for _ in 0..25 {
            then_p = Free::<TestCmd, ()>::suspend(TestCmd::Increment(1)).then(then_p);
        }
        assert_eq!(format!("{then_p:?}"), "Then(depth: 25)");
    }

    #[test]
    fn test_deep_ast_debug_bounded() {
        let mixed = {
            let mut p: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(1));
            for i in 0..50_000 {
                p = if i % 2 == 0 {
                    p.then(Free::suspend(TestCmd::Increment(1)))
                } else {
                    p.and_then(|()| Free::suspend(TestCmd::Increment(1)))
                };
            }
            p
        };
        let zigzag = {
            let x: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(1));
            let y: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(2));
            let mut p: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(0));
            for _ in 0..25_000 {
                p = x.clone().then(p).then(y.clone());
            }
            p
        };

        let cases = [
            (
                "left_then",
                format!("{:?}", then_chain(50_000)),
                Some("Then(depth: 50000)"),
            ),
            ("mixed_bind_then", format!("{mixed:?}"), None),
            (
                "right_zip",
                format!("{:?}", right_zip_chain(50_000)),
                Some("Zip(..)"),
            ),
            ("zigzag_then", format!("{zigzag:?}"), None),
        ];
        for (label, debug_str, expected_substr) in cases {
            assert_ne!(debug_str, "", "{label} debug output must be non-empty");
            if let Some(substr) = expected_substr {
                assert!(
                    debug_str.contains(substr),
                    "{label}: expected {substr:?} in {debug_str:?}"
                );
            }
        }
    }

    #[test]
    fn test_debug_truncates_at_max_spine_depth() {
        let mut bind_p: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(1));
        for _ in 0..MAX_SPINE_DEPTH {
            bind_p = bind_p.and_then(|()| Free::suspend(TestCmd::Increment(1)));
        }
        let bind_s = format!("{bind_p:?}");
        assert!(!bind_s.contains("depth:"));
        assert!(bind_s.contains("Bind(..)"));

        let left_then_s = format!("{:?}", then_chain(MAX_SPINE_DEPTH));
        assert!(!left_then_s.contains("depth:"));
        assert!(left_then_s.contains("Then(..)"));

        let mut right_then_p: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(1));
        for _ in 0..MAX_SPINE_DEPTH {
            right_then_p = Free::<TestCmd, ()>::suspend(TestCmd::Increment(1)).then(right_then_p);
        }
        let right_then_s = format!("{right_then_p:?}");
        assert!(!right_then_s.contains("depth:"));
        assert!(right_then_s.contains("Then(..)"));

        let mut left_zip: Free<TestCmd, i32> = Free::pure(0);
        for _ in 0..MAX_SPINE_DEPTH {
            left_zip =
                left_zip.zip_with(Free::<TestCmd, i32>::suspend(TestCmd::Fetch), |a, b| a + b);
        }
        let zip_s = format!("{left_zip:?}");
        assert!(zip_s.contains("Zip(..)"));
    }
}
