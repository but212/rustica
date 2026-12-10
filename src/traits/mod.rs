#![doc = include_str!("../../docs/traits/README.md")]

/// Combinable types without identity elements.
pub mod semigroup {
    #![doc = include_str!("../../docs/traits/semigroup.md")]

    use alloc::collections::{BTreeMap, BTreeSet, btree_map::Entry};
    use alloc::string::String;
    use alloc::vec::Vec;

    /// Algebraic structure with an associative binary operation.
    ///
    /// # Laws
    ///
    /// Implementations must satisfy associativity:
    ///
    /// ```text
    /// (a.combine(b)).combine(c) == a.combine(b.combine(c))
    /// ```
    pub trait Semigroup: Sized {
        /// Combines `self` and `other` associatively.
        ///
        /// # Examples
        ///
        /// ```rust
        /// use rustica::traits::semigroup::Semigroup;
        ///
        /// let a = vec![1, 2, 3];
        /// let b = vec![4, 5, 6];
        /// let combined = a.combine(b);
        /// assert_eq!(combined, vec![1, 2, 3, 4, 5, 6]);
        /// ```
        #[must_use]
        fn combine(self, other: Self) -> Self;
    }

    impl Semigroup for String {
        fn combine(self, other: Self) -> Self {
            self + &other
        }
    }

    impl<T> Semigroup for Vec<T> {
        fn combine(mut self, other: Self) -> Self {
            self.extend(other);
            self
        }
    }

    impl<K: Ord, V: Semigroup> Semigroup for BTreeMap<K, V> {
        fn combine(mut self, other: Self) -> Self {
            for (k, v) in other {
                match self.entry(k) {
                    Entry::Occupied(entry) => {
                        let (k, existing) = entry.remove_entry();
                        self.insert(k, existing.combine(v));
                    },
                    Entry::Vacant(entry) => {
                        entry.insert(v);
                    },
                }
            }
            self
        }
    }

    impl<T: Ord> Semigroup for BTreeSet<T> {
        fn combine(mut self, other: Self) -> Self {
            self.extend(other);
            self
        }
    }

    macro_rules! impl_semigroup_tuple {
        ($(($($T:ident : $idx:tt),+)),+ $(,)?) => {
            $(
                impl<$($T: Semigroup),+> Semigroup for ($($T,)+) {
                    fn combine(self, other: Self) -> Self {
                        ($(self.$idx.combine(other.$idx),)+)
                    }
                }
            )+
        };
    }

    impl_semigroup_tuple!(
        (A: 0, B: 1),
        (A: 0, B: 1, C: 2),
        (A: 0, B: 1, C: 2, D: 3),
    );

    impl<T: Semigroup> Semigroup for Option<T> {
        fn combine(self, other: Self) -> Self {
            match (self, other) {
                (Some(a), Some(b)) => Some(a.combine(b)),
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                (None, None) => None,
            }
        }
    }

    #[cfg(test)]
    #[allow(clippy::missing_panics_doc)]
    mod tests {
        use alloc::{borrow::ToOwned, vec::Vec};

        use super::Semigroup;

        #[derive(Clone, Debug, PartialEq, Eq)]
        struct TestSum(i32);

        impl Semigroup for TestSum {
            fn combine(self, other: Self) -> Self {
                Self(self.0 + other.0)
            }
        }

        #[test]
        fn empty_sequence_is_option() {
            let values: Vec<TestSum> = Vec::new();
            assert_eq!(values.into_iter().reduce(Semigroup::combine), None);
        }

        #[derive(Clone, Debug, PartialEq, Eq)]
        struct Max(i32);

        impl super::Semigroup for Max {
            fn combine(self, other: Self) -> Self {
                Self(self.0.max(other.0))
            }
        }

        #[test]
        fn custom_semigroup_combines_values() {
            assert_eq!(Max(5).combine(Max(10)), Max(10));
        }

        #[test]
        fn strings_combine_by_concatenation() {
            let hello = "Hello, ".to_owned();
            assert_eq!(hello.combine("world!".to_owned()), "Hello, world!");
        }
    }
}

/// Combinable types with identity elements.
///
/// This module provides the Monoid trait, which extends Semigroup to add an identity element.
pub mod monoid {
    #![doc = include_str!("../../docs/traits/monoid.md")]

    use alloc::{string::String, vec::Vec};

    use super::semigroup::Semigroup;

    /// A [`Semigroup`] equipped with an identity element [`empty`](Monoid::empty).
    ///
    /// # Laws
    ///
    /// Implementations must satisfy identity laws alongside semigroup associativity:
    ///
    /// ```text
    /// x.combine(Self::empty()) == x           // Right identity
    /// Self::empty().combine(x) == x           // Left identity
    /// (a.combine(b)).combine(c) == a.combine(b.combine(c)) // Associativity
    /// ```
    ///
    /// # Examples
    ///
    /// ```rust
    /// use rustica::traits::monoid::Monoid;
    /// use rustica::traits::semigroup::Semigroup;
    ///
    /// let hello = String::from("Hello");
    /// assert_eq!(hello.clone().combine(String::empty()), hello);
    /// ```
    pub trait Monoid: Semigroup {
        /// Returns the identity element.
        ///
        /// Combining this element with any `x` yields `x`.
        ///
        /// # Examples
        ///
        /// ```rust
        /// use rustica::traits::monoid::Monoid;
        /// use rustica::traits::semigroup::Semigroup;
        ///
        /// let empty_string = String::empty();
        /// let hello = String::from("Hello");
        ///
        /// assert_eq!(hello.clone().combine(empty_string.clone()), hello.clone());
        /// assert_eq!(String::empty().combine(hello.clone()), hello.clone());
        /// ```
        fn empty() -> Self;
    }

    impl<T> Monoid for Vec<T> {
        fn empty() -> Self {
            Self::new()
        }
    }

    impl Monoid for String {
        fn empty() -> Self {
            Self::new()
        }
    }

    /// Combines an iterator of monoid values, returning [`Monoid::empty`] if empty.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use rustica::traits::monoid::{self, Monoid};
    ///
    /// let strings = vec![String::from("Hello"), String::from(" "), String::from("World")];
    /// assert_eq!(monoid::combine_all(strings), String::from("Hello World"));
    ///
    /// let empty: Vec<String> = vec![];
    /// assert_eq!(monoid::combine_all(empty), String::empty());
    /// ```
    pub fn combine_all<M, I>(values: I) -> M
    where
        M: Monoid,
        I: IntoIterator<Item = M>,
    {
        values
            .into_iter()
            .reduce(Semigroup::combine)
            .unwrap_or_else(M::empty)
    }

    /// Combines `value` with itself `n` times, returning [`Monoid::empty`] when `n == 0`.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use rustica::traits::monoid::{self, Monoid};
    ///
    /// let hello = String::from("Hello");
    /// assert_eq!(monoid::repeat(hello, 3), "HelloHelloHello");
    ///
    /// let zero_repeat = monoid::repeat(String::from("World"), 0);
    /// assert_eq!(zero_repeat, String::empty());
    /// ```
    pub fn repeat<M>(value: M, n: usize) -> M
    where
        M: Monoid + Clone,
    {
        combine_all(core::iter::repeat_n(value, n))
    }

    #[cfg(test)]
    #[allow(clippy::missing_panics_doc)]
    mod tests {
        use super::*;
        use alloc::sync::Arc;
        use core::sync::atomic::{AtomicUsize, Ordering};

        #[derive(Debug)]
        struct CloneCounter {
            val: i32,
            clones: Arc<AtomicUsize>,
        }

        impl Clone for CloneCounter {
            fn clone(&self) -> Self {
                self.clones.fetch_add(1, Ordering::SeqCst);
                Self {
                    val: self.val,
                    clones: Arc::clone(&self.clones),
                }
            }
        }

        impl Semigroup for CloneCounter {
            fn combine(self, other: Self) -> Self {
                Self {
                    val: self.val + other.val,
                    clones: self.clones,
                }
            }
        }

        impl Monoid for CloneCounter {
            fn empty() -> Self {
                Self {
                    val: 0,
                    clones: Arc::new(AtomicUsize::new(0)),
                }
            }
        }

        #[test]
        fn test_repeat_clone_efficiency() {
            let counter = Arc::new(AtomicUsize::new(0));
            let item = CloneCounter {
                val: 5,
                clones: Arc::clone(&counter),
            };

            let res = repeat(item, 3);
            assert_eq!(res.val, 15);
            // For n = 3, optimal clone count is exactly 2 (n - 1).
            assert_eq!(counter.load(Ordering::SeqCst), 2);
        }

        #[test]
        fn test_repeat_boundary_cases() {
            let counter = Arc::new(AtomicUsize::new(0));
            let make_item = |val| CloneCounter {
                val,
                clones: Arc::clone(&counter),
            };

            // n = 0: empty element, 0 clones
            let res0 = repeat(make_item(5), 0);
            assert_eq!(res0.val, 0);
            assert_eq!(counter.load(Ordering::SeqCst), 0);

            // n = 1: value itself, 0 clones
            let res1 = repeat(make_item(5), 1);
            assert_eq!(res1.val, 5);
            assert_eq!(counter.load(Ordering::SeqCst), 0);

            // n = 2: 1 clone
            let res2 = repeat(make_item(5), 2);
            assert_eq!(res2.val, 10);
            assert_eq!(counter.load(Ordering::SeqCst), 1);
        }
    }
}
