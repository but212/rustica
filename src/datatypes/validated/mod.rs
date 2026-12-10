#![doc = include_str!("../../../docs/datatypes/validated.md")]

mod combinators;
mod core;
pub mod iter;

pub use core::{NonEmptyErrors, Validated};
pub use iter::*;

#[cfg(test)]
#[allow(clippy::missing_panics_doc)]
mod tests {
    use super::Validated;
    use crate::traits::semigroup::Semigroup;
    use alloc::format;
    use alloc::string::String;
    use alloc::string::ToString;
    use quickcheck_macros::quickcheck;

    // Algebraic laws
    #[test]
    #[should_panic(expected = "requires at least one error")]
    fn invalid_many_rejects_empty_input() {
        let _: Validated<(), String> = Validated::invalid_many(core::iter::empty());
    }

    #[test]
    fn try_invalid_many_reports_empty_input() {
        let result: Option<Validated<(), String>> =
            Validated::try_invalid_many(core::iter::empty());
        assert!(result.is_none());
    }

    #[quickcheck]
    fn prop_validated_functor_identity(val: i32) -> bool {
        let v: Validated<i32, String> = Validated::valid(val);
        v.clone().map(|x| x) == v
    }

    #[quickcheck]
    fn prop_validated_typeclass_laws(
        v1: Validated<i16, String>, s1: Validated<String, String>, s2: Validated<String, String>,
        s3: Validated<String, String>,
    ) -> bool {
        let f = |x: i16| i32::from(x) + 1;
        let g = |x: i32| x * 2;
        let functor_comp = v1.clone().map(f).map(g) == v1.clone().map(|x| g(f(x)));

        let func: Validated<fn(i16) -> i32, String> = Validated::valid(|x| i32::from(x) * 2);
        let apply_ok =
            func.zip_with(v1.clone(), |f_fn, x| f_fn(x)) == v1.clone().map(|x| i32::from(x) * 2);

        let assoc =
            s1.clone().combine(s2.clone()).combine(s3.clone()) == s1.combine(s2.combine(s3));

        functor_comp && apply_ok && assoc
    }

    #[test]
    fn combine_accumulates_errors_in_left_to_right_order() {
        let left = Validated::<String, String>::invalid("e1".into());
        let right = Validated::<String, String>::invalid("e2".into());
        assert_eq!(
            left.combine(right).error_slice(),
            &["e1".to_string(), "e2".to_string()]
        );
    }

    #[test]
    fn test_validated_core_conversions_and_mapping() {
        let valid: Validated<i32, &str> = Validated::valid(42);
        assert!(valid.is_valid());
        let invalid: Validated<i32, &str> = Validated::invalid("error");
        assert!(invalid.is_invalid());

        let result: Result<i32, &str> = Err("error");
        assert_eq!(Validated::from(result), invalid);

        let some = Some(42);
        assert_eq!(
            Validated::from_option(some, "missing"),
            Validated::valid(42)
        );
        let none: Option<i32> = None;
        assert_eq!(
            Validated::from_option(none, "missing"),
            Validated::invalid("missing")
        );

        let mapped = invalid.map_err(|error| format!("Error: {error}"));
        assert_eq!(mapped, Validated::invalid("Error: error".to_string()));
    }

    // Interop and recovery
    #[test]
    fn test_validated_recovery_and_interop() {
        let invalid: Validated<i32, String> =
            Validated::invalid_many(["e1".to_string(), "e2".to_string()]);

        let res = invalid.clone().into_result_first_error();
        assert_eq!(res, Err("e1".to_string()));
        assert_eq!(
            Validated::<i32, String>::from(&Ok::<i32, String>(42)),
            Validated::valid(42)
        );

        let recovered = invalid.clone().recover_with(0);
        assert_eq!(recovered.unwrap(), 0);

        assert_eq!(Validated::<i32, &str>::valid(10).unwrap_or(0), 10);
        assert_eq!(invalid.into_option(), None);
    }

    // Complex validation
    #[test]
    fn test_validated_complex_registration_scenario() {
        #[derive(Debug, PartialEq, Clone)]
        struct User {
            name: String,
            age: u8,
            email: String,
        }

        let validate_name = |n: &str| {
            if n.len() >= 2 {
                Validated::valid(n.to_string())
            } else {
                Validated::invalid("Name too short".into())
            }
        };
        let validate_age = |a: u8| {
            if a >= 18 {
                Validated::valid(a)
            } else {
                Validated::invalid("Must be adult".into())
            }
        };
        let validate_email = |e: &str| {
            if e.contains('@') {
                Validated::valid(e.to_string())
            } else {
                Validated::invalid("Invalid email".into())
            }
        };

        let result =
            validate_name("A").zip_with3(validate_age(10), validate_email("bad"), |n, a, e| User {
                name: n,
                age: a,
                email: e,
            });

        assert_eq!(result.error_slice().len(), 3);
        assert!(result.error_slice().contains(&"Name too short".to_string()));

        let success = validate_name("John").zip_with3(
            validate_age(25),
            validate_email("john@doe.com"),
            |n, a, e| User {
                name: n,
                age: a,
                email: e,
            },
        );
        assert!(success.is_valid());
    }

    #[cfg(feature = "serde")]
    #[test]
    fn test_validated_serialization() {
        use serde_json;

        let invalid: Validated<i32, String> = Validated::invalid("error".to_string());
        let json = serde_json::to_string(&invalid).unwrap();
        let back: Validated<i32, String> = serde_json::from_str(&json).unwrap();
        assert_eq!(invalid, back);
        assert!(serde_json::from_str::<Validated<i32, String>>(r#"{"Invalid":[]}"#).is_err());
    }
}
