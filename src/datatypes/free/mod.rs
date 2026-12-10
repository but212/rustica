#![doc = include_str!("../../../docs/datatypes/free.md")]

use alloc::sync::Arc;
use alloc::vec::Vec;
use core::any::Any;
use core::fmt::{self, Display};

mod combinators;
mod debug;
mod eval;
#[cfg(test)]
mod fixtures;

/// Errors during [`Free`] evaluation.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum FreeError<E> {
    /// Error returned by the effect interpreter.
    Interpreter(E),
    /// Type mismatch when downcasting an effect result.
    TypeMismatch {
        /// Expected return type name.
        expected: &'static str,
    },
}

impl<E> FreeError<E> {
    /// Returns `true` if this error is from the interpreter.
    pub const fn is_interpreter(&self) -> bool {
        matches!(self, Self::Interpreter(_))
    }

    /// Returns `true` if this error is a type mismatch.
    pub const fn is_type_mismatch(&self) -> bool {
        matches!(self, Self::TypeMismatch { .. })
    }
}

impl<E: Display> Display for FreeError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Interpreter(e) => write!(f, "Free interpreter error: {e}"),
            Self::TypeMismatch { expected } => {
                write!(
                    f,
                    "Free interpretation type mismatch: expected return type {expected}"
                )
            },
        }
    }
}

impl<E: core::error::Error + 'static> core::error::Error for FreeError<E> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Interpreter(e) => Some(e),
            Self::TypeMismatch { .. } => None,
        }
    }
}

/// Thread-safe type-erased value used in [`Free`] evaluation.
pub type AnyValue = Arc<dyn Any + Send + Sync>;

/// Wraps a value into an [`AnyValue`] for effect interpreter return values.
///
/// Avoids repeated `Arc::new(x) as AnyValue` boilerplate in [`Free::run`] and [`Free::try_run`].
///
/// # Example
///
/// ```rust
/// use rustica::datatypes::free::{any_value, AnyValue};
///
/// let val: AnyValue = any_value(42_i32);
/// assert_eq!(*val.downcast_ref::<i32>().unwrap(), 42);
/// ```
pub fn any_value<T: Any + Send + Sync>(v: T) -> AnyValue {
    Arc::new(v)
}

/// Continuation of a `Bind` node, mapping interpreter output to the next computation.
type ContFn<F, A> = Arc<dyn Fn(AnyValue) -> Free<F, A> + Send + Sync + 'static>;

/// Combiner of a `Zip` node, joining the left and right interpreter outputs into `A`.
type ZipFn<A> = Arc<dyn Fn(AnyValue, AnyValue) -> A + Send + Sync + 'static>;

/// Internal AST node representation for [`Free`].
#[derive(Clone)]
enum Node<F, A> {
    /// Pure computation returning an immediate value.
    Pure(A),
    /// Suspended effect command with a continuation mapping interpreter output to `A`.
    Suspend(
        F,
        Arc<dyn Fn(AnyValue) -> Result<A, &'static str> + Send + Sync + 'static>,
    ),
    /// Dynamic sequencing: sub-computation followed by a continuation.
    Bind(Arc<Free<F, AnyValue>>, ContFn<F, A>),
    /// Static sequencing: left sub-computation followed by right sub-computation.
    Then(Arc<Free<F, AnyValue>>, Arc<Free<F, AnyValue>>),
    /// Independent combination: evaluates left, then right, then combines both results.
    Zip(Arc<Free<F, AnyValue>>, Arc<Free<F, AnyValue>>, ZipFn<A>),
}

/// Computation tree separating AST construction from interpretation.
#[derive(Clone)]
#[repr(transparent)]
pub struct Free<F, A> {
    node: Option<Node<F, A>>,
}

fn downcast_any_value<A: Clone + 'static>(any_val: &AnyValue) -> Option<A> {
    if core::any::TypeId::of::<A>() == core::any::TypeId::of::<AnyValue>() {
        // Intentional: when `A` is `AnyValue`, coerce the `Arc` itself (not its pointee) to `&dyn Any`.
        #[allow(clippy::coerce_container_to_any)]
        let any_ref: &dyn Any = any_val;
        return any_ref.downcast_ref::<A>().cloned();
    }
    any_val.downcast_ref::<A>().cloned()
}

impl<F, A> Free<F, A> {
    const fn from_node(node: Node<F, A>) -> Self {
        Self { node: Some(node) }
    }

    /// # Panics
    ///
    /// Panics if the internal node has already been consumed.
    const fn node(&self) -> &Node<F, A> {
        self.node.as_ref().expect("Free node already consumed")
    }

    /// # Panics
    ///
    /// Panics if the internal node has already been consumed.
    const fn take_node(&mut self) -> Node<F, A> {
        self.node.take().expect("Free node already consumed")
    }

    /// Creates a pure computation returning `val`.
    pub const fn pure(val: A) -> Self {
        Self::from_node(Node::Pure(val))
    }

    /// Suspends an effect command into a `Free` computation.
    ///
    /// The interpreter must return an [`AnyValue`] containing type `A`.
    ///
    /// # Panics
    ///
    /// Panics during [`run`](Self::run) if the interpreter return type does not match `A`.
    /// Use [`try_run`](Self::try_run) to handle mismatches as a `Result`.
    pub fn suspend(effect: F) -> Self
    where
        A: Send + Sync + Clone + 'static,
    {
        Self::from_node(Node::Suspend(
            effect,
            Arc::new(|any_val: AnyValue| {
                downcast_any_value::<A>(&any_val).ok_or_else(core::any::type_name::<A>)
            }),
        ))
    }

    /// Suspends an effect command with a custom continuation.
    pub fn suspend_with<Cont>(effect: F, cont: Cont) -> Self
    where
        Cont: Fn(AnyValue) -> A + Send + Sync + 'static,
    {
        Self::from_node(Node::Suspend(
            effect,
            Arc::new(move |any_val| Ok(cont(any_val))),
        ))
    }

    /// Converts this computation into a type-erased `Free<F, AnyValue>`.
    fn to_any(&self) -> Free<F, AnyValue>
    where
        F: Send + Sync + Clone + 'static,
        A: Send + Sync + Clone + 'static,
    {
        // Direct clone if already type-erased.
        if let Some(erased) = (self as &dyn Any).downcast_ref::<Free<F, AnyValue>>() {
            return erased.clone();
        }

        match self.node() {
            Node::Pure(a) => Free::from_node(Node::Pure(any_value(a.clone()))),
            Node::Suspend(cmd, cont) => {
                let cont_clone = Arc::clone(cont);
                Free::from_node(Node::Suspend(
                    cmd.clone(),
                    Arc::new(move |res| {
                        let a = cont_clone(res)?;
                        Ok(any_value(a))
                    }),
                ))
            },
            Node::Bind(sub, cont) => {
                let cont_clone = Arc::clone(cont);
                Free::from_node(Node::Bind(
                    Arc::clone(sub),
                    Arc::new(move |res| cont_clone(res).to_any()),
                ))
            },
            Node::Then(left, right) => {
                Free::from_node(Node::Then(Arc::clone(left), Arc::clone(right)))
            },
            Node::Zip(left, right, combine) => {
                let combine_clone = Arc::clone(combine);
                Free::from_node(Node::Zip(
                    Arc::clone(left),
                    Arc::clone(right),
                    Arc::new(move |x: AnyValue, y: AnyValue| any_value(combine_clone(x, y))),
                ))
            },
        }
    }

    /// Returns `true` if this computation is a pure value.
    pub const fn is_pure(&self) -> bool {
        matches!(self.node.as_ref(), Some(Node::Pure(_)))
    }

    /// Returns `true` if this computation is a suspended leaf effect.
    pub const fn is_suspend(&self) -> bool {
        matches!(self.node.as_ref(), Some(Node::Suspend(_, _)))
    }

    /// Returns `true` if this computation is a dynamic continuation node (`Bind` or `Zip`).
    pub const fn is_bind(&self) -> bool {
        matches!(
            self.node.as_ref(),
            Some(Node::Bind(_, _) | Node::Zip(_, _, _))
        )
    }

    /// Returns `true` if this computation is a static sequencing node (`Then`).
    pub const fn is_then(&self) -> bool {
        matches!(self.node.as_ref(), Some(Node::Then(_, _)))
    }

    /// Returns a reference to the inner value if pure.
    pub const fn as_pure(&self) -> Option<&A> {
        match self.node.as_ref() {
            Some(Node::Pure(a)) => Some(a),
            _ => None,
        }
    }

    /// Clones the inner value if pure.
    pub fn to_pure(&self) -> Option<A>
    where
        A: Clone,
    {
        self.as_pure().cloned()
    }

    /// Returns a reference to the inner effect command if suspended.
    pub const fn as_suspend(&self) -> Option<&F> {
        match self.node.as_ref() {
            Some(Node::Suspend(cmd, _)) => Some(cmd),
            _ => None,
        }
    }

    /// Returns references to the sub-computations if this is a `Then` node.
    #[allow(clippy::type_complexity)]
    pub fn as_then(&self) -> Option<(&Free<F, AnyValue>, &Free<F, AnyValue>)> {
        match self.node.as_ref() {
            Some(Node::Then(left, right)) => Some((left.as_ref(), right.as_ref())),
            _ => None,
        }
    }
}

impl<F, A> Free<F, A> {
    fn push_node_children(node: Node<F, A>, stack: &mut Vec<Arc<Free<F, AnyValue>>>) {
        match node {
            Node::Pure(_) | Node::Suspend(_, _) => {},
            Node::Bind(sub, _) => {
                stack.push(sub);
            },
            Node::Then(left, right) | Node::Zip(left, right, _) => {
                stack.push(right);
                stack.push(left);
            },
        }
    }
}

impl<F, A> Drop for Free<F, A> {
    fn drop(&mut self) {
        if let Some(node) = self.node.take() {
            let mut stack: Vec<Arc<Free<F, AnyValue>>> = Vec::new();
            Self::push_node_children(node, &mut stack);

            while let Some(arc) = stack.pop() {
                if let Some(child_node) = Arc::into_inner(arc).and_then(|mut free| free.node.take())
                {
                    Free::<F, AnyValue>::push_node_children(child_node, &mut stack);
                }
            }
        }
    }
}

impl<F, A: Default> Default for Free<F, A> {
    fn default() -> Self {
        Self::pure(A::default())
    }
}

#[cfg(test)]
#[allow(clippy::missing_panics_doc)]
mod tests {
    use super::fixtures::*;
    use super::*;

    #[test]
    fn test_anyvalue_erasure_roundtrips() {
        let val: AnyValue = Arc::new(42_i32);
        let prog: Free<TestCmd, AnyValue> = Free::pure(val);
        let res = prog.run(|_| Arc::new(()));
        assert_eq!(*res.downcast_ref::<i32>().unwrap(), 42);

        let cmd_prog: Free<TestCmd, AnyValue> = Free::suspend(TestCmd::Fetch);
        let cmd_res = cmd_prog.run(|_| Arc::new(84_i32) as AnyValue);
        assert_eq!(*cmd_res.downcast_ref::<i32>().unwrap(), 84);

        let val2: AnyValue = Arc::new(42_i32);
        let sw_prog: Free<TestCmd, AnyValue> =
            Free::suspend_with(TestCmd::Fetch, move |_| Arc::clone(&val2));
        let sw_res = sw_prog.run(|_| Arc::new(()));
        assert_eq!(*sw_res.downcast_ref::<i32>().unwrap(), 42);

        let erased: Free<TestCmd, AnyValue> = Free::pure(any_value(42_i32)).to_any();
        let erased_res = erased.run(|_| any_value(()));
        assert_eq!(*erased_res.downcast_ref::<i32>().unwrap(), 42);
    }

    #[test]
    fn test_accessors() {
        let p_pure: Free<TestCmd, i32> = Free::pure(42);
        assert!(p_pure.is_pure());
        assert!(!p_pure.is_suspend());
        assert!(!p_pure.is_bind());
        assert_eq!(p_pure.as_pure(), Some(&42));
        assert_eq!(p_pure.to_pure(), Some(42));
        assert_eq!(p_pure.as_suspend(), None);
        assert!(p_pure.as_then().is_none());

        let p_suspend: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(5));
        assert!(p_suspend.is_suspend());
        assert_eq!(p_suspend.as_suspend(), Some(&TestCmd::Increment(5)));
        assert_eq!(p_suspend.as_pure(), None);
        assert!(p_suspend.as_then().is_none());

        let p_then = p_suspend.then(Free::<TestCmd, i32>::suspend(TestCmd::Fetch));
        assert!(p_then.is_then());
        assert!(p_then.as_then().is_some());
        assert_eq!(p_then.as_pure(), None);
        assert_eq!(p_then.as_suspend(), None);

        let p_bind = p_suspend.and_then(|()| Free::pure(10));
        assert!(p_bind.is_bind());
        assert_eq!(p_bind.as_pure(), None);
        assert_eq!(p_bind.as_suspend(), None);
        assert!(p_bind.as_then().is_none());
    }

    // Compile-time witnesses: `const fn` accessors must stay usable in const contexts.
    #[allow(dead_code)]
    const fn inspect_free_const(
        x: &Free<u8, u8>,
    ) -> (bool, bool, bool, bool, Option<&u8>, Option<&u8>) {
        (
            x.is_pure(),
            x.is_suspend(),
            x.is_bind(),
            x.is_then(),
            x.as_pure(),
            x.as_suspend(),
        )
    }

    #[derive(Debug)]
    struct Boom;

    impl core::fmt::Display for Boom {
        fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
            write!(f, "boom")
        }
    }

    impl core::error::Error for Boom {}

    #[test]
    fn test_free_error_contracts() {
        use alloc::string::ToString;
        use core::error::Error;

        let err: FreeError<&str> = FreeError::Interpreter("boom");
        assert!(err.is_interpreter());
        assert!(!err.is_type_mismatch());
        assert_eq!(err.to_string(), "Free interpreter error: boom");

        let mismatch: FreeError<&str> = FreeError::TypeMismatch { expected: "i32" };
        assert!(mismatch.is_type_mismatch());
        assert!(!mismatch.is_interpreter());
        assert_eq!(
            mismatch.to_string(),
            "Free interpretation type mismatch: expected return type i32"
        );

        let err_with_source: FreeError<Boom> = FreeError::Interpreter(Boom);
        assert_eq!(
            err_with_source.source().map(ToString::to_string),
            Some("boom".to_string())
        );

        let mismatch_with_source: FreeError<Boom> = FreeError::TypeMismatch { expected: "i32" };
        assert!(mismatch_with_source.source().is_none());
    }

    #[test]
    fn test_deep_free_drop_with_clones() {
        let p = then_chain(30_000);
        let q = p.clone();
        // Drop clone first, then original
        drop(q);
        drop(p);

        // Now drop original first, then clone
        let p2 = then_chain(30_000);
        let q2 = p2.clone();
        drop(p2);
        drop(q2);
    }

    #[test]
    fn test_deep_then_drop() {
        drop(then_chain(50_000));
    }

    #[test]
    fn test_deep_right_nested_zip_with_drop() {
        drop(right_zip_chain(50_000));
    }

    #[test]
    fn test_deep_right_nested_apply_drop() {
        let mut acc: Free<TestCmd, i32> = Free::pure(0);
        for _ in 0..50_000 {
            let func: Free<TestCmd, fn(i32) -> i32> = Free::suspend(TestCmd::Fetch);
            acc = func.apply(acc);
        }
        drop(acc);
    }

    #[test]
    fn test_mixed_bind_then_drop() {
        let mut p: Free<TestCmd, ()> = Free::suspend(TestCmd::Increment(1));
        for i in 0..20_000 {
            if i % 2 == 0 {
                p = p.then(Free::suspend(TestCmd::Increment(1)));
            } else {
                p = p.and_then(|()| Free::suspend(TestCmd::Increment(1)));
            }
        }
        drop(p);
    }

    #[test]
    fn test_deep_map_on_suspend_drop() {
        drop(map_chain(50_000));
    }

    #[test]
    fn test_deep_pure_left_zip_with_suspend_drop() {
        drop(pure_left_zip_chain(50_000));
    }

    /// Small-depth ownership checks for the Miri CI job (deep chains are too slow under Miri).
    #[test]
    fn test_free_miri_ownership_and_drop() {
        const DEPTH: usize = 64;

        // Deep chains: drop in both clone/original orders.
        let p = then_chain(DEPTH);
        let q = p.clone();
        drop(q);
        drop(p);
        let p = then_chain(DEPTH);
        let q = p.clone();
        drop(p);
        drop(q);
        drop(right_zip_chain(DEPTH));
        drop(map_chain(DEPTH));
        drop(pure_left_zip_chain(DEPTH));

        // Captured values are released exactly once across drop, clone-drop, and run.
        let shared = Arc::new(0_i32);
        let build = || {
            let (bind_capture, zip_capture) = (Arc::clone(&shared), Arc::clone(&shared));
            Free::<TestCmd, ()>::suspend(TestCmd::Increment(1))
                .and_then(move |()| Free::pure(*bind_capture))
                .zip_with(
                    Free::<TestCmd, i32>::suspend(TestCmd::Fetch),
                    move |a, b| a + b + *zip_capture,
                )
        };

        let prog = build();
        assert_eq!(Arc::strong_count(&shared), 3);
        let clone = prog.clone();
        drop(prog);
        assert_eq!(Arc::strong_count(&shared), 3);
        drop(clone);
        assert_eq!(Arc::strong_count(&shared), 1);

        let result = build().run(|cmd| match cmd {
            TestCmd::Increment(_) => any_value(()),
            TestCmd::Fetch => any_value(1_i32),
        });
        assert_eq!(result, 1);
        assert_eq!(Arc::strong_count(&shared), 1);
    }
}
