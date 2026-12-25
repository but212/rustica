#![doc = include_str!("../../../docs/datatypes/operational.md")]

mod eval;
#[cfg(test)]
mod fixtures;
mod teardown;

use core::any::Any;
use core::convert::Infallible;
use core::fmt;

use alloc::boxed::Box;
use alloc::vec::Vec;

/// Domain command with an associated static output type.
pub trait Command: 'static {
    /// Return type produced by executing this command.
    type Output: 'static;

    /// Suspends this command into an infallible [`Program`].
    fn suspend<H: Handler<Self> + 'static>(self) -> Program<H, Self::Output>
    where
        Self: Sized,
    {
        Program::suspend(self)
    }

    /// Suspends this command into a fallible [`TryProgram`].
    fn try_suspend<H: TryHandler<Self, E> + 'static, E: 'static>(
        self,
    ) -> TryProgram<H, Self::Output, E>
    where
        Self: Sized,
    {
        TryProgram::suspend(self)
    }
}

/// Infallible handler for command `C`.
pub trait Handler<C: Command> {
    /// Interprets command `C`, producing its output.
    fn handle(&mut self, cmd: C) -> C::Output;
}

/// Fallible handler for command `C` with error type `E`.
pub trait TryHandler<C: Command, E> {
    /// Interprets command `C`, returning its output or an error of type `E`.
    ///
    /// # Errors
    ///
    /// Returns `Err(E)` if command execution fails.
    fn try_handle(&mut self, cmd: C) -> Result<C::Output, E>;
}

// Infallible handlers automatically implement TryHandler with Infallible error.
impl<H: Handler<C>, C: Command> TryHandler<C, Infallible> for H {
    fn try_handle(&mut self, cmd: C) -> Result<C::Output, Infallible> {
        Ok(self.handle(cmd))
    }
}

// Internal type-erased step representation for trampoline evaluation.
type AnyBox = Box<dyn Any>;
type TryStepFn<H, E> = Box<dyn FnOnce(&mut H) -> Result<AnyBox, E>>;
type TryContFn<H, E> = Box<dyn FnOnce(AnyBox) -> TryProgram<H, AnyBox, E>>;

enum Node<H, A, E> {
    Pure(A),
    Suspend(TryStepFn<H, E>),
    Bind(
        Box<TryProgram<H, AnyBox, E>>,
        Box<dyn FnOnce(AnyBox) -> TryProgram<H, A, E>>,
    ),
    // Ordered erased prefix steps followed by the typed tail.
    Then(Steps<H, E>, Box<TryProgram<H, A, E>>),
}

// Non-empty ordered prefix of erased steps; `head` runs first.
// `head` is boxed to keep `Node` sized; `rest` is a `Vec` so appending steps stays amortized.
struct Steps<H, E> {
    head: Box<TryProgram<H, AnyBox, E>>,
    rest: Vec<TryProgram<H, AnyBox, E>>,
}

impl<H, E> IntoIterator for Steps<H, E> {
    type Item = TryProgram<H, AnyBox, E>;
    type IntoIter =
        core::iter::Chain<core::iter::Once<Self::Item>, alloc::vec::IntoIter<Self::Item>>;

    fn into_iter(self) -> Self::IntoIter {
        core::iter::once(*self.head).chain(self.rest)
    }
}

/// Infallible Operational Monad computation.
///
/// Alias of [`TryProgram<H, A, Infallible>`]; it shares every constructor and inspector of [`TryProgram`].
pub type Program<H, A> = TryProgram<H, A, Infallible>;

/// Fallible Operational Monad computation with domain error `E`.
#[repr(transparent)]
pub struct TryProgram<H, A, E> {
    node: Option<Node<H, A, E>>,
}

// Non-recursive Debug implementation summarizing sub-computations without traversing children.
impl<H, A: fmt::Debug, E> fmt::Debug for TryProgram<H, A, E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self
            .node
            .as_ref()
            .expect("TryProgram node already consumed")
        {
            Node::Pure(a) => f.debug_tuple("Pure").field(a).finish(),
            Node::Suspend(_) => f.debug_tuple("Suspend").field(&"<command>").finish(),
            Node::Bind(_, _) | Node::Then(_, _) => {
                f.debug_tuple("Bind").field(&"<sub-computation>").finish()
            },
        }
    }
}

impl<H, A, E> TryProgram<H, A, E> {
    const fn from_node(node: Node<H, A, E>) -> Self {
        Self { node: Some(node) }
    }

    /// Takes ownership of the node, leaving `None` transiently.
    ///
    /// Invariant: `node` is `Some` on all observable values; private ownership ensures unreachable panic.
    ///
    /// # Panics
    ///
    /// Panics if the internal node has already been consumed.
    const fn take_node(&mut self) -> Node<H, A, E> {
        self.node.take().expect("TryProgram node already consumed")
    }
}

impl<H: 'static, E: 'static> TryProgram<H, (), E> {
    /// Suspends a command into a `TryProgram`.
    pub fn suspend<C>(cmd: C) -> TryProgram<H, C::Output, E>
    where
        C: Command,
        H: TryHandler<C, E>,
    {
        TryProgram::from_node(Node::Suspend(Box::new(move |handler: &mut H| {
            let out = handler.try_handle(cmd)?;
            Ok(Box::new(out) as AnyBox)
        })))
    }
}

// Program construction and type erasure.
impl<H: 'static, A: 'static, E: 'static> TryProgram<H, A, E> {
    /// Wraps a pure value in a `TryProgram`.
    pub const fn pure(val: A) -> Self {
        Self::from_node(Node::Pure(val))
    }

    /// Transforms the inner value with `f`.
    pub fn map<B: 'static, F>(self, f: F) -> TryProgram<H, B, E>
    where
        F: FnOnce(A) -> B + 'static,
    {
        self.and_then(move |a| TryProgram::pure(f(a)))
    }

    /// Sequences another computation from the result of `self`.
    ///
    /// # Panics
    ///
    /// Does not panic in normal usage; continuation downcasting is statically guaranteed.
    pub fn and_then<B: 'static, F>(mut self, f: F) -> TryProgram<H, B, E>
    where
        F: FnOnce(A) -> TryProgram<H, B, E> + 'static,
    {
        match self.take_node() {
            Node::Pure(a) => f(a),
            other => {
                let any_prog: TryProgram<H, AnyBox, E> = Self::from_node(other).into_any();
                TryProgram::from_node(Node::Bind(
                    Box::new(any_prog),
                    Box::new(move |any_val: AnyBox| {
                        let a = *any_val
                            .downcast::<A>()
                            .expect("statically guaranteed bind parameter type");
                        f(a)
                    }),
                ))
            },
        }
    }

    /// Sequences `next` after `self`, discarding `self`'s output.
    pub fn then<B: 'static>(mut self, next: TryProgram<H, B, E>) -> TryProgram<H, B, E> {
        match self.take_node() {
            Node::Pure(_) => next,
            node => {
                let mut previous = Self::from_node(node).into_any();
                let steps = match previous.take_node() {
                    Node::Then(mut steps, tail) => {
                        steps.rest.push(*tail);
                        steps
                    },
                    node => Steps {
                        head: Box::new(TryProgram::from_node(node)),
                        rest: Vec::new(),
                    },
                };
                TryProgram::from_node(Node::Then(steps, Box::new(next)))
            },
        }
    }

    fn into_any(mut self) -> TryProgram<H, AnyBox, E> {
        let mut first_then_chunk = None;
        let mut remaining_then_chunks = Vec::new();
        let node = loop {
            match self.take_node() {
                Node::Then(subs, next) => {
                    if first_then_chunk.is_some() {
                        remaining_then_chunks.push(subs);
                    } else {
                        first_then_chunk = Some(subs);
                    }
                    self = *next;
                },
                node => break node,
            }
        };

        let mut erased = match node {
            Node::Pure(a) => TryProgram::pure(Box::new(a) as AnyBox),
            Node::Suspend(runner) => TryProgram::from_node(Node::Suspend(runner)),
            Node::Bind(sub, cont) => {
                TryProgram::from_node(Node::Bind(sub, Box::new(move |res| cont(res).into_any())))
            },
            Node::Then(_, _) => unreachable!("Then nodes are collected above"),
        };

        for subs in remaining_then_chunks.into_iter().rev() {
            erased = TryProgram::from_node(Node::Then(subs, Box::new(erased)));
        }
        if let Some(subs) = first_then_chunk {
            erased = TryProgram::from_node(Node::Then(subs, Box::new(erased)));
        }
        erased
    }
}

// Observable state inspection.
impl<H: 'static, A: 'static, E: 'static> TryProgram<H, A, E> {
    /// Returns `true` if the computation is a pure value.
    pub const fn is_pure(&self) -> bool {
        matches!(self.node, Some(Node::Pure(_)))
    }

    /// Returns `true` if the computation is a suspended command.
    pub const fn is_suspend(&self) -> bool {
        matches!(self.node, Some(Node::Suspend(_)))
    }

    /// Returns `true` if the computation is a sequenced continuation node.
    pub const fn is_bind(&self) -> bool {
        matches!(self.node, Some(Node::Bind(_, _) | Node::Then(_, _)))
    }
}

#[cfg(test)]
#[allow(clippy::missing_panics_doc)]
mod tests {
    use alloc::format;
    use alloc::string::String;
    use alloc::vec;
    use alloc::vec::Vec;

    use super::fixtures::*;
    use super::*;
    use quickcheck_macros::quickcheck;

    #[test]
    fn test_anybox_erasure_roundtrips() {
        let val: Box<dyn Any> = Box::new(42_i32);
        let prog: Program<CalcInterpreter, Box<dyn Any>> = Program::pure(val);
        let mut calc = CalcInterpreter { current: 0 };
        let res = prog.run(&mut calc);
        assert_eq!(*res.downcast::<i32>().unwrap(), 42);

        struct BoxCmd(i32);
        impl Command for BoxCmd {
            type Output = Box<dyn Any>;
        }
        struct BoxHandler;
        impl Handler<BoxCmd> for BoxHandler {
            fn handle(&mut self, cmd: BoxCmd) -> Box<dyn Any> {
                Box::new(cmd.0 * 2)
            }
        }
        let cmd_prog: Program<BoxHandler, Box<dyn Any>> = BoxCmd(21).suspend();
        let mut handler = BoxHandler;
        let cmd_res = cmd_prog.run(&mut handler);
        assert_eq!(*cmd_res.downcast::<i32>().unwrap(), 42);

        let bind_prog: Program<CalcInterpreter, Box<dyn Any>> = Add(10)
            .suspend()
            .and_then(|()| Program::pure(Box::new(99_i32) as Box<dyn Any>));
        let mut calc2 = CalcInterpreter { current: 0 };
        let bind_res = bind_prog.run(&mut calc2);
        assert_eq!(*bind_res.downcast::<i32>().unwrap(), 99);
    }

    #[test]
    fn test_predicates_and_debug() {
        let pure_p: Program<CalcInterpreter, i32> = Program::pure(42);
        assert!(pure_p.is_pure());
        assert!(!pure_p.is_suspend());
        assert!(!pure_p.is_bind());
        assert_eq!(format!("{pure_p:?}"), "Pure(42)");

        let susp_p: Program<CalcInterpreter, ()> = Add(1).suspend();
        assert!(!susp_p.is_pure());
        assert!(susp_p.is_suspend());
        assert!(!susp_p.is_bind());
        assert_eq!(format!("{susp_p:?}"), "Suspend(\"<command>\")");

        let bound_p = susp_p.and_then(|()| Program::pure(10));
        assert!(!bound_p.is_pure());
        assert!(!bound_p.is_suspend());
        assert!(bound_p.is_bind());
        assert_eq!(format!("{bound_p:?}"), "Bind(\"<sub-computation>\")");

        // TryProgram predicates
        let try_pure: TryProgram<FallibleCalc, i32, &str> = TryProgram::pure(99);
        assert!(try_pure.is_pure());
        assert!(!try_pure.is_suspend());
        assert!(!try_pure.is_bind());

        let try_susp: TryProgram<FallibleCalc, (), &str> = Add(1).try_suspend();
        assert!(try_susp.is_suspend());

        let try_bound = try_susp.and_then(|()| TryProgram::pure(100));
        assert!(try_bound.is_bind());
    }

    #[test]
    fn test_statically_typed_pipeline() {
        // Test Command::suspend extension method and Program::suspend
        let program: Program<CalcInterpreter, String> = Add(10)
            .suspend()
            .then(Multiply(3).suspend())
            .then(Fetch.suspend())
            .and_then(|num| Add(num).suspend()) // 30 + 30 = 60
            .then(Fetch.suspend())
            .map(|total| format!("Result: {total}"));

        let mut interpreter = CalcInterpreter { current: 0 };
        let output = program.run(&mut interpreter);
        assert_eq!(output, "Result: 60");
    }

    #[quickcheck]
    fn prop_monad_laws(seed: i8) -> bool {
        type P = Program<CalcInterpreter, i32>;
        let a = i32::from(seed);

        // Observable behavior = (result, final interpreter state); programs are consumed by `run`.
        fn observe(p: P) -> (i32, i32) {
            let mut interp = CalcInterpreter { current: 3 };
            let result = p.run(&mut interp);
            (result, interp.current)
        }

        let f = |x: i32| Add(x).suspend().and_then(move |()| P::pure(x * 2));
        let g = |x: i32| {
            Multiply(x + 1)
                .suspend()
                .and_then(move |()| P::pure(x + 100))
        };

        // Left identity: pure(a).and_then(f) == f(a)
        if observe(P::pure(a).and_then(f)) != observe(f(a)) {
            return false;
        }

        // Laws only relate two sides, so a defect that hits both sides alike (e.g. dropping
        // `g`) passes them; the expected (result, final state) of `m.and_then(f).and_then(g)`
        // is pinned too.
        type Case<'a> = (&'a dyn Fn() -> P, (i32, i32));
        let ms: [Case<'_>; 2] = [
            (&|| P::pure(a), (a * 2 + 100, (3 + a) * (a * 2 + 1))),
            (&|| Fetch.suspend(), (106, 42)),
        ];
        for (m, expected) in ms {
            if observe(m().and_then(f).and_then(g)) != expected {
                return false;
            }

            // Right identity: m.and_then(pure) == m
            if observe(m().and_then(P::pure)) != observe(m()) {
                return false;
            }

            // Associativity: m.and_then(f).and_then(g) == m.and_then(|x| f(x).and_then(g))
            if observe(m().and_then(f).and_then(g))
                != observe(m().and_then(move |x| f(x).and_then(g)))
            {
                return false;
            }
        }
        true
    }

    #[test]
    fn test_rc_refcell_command_pipeline() {
        use alloc::rc::Rc;
        use core::cell::RefCell;

        struct LocalPushCmd(Rc<RefCell<Vec<i32>>>, i32);
        impl Command for LocalPushCmd {
            type Output = Rc<RefCell<Vec<i32>>>;
        }

        struct LocalHandler;
        impl Handler<LocalPushCmd> for LocalHandler {
            fn handle(&mut self, cmd: LocalPushCmd) -> Rc<RefCell<Vec<i32>>> {
                cmd.0.borrow_mut().push(cmd.1);
                cmd.0
            }
        }

        let shared = Rc::new(RefCell::new(vec![1]));
        let prog: Program<LocalHandler, Rc<RefCell<Vec<i32>>>> =
            LocalPushCmd(Rc::clone(&shared), 2)
                .suspend()
                .and_then(|rc| LocalPushCmd(rc, 3).suspend());

        let mut handler = LocalHandler;
        let result = prog.run(&mut handler);
        assert_eq!(*result.borrow(), vec![1, 2, 3]);
        assert_eq!(*shared.borrow(), vec![1, 2, 3]);
    }

    #[test]
    fn program_is_the_infallible_try_program() {
        fn run_infallible<H: 'static, A: 'static>(
            program: TryProgram<H, A, Infallible>, handler: &mut H,
        ) -> A {
            program.run(handler)
        }

        let program: Program<CalcInterpreter, i32> = Add(7).suspend().then(Fetch.suspend());
        let mut interpreter = CalcInterpreter { current: 0 };
        assert_eq!(run_infallible(program, &mut interpreter), 7);
    }

    #[test]
    fn test_suspend_constructor_variants() {
        let mut calc = CalcInterpreter { current: 42 };
        let explicit = Program::<CalcInterpreter, ()>::suspend(Fetch);
        assert_eq!(explicit.run(&mut calc), 42);

        let unannotated = Program::suspend(Fetch);
        assert_eq!(unannotated.run(&mut calc), 42);

        let via_command = Fetch.suspend();
        assert_eq!(via_command.run(&mut calc), 42);

        let mut fallible = FallibleCalc {
            current: 7,
            should_fail: false,
            fetches: 0,
        };
        let try_explicit = TryProgram::<FallibleCalc, (), &str>::suspend(Fetch);
        assert_eq!(try_explicit.try_run(&mut fallible), Ok(7));
        assert_eq!(fallible.fetches, 1);
    }

    // Compile-time witnesses: `const fn` accessors/constructors must stay usable in const contexts.
    #[allow(dead_code)]
    const fn prog_flags<H: 'static, A: 'static>(p: &Program<H, A>) -> (bool, bool, bool) {
        (p.is_pure(), p.is_suspend(), p.is_bind())
    }
    #[allow(dead_code)]
    const fn try_prog_flags<H: 'static, A: 'static, E: 'static>(
        p: &TryProgram<H, A, E>,
    ) -> (bool, bool, bool) {
        (p.is_pure(), p.is_suspend(), p.is_bind())
    }
    #[allow(dead_code)]
    const fn make_prog() -> Program<CalcInterpreter, i32> {
        Program::pure(42)
    }
    #[allow(dead_code)]
    const fn make_try_prog() -> TryProgram<FallibleCalc, i32, &'static str> {
        TryProgram::pure(42)
    }
}
