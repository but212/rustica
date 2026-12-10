// Trait implementation and algebraic-law tests
#[allow(clippy::missing_panics_doc)]
pub mod traits;

// Datatype tests (Lens, Prism, etc.)
#[allow(clippy::missing_panics_doc)]
pub mod datatypes;

#[test]
#[allow(clippy::missing_panics_doc)]
fn prelude_smoke_test() {
    use rustica::datatypes::operational::Command as OpCommand;
    use rustica::prelude::*;
    use std::process::Command;

    struct MyCmd;
    impl OpCommand for MyCmd {
        type Output = i32;
    }

    struct MyHandler;
    impl Handler<MyCmd> for MyHandler {
        fn handle(&mut self, _cmd: MyCmd) -> i32 {
            42
        }
    }

    let _cmd = Command::new("echo");
    let _v: Validated<i32, &str> = Validated::valid(1);

    // Verify std slice join works without method resolution conflict
    let words: Vec<String> = vec!["a".into(), "b".into()];
    assert_eq!(words.join(","), "a,b");

    let mut h = MyHandler;
    assert_eq!(h.handle(MyCmd), 42);
}
