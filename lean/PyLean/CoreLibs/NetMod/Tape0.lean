import PyLean.CoreLibs.EmailMod.Tape
import PyLean.CoreLibs.NetMod.Base

/-! The world in which the difftest runs the bodies and in which the wrong functions are told apart. Nothing is computed: every step takes its answer from the tape and is written to the log. Only the truth of None, bools, ints, texts and tuples is known, and the classes of exceptions. -/

namespace PyLean.CoreLibs.NetMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise cs)

/-- Each class and the one above it, as far as the bodies name them -/
def parents : List (String × String) := [
  ("BaseException", ""), ("Exception", "BaseException"), ("KeyboardInterrupt", "BaseException"), ("GeneratorExit", "BaseException"), ("SystemExit", "BaseException"), ("OSError", "Exception"), ("LoadError", "OSError"), ("URLError", "OSError"),
  ("HTTPError", "URLError"), ("urllib.error.HTTPError", "OSError"), ("urllib.error.URLError", "OSError"), ("ContentTooShortError", "URLError"), ("TimeoutError", "OSError"), ("socket.timeout", "OSError"), ("socket.gaierror", "OSError"), ("LookupError", "Exception"), ("KeyError", "LookupError"), ("IndexError", "LookupError"), ("ValueError", "Exception"),
  ("UnicodeError", "ValueError"), ("UnicodeEncodeError", "UnicodeError"), ("TypeError", "Exception"), ("AttributeError", "Exception"), ("AssertionError", "Exception"), ("ImportError", "Exception"), ("RuntimeError", "Exception"), ("NotImplementedError", "RuntimeError"),
  ("ArithmeticError", "Exception"), ("OverflowError", "ArithmeticError"), ("StopIteration", "Exception"), ("UnboundLocalError", "Exception")]
def below : Nat → String → String → Bool
  | 0, _, _ => false
  | n + 1, c, d => c == d || match parents.find? fun p => p.1 == c with | some p => below n p.2 d | none => false
def isExcN (d : String) : V → Bool
  | .pr (.at 9 t) _ | .pr (.at 10 t) _ => match parents.find? fun p => cs p.1 == t with | some p => below 8 p.1 d | none => d == "BaseException"
  | _ => false
def nW : World St V := { tW with
  isExc := isExcN
  attr := fun n o => do return (← op ("." ++ n) [o]).o
  call := fun n a => do return (← op n a).o
  test := fun n a => do return (← op n a).b
  items := fun v => do return match (← op "items" [v]).o with | .pr _ l => l.unlist | _ => [] }
end PyLean.CoreLibs.NetMod
