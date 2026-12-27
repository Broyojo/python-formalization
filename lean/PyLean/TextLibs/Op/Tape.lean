import PyLean.TextLibs.Sh.Mutant
import PyLean.TextLibs.Op.Parser

/-! The world of Sh/Tape.lean with the exception classes of Lib/optparse.py -/

namespace PyLean.TextLibs.Op

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-- AmbiguousOptionError is a BadOptionError, OptionConflictError an OptionError. -/
def isExcO (c : String) (v : V) : Bool :=
  match v with
  | .pr (.at _ t) _ =>
    if t = cs "AmbiguousOptionError" then c == "AmbiguousOptionError" || c == "BadOptionError" || up 8 c "Exception"
    else if t = cs "BadOptionError" then c == "BadOptionError" || up 8 c "Exception"
    else if t = cs "OptionValueError" then c == "OptionValueError" || up 8 c "Exception"
    else isExcV c v
  | _ => false
def oW : World St V := { tW with
  isExc := isExcO
  call := fun n a => match n, a with
    | "_ + _", [.at 2 a, .at 2 b] => return .at 2 (a ++ b)
    | "_ + _", [.int a, .int b] => return .int (a + b)
    | "_ - _", [.int a, .int b] | "_ -= _", [.int a, .int b] => return .int (a - b)
    | "_ + _", [.pr (.at 7 []) a, .pr (.at 7 []) b] => return lstV (a.unlist ++ b.unlist)
    | n, a => tW.call n a
  callKw := fun f a k => match f with
    | .at 4 t => do
      let names := a.map (fun _ => "_") ++ k.map fun x => match x.1 with | .at 2 t => String.ofList (t.map Char.ofNat) ++ "=_" | _ => "?"
      return (← op (String.ofList (t.map Char.ofNat) ++ "(" ++ ", ".intercalate names ++ ")") (a ++ k.map (·.2))).o
    | f => tW.callKw f a k
  repr := fun v => match v with
    | .at 2 t => return cs "'" ++ t ++ cs "'"
    | v => tW.repr v
  num := fun n a => match n, a with
    | "len(_)", [.at 2 t] => return t.length
    | n, a => tW.num n a
  test := fun n a => match n, a with
    | "_ < _", [.int a, .int b] => return a < b
    | "_ == _", [.at 3 a, b] => tW.test n [.at 3 a, b]
    | "_ == _", [a, b] => return a == b
    | n, a => tW.test n a }
/-- A global by its name -/
def gl (n : String) : V := .at 4 (cs n)
/-- None -/
abbrev none_ : V := .at 0 []
/-- Wrong functions made of a right one: it gives None in place of its value, does all of it twice, or gives a value in place of an exception -/
def forget (m : M St V V) : M St V V := do let _ ← m; return .at 0 []
def again {α : Type} (m : M St V α) : M St V α := do let _ ← m; m
def mute {α : Type} (v : α) (m : M St V α) : M St V α := fun s => match m s with
  | (.error _, s) => (.ok v, s)
  | r => r
end PyLean.TextLibs.Op
