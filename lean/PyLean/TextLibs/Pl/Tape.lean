import PyLean.TextLibs.Sh.Mutant
import PyLean.TextLibs.Pl.OuterSpec

/-! The world of Sh/Tape.lean with the exception classes and the constants of Lib/pathlib/__init__.py -/

namespace PyLean.TextLibs.Pl

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

def isPart (a : List Nat) : List Nat → Bool
  | [] => a.isEmpty
  | b :: r => a.isPrefixOf (b :: r) || isPart a r
/-- UnsupportedOperation is a NotImplementedError, URLError an OSError. -/
def isExcP (c : String) (v : V) : Bool :=
  match v with
  | .pr (.at _ t) _ =>
    if t = cs "UnsupportedOperation" then c == "UnsupportedOperation" || up 8 c "NotImplementedError" else if t = cs "URLError" then c == "URLError" || up 8 c "OSError" else isExcV c v
  | _ => false
def pW : World St V := { tW with
  isExc := isExcP
  truth := fun v => if v = .at 4 (cs "_STAT_RESULT_ERROR") then return false else tW.truth v
  test := fun n a => match n, a with
    | "_ in _", [.at 2 a, .at 2 b] => return isPart a b
    | "_ != _", [.at 2 a, .at 2 b] => return a != b
    | n, a => tW.test n a }

/-- A global by its name -/
def gl (n : String) : V := .at 4 (cs n)

/-! Wrong functions made of a right one: it gives None in place of its value, does all of it twice, or gives a value in place of an exception -/

def forget (m : M St V V) : M St V V := do let _ ← m; return .at 0 []
def again {α : Type} (m : M St V α) : M St V α := do let _ ← m; m
def mute {α : Type} (v : α) (m : M St V α) : M St V α := fun s => match m s with
  | (.error _, s) => (.ok v, s)
  | r => r
end PyLean.TextLibs.Pl
