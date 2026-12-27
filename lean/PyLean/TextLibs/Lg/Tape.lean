import PyLean.TextLibs.Sh.Mutant
import PyLean.TextLibs.Op.Tape
import PyLean.TextLibs.Lg.Fmt
import PyLean.TextLibs.Lg.Hand
import PyLean.TextLibs.Lg.Logger
import PyLean.TextLibs.Lg.Conf

/-! The world of Sh/Tape.lean with the exceptions, texts and comparisons that the bodies of Lib/logging/__init__.py meet -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)

/-- Every exception is a BaseException, and each class here but KeyboardInterrupt an Exception. -/
def isExcL (c : String) (v : V) : Bool :=
  match v with
  | .pr (.at _ t) _ =>
    if t = cs "RecursionError" then c == "RecursionError" || up 8 c "RuntimeError"
    else if t = cs "AssertionError" || t = cs "pickle.PicklingError" || t = cs "Exception" then up 8 c "Exception"
    else isExcV c v
  | _ => false
def lW : World St V := { Op.oW with
  truth := fun v => match v with
    | .at 4 t => if t = cs "_lock" ∨ t = cs "_handlerList" then do return (← op "truth" [v]).b else return true
    | v => Op.oW.truth v
  isExc := isExcL
  items := fun v => match v with
    | .at 0 _ => CoreLibs.Cli.raise (excV "TypeError" [tx "cannot unpack non-iterable NoneType object"])
    | .int _ => CoreLibs.Cli.raise (excV "TypeError" [tx "cannot unpack non-iterable int object"])
    | v => Op.oW.items v
  repr := fun v => match v with
    | .int _ | .at 0 _ | .at 1 _ => tW.text v
    | v => Op.oW.repr v
  test := fun n a => match n, a with
    | "_ in _", [.at 2 a, .at 2 b] => return (List.range (b.length + 1)).any fun i => a.isPrefixOf (b.drop i)
    | n, a => Op.oW.test n a
  call := fun n a => match n, a with
    | "_ == _", [.int a, .int b] => return .at 1 [if a == b then 1 else 0]
    | "_ == _", [.at 2 a, .at 2 b] => return .at 1 [if a == b then 1 else 0]
    | "{_: _, _: _}[_]", [.at 2 a, x, .at 2 b, y, .at 2 c] => if c = a then return x else if c = b then return y else do return (← op n [.at 2 a, x, .at 2 b, y, .at 2 c]).o
    | n, a => Op.oW.call n a }
def gl (n : String) : V := .at 4 (cs n)
end PyLean.TextLibs.Lg
