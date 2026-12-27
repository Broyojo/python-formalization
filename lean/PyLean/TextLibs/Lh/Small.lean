import PyLean.TextLibs.Lh.Files
import PyLean.TextLibs.Lh.Net
import PyLean.TextLibs.Lh.Queue

/-! A small set of objects, and an outside in which every step that a law does not need raises `odd`: the worlds of the laws are made of it. -/

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

/-- A record, and the characters and bytes that its formatted text has with the newline -/
structure Rc where
  id : Nat
  chars : Nat
  bytes : Nat
  deriving DecidableEq
/-- The objects: `o n` an object without a value, `file n` the path with `.n` at its end (the path itself for 0), `rc`, `msg` and `line` a record, its formatted text, and that text with a newline, `rng n` the ints from `n` down to 1, `tm u d` a tuple of the clock that shows
`u` seconds since the start of 1970, with daylight saving time or not, `path t` the name `t` in the directory of the handler -/
inductive X where
  | none | bool (b : Bool) | int (i : Int) | str (t : T) | o (n : Nat) | file (n : Nat) | rc (r : Rc) | msg (r : Rc) | line (r : Rc) | rng (n : Nat) | tm (u : Int) (d : Bool) | path (t : T) | pair (a b : X) | lst (l : List X) | glob (n : String) | exc (c : String)
def X.isNone : X → Bool | .none => true | _ => false
def odd {U α : Type} : M U X α := raise (.exc "odd")
def empty (U : Type) : World U X where
  none := .none
  bool := .bool
  int := .int
  str := .str
  tup l := match l with | [a, b] => .pair a b | l => .lst l
  lst := .lst
  glob := .glob
  clo n _ := .glob n
  exc c _ := .exc c
  isNone := X.isNone
  isNone_none := rfl
  same a b := match a, b with | .none, .none => true | _, _ => false
  isExc c e := match e with | .exc d => c == d || (c == "Exception" && d != "KeyboardInterrupt") | _ => false
  attr _ _ := odd
  setattr _ _ _ := odd
  call _ _ := odd
  num _ _ := odd
  test n a := match n, a with
    | "_ > _", [.int a, .int b] => pure (decide (a > b))
    | "_ >= _", [.int a, .int b] => pure (decide (a ≥ b))
    | "_ < _", [.int a, .int b] => pure (decide (a < b))
    | "_ <= _", [.int a, .int b] => pure (decide (a ≤ b))
    | "_ != _", [.int a, .int b] => pure (decide (a ≠ b))
    | "_ != _", [.bool a, .bool b] => pure (a != b)
    | "_ == _", [.str a, .str b] => pure (decide (a = b))
    | _, _ => odd
  callKw _ _ _ := odd
  truth v := match v with
    | .none => pure false
    | .bool b => pure b
    | .int i => pure (decide (i ≠ 0))
    | _ => pure true
  text _ := odd
  repr _ := odd
  items _ := odd
  pair v := match v with | .pair a b => pure (a, b) | _ => odd
  triple _ := odd
  next _ := odd
  out := .exc "out"
/-- The arithmetic of ints -/
def ints {U : Type} (n : String) (a : List X) (r : M U X X) : M U X X := match n, a with
  | "_ + _", [.int a, .int b] | "_ += _", [.int a, .int b] => pure (.int (a + b))
  | "_ - _", [.int a, .int b] => pure (.int (a - b))
  | "_ * _", [.int a, .int b] => pure (.int (a * b))
  | "_ % _", [.int a, .int b] => pure (.int (a % b))
  | _, _ => r
theorem ite_run {U O α : Type} {c : Prop} [Decidable c] {a b : M U O α} {s : U} : (if c then a else b) s = if c then a s else b s := by split <;> rfl
end PyLean.TextLibs.Lh
