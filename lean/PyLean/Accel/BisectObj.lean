import PyLean.CoreLibs.Functools.Eff

/-!
`Lib/bisect.py`, CPython 3.15.2, on arbitrary objects.

An object is an `.int`, a plain `int`, or a `.ref`, the identity of any other object, a `bool`, a `float` or an `int` subclass
among them. `EM σ` (CoreLibs/Functools/Eff.lean) is code that takes everything user code can see and gives a value or an
exception, and the state it leaves. Every operation that can run user code is any such function, so it can raise, can give another
answer each time, and can change the sequence that is searched. Between plain `int`s an operation is arithmetic.

The functions are those of the file, as they stand when `_bisect` cannot be imported: a call of `bisect_right` in `insort_right`
is the Python one. `RecursionError` and `MemoryError` are out of scope.
-/

namespace PyLean.Accel.BisectObj

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise)

inductive Obj where
  | int (n : Int)
  | ref (r : Ref)
  deriving DecidableEq, Repr, Inhabited

def none' : Obj := .ref 0

structure World (σ : Type) where
  /-- The truth of a `.ref`. -/
  truth : Ref → EM σ Bool
  /-- `a < b` and `a + b`, unless both are `.int`; `r // 2`. -/
  lt : Obj → Obj → EM σ Obj
  add : Obj → Obj → EM σ Obj
  half : Ref → EM σ Obj
  /-- `len(a)`, `a[i]`, `key(v)`. -/
  len : Obj → EM σ Obj
  getitem : Obj → Obj → EM σ Obj
  call : Obj → Obj → EM σ Obj
  /-- `a.insert`, and the call `f(i, x)` of what that gave. -/
  getInsert : Obj → EM σ Obj
  callInsert : Obj → Obj → Obj → EM σ Obj

section
variable {σ : Type}

/-- The test of `if` and `while`. -/
def truthE (W : World σ) : Obj → EM σ Bool
  | .int n => pure (decide (n ≠ 0))
  | .ref r => W.truth r

/-- `if a < b`: the comparison, and the truth of what it gave. -/
def ltE (W : World σ) : Obj → Obj → EM σ Bool
  | .int a, .int b => pure (decide (a < b))
  | a, b => do let r ← W.lt a b; truthE W r

def addE (W : World σ) : Obj → Obj → EM σ Obj
  | .int a, .int b => pure (.int (a + b))
  | a, b => W.add a b

def halfE (W : World σ) : Obj → EM σ Obj
  | .int a => pure (.int (a / 2))
  | .ref r => W.half r

/-- `(lo + hi) // 2`. -/
def midE (W : World σ) (lo hi : Obj) : EM σ Obj := do
  let sum ← addE W lo hi
  halfE W sum

/-- `while lo < hi` of `bisect_right`, Lib/bisect.py:41-46 and :48-53; `test mid` is the test of its `if`. A `<` of user code need
not ever be false, so the loop has fuel. -/
def rightLoop (W : World σ) (test : Obj → EM σ Bool) : Nat → Obj → Obj → EM σ Obj
  | 0, _, _ => raise .modelFuel
  | fuel + 1, lo, hi => do
    if ← ltE W lo hi then
      let mid ← midE W lo hi
      if ← test mid then rightLoop W test fuel lo mid
      else
        let lo ← addE W mid (.int 1)
        rightLoop W test fuel lo hi
    else pure lo

/-- `while lo < hi` of `bisect_left`, Lib/bisect.py:94-99 and :101-106. -/
def leftLoop (W : World σ) (test : Obj → EM σ Bool) : Nat → Obj → Obj → EM σ Obj
  | 0, _, _ => raise .modelFuel
  | fuel + 1, lo, hi => do
    if ← ltE W lo hi then
      let mid ← midE W lo hi
      if ← test mid then
        let lo ← addE W mid (.int 1)
        leftLoop W test fuel lo hi
      else leftLoop W test fuel lo mid
    else pure lo

def loErr : PyExc := .valueError "lo must be non-negative"

/-- `if hi is None: hi = len(a)`, :36-37 and :89-90. -/
def hiE (W : World σ) (a hi : Obj) : EM σ Obj := if hi = none' then W.len a else pure hi

/-- `bisect_right(a, x, lo, hi, key=key)`, Lib/bisect.py:21-54. -/
def bisectRightE (W : World σ) (fuel : Nat) (a x lo hi key : Obj) : EM σ Obj := do
  if ← ltE W lo (.int 0) then raise loErr
  else
    let hi ← hiE W a hi
    if key = none' then
      rightLoop W (fun mid => do let v ← W.getitem a mid; ltE W x v) fuel lo hi
    else
      rightLoop W (fun mid => do let v ← W.getitem a mid; let k ← W.call key v; ltE W x k) fuel lo hi

/-- `bisect_left(a, x, lo, hi, key=key)`, Lib/bisect.py:74-107. -/
def bisectLeftE (W : World σ) (fuel : Nat) (a x lo hi key : Obj) : EM σ Obj := do
  if ← ltE W lo (.int 0) then raise loErr
  else
    let hi ← hiE W a hi
    if key = none' then
      leftLoop W (fun mid => do let v ← W.getitem a mid; ltE W v x) fuel lo hi
    else
      leftLoop W (fun mid => do let v ← W.getitem a mid; let k ← W.call key v; ltE W k x) fuel lo hi

/-- `a.insert(lo, x)`. -/
def insertE (W : World σ) (a lo x : Obj) : EM σ Unit := do
  let f ← W.getInsert a
  let _ ← W.callInsert f lo x

/-- `insort_right(a, x, lo, hi, key=key)`, Lib/bisect.py:4-18. -/
def insortRightE (W : World σ) (fuel : Nat) (a x lo hi key : Obj) : EM σ Unit := do
  if key = none' then
    let lo ← bisectRightE W fuel a x lo hi none'
    insertE W a lo x
  else
    let k ← W.call key x
    let lo ← bisectRightE W fuel a k lo hi key
    insertE W a lo x

/-- `insort_left(a, x, lo, hi, key=key)`, Lib/bisect.py:57-72. -/
def insortLeftE (W : World σ) (fuel : Nat) (a x lo hi key : Obj) : EM σ Unit := do
  if key = none' then
    let lo ← bisectLeftE W fuel a x lo hi none'
    insertE W a lo x
  else
    let k ← W.call key x
    let lo ← bisectLeftE W fuel a k lo hi key
    insertE W a lo x

end

end PyLean.Accel.BisectObj
