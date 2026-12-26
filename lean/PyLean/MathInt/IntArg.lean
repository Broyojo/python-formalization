import PyLean.MathInt.Model
import PyLean.MathInt.FltBase

/-!
`Modules/mathintegermodule.c` (3.15.2) on arbitrary Python objects: how `gcd`, `lcm`, `isqrt`,
`factorial`, `perm` and `comb` turn their arguments into ints, in which order, and what they do
when that fails. The arithmetic on the converted ints is `MathInt/Model.lean`.

Every call that can run Python code is a function of a state `σ`, the whole interpreter state: an
`__index__`, and `PyErr_WarnFormat` (a warning filter may raise, `warnings.showwarning` may be
anything). It may change the state, answer any object or raise any exception, and nothing is
assumed about it. So a theorem over every `σ` also fixes which conversions are made, how often and
in which order: one more or one less is a different final state for some `σ` (a log of the calls,
for example).

Scope: memory is not exhausted, and an exception is its class and its message.
-/

namespace PyLean.MathInt

open PyLean

/-- A C function that may run Python code: the state after it, and its result or exception. -/
def Eff (σ α : Type) : Type := σ → Except PyExc α × σ

instance {σ : Type} : Monad (Eff σ) where
  pure a := fun s => (.ok a, s)
  bind m f := fun s =>
    match m s with
    | (.ok a, s') => f a s'
    | (.error e, s') => (.error e, s')

def Eff.throw {σ α : Type} (e : PyExc) : Eff σ α := fun s => (.error e, s)

/-- A step that runs no Python code. -/
def Eff.lift {σ α : Type} (x : Py α) : Eff σ α := fun s => (x, s)

/-! ## Objects -/

/-- What an `__index__` returned. -/
inductive IdxRet where
  /-- an exact `int` -/
  | int (n : Int)
  /-- an instance of a strict subclass of `int` (`bool` included); `fq` is what `%T` prints -/
  | sub (fq : String) (n : Int)
  /-- anything else -/
  | other (fq : String)
  deriving Repr, DecidableEq, Inhabited

/-- An argument. -/
inductive IntArg (σ : Type) where
  | none
  /-- an exact `int` -/
  | int (n : Int)
  /-- an instance of a strict subclass of `int` (`True`, an `IntEnum` member); its `__index__`, if
  it defines one, is not called -/
  | sub (fq : String) (n : Int)
  /-- an object whose type has no `__index__` (`float`, `str`); `ty` is its `tp_name` -/
  | noIndex (ty : String)
  /-- an object whose type has an `__index__`; `fq` is what `%T` prints -/
  | index (fq : String) (call : Eff σ IdxRet)

/-- `Py_TYPE(o)->tp_name`, for the objects with no `__index__`. -/
def IntArg.tpName {σ : Type} : IntArg σ → String
  | .none => "NoneType"
  | .int _ => "int"
  | .sub fq _ | .index fq _ => fq
  | .noIndex ty => ty

/-- An int object: its value, and whether its type is `int` itself. -/
inductive IntObj where
  | exact (n : Int)
  | sub (fq : String) (n : Int)
  deriving Repr, DecidableEq, Inhabited

def IntObj.val : IntObj → Int
  | .exact n => n
  | .sub _ n => n

/-- `PyErr_WarnFormat(PyExc_DeprecationWarning, 1, ...)` with the finished message: `PyExc` when a
filter makes it an exception. -/
abbrev Warn (σ : Type) := String → Eff σ Unit

/-! ## Conversions, Objects/abstract.c and Objects/longobject.c -/

/-- The message of abstract.c:1420-1422 (`%.200s`). -/
def notIntegerMsg (ty : String) : String :=
  s!"'{tpNameCut 200 ty}' object cannot be interpreted as an integer"

/-- The message of abstract.c:1433-1435. -/
def badIndexMsg (fq rfq : String) : String := s!"{fq}.__index__() must return an int, not {rfq}"

/-- The message of abstract.c:1440-1444. -/
def subIndexMsg (fq rfq : String) : String :=
  s!"{fq}.__index__() must return an int, not {rfq}.  The ability to return an instance of a strict subclass of int is deprecated, and may be removed in a future version of Python."

/-- `_PyNumber_Index`, abstract.c:1410-1449: an instance of `int` is returned as it is. -/
def pyIndexRaw {σ : Type} (warn : Warn σ) : IntArg σ → Eff σ IntObj
  | .int n => pure (.exact n)
  | .sub fq n => pure (.sub fq n)
  | .index fq call => do
    match ← call with
    | .int n => pure (.exact n)
    | .other t => Eff.throw (.typeError (badIndexMsg fq t))
    | .sub t n => do
      warn (subIndexMsg fq t)
      pure (.sub t n)
  | o => Eff.throw (.typeError (notIntegerMsg o.tpName))

/-- `PyNumber_Index`, abstract.c:1456-1463: an instance of a subclass is copied to an exact int. -/
def pyIndex {σ : Type} (warn : Warn σ) (o : IntArg σ) : Eff σ IntObj := do
  match ← pyIndexRaw warn o with
  | .exact n => pure (.exact n)
  | .sub _ n => pure (.exact n)

/-- `PyNumber_Absolute` of an int object: `long_abs`, an exact int. -/
def pyAbs (o : IntObj) : IntObj := .exact (o.val.natAbs : Int)

/-- `LONG_MIN` on LP64. -/
def longMin : Int := -(2 ^ 63)

/-- `PyLong_AsLongAndOverflow`, longobject.c:593-667: the value and `overflow`; `-1` and the sign
when the value does not fit a `long`. -/
def asLongAndOverflow {σ : Type} (warn : Warn σ) (o : IntArg σ) : Eff σ (Int × Int) := do
  let v ← pyIndexRaw warn o
  if v.val > llongMax then pure (-1, 1)
  else if v.val < longMin then pure (-1, -1)
  else pure (v.val, 0)

/-! ## `gcd` and `lcm`, mathintegermodule.c:30-152 -/

/-- The loop of `math_integer_gcd_impl`, mathintegermodule.c:54-71. The conversion comes before the
`res == one` test, so every argument is converted. -/
def gcdLoopO {σ : Type} (warn : Warn σ) (res : IntObj) : List (IntArg σ) → Eff σ IntObj
  | [] => pure res
  | a :: rest => do
    let x ← pyIndexRaw warn a
    if res.val = 1 then gcdLoopO warn res rest
    else do
      let g ← Eff.lift (pyLongGCD res.val x.val)
      gcdLoopO warn (.exact g) rest

/-- `math_integer_gcd_impl`, mathintegermodule.c:30-73. -/
def gcdObj {σ : Type} (warn : Warn σ) (args : List (IntArg σ)) : Eff σ IntObj :=
  match args with
  | [.int a, .int b] => do
    let g ← Eff.lift (pyLongGCD a b)
    pure (.exact g)
  | [] => pure (.exact 0)
  | a :: rest => do
    let res ← pyIndex warn a
    if rest.length = 0 then pure (pyAbs res)
    else gcdLoopO warn res rest

/-- The loop of `math_integer_lcm_impl`, mathintegermodule.c:133-150. -/
def lcmLoopO {σ : Type} (warn : Warn σ) (res : IntObj) : List (IntArg σ) → Eff σ IntObj
  | [] => pure res
  | a :: rest => do
    let x ← pyIndex warn a
    if res.val = 0 then lcmLoopO warn res rest
    else do
      let r ← Eff.lift (longLcm res.val x.val)
      lcmLoopO warn (.exact r) rest

/-- `math_integer_lcm_impl`, mathintegermodule.c:113-152. -/
def lcmObj {σ : Type} (warn : Warn σ) (args : List (IntArg σ)) : Eff σ IntObj :=
  match args with
  | [] => pure (.exact 1)
  | a :: rest => do
    let res ← pyIndex warn a
    if rest.length = 0 then pure (pyAbs res)
    else lcmLoopO warn res rest

/-! ## `isqrt`, `factorial`, `perm`, `comb` -/

/-- `math_integer_isqrt`, mathintegermodule.c:353-481: the conversion :362-365, then the sign check
and the algorithm (`isqrt`, on the value: the comparison at the end, :456-469, is `int`'s own even
for an instance of a subclass). -/
def isqrtObj {σ : Type} (warn : Warn σ) (n : IntArg σ) : Eff σ IntObj := do
  let n ← pyIndexRaw warn n
  let r ← Eff.lift (isqrt n.val)
  pure (.exact r)

/-- `math_integer_factorial` after its checks, mathintegermodule.c:714-726. -/
def factorialTail (x : Nat) : Py Nat :=
  if x < smallFactorials.length then .ok (smallFactorials.getD x 0)
  else do
    let odd ← factorialOddPart x
    let twoValuation := x - countSetBits 64 x
    return odd <<< twoValuation

/-- `math_integer_factorial`, mathintegermodule.c:691-727. -/
def factorialObj {σ : Type} (warn : Warn σ) (arg : IntArg σ) : Eff σ IntObj := do
  let (x, overflow) ← asLongAndOverflow warn arg
  if overflow = 1 then
    Eff.throw (.overflowError s!"factorial() argument should not exceed {llongMax}")
  else if overflow = -1 ∨ x < 0 then
    Eff.throw (.valueError "factorial() not defined for negative values")
  else do
    let r ← Eff.lift (factorialTail x.toNat)
    pure (.exact r)

/-- What `perm_comb(n, k, iscomb)` gives back when `k` is 1: the object `n` itself
(mathintegermodule.c:978-980), not a new int. -/
def permCombRet (n : IntObj) (k : Int) (r : Nat) : IntObj := if k = 1 then n else .exact r

/-- `math_integer_perm_impl`, mathintegermodule.c:1041-1112. `perm` on ints is the body from the
sign checks (:1062) on; `k > n` gives a new 0. -/
def permObj {σ : Type} (warn : Warn σ) (n k : IntArg σ) : Eff σ IntObj :=
  match k with
  | .none => factorialObj warn n
  | k => do
    let n ← pyIndex warn n
    let k ← pyIndex warn k
    let r ← Eff.lift (perm n.val (some k.val))
    pure (if n.val < k.val then .exact r else permCombRet n k.val r)

/-- `math_integer_comb_impl`, mathintegermodule.c:1135-1229. `comb` on ints is the body from the
sign checks (:1153) on. -/
def combObj {σ : Type} (warn : Warn σ) (n k : IntArg σ) : Eff σ IntObj := do
  let n ← pyIndex warn n
  let k ← pyIndex warn k
  let r ← Eff.lift (comb n.val k.val)
  pure (if n.val < k.val then .exact r else permCombRet n (min k.val (n.val - k.val)) r)

end PyLean.MathInt
