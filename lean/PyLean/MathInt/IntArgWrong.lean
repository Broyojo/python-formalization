import PyLean.MathInt.IntArgSpec

/-!
Wrong versions of `gcd`, `lcm`, `isqrt`, `factorial`, `perm` and `comb` that the statements of
`IntArgSpec.lean` reject, each on a concrete call. The state counts the calls of Python code.
-/

namespace PyLean.MathInt.IntArgWrong

open PyLean PyLean.MathInt

/-- An `__index__` that returns `n`, and one that raises. -/
def ix (n : Int) : IntArg Nat := .index "I" fun s => (.ok (.int n), s + 1)
def bad (m : String) : IntArg Nat := .index "B" fun s => (.error (.keyError m), s + 1)
/-- An `__index__` that returns an instance of a strict subclass of `int`. -/
def ixSub (n : Int) : IntArg Nat := .index "I" fun s => (.ok (.sub "bool" n), s + 1)
def flt : IntArg Nat := .noIndex "float"
def tru : IntArg Nat := .sub "bool" 1
/-- The default filter (the warning passes), and `error`. -/
def w0 : Warn Nat := fun _ s => (.ok (), s + 100)
def wErr : Warn Nat := fun m s => (.error (.named "DeprecationWarning" m), s + 100)

section
variable {σ : Type}

/-! ## `gcd` -/

/-- Stops at 1 without converting the rest. -/
def gcdStop (warn : Warn σ) : List (IntArg σ) → Eff σ IntObj
  | [] => pure (.exact 0)
  | a :: rest => do
    let g ← pyIndex warn a
    let rec go (g : Int) : List (IntArg σ) → Eff σ IntObj
      | [] => pure (.exact (g.natAbs : Int))
      | a :: rest => if g = 1 then pure (.exact 1) else do go (Int.gcd g (← pyIndex warn a).val) rest
    go g.val rest
/-- Converts from the right. -/
def gcdRight (warn : Warn σ) (args : List (IntArg σ)) : Eff σ IntObj := gcdObj warn args.reverse
/-- One argument is returned with its sign. -/
def gcdSign (warn : Warn σ) : List (IntArg σ) → Eff σ IntObj
  | [a] => pyIndex warn a
  | args => gcdObj warn args
/-- One `int` (or `bool`) argument is returned without a conversion. -/
def gcdOneRaw (warn : Warn σ) : List (IntArg σ) → Eff σ IntObj
  | [a] => pyIndexRaw warn a
  | args => gcdObj warn args
/-- The deprecation warning is dropped. -/
def gcdNoWarn (_ : Warn σ) (args : List (IntArg σ)) : Eff σ IntObj := gcdObj (fun _ => pure ()) args

theorem gcd_rejected :
    ¬ GcdIs (fun _ => gcdStop) ∧ ¬ GcdIs (fun _ => gcdRight) ∧ ¬ GcdIs (fun _ => gcdSign) ∧
    ¬ GcdIs (fun _ => gcdOneRaw) ∧ ¬ GcdIs (fun _ => gcdNoWarn) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.unique w0 [.int 1, .int 2, flt] 0) (by decide +kernel)
  · exact absurd (h.unique w0 [bad "a", bad "b"] 0) (by decide +kernel)
  · exact absurd (h.unique w0 [.int (-3)] 0) (by decide +kernel)
  · exact absurd (h.unique w0 [tru] 0) (by decide +kernel)
  · exact absurd (h.unique wErr [ixSub 4, .int 6] 0) (by decide +kernel)

/-! ## `lcm` -/

/-- Stops at 0 without converting the rest. -/
def lcmStop (warn : Warn σ) : List (IntArg σ) → Eff σ IntObj
  | [] => pure (.exact 1)
  | a :: rest => do
    let g ← pyIndex warn a
    let rec go (g : Int) : List (IntArg σ) → Eff σ IntObj
      | [] => pure (.exact (g.natAbs : Int))
      | a :: rest => if g = 0 then pure (.exact 0) else do go (Nat.lcm g.natAbs (← pyIndex warn a).val.natAbs) rest
    go g.val rest
/-- Converts from the right. -/
def lcmRight (warn : Warn σ) (args : List (IntArg σ)) : Eff σ IntObj := lcmObj warn args.reverse
/-- `lcm()` is 0. -/
def lcmEmpty (warn : Warn σ) : List (IntArg σ) → Eff σ IntObj
  | [] => pure (.exact 0)
  | args => lcmObj warn args
/-- Every conversion failure is one `TypeError`. -/
def lcmOneErr (warn : Warn σ) (args : List (IntArg σ)) : Eff σ IntObj := fun s =>
  match lcmObj warn args s with
  | (.error _, s') => (.error (.typeError "'object' object cannot be interpreted as an integer"), s')
  | r => r

theorem lcm_rejected :
    ¬ LcmIs (fun _ => lcmStop) ∧ ¬ LcmIs (fun _ => lcmRight) ∧ ¬ LcmIs (fun _ => lcmEmpty) ∧
    ¬ LcmIs (fun _ => lcmOneErr) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.unique w0 [.int 0, flt] 0) (by decide +kernel)
  · exact absurd (h.unique w0 [bad "a", bad "b"] 0) (by decide +kernel)
  · exact absurd (h.unique w0 [] 0) (by decide +kernel)
  · exact absurd (h.unique w0 [bad "a"] 0) (by decide +kernel)

/-! ## `isqrt` -/

/-- Only `int` is taken. -/
def isqrtIntOnly (warn : Warn σ) : IntArg σ → Eff σ IntObj
  | .index fq _ => Eff.throw (.typeError (notIntegerMsg fq))
  | n => isqrtObj warn n
/-- Another text for a negative argument. -/
def isqrtText (warn : Warn σ) (n : IntArg σ) : Eff σ IntObj := do
  let n ← pyIndexRaw warn n
  if n.val < 0 then Eff.throw (.valueError "math domain error")
  else do pure (.exact (← Eff.lift (isqrt n.val)))
/-- The rounded-up root. -/
def isqrtCeil (warn : Warn σ) (n : IntArg σ) : Eff σ IntObj := do
  let n ← pyIndexRaw warn n
  let r ← Eff.lift (isqrt n.val)
  pure (.exact (if (r : Int) * r < n.val then r + 1 else r))
/-- `__index__` is called twice. -/
def isqrtTwice (warn : Warn σ) (n : IntArg σ) : Eff σ IntObj := do
  let _ ← pyIndexRaw warn n
  isqrtObj warn n

theorem isqrt_rejected :
    ¬ IsqrtIs (fun _ => isqrtIntOnly) ∧ ¬ IsqrtIs (fun _ => isqrtText) ∧ ¬ IsqrtIs (fun _ => isqrtCeil) ∧
    ¬ IsqrtIs (fun _ => isqrtTwice) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.unique w0 (ix 9) 0) (by decide +kernel)
  · exact absurd (h.unique w0 (ix (-1)) 0) (by decide +kernel)
  · exact absurd (h.unique w0 (.int 8) 0) (by decide +kernel)
  · exact absurd (h.unique w0 (ix 9) 0) (by decide +kernel)

/-! ## `factorial` -/

/-- An int below `LONG_MIN` is reported as too large. -/
def factorialBelow (warn : Warn σ) (n : IntArg σ) : Eff σ IntObj := do
  let (x, overflow) ← asLongAndOverflow warn n
  if overflow ≠ 0 then Eff.throw (.overflowError s!"factorial() argument should not exceed {llongMax}")
  else if x < 0 then Eff.throw (.valueError "factorial() not defined for negative values")
  else do pure (.exact (← Eff.lift (factorialTail x.toNat)))
/-- `overflow` is not looked at: the -1 that stands for it is a negative value. -/
def factorialNoOv (warn : Warn σ) (n : IntArg σ) : Eff σ IntObj := do
  let (x, _) ← asLongAndOverflow warn n
  if x < 0 then Eff.throw (.valueError "factorial() not defined for negative values")
  else do pure (.exact (← Eff.lift (factorialTail x.toNat)))
/-- A float is its integer part, as up to 3.9 for `5.0`. -/
def factorialFloat (warn : Warn σ) : IntArg σ → Eff σ IntObj
  | .noIndex "float" => pure (.exact 120)
  | n => factorialObj warn n

theorem factorial_rejected :
    ¬ FactorialIs (fun _ => factorialBelow) ∧ ¬ FactorialIs (fun _ => factorialNoOv) ∧
    ¬ FactorialIs (fun _ => factorialFloat) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.unique w0 (.int (-2 ^ 63 - 1)) 0) (by decide +kernel)
  · exact absurd (h.unique w0 (.int (2 ^ 63)) 0) (by decide +kernel)
  · exact absurd (h.unique w0 flt 0) (by decide +kernel)

/-! ## `perm` and `comb` -/

/-- `n` is checked before `k` is converted. -/
def early (f : IntArg σ → IntArg σ → Eff σ IntObj) (warn : Warn σ) (n k : IntArg σ) : Eff σ IntObj := do
  let m ← pyIndex warn n
  if m.val < 0 then Eff.throw (.valueError "n must be a non-negative integer") else f (.int m.val) k
/-- `k` is converted first. -/
def kFirst (f : IntArg σ → IntArg σ → Eff σ IntObj) (warn : Warn σ) (n k : IntArg σ) : Eff σ IntObj := do
  let k ← pyIndex warn k
  let n ← pyIndex warn n
  f (.int n.val) (.int k.val)
/-- The two texts for negative arguments are swapped. -/
def swapText (f : IntArg σ → IntArg σ → Eff σ IntObj) (n k : IntArg σ) : Eff σ IntObj := fun s =>
  match f n k s with
  | (.error (.valueError "n must be a non-negative integer"), s') =>
    (.error (.valueError "k must be a non-negative integer"), s')
  | (.error (.valueError "k must be a non-negative integer"), s') =>
    (.error (.valueError "n must be a non-negative integer"), s')
  | r => r
/-- `k` equal to 1 gives back the argument itself, `True` for `perm(True, 1)`. -/
def sameObj (f : IntArg σ → IntArg σ → Eff σ IntObj) : IntArg σ → IntArg σ → Eff σ IntObj
  | .sub fq n, .int 1 => pure (.sub fq n)
  | n, k => f n k
/-- `perm(n, None)` checks as `perm(n, k)` does. -/
def permNoneText (warn : Warn σ) : IntArg σ → IntArg σ → Eff σ IntObj
  | .int n, .none => if n < 0 then Eff.throw (.valueError "n must be a non-negative integer") else factorialObj warn (.int n)
  | n, k => permObj warn n k
/-- The size of `k` is checked before `k > n`. -/
def bigFirst (f : IntArg σ → IntArg σ → Eff σ IntObj) (msg : String) : IntArg σ → IntArg σ → Eff σ IntObj
  | .int n, .int k => if 0 ≤ n ∧ k > llongMax then Eff.throw (.overflowError msg) else f (.int n) (.int k)
  | n, k => f n k
/-- `comb(n, None)` is `comb(n, n)`. -/
def combNone (warn : Warn σ) : IntArg σ → IntArg σ → Eff σ IntObj
  | n, .none => combObj warn n n
  | n, k => combObj warn n k

theorem perm_rejected :
    ¬ PermIs (fun _ w => early (permObj w) w) ∧ ¬ PermIs (fun _ w => kFirst (permObj w) w) ∧
    ¬ PermIs (fun _ w => swapText (permObj w)) ∧ ¬ PermIs (fun _ w => sameObj (permObj w)) ∧
    ¬ PermIs (fun _ => permNoneText) ∧
    ¬ PermIs (fun _ w => bigFirst (permObj w) (llongMaxMsg "k")) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.unique w0 (.int (-1)) flt 0) (by decide +kernel)
  · exact absurd (h.unique w0 (bad "n") (bad "k") 0) (by decide +kernel)
  · exact absurd (h.unique w0 (.int (-1)) (.int (-1)) 0) (by decide +kernel)
  · exact absurd (h.unique w0 tru (.int 1) 0) (by decide +kernel)
  · exact absurd (h.unique w0 (.int (-1)) .none 0) (by decide +kernel)
  · exact absurd (h.unique w0 (.int 5) (.int (2 ^ 63)) 0) (by decide +kernel)

theorem comb_rejected :
    ¬ CombIs (fun _ w => early (combObj w) w) ∧ ¬ CombIs (fun _ w => kFirst (combObj w) w) ∧
    ¬ CombIs (fun _ w => swapText (combObj w)) ∧ ¬ CombIs (fun _ w => sameObj (combObj w)) ∧
    ¬ CombIs (fun _ => combNone) ∧
    ¬ CombIs (fun _ w => bigFirst (combObj w) (llongMaxMsg "min(n - k, k)")) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (h.unique w0 (.int (-1)) flt 0) (by decide +kernel)
  · exact absurd (h.unique w0 (bad "n") (bad "k") 0) (by decide +kernel)
  · exact absurd (h.unique w0 (.int (-1)) (.int (-1)) 0) (by decide +kernel)
  · exact absurd (h.unique w0 tru (.int 1) 0) (by decide +kernel)
  · exact absurd (h.unique w0 (.int 3) .none 0) (by decide +kernel)
  · exact absurd (h.unique w0 (.int 5) (.int (2 ^ 63)) 0) (by decide +kernel)

end

end PyLean.MathInt.IntArgWrong
