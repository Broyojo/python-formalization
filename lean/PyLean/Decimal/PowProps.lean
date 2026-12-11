import PyLean.Decimal.PowerProps

/-!
`_ln_exp_bound`, `_log10_exp_bound` (_pydecimal.py:3232-3254, :3307-3335) as whole-body
statements over Python's `str`, `len` and string `<` (list order on characters), and
`Decimal.__rpow__` (:2568-2573) and `Context.power` (:5224-5302) as exact delegation to `__pow__`
for every operand.
-/

namespace PyLean.Decimal

open PyLean

/-- `str(n)` for an int: the sign, then the decimal digits. -/
def strOf (n : Int) : List Char := (if n < 0 then ['-'] else []) ++ Nat.toDigits 10 n.natAbs

/-- `str(n)` with the int/str limit (Objects/longobject.c): more than 4300 digits raise. -/
def strI (n : Int) : Py (List Char) :=
  if maxStrDigits < numDigits n.natAbs then .error (.valueError limitToStrMsg) else .ok (strOf n)

/-- `len(str(n))`, with the limit. -/
def lenStrI (n : Int) : Py Int := do return ((← strI n).length : Int)

theorem strLt_eq : ∀ a b : List Char, strLt a b = decide (a < b)
  | [], [] => by simp [strLt]
  | [], _ :: _ => by simp [strLt, List.nil_lt_cons]
  | _ :: _, [] => by simp [strLt]
  | x :: s, y :: t => by
    have ih := strLt_eq s t
    simp only [strLt, List.cons_lt_cons_iff]
    by_cases h1 : x < y
    · simp [h1]
    · by_cases h2 : x = y
      · subst h2; simp [h1, ih]
      · simp [h1, h2]

theorem pyStrInt_eq (n : Int) : pyStrInt n = strI n := by
  unfold pyStrInt strI strLimit strOf
  by_cases h : maxStrDigits < numDigits n.natAbs
  · simp [h, bind, Except.bind]
  · simp [h, bind, Except.bind, pure, Except.pure, show ¬ numDigits n.natAbs > maxStrDigits by omega]

theorem lenStr_eq (n : Int) : lenStr n = lenStrI n := by
  by_cases h : maxStrDigits < numDigits n.natAbs
  · simp [lenStr, lenStrI, strI, strLimit, h, bind, Except.bind]
  · have h' : ¬ numDigits n.natAbs > maxStrDigits := h
    simp only [lenStr, lenStrI, strI, strLimit, h, h', ↓reduceIte, bind, Except.bind, pure,
      Except.pure, strOf]
    by_cases hn : n < 0 <;> simp [hn, numDigits] <;> omega

/-- `Decimal._ln_exp_bound()` for every finite operand (any sign: the body reads only the
exponent and the digits), in source order: `adj = exp + len(int) - 1`; `adj >= 1` gives
`len(str(adj*23//10)) - 1`; `adj <= -2` gives `len(str((-1-adj)*23//10)) - 1`; otherwise
`_WorkRep` converts the digits (`int()`, the int/str limit), and `adj == 0` gives
`len(num) - len(den) - (num < den)` with `num = str(c - 10**-e)`, `den = str(c)`, while
`adj == -1` gives `e + len(str(10**-e - c)) - 1`. Every `str()` can raise the int/str-limit
`ValueError`. An infinity or NaN (outside the docstring's "finite and positive") fails at
`self._exp + len(self._int)`, a `TypeError`. That the result `r` has `ln(self) >= 10**r` (the
docstring) is not stated: the model has no real logarithm. -/
def LnExpBoundBody : Prop :=
  (∀ (s : Bool) (co : Nat) (ex : Int),
    let adj : Int := ex + numDigits co - 1
    lnExpBound (.fin s co ex) =
      if adj ≥ 1 then do return (← lenStrI (Int.fdiv (adj * 23) 10)) - 1
      else if adj ≤ -2 then do return (← lenStrI (Int.fdiv ((-1 - adj) * 23) 10)) - 1
      else if maxStrDigits < numDigits co then .error (.valueError (limitToIntMsg (numDigits co)))
      else if adj = 0 then do
        let num ← strI ((co : Int) - 10 ^ (-ex).toNat)
        let den ← strI (co : Int)
        return (num.length : Int) - den.length - (if num < den then 1 else 0)
      else do
        let t ← strI (10 ^ (-ex).toNat - (co : Int))
        return ex + (t.length : Int) - 1) ∧
  (∀ d : Dec, (∀ s co ex, d ≠ .fin s co ex) → ∃ msg, lnExpBound d = .error (.typeError msg))

/-- `Decimal._log10_exp_bound()` for every finite operand, in source order: `adj >= 1` gives
`len(str(adj)) - 1`; `adj <= -2` gives `len(str(-1-adj)) - 1`; otherwise `_WorkRep`'s
conversion, then `adj == 0` gives `len(num) - len(den) - (num < den) + 2` with
`num = str(c - 10**-e)`, `den = str(231*c)`, and `adj == -1` gives
`len(num) + e - (num < "231") - 1` with `num = str(10**-e - c)`. Non-finite operands fail with a
`TypeError`. The docstring's bound (`log10(self) >= 10**r`) is not stated. -/
def Log10ExpBoundBody : Prop :=
  (∀ (s : Bool) (co : Nat) (ex : Int),
    let adj : Int := ex + numDigits co - 1
    log10ExpBound (.fin s co ex) =
      if adj ≥ 1 then do return (← lenStrI adj) - 1
      else if adj ≤ -2 then do return (← lenStrI (-1 - adj)) - 1
      else if maxStrDigits < numDigits co then .error (.valueError (limitToIntMsg (numDigits co)))
      else if adj = 0 then do
        let num ← strI ((co : Int) - 10 ^ (-ex).toNat)
        let den ← strI (231 * (co : Int))
        return (num.length : Int) - den.length - (if num < den then 1 else 0) + 2
      else do
        let num ← strI (10 ^ (-ex).toNat - (co : Int))
        return (num.length : Int) + ex - (if num < "231".toList then 1 else 0) - 1) ∧
  (∀ d : Dec, (∀ s co ex, d ≠ .fin s co ex) → ∃ msg, log10ExpBound d = .error (.typeError msg))

theorem workRep_ok (s : Bool) (co : Nat) (ex : Int) (h : numDigits co ≤ maxStrDigits) :
    workRep (.fin s co ex) = .ok (s, co, ex) := by
  simp [workRep, intLimit, Nat.not_lt.2 h, bind, Except.bind, pure, Except.pure]

theorem workRep_big (s : Bool) (co : Nat) (ex : Int) (h : maxStrDigits < numDigits co) :
    workRep (.fin s co ex) = .error (.valueError (limitToIntMsg (numDigits co))) := by
  simp [workRep, intLimit, h, bind, Except.bind]

theorem lnExpBoundBody_proven : LnExpBoundBody := by
  refine ⟨fun s co ex => ?_, fun d hd => ?_⟩
  · intro adj
    have hadj : ex + (numDigits co : Int) - 1 = adj := rfl
    simp only [lnExpBound, hadj, lenStr_eq]
    by_cases h1 : adj ≥ 1
    · simp only [h1, ↓reduceIte] <;> try rfl
    by_cases h2 : adj ≤ -2
    · simp only [h1, h2, ↓reduceIte] <;> try rfl
    simp only [h1, h2, ↓reduceIte]
    by_cases hd : maxStrDigits < numDigits co
    · simp only [hd, ↓reduceIte, workRep_big false co ex hd, bind, Except.bind]
    simp only [hd, ↓reduceIte, workRep_ok false co ex (Nat.le_of_not_lt hd), bind, Except.bind]
    have hnd := numDigits_pos co
    have hp : pow10 (-ex) = .ok (10 ^ (-ex).toNat) := pow10_ok _ (by omega)
    simp only [hp, pyStrInt_eq, strLt_eq, decide_eq_true_eq]
  · cases d with
    | fin s co ex => exact absurd rfl (hd s co ex)
    | inf => exact ⟨_, rfl⟩
    | nan => exact ⟨_, rfl⟩

theorem log10ExpBoundBody_proven : Log10ExpBoundBody := by
  refine ⟨fun s co ex => ?_, fun d hd => ?_⟩
  · intro adj
    have hadj : ex + (numDigits co : Int) - 1 = adj := rfl
    simp only [log10ExpBound, hadj, lenStr_eq]
    by_cases h1 : adj ≥ 1
    · simp only [h1, ↓reduceIte] <;> try rfl
    by_cases h2 : adj ≤ -2
    · simp only [h1, h2, ↓reduceIte] <;> try rfl
    simp only [h1, h2, ↓reduceIte]
    by_cases hd : maxStrDigits < numDigits co
    · simp only [hd, ↓reduceIte, workRep_big false co ex hd, bind, Except.bind]
    simp only [hd, ↓reduceIte, workRep_ok false co ex (Nat.le_of_not_lt hd), bind, Except.bind]
    have hnd := numDigits_pos co
    have hp : pow10 (-ex) = .ok (10 ^ (-ex).toNat) := pow10_ok _ (by omega)
    simp only [hp, pyStrInt_eq, strLt_eq, decide_eq_true_eq]
  · cases d with
    | fin s co ex => exact absurd rfl (hd s co ex)
    | inf => exact ⟨_, rfl⟩
    | nan => exact ⟨_, rfl⟩

/-! ## `__rpow__`, `Context.power` -/

/-- `Decimal.__rpow__(other, modulo)` (_pydecimal.py:2568-2573) for every `self`, `other`,
`modulo`, context and cache: `_convert_other(other)` (an int is converted, with the int/str
limit; a tuple or any other object is `NotImplemented`, `none`), then exactly
`other.__pow__(self, modulo, context=context)`: the operands swapped, the modulo passed on. -/
def RpowExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal) (st : List Char) (a : Dec) (m : Option Arg),
    (∀ d : Dec, dcRun (dunderRpow c a (.dec d) m) fl st = dcRun (dunderPow c d (.dec a) m) fl st) ∧
    (∀ n : Int, dcRun (dunderRpow c a (.int n) m) fl st =
      if maxStrDigits < numDigits n.natAbs then .error (.valueError limitToStrMsg) st
      else dcRun (dunderPow c (.fin (n < 0) n.natAbs 0) (.dec a) m) fl st) ∧
    (∀ t : List StrErr, dcRun (dunderRpow c a (.tuple t) m) fl st = .ok (none, fl) st) ∧
    (∀ s : StrErr, dcRun (dunderRpow c a (.other s) m) fl st = .ok (none, fl) st)

/-- `Context.power(a, b, modulo)` (_pydecimal.py:5224-5302) for every operand, context and
cache: `_convert_other(a, raiseit=True)` (a Decimal as is, an int converted with the int/str
limit, a tuple or other object the formatted `TypeError`), then `a.__pow__(b, modulo,
context=self)`; its `NotImplemented` raises `TypeError("Unable to convert %s to Decimal" % b)`,
formatting `b`; anything else (value or exception) is returned as is. -/
def ContextPowerExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal) (st : List Char) (b : Arg) (m : Option Arg),
    (∀ d : Dec, dcRun (contextPower c (.dec d) b m) fl st =
      match dcRun (dunderPow c d b m) fl st with
      | .ok (some r, fl') s => .ok (r, fl') s
      | .ok (none, _) s => .error (unableExc b) s
      | .error e s => .error e s) ∧
    (∀ n : Int, dcRun (contextPower c (.int n) b m) fl st =
      if maxStrDigits < numDigits n.natAbs then .error (.valueError limitToStrMsg) st
      else match dcRun (dunderPow c (.fin (n < 0) n.natAbs 0) b m) fl st with
        | .ok (some r, fl') s => .ok (r, fl') s
        | .ok (none, _) s => .error (unableExc b) s
        | .error e s => .error e s) ∧
    (∀ t : List StrErr, dcRun (contextPower c (.tuple t) b m) fl st = .error (unableExc (.tuple t)) st) ∧
    (∀ s : StrErr, dcRun (contextPower c (.other s) b m) fl st = .error (unableExc (.other s)) st)

theorem rpowExact_proven : RpowExact := by
  intro c fl st a m
  refine ⟨fun d => ?_, fun n => ?_, fun t => ?_, fun s => ?_⟩
  · dcsimp [dunderRpow, convertOther]
  · by_cases hn : maxStrDigits < numDigits n.natAbs
    · dcsimp [dunderRpow, convertOther, pyFromInt, strLimit, hn]
    · simp only [dunderRpow, dcRun, hn, if_false]
      dcsimp [convertOther, pyFromInt, strLimit, hn]
  · dcsimp [dunderRpow, convertOther]
  · dcsimp [dunderRpow, convertOther]

theorem contextPowerExact_proven : ContextPowerExact := by
  intro c fl st b m
  refine ⟨fun d => ?_, fun n => ?_, fun t => ?_, fun s => ?_⟩
  · simp only [contextPower, dcRun]
    dcsimp [convertRaise, convertOther]
    generalize (dunderPow c d b m fl) st = R
    rcases R with ⟨⟨_ | r, fl'⟩, s⟩ | ⟨e, s⟩ <;> rfl
  · by_cases hn : maxStrDigits < numDigits n.natAbs
    · dcsimp [contextPower, convertRaise, convertOther, pyFromInt, strLimit, hn]
    · simp only [contextPower, dcRun, hn, if_false]
      dcsimp [convertRaise, convertOther, pyFromInt, strLimit, hn]
      generalize (dunderPow c _ b m fl) st = R
      rcases R with ⟨⟨_ | r, fl'⟩, s⟩ | ⟨e, s⟩ <;> rfl
  · dcsimp [contextPower, convertRaise, convertOther]
  · dcsimp [contextPower, convertRaise, convertOther]

end PyLean.Decimal
