import PyLean.Decimal.Power
import PyLean.Decimal.FixExact
import PyLean.Decimal.ExpLogPins
import PyLean.Decimal.CreateExact

/-!
Statements for `exp`, `ln`, `log10` (`Power.lean`) and their `Context` wrappers.

Each statement gives the outcome for every input: the special values in source order with their
signals and the trap they can raise; the crude ranges of `exp` as the values and flags they round
to under any context (the rounding mode is replaced by ROUND_HALF_EVEN); `log10` of a power of ten
as the exact integer handed to `_fix`; and the main path as the composition of the fixed-point
helpers (`_dexp`, `_dlog`, `_dlog10`) at the precisions the source asks for, rounded by `_fix`
(`fixSpec`, an independent statement of rounding). Correct rounding of the transcendental results
is NOT proven: the model has no real exponential or logarithm; the C twin difftest
(`difftest/decimal_pow_diff.py`) compares them with libmpdec.
-/

namespace PyLean.Decimal

open PyLean

/-- The outcome of a `DC` computation from flags `fl` and cache `st`. -/
def dcRun {α : Type} (m : DC α) (fl : List Signal) (st : List Char) :
    EStateM.Result PyExc (List Char) (α × List Signal) := (m.run fl).run st

/-- A flag-only outcome with the cache left as it was. -/
def ofPy {α : Type} (x : Py (α × List Signal)) (st : List Char) :
    EStateM.Result PyExc (List Char) (α × List Signal) :=
  match x with
  | .ok v => .ok v st
  | .error e => .error e st

theorem dcRun_liftDM_bind {α β : Type} (x : DM α) (f : α → DC β) (fl : List Signal) (st : List Char) :
    dcRun (liftDM x >>= f) fl st =
      match x.run fl with
      | .ok (v, fl') => dcRun (f v) fl' st
      | .error e => .error e st := by
  unfold dcRun liftDM liftMS
  simp only [StateT.run, bind, StateT.bind, EStateM.run, EStateM.bind]
  cases h : x fl <;> simp [h]

theorem dcRun_liftDM {α : Type} (x : DM α) (fl : List Signal) (st : List Char) :
    dcRun (liftDM x) fl st = ofPy (x.run fl) st := by
  unfold dcRun liftDM liftMS ofPy
  simp only [StateT.run, EStateM.run]
  cases h : x fl <;> simp [h]

theorem dcRun_pure {α : Type} (v : α) (fl : List Signal) (st : List Char) :
    dcRun (pure v : DC α) fl st = .ok (v, fl) st := rfl

theorem halfEven_traps (c : Ctx) : c.halfEven.traps = c.traps := rfl

/-- `sigRun` reads only the traps, which `_shallow_copy` shares. -/
theorem sigRun_halfEven (c : Ctx) (ss fl : List Signal) (v : Dec) :
    sigRun c.halfEven ss fl v = sigRun c ss fl v := by
  induction ss generalizing fl with
  | nil => rfl
  | cons s ss ih => simp only [sigRun, halfEven_traps, ih]

theorem ten_pow_split (p : Nat) (hp : 1 ≤ p) : (10 : Nat) ^ p = 10 * 10 ^ (p - 1) := by
  rw [← Nat.pow_succ']; congr 1; omega

theorem nd_tenPow (n : Nat) : numDigits (10 ^ n) = n + 1 :=
  numDigits_eq (by simp) (Nat.pow_lt_pow_right (by decide) (by omega)) (by omega)

/-! ## The precision-raising loops, in primitive terms -/

/-- The result type of a loop run: an exception or a value, with the `_log10_digits` cache it
leaves. -/
abbrev LoopRes := EStateM.Result PyExc (List Char) (Int × Int)

/-- The `while True` loop of `exp`, _pydecimal.py:3158-3163, from `extra` and cache `st`, with
`c, e = op.int, op.exp` (`cc` carries the sign) and `p = context.prec`, written step by step and
independently of the model's `expLoop`. `ExpRun cc e p n extra st R` says the loop makes `n`
passes and ends with `R`. One pass calls `_dexp(c, e, p+extra)` (the callee, `pyDexp`) and:

* `_dexp` raises: the loop raises the same exception, with the cache `_dexp` left (`raise`);
* `str(coeff)` exceeds the int/str limit: `len(str(coeff))` raises it (`strBig`);
* otherwise, with `L = len(str(coeff))` (`lenC`, the sign included): `L-p-1 < 0` would make
  `10**(L-p-1)` a float, outside the int model, and ends the run with `pow10Scope` (`short`; not
  reached: `_dexp` returns `10**(p+extra-1) <= coeff`, its docstring, :6011-6014); else the exit
  test `coeff % (5*10**(L-p-1))` is non-zero: `break` with `(coeff, exp)` (`brk`), or zero:
  `extra += 3` and the next pass (`cont`).

Every pass meets exactly one rule, so a run always exists (`expRun_exists`), and no run is longer
than `loopFuel (p+3)` passes (`expRun_fuel`): a pass with `p + extra + 2 >= 4300` always raises
(`dexp_big`), and with a cache of at most 4300 characters it raises the int/str-limit
`ValueError` (`dexp_limit`). -/
inductive ExpRun (cc e : Int) (p : Nat) : Nat → Int → List Char → LoopRes → Prop
  | raise (extra : Int) (st s : List Char) (err : PyExc) :
      (pyDexp cc e ((p : Int) + extra)).run st = .error err s →
      ExpRun cc e p 1 extra st (.error err s)
  | strBig (extra : Int) (st s : List Char) (coeff ex : Int) :
      (pyDexp cc e ((p : Int) + extra)).run st = .ok (coeff, ex) s →
      maxStrDigits < numDigits coeff.natAbs →
      ExpRun cc e p 1 extra st (.error (.valueError limitToStrMsg) s)
  | short (extra : Int) (st s : List Char) (coeff ex : Int) :
      (pyDexp cc e ((p : Int) + extra)).run st = .ok (coeff, ex) s →
      numDigits coeff.natAbs ≤ maxStrDigits → lenC coeff < (p : Int) + 1 →
      ExpRun cc e p 1 extra st (.error pow10Scope s)
  | brk (extra : Int) (st s : List Char) (coeff ex : Int) :
      (pyDexp cc e ((p : Int) + extra)).run st = .ok (coeff, ex) s →
      numDigits coeff.natAbs ≤ maxStrDigits → (p : Int) + 1 ≤ lenC coeff →
      coeff % (5 * 10 ^ (lenC coeff - p - 1).toNat) ≠ 0 →
      ExpRun cc e p 1 extra st (.ok (coeff, ex) s)
  | cont (n : Nat) (extra : Int) (st s : List Char) (coeff ex : Int) (R : LoopRes) :
      (pyDexp cc e ((p : Int) + extra)).run st = .ok (coeff, ex) s →
      numDigits coeff.natAbs ≤ maxStrDigits → (p : Int) + 1 ≤ lenC coeff →
      coeff % (5 * 10 ^ (lenC coeff - p - 1).toNat) = 0 →
      ExpRun cc e p n (extra + 3) s R → ExpRun cc e p (n + 1) extra st R

/-- The `while True` loop of `ln`, _pydecimal.py:3292-3298 (`f = _dlog`), and of `log10`,
:3373-3379 (`f = _dlog10`), from `places` and cache `st`, written step by step and independently
of the model's `logLoopP`. One pass calls `f(c, e, places)` and: `f` raises (`raise`);
`str(abs(coeff))` exceeds the int/str limit (`strBig`); otherwise, with `L = len(str(abs(coeff)))`,
`L-p-1 < 0` is outside the int model (`short`, `pow10Scope`; the source's
`# assert len(str(abs(coeff)))-p >= 1` says it is not reached); else `coeff % (5*10**(L-p-1))`
is non-zero: `break` with `(coeff, places)`, the `places` this pass used (`brk`), or zero:
`places += 3` and the next pass (`cont`). A run always exists and is at most `loopFuel places`
passes long (`logRun_exists`, `logRun_fuel`): a pass with `places + 2 >= 4300` always raises
(`dlog_big`, `dlog10_big`; for a positive `c`, `_ilog`'s int/str-limit `ValueError`). -/
inductive LogRun (f : Int → Int → Int → MS Int) (cc e : Int) (p : Nat) :
    Nat → Int → List Char → LoopRes → Prop
  | raise (places : Int) (st s : List Char) (err : PyExc) :
      (f cc e places).run st = .error err s → LogRun f cc e p 1 places st (.error err s)
  | strBig (places : Int) (st s : List Char) (coeff : Int) :
      (f cc e places).run st = .ok coeff s → maxStrDigits < numDigits coeff.natAbs →
      LogRun f cc e p 1 places st (.error (.valueError limitToStrMsg) s)
  | short (places : Int) (st s : List Char) (coeff : Int) :
      (f cc e places).run st = .ok coeff s →
      numDigits coeff.natAbs ≤ maxStrDigits → numDigits coeff.natAbs < p + 1 →
      LogRun f cc e p 1 places st (.error pow10Scope s)
  | brk (places : Int) (st s : List Char) (coeff : Int) :
      (f cc e places).run st = .ok coeff s →
      numDigits coeff.natAbs ≤ maxStrDigits → p + 1 ≤ numDigits coeff.natAbs →
      coeff % (5 * 10 ^ (numDigits coeff.natAbs - p - 1)) ≠ 0 →
      LogRun f cc e p 1 places st (.ok (coeff, places) s)
  | cont (n : Nat) (places : Int) (st s : List Char) (coeff : Int) (R : LoopRes) :
      (f cc e places).run st = .ok coeff s →
      numDigits coeff.natAbs ≤ maxStrDigits → p + 1 ≤ numDigits coeff.natAbs →
      coeff % (5 * 10 ^ (numDigits coeff.natAbs - p - 1)) = 0 →
      LogRun f cc e p n (places + 3) s R → LogRun f cc e p (n + 1) places st R

theorem expRun_loop (cc e : Int) (p : Nat) (n : Nat) (extra : Int) (st : List Char) (R : LoopRes)
    (hr : ExpRun cc e p n extra st R) : ∀ k, n ≤ k → (expLoop cc e p k extra).run st = R := by
  induction hr with
  | raise extra st s err h =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    simp [expLoop, EStateM.run, bind, EStateM.bind, h]
  | strBig extra st s coeff ex h hb =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    simp [expLoop, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_big _ hb,
      Except.bind]
  | short extra st s coeff ex h hb hl =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    simp [expLoop, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_ok _ hb,
      pow10_neg _ (show lenC coeff - p - 1 < 0 by omega), Except.bind]
  | brk extra st s coeff ex h hb hl ht =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    rw [show (lenC coeff - p - 1).toNat = (lenC coeff).toNat - p - 1 by omega] at ht
    simp [expLoop, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_ok _ hb,
      pow10_ok _ (show 0 ≤ lenC coeff - p - 1 by omega), Except.bind, pure, Except.pure,
      EStateM.pure, ht]
  | cont n extra st s coeff ex R h hb hl ht _ ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    rw [show (lenC coeff - p - 1).toNat = (lenC coeff).toNat - p - 1 by omega] at ht
    have ih' := ih k (by omega)
    simp only [EStateM.run] at ih'
    simp [expLoop, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_ok _ hb,
      pow10_ok _ (show 0 ≤ lenC coeff - p - 1 by omega), Except.bind, pure, Except.pure,
      EStateM.pure, ht, ih']

theorem expRun_ok (cc e : Int) (p : Nat) (n : Nat) (extra : Int) (st : List Char) (R : LoopRes)
    (hr : ExpRun cc e p n extra st R) :
    ∀ coeff ex s, R = .ok (coeff, ex) s → numDigits coeff.natAbs ≤ maxStrDigits := by
  induction hr with
  | raise => intro _ _ _ h; cases h
  | strBig => intro _ _ _ h; cases h
  | short => intro _ _ _ h; cases h
  | brk extra st s coeff ex h hb =>
    intro a b c h'; cases h'; exact hb
  | cont _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem logRun_loop (f : Int → Int → Int → MS Int) (cc e : Int) (p : Nat) (n : Nat) (places : Int)
    (st : List Char) (R : LoopRes)
    (hr : LogRun f cc e p n places st R) : ∀ k, n ≤ k → (logLoopP f cc e p k places).run st = R := by
  induction hr with
  | raise places st s err h =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    simp [logLoopP, EStateM.run, bind, EStateM.bind, h]
  | strBig places st s coeff h hb =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    have hb' : maxStrDigits < numDigits (coeff.natAbs : Int).natAbs := by simpa using hb
    simp [logLoopP, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_big _ hb',
      Except.bind]
  | short places st s coeff h hb hl =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    simp [logLoopP, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_natAbs _ hb,
      pow10_neg _ (show (numDigits coeff.natAbs : Int) - p - 1 < 0 by omega), Except.bind]
  | brk places st s coeff h hb hl ht =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    simp [logLoopP, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_natAbs _ hb,
      pow10_ok _ (show (0 : Int) ≤ (numDigits coeff.natAbs : Int) - p - 1 by omega), Except.bind,
      pure, Except.pure, EStateM.pure, ht]
  | cont n places st s coeff R h hb hl ht _ ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    have ih' := ih k (by omega)
    simp only [EStateM.run] at ih'
    simp [logLoopP, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_natAbs _ hb,
      pow10_ok _ (show (0 : Int) ≤ (numDigits coeff.natAbs : Int) - p - 1 by omega), Except.bind,
      pure, Except.pure, ht, ih']

theorem logRun_ok (f : Int → Int → Int → MS Int) (cc e : Int) (p : Nat) (n : Nat) (places : Int)
    (st : List Char) (R : LoopRes) (hr : LogRun f cc e p n places st R) :
    ∀ coeff pl s, R = .ok (coeff, pl) s → numDigits coeff.natAbs ≤ maxStrDigits := by
  induction hr with
  | raise => intro _ _ _ h; cases h
  | strBig => intro _ _ _ h; cases h
  | short => intro _ _ _ h; cases h
  | brk places st s coeff h hb =>
    intro a b c h'; cases h'; exact hb
  | cont _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

/-! ## Every run is finite: the int/str limit ends it -/

/-- `_dexp(c, e, p)` with `p + 2 >= 4300` raises, for every `c`, `e` and cache (`DexpExact`). -/
theorem dexp_big (c e p0 : Int) (st : List Char) (hP : 4300 ≤ p0 + 2) :
    ∃ err s, (pyDexp c e p0).run st = .error err s := by
  have H := dexpExact_proven c e p0 st
  by_cases hc : maxStrDigits < numDigits c.natAbs
  · exact ⟨_, _, H.1 hc⟩
  have hc' := Nat.le_of_not_lt hc
  by_cases hq : dexpQ c e p0 < 0
  · exact ⟨_, _, H.2.1 hc' hq⟩
  obtain ⟨h1, h2, h3⟩ := H.2.2 hc' (by omega)
  cases hg : (getdigits (dexpQ c e p0)).run st with
  | error x s' => exact ⟨_, _, h1 x s' hg⟩
  | ok lg s' =>
    by_cases hl : lg = 0
    · subst hl; exact ⟨_, _, h2 s' hg⟩
    · exact ⟨_, _, (h3 lg s' hg hl).2.1 (by omega) hP⟩

/-- With a `_log10_digits` cache of at most 4300 characters (all the class ever stores:
`digits.rstrip('0')[:-1]` of a `str()` within the limit), the error of `dexp_big` is the
int/str-limit `ValueError` of `_log10_digits(q)` (`q >= p + 2 >= 4300`), cache unchanged. -/
theorem dexp_limit (c e p0 : Int) (st : List Char) (hc : numDigits c.natAbs ≤ maxStrDigits)
    (hs : st.length ≤ maxStrDigits) (hP : 4300 ≤ p0 + 2) :
    (pyDexp c e p0).run st = .error (.valueError limitToStrMsg) st := by
  have H := (dexpExact_proven c e p0 st).2.2 hc (by unfold dexpQ; omega)
  have hq : p0 + 2 ≤ dexpQ c e p0 := by unfold dexpQ; omega
  have hg := (getdigitsExact_proven st (dexpQ c e p0)).2.2.2.2.1 (by omega)
    (by unfold maxStrDigits at hs; omega)
  exact H.1 _ _ hg

theorem dlog_big (c e p0 : Int) (st : List Char) (hP : 4300 ≤ p0 + 2) :
    ∃ err s, (pyDlog c e p0).run st = .error err s := by
  have H := dlogExact_proven c e p0 st
  by_cases hc : maxStrDigits < numDigits c.natAbs
  · exact ⟨_, _, H.1 hc⟩
  have hc' := Nat.le_of_not_lt hc
  by_cases h0 : c ≤ 0
  · exact ⟨_, _, H.2.1 hc' (by omega) h0⟩
  · exact ⟨_, _, H.2.2.1 hc' (by omega) (by omega) hP⟩

theorem dlog10_big (c e p0 : Int) (st : List Char) (hP : 4300 ≤ p0 + 2) :
    ∃ err s, (pyDlog10 c e p0).run st = .error err s := by
  have H := dlog10Exact_proven c e p0 st
  by_cases hc : maxStrDigits < numDigits c.natAbs
  · exact ⟨_, _, H.1 hc⟩
  have hc' := Nat.le_of_not_lt hc
  by_cases h0 : c ≤ 0
  · exact ⟨_, _, H.2.2.1 hc' (by omega) h0⟩
  · exact ⟨_, _, H.2.2.2.1 hc' (by omega) (by omega) hP⟩

theorem expRun_fuel (cc e : Int) (p : Nat) (n : Nat) (extra : Int) (st : List Char) (R : LoopRes)
    (hr : ExpRun cc e p n extra st R) : n ≤ loopFuel ((p : Int) + extra) := by
  unfold loopFuel
  induction hr with
  | raise => omega
  | strBig => omega
  | short => omega
  | brk => omega
  | cont n extra st s coeff ex R h _ _ _ _ ih =>
    have hsm : (p : Int) + extra + 2 < 4300 := by
      refine Int.not_le.mp fun hc => ?_
      obtain ⟨err, s', h'⟩ := dexp_big cc e (p + extra) st (by omega)
      rw [h'] at h; cases h
    omega

theorem expRun_exists (cc e : Int) (p : Nat) :
    ∀ (k : Nat) (extra : Int) (st : List Char), 4300 ≤ (p : Int) + extra + 2 + 3 * k →
      ∃ n R, ExpRun cc e p n extra st R := by
  intro k
  induction k with
  | zero =>
    intro extra st hk
    obtain ⟨err, s, h⟩ := dexp_big cc e (p + extra) st (by omega)
    exact ⟨1, _, .raise extra st s err h⟩
  | succ k ih =>
    intro extra st hk
    cases h : (pyDexp cc e ((p : Int) + extra)).run st with
    | error err s => exact ⟨1, _, .raise extra st s err h⟩
    | ok v s =>
      obtain ⟨coeff, ex⟩ := v
      by_cases hb : maxStrDigits < numDigits coeff.natAbs
      · exact ⟨1, _, .strBig extra st s coeff ex h hb⟩
      have hb' := Nat.le_of_not_lt hb
      by_cases hl : lenC coeff < (p : Int) + 1
      · exact ⟨1, _, .short extra st s coeff ex h hb' hl⟩
      by_cases ht : coeff % (5 * 10 ^ (lenC coeff - p - 1).toNat) = 0
      · obtain ⟨n, R, hr⟩ := ih (extra + 3) s (by push_cast at hk; omega)
        exact ⟨n + 1, R, .cont n extra st s coeff ex R h hb' (by omega) ht hr⟩
      · exact ⟨1, _, .brk extra st s coeff ex h hb' (by omega) ht⟩

theorem logRun_fuel (f : Int → Int → Int → MS Int) (cc e : Int) (p : Nat)
    (hf : ∀ pl st, 4300 ≤ pl + 2 → ∃ err s, (f cc e pl).run st = .error err s)
    (n : Nat) (places : Int) (st : List Char) (R : LoopRes)
    (hr : LogRun f cc e p n places st R) : n ≤ loopFuel places := by
  unfold loopFuel
  induction hr with
  | raise => omega
  | strBig => omega
  | short => omega
  | brk => omega
  | cont n places st s coeff R h _ _ _ _ ih =>
    have hsm : places + 2 < 4300 := by
      refine Int.not_le.mp fun hc => ?_
      obtain ⟨err, s', h'⟩ := hf places st hc
      rw [h'] at h; cases h
    omega

theorem logRun_exists (f : Int → Int → Int → MS Int) (cc e : Int) (p : Nat)
    (hf : ∀ pl st, 4300 ≤ pl + 2 → ∃ err s, (f cc e pl).run st = .error err s) :
    ∀ (k : Nat) (places : Int) (st : List Char), 4300 ≤ places + 2 + 3 * k →
      ∃ n R, LogRun f cc e p n places st R := by
  intro k
  induction k with
  | zero =>
    intro places st hk
    obtain ⟨err, s, h⟩ := hf places st (by omega)
    exact ⟨1, _, .raise places st s err h⟩
  | succ k ih =>
    intro places st hk
    cases h : (f cc e places).run st with
    | error err s => exact ⟨1, _, .raise places st s err h⟩
    | ok coeff s =>
      by_cases hb : maxStrDigits < numDigits coeff.natAbs
      · exact ⟨1, _, .strBig places st s coeff h hb⟩
      have hb' := Nat.le_of_not_lt hb
      by_cases hl : numDigits coeff.natAbs < p + 1
      · exact ⟨1, _, .short places st s coeff h hb' hl⟩
      by_cases ht : coeff % (5 * 10 ^ (numDigits coeff.natAbs - p - 1)) = 0
      · obtain ⟨n, R, hr⟩ := ih (places + 3) s (by push_cast at hk; omega)
        exact ⟨n + 1, R, .cont n places st s coeff R h hb' (by omega) ht hr⟩
      · exact ⟨1, _, .brk places st s coeff h hb' (by omega) ht⟩

/-- A long `ln`/`log10` run ends in the int/str-limit `ValueError`: the pass whose
`places + 2 >= 4300` raises it for every positive coefficient within the limit, whatever the
cache (`_ilog`'s `len(str(M))`, before the cache is read). -/
theorem logRun_limit (f : Int → Int → Int → MS Int) (hf : f = pyDlog ∨ f = pyDlog10)
    (co : Nat) (e : Int) (p : Nat) (places : Int) (st : List Char) (h0 : co ≠ 0)
    (hc : numDigits co ≤ maxStrDigits) (hP : 4300 ≤ places + 2) :
    LogRun f co e p 1 places st (.error (.valueError limitToStrMsg) st) := by
  refine .raise places st st _ ?_
  have hc' : numDigits (co : Int).natAbs ≤ maxStrDigits := by simpa using hc
  rcases hf with rfl | rfl
  · exact (dlogExact_proven co e places st).2.2.1 hc' (by omega) (by omega) hP
  · exact (dlog10Exact_proven co e places st).2.2.2.1 hc' (by omega) (by omega) hP

/-- A long `exp` run ends in the int/str-limit `ValueError` (cache of at most 4300 characters). -/
theorem dlog_big' (co : Nat) (ex : Int) :
    ∀ pl st, 4300 ≤ pl + 2 → ∃ err s, (pyDlog co ex pl).run st = .error err s :=
  fun pl st h => dlog_big co ex pl st h

theorem dlog10_big' (co : Nat) (ex : Int) :
    ∀ pl st, 4300 ≤ pl + 2 → ∃ err s, (pyDlog10 co ex pl).run st = .error err s :=
  fun pl st h => dlog10_big co ex pl st h

theorem expRun_limit (cc e : Int) (p : Nat) (extra : Int) (st : List Char)
    (hc : numDigits cc.natAbs ≤ maxStrDigits) (hs : st.length ≤ maxStrDigits)
    (hP : 4300 ≤ (p : Int) + extra + 2) :
    ExpRun cc e p 1 extra st (.error (.valueError limitToStrMsg) st) :=
  .raise extra st st _ (dexp_limit cc e _ st hc hs hP)

/-! ## `exp` -/

/-- `Decimal.exp` and `Context.exp` (_pydecimal.py:3101-3174, :4522-4544) for every operand and
every context (`prec ≥ 1`, `Emin ≤ 0 ≤ Emax`, the `Context` invariants):

* a NaN: the quiet NaN, InvalidOperation first for a signaling one; `-Infinity` gives `0`, a zero
  of any sign and exponent gives `1`, `+Infinity` itself, all without flags;
* `x > 0` with adjusted exponent above `len(str((Emax+1)*3))`: Overflow, Inexact, Rounded and
  `+Infinity` in every rounding mode;
* `x < 0` with adjusted exponent above `len(str((-Etiny+1)*3))`: `10**(Etiny-1)`, below every
  subnormal, rounded by `fixSpec` with ROUND_HALF_EVEN (to `0E(Etiny)`, Underflow, Subnormal,
  Inexact, Rounded, Clamped);
* `0 < x < 10**-prec` (adjusted exponent `< -prec`): `1 + 10**-prec`, one digit more than the
  precision, rounded with ROUND_HALF_EVEN (to `1`, Inexact, Rounded), whatever the rounding mode;
* `-10**(-prec-1) < x < 0`: `1 - 10**(-prec-1)` (`prec+1` nines) rounded the same way; with
  `Emin = 0` that rounding also flags Underflow and Subnormal, which `_decimal` does not
  (`ExpTinyTwins` is refuted);
* otherwise a coefficient over the int/str limit raises `_WorkRep`'s `ValueError`; any other
  operand runs the loop of `ExpRun` (`_dexp(c, e, p+extra)` from `extra = 3` in steps of 3, the
  exit test `coeff % (5*10**(len(str(coeff))-p-1))`, `c` signed as the operand), and the result
  is its exception, or `_dec_from_triple(0, str(coeff), exp)` rounded by `_fix` on a copy of the
  context with ROUND_HALF_EVEN (the copy shares the flags and traps; the caller's rounding is
  never changed), with the cache the loop left. A run exists for every such operand, of any
  length (no pass bound is assumed): the loop ends at the latest at the pass whose
  `p + extra + 2 >= 4300`, which raises (`dexp_big`), with a cache of at most 4300 characters the
  int/str-limit `ValueError` (`expRun_limit`); e.g. `Context(prec=10).exp(x)` for `x` = ln 2
  rounded up to 1000 digits runs 331 passes and returns `2.000000000` (smoke-tested on 3.15.2).

The `Context.Emax`/`Etiny` values are assumed within the int/str limit (`(Emax+1)*3` has at most
4300 digits). Correct rounding of the main path is not proven.
`Context.exp(a)` is `a.exp(context=self)` for a Decimal, converts an int with `Decimal(a)`, and
refuses a tuple or any other object with the formatted `TypeError`. -/
def ExpExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal) (st : List Char), 1 ≤ c.prec → c.emin ≤ 0 → 0 ≤ c.emax →
    (∀ neg p, dcRun (expD c (.nan neg true p)) fl st =
      ofPy (afterSig c .invalidOperation fl (.nan neg false (p % 10 ^ nanDigits c))) st) ∧
    (∀ neg p, dcRun (expD c (.nan neg false p)) fl st = .ok (.nan neg false (p % 10 ^ nanDigits c), fl) st) ∧
    dcRun (expD c (.inf true)) fl st = .ok (.fin false 0 0, fl) st ∧
    (∀ neg ex, dcRun (expD c (.fin neg 0 ex)) fl st = .ok (.fin false 1 0, fl) st) ∧
    dcRun (expD c (.inf false)) fl st = .ok (.inf false, fl) st ∧
    (∀ co ex, co ≠ 0 → numDigits ((c.emax + 1) * 3).natAbs ≤ maxStrDigits →
      adjustedD co ex > lenC ((c.emax + 1) * 3) →
      dcRun (expD c (.fin false co ex)) fl st =
        ofPy (sigRun c [.overflow, .inexact, .rounded] fl (.inf false)) st) ∧
    (∀ co ex, co ≠ 0 → numDigits ((-c.etiny + 1) * 3).natAbs ≤ maxStrDigits →
      adjustedD co ex > lenC ((-c.etiny + 1) * 3) →
      dcRun (expD c (.fin true co ex)) fl st = ofPy (fixSpec c.halfEven false 1 (c.etiny - 1) fl) st) ∧
    (∀ co ex, co ≠ 0 → numDigits ((c.emax + 1) * 3).natAbs ≤ maxStrDigits →
      adjustedD co ex < -(c.prec : Int) →
      dcRun (expD c (.fin false co ex)) fl st =
        ofPy (fixSpec c.halfEven false (10 ^ c.prec + 1) (-(c.prec : Int)) fl) st) ∧
    (∀ co ex, co ≠ 0 → numDigits ((-c.etiny + 1) * 3).natAbs ≤ maxStrDigits →
      adjustedD co ex < -(c.prec : Int) - 1 →
      dcRun (expD c (.fin true co ex)) fl st =
        ofPy (fixSpec c.halfEven false (10 ^ (c.prec + 1) - 1) (-(c.prec : Int) - 1) fl) st) ∧
    (∀ neg co ex, co ≠ 0 → numDigits ((c.emax + 1) * 3).natAbs ≤ maxStrDigits →
      numDigits ((-c.etiny + 1) * 3).natAbs ≤ maxStrDigits →
      (neg = false → adjustedD co ex ≤ lenC ((c.emax + 1) * 3) ∧ -(c.prec : Int) ≤ adjustedD co ex) →
      (neg = true → adjustedD co ex ≤ lenC ((-c.etiny + 1) * 3) ∧ -(c.prec : Int) - 1 ≤ adjustedD co ex) →
      (maxStrDigits < numDigits co →
        dcRun (expD c (.fin neg co ex)) fl st = .error (.valueError (limitToIntMsg (numDigits co))) st) ∧
      (numDigits co ≤ maxStrDigits →
        (∃ n R, ExpRun (if neg then -(co : Int) else co) ex c.prec n 3 st R) ∧
        (∀ extra : Int, st.length ≤ maxStrDigits → 4300 ≤ (c.prec : Int) + extra + 2 →
          ExpRun (if neg then -(co : Int) else co) ex c.prec 1 extra st (.error (.valueError limitToStrMsg) st)) ∧
        ∀ (n : Nat) (R : LoopRes),
        ExpRun (if neg then -(co : Int) else co) ex c.prec n 3 st R →
        dcRun (expD c (.fin neg co ex)) fl st =
          match R with
          | .error e s => .error e s
          | .ok (coeff, exp) s => ofPy ((fix { c with rounding := .halfEven } (.fin false coeff.toNat exp)).run fl) s)) ∧
    (∀ d : Dec, dcRun (contextExp c (.dec d)) fl st = dcRun (expD c d) fl st) ∧
    (∀ n : Int, dcRun (contextExp c (.int n)) fl st =
      if maxStrDigits < numDigits n.natAbs then .error (.valueError limitToStrMsg) st
      else dcRun (expD c (.fin (n < 0) n.natAbs 0)) fl st) ∧
    (∀ t : List StrErr, dcRun (contextExp c (.tuple t)) fl st = .error (unableExc (.tuple t)) st) ∧
    (∀ s : StrErr, dcRun (contextExp c (.other s)) fl st = .error (unableExc (.other s)) st)

/-- The unfolding set for `DC` computations. -/
macro "dcsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [dcRun, liftDM, liftMS, liftMSc, liftPy, ofPy, StateT.run, EStateM.run, bind,
      StateT.bind, EStateM.bind, pure, StateT.pure, EStateM.pure, Except.bind, Except.pure, Except.map,
      Functor.map, StateT.map, EStateM.map, raiseSig, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, throw, throwThe, MonadExceptOf.throw, StateT.lift, afterSig, addFlag, $xs,*])

theorem lenC_pos' (n : Int) : 0 < lenC n := by
  have := numDigits_pos n.natAbs; unfold lenC; split <;> omega

set_option maxRecDepth 100000 in
theorem expExact_proven : ExpExact := by
  intro c fl st hp hemin hemax
  have hpe : 1 ≤ c.halfEven.prec := hp
  refine ⟨fun neg p => ?_, fun neg p => ?_, ?_, fun neg ex => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : Signal.invalidOperation ∈ c.traps <;> dcsimp [expD, checkNans, fixNan_spec, h]
  · dcsimp [expD, checkNans, fixNan_spec]
  · dcsimp [expD, checkNans, isinfinity, zeroD]
  · dcsimp [expD, checkNans, isinfinity, decBool, isZero, oneD]
  · dcsimp [expD, checkNans, isinfinity, decBool, isZero]
  · intro co ex hc hl hadj
    dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl]
    rw [if_pos hadj]
    change dcRun (liftDM (fix c.halfEven (.fin false 1 (c.emax + 1)))) fl st = _
    rw [dcRun_liftDM, fixExact_fin _ _ _ _ _ hpe (by decide)]
    unfold fixSpec
    rw [if_pos (by simp [Ctx.halfEven, show numDigits 1 = 1 from rfl]; omega), sigRun_halfEven]
    rfl
  · intro co ex hc hl hadj
    dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl]
    rw [if_pos hadj]
    change dcRun (liftDM (fix c.halfEven (.fin false 1 (c.etiny - 1)))) fl st = _
    rw [dcRun_liftDM, fixExact_fin _ _ _ _ _ hpe (by decide)]
    rfl
  · intro co ex hc hl hadj
    dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl]
    have h0 := lenC_pos' ((c.emax + 1) * 3)
    rw [if_neg (by omega : ¬ (lenC ((c.emax + 1) * 3) < adjustedD co ex)), if_pos hadj]
    change dcRun (liftDM (fix c.halfEven (.fin false (10 ^ c.prec + 1) (-(c.prec : Int))))) fl st = _
    rw [dcRun_liftDM, fixExact_fin _ _ _ _ _ hpe (Nat.succ_ne_zero _)]
    rfl
  · intro co ex hc hl hadj
    dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl]
    have h0 := lenC_pos' ((-c.etiny + 1) * 3)
    rw [if_neg (by omega : ¬ (lenC ((-c.etiny + 1) * 3) < adjustedD co ex)), if_pos hadj]
    change dcRun (liftDM (fix c.halfEven (.fin false (10 ^ (c.prec + 1) - 1) (-(c.prec : Int) - 1)))) fl st = _
    rw [dcRun_liftDM, fixExact_fin _ _ _ _ _ hpe (by have := Nat.one_lt_pow (n := c.prec + 1) (by omega) (show 1 < 10 by decide); omega)]
    rfl
  · intro neg co ex hc hl1 hl2 h1 h2
    cases neg
    · obtain ⟨a1, a2⟩ := h1 rfl
      refine ⟨fun hd => ?_, fun hd => ⟨expRun_exists _ _ _ 4300 3 st (by omega),
        fun extra hs hP => expRun_limit _ _ _ extra st (by simpa using hd) hs hP, fun n R hr => ?_⟩⟩
      · dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl1]
        rw [if_neg (by omega), if_neg (by omega)]
        dcsimp [workRep, intLimit, hd]
      · dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl1]
        rw [if_neg (by omega), if_neg (by omega)]
        dcsimp [workRep, intLimit, Nat.not_lt.2 hd]
        have hok := expRun_ok _ _ _ _ _ _ _ hr
        have hL := expRun_loop _ _ _ _ _ _ _ hr _ (expRun_fuel _ _ _ _ _ _ _ hr)
        simp only [EStateM.run, Bool.false_eq_true, ↓reduceIte] at hL hok
        subst hL
        cases h : expLoop (↑co) ex c.prec (loopFuel ((c.prec : Int) + 3)) 3 st with
        | ok v s =>
          obtain ⟨coeff, exp⟩ := v
          have hs := hok coeff exp s h
          dcsimp [h, strLimit, Nat.not_lt.2 hs, Ctx.halfEven]
          generalize (fix { c with rounding := .halfEven } (Dec.fin false coeff.toNat exp)) fl = R
          cases R <;> rfl
        | error e s => dcsimp [h]
    · obtain ⟨a1, a2⟩ := h2 rfl
      refine ⟨fun hd => ?_, fun hd => ⟨expRun_exists _ _ _ 4300 3 st (by omega),
        fun extra hs hP => expRun_limit _ _ _ extra st (by simpa using hd) hs hP, fun n R hr => ?_⟩⟩
      · dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl2]
        rw [if_neg (by omega), if_neg (by omega)]
        dcsimp [workRep, intLimit, hd]
      · dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl2]
        rw [if_neg (by omega), if_neg (by omega)]
        dcsimp [workRep, intLimit, Nat.not_lt.2 hd]
        have hok := expRun_ok _ _ _ _ _ _ _ hr
        have hL := expRun_loop _ _ _ _ _ _ _ hr _ (expRun_fuel _ _ _ _ _ _ _ hr)
        simp only [EStateM.run, ↓reduceIte] at hL hok
        subst hL
        cases h : expLoop (-↑co) ex c.prec (loopFuel ((c.prec : Int) + 3)) 3 st with
        | ok v s =>
          obtain ⟨coeff, exp⟩ := v
          have hs := hok coeff exp s h
          dcsimp [h, strLimit, Nat.not_lt.2 hs, Ctx.halfEven]
          generalize (fix { c with rounding := .halfEven } (Dec.fin false coeff.toNat exp)) fl = R
          cases R <;> rfl
        | error e s => dcsimp [h]
  · intro d
    dcsimp [contextExp, ctxUnC, convertRaise, convertOther]
  · intro n
    by_cases hn : maxStrDigits < numDigits n.natAbs
    · dcsimp [contextExp, ctxUnC, convertRaise, convertOther, pyFromInt, strLimit, hn]
    · simp only [contextExp, ctxUnC, dcRun, hn, if_false]
      dcsimp [convertRaise, convertOther, pyFromInt, strLimit, hn]
  · intro t
    dcsimp [contextExp, ctxUnC, convertRaise, convertOther]
  · intro s
    dcsimp [contextExp, ctxUnC, convertRaise, convertOther]

/-- `exp` of a tiny negative operand agrees with `_decimal`, whose `_mpd_qexp_check_one`
(Modules/_decimal/libmpdec/mpdecimal.c:4297-4313) returns `1` with Inexact and Rounded only: for
every context and every `-10**(-prec-1) < x < 0` (adjusted exponent below `-prec-1`), with no traps,
_pydecimal's result is `1` at full precision with exactly Inexact and Rounded. Refuted: with
`Emin = 0` _pydecimal rounds `0.9...9`, whose adjusted exponent `-1` is below `Emin`, and flags
Subnormal and Underflow as well (as both twins do for `Context.divide(99, 100)` there). -/
def ExpTinyTwins : Prop :=
  ∀ (c : Ctx) (co : Nat) (ex : Int), 1 ≤ c.prec → c.emin ≤ 0 → 0 ≤ c.emax → co ≠ 0 → c.traps = [] →
    adjustedD co ex < -(c.prec : Int) - 1 →
    dcRun (expD c (.fin true co ex)) [] log10Init =
      .ok (.fin false (10 ^ (c.prec - 1)) (1 - c.prec), [.inexact, .rounded]) log10Init

theorem expTinyTwins_refuted : ¬ ExpTinyTwins := by
  intro h
  have := h { prec := 1, emin := 0, emax := 0, traps := [] } 1 (-5) (by decide) (by decide) (by decide)
    (by decide) rfl (by decide)
  let c : Ctx := { prec := 1, emin := 0, emax := 0, traps := [] }
  have e1 := (expExact_proven c [] log10Init (by decide) (by decide) (by decide)).2.2.2.2.2.2.2.2.1 1 (-5)
    (by decide) (by decide) (by decide)
  have e2 : fixSpec c.halfEven false (10 ^ (c.prec + 1) - 1) (-(c.prec : Int) - 1) [] =
      .ok (.fin false 1 0, [.underflow, .subnormal, .inexact, .rounded]) := by decide
  rw [e1, e2] at this
  simp [ofPy] at this

/-! ## `ln`, `log10` -/

/-- `context._raise_error(InvalidOperation, msg)` and its `NaN`: the trap raises
`InvalidOperation(msg)`, else the flag is set and the result is `NaN`. -/
def invalidOut (c : Ctx) (msg : String) (fl : List Signal) : Py (Dec × List Signal) :=
  if Signal.invalidOperation ∈ c.traps then .error (.named "InvalidOperation" msg)
  else .ok (.nan false false 0, addFlag .invalidOperation fl)

/-- The end of `ln`/`log10` after their loop: `_dec_from_triple(int(coeff<0), str(abs(coeff)),
-places)`, rounded by `_fix` on a copy of the context with ROUND_HALF_EVEN (the copy shares the
flags and traps; the caller's rounding is never changed), or the loop's exception. -/
def logEnd (c : Ctx) (fl : List Signal) : LoopRes → EStateM.Result PyExc (List Char) (Dec × List Signal)
  | .error e s => .error e s
  | .ok (coeff, places) s =>
    ofPy ((fix { c with rounding := .halfEven } (.fin (coeff < 0) coeff.natAbs (-places))).run fl) s

/-- `Decimal.ln` and `Context.ln` (_pydecimal.py:3257-3305, :4745-4765) for every operand and
context: a NaN gives the quiet NaN (InvalidOperation first for a signaling one); a zero of either
sign gives `-Infinity` and `+Infinity` gives `+Infinity`, without flags; any value equal to 1
(`10**k` at exponent `-k`) gives the exact `0` with no flags; any other negative value, `-Infinity`
included, is `_raise_error(InvalidOperation, 'ln of a negative value')`; any other positive value
with a coefficient over the int/str limit raises `_WorkRep`'s `ValueError`; every other positive
value computes `_ln_exp_bound()` (its exception propagates) and runs the loop of `LogRun` with
`_dlog` from `places = prec - bound + 2` in steps of 3, ending with `logEnd`. A
run exists for every such operand, of any length: the pass whose `places + 2 >= 4300` raises
`_ilog`'s int/str-limit `ValueError` (`logRun_limit`). Correct rounding is not proven. `Context.ln(a)` is
`a.ln(context=self)` for a Decimal, converts an int, and raises the formatted `TypeError` for
anything else. -/
def LnExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal) (st : List Char),
    (∀ neg p, dcRun (lnD c (.nan neg true p)) fl st =
      ofPy (afterSig c .invalidOperation fl (.nan neg false (p % 10 ^ nanDigits c))) st) ∧
    (∀ neg p, dcRun (lnD c (.nan neg false p)) fl st = .ok (.nan neg false (p % 10 ^ nanDigits c), fl) st) ∧
    (∀ neg ex, dcRun (lnD c (.fin neg 0 ex)) fl st = .ok (.inf true, fl) st) ∧
    dcRun (lnD c (.inf false)) fl st = .ok (.inf false, fl) st ∧
    (∀ k : Nat, dcRun (lnD c (.fin false (10 ^ k) (-(k : Int)))) fl st = .ok (.fin false 0 0, fl) st) ∧
    dcRun (lnD c (.inf true)) fl st = ofPy (invalidOut c "ln of a negative value" fl) st ∧
    (∀ co ex, co ≠ 0 → dcRun (lnD c (.fin true co ex)) fl st =
      ofPy (invalidOut c "ln of a negative value" fl) st) ∧
    (∀ co ex, co ≠ 0 → maxStrDigits < numDigits co → cmpVal (.fin false co ex) oneD ≠ .eq →
      dcRun (lnD c (.fin false co ex)) fl st = .error (.valueError (limitToIntMsg (numDigits co))) st) ∧
    (∀ co ex, co ≠ 0 → numDigits co ≤ maxStrDigits → cmpVal (.fin false co ex) oneD ≠ .eq →
      match lnExpBound (.fin false co ex) with
      | .error e => dcRun (lnD c (.fin false co ex)) fl st = .error e st
      | .ok b => (∃ n R, LogRun pyDlog co ex c.prec n ((c.prec : Int) - b + 2) st R) ∧
          (∀ places : Int, 4300 ≤ places + 2 →
            LogRun pyDlog co ex c.prec 1 places st (.error (.valueError limitToStrMsg) st)) ∧
          ∀ (n : Nat) (R : LoopRes),
          LogRun pyDlog co ex c.prec n ((c.prec : Int) - b + 2) st R →
          dcRun (lnD c (.fin false co ex)) fl st = logEnd c fl R) ∧
    (∀ d : Dec, dcRun (contextLn c (.dec d)) fl st = dcRun (lnD c d) fl st) ∧
    (∀ n : Int, dcRun (contextLn c (.int n)) fl st =
      if maxStrDigits < numDigits n.natAbs then .error (.valueError limitToStrMsg) st
      else dcRun (lnD c (.fin (n < 0) n.natAbs 0)) fl st) ∧
    (∀ t : List StrErr, dcRun (contextLn c (.tuple t)) fl st = .error (unableExc (.tuple t)) st) ∧
    (∀ s : StrErr, dcRun (contextLn c (.other s)) fl st = .error (unableExc (.other s)) st)

theorem cmpVal_one_pow (k : Nat) : cmpVal (.fin false (10 ^ k) (-(k : Int))) oneD = .eq := by
  have hd : numDigits (10 ^ k) = k + 1 := nd_tenPow k
  have h0 : (10 : Nat) ^ k ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by decide))
  unfold cmpVal oneD
  simp only [h0, ↓reduceIte, show (1 : Nat) ≠ 0 by decide, hd, show numDigits 1 = 1 from rfl]
  have e1 : (-(k : Int) - 0).toNat = 0 := by omega
  have e2 : ((0 : Int) - -(k : Int)).toNat = k := by omega
  have e3 : -(k : Int) + ((k + 1 : Nat) : Int) - 1 = 0 + ((1 : Nat) : Int) - 1 := by omega
  rw [e1, e2]
  simp
  intro h; exfalso; omega

/-- The step shared by the `ln` and `log10` main paths: the model's loop at full fuel is the run. -/
theorem logEnd_run (f : Int → Int → Int → MS Int) (c : Ctx) (fl : List Signal) (st : List Char)
    (co : Nat) (ex pl0 : Int) (n : Nat) (R : LoopRes)
    (hf : ∀ pl st, 4300 ≤ pl + 2 → ∃ err s, (f co ex pl).run st = .error err s)
    (hr : LogRun f co ex c.prec n pl0 st R) :
    dcRun (do
      let (coeff, places) ← liftMSc (logLoopP f co ex c.prec (loopFuel pl0) pl0)
      liftDM (liftPy (strLimit coeff.natAbs))
      liftDM (fix c.halfEven (.fin (decide (coeff < 0)) coeff.natAbs (-places)))) fl st = logEnd c fl R := by
  have hok := logRun_ok _ _ _ _ _ _ _ _ hr
  have hL := logRun_loop _ _ _ _ _ _ _ _ hr _ (logRun_fuel _ _ _ _ hf _ _ _ _ hr)
  simp only [EStateM.run] at hL
  subst hL
  cases h : logLoopP f (↑co) ex c.prec (loopFuel pl0) pl0 st with
  | ok v s =>
    obtain ⟨coeff, pl⟩ := v
    have hs := hok coeff pl s h
    dcsimp [h, strLimit, Nat.not_lt.2 hs, logEnd, Ctx.halfEven]
    generalize (fix { c with rounding := .halfEven } (Dec.fin (decide (coeff < 0)) coeff.natAbs (-pl))) fl = R
    cases R <;> rfl
  | error e s => dcsimp [h, logEnd]

theorem lnExact_proven : LnExact := by
  intro c fl st
  refine ⟨fun neg p => ?_, fun neg p => ?_, fun neg ex => ?_, ?_, fun k => ?_, ?_, fun co ex hc => ?_,
    fun co ex hc hd h1 => ?_, fun co ex hc hd h1 => ?_, fun d => ?_, fun n => ?_, fun t => ?_, fun s => ?_⟩
  · by_cases h : Signal.invalidOperation ∈ c.traps <;> dcsimp [lnD, checkNans, fixNan_spec, h]
  · dcsimp [lnD, checkNans, fixNan_spec]
  · dcsimp [lnD, checkNans, decBool, isZero]
  · dcsimp [lnD, checkNans, decBool, isZero, isinfinity]
  · have h0 : (10 : Nat) ^ k ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by decide))
    dcsimp [lnD, checkNans, decBool, isZero, isinfinity, h0, cmpVal_one_pow, zeroD]
  · by_cases h : Signal.invalidOperation ∈ c.traps <;>
      dcsimp [lnD, checkNans, decBool, isZero, isinfinity, cmpVal, oneD, Dec.neg, invalidMsg,
        invalidOut, h]
  · have hne : cmpVal (.fin true co ex) oneD ≠ .eq := by
      simp [cmpVal, oneD, hc]
    by_cases h : Signal.invalidOperation ∈ c.traps <;>
      dcsimp [lnD, checkNans, decBool, isZero, isinfinity, hc, hne, Dec.neg, invalidMsg, invalidOut, h]
  · dcsimp [lnD, checkNans, decBool, isZero, isinfinity, hc, h1, Dec.neg, workRep, intLimit, hd]
  · cases hb : lnExpBound (.fin false co ex) with
    | error e =>
      dcsimp [lnD, checkNans, decBool, isZero, isinfinity, hc, h1, Dec.neg, workRep, intLimit,
        Nat.not_lt.2 hd, hb]
    | ok b =>
      refine ⟨logRun_exists _ _ _ _ (dlog_big' co ex) (4300 + (-((c.prec : Int) - b + 2)).toNat) _ st (by omega),
        fun places hP => logRun_limit _ (by simp) co ex c.prec places st hc hd hP, fun n R hr => ?_⟩
      rw [← logEnd_run pyDlog c fl st co ex _ n R (dlog_big' co ex) hr]
      dcsimp [lnD, checkNans, decBool, isZero, isinfinity, hc, h1, Dec.neg, workRep, intLimit,
        Nat.not_lt.2 hd, hb]
  · dcsimp [contextLn, ctxUnC, convertRaise, convertOther]
  · by_cases hn : maxStrDigits < numDigits n.natAbs
    · dcsimp [contextLn, ctxUnC, convertRaise, convertOther, pyFromInt, strLimit, hn]
    · simp only [contextLn, ctxUnC, dcRun, hn, if_false]
      dcsimp [convertRaise, convertOther, pyFromInt, strLimit, hn]
  · dcsimp [contextLn, ctxUnC, convertRaise, convertOther]
  · dcsimp [contextLn, ctxUnC, convertRaise, convertOther]

/-- `Decimal.log10` and `Context.log10` (_pydecimal.py:3337-3386, :4767-4793) for every operand and
context: NaNs, zeros and `+Infinity` as for `ln`; a negative value (`-Infinity` included) is
`_raise_error(InvalidOperation, 'log10 of a negative value')`; a coefficient `10**k` (the source's
string test, `isTenPow`, which accepts exactly the powers of ten: `tenPowDetect`) gives the exact
integer `exp + k` (`Decimal(int)`, then `_fix` with ROUND_HALF_EVEN, so it rounds only when the
integer has more than `prec` digits); any other coefficient over the int/str limit raises
`_WorkRep`'s `ValueError`; every other positive value computes `_log10_exp_bound()` and runs the
loop of `LogRun` with `_dlog10` from `places = prec - bound + 2` in steps of 3, ending with
`logEnd`. Correct rounding of the irrational case is not proven. `Context.log10(a)` is
`a.log10(context=self)` for a Decimal, converts an int, and raises the formatted `TypeError` for
anything else. -/
def Log10Exact : Prop :=
  ∀ (c : Ctx) (fl : List Signal) (st : List Char),
    (∀ neg p, dcRun (log10D c (.nan neg true p)) fl st =
      ofPy (afterSig c .invalidOperation fl (.nan neg false (p % 10 ^ nanDigits c))) st) ∧
    (∀ neg p, dcRun (log10D c (.nan neg false p)) fl st = .ok (.nan neg false (p % 10 ^ nanDigits c), fl) st) ∧
    (∀ neg ex, dcRun (log10D c (.fin neg 0 ex)) fl st = .ok (.inf true, fl) st) ∧
    dcRun (log10D c (.inf false)) fl st = .ok (.inf false, fl) st ∧
    dcRun (log10D c (.inf true)) fl st = ofPy (invalidOut c "log10 of a negative value" fl) st ∧
    (∀ co ex, co ≠ 0 → dcRun (log10D c (.fin true co ex)) fl st =
      ofPy (invalidOut c "log10 of a negative value" fl) st) ∧
    (∀ co (ex : Int), isTenPow co = true → co ≠ 0 →
      numDigits (ex + numDigits co - 1).natAbs ≤ maxStrDigits →
      dcRun (log10D c (.fin false co ex)) fl st =
        ofPy ((fix { c with rounding := .halfEven } (.fin (ex + numDigits co - 1 < 0) (ex + numDigits co - 1).natAbs 0)).run fl) st) ∧
    (∀ co ex, co ≠ 0 → isTenPow co = false → maxStrDigits < numDigits co →
      dcRun (log10D c (.fin false co ex)) fl st = .error (.valueError (limitToIntMsg (numDigits co))) st) ∧
    (∀ co ex, co ≠ 0 → isTenPow co = false → numDigits co ≤ maxStrDigits →
      match log10ExpBound (.fin false co ex) with
      | .error e => dcRun (log10D c (.fin false co ex)) fl st = .error e st
      | .ok b => (∃ n R, LogRun pyDlog10 co ex c.prec n ((c.prec : Int) - b + 2) st R) ∧
          (∀ places : Int, 4300 ≤ places + 2 →
            LogRun pyDlog10 co ex c.prec 1 places st (.error (.valueError limitToStrMsg) st)) ∧
          ∀ (n : Nat) (R : LoopRes),
          LogRun pyDlog10 co ex c.prec n ((c.prec : Int) - b + 2) st R →
          dcRun (log10D c (.fin false co ex)) fl st = logEnd c fl R) ∧
    (∀ d : Dec, dcRun (contextLog10 c (.dec d)) fl st = dcRun (log10D c d) fl st) ∧
    (∀ n : Int, dcRun (contextLog10 c (.int n)) fl st =
      if maxStrDigits < numDigits n.natAbs then .error (.valueError limitToStrMsg) st
      else dcRun (log10D c (.fin (n < 0) n.natAbs 0)) fl st) ∧
    (∀ t : List StrErr, dcRun (contextLog10 c (.tuple t)) fl st = .error (unableExc (.tuple t)) st) ∧
    (∀ s : StrErr, dcRun (contextLog10 c (.other s)) fl st = .error (unableExc (.other s)) st)

theorem log10Exact_proven : Log10Exact := by
  intro c fl st
  refine ⟨fun neg p => ?_, fun neg p => ?_, fun neg ex => ?_, ?_, ?_, fun co ex hc => ?_,
    fun co ex ht hc hn => ?_, fun co ex hc ht hd => ?_, fun co ex hc ht hd => ?_, fun d => ?_,
    fun n => ?_, fun t => ?_, fun s => ?_⟩
  · by_cases h : Signal.invalidOperation ∈ c.traps <;> dcsimp [log10D, checkNans, fixNan_spec, h]
  · dcsimp [log10D, checkNans, fixNan_spec]
  · dcsimp [log10D, checkNans, decBool, isZero]
  · dcsimp [log10D, checkNans, decBool, isZero, isinfinity]
  · by_cases h : Signal.invalidOperation ∈ c.traps <;>
      dcsimp [log10D, checkNans, decBool, isZero, isinfinity, Dec.neg, invalidMsg, invalidOut, h]
  · by_cases h : Signal.invalidOperation ∈ c.traps <;>
      dcsimp [log10D, checkNans, decBool, isZero, isinfinity, hc, Dec.neg, invalidMsg, invalidOut, h]
  · dcsimp [log10D, checkNans, decBool, isZero, isinfinity, hc, Dec.neg, ht, pyFromInt, strLimit,
      Nat.not_lt.2 hn, Ctx.halfEven]
    generalize (fix _ _) fl = R
    cases R <;> rfl
  · dcsimp [log10D, checkNans, decBool, isZero, isinfinity, hc, Dec.neg, ht, workRep, intLimit, hd]
  · cases hb : log10ExpBound (.fin false co ex) with
    | error e =>
      dcsimp [log10D, checkNans, decBool, isZero, isinfinity, hc, Dec.neg, ht, workRep, intLimit,
        Nat.not_lt.2 hd, hb]
    | ok b =>
      refine ⟨logRun_exists _ _ _ _ (dlog10_big' co ex) (4300 + (-((c.prec : Int) - b + 2)).toNat) _ st (by omega),
        fun places hP => logRun_limit _ (by simp) co ex c.prec places st hc hd hP, fun n R hr => ?_⟩
      rw [← logEnd_run pyDlog10 c fl st co ex _ n R (dlog10_big' co ex) hr]
      dcsimp [log10D, checkNans, decBool, isZero, isinfinity, hc, Dec.neg, ht, workRep, intLimit,
        Nat.not_lt.2 hd, hb]
  · dcsimp [contextLog10, ctxUnC, convertRaise, convertOther]
  · by_cases hn : maxStrDigits < numDigits n.natAbs
    · dcsimp [contextLog10, ctxUnC, convertRaise, convertOther, pyFromInt, strLimit, hn]
    · simp only [contextLog10, ctxUnC, dcRun, hn, if_false]
      dcsimp [convertRaise, convertOther, pyFromInt, strLimit, hn]
  · dcsimp [contextLog10, ctxUnC, convertRaise, convertOther]
  · dcsimp [contextLog10, ctxUnC, convertRaise, convertOther]

/-- The source's power-of-ten test (`isTenPow`, `_int[0] == '1' and _int[1:] == '0'*...`) accepts
`10**k` and rejects its neighbours, for `k < 40`. -/
theorem tenPowDetect : ((List.range 40).all fun k =>
    isTenPow (10 ^ k) && !isTenPow (10 ^ k + 1) && !isTenPow (2 * 10 ^ k) &&
      (k == 0 || !isTenPow (10 ^ k - 1))) = true := by decide

end PyLean.Decimal
