import PyLean.Decimal.ExactProps
import PyLean.Decimal.FixExact
import PyLean.Decimal.EngExact
import PyLean.Decimal.DelegateExact

/-!
`Decimal.from_float` for every argument (int, float, anything else), `Decimal.from_number`,
`Context.create_decimal_from_float` and `Context._apply` (Lib/_pydecimal.py:703-760,
:4192-4207, :4252-4253).

Scope: `cls` is `Decimal` (a subclass's `cls(result)` runs the subclass's constructor); `_apply`'s
argument, when a `Decimal`, is one whose class does not override `_fix`.
-/

namespace PyLean.Decimal

open PyLean PyLean.Binary64 PyLean.Binary64.F64

theorem two_dvd_gcd_false {n : Nat} {j : Nat} (hj : 0 < j) (hn : 2 ∣ n) (hg : Nat.gcd n (2 ^ j) = 1) : False := by
  have h2 : 2 ∣ 2 ^ j := ⟨2 ^ (j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩
  have := Nat.dvd_gcd hn h2
  rw [hg] at this
  omega

/-- The numerator and exponent `as_integer_ratio` gives for `M * 2**L` (a finite double's magnitude)
are small: `n * 5**j < 10**4300`. -/
theorem ratio_small (n : Int) (j M : Nat) (L : Int) (hM : M < 2 ^ 53) (hL1 : -1074 ≤ L) (hL2 : L ≤ 971)
    (hv : (n : Rat) / ((2 ^ j : Nat) : Rat) = (M : Rat) * pw L) (hg : Nat.gcd n.natAbs (2 ^ j) = 1) :
    0 ≤ n ∧ j ≤ 1074 ∧ n.toNat * 5 ^ j < 10 ^ 4300 := by
  have hD : ((2 ^ j : Nat) : Rat) ≠ 0 := by
    have := Nat.two_pow_pos j
    exact Rat.ne_of_gt (by exact_mod_cast this)
  have hn : (n : Rat) = (M : Rat) * pw L * ((2 ^ j : Nat) : Rat) := by
    rw [← hv, Rat.div_mul_cancel hD]
  by_cases hL : 0 ≤ L
  · have e : pw L = ((2 ^ L.toNat : Nat) : Rat) := by
      rw [← pw_natCast]; congr 1; omega
    rw [e] at hn
    have hn' : n = ((M * 2 ^ L.toNat * 2 ^ j : Nat) : Int) := by
      have : ((n : Int) : Rat) = (((M * 2 ^ L.toNat * 2 ^ j : Nat) : Int) : Rat) := by
        rw [hn]; push_cast; rfl
      exact Rat.intCast_inj.1 this
    have hj0 : j = 0 := by
      apply Classical.byContradiction; intro hj
      apply two_dvd_gcd_false (Nat.pos_of_ne_zero hj) _ hg
      rw [hn', Int.natAbs_natCast]
      exact Nat.dvd_mul_left_of_dvd ⟨2 ^ (j - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩ _
    subst hj0
    refine ⟨by omega, by omega, ?_⟩
    rw [hn', Int.toNat_natCast]
    have h1 : M * 2 ^ L.toNat * 2 ^ 0 < 2 ^ 53 * 2 ^ 971 := by
      rw [Nat.pow_zero, Nat.mul_one]
      exact Nat.mul_lt_mul_of_lt_of_le hM (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.two_pow_pos _)
    have h2 : (2 : Nat) ^ 53 * 2 ^ 971 < 10 ^ 4300 := by
      rw [← Nat.pow_add]
      exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (by decide) _) (Nat.pow_lt_pow_right (by decide) (by decide))
    simp only [Nat.pow_zero, Nat.mul_one] at h1 ⊢
    omega
  · have ht : L = -(((-L).toNat : Nat) : Int) := by omega
    generalize hT : (-L).toNat = t at ht
    have e : pw L = (((2 ^ t : Nat) : Rat))⁻¹ := by rw [ht, pw_neg, pw_natCast]
    rw [e] at hn
    have hT0 : ((2 ^ t : Nat) : Rat) ≠ 0 := by
      have := Nat.two_pow_pos t
      exact Rat.ne_of_gt (by exact_mod_cast this)
    have hn2 : (n : Rat) * ((2 ^ t : Nat) : Rat) = (M : Rat) * ((2 ^ j : Nat) : Rat) := by
      rw [hn]
      calc (M : Rat) * (((2 ^ t : Nat) : Rat))⁻¹ * ((2 ^ j : Nat) : Rat) * ((2 ^ t : Nat) : Rat)
          = (M : Rat) * ((2 ^ j : Nat) : Rat) * ((((2 ^ t : Nat) : Rat))⁻¹ * ((2 ^ t : Nat) : Rat)) := by grind
        _ = (M : Rat) * ((2 ^ j : Nat) : Rat) := by rw [Rat.inv_mul_cancel _ hT0, Rat.mul_one]
    have hn3 : n * ((2 ^ t : Nat) : Int) = ((M * 2 ^ j : Nat) : Int) := by
      have : (((n * ((2 ^ t : Nat) : Int)) : Int) : Rat) = (((M * 2 ^ j : Nat) : Int) : Rat) := by
        push_cast; push_cast at hn2; exact hn2
      exact Rat.intCast_inj.1 this
    have hnn : 0 ≤ n := by
      apply Classical.byContradiction; intro hneg
      have : n * ((2 ^ t : Nat) : Int) < 0 := Int.mul_neg_of_neg_of_pos (by omega) (by have := Nat.two_pow_pos t; omega)
      omega
    have hnat : n.toNat * 2 ^ t = M * 2 ^ j := by
      have : ((n.toNat * 2 ^ t : Nat) : Int) = ((M * 2 ^ j : Nat) : Int) := by
        rw [← hn3]; push_cast; rw [Int.toNat_of_nonneg hnn]
      exact_mod_cast this
    have hjt : j ≤ t := by
      apply Classical.byContradiction; intro hjt
      have hj : 0 < j := by omega
      apply two_dvd_gcd_false hj _ hg
      have e2 : n.natAbs = n.toNat := by omega
      rw [e2]
      have : n.toNat * 2 ^ t = (M * 2 ^ (j - t)) * 2 ^ t := by
        rw [hnat, Nat.mul_assoc, ← Nat.pow_add, show j - t + t = j by omega]
      have h3 := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos t) this
      rw [h3]
      exact Nat.dvd_mul_left_of_dvd ⟨2 ^ (j - t - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩ _
    have hle : n.toNat ≤ M := by
      have : n.toNat * 2 ^ t ≤ M * 2 ^ t := by
        rw [hnat]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hjt)
      exact Nat.le_of_mul_le_mul_right this (Nat.two_pow_pos t)
    refine ⟨hnn, by omega, ?_⟩
    have h1 : n.toNat * 5 ^ j < 2 ^ 53 * 5 ^ 1074 :=
      Nat.mul_lt_mul_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.pow_pos (by decide))
    have h2 : (2 : Nat) ^ 53 * 5 ^ 1074 < 10 ^ 4300 := by
      have a : (2 : Nat) ^ 53 * 5 ^ 1074 ≤ 10 ^ 53 * 10 ^ 1074 :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
      rw [← Nat.pow_add] at a
      exact Nat.lt_of_le_of_lt a (Nat.pow_lt_pow_right (by decide) (by decide))
    omega

/-! ## `from_float` for every argument -/

/-- `Decimal.from_float(f)`, _pydecimal.py:739-760, with `cls` = `Decimal`: an int (a bool too)
gives `sign = 0 if f >= 0 else 1` and `coeff = str(abs(f))` (the int/str limit) at exponent 0; a
float goes through `fromFloat` (:744-753); anything else raises
`TypeError('argument must be int or float.')`. -/
def fromFloatArg : NewArg → Py Dec
  | .int n => do strLimit n.natAbs; return .fin (decide (n < 0)) n.natAbs 0
  | .float f => fromFloat f
  | _ => .error (.typeError "argument must be int or float.")

theorem copysign_one_sign (f : F64) : (!(F64.eq (F64.copysign F64.one f) F64.one)) = f.sign := by
  cases hs : f.sign
  · have : F64.copysign F64.one f = F64.one := by simp [F64.copysign, hs]; decide
    rw [this]; decide
  · have : F64.copysign F64.one f = F64.one.neg := by simp [F64.copysign, hs]; decide
    rw [this]; decide

theorem abs_finite {f : F64} (hf : f.isFinite = true) : (F64.abs f).isFinite = true := by
  unfold F64.abs; split
  · rw [neg_isFinite]; exact hf
  · exact hf

theorem abs_toRat_mant {f : F64} (hf : f.isFinite = true) :
    (F64.abs f).toRat = (f.mant : Rat) * pw f.lsbExp := by
  unfold F64.abs
  cases hs : f.sign
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [toRat_of_finite hf, hs]; rfl
  · simp only [↓reduceIte]; rw [toRat_neg, toRat_of_finite hf, hs]; simp

theorem bitLen_two_pow (j : Nat) : bitLen (2 ^ j) = j + 1 := by
  unfold bitLen
  rw [if_neg (by have := Nat.two_pow_pos j; omega), Nat.log2_two_pow]

/-- The finite case of `from_float`: exact, with the sign of `f`, at the least exponent: `k = 0`
or the coefficient does not end in `0` (`k` is the least with `|f| * 10**k` an integer). -/
theorem fromFloat_finite (f : F64) (hf : f.isFinite = true) :
    ∃ co k : Nat, fromFloat f = .ok (.fin f.sign co (-(k : Int))) ∧
      (co : Rat) / ((10 ^ k : Nat) : Rat) = (F64.abs f).toRat ∧ (k = 0 ∨ co % 10 ≠ 0) := by
  have hy := abs_finite hf
  obtain ⟨n, d, hr, hd, hv, hg⟩ := (asIntegerRatioExact_proven (F64.abs f)).1 hy
  obtain ⟨j, rfl⟩ := ratio_den_pow2 hr
  have hcast : (((2 : Int) ^ j : Int) : Rat) = ((2 ^ j : Nat) : Rat) := by push_cast; rfl
  rw [hcast, abs_toRat_mant hf] at hv
  have hg' : Nat.gcd n.natAbs (2 ^ j) = 1 := by
    rw [Int.natAbs_pow] at hg; exact hg
  obtain ⟨hn0, _, hsmall⟩ := ratio_small n j f.mant f.lsbExp (mant_lt f) (lsbExp_ge f) (lsbExp_le f hf) hv hg'
  have hk : bitLen ((2 : Int) ^ j).toNat - 1 = j := by
    have : ((2 : Int) ^ j).toNat = 2 ^ j := by
      have h := Int.toNat_natCast (2 ^ j); push_cast at h; exact h
    rw [this, bitLen_two_pow]; omega
  have hlim : ¬ numDigits (n.toNat * 5 ^ j) > maxStrDigits := by
    have := (numDigits_le_iff (n := n.toNat * 5 ^ j) (k := 4300) (by decide)).2 hsmall
    unfold maxStrDigits; omega
  refine ⟨n.toNat * 5 ^ j, j, ?_, ?_, ?_⟩
  · simp only [fromFloat, isInf_false_of_finite hf, isNaN_false_of_finite hf, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, copysign_one_sign, hr, hk, strLimit, hlim, bind, Except.bind,
      pure, Except.pure]
  · rw [abs_toRat_mant hf, ← hv]
    have e1 : ((n.toNat : Nat) : Rat) = (n : Rat) := by
      rw [show (n : Rat) = ((n.toNat : Int) : Rat) by rw [Int.toNat_of_nonneg hn0]]; rfl
    have h5 : ((5 ^ j : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast Nat.pow_pos (by decide))
    have h10 : ((10 ^ j : Nat) : Rat) = ((2 ^ j : Nat) : Rat) * ((5 ^ j : Nat) : Rat) := by
      rw [← Rat.natCast_mul, ← Nat.mul_pow]
    have h2 : ((2 ^ j : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (by exact_mod_cast Nat.two_pow_pos j)
    rw [h10, Rat.natCast_mul, e1, Rat.div_def, Rat.div_def]
    have hinv : (((2 ^ j : Nat) : Rat) * ((5 ^ j : Nat) : Rat))⁻¹ =
        (((2 ^ j : Nat) : Rat))⁻¹ * (((5 ^ j : Nat) : Rat))⁻¹ := by
      apply Rat.inv_eq_of_mul_eq_one
      calc ((2 ^ j : Nat) : Rat) * ((5 ^ j : Nat) : Rat) * ((((2 ^ j : Nat) : Rat))⁻¹ * (((5 ^ j : Nat) : Rat))⁻¹)
          = (((2 ^ j : Nat) : Rat) * (((2 ^ j : Nat) : Rat))⁻¹) * (((5 ^ j : Nat) : Rat) * (((5 ^ j : Nat) : Rat))⁻¹) := by grind
        _ = 1 := by rw [Rat.mul_inv_cancel _ h2, Rat.mul_inv_cancel _ h5, Rat.mul_one]
    rw [hinv]
    calc (n : Rat) * ((5 ^ j : Nat) : Rat) * ((((2 ^ j : Nat) : Rat))⁻¹ * (((5 ^ j : Nat) : Rat))⁻¹)
        = (n : Rat) * (((2 ^ j : Nat) : Rat))⁻¹ * (((5 ^ j : Nat) : Rat) * (((5 ^ j : Nat) : Rat))⁻¹) := by grind
      _ = (n : Rat) * (((2 ^ j : Nat) : Rat))⁻¹ := by rw [Rat.mul_inv_cancel _ h5, Rat.mul_one]
  · rcases Nat.eq_zero_or_pos j with hj | hj
    · exact Or.inl hj
    · refine Or.inr (fun h10 => two_dvd_gcd_false hj ?_ hg')
      have hc : Nat.Coprime 2 (5 ^ j) := Nat.Coprime.pow_right j (by decide)
      have h2 : 2 ∣ n.toNat * 5 ^ j := by omega
      have := hc.dvd_of_dvd_mul_right h2
      have he : n.toNat = n.natAbs := by omega
      rw [he] at this; exact this

/-- `Decimal.from_float(f)` for every argument: a finite float exactly (`co / 10**k = |f|`, the sign
of `f`, so `-0.0` gives `Decimal('-0')`) at the least exponent the value allows (`k = 0` or `co` not
a multiple of 10, which with the value fixes `(co, k)` uniquely: 0.5 gives `5E-1`, 2.0 gives `2`,
0.0 gives `0`, 100.0 gives `100`); an infinity the signed infinity; a NaN (either sign)
`Decimal('NaN')`, positive (`repr` drops a NaN's sign); an int or bool `n` exactly as `±|n|E0`,
or the int/str-limit `ValueError` when `|n|` has more than 4300 digits; a str, Decimal, tuple or
any other object `TypeError('argument must be int or float.')`. -/
def FromFloatArgExact : Prop :=
  (∀ f : F64, f.isFinite = true → ∃ co k : Nat, fromFloatArg (.float f) = .ok (.fin f.sign co (-(k : Int))) ∧
      (co : Rat) / ((10 ^ k : Nat) : Rat) = (F64.abs f).toRat ∧ (k = 0 ∨ co % 10 ≠ 0)) ∧
  (∀ f : F64, f.isInf = true → fromFloatArg (.float f) = .ok (.inf f.sign)) ∧
  (∀ f : F64, f.isNaN = true → fromFloatArg (.float f) = .ok (.nan false false 0)) ∧
  (∀ n : Int, numDigits n.natAbs ≤ maxStrDigits → fromFloatArg (.int n) = .ok (.fin (decide (n < 0)) n.natAbs 0)) ∧
  (∀ n : Int, maxStrDigits < numDigits n.natAbs → fromFloatArg (.int n) = .error (.valueError limitToStrMsg)) ∧
  (∀ a : NewArg, (∀ n, a ≠ .int n) → (∀ f, a ≠ .float f) →
    fromFloatArg a = .error (.typeError "argument must be int or float."))

theorem fromFloatArgExact_proven : FromFloatArgExact := by
  refine ⟨fun f hf => fromFloat_finite f hf, fun f hi => ?_, fun f hn => ?_, fun n hn => ?_,
    fun n hn => ?_, fun a h1 h2 => ?_⟩
  · have hn : f.isNaN = false := by
      cases h : f.isNaN
      · rfl
      · rw [not_inf_of_nan h] at hi; cases hi
    cases hs : f.sign <;> simp [fromFloatArg, fromFloat, hi, hn, hs] <;> decide
  · simp [fromFloatArg, fromFloat, hn]; decide
  · simp [fromFloatArg, strLimit, Nat.not_lt.2 hn, bind, Except.bind, pure, Except.pure]
  · simp [fromFloatArg, strLimit, hn, bind, Except.bind]
  · cases a with
    | int n => exact absurd rfl (h1 n)
    | float f => exact absurd rfl (h2 f)
    | _ => rfl

/-! ## `from_number` -/

/-- `Decimal.from_number(number)` (_pydecimal.py:703-715, through `Decimal(number)`, :552-700),
`context` `None` so `c` is `getcontext()`: an int or bool `n` exactly as `±|n|E0`, or the int/str
limit `ValueError` when `|n|` has more than 4300 digits; a Decimal itself; a float signals
`FloatOperation` (raising it when trapped, else setting its flag) and then is `from_float`'s exact
value (`FromFloatArgExact`); a str, tuple or any other object raises `TypeError('Cannot convert %r
to Decimal')`, or what `repr()` of it raises. -/
def FromNumberExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal),
    (∀ n : Int, numDigits n.natAbs ≤ maxStrDigits →
      (fromNumber c (.int n)).run fl = .ok ((Dec.fin (decide (n < 0)) n.natAbs 0).toPyObj, fl)) ∧
    (∀ n : Int, maxStrDigits < numDigits n.natAbs →
      (fromNumber c (.int n)).run fl = .error (.valueError limitToStrMsg)) ∧
    (∀ d : Dec, (fromNumber c (.dec d)).run fl = .ok (d.toPyObj, fl)) ∧
    (∀ (f : F64) (d : Dec), fromFloatArg (.float f) = .ok d →
      (fromNumber c (.float f)).run fl = if Signal.floatOperation ∈ c.traps then
        .error (.named "FloatOperation" "~") else .ok (d.toPyObj, addFlag .floatOperation fl)) ∧
    (∀ s, (fromNumber c (.str s)).run fl = .error (.typeError "~Cannot convert to Decimal")) ∧
    (∀ n sg ds e, (fromNumber c (.tuple n sg ds e)).run fl = .error (.typeError "~Cannot convert to Decimal")) ∧
    (∀ r, (fromNumber c (.other r)).run fl = .error (pctExc r (.typeError "~Cannot convert to Decimal")))

theorem fromNumberExact_proven : FromNumberExact := by
  intro c fl
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun d => rfl, fun f d hd => ?_, fun s => rfl,
    fun n sg ds e => rfl, fun r => rfl⟩
  · simp [fromNumber, pyNew, liftPy, pyFromInt, strLimit, Nat.not_lt.2 hn, StateT.run, bind,
      Except.bind, pure, Except.pure, Functor.map, Except.map, StateT.bind, StateT.pure]
  · simp [fromNumber, pyNew, liftPy, pyFromInt, strLimit, hn, StateT.run, bind,
      Except.bind, Functor.map, Except.map, StateT.bind]
  · have hd' : fromFloat f = .ok d := hd
    have hfo : Signal.floatOperation.name = "FloatOperation" := rfl
    by_cases ht : Signal.floatOperation ∈ c.traps <;>
      simp [fromNumber, pyNew, raiseError, Cond.signal, handle, ht, hd', liftPy, addFlag, hfo, StateT.run,
        bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        pure, StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        Functor.map, Except.map]
    all_goals (by_cases hm : Signal.floatOperation ∈ fl <;> simp [hm])

/-! ## `create_decimal_from_float` -/

/-- `Context.create_decimal_from_float(f)`, _pydecimal.py:4192-4207: `Decimal.from_float(f)` then
`_fix(self)`. -/
def createDecimalFromFloat (c : Ctx) (a : NewArg) : DM Dec := do
  let d ← liftPy (fromFloatArg a)
  fix c d

/-- For every context and flag state, `create_decimal_from_float(f)` is `from_float`'s exact value
rounded into the context by `_fix` (decimal-fix-exact): for a finite float `±co/10**k = f` with the
least such `k` (`k = 0` or `co` not a multiple of 10: from_float's exact coefficient and exponent); an
infinity is kept, a NaN of either sign is the positive quiet NaN; an int `n` is `±|n|E0` rounded,
or the limit `ValueError` past 4300 digits (so `create_decimal_from_float(12345)` at prec 3 is
`1.23E+4`); anything else raises `TypeError('argument must be int or float.')`. -/
def CreateDecimalFromFloatExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal),
    (∀ f : F64, f.isFinite = true → ∃ co k : Nat, (co : Rat) / ((10 ^ k : Nat) : Rat) = (F64.abs f).toRat ∧
      (k = 0 ∨ co % 10 ≠ 0) ∧
      (createDecimalFromFloat c (.float f)).run fl = (fix c (.fin f.sign co (-(k : Int)))).run fl) ∧
    (∀ f : F64, f.isInf = true → (createDecimalFromFloat c (.float f)).run fl = .ok (.inf f.sign, fl)) ∧
    (∀ f : F64, f.isNaN = true → (createDecimalFromFloat c (.float f)).run fl = .ok (.nan false false 0, fl)) ∧
    (∀ n : Int, numDigits n.natAbs ≤ maxStrDigits →
      (createDecimalFromFloat c (.int n)).run fl = (fix c (.fin (decide (n < 0)) n.natAbs 0)).run fl) ∧
    (∀ n : Int, maxStrDigits < numDigits n.natAbs →
      (createDecimalFromFloat c (.int n)).run fl = .error (.valueError limitToStrMsg)) ∧
    (∀ a : NewArg, (∀ n, a ≠ .int n) → (∀ f, a ≠ .float f) →
      (createDecimalFromFloat c a).run fl = .error (.typeError "argument must be int or float."))

theorem createDecimalFromFloatExact_proven : CreateDecimalFromFloatExact := by
  intro c fl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fromFloatArgExact_proven
  refine ⟨fun f hf => ?_, fun f hi => ?_, fun f hn => ?_, fun n hn => ?_, fun n hn => ?_, fun a ha hb => ?_⟩
  · obtain ⟨co, k, hok, hv, hk⟩ := h1 f hf
    exact ⟨co, k, hv, hk, by simp only [createDecimalFromFloat, liftPy_run, hok]⟩
  · simp only [createDecimalFromFloat, liftPy_run, h2 f hi]; rfl
  · simp only [createDecimalFromFloat, liftPy_run, h3 f hn]; simp [fix, fixNan_spec]; rfl
  · simp only [createDecimalFromFloat, liftPy_run, h4 n hn]
  · simp only [createDecimalFromFloat, liftPy_run, h5 n hn]
  · simp only [createDecimalFromFloat, liftPy_run, h6 a ha hb]

/-! ## `Context._apply` -/

/-- `Context._apply(a)`, _pydecimal.py:4252-4253: `str(a._fix(self))`. `str()` is `__str__` with
`context=None`, so it reads `getcontext().capitals` (`gcaps`), not `self.capitals`. An argument
that is not a `Decimal` has no `_fix`: `AttributeError` (its message names the type, `~`). -/
def ctxApply (c : Ctx) (gcaps : Bool) : NewArg → DM (List Char)
  | .dec d => do
    let r ← fix c d
    liftPy (pyStr r gcaps)
  | _ => throw (.named "AttributeError" "~object has no attribute '_fix'")

/-- `str()` as `decimal-str` states it: a special's spelling, or a finite value's scientific
spelling, which raises the int/str-limit `ValueError` when it prints an adjusted exponent of more
than 4300 digits. -/
def strSpec (r : Dec) (caps : Bool) : Py (List Char) :=
  match r with
  | .fin neg c e =>
    if ¬ PlainNot c e ∧ maxStrDigits < numDigits (e + numDigits c - 1).natAbs then
      .error (.valueError limitToStrMsg)
    else .ok (sciSpec neg c e caps)
  | r => .ok (specialSpell r)

/-- For every context, flag state and current context's `capitals`, `_apply(d)` of a Decimal is
the value `_fix` rounds into the context (decimal-fix-exact; its signals and exceptions first)
spelled by `str()` with the current context's `capitals` (`Context(capitals=0)._apply(D('1E+10'))`
is `'1E+10'` under a current context with capitals 1); a non-Decimal raises `AttributeError`. -/
def CtxApplyExact : Prop :=
  ∀ (c : Ctx) (gcaps : Bool) (fl : List Signal),
    (∀ d : Dec, (ctxApply c gcaps (.dec d)).run fl =
      match (fix c d).run fl with
      | .error e => .error e
      | .ok (r, fl') => (strSpec r gcaps).map (·, fl')) ∧
    (∀ a : NewArg, (∀ d, a ≠ .dec d) →
      (ctxApply c gcaps a).run fl = .error (.named "AttributeError" "~object has no attribute '_fix'"))

theorem ctxApplyExact_proven : CtxApplyExact := by
  intro c gcaps fl
  refine ⟨fun d => ?_, fun a ha => ?_⟩
  · have hs : ∀ r, pyStr r gcaps = strSpec r gcaps := by
      intro r
      cases r with
      | fin neg co e => rw [pyStr_fin_spell]; rfl
      | inf n => rw [pyStr_special _ _ rfl]; rfl
      | nan n s p => rw [pyStr_special _ _ rfl]; rfl
    simp only [ctxApply, StateT.run, bind, StateT.bind, Except.bind, liftPy, hs]
    cases fix c d fl with
    | error e => rfl
    | ok p => rfl
  · cases a with
    | dec d => exact absurd rfl (ha d)
    | _ => rfl

end PyLean.Decimal
