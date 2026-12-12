import PyLean.Decimal.PowProps
import PyLean.Decimal.SqrtProps

/-!
`Decimal._power_modulo` (_pydecimal.py:2019-2102), three-argument `pow`, for every operand.

The value is stated in primitive terms: for integral `a`, `b`, `m` with integer values
`A`, `B`, `M` (magnitudes), the result is `A**B % M` with the sign of `a` for an odd `B`
(`A**B % M` as Lean's `Nat` power and remainder, independent of the source's repeated squaring
and of the `pow(base, 10, modulo)` loop over the exponent's trailing zeros).
-/

namespace PyLean.Decimal

open PyLean

/-- The magnitude of the integer an integral `co * 10**e` stands for. -/
def intVal (co : Nat) (e : Int) : Nat := if 0 ≤ e then co * 10 ^ e.toNat else co / 10 ^ (-e).toNat

/-- `context._raise_error(InvalidOperation, msg, x)`: the flag, the trap raising
`InvalidOperation(msg)`, else the value `v`. -/
def invalidOutV (c : Ctx) (msg : String) (fl : List Signal) (v : Dec) : Py (Dec × List Signal) :=
  if Signal.invalidOperation ∈ c.traps then .error (.named "InvalidOperation" msg)
  else .ok (v, addFlag .invalidOperation fl)

/-! ## The statement -/

/-- `_convert_other(x)` (:6096-6113) returns the Decimal `o`: `x` is the Decimal `o`, or an int
`n` within the int/str limit with `o = Decimal(n)` (coefficient `|n|`, exponent 0, negative iff
`n < 0`; `Decimal.__new__` for an int, :615-624). -/
def ConvOk (x : Arg) (o : Dec) : Prop :=
  x = .dec o ∨ ∃ n : Int, x = .int n ∧ numDigits n.natAbs ≤ maxStrDigits ∧ o = .fin (decide (n < 0)) n.natAbs 0

/-- The integral case of `_power_modulo`, in source order (:2054-2102). -/
def powModSpec (c : Ctx) (fl : List Signal) (as : Bool) (aco : Nat) (ae : Int) (bs : Bool) (bco : Nat)
    (be : Int) (mco : Nat) (me : Int) : Py (Dec × List Signal) :=
  if maxStrDigits < numDigits bco then .error (.valueError (limitToIntMsg (numDigits bco)))
  else if bs ∧ bco ≠ 0 then invalidOut c powModMsg2 fl
  else if mco = 0 then invalidOut c powModMsg3 fl
  else if me + numDigits mco - 1 ≥ c.prec then invalidOut c powModMsg4 fl
  else if bco = 0 ∧ aco = 0 then invalidOut c powModMsg5 fl
  else
    let A := intVal aco ae
    let B := intVal bco be
    let M := intVal mco me
    let Lm := if 0 ≤ me then numDigits mco else numDigits M
    let La := if 0 ≤ ae then numDigits aco else numDigits A
    let Lb := if 0 ≤ be then numDigits bco else numDigits B
    let r := A ^ B % M
    if maxStrDigits < Lm then .error (.valueError (limitToIntMsg Lm))
    else if maxStrDigits < La then .error (.valueError (limitToIntMsg La))
    else if maxStrDigits < Lb then .error (.valueError (limitToIntMsg Lb))
    else if maxStrDigits < numDigits r then .error (.valueError limitToStrMsg)
    else .ok (.fin (if B % 2 = 0 then false else as) r 0, fl)

/-- `Decimal._power_modulo(other, modulo)` after `_convert_other` of `other` and `modulo`
(their `NotImplemented` is `none`: `powerModulo`), for every context and operands:

* NaNs in source order: the first sNaN among `self, other, modulo` gives
  `_raise_error(InvalidOperation, 'sNaN', x)` (the flag; trapped, `InvalidOperation('sNaN')`;
  else `x`'s quiet NaN), else the first quiet NaN, unchanged, without flags;
* not all three integral (infinities included): InvalidOperation with
  'pow() 3rd argument not allowed unless all arguments are integers';
* all integral: `other < 0` first converts `int(other._int)` (int/str limit), then in order
  'pow() 2nd argument cannot be negative when 3rd argument specified', 'pow() 3rd argument
  cannot be 0', 'insufficient precision: ...' (`modulo.adjusted() >= prec`), 'at least one of
  ... 0**0 is not defined'; otherwise, with `A`, `B`, `M` the magnitudes of the three integers,
  `int(modulo)`, `_WorkRep` of both integral values and `str()` of the result each check the
  int/str limit, and the result is `A**B % M` at exponent 0, negative exactly when `self` is and
  `B` is odd, without flags.

The prologue (:2022-2027) comes first, for every kind of `other` and `modulo` (`Arg`):
`other = _convert_other(other)` before `modulo = _convert_other(modulo)`. A tuple or any other
object as `other` gives `NotImplemented` (`none`) without flags, whatever `modulo` is; an int
`other` over the int/str limit raises `Decimal(int)`'s `ValueError` (`str(abs(value))`), whatever
`modulo` is; an `other` that converts (a Decimal as is, an int `n` as `Decimal(n)`, `n < 0`
negative, coefficient `|n|`, exponent 0) is followed by the same for `modulo`: a tuple or other
object gives `NotImplemented`, an over-limit int the `ValueError`; when both convert, the result
is that of the body below on the converted operands, wrapped in `some`.

The message `'sNaN'` and the four others are exact (the model raised a generic
InvalidOperation before). -/
def PowerModuloExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal),
    (∀ a t m, (powerModulo c a (.tuple t) m).run fl = .ok (none, fl)) ∧
    (∀ a s m, (powerModulo c a (.other s) m).run fl = .ok (none, fl)) ∧
    (∀ a n m, maxStrDigits < numDigits n.natAbs →
      (powerModulo c a (.int n) m).run fl = .error (.valueError limitToStrMsg)) ∧
    (∀ a b o t, ConvOk b o → (powerModulo c a b (.tuple t)).run fl = .ok (none, fl)) ∧
    (∀ a b o s, ConvOk b o → (powerModulo c a b (.other s)).run fl = .ok (none, fl)) ∧
    (∀ a b o n, ConvOk b o → maxStrDigits < numDigits n.natAbs →
      (powerModulo c a b (.int n)).run fl = .error (.valueError limitToStrMsg)) ∧
    (∀ a b o m md, ConvOk b o → ConvOk m md →
      (powerModulo c a b m).run fl =
        match (powerModuloD c a o md).run fl with
        | .ok (r, fl') => .ok (some r, fl')
        | .error e => .error e) ∧
    (∀ a b m : Dec, isnan a = 2 →
      (powerModuloD c a b m).run fl = invalidOutV c "sNaN" fl (quietOf c a)) ∧
    (∀ a b m : Dec, isnan a ≠ 2 → isnan b = 2 →
      (powerModuloD c a b m).run fl = invalidOutV c "sNaN" fl (quietOf c b)) ∧
    (∀ a b m : Dec, isnan a ≠ 2 → isnan b ≠ 2 → isnan m = 2 →
      (powerModuloD c a b m).run fl = invalidOutV c "sNaN" fl (quietOf c m)) ∧
    (∀ a b m : Dec, isnan a = 1 → isnan b ≠ 2 → isnan m ≠ 2 →
      (powerModuloD c a b m).run fl = .ok (quietOf c a, fl)) ∧
    (∀ a b m : Dec, isnan a = 0 → isnan b = 1 → isnan m ≠ 2 →
      (powerModuloD c a b m).run fl = .ok (quietOf c b, fl)) ∧
    (∀ a b m : Dec, isnan a = 0 → isnan b = 0 → isnan m = 1 →
      (powerModuloD c a b m).run fl = .ok (quietOf c m, fl)) ∧
    (∀ a b m : Dec, isnan a = 0 → isnan b = 0 → isnan m = 0 →
      ¬ (isIntegerD a = true ∧ isIntegerD b = true ∧ isIntegerD m = true) →
      (powerModuloD c a b m).run fl = invalidOut c powModMsg1 fl) ∧
    (∀ as aco ae bs bco be ms mco me,
      isIntegerD (.fin as aco ae) = true → isIntegerD (.fin bs bco be) = true →
      isIntegerD (.fin ms mco me) = true →
      (powerModuloD c (.fin as aco ae) (.fin bs bco be) (.fin ms mco me)).run fl =
        powModSpec c fl as aco ae bs bco be mco me)


/-! ## The proof -/

/-- Repeated squaring computes `b**e % m` (`e < k`: the fuel is never the limit). -/
theorem powModNat_eq (m : Nat) : ∀ (k b e : Nat), e < k → powModNat m k b e = b ^ e % m
  | 0, _, _, h => absurd h (by omega)
  | k + 1, b, e, h => by
    unfold powModNat
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he, powModNat_eq m k (b * b % m) (e / 2) (by omega), ← Nat.pow_mod]
      have h2 : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega
      by_cases hp : e % 2 = 0
      · rw [if_pos hp, h2, hp]; simp
      · rw [if_neg hp, h2, show e % 2 = 1 by omega, Nat.pow_one, Nat.mul_mod ((b * b) ^ (e / 2)) b m,
          Nat.mul_comm ((b * b) ^ (e / 2) % m)]

theorem powMod_nat (b e m : Nat) : powMod (b : Int) e m = b ^ e % m := by
  unfold powMod
  have h : ((b : Int) % (m : Int)).toNat = b % m := by
    rw [show ((b : Int) % (m : Int)) = ((b % m : Nat) : Int) by norm_cast]; rfl
  rw [h, powModNat_eq m (e + 1) _ e (by omega), ← Nat.pow_mod]

theorem powMod_ten (e m : Nat) : powMod 10 e m = 10 ^ e % m := powMod_nat 10 e m

theorem fold_pow10 (M : Nat) : ∀ (k r0 : Nat), r0 < M →
    (List.range k).foldl (fun r _ => powMod (r : Int) 10 M) r0 = r0 ^ (10 ^ k) % M
  | 0, r0, h => by simp [Nat.mod_eq_of_lt h]
  | k + 1, r0, h => by
    rw [List.range_succ, List.foldl_append, fold_pow10 M k r0 h]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [powMod_nat, ← Nat.pow_mod, ← Nat.pow_mul, Nat.pow_succ]

theorem mod_pow_of_digits (co : Nat) : ∀ k, (∀ i < k, co / 10 ^ i % 10 = 0) → co % 10 ^ k = 0
  | 0, _ => by rw [Nat.pow_zero, Nat.mod_one]
  | k + 1, h => by
    rw [Nat.mod_pow_succ, mod_pow_of_digits co k (fun i hi => h i (by omega)), h k (by omega)]
    simp

/-- An integral finite value with a negative exponent has its `-exp` lowest digits zero. -/
theorem integral_mod (s : Bool) (co : Nat) (e : Int) (h : isIntegerD (.fin s co e) = true) (he : e < 0) :
    co % 10 ^ (-e).toNat = 0 := by
  rcases (isIntegerExact_proven.1 s co e).1 h with h1 | h1
  · omega
  · exact mod_pow_of_digits co _ h1

theorem integral_digits (s : Bool) (co : Nat) (e : Int) (h : isIntegerD (.fin s co e) = true) (he : e < 0)
    (hc : co ≠ 0) : (-e).toNat < numDigits co := by
  have h0 := integral_mod s co e h he
  have hle : 10 ^ (-e).toNat ≤ co := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
  have := le_numDigits hle
  omega

theorem intVal_zero (e : Int) : intVal 0 e = 0 := by unfold intVal; split <;> simp

/-- `other._iseven()` of an integral finite value is the parity of its integer. -/
theorem isEven_integral (s : Bool) (co : Nat) (e : Int) (h : isIntegerD (.fin s co e) = true) :
    isEvenD (.fin s co e) = .ok (decide (intVal co e % 2 = 0)) := by
  have H := isEvenExact_proven
  by_cases hc : co = 0
  · subst hc; rw [H.2.2.1, intVal_zero]; rfl
  by_cases hp : 0 < e
  · rw [H.2.2.2.1 s co e hp]
    have : intVal co e = co * 10 * 10 ^ (e.toNat - 1) := by
      unfold intVal; rw [if_pos (by omega), Nat.mul_assoc, ← Nat.pow_succ']; congr 2; omega
    simp [this, Nat.mul_mod, Nat.mul_assoc]
  by_cases h0 : e = 0
  · subst h0
    rw [H.2.2.2.2.1 s co 0 hc (by omega) (by have := numDigits_pos co; simp; omega)]
    simp [intVal]
  · rw [H.2.2.2.2.1 s co e hc (by omega) (integral_digits s co e h (by omega) hc)]
    unfold intVal; rw [if_neg (by omega)]

/-- `int(modulo)` of an integral non-zero value: the int/str limit on the digits it converts. -/
theorem pyInt_integral (s : Bool) (co : Nat) (e : Int) (h : isIntegerD (.fin s co e) = true) (hc : co ≠ 0) :
    pyInt (.fin s co e) =
      if maxStrDigits < (if 0 ≤ e then numDigits co else numDigits (intVal co e)) then
        .error (.valueError (limitToIntMsg (if 0 ≤ e then numDigits co else numDigits (intVal co e))))
      else .ok (if s then -(intVal co e : Int) else intVal co e) := by
  generalize hL0 : (if 0 ≤ e then numDigits co else numDigits (intVal co e)) = L
  by_cases he : 0 ≤ e
  · have hL : L = numDigits co := by rw [← hL0, if_pos he]
    simp only [pyInt, he, ↓reduceIte, intLimit, hL, truncDiv, intVal]
    by_cases hb : maxStrDigits < numDigits co
    · simp [hb, bind, Except.bind]
    · simp [show ¬ numDigits co > maxStrDigits by omega, hb, bind, Except.bind, pure, Except.pure]
  · have hk := integral_digits s co e h (by omega) hc
    have hL : L = numDigits co - (-e).toNat := by
      rw [← hL0, if_neg he, intVal, if_neg he]; exact numDigits_div hk hc
    have hkept : ¬ ((numDigits co : Int) + e ≤ 0) := by omega
    simp only [pyInt, he, ↓reduceIte, intLimit, hkept, truncDiv, intVal]
    rw [show ((numDigits co : Int) + e).toNat = L by omega,
      show e.natAbs = (-e).toNat by omega]
    by_cases hb : maxStrDigits < L
    · simp [hb, bind, Except.bind]
    · simp [show ¬ L > maxStrDigits by omega, hb, bind, Except.bind, pure, Except.pure]

/-- `to_integral_value()` of an integral value with a negative exponent is exact. -/
theorem rescale_integral (s : Bool) (co : Nat) (e : Int) (h : isIntegerD (.fin s co e) = true) (he : e < 0) :
    rescale (.fin s co e) 0 .halfEven = .ok (.fin s (intVal co e) 0) := by
  unfold intVal; rw [if_neg (by omega)]
  by_cases hc : co = 0
  · subst hc; simp [rescale]
  obtain ⟨D, -, hs⟩ := rescale_shape .halfEven s co e 0 hc he
  have h0 := integral_mod s co e h he
  rw [show (0 - e).toNat = (-e).toNat by omega] at hs
  rw [hs, h0]
  have h5 : 0 < 5 * 10 ^ ((-e).toNat - 1) := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  simp [roundDir, show ¬ (5 * 10 ^ ((-e).toNat - 1) ≤ 0) by omega, show (0 : Nat) ≠ 5 * 10 ^ ((-e).toNat - 1) by omega,
    pure, Except.pure]

theorem rescale_integral' (s : Bool) (co : Nat) (e : Int) (h : isIntegerD (.fin s co e) = true) (he : ¬ 0 ≤ e) :
    rescale (.fin s co e) 0 .halfEven = .ok (.fin s (intVal co e) 0) := rescale_integral s co e h (by omega)

/-- `other < 0` for a finite `other`: `_convert_for_comparison` converts `int(other._int)` and
`str()` of it, then compares with `Decimal(0)`. -/
theorem richLt_zero (c : Ctx) (bs : Bool) (bco : Nat) (be : Int) :
    richLt c (.fin bs bco be) (.rat 0 1) = fun fl =>
      if maxStrDigits < numDigits bco then .error (.valueError (limitToIntMsg (numDigits bco)))
      else .ok (some (decide (bs = true ∧ bco ≠ 0)), fl) := by
  funext fl
  by_cases hb : maxStrDigits < numDigits bco
  · simp [richLt, richOrd, convertForComparison, intLimit, hb, liftPy, bind, StateT.bind,
      Except.bind, Functor.map, Except.map]
  · have hb' : ¬ numDigits bco > maxStrDigits := hb
    have hb4 : ¬ 4300 < numDigits bco := hb
    by_cases hc : bco = 0
    · subst hc
      simp [richLt, richOrd, convertForComparison, intLimit, strLimit, hb, hb', liftPy, bind, StateT.bind,
        Except.bind, Functor.map, Except.map, pure, StateT.pure, Except.pure, pyFromInt, dunderOrd,
        compareCheckNans, isSpecial, cmpInt, cmpVal, numDigits_zero, maxStrDigits]
    · cases bs <;>
      simp [richLt, richOrd, convertForComparison, intLimit, strLimit, hb, hb', hb4, hc, liftPy, bind,
        StateT.bind, Except.bind, Functor.map, Except.map, pure, StateT.pure, Except.pure, pyFromInt,
        dunderOrd, compareCheckNans, isSpecial, cmpInt, cmpVal, signOrd, numDigits_zero, maxStrDigits]

/-- The value of the arithmetic at the end of `_power_modulo` (:2096-2100). -/
theorem powmod_arith (M bi be ei ee : Nat) (hM : 0 < M) :
    powMod (((List.range ee).foldl (fun r _ => powMod (r : Int) 10 M)
        ((bi % M * powMod 10 be M) % M) : Nat) : Int) ei M =
      (bi * 10 ^ be) ^ (ei * 10 ^ ee) % M := by
  rw [powMod_ten, ← Nat.mul_mod, fold_pow10 M ee _ (Nat.mod_lt _ hM), powMod_nat, ← Nat.pow_mod,
    ← Nat.pow_mul, ← Nat.pow_mod, Nat.mul_comm (10 ^ ee)]

theorem ite_app {α β : Type} (p : Prop) [Decidable p] (f g : α → β) (a : α) :
    (if p then f else g) a = if p then f a else g a := by split <;> rfl

theorem ite_st {σ : Type} {m : Type → Type} {α : Type} (p : Prop) [Decidable p] (f g : StateT σ m α) (a : σ) :
    (if p then f else g) a = if p then f a else g a := by split <;> rfl

/-- The simp set for `DM` computations. -/
macro "dmsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [liftPy, StateT.run, bind, StateT.bind, pure, StateT.pure, Except.bind, Except.pure,
      Except.map, Functor.map, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe,
      MonadExceptOf.throw, StateT.lift, PyLean.Decimal.ite_app, PyLean.Decimal.ite_st, $xs,*])

theorem invalidArg_run (c : Ctx) (a : Dec) (fl : List Signal) :
    (invalidArg c a).run fl = invalidOutV c "sNaN" fl (quietOf c a) := by
  by_cases h : Signal.invalidOperation ∈ c.traps <;> dmsimp [invalidArg, invalidOutV, addFlag, h]

theorem powmod_val {M : Nat} (hM : 0 < M) (X E Y K : Nat) :
    powMod (((List.range K).foldl (fun r _ => powMod (r : Int) 10 M) (X * powMod 10 E M % M) : Nat) : Int) Y M =
      (X * 10 ^ E) ^ (Y * 10 ^ K) % M := by
  have := powmod_arith M X E Y K hM
  rwa [Nat.mod_mul_mod] at this

theorem powmod_val0 {M : Nat} (hM : 0 < M) (X E Y : Nat) :
    powMod ((X * powMod 10 E M % M : Nat) : Int) Y M = (X * 10 ^ E) ^ Y % M := by
  simpa using powmod_val hM X E Y 0

theorem powmod_val0' {M : Nat} (hM : 0 < M) (X E Y : Nat) :
    powMod ((X : Int) * (powMod 10 E M : Int) % (M : Int)) Y M = (X * 10 ^ E) ^ Y % M := by
  have := powmod_val0 hM X E Y; push_cast at this; exact this

theorem intVal_of_nonneg (co : Nat) (e : Int) (h : 0 ≤ e) : intVal co e = co * 10 ^ e.toNat := if_pos h

theorem intVal_pos (s : Bool) (co : Nat) (e : Int) (h : isIntegerD (.fin s co e) = true) (hc : co ≠ 0) :
    0 < intVal co e := by
  unfold intVal; split
  · exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide))
  · have h0 := integral_mod s co e h (by omega)
    have hle : 10 ^ (-e).toNat ≤ co := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h0)
    exact Nat.div_pos hle (Nat.pow_pos (by decide))

theorem natAbs_ite (s : Bool) (x : Nat) : (if s = true then -(x : Int) else x).natAbs = x := by
  cases s <;> simp

theorem isZero_fin' (s : Bool) (co : Nat) (e : Int) : isZero (.fin s co e) = decide (co = 0) := by
  cases co <;> rfl


theorem not_gt_of_le {a b : Nat} (h : a ≤ b) : ¬ b < a := by omega

theorem powerModuloExact_proven : PowerModuloExact := by
  intro c fl
  refine ⟨fun a t m => ?_, fun a s m => ?_, fun a n m hn => ?_, fun a b o t hb => ?_, fun a b o s hb => ?_,
    fun a b o n hb hn => ?_, fun a b o m md hb hm => ?_, ?_⟩
  · dmsimp [powerModulo, convertOther]
  · dmsimp [powerModulo, convertOther]
  · dmsimp [powerModulo, convertOther, pyFromInt, strLimit, show numDigits n.natAbs > maxStrDigits from hn]
  · rcases hb with rfl | ⟨n', rfl, hn', rfl⟩
    · dmsimp [powerModulo, convertOther]
    · dmsimp [powerModulo, convertOther, pyFromInt, strLimit, not_gt_of_le hn']
  · rcases hb with rfl | ⟨n', rfl, hn', rfl⟩
    · dmsimp [powerModulo, convertOther]
    · dmsimp [powerModulo, convertOther, pyFromInt, strLimit, not_gt_of_le hn']
  · have hn2 : numDigits n.natAbs > maxStrDigits := hn
    rcases hb with rfl | ⟨n', rfl, hn', rfl⟩
    · dmsimp [powerModulo, convertOther, pyFromInt, strLimit, hn2]
    · dmsimp [powerModulo, convertOther, pyFromInt, strLimit, not_gt_of_le hn', hn2]
  · rcases hb with rfl | ⟨n', rfl, hn', rfl⟩ <;> rcases hm with rfl | ⟨k', rfl, hk', rfl⟩
    · dmsimp [powerModulo, convertOther]
      generalize powerModuloD c a _ _ fl = R; rcases R with ⟨r, fl'⟩ | e <;> rfl
    · dmsimp [powerModulo, convertOther, pyFromInt, strLimit, not_gt_of_le hk']
      generalize powerModuloD c a _ _ fl = R; rcases R with ⟨r, fl'⟩ | e <;> rfl
    · dmsimp [powerModulo, convertOther, pyFromInt, strLimit, not_gt_of_le hn']
      generalize powerModuloD c a _ _ fl = R; rcases R with ⟨r, fl'⟩ | e <;> rfl
    · dmsimp [powerModulo, convertOther, pyFromInt, strLimit, not_gt_of_le hn', not_gt_of_le hk']
      generalize powerModuloD c a _ _ fl = R; rcases R with ⟨r, fl'⟩ | e <;> rfl
  refine ⟨fun a b m ha => ?_, fun a b m ha hb => ?_, fun a b m ha hb hm => ?_, fun a b m ha hb hm => ?_,
    fun a b m ha hb hm => ?_, fun a b m ha hb hm => ?_, fun a b m ha hb hm hi => ?_, ?_⟩
  · have h0 : isnan a ≠ 0 := by omega
    rw [← invalidArg_run]; dmsimp [powerModuloD, h0, ha]
  · have h0 : isnan b ≠ 0 := by omega
    rw [← invalidArg_run]; dmsimp [powerModuloD, h0, ha, hb]
  · have h0 : isnan m ≠ 0 := by omega
    rw [← invalidArg_run]; dmsimp [powerModuloD, h0, ha, hb, hm]
  · dmsimp [powerModuloD, ha, hb, hm]
  · dmsimp [powerModuloD, ha, hb, hm]
  · dmsimp [powerModuloD, ha, hb, hm]
  · rw [← invalidMsg_run]
    have hi' : (isIntegerD a && isIntegerD b && isIntegerD m) = false := by
      revert hi; cases isIntegerD a <;> cases isIntegerD b <;> cases isIntegerD m <;> simp
    dmsimp [powerModuloD, ha, hb, hm, hi']
  · intro as aco ae bs bco be ms mco me ha hb hm
    have hn : ∀ s co e, isnan (Dec.fin s co e) = 0 := fun _ _ _ => rfl
    unfold powModSpec
    by_cases h1 : maxStrDigits < numDigits bco
    · dmsimp [powerModuloD, hn, ha, hb, hm, richLt_zero, h1]
    rw [if_neg h1]
    by_cases h2 : bs = true ∧ bco ≠ 0
    · rw [if_pos h2, ← invalidMsg_run]
      obtain ⟨rfl, h2b⟩ := h2
      dmsimp [powerModuloD, hn, ha, hb, hm, richLt_zero, h1, h2b]
    rw [if_neg h2]
    have h2' : decide (bs = true ∧ bco ≠ 0) = false := by simpa using h2
    by_cases h3 : mco = 0
    · subst h3; rw [if_pos rfl, ← invalidMsg_run]
      dmsimp [powerModuloD, hn, ha, hb, hm, richLt_zero, h1, h2', decBool, isZero_fin']
    rw [if_neg h3]
    by_cases h4 : me + numDigits mco - 1 ≥ c.prec
    · rw [if_pos h4, ← invalidMsg_run]
      dmsimp [powerModuloD, hn, ha, hb, hm, richLt_zero, h1, h2', h3, decBool, isZero_fin', Dec.adjusted,
        adjustedD, h4]
    rw [if_neg h4]
    have h4' : ¬ (c.prec : Int) ≤ me + numDigits mco - 1 := by omega
    by_cases h5 : bco = 0 ∧ aco = 0
    · rw [if_pos h5, ← invalidMsg_run]
      obtain ⟨rfl, rfl⟩ := h5
      dmsimp [powerModuloD, hn, ha, hb, hm, richLt_zero, h1, h2', h3, h4', decBool, isZero_fin',
        Dec.adjusted, adjustedD]
    rw [if_neg h5]
    have h5' : ¬ (bco = 0 ∧ aco = 0) := h5
    have hM := pyInt_integral ms mco me hm h3
    have hev := isEven_integral bs bco be hb
    have hMp := intVal_pos ms mco me hm h3
    simp only []
    by_cases hae : 0 ≤ ae <;> by_cases hbe : 0 ≤ be
    all_goals
      dmsimp [powerModuloD, hn, ha, hb, hm, richLt_zero, h1, h2', h3, h4', h5', decBool, isZero_fin',
        Dec.adjusted, adjustedD, hev, hM, hae, hbe, rescale_integral _ _ _ ha, rescale_integral _ _ _ hb,
        workRep, intLimit, strLimit, Dec.neg]
    all_goals
      by_cases hpar : intVal bco be % 2 = 0 <;>
      by_cases hLm : maxStrDigits < (if 0 ≤ me then numDigits mco else numDigits (intVal mco me)) <;>
      by_cases hLa : maxStrDigits < (if 0 ≤ ae then numDigits aco else numDigits (intVal aco ae)) <;>
      by_cases hLb : maxStrDigits < (if 0 ≤ be then numDigits bco else numDigits (intVal bco be)) <;>
      by_cases hr : maxStrDigits < numDigits (intVal aco ae ^ intVal bco be % intVal mco me) <;>
      (try simp only [hae, hbe, ↓reduceIte] at hLa hLb) <;>
      (try simp only [intVal_of_nonneg aco ae, intVal_of_nonneg bco be, hae, hbe] at hpar hr) <;>
      simp [hr, hpar, hLm, hLa, hLb, hae, hbe, natAbs_ite, powmod_val hMp, powmod_val0 hMp, powmod_val0' hMp,
        intVal_of_nonneg aco ae, intVal_of_nonneg bco be, rescale_integral' _ _ _ ha,
        rescale_integral' _ _ _ hb]

end PyLean.Decimal
