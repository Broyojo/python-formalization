import PyLean.Decimal.PowModProps

/-!
`Decimal.__pow__` with two arguments (_pydecimal.py:2352-2566) for every pair of operands and every
context, branch by branch in source order, and its precision-raising loop (:2509-2514) written
step by step (`PowRun`), independently of the model's `powLoop`.

The callees are composed, not restated: `_log10_exp_bound` (`log10ExpBound`, its own whole-body
statement in `PowProps.lean`), `_power_exact` (`powerExact`, `PowerExactBody`), `_dpower`
(`pyDpower`, `DpowerExact`) and `_fix` (`fix`; `fixSpec` where the coefficient is known to be
non-zero). Correct rounding of the inexact result is NOT proven: the model has no real logarithm
or exponential.
-/

namespace PyLean.Decimal

open PyLean

/-! ## The loop -/

/-- The `while True` loop of `__pow__`, _pydecimal.py:2509-2514, from `extra` and cache `st`, with
`xc, xe = x.int, x.exp`, `yc, ye = y.int, y.exp` (`yc` signed as `other`) and `p = context.prec`.
`PowRun xc xe yc ye p n extra st R`: the loop makes `n` passes and ends with `R`. One pass calls
`_dpower(xc, xe, yc, ye, p+extra)` and: it raises (`raise`); `str(coeff)` exceeds the int/str limit
(`strBig`); `L = len(str(coeff))` has `L-p-1 < 0`, a float `10**(L-p-1)` outside the int model
(`short`, `pow10Scope`); else the exit test `coeff % (5*10**(L-p-1))` is non-zero: `break` with
`(coeff, exp)` (`brk`), or zero: `extra += 3` and the next pass (`cont`). Every pass meets exactly
one rule, so a run exists (`powRun_exists`), and no run is longer than `loopFuel (p+3)`
(`powRun_fuel`): a pass with `p + extra + 3 >= 4300` never continues (`dpower_cont_small`). -/
inductive PowRun (xc xe yc ye : Int) (p : Nat) : Nat → Int → List Char → LoopRes → Prop
  | raise (extra : Int) (st s : List Char) (err : PyExc) :
      (pyDpower xc xe yc ye ((p : Int) + extra)).run st = .error err s →
      PowRun xc xe yc ye p 1 extra st (.error err s)
  | strBig (extra : Int) (st s : List Char) (coeff ex : Int) :
      (pyDpower xc xe yc ye ((p : Int) + extra)).run st = .ok (coeff, ex) s →
      maxStrDigits < numDigits coeff.natAbs →
      PowRun xc xe yc ye p 1 extra st (.error (.valueError limitToStrMsg) s)
  | short (extra : Int) (st s : List Char) (coeff ex : Int) :
      (pyDpower xc xe yc ye ((p : Int) + extra)).run st = .ok (coeff, ex) s →
      numDigits coeff.natAbs ≤ maxStrDigits → lenC coeff < (p : Int) + 1 →
      PowRun xc xe yc ye p 1 extra st (.error pow10Scope s)
  | brk (extra : Int) (st s : List Char) (coeff ex : Int) :
      (pyDpower xc xe yc ye ((p : Int) + extra)).run st = .ok (coeff, ex) s →
      numDigits coeff.natAbs ≤ maxStrDigits → (p : Int) + 1 ≤ lenC coeff →
      coeff % (5 * 10 ^ (lenC coeff - p - 1).toNat) ≠ 0 →
      PowRun xc xe yc ye p 1 extra st (.ok (coeff, ex) s)
  | cont (n : Nat) (extra : Int) (st s : List Char) (coeff ex : Int) (R : LoopRes) :
      (pyDpower xc xe yc ye ((p : Int) + extra)).run st = .ok (coeff, ex) s →
      numDigits coeff.natAbs ≤ maxStrDigits → (p : Int) + 1 ≤ lenC coeff →
      coeff % (5 * 10 ^ (lenC coeff - p - 1).toNat) = 0 →
      PowRun xc xe yc ye p n (extra + 3) s R → PowRun xc xe yc ye p (n + 1) extra st R

theorem powRun_loop (xc xe yc ye : Int) (p : Nat) (n : Nat) (extra : Int) (st : List Char) (R : LoopRes)
    (hr : PowRun xc xe yc ye p n extra st R) : ∀ k, n ≤ k → (powLoop xc xe yc ye p k extra).run st = R := by
  induction hr with
  | raise extra st s err h =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    simp [powLoop, EStateM.run, bind, EStateM.bind, h]
  | strBig extra st s coeff ex h hb =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    simp [powLoop, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_big _ hb,
      Except.bind]
  | short extra st s coeff ex h hb hl =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    simp [powLoop, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_ok _ hb,
      pow10_neg _ (show lenC coeff - p - 1 < 0 by omega), Except.bind]
  | brk extra st s coeff ex h hb hl ht =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    rw [show (lenC coeff - p - 1).toNat = (lenC coeff).toNat - p - 1 by omega] at ht
    simp [powLoop, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_ok _ hb,
      pow10_ok _ (show 0 ≤ lenC coeff - p - 1 by omega), Except.bind, pure, Except.pure,
      EStateM.pure, ht]
  | cont n extra st s coeff ex R h hb hl ht _ ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [EStateM.run] at h
    rw [show (lenC coeff - p - 1).toNat = (lenC coeff).toNat - p - 1 by omega] at ht
    have ih' := ih k (by omega)
    simp only [EStateM.run] at ih'
    simp [powLoop, EStateM.run, bind, EStateM.bind, h, liftMS, unambiguous, lenStr_ok _ hb,
      pow10_ok _ (show 0 ≤ lenC coeff - p - 1 by omega), Except.bind, pure, Except.pure,
      EStateM.pure, ht, ih']

theorem powRun_ok (xc xe yc ye : Int) (p : Nat) (n : Nat) (extra : Int) (st : List Char) (R : LoopRes)
    (hr : PowRun xc xe yc ye p n extra st R) :
    ∀ coeff ex s, R = .ok (coeff, ex) s → numDigits coeff.natAbs ≤ maxStrDigits := by
  induction hr with
  | raise => intro _ _ _ h; cases h
  | strBig => intro _ _ _ h; cases h
  | short => intro _ _ _ h; cases h
  | brk extra st s coeff ex h hb =>
    intro a b c h'; cases h'; exact hb
  | cont _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih

theorem ten_pow_succ_int (j : Nat) (hj : 1 ≤ j) : (10 : Int) ^ j = 10 * 10 ^ (j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Int.pow_succ, Int.mul_comm]; rfl

/-- A pass of the `__pow__` loop at working precision `P` with `P + 3 >= 4300` never continues: a
non-zero `pc` makes `_dexp(pc, -P-1, P+1)` raise (`dexp_big`), and `pc == 0` returns
`10**(P-1) + 1` or `10**P - 1`, neither a multiple of 5. -/
theorem dpower_cont_small (xc xe yc ye : Int) (p : Nat) (P : Int) (st s : List Char) (coeff ex : Int)
    (h : (pyDpower xc xe yc ye P).run st = .ok (coeff, ex) s) (hl : (p : Int) + 1 ≤ lenC coeff)
    (ht : coeff % (5 * 10 ^ (lenC coeff - p - 1).toNat) = 0) : P + 3 < 4300 := by
  refine Int.not_le.mp fun hP => ?_
  have H := dpowerExact_proven xc xe yc ye P st
  by_cases hb : maxStrDigits < numDigits yc.natAbs
  · rw [H.1 hb] at h; cases h
  obtain ⟨h1, h2, h3⟩ := H.2 (Nat.le_of_not_lt hb)
  have h5 : coeff % 5 = 0 := by
    have := Int.emod_emod_of_dvd coeff (Int.dvd_mul_right 5 (10 ^ (lenC coeff - p - 1).toNat))
    rw [ht] at this; omega
  cases hd : (pyDlog xc xe (P + ((numDigits yc.natAbs : Int) + ye) + 1)).run st with
  | error x s' => rw [h1 x s' hd] at h; cases h
  | ok lxc s' =>
    by_cases hpc : pcOf lxc yc ye ((numDigits yc.natAbs : Int) + ye) = 0
    · obtain ⟨hA, hB⟩ := h2 lxc s' hd hpc
      by_cases hdir : decide (lenC xc + xe ≥ 1) = decide (yc > 0)
      · rw [(hA hdir).1 (by omega)] at h
        cases h
        rw [ten_pow_succ_int _ (by omega)] at h5
        omega
      · rw [(hB hdir).1 (by omega)] at h
        cases h
        rw [ten_pow_succ_int _ (by omega)] at h5
        omega
    · obtain ⟨hA, hB⟩ := h3 lxc s' hd hpc
      obtain ⟨err, s'', he⟩ := dexp_big (pcOf lxc yc ye ((numDigits yc.natAbs : Int) + ye)) (-(P + 1)) (P + 1) s'
        (by omega)
      rw [hA err s'' he] at h; cases h

theorem powRun_fuel (xc xe yc ye : Int) (p : Nat) (n : Nat) (extra : Int) (st : List Char) (R : LoopRes)
    (hr : PowRun xc xe yc ye p n extra st R) : n ≤ loopFuel ((p : Int) + extra) := by
  unfold loopFuel
  induction hr with
  | raise => omega
  | strBig => omega
  | short => omega
  | brk => omega
  | cont n extra st s coeff ex R h _ hl ht _ ih =>
    have hsm := dpower_cont_small xc xe yc ye p _ st s coeff ex h hl ht
    omega

theorem powRun_exists (xc xe yc ye : Int) (p : Nat) :
    ∀ (k : Nat) (extra : Int) (st : List Char), 4300 ≤ (p : Int) + extra + 3 + 3 * k →
      ∃ n R, PowRun xc xe yc ye p n extra st R := by
  intro k
  induction k with
  | zero =>
    intro extra st hk
    cases h : (pyDpower xc xe yc ye ((p : Int) + extra)).run st with
    | error err s => exact ⟨1, _, .raise extra st s err h⟩
    | ok v s =>
      obtain ⟨coeff, ex⟩ := v
      by_cases hb : maxStrDigits < numDigits coeff.natAbs
      · exact ⟨1, _, .strBig extra st s coeff ex h hb⟩
      have hb' := Nat.le_of_not_lt hb
      by_cases hl : lenC coeff < (p : Int) + 1
      · exact ⟨1, _, .short extra st s coeff ex h hb' hl⟩
      by_cases ht : coeff % (5 * 10 ^ (lenC coeff - p - 1).toNat) = 0
      · have := dpower_cont_small xc xe yc ye p _ st s coeff ex h (by omega) ht
        omega
      · exact ⟨1, _, .brk extra st s coeff ex h hb' (by omega) ht⟩
  | succ k ih =>
    intro extra st hk
    cases h : (pyDpower xc xe yc ye ((p : Int) + extra)).run st with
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

/-! ## The statement -/

/-- `result_sign` of `__pow__` (:2401-2405): negative exactly when `self` is negative and `other`
is an odd integer. -/
def powSign (s : Bool) : Dec → Bool
  | .fin bs bco be => s && isIntegerD (.fin bs bco be) && !(decide (intVal bco be % 2 = 0))
  | _ => false

/-- The ending of `__pow__` for an exact result `d` of `_power_exact` when `other` is not an
integer (:2530-2561): pad the coefficient to `prec + 1` digits when it has at most `prec`; `_fix`
in a copy of the context with no flags and no traps; add Inexact, and Underflow when the copy
flagged Subnormal; then signal in the real context Overflow (trapped: `Overflow('above Emax')`),
then Underflow, Subnormal, Inexact, Rounded, Clamped, each only when the copy has it. -/
def padSpec (c : Ctx) (d : Dec) : Dec :=
  match d with
  | .fin s co e =>
    if numDigits co ≤ c.prec then
      Dec.fin s (co * 10 ^ (c.prec + 1 - numDigits co)) (e - ((c.prec + 1 - numDigits co : Nat) : Int))
    else d
  | d => d

def exactNonIntSpec (c : Ctx) (d : Dec) (fl : List Signal) : Py (Dec × List Signal) :=
  let d1 := padSpec c d
  match (fix { c with traps := [] } d1).run [] with
  | .error x => .error x
  | .ok (v, nfl) =>
    let n1 := addFlag .inexact nfl
    let n2 := if Signal.subnormal ∈ n1 then addFlag .underflow n1 else n1
    let rest := [Signal.underflow, .subnormal, .inexact, .rounded, .clamped].filter (· ∈ n2)
    if Signal.overflow ∈ n2 then
      if Signal.overflow ∈ c.traps then .error (.named "Overflow" "above Emax")
      else sigRun c rest (addFlag .overflow fl) v
    else sigRun c rest fl v

/-- `Decimal.__pow__(other)` with two arguments, after `_convert_other` (`dunderPow`), for every
context (with `prec >= 1` and `prec`, `Emax`, `-Etiny` within the int/str limit) and every pair of
operands, in source order (_pydecimal.py:2385-2566):

* NaNs (`_check_nans`): an sNaN `self`, else an sNaN `other`, gives InvalidOperation and that
  operand's quiet NaN; else a quiet NaN `self`, else a quiet NaN `other`, unchanged, no flags;
* `other` zero: `0 ** 0` (any signs and exponents) is `_raise_error(InvalidOperation, '0 ** 0')`,
  anything else gives `Decimal(1)` (`_One`, exponent 0) without flags;
* `self` negative and non-zero, `other` not an integer (infinities included):
  InvalidOperation('x ** y with x negative and y not an integer');
* otherwise `result_sign` is `powSign`, and with `|self|`: a zero gives `0` (`other > 0`) or
  `Infinity` (`other < 0`) with that sign; an infinity gives `Infinity` or `0`;
* `|self| == 1` (`10**k` at exponent `-k`, any spelling): for an integer `other`, `multiplier` is
  0 for `other < 0`, else `prec` when `other > prec` (`_convert_for_comparison`: the int/str limit
  on `other`'s digits) and `int(other)` otherwise; `exp = -k * multiplier`; below `1 - prec` the
  result is `10**(prec-1)` at `1 - prec` with Rounded, else `10**(-exp)` at `exp`, no flags; a
  non-integer `other` gives `10**(prec-1)` at `1 - prec` with Inexact and Rounded;
* `other` infinite: `0` when `(other > 0) == (adjusted(self) < 0)`, else `Infinity`;
* `_log10_exp_bound()` of `|self|` (its exception propagates) plus `other.adjusted()` is the
  bound; when `(adjusted(self) >= 0) == (other > 0)` and the bound is at least `len(str(Emax))`
  the result is `1E(Emax+1)` through `_fix` (overflow); in the other case, at least
  `len(str(-Etiny))` gives `1E(Etiny-1)` through `_fix` (underflow);
* otherwise `_power_exact(other, prec + 1)`: its exception propagates; a result `d` (signed by
  `result_sign`) goes through `_fix` for an integer `other` and through `exactNonIntSpec` for a
  non-integer one; `None` converts both coefficients (`_WorkRep`, the int/str limit) and runs the
  loop `PowRun` from `extra = 3` (`yc` negated for a negative `other`); its exception propagates,
  and its `(coeff, exp)` becomes `_dec_from_triple(result_sign, str(coeff), exp)` through `_fix`,
  with the cache the loop left. A run exists for every operand, of any length (no pass bound is
  assumed; `powRun_fuel` shows the model's fuel covers it).

Correct rounding of the inexact result is not proven. -/
def PowExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal) (st : List Char), 1 ≤ c.prec → numDigits c.prec ≤ maxStrDigits →
    numDigits c.emax.natAbs ≤ maxStrDigits → numDigits (-c.etiny).natAbs ≤ maxStrDigits →
    (∀ neg p b, dcRun (powD c (.nan neg true p) b) fl st =
      ofPy (afterSig c .invalidOperation fl (.nan neg false (p % 10 ^ nanDigits c))) st) ∧
    (∀ a neg p, isnan a ≠ 2 → dcRun (powD c a (.nan neg true p)) fl st =
      ofPy (afterSig c .invalidOperation fl (.nan neg false (p % 10 ^ nanDigits c))) st) ∧
    (∀ neg p b, isnan b ≠ 2 → dcRun (powD c (.nan neg false p) b) fl st =
      .ok (.nan neg false (p % 10 ^ nanDigits c), fl) st) ∧
    (∀ a neg p, isnan a = 0 → dcRun (powD c a (.nan neg false p)) fl st =
      .ok (.nan neg false (p % 10 ^ nanDigits c), fl) st) ∧
    (∀ a bs be, isnan a = 0 → dcRun (powD c a (.fin bs 0 be)) fl st =
      if isZero a then ofPy (invalidOut c "0 ** 0" fl) st else .ok (.fin false 1 0, fl) st) ∧
    (∀ a b, isnan a = 0 → a.neg = true → isZero a = false → isnan b = 0 → isZero b = false →
      isIntegerD b = false → dcRun (powD c a b) fl st =
        ofPy (invalidOut c "x ** y with x negative and y not an integer" fl) st) ∧
    (∀ s e b, isnan b = 0 → isZero b = false → dcRun (powD c (.fin s 0 e) b) fl st =
      .ok (if !b.neg then .fin (powSign s b) 0 0 else .inf (powSign s b), fl) st) ∧
    (∀ s b, isnan b = 0 → isZero b = false → (s = true → isIntegerD b = true) →
      dcRun (powD c (.inf s) b) fl st =
        .ok (if !b.neg then .inf (powSign s b) else .fin (powSign s b) 0 0, fl) st) ∧
    (∀ s (k : Nat) bs bco be, bco ≠ 0 → isIntegerD (.fin bs bco be) = true →
      let rs := powSign s (.fin bs bco be)
      let mult : Int := if bs then 0 else if (c.prec : Int) < intVal bco be then c.prec else intVal bco be
      let ex := -(k : Int) * mult
      dcRun (powD c (.fin s (10 ^ k) (-(k : Int))) (.fin bs bco be)) fl st =
        if bs = false ∧ maxStrDigits < numDigits bco then
          .error (.valueError (limitToIntMsg (numDigits bco))) st
        else if ex < 1 - (c.prec : Int) then
          ofPy (afterSig c .rounded fl (.fin rs (10 ^ (c.prec - 1)) (1 - (c.prec : Int)))) st
        else .ok (.fin rs (10 ^ (-ex).toNat) ex, fl) st) ∧
    (∀ (k : Nat) b, isnan b = 0 → isZero b = false → isIntegerD b = false →
      dcRun (powD c (.fin false (10 ^ k) (-(k : Int))) b) fl st =
        ofPy (sigRun c [.inexact, .rounded] fl (.fin false (10 ^ (c.prec - 1)) (1 - (c.prec : Int)))) st) ∧
    (∀ co e bneg, co ≠ 0 → cmpVal (.fin false co e) oneD ≠ .eq →
      dcRun (powD c (.fin false co e) (.inf bneg)) fl st =
        .ok (if (!bneg) = decide (adjustedD co e < 0) then .fin false 0 0 else .inf false, fl) st) ∧
    (∀ s co e bs bco be, co ≠ 0 → bco ≠ 0 → cmpVal (.fin false co e) oneD ≠ .eq →
      (s = true → isIntegerD (.fin bs bco be) = true) →
      let rs := powSign s (.fin bs bco be)
      match log10ExpBound (.fin false co e) with
      | .error x => dcRun (powD c (.fin s co e) (.fin bs bco be)) fl st = .error x st
      | .ok lb =>
        let bound := lb + adjustedD bco be
        (decide (adjustedD co e ≥ 0) = !bs → bound ≥ lenC c.emax →
          dcRun (powD c (.fin s co e) (.fin bs bco be)) fl st = ofPy (fixSpec c rs 1 (c.emax + 1) fl) st) ∧
        (decide (adjustedD co e ≥ 0) ≠ !bs → bound ≥ lenC (-c.etiny) →
          dcRun (powD c (.fin s co e) (.fin bs bco be)) fl st = ofPy (fixSpec c rs 1 (c.etiny - 1) fl) st) ∧
        ((if decide (adjustedD co e ≥ 0) = !bs then bound < lenC c.emax else bound < lenC (-c.etiny)) →
          match powerExact (.fin false co e) (.fin bs bco be) (c.prec + 1) with
          | .error x => dcRun (powD c (.fin s co e) (.fin bs bco be)) fl st = .error x st
          | .ok (some d) => dcRun (powD c (.fin s co e) (.fin bs bco be)) fl st =
              ofPy (if isIntegerD (.fin bs bco be) then (fix c (if rs then d.withSign true else d)).run fl
                else exactNonIntSpec c d fl) st
          | .ok none =>
            (maxStrDigits < numDigits co → dcRun (powD c (.fin s co e) (.fin bs bco be)) fl st =
              .error (.valueError (limitToIntMsg (numDigits co))) st) ∧
            (numDigits co ≤ maxStrDigits → maxStrDigits < numDigits bco →
              dcRun (powD c (.fin s co e) (.fin bs bco be)) fl st =
                .error (.valueError (limitToIntMsg (numDigits bco))) st) ∧
            (numDigits co ≤ maxStrDigits → numDigits bco ≤ maxStrDigits →
              (∃ n R, PowRun co e (if bs then -(bco : Int) else bco) be c.prec n 3 st R) ∧
              ∀ n R, PowRun co e (if bs then -(bco : Int) else bco) be c.prec n 3 st R →
                dcRun (powD c (.fin s co e) (.fin bs bco be)) fl st =
                  match R with
                  | .error x s' => .error x s'
                  | .ok (coeff, ex) s' => ofPy ((fix c (.fin rs coeff.toNat ex)).run fl) s')))

theorem ordOf_gt (x y : Int) : ordOf x y = .gt ↔ y < x := by
  unfold ordOf; by_cases h1 : x < y <;> by_cases h2 : x = y <;> simp [h1, h2] <;> omega

/-- `other > prec` for a non-negative integral `other`, as integers. -/
theorem cmpVal_int_gt (bco P : Nat) (be : Int) (hb : isIntegerD (.fin false bco be) = true) :
    cmpVal (.fin false bco be) (.fin false P 0) = .gt ↔ P < intVal bco be := by
  rw [cmpVal_fin_exact]
  unfold finOrder
  dsimp only
  simp only [sgnVal, Bool.false_eq_true, ↓reduceIte, ordOf_gt]
  by_cases he : 0 ≤ be
  · rw [show min be 0 = 0 by omega, intVal_of_nonneg _ _ he]
    simp only [Int.sub_zero, show (0 : Int).toNat = 0 from rfl, Nat.pow_zero, Nat.mul_one]
    omega
  · have h0 := integral_mod false bco be hb (by omega)
    have hk : bco = intVal bco be * 10 ^ (-be).toNat := by
      unfold intVal; rw [if_neg he]; exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)).symm
    rw [show min be 0 = be by omega, show (be - be).toNat = 0 by omega, show (0 - be).toNat = (-be).toNat by omega]
    simp only [Nat.pow_zero, Nat.mul_one]
    have hp : 0 < 10 ^ (-be).toNat := Nat.pow_pos (by decide)
    have key := (Nat.mul_lt_mul_right hp : P * 10 ^ (-be).toNat < intVal bco be * 10 ^ (-be).toNat ↔
      P < intVal bco be)
    rw [← hk] at key
    omega

/-- `other > context.prec` (_pydecimal.py:2438) for a non-negative integral `other`:
`_convert_for_comparison` converts `int(other._int)` (int/str limit) and `Decimal(prec)`. -/
theorem richGt_prec (c : Ctx) (bco : Nat) (be : Int) (P : Nat) (hb : isIntegerD (.fin false bco be) = true)
    (hP : numDigits P ≤ maxStrDigits) :
    richGt c (.fin false bco be) (.rat (P : Int) 1) = fun fl =>
      if maxStrDigits < numDigits bco then .error (.valueError (limitToIntMsg (numDigits bco)))
      else .ok (some (decide ((P : Int) < intVal bco be)), fl) := by
  funext fl
  by_cases hbl : maxStrDigits < numDigits bco
  · simp [richGt, richOrd, convertForComparison, intLimit, hbl, liftPy, bind, StateT.bind,
      Except.bind, Functor.map, Except.map]
  · have hbl' : ¬ numDigits bco > maxStrDigits := hbl
    have hP' : ¬ numDigits P > maxStrDigits := by omega
    have hc := cmpVal_int_gt bco P be hb
    have hg : (0 < cmpInt (.fin false bco be) (.fin false P 0)) = (P < intVal bco be) := by
      have := cmpInt_gt (.fin false bco be) (.fin false P 0)
      rw [decide_eq_decide] at this
      exact propext (this.trans hc)
    have hP0 : decide ((P : Int) < 0) = false := by simp
    simp [hP0, richGt, richOrd, convertForComparison, intLimit, strLimit, hbl, hbl', hP', liftPy, bind, StateT.bind,
      Except.bind, Functor.map, Except.map, pure, StateT.pure, Except.pure, pyFromInt, dunderOrd,
      compareCheckNans, isSpecial, hg]

theorem raiseIfIn_run (c : Ctx) (n : List Signal) (v : Dec) :
    ∀ (L fl : List Signal), (raiseIfIn c n L >>= fun _ => (pure v : DM Dec)).run fl =
      sigRun c (L.filter (· ∈ n)) fl v
  | [], fl => rfl
  | s :: L, fl => by
    have ih := raiseIfIn_run c n v L
    by_cases hs : s ∈ n
    · by_cases ht : s ∈ c.traps
      · simp [raiseIfIn, hs, ht, sigRun, raiseSig, StateT.run, bind, StateT.bind, Except.bind, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe, MonadExceptOf.throw, StateT.lift,
          pure, Except.pure]
      · have := ih (addFlag s fl)
        simp only [StateT.run] at this
        simp [raiseIfIn, hs, ht, sigRun, raiseSig, StateT.run, bind, StateT.bind, Except.bind, modify,
          modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure, addFlag] at this ⊢
        exact this
    · have := ih fl
      simp only [StateT.run] at this
      simp [raiseIfIn, hs, StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at this ⊢
      exact this

theorem powExactNonInt_run (c : Ctx) (d : Dec) (fl : List Signal) :
    (powExactNonInt c d).run fl = exactNonIntSpec c d fl := by
  have hpad : powPad c d = padSpec c d := by
    cases d <;> simp only [powPad, padSpec] <;> split <;> rfl
  unfold powExactNonInt exactNonIntSpec
  simp only [hpad]
  generalize padSpec c d = d1
  have hfl : ∀ s fl, powExactNonInt.flagIn s fl = addFlag s fl := fun _ _ => rfl
  cases hf : (fix { c with traps := [] } d1).run [] with
  | error x =>
    simp only [StateT.run] at hf
    simp [StateT.run, bind, StateT.bind, liftPy, Functor.map, Except.map, Except.bind, hf]
  | ok r =>
    obtain ⟨v, nfl⟩ := r
    simp only [StateT.run] at hf
    generalize hn2 : (if Signal.subnormal ∈ addFlag Signal.inexact nfl then
      addFlag Signal.underflow (addFlag Signal.inexact nfl) else addFlag Signal.inexact nfl) = n2
    have key := raiseIfIn_run c n2 v [Signal.underflow, .subnormal, .inexact, .rounded, .clamped]
    simp only [StateT.run] at key
    by_cases ho : Signal.overflow ∈ n2
    · by_cases ht : Signal.overflow ∈ c.traps
      · simp [StateT.run, bind, StateT.bind, liftPy, Functor.map, Except.map, Except.bind, hf, hfl, hn2, ho, ht,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, throw, throwThe, MonadExceptOf.throw,
          StateT.lift, pure, Except.pure]
      · have k2 := key (addFlag .overflow fl)
        simp [StateT.run, bind, StateT.bind, liftPy, Functor.map, Except.map, Except.bind, hf, hfl, hn2, ho, ht,
          modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, Except.pure, StateT.pure] at k2 ⊢
        simp only [addFlag] at k2 ⊢
        exact k2
    · have k2 := key fl
      simp [StateT.run, bind, StateT.bind, liftPy, Functor.map, Except.map, Except.bind, hf, hfl, hn2, ho,
        pure, Except.pure, StateT.pure] at k2 ⊢
      exact k2

theorem ite_es {ε σ α : Type} (p : Prop) [Decidable p] (f g : EStateM ε σ α) (a : σ) :
    (if p then f else g) a = if p then f a else g a := by split <;> rfl

theorem isZero_inf (s : Bool) : isZero (.inf s) = false := rfl

/-- The unfolding set for `__pow__`. -/
macro "pwsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| dcsimp [powD, checkNans, decBool, PyLean.Decimal.isZero_fin', Dec.neg, isinfinity, copyNegate,
      negate, Dec.withSign, invalidMsg, invalidOut, addFlag, powSign, PyLean.Decimal.isZero_inf,
      PyLean.Decimal.ite_st, PyLean.Decimal.ite_app, PyLean.Decimal.ite_es, $xs,*])

/-- Two `match`es on the same scrutinee. -/
macro "pwclose" : tactic => `(tactic| (split <;> split <;> simp_all))

set_option hygiene false in
/-- The main path of `__pow__` once the sign of `adjusted(self)` is known (`hd`). -/
macro "pwcase" "(" bs:term ")" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  refine ⟨fun hc1 hc2 => ?_, fun hc1 hc2 => ?_, fun hnc => ?_⟩
  · first
    | (simp [hd] at hc1; done)
    | (pwsimp [hz, hbz, h1, Dec.adjusted, hlb, hd, hle, hlt, hc2, hfe, hft, $xs,*]) <;> pwclose
  · first
    | (simp [hd] at hc1; done)
    | (pwsimp [hz, hbz, h1, Dec.adjusted, hlb, hd, hle, hlt, hc2, hfe, hft, $xs,*]) <;> pwclose
  · simp [hd] at hnc
    simp only [← Int.not_le] at hnc
    cases hpe : powerExact (.fin false co e) (.fin $bs bco be) (↑c.prec + 1) with
    | error x => pwsimp [hz, hbz, h1, Dec.adjusted, hlb, hd, hle, hlt, hnc, hpe, $xs,*]
    | ok r =>
      cases r with
      | some d =>
        by_cases hI : isIntegerD (.fin $bs bco be) = true <;>
        (pwsimp [hz, hbz, h1, Dec.adjusted, hlb, hd, hle, hlt, hnc, hpe, hpx, hI, $xs,*]) <;> pwclose
      | none =>
        refine ⟨fun hcl => ?_, fun hcl hbl => ?_,
          fun hcl hbl => ⟨powRun_exists _ _ _ _ _ 4300 3 st (by omega), fun n R hr => ?_⟩⟩
        · pwsimp [hz, hbz, h1, Dec.adjusted, hlb, hd, hle, hlt, hnc, hpe, workRep, intLimit, hcl, $xs,*]
        · pwsimp [hz, hbz, h1, Dec.adjusted, hlb, hd, hle, hlt, hnc, hpe, workRep, intLimit, Nat.not_lt.2 hcl,
            hbl, $xs,*]
        · have hok := powRun_ok _ _ _ _ _ _ _ _ _ hr
          have hL := powRun_loop _ _ _ _ _ _ _ _ _ hr _ (powRun_fuel _ _ _ _ _ _ _ _ _ hr)
          simp only [EStateM.run, Bool.false_eq_true, ↓reduceIte] at hL hok
          rcases R with ⟨⟨coeff, ex⟩, s'⟩ | ⟨x, s'⟩
          · have hs := hok coeff ex s' rfl
            (pwsimp [hz, hbz, h1, Dec.adjusted, hlb, hd, hle, hlt, hnc, hpe, workRep, intLimit, Nat.not_lt.2 hcl,
              Nat.not_lt.2 hbl, hL, strLimit, Nat.not_lt.2 hs, $xs,*]) <;> pwclose
          · pwsimp [hz, hbz, h1, Dec.adjusted, hlb, hd, hle, hlt, hnc, hpe, workRep, intLimit, Nat.not_lt.2 hcl,
              Nat.not_lt.2 hbl, hL, $xs,*]))

set_option hygiene false in
/-- The main path of `__pow__` for a given sign of `other` (`bs`). -/
macro "pwmain" "(" bs:term ")" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  cases hlb : log10ExpBound (.fin false co e) with
  | error x => pwsimp [hz, hbz, h1, Dec.adjusted, hlb, $xs,*]
  | ok lb =>
    dsimp only
    by_cases hd : 0 ≤ adjustedD co e
    · pwcase ($bs) [$xs,*]
    · pwcase ($bs) [$xs,*]))

set_option maxRecDepth 100000 in
theorem powExact_proven : PowExact := by
  intro c fl st hp hpl hemax hetiny
  refine ⟨fun neg p b => ?_, fun a neg p ha => ?_, fun neg p b hb => ?_, fun a neg p ha => ?_,
    fun a bs be ha => ?_, fun a b ha hneg hz hb hbz hbi => ?_, fun s e b hb hbz => ?_,
    fun s b hb hbz hsi => ?_, fun s k bs bco be hbc hbi => ?_, fun k b hb hbz hbi => ?_,
    fun co e bneg hco h1 => ?_, fun s co e bs bco be hco hbc h1 hsi => ?_⟩
  · by_cases h : Signal.invalidOperation ∈ c.traps <;> dcsimp [powD, checkNans, fixNan_spec, h]
  · cases a with
    | nan n sg q => cases sg <;> simp_all [isnan, nanKind] <;>
        by_cases h : Signal.invalidOperation ∈ c.traps <;> dcsimp [powD, checkNans, fixNan_spec, h]
    | _ => by_cases h : Signal.invalidOperation ∈ c.traps <;> dcsimp [powD, checkNans, fixNan_spec, h]
  · cases b with
    | nan n sg q => cases sg <;> simp_all [isnan, nanKind] <;> dcsimp [powD, checkNans, fixNan_spec]
    | _ => dcsimp [powD, checkNans, fixNan_spec]
  · cases a with
    | nan n sg q => cases sg <;> simp_all [isnan, nanKind]
    | _ => dcsimp [powD, checkNans, fixNan_spec]
  · cases a with
    | nan n sg q => cases sg <;> simp_all [isnan, nanKind]
    | fin s co e =>
      by_cases h0 : co = 0
      · subst h0
        by_cases h : Signal.invalidOperation ∈ c.traps <;> pwsimp [h]
      · dcsimp [powD, checkNans, decBool, isZero_fin', h0, oneD]
    | inf s => dcsimp [powD, checkNans, decBool, isZero, oneD]
  · -- negative base, non-integral exponent
    cases b with
    | nan n sg q => simp [isnan, nanKind] at hb; cases sg <;> simp at hb
    | inf bn =>
      cases a with
      | nan n sg q => cases sg <;> simp [isnan, nanKind] at ha
      | inf s =>
        simp [Dec.neg] at hneg; subst hneg
        by_cases h : Signal.invalidOperation ∈ c.traps <;> pwsimp [h, isIntegerD]
      | fin s co e =>
        simp [Dec.neg] at hneg; subst hneg; simp [isZero_fin'] at hz
        by_cases h : Signal.invalidOperation ∈ c.traps <;> pwsimp [h, isIntegerD, hz]
    | fin bs bco be =>
      simp [isZero_fin'] at hbz
      cases a with
      | nan n sg q => cases sg <;> simp [isnan, nanKind] at ha
      | inf s =>
        simp [Dec.neg] at hneg; subst hneg
        by_cases h : Signal.invalidOperation ∈ c.traps <;> pwsimp [h, hbi, hbz]
      | fin s co e =>
        simp [Dec.neg] at hneg; subst hneg; simp [isZero_fin'] at hz
        by_cases h : Signal.invalidOperation ∈ c.traps <;> pwsimp [h, hbi, hbz, hz]
  · -- zero base
    cases b with
    | nan n sg q => simp [isnan, nanKind] at hb; cases sg <;> simp at hb
    | inf bn => cases s <;> dcsimp [powD, checkNans, decBool, isZero, isIntegerD, copyNegate, negate, Dec.withSign, Dec.neg, powSign]
    | fin bs bco be =>
      simp [isZero_fin'] at hbz
      by_cases hi : isIntegerD (.fin bs bco be) = true
      · by_cases hpar : intVal bco be % 2 = 0
        · cases s <;> pwsimp [hbz, hi, isEven_integral _ _ _ hi, hpar]
        · have hpar1 : intVal bco be % 2 = 1 := by omega
          cases s <;> pwsimp [hbz, hi, isEven_integral _ _ _ hi, hpar, hpar1]
      · have hi' : isIntegerD (.fin bs bco be) = false := by simpa using hi
        cases s <;> dcsimp [powD, checkNans, decBool, isZero_fin', hbz, hi', copyNegate, negate,
          Dec.withSign, Dec.neg, powSign]
  · -- infinite base
    cases b with
    | nan n sg q => simp [isnan, nanKind] at hb; cases sg <;> simp at hb
    | inf bn =>
      cases s
      · dcsimp [powD, checkNans, decBool, isZero, isIntegerD, copyNegate, negate, Dec.withSign, Dec.neg, powSign, isinfinity]
      · simp [isIntegerD] at hsi
    | fin bs bco be =>
      simp [isZero_fin'] at hbz
      cases s
      · pwsimp [hbz]
      · have hi := hsi rfl
        by_cases hpar : intVal bco be % 2 = 0
        · pwsimp [hbz, hi, isEven_integral _ _ _ hi, hpar]
        · have hpar1 : intVal bco be % 2 = 1 := by omega
          pwsimp [hbz, hi, isEven_integral _ _ _ hi, hpar, hpar1]
  · -- |self| == 1, integral exponent
    dsimp only
    have hk0 : (10 : Nat) ^ k ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by decide))
    have hone := cmpVal_one_pow k
    have hz10 : isZero (.fin false (10 ^ k) (-(k : Int))) = false := by simp [isZero_fin', hk0]
    have hev := isEven_integral bs bco be hbi
    have hbz : isZero (.fin bs bco be) = false := by simp [isZero_fin', hbc]
    cases bs
    · -- other > 0
      have hM := pyInt_integral false bco be hbi hbc
      have hnd : (if 0 ≤ be then numDigits bco else numDigits (intVal bco be)) ≤ numDigits bco := by
        split
        · exact Nat.le_refl _
        · exact numDigits_mono (by unfold intVal; rw [if_neg (by omega)]; exact Nat.div_le_self _ _)
      by_cases hbl : maxStrDigits < numDigits bco
      · simp only [hbl, and_self, ↓reduceIte]
        by_cases hpar : intVal bco be % 2 = 0 <;>
        cases s <;> pwsimp [hz10, hbz, hone, hbi, hev, richGt_prec c bco be c.prec hbi hpl, hbl, hpar]
      · have hM' : pyInt (.fin false bco be) = .ok (intVal bco be) := by
          rw [hM, if_neg (by omega)]; rfl
        simp only [hbl, and_false, ↓reduceIte, Bool.false_eq_true]
        by_cases hgt : (c.prec : Int) < intVal bco be
        · simp only [hgt, ↓reduceIte]
          by_cases hpar : intVal bco be % 2 = 0 <;>
          by_cases hx : -(k : Int) * c.prec < 1 - (c.prec : Int) <;>
          by_cases hr : Signal.rounded ∈ c.traps <;>
          cases s <;>
          pwsimp [hz10, hbz, hone, hbi, hev, richGt_prec c bco be c.prec hbi hpl, hbl, hM', hgt, hx, hpar,
            afterSig, raiseSig, hr]
        · simp only [hgt, ↓reduceIte]
          by_cases hpar : intVal bco be % 2 = 0 <;>
          by_cases hx : -(k : Int) * (intVal bco be : Int) < 1 - (c.prec : Int) <;>
          by_cases hr : Signal.rounded ∈ c.traps <;>
          cases s <;>
          pwsimp [hz10, hbz, hone, hbi, hev, richGt_prec c bco be c.prec hbi hpl, hbl, hM', hgt, hx, hpar,
            afterSig, raiseSig, hr]
    · have hx : ¬ (-(k : Int) * 0 < 1 - (c.prec : Int)) := by omega
      simp only [Bool.true_eq_false, false_and, ↓reduceIte, hx]
      have hp1 : ¬ (c.prec : Int) < 1 := by omega
      by_cases hpar : intVal bco be % 2 = 0 <;>
      cases s <;>
      pwsimp [hz10, hbz, hone, hbi, hev, hpar, hp1]
  · -- |self| == 1, non-integral exponent
    have hk0 : (10 : Nat) ^ k ≠ 0 := Nat.pos_iff_ne_zero.1 (Nat.pow_pos (by decide))
    have hone := cmpVal_one_pow k
    have hz10 : isZero (.fin false (10 ^ k) (-(k : Int))) = false := by simp [isZero_fin', hk0]
    cases b with
    | nan n sg q => simp [isnan, nanKind] at hb; cases sg <;> simp at hb
    | inf bn =>
      by_cases hi : Signal.inexact ∈ c.traps <;> by_cases hr : Signal.rounded ∈ c.traps <;>
        by_cases h1 : Signal.inexact ∈ fl <;> by_cases h2 : Signal.rounded ∈ fl <;>
        pwsimp [hz10, hone, isIntegerD, sigRun, hi, hr, raiseSig, h1, h2]
    | fin bs bco be =>
      simp [isZero_fin'] at hbz
      by_cases hi : Signal.inexact ∈ c.traps <;> by_cases hr : Signal.rounded ∈ c.traps <;>
        by_cases h1 : Signal.inexact ∈ fl <;> by_cases h2 : Signal.rounded ∈ fl <;>
        pwsimp [hz10, hone, hbi, hbz, sigRun, hi, hr, raiseSig, h1, h2]
  · -- other infinite
    have hz : isZero (.fin false co e) = false := by simp [isZero_fin', hco]
    cases bneg <;> by_cases ha : adjustedD co e < 0 <;> pwsimp [hz, h1, Dec.adjusted, ha] <;> omega
  · -- the main path
    dsimp only
    have hz : ∀ s', isZero (.fin s' co e) = false := by simp [isZero_fin', hco]
    have hbz : isZero (.fin bs bco be) = false := by simp [isZero_fin', hbc]
    have hfe : ∀ r, fix c (.fin r 1 (c.emax + 1)) fl = fixSpec c r 1 (c.emax + 1) fl :=
      fun r => fixExact_fin c r 1 _ fl hp (by decide)
    have hft : ∀ r, fix c (.fin r 1 (c.etiny - 1)) fl = fixSpec c r 1 (c.etiny - 1) fl :=
      fun r => fixExact_fin c r 1 _ fl hp (by decide)
    have hpx : ∀ d, powExactNonInt c d fl = exactNonIntSpec c d fl := fun d => powExactNonInt_run c d fl
    have hle := lenStr_ok _ hemax
    have hlt := lenStr_ok _ hetiny
    have hsc : s = false ∨ (s = true ∧ intVal bco be % 2 = 0) ∨ (s = true ∧ intVal bco be % 2 = 1) := by
      cases s <;> simp <;> omega
    rcases hsc with rfl | ⟨rfl, hpar⟩ | ⟨rfl, hpar⟩
    · cases bs
      · pwmain (false) []
      · pwmain (true) []
    · have hi := hsi rfl
      have hev' := isEven_integral _ bco be hi
      cases bs
      · pwmain (false) [hi, hev', hpar]
      · pwmain (true) [hi, hev', hpar]
    · have hi := hsi rfl
      have hev' := isEven_integral _ bco be hi
      cases bs
      · pwmain (false) [hi, hev', hpar]
      · pwmain (true) [hi, hev', hpar]

/-- `Decimal.__pow__(other, modulo)` (:2352-2387) for every operand: a `modulo` goes to
`_power_modulo` unchanged (its value, flags and exception; `PowerModuloExact`); without one,
`_convert_other(other)` passes a Decimal to the two-argument body (`powD`, `PowExact`), converts an
int (int/str limit), and gives `NotImplemented` for a tuple or any other object, without flags. -/
def PowDispatch : Prop :=
  ∀ (c : Ctx) (fl : List Signal) (st : List Char) (a : Dec),
    (∀ b md, dcRun (dunderPow c a b (some md)) fl st = ofPy ((powerModulo c a b md).run fl) st) ∧
    (∀ d : Dec, dcRun (dunderPow c a (.dec d) none) fl st =
      match dcRun (powD c a d) fl st with
      | .ok (r, fl') s => .ok (some r, fl') s
      | .error e s => .error e s) ∧
    (∀ n : Int, dcRun (dunderPow c a (.int n) none) fl st =
      if maxStrDigits < numDigits n.natAbs then .error (.valueError limitToStrMsg) st
      else match dcRun (powD c a (.fin (n < 0) n.natAbs 0)) fl st with
        | .ok (r, fl') s => .ok (some r, fl') s
        | .error e s => .error e s) ∧
    (∀ t : List StrErr, dcRun (dunderPow c a (.tuple t) none) fl st = .ok (none, fl) st) ∧
    (∀ s : StrErr, dcRun (dunderPow c a (.other s) none) fl st = .ok (none, fl) st)

theorem powDispatch_proven : PowDispatch := by
  intro c fl st a
  refine ⟨fun b md => ?_, fun d => ?_, fun n => ?_, fun t => ?_, fun s => ?_⟩
  · simp only [dunderPow, dcRun_liftDM]
  · dcsimp [dunderPow, convertOther]
    generalize (powD c a d fl) st = R
    rcases R with ⟨⟨r, fl'⟩, s⟩ | ⟨e, s⟩ <;> rfl
  · by_cases hn : maxStrDigits < numDigits n.natAbs
    · dcsimp [dunderPow, convertOther, pyFromInt, strLimit, hn]
    · simp only [hn, if_false]
      dcsimp [dunderPow, convertOther, pyFromInt, strLimit, hn]
      generalize (powD c a _ fl) st = R
      rcases R with ⟨⟨r, fl'⟩, s⟩ | ⟨e, s⟩ <;> rfl
  · dcsimp [dunderPow, convertOther]
  · dcsimp [dunderPow, convertOther]

/-- `a * 10^ea = b * 10^eb` over the integers (exponents of either sign). -/
def eqScaled (a : Int) (ea : Int) (b : Int) (eb : Int) : Prop :=
  a * 10 ^ (ea - min ea eb).toNat = b * 10 ^ (eb - min ea eb).toNat

/-- `y = yc * 10^ye` as `M / N` in lowest terms (`N` a divisor of a power of ten). -/
def yFrac (yc : Nat) (ye : Int) : Nat × Nat :=
  if 0 ≤ ye then (yc * 10 ^ ye.toNat, 1)
  else (yc / Nat.gcd yc (10 ^ (-ye).toNat), 10 ^ (-ye).toNat / Nat.gcd yc (10 ^ (-ye).toNat))

/-- Soundness of `_power_exact(other, p)` (:2104-2350) under its docstring preconditions (x
finite and positive, x != 1; y finite and non-zero) and `p >= 1`: a returned Decimal is
positive, has at most `p` digits, and is exactly x**y: with y = ±M/N in lowest terms,
`d**N == x**M` (y > 0) or `d**N * x**M == 1` (y < 0), in primitive integer terms.
OPEN (no proof). The loops are now in closed form (`PowerExactBody`, PowerExactBody.lean: the
stripping loops, `y` in lowest terms by gcd, Newton's loop ending at the integer `n`th root), so
what is missing is the arithmetic of each branch: `10**(X*y)` for `xc == 1`; for `y < 0`, that a
divisor of `5**e0` is a power of 5 and an `xc` with `xc & -xc == xc` a power of 2 (prime
factorisation, not in core Lean), with `_decimal_lshift_exact` exact; for `y > 0`,
`(rt**m)**N == xc**M` from `rt**N == xc`, and the ideal-exponent padding.
Smoke-tested on 3.15.2 (39,764 random operands, 3,661 exact results, 0 violations). -/
def PowerExactSound : Prop :=
  ∀ (xc : Nat) (xe : Int) (ys : Bool) (yc : Nat) (ye : Int) (p : Int) (s : Bool) (dc : Nat) (de : Int),
    0 < xc → ¬ eqScaled xc xe 1 0 → 0 < yc → 1 ≤ p →
    powerExact (.fin false xc xe) (.fin ys yc ye) p = .ok (some (.fin s dc de)) →
    s = false ∧ numDigits dc ≤ p.toNat ∧
      (if ys then eqScaled ((dc : Int) ^ (yFrac yc ye).2 * (xc : Int) ^ (yFrac yc ye).1)
          (de * (yFrac yc ye).2 + xe * (yFrac yc ye).1) 1 0
       else eqScaled ((dc : Int) ^ (yFrac yc ye).2) (de * (yFrac yc ye).2)
          ((xc : Int) ^ (yFrac yc ye).1) (xe * (yFrac yc ye).1))

end PyLean.Decimal
