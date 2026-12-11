import PyLean.Decimal.PowerProps

/-!
`Decimal.sqrt` and `Context.sqrt` (_pydecimal.py:2781-2878, :5544-5574) for every operand.

The statement replaces Newton's loop (:2846-2852) by what it computes, the integer square root
`n` of the rescaled coefficient (`n*n <= c < (n+1)*(n+1)`), and writes every other step from the
source: the `c*100**e` decomposition with `e = op.exp >> 1` and `l` base-100 digits, the rescale
to `prec+1` base-100 digits (`shift`), the exactness test, the exact rescale or the `n % 5 == 0`
nudge, `str(n)` and `_fix` on a ROUND_HALF_EVEN copy of the context. That the final rounding is
the correctly rounded square root (the comment at :2803-2818) is not proven.
-/

namespace PyLean.Decimal

open PyLean

theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a by omega)
    have e : -a * -a = a * a := by grind
    omega

/-- One Newton step from `n >= 1` never goes below the integer square root `s`:
`s <= (n + c//n) // 2` (the arithmetic-geometric mean inequality over the integers). -/
theorem newton_ge (c n s : Nat) (hn : 0 < n) (hs : s * s ≤ c) : s ≤ (n + c / n) / 2 := by
  have h1 := Nat.lt_mul_div_succ c hn
  refine Nat.le_of_not_lt fun hc => ?_
  have h2 : ((c / n : Nat) : Int) + 1 ≤ 2 * (s : Int) - n := by omega
  have h1' : (c : Int) < (n : Int) * ((c / n : Nat) + 1) := by exact_mod_cast h1
  have h3 : (n : Int) * ((c / n : Nat) + 1) ≤ (n : Int) * (2 * s - n) :=
    Int.mul_le_mul_of_nonneg_left h2 (by omega)
  have h4 : (n : Int) * (2 * s - n) + (s - n) * (s - n) = s * s := by grind
  have h5 := sq_nonneg_int ((s : Int) - n)
  have hs' : (s : Int) * s ≤ c := by exact_mod_cast hs
  omega

/-- Newton's loop of `sqrt` from any `n` with `s <= n`, `n - s` below the fuel, ends with the
integer square root `s` of `c >= 1`. -/
theorem sqrtNewton_isqrt (c s : Nat) (hs1 : s * s ≤ c) (hs2 : c < (s + 1) * (s + 1)) (hc : 1 ≤ c) :
    ∀ (k n : Nat), s ≤ n → n < s + k → sqrtNewton c k n = .ok s := by
  have hs0 : 1 ≤ s := by
    refine Nat.pos_of_ne_zero fun h => ?_
    subst h; omega
  intro k
  induction k with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    intro n h1 h2
    have hn : n ≠ 0 := by omega
    unfold sqrtNewton
    simp only [hn, ↓reduceIte]
    by_cases hq : n ≤ c / n
    · simp only [hq, ↓reduceIte]
      have hnn : n * n ≤ c := (Nat.le_div_iff_mul_le (by omega)).1 hq
      have : n ≤ s := by
        refine Nat.le_of_not_lt fun h => ?_
        have : (s + 1) * (s + 1) ≤ n * n := Nat.mul_le_mul h h
        omega
      congr 1; omega
    · simp only [hq, ↓reduceIte]
      apply ih
      · exact newton_ge c n s (by omega) hs1
      · omega

/-- `(sqrtD c d).run fl` for every context (`prec >= 1`) and operand, in source order:

* a NaN: the quiet NaN, InvalidOperation first for a signaling one; `+Infinity`: itself;
* a zero of either sign and any exponent `ex`: `_dec_from_triple(sign, '0', ex // 2)._fix(context)`
  in the caller's context: the exponent `ex // 2` (`/` on `Int` floors for the divisor 2) clamped
  into `[Etiny, Emax]` (`Etop` when `clamp`), with Clamped when it moved;
* `-Infinity` or a negative non-zero value: `_raise_error(InvalidOperation, 'sqrt(-x), x > 0')`;
* a positive coefficient over the int/str limit: `_WorkRep`'s `ValueError`;
* any other positive `co * 10**ex`: with `P = prec + 1`, `e = ex >> 1`, `C = co*10` and
  `l = len(co)//2 + 1` for an odd `ex` (`op.exp & 1`), else `C = co`, `l = (len(co)+1)//2`;
  `shift = P - l`; `C' = C * 100**shift` (exact) for `shift >= 0`, else `C // 100**-shift`
  (exact when the remainder is 0); `n` the integer square root of `C'`; if exact and
  `n*n == C'`, `N = n // 10**shift` (or `n * 10**-shift`) at exponent `e`, else `N = n`, plus 1
  when `n % 5 == 0`, at exponent `e - shift`; then `str(N)` (int/str limit) and `_fix` on a
  copy of the context with ROUND_HALF_EVEN (flags and traps shared, the caller's rounding kept).

`Context.sqrt(a)` is `a.sqrt(context=self)` for a Decimal, converts an int with `Decimal(a)` and
refuses a tuple or any other object with the formatted `TypeError`. -/
def SqrtExact : Prop :=
  ∀ (c : Ctx) (fl : List Signal), 1 ≤ c.prec →
    (∀ neg p, (sqrtD c (.nan neg true p)).run fl =
      afterSig c .invalidOperation fl (.nan neg false (p % 10 ^ nanDigits c))) ∧
    (∀ neg p, (sqrtD c (.nan neg false p)).run fl = .ok (.nan neg false (p % 10 ^ nanDigits c), fl)) ∧
    (sqrtD c (.inf false)).run fl = .ok (.inf false, fl) ∧
    (∀ neg ex,
      let e := ex / 2
      let ne := min (max e (c.emin - c.prec + 1)) (if c.clamp then c.emax - c.prec + 1 else c.emax)
      (sqrtD c (.fin neg 0 ex)).run fl =
        if ne ≠ e then sigRun c [.clamped] fl (.fin neg 0 ne) else .ok (.fin neg 0 e, fl)) ∧
    (sqrtD c (.inf true)).run fl = invalidOut c "sqrt(-x), x > 0" fl ∧
    (∀ co ex, co ≠ 0 → (sqrtD c (.fin true co ex)).run fl = invalidOut c "sqrt(-x), x > 0" fl) ∧
    (∀ co ex, co ≠ 0 → maxStrDigits < numDigits co →
      (sqrtD c (.fin false co ex)).run fl = .error (.valueError (limitToIntMsg (numDigits co)))) ∧
    (∀ co ex, co ≠ 0 → numDigits co ≤ maxStrDigits →
      let P := c.prec + 1
      let odd := decide (ex % 2 ≠ 0)
      let C := if odd then co * 10 else co
      let l := if odd then numDigits co / 2 + 1 else (numDigits co + 1) / 2
      let shift : Int := (P : Int) - l
      let C' := if 0 ≤ shift then C * 100 ^ shift.toNat else C / 100 ^ (-shift).toNat
      let exact0 := decide (0 ≤ shift) || decide (C % 100 ^ (-shift).toNat = 0)
      ∀ n : Nat, n * n ≤ C' → C' < (n + 1) * (n + 1) →
        let exact := exact0 && decide (n * n = C')
        let N := if exact then (if 0 ≤ shift then n / 10 ^ shift.toNat else n * 10 ^ (-shift).toNat)
          else if n % 5 = 0 then n + 1 else n
        let E := if exact then ex / 2 else ex / 2 - shift
        (sqrtD c (.fin false co ex)).run fl =
          if maxStrDigits < numDigits N then .error (.valueError limitToStrMsg)
          else (fix { c with rounding := .halfEven } (.fin false N E)).run fl) ∧
    (∀ d : Dec, (contextSqrt c (.dec d)).run fl = (sqrtD c d).run fl) ∧
    (∀ n : Int, (contextSqrt c (.int n)).run fl =
      if maxStrDigits < numDigits n.natAbs then .error (.valueError limitToStrMsg)
      else (sqrtD c (.fin (n < 0) n.natAbs 0)).run fl) ∧
    (∀ t : List StrErr, (contextSqrt c (.tuple t)).run fl = .error (unableExc (.tuple t))) ∧
    (∀ s : StrErr, (contextSqrt c (.other s)).run fl = .error (unableExc (.other s)))

/-- `100**(l-1) <= C < 100**l` for the base-100 decomposition of a non-zero coefficient. -/
theorem sqrt_base100 (co : Nat) (ex : Int) (hc : co ≠ 0) :
    let odd := decide (ex % 2 ≠ 0)
    let C := if odd then co * 10 else co
    let l := if odd then numDigits co / 2 + 1 else (numDigits co + 1) / 2
    1 ≤ l ∧ 100 ^ (l - 1) ≤ C ∧ C < 100 ^ l := by
  intro odd C l
  have h1 := pow_numDigits_le hc
  have h2 := lt_pow_numDigits co
  have hd := numDigits_pos co
  have h100 : ∀ k, (100 : Nat) ^ k = 10 ^ (2 * k) := fun k => by rw [Nat.pow_mul]
  simp only [C, l, odd]
  split
  · refine ⟨by omega, ?_, ?_⟩
    · rw [h100]
      calc 10 ^ (2 * (numDigits co / 2 + 1 - 1)) ≤ 10 ^ (numDigits co - 1 + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
        _ = 10 ^ (numDigits co - 1) * 10 := by rw [Nat.pow_succ]
        _ ≤ co * 10 := Nat.mul_le_mul_right _ h1
    · rw [h100]
      calc co * 10 < 10 ^ numDigits co * 10 := Nat.mul_lt_mul_of_pos_right h2 (by decide)
        _ = 10 ^ (numDigits co + 1) := by rw [Nat.pow_succ]
        _ ≤ 10 ^ (2 * (numDigits co / 2 + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  · refine ⟨by omega, ?_, ?_⟩
    · rw [h100]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
    · rw [h100]
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))

/-- The rescaled coefficient is in `[1, 100**P)`, so Newton's loop from `10**P` with fuel
`10**P + 2` finds its integer square root. -/
theorem sqrt_rescaled (C l P : Nat) (hP : 1 ≤ P) (hl : 1 ≤ l) (h1 : 100 ^ (l - 1) ≤ C) (h2 : C < 100 ^ l) :
    let shift : Int := (P : Int) - l
    let C' := if 0 ≤ shift then C * 100 ^ shift.toNat else C / 100 ^ (-shift).toNat
    1 ≤ C' ∧ C' < 10 ^ P * 10 ^ P := by
  intro shift C'
  have hsq : (10 : Nat) ^ P * 10 ^ P = 100 ^ P := by rw [← Nat.mul_pow]
  rw [hsq]
  have hpos : 0 < 100 ^ (l - 1) := Nat.pow_pos (by decide)
  simp only [C', shift]
  split
  · rename_i h
    refine ⟨Nat.mul_pos (by omega) (Nat.pow_pos (by decide)), ?_⟩
    calc C * 100 ^ ((P : Int) - l).toNat < 100 ^ l * 100 ^ ((P : Int) - l).toNat :=
          Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
      _ = 100 ^ P := by rw [← Nat.pow_add]; congr 1; omega
  · rename_i h
    have hk : (-((P : Int) - l)).toNat = l - P := by omega
    rw [hk]
    refine ⟨?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), Nat.one_mul]
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
    · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))

theorem invalidMsg_run (c : Ctx) (msg : String) (fl : List Signal) :
    (invalidMsg c msg).run fl = invalidOut c msg fl := by
  by_cases h : Signal.invalidOperation ∈ c.traps <;>
    simp [invalidMsg, invalidOut, addFlag, h, StateT.run, bind, StateT.bind, Except.bind, modify,
      modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure, StateT.pure, Except.pure, throw,
      throwThe, MonadExceptOf.throw, StateT.lift]

theorem sqrtExact_proven : SqrtExact := by
  intro c fl hp
  have hfix := fixExact_proven c fl hp
  refine ⟨fun neg p => ?_, fun neg p => ?_, ?_, fun neg ex => ?_, ?_, fun co ex hc => ?_,
    fun co ex hc hd => ?_, fun co ex hc hd => ?_, fun d => ?_, fun n => ?_, fun t => ?_, fun s => ?_⟩
  · by_cases h : Signal.invalidOperation ∈ c.traps <;>
      simp [sqrtD, isSpecial, checkNans, fixNan_spec, afterSig, addFlag, raiseSig, h, StateT.run, bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
        StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map]
  · simp [sqrtD, isSpecial, checkNans, fixNan_spec, StateT.run, bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure]
  · simp [sqrtD, isSpecial, checkNans, isinfinity, StateT.run, bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure]
  · have h := hfix.2.1 neg (ex / 2)
    simp only [sqrtD, isSpecial, Bool.false_eq_true, ↓reduceIte] at h ⊢
    exact h
  · have h := invalidMsg_run c "sqrt(-x), x > 0" fl
    simpa [sqrtD, isSpecial, checkNans, isinfinity, StateT.run, bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure] using h
  · have h := invalidMsg_run c "sqrt(-x), x > 0" fl
    simpa [sqrtD, isSpecial, hc, StateT.run, bind, StateT.bind, Except.bind, pure,
      StateT.pure, Except.pure] using h
  · simp [sqrtD, isSpecial, hc, sqrtCore, workRep, intLimit, hd, liftPy, StateT.run, bind, StateT.bind, Except.bind, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, pure,
        StateT.pure, Except.pure, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map]
  · have hb := sqrt_base100 co ex hc
    have hr := fun C l h1 h2 h3 => sqrt_rescaled C l (c.prec + 1) (by omega) h1 h2 h3
    dsimp only at hb hr ⊢
    intro n hn1 hn2
    simp only [sqrtD, isSpecial, Bool.false_eq_true, ↓reduceIte, hc, liftPy, sqrtCore, workRep,
      intLimit, Nat.not_lt.2 hd, bind, Except.bind, pure, Except.pure, StateT.bind, StateT.run,
      StateT.lift, StateT.pure]
    by_cases hodd : ex % 2 ≠ 0 <;>
      simp only [hodd, decide_true, decide_false, ↓reduceIte, Bool.false_eq_true, not_false_eq_true,
        not_true_eq_false, ne_eq] at hb hn1 hn2 ⊢
    all_goals
      obtain ⟨hl1, hC1, hC2⟩ := hb
      have hr' := hr _ _ hl1 hC1 hC2
      generalize hS : ((c.prec + 1 : Nat) : Int) - ((_ : Nat) : Int) = shift at hr' hn1 hn2 ⊢
      by_cases hsh : 0 ≤ shift <;> simp only [hsh, ↓reduceIte, ge_iff_le, decide_true, decide_false,
        Bool.true_or, Bool.false_or] at hr' hn1 hn2 ⊢
      all_goals
        obtain ⟨hR1, hR2⟩ := hr'
        have hns : n < 10 ^ (c.prec + 1) := by
          refine Nat.lt_of_not_le fun h => ?_
          have : 10 ^ (c.prec + 1) * 10 ^ (c.prec + 1) ≤ n * n := Nat.mul_le_mul h h
          omega
        have hnewton := sqrtNewton_isqrt _ n hn1 hn2 hR1 (10 ^ (c.prec + 1) + 2) (10 ^ (c.prec + 1)) (by omega) (by omega)
        simp only [hnewton, Int.sub_add_cancel]
        clear hfix hr
        repeat' split
        all_goals (try simp_all [strLimit, Ctx.halfEven, Functor.map, Except.map, -Nat.not_lt])
        all_goals (subst_vars; simp_all [strLimit, Ctx.halfEven, Functor.map, Except.map, -Nat.not_lt])
  · simp [contextSqrt, ctxUn, convertRaise, convertOther, liftPy, StateT.run, bind, StateT.bind,
      Except.bind, pure, StateT.pure, Except.pure, StateT.lift, Functor.map, Except.map]
  · by_cases hn : maxStrDigits < numDigits n.natAbs
    · simp [contextSqrt, ctxUn, convertRaise, convertOther, pyFromInt, strLimit, hn, liftPy,
        StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, StateT.lift,
        Functor.map, Except.map]
    · simp [contextSqrt, ctxUn, convertRaise, convertOther, pyFromInt, strLimit, hn, liftPy,
        StateT.run, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure, StateT.lift,
        Functor.map, Except.map]
  · simp [contextSqrt, ctxUn, convertRaise, convertOther, liftPy, StateT.run, bind, StateT.bind,
      Except.bind, pure, StateT.pure, Except.pure, StateT.lift, unableExc, Functor.map, Except.map]
  · simp [contextSqrt, ctxUn, convertRaise, convertOther, liftPy, StateT.run, bind, StateT.bind,
      Except.bind, pure, StateT.pure, Except.pure, StateT.lift, unableExc, Functor.map, Except.map]

end PyLean.Decimal
