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
* otherwise the result is `_dexp(c, e, prec+3k)` for the first `k = 1, 2, ...` whose coefficient
  is not `0 mod 5*10**(digits-prec-1)`, run on the `_log10_digits` cache, rounded by `_fix` with
  ROUND_HALF_EVEN (`fixSpec`) and the caller's traps and flags.

Correct rounding of the main path is not proven.
`Context.exp(a)` converts an int with `Decimal(a)` and refuses anything else with the formatted
`TypeError`. -/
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
    (∀ neg co ex, co ≠ 0 → numDigits co ≤ maxStrDigits →
      numDigits ((c.emax + 1) * 3).natAbs ≤ maxStrDigits →
      numDigits ((-c.etiny + 1) * 3).natAbs ≤ maxStrDigits →
      (neg = false → adjustedD co ex ≤ lenC ((c.emax + 1) * 3) ∧ -(c.prec : Int) ≤ adjustedD co ex) →
      (neg = true → adjustedD co ex ≤ lenC ((-c.etiny + 1) * 3) ∧ -(c.prec : Int) - 1 ≤ adjustedD co ex) →
      dcRun (expD c (.fin neg co ex)) fl st =
        match (expLoop (if neg then -(co : Int) else co) ex c.prec precFuel 3).run st with
        | .error e s => .error e s
        | .ok (coeff, exp) s =>
          if maxStrDigits < numDigits coeff.natAbs then .error (.valueError limitToStrMsg) s
          else ofPy ((fix c.halfEven (.fin false coeff.toNat exp)).run fl) s) ∧
    (∀ n : Int, dcRun (contextExp c (.int n)) fl st =
      if maxStrDigits < numDigits n.natAbs then .error (.valueError limitToStrMsg) st
      else dcRun (expD c (.fin (n < 0) n.natAbs 0)) fl st) ∧
    (∀ s : StrErr, dcRun (contextExp c (.other s)) fl st = .error (unableExc (.other s)) st)

/-- The unfolding set for `DC` computations. -/
macro "dcsimp" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp [dcRun, liftDM, liftMS, liftMSc, liftPy, ofPy, StateT.run, EStateM.run, bind,
      StateT.bind, EStateM.bind, pure, StateT.pure, EStateM.pure, Except.bind, Except.pure, Except.map,
      Functor.map, StateT.map, EStateM.map, raiseSig, modify, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, throw, throwThe, MonadExceptOf.throw, StateT.lift, afterSig, addFlag, $xs,*])

theorem lenC_pos' (n : Int) : 0 < lenC n := by
  have := numDigits_pos n.natAbs; unfold lenC; split <;> omega

theorem expExact_proven : ExpExact := by
  intro c fl st hp hemin hemax
  have hpe : 1 ≤ c.halfEven.prec := hp
  refine ⟨fun neg p => ?_, fun neg p => ?_, ?_, fun neg ex => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro neg co ex hc hd hl1 hl2 h1 h2
    cases neg
    · obtain ⟨a1, a2⟩ := h1 rfl
      dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl1]
      rw [if_neg (by omega), if_neg (by omega)]
      dcsimp [workRep, intLimit, Nat.not_lt.2 hd]
      cases h : expLoop (↑co) ex c.prec precFuel 3 st with
      | ok v s =>
        obtain ⟨coeff, exp⟩ := v
        by_cases hs : maxStrDigits < numDigits coeff.natAbs <;> dcsimp [h, strLimit, hs]
        generalize (fix c.halfEven (Dec.fin false coeff.toNat exp)) fl = R
        cases R <;> rfl
      | error e s => dcsimp [h]
    · obtain ⟨a1, a2⟩ := h2 rfl
      dcsimp [expD, checkNans, isinfinity, decBool, isZero, hc, Dec.adjusted, lenStr_ok _ hl2]
      rw [if_neg (by omega), if_neg (by omega)]
      dcsimp [workRep, intLimit, Nat.not_lt.2 hd]
      cases h : expLoop (-↑co) ex c.prec precFuel 3 st with
      | ok v s =>
        obtain ⟨coeff, exp⟩ := v
        by_cases hs : maxStrDigits < numDigits coeff.natAbs <;> dcsimp [h, strLimit, hs]
        generalize (fix c.halfEven (Dec.fin false coeff.toNat exp)) fl = R
        cases R <;> rfl
      | error e s => dcsimp [h]
  · intro n
    by_cases hn : maxStrDigits < numDigits n.natAbs
    · dcsimp [contextExp, ctxUnC, convertRaise, convertOther, pyFromInt, strLimit, hn]
    · simp only [contextExp, ctxUnC, dcRun, hn, if_false]
      dcsimp [convertRaise, convertOther, pyFromInt, strLimit, hn]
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

end PyLean.Decimal
