import PyLean.Decimal.CMethods

/-!
Properties of `_decimal`'s method wrappers (CMethods.lean).
-/

namespace PyLean.Decimal

open PyLean
open PyLean.Binary64

/-! ## `dec_addstatus`, `getround`, `convert_op` -/

/-- `dec_addstatus(context, status)` (_decimal.c:610-639), for every context and status word: the
status is merged into the context's flags first, whatever follows (so a trapped signal's flag is
set even though the operation raises); nothing is raised when no bit of the status is trapped (or
`MPD_Malloc_error`); with `MPD_Malloc_error` it is `MemoryError`; otherwise the exception of the
first signal in `signal_map` order (InvalidOperation, FloatOperation, DivisionByZero, Overflow,
Underflow, Subnormal, Inexact, Rounded, Clamped) that is both trapped and in the status, and that
signal is trapped and occurred. Raising before merging, or in `_pydecimal`'s `_signals` order
(Clamped first), or for an untrapped condition fails it. -/
def DecAddStatusExact : Prop :=
  ∀ (c : CContext) (st : Status),
    (decAddStatus c st).1 = { c with status := orBits c.status st } ∧
    ((andBits st (orBits c.traps [.mallocError])).isEmpty = true → (decAddStatus c st).2 = none) ∧
    ((andBits st (orBits c.traps [.mallocError])).isEmpty = false → st.contains .mallocError = true →
      (decAddStatus c st).2 = some (.named "MemoryError" "")) ∧
    (∀ s, (andBits st (orBits c.traps [.mallocError])).isEmpty = false → st.contains .mallocError = false →
      flagsAsException (andBits c.traps st) = some s →
      (decAddStatus c st).2 = some (.named s.name "~") ∧ hasSignal c.traps s = true ∧ hasSignal st s = true ∧
      (∀ t, t ∈ signalMap.takeWhile (· ≠ s) → hasSignal (andBits c.traps st) t = false))

theorem hasSignal_and (a b : Status) (s : Signal) (h : hasSignal (andBits a b) s = true) :
    hasSignal a s = true ∧ hasSignal b s = true := by
  simp only [hasSignal, List.any_eq_true] at h ⊢
  obtain ⟨x, hx, hc⟩ := h
  simp [andBits, bit_mem] at hc
  exact ⟨⟨x, hx, by simpa using hc.1⟩, ⟨x, hx, by simpa using hc.2⟩⟩

theorem find_takeWhile {p : Signal → Bool} : ∀ (l : List Signal) (s : Signal), l.find? p = some s →
    ∀ t ∈ l.takeWhile (· ≠ s), p t = false := by
  intro l
  induction l with
  | nil => intro s _ t ht; simp at ht
  | cons x xs ih =>
    intro s h t ht
    by_cases hp : p x
    · simp only [List.find?_cons, hp] at h
      cases h
      simp [List.takeWhile_cons] at ht
    · simp only [List.find?_cons, hp] at h
      simp only [List.takeWhile_cons] at ht
      split at ht
      · rcases List.mem_cons.mp ht with rfl | ht'
        · simpa using hp
        · exact ih s h t ht'
      · simp at ht

theorem decAddStatusExact_proven : DecAddStatusExact := by
  intro c st
  refine ⟨?_, fun h => ?_, fun h hm => ?_, fun s h hm hf => ?_⟩
  · simp only [decAddStatus]
    split <;> (try split) <;> (try split) <;> rfl
  · simp [decAddStatus, h]
  · have hm' : Bit.mallocError ∈ st := by simpa using hm
    simp [decAddStatus, h, hm']
  · have hm' : Bit.mallocError ∉ st := by simpa using hm
    have hp := List.find?_some hf
    have hs := hasSignal_and _ _ s hp
    refine ⟨?_, hs.1, hs.2, find_takeWhile signalMap s hf⟩
    simp [decAddStatus, h, hm', hf]

/-- `getround` (_decimal.c:641-659): a str (subclasses included: `PyUnicode_Compare` compares
the code points and calls no `__eq__`) equal to one of the eight rounding constants is that mode
(`ROUND_UP` ... `ROUND_05UP`, by value, so an equal str built at run time works); any other str,
and any object that is not a str, raises `TypeError` with exactly the constant
`invalid_rounding_err` (_decimal.c:349-353). Accepting a non-str, refusing an equal but distinct
str, falling back to a default mode, or any other message fails it. -/
def GetRoundExact : Prop :=
  (∀ r : Rounding, getRound (.str r.name) = .ok r) ∧
  (∀ s : String, (∀ r : Rounding, s ≠ r.name) →
    getRound (.str s) = .error (.typeError 
      "valid values for rounding are:\n  [ROUND_CEILING, ROUND_FLOOR, ROUND_UP, ROUND_DOWN,\n   ROUND_HALF_UP, ROUND_HALF_DOWN, ROUND_HALF_EVEN,\n   ROUND_05UP]")) ∧
  (∀ v : CtxArg, (∀ s, v ≠ .str s) →
    getRound v = .error (.typeError 
      "valid values for rounding are:\n  [ROUND_CEILING, ROUND_FLOOR, ROUND_UP, ROUND_DOWN,\n   ROUND_HALF_UP, ROUND_HALF_DOWN, ROUND_HALF_EVEN,\n   ROUND_05UP]"))

theorem roundingOfName_none (s : String) (h : ∀ r : Rounding, s ≠ r.name) : roundingOfName s = none := by
  cases hr : roundingOfName s with
  | none => rfl
  | some r =>
    have := List.find?_some hr
    simp only [beq_iff_eq] at this
    exact absurd this.symm (h r)

theorem getRoundExact_proven : GetRoundExact := by
  refine ⟨getRound_name, fun s hs => ?_, fun v hv => ?_⟩
  · simp only [getRound, roundingOfName_none s hs, invalidRoundingErr]
  · cases v with
    | str s => exact absurd rfl (hv s)
    | _ => simp only [getRound, invalidRoundingErr]

/-- `convert_op(TYPE_ERR, ...)` against `_pydecimal`'s `_convert_other(raiseit=True)`: every operand
`_pydecimal` converts, `_decimal` converts to the same value; an int `_pydecimal` refuses (more
than 4300 digits, the int/str limit) `_decimal` still converts exactly; a tuple or any other
object is refused by both with `TypeError` (`_pydecimal`'s message formats `str()` of it, which can
raise first). `CONVERT_BINOP`'s `NotImplemented` form converts the same operands. -/
def ConvertOpExact : Prop :=
  (∀ (x : Arg) (d : Dec), convertRaise x = .ok d → convertOpRaise x = .ok d) ∧
  (∀ n : Int, convertOpRaise (.int n) = .ok (.fin (n < 0) n.natAbs 0)) ∧
  (∀ d : Dec, convertOpRaise (.dec d) = .ok d) ∧
  (∀ t, convertOpRaise (.tuple t) = .error convNotSupported ∧ ∃ e, convertRaise (.tuple t) = .error e) ∧
  (∀ s, convertOpRaise (.other s) = .error convNotSupported ∧ ∃ e, convertRaise (.other s) = .error e) ∧
  (∀ x, convertOpNI x = (match convertOpRaise x with | .ok d => some d | .error _ => none))

theorem convertOpExact_proven : ConvertOpExact := by
  refine ⟨fun x d h => ?_, fun n => rfl, fun d => rfl, fun t => ⟨rfl, _, rfl⟩, fun s => ⟨rfl, _, rfl⟩,
    fun x => by cases x <;> rfl⟩
  cases x with
  | dec d' =>
    simp [convertRaise, convertOther, bind, Except.bind, pure, Except.pure] at h
    subst h; rfl
  | int n =>
    by_cases hl : maxStrDigits < numDigits n.natAbs
    · simp [convertRaise, convertOther, pyFromInt, strLimit, hl, bind, Except.bind] at h
    · simp [convertRaise, convertOther, pyFromInt, strLimit, hl, bind, Except.bind, pure, Except.pure] at h
      subst h; rfl
  | tuple t => simp [convertRaise, convertOther, bind, Except.bind] at h
  | other s => simp [convertRaise, convertOther, bind, Except.bind] at h

/-! ## Simple `Decimal` methods: twins agree -/

theorem mpdCopyAbs_eq (d : Dec) : mpdCopyAbs d = copyAbs d := by
  cases d <;> rfl
theorem mpdCopyNegate_eq (d : Dec) : mpdCopyNegate d = copyNegate d := by
  cases d <;> rfl
theorem mpdSign_eq (d : Dec) : mpdSign d = d.neg := by
  cases d <;> rfl
theorem mpdCopySign_eq (a b : Dec) : mpdCopySign a b = copySign a b := by
  cases a <;> simp [mpdCopySign, copySign, Dec.withSign, mpdSign_eq]

/-- `adjusted()` ("Return the adjusted exponent (exp + digits - 1) of the number"), for every value:
`_decimal`'s is `_pydecimal`'s (`AdjustedExact` pins that: `e + digits - 1` for a finite value, a
zero having one digit, and 0 for an infinity or a NaN). Returning the exponent, or the digit
count, fails it. -/
def CAdjustedExact : Prop :=
  (∀ d : Dec, cAdjusted d = d.adjusted) ∧
  (∀ (n : Bool) (c : Nat) (e : Int), cAdjusted (.fin n c e) = e + numDigits c - 1) ∧
  (∀ d : Dec, isSpecial d = true → cAdjusted d = 0)

theorem cAdjustedExact_proven : CAdjustedExact := by
  refine ⟨fun d => ?_, fun n c e => rfl, fun d h => ?_⟩
  · cases d <;> rfl
  · cases d with
    | fin => simp [isSpecial] at h
    | _ => rfl

/-- `copy_abs()`, `copy_negate()` and `copy_sign(other, context=None)` of `_decimal`'s `Decimal`
and `Context.copy_abs`, `copy_negate`, `copy_sign`, `copy_decimal` (their docstrings: "Return the
absolute value", "Return the negation", "Return a copy of *self* with the sign of *other*",
"Return a copy of Decimal x"), for every operand and context: the same values as `_pydecimal`'s
`copyAbs`, `copyNegate`, `copySign` (`CopyExact` pins those: the sign cleared, flipped or taken
from the second operand, coefficient, exponent, NaN kind and payload kept); the operands are
converted by `convert_op` (`ConvertOpExact`), the first before the second; `Decimal.copy_sign`
checks its `context` argument first, and reads nothing else from it; no flag is written. Taking
the sign from the first operand, or converting the second operand first, fails it. -/
def CCopyMethodsExact : Prop :=
  (∀ d : Dec, cDecCopyAbs d = copyAbs d ∧ cDecCopyNegate d = copyNegate d) ∧
  (∀ (cur : CContext) (d : Dec) (b : Arg),
    cDecCopySign cur d b .other = .error (.typeError "optional argument must be a context") ∧
    (∀ c, cDecCopySign cur d b (.ctx c) = (convertOpRaise b).map (copySign d)) ∧
    cDecCopySign cur d b .none = (convertOpRaise b).map (copySign d)) ∧
  (∀ x : Arg, cCtxCopyAbs x = (convertOpRaise x).map copyAbs ∧
    cCtxCopyNegate x = (convertOpRaise x).map copyNegate ∧ cCtxCopyDecimal x = convertOpRaise x) ∧
  (∀ x y : Arg, cCtxCopySign x y =
    (match convertOpRaise x, convertOpRaise y with
     | .ok a, .ok b => .ok (copySign a b)
     | .error e, _ => .error e
     | .ok _, .error e => .error e))

theorem cCopyMethodsExact_proven : CCopyMethodsExact := by
  refine ⟨fun d => ⟨mpdCopyAbs_eq d, mpdCopyNegate_eq d⟩, fun cur d b => ⟨rfl, fun c => ?_, ?_⟩,
    fun x => ⟨?_, ?_, rfl⟩, fun x y => ?_⟩
  · simp only [cDecCopySign, contextCheckVA, convertOpRaise, bind, Except.bind, mpdCopySign_eq]
    cases convertOpRaise b <;> rfl
  · simp only [cDecCopySign, contextCheckVA, convertOpRaise, bind, Except.bind, mpdCopySign_eq]
    cases convertOpRaise b <;> rfl
  · simp only [cCtxCopyAbs, bind, Except.bind, mpdCopyAbs_eq]
    cases convertOpRaise x <;> rfl
  · simp only [cCtxCopyNegate, bind, Except.bind, mpdCopyNegate_eq]
    cases convertOpRaise x <;> rfl
  · simp only [cCtxCopySign, bind, Except.bind, mpdCopySign_eq]
    cases convertOpRaise x <;> cases convertOpRaise y <;> rfl

/-- The `Ctx` fields `number_class` reads. -/
def CContext.toCtx (c : CContext) : Ctx :=
  { prec := c.prec.toNat, rounding := c.round, emin := c.emin, emax := c.emax,
    capitals := c.capitals != 0, clamp := c.clamp != 0, traps := signalsAsList c.traps }

theorem mpdClass_eq (d : Dec) (c : CContext) : mpdClass d c = numberClass c.toCtx d := by
  rcases d with ⟨n, co, e⟩ | n | ⟨n, s, p⟩
  · have h := (classificationExact_proven c.toCtx (.fin n co e)).1
    rw [h]
    simp only [mpdClass, mpdIsNormal, CContext.toCtx, adjustedD]
    by_cases hc : co = 0
    · subst hc; cases n <;> simp
    · by_cases ha : e + numDigits co - 1 < c.emin
      · have : ¬ (e + (numDigits co : Int) - 1 ≥ c.emin) := by omega
        cases n <;> simp [hc, ha, this]
      · have : e + (numDigits co : Int) - 1 ≥ c.emin := by omega
        cases n <;> simp [hc, ha, this]
  · cases n <;> rfl
  · cases n <;> cases s <;> rfl

/-- `number_class(context=None)` and `Context.number_class(x)`, for every value and context: the
class `_pydecimal` gives under a context with the same `Emin` (`ClassificationExact` pins all ten
strings: sNaN, NaN, +-Infinity, +-Zero, and +-Subnormal exactly when the adjusted exponent is below
`Emin`, else +-Normal); a `context` that is not `None` or a context raises `TypeError`, `None`
reads the current one; `Context.number_class` converts `x` first. Testing against `Etiny`, or
reading the current context when one is passed, fails it. -/
def CNumberClassExact : Prop :=
  (∀ (d : Dec) (c : CContext), mpdClass d c = numberClass c.toCtx d) ∧
  (∀ (cur : CContext) (d : Dec),
    cDecNumberClass cur d .other = .error (.typeError "optional argument must be a context") ∧
    cDecNumberClass cur d .none = .ok (numberClass cur.toCtx d) ∧
    (∀ c, cDecNumberClass cur d (.ctx c) = .ok (numberClass c.toCtx d))) ∧
  (∀ (c : CContext) (x : Arg), cCtxNumberClass c x = (convertOpRaise x).map (fun d => numberClass c.toCtx d))

theorem cNumberClassExact_proven : CNumberClassExact := by
  refine ⟨mpdClass_eq, fun cur d => ⟨rfl, ?_, fun c => ?_⟩, fun c x => ?_⟩
  · simp [cDecNumberClass, contextCheckVA, mpdClass_eq, bind, Except.bind, pure, Except.pure]
  · simp [cDecNumberClass, contextCheckVA, mpdClass_eq, bind, Except.bind, pure, Except.pure]
  · simp only [cCtxNumberClass, bind, Except.bind, mpdClass_eq]
    cases convertOpRaise x <;> rfl

theorem mpdSameQuantum_eq (a b : Dec) : mpdSameQuantum a b = sameQuantum a b := by
  rcases a with ⟨_, _, _⟩ | _ | ⟨_, s1, _⟩ <;> rcases b with ⟨_, _, _⟩ | _ | ⟨_, s2, _⟩ <;>
    (try cases s1) <;> (try cases s2) <;>
    simp [mpdSameQuantum, sameQuantum, mpdIsSpecial, expOf, nanKind, isNanP, isnan, isInfinite, isinfinity]

/-- `same_quantum(other, context=None)` and `Context.same_quantum(x, y)`, for every operand and
context: `_pydecimal`'s answer (`SameQuantumExact` pins it: equal exponents for two finite values,
true for two NaNs or two infinities, false otherwise), a real `bool`; the operands converted by
`convert_op`; the `context` argument checked first and otherwise unused. Comparing values instead
of exponents, or treating an infinity like a NaN, fails it. -/
def CSameQuantumExact : Prop :=
  (∀ a b : Dec, mpdSameQuantum a b = sameQuantum a b) ∧
  (∀ (cur : CContext) (d : Dec) (b : Arg),
    cDecSameQuantum cur d b .other = .error (.typeError "optional argument must be a context") ∧
    (∀ sel, sel ≠ CtxSel.other → cDecSameQuantum cur d b sel = (convertOpRaise b).map (sameQuantum d))) ∧
  (∀ x y : Arg, cCtxSameQuantum x y =
    (match convertOpRaise x, convertOpRaise y with
     | .ok a, .ok b => .ok (sameQuantum a b)
     | .error e, _ => .error e
     | .ok _, .error e => .error e))

theorem cSameQuantumExact_proven : CSameQuantumExact := by
  refine ⟨mpdSameQuantum_eq, fun cur d b => ⟨rfl, fun sel hs => ?_⟩, fun x y => ?_⟩
  · cases sel with
    | other => exact absurd rfl hs
    | _ =>
      simp only [cDecSameQuantum, contextCheckVA, convertOpRaise, bind, Except.bind, mpdSameQuantum_eq]
      cases convertOpRaise b <;> rfl
  · simp only [cCtxSameQuantum, bind, Except.bind, mpdSameQuantum_eq]
    cases convertOpRaise x <;> cases convertOpRaise y <;> rfl

/-! ## Strings -/

theorem specialSpell_toSci (d : Dec) (h : isSpecial d = true) : specialSpell d = toSci d := by
  cases d with
  | fin => simp [isSpecial] at h
  | inf n => cases n <;> rfl
  | nan n s p => cases n <;> rfl

theorem pyStr_toSci (d : Dec) (caps : Bool) (s : List Char) (h : pyStr d caps = .ok s) :
    toSci d caps = s := by
  cases d with
  | fin neg c e =>
    rw [pyStr_fin_spell] at h
    split at h
    · cases h
    · cases h
      simp only [toSci, sciFinite_spec]
  | inf n =>
    rw [pyStr_special _ caps rfl] at h
    cases h; exact (specialSpell_toSci (.inf n) rfl).symm
  | nan n sg p =>
    rw [pyStr_special _ caps rfl] at h
    cases h; exact (specialSpell_toSci (.nan n sg p) rfl).symm

theorem pyEng_toEng (d : Dec) (caps : Bool) (s : List Char) (h : pyEng d caps = .ok s) :
    toEng d caps = s := by
  cases d with
  | fin neg c e =>
    simp only [pyEng, Dec.toPyObj, pyEngObj_num_eq] at h
    cases hl : strLimit _ with
    | error e => rw [hl] at h; cases h
    | ok u => rw [hl] at h; cases h; rfl
  | inf n => cases n <;> (simp [pyEng, pyEngObj, Dec.toPyObj] at h; subst h; rfl)
  | nan n sg p =>
    cases n <;> cases sg <;> (simp [pyEng, pyEngObj, Dec.toPyObj] at h; subst h; simp [toEng, toSci])

/-- `to_eng_string(context=None)`, `Context.to_eng_string(x)` and `Context.to_sci_string(x)`, for
every value and context: the spelling `_pydecimal` gives under the same `capitals` whenever
`_pydecimal` returns one (`EngStringExact` and decimal-repr-exact pin those spellings), and no
exception otherwise: libmpdec has no int/str limit, so a value whose printed exponent has more
than 4300 digits, where `_pydecimal` raises `ValueError`, still prints; the `context` argument of
the `Decimal` method is checked first and only its `capitals` is read; the `Context` methods
convert `x` first. Spelling with the current context's capitals when another is passed, or
raising at the int/str limit, fails it. -/
def CStringMethodsExact : Prop :=
  (∀ (d : Dec) (caps : Bool) (s : List Char), pyEng d caps = .ok s → toEng d caps = s) ∧
  (∀ (d : Dec) (caps : Bool) (s : List Char), pyStr d caps = .ok s → toSci d caps = s) ∧
  (∀ (cur : CContext) (d : Dec),
    cDecToEngString cur d .other = .error (.typeError "optional argument must be a context") ∧
    cDecToEngString cur d .none = .ok (toEng d (cur.capitals != 0)) ∧
    (∀ c, cDecToEngString cur d (.ctx c) = .ok (toEng d (c.capitals != 0)))) ∧
  (∀ (c : CContext) (x : Arg),
    cCtxToEngString c x = (convertOpRaise x).map (fun d => toEng d (c.capitals != 0)) ∧
    cCtxToSciString c x = (convertOpRaise x).map (fun d => toSci d (c.capitals != 0)))

theorem cStringMethodsExact_proven : CStringMethodsExact := by
  refine ⟨pyEng_toEng, pyStr_toSci, fun cur d => ⟨rfl, rfl, fun c => rfl⟩, fun c x => ⟨?_, ?_⟩⟩
  · simp only [cCtxToEngString, bind, Except.bind]; cases convertOpRaise x <;> rfl
  · simp only [cCtxToSciString, bind, Except.bind]; cases convertOpRaise x <;> rfl

/-! ## Wrappers around libmpdec arithmetic -/

/-- `quantize(exp, rounding=None, context=None)` (_decimal.c:5623-5666), for every libmpdec
`mpd_qquantize`, current context, operands and arguments, in source order: a `context` that is
not `None` or a context raises `TypeError('optional argument must be a context')`, nothing written;
a `rounding` other than `None` that is not a rounding constant raises `TypeError`, before `exp` is
converted; an `exp` that is not a Decimal or an int raises `TypeError`; otherwise `mpd_qquantize`
runs under a copy of the context with that rounding (or the context's own), and its status is
merged into the context passed (or the current one) and raised from there (`DecAddStatusExact`).
The rounding argument does not change the context. Writing the status to the current context
when one is passed, rounding with the context's mode when `rounding` is given, or converting `exp`
before checking `rounding` fails it. -/
def CQuantizeExact : Prop :=
  ∀ (op : MpdOp2) (cur : CContext) (self : Dec) (w : Arg) (rounding : CtxArg),
    cDecQuantize op cur self w rounding .other = (cur, .error (.typeError "optional argument must be a context")) ∧
    ∀ (sel : CtxSel) (c : CContext), contextCheckVA cur sel = .ok c →
      (∀ e, rounding ≠ .none → getRound rounding = .error e →
        cDecQuantize op cur self w rounding sel = (c, .error e)) ∧
      (∀ wk, (rounding = .none ∧ wk = c ∨ ∃ m, rounding ≠ .none ∧ getRound rounding = .ok m ∧
          wk = { c with round := m }) →
        (∀ e, convertOpRaise w = .error e → cDecQuantize op cur self w rounding sel = (c, .error e)) ∧
        (∀ b, convertOpRaise w = .ok b →
          cDecQuantize op cur self w rounding sel = addStatusR c (op wk self b).2 (op wk self b).1))

theorem workCtx_none (c : CContext) : workCtx c .none = .ok c := rfl

theorem workCtx_some (c : CContext) (r : CtxArg) (h : r ≠ .none) :
    workCtx c r = (fun m => { c with round := m }) <$> getRound r := by
  cases r <;> first | exact absurd rfl h | rfl

theorem workCtx_eq (c : CContext) (rounding : CtxArg) (wk : CContext)
    (h : rounding = .none ∧ wk = c ∨ ∃ m, rounding ≠ .none ∧ getRound rounding = .ok m ∧ wk = { c with round := m }) :
    workCtx c rounding = .ok wk := by
  rcases h with ⟨rfl, rfl⟩ | ⟨m, hr, hm, rfl⟩
  · rfl
  · rw [workCtx_some c _ hr, hm]; rfl

theorem cQuantizeExact_proven : CQuantizeExact := by
  intro op cur self w rounding
  refine ⟨rfl, fun sel c hc => ⟨fun e hr he => ?_, fun wk hwk => ⟨fun e hw => ?_, fun b hb => ?_⟩⟩⟩
  · have : workCtx c rounding = .error e := by rw [workCtx_some c _ hr, he]; rfl
    simp only [cDecQuantize, hc, this]
  · have hs : convertOpRaise (.dec self) = .ok self := rfl
    simp only [cDecQuantize, hc, workCtx_eq c rounding wk hwk, hs, hw]
  · have hs : convertOpRaise (.dec self) = .ok self := rfl
    simp only [cDecQuantize, hc, workCtx_eq c rounding wk hwk, hs, hb]

/-- `to_integral_value(rounding=None, context=None)`, `to_integral` (the same method, "kept for
compatibility") and `to_integral_exact` (_decimal.c:4106-4209), for every libmpdec rounding
function, current context and argument, in source order: the `context` check, then `rounding`
(`TypeError` for a non-constant), then the libmpdec call under the context with that rounding,
its status merged into and raised from the context passed (or the current one). `to_integral` is
`to_integral_value` with the same arguments. Using the current context when one is passed, or
ignoring `rounding`, fails it. -/
def CToIntegralExact : Prop :=
  ∀ (op : MpdOp1) (cur : CContext) (self : Dec) (rounding : CtxArg),
    (∀ sel, cDecToIntegral op cur self rounding sel = cDecToIntegralValue op cur self rounding sel) ∧
    (∀ f ∈ [cDecToIntegralValue op, cDecToIntegralExact op],
      f cur self rounding .other = (cur, .error (.typeError "optional argument must be a context")) ∧
      ∀ (sel : CtxSel) (c : CContext), contextCheckVA cur sel = .ok c →
        (∀ e, rounding ≠ .none → getRound rounding = .error e → f cur self rounding sel = (c, .error e)) ∧
        (∀ wk, (rounding = .none ∧ wk = c ∨ ∃ m, rounding ≠ .none ∧ getRound rounding = .ok m ∧
            wk = { c with round := m }) →
          f cur self rounding sel = addStatusR c (op wk self).2 (op wk self).1))

theorem cToIntegralExact_proven : CToIntegralExact := by
  intro op cur self rounding
  refine ⟨fun sel => rfl, fun f hf => ?_⟩
  have key : ∀ g, g = cDecToIntegralOp op → g cur self rounding .other =
      (cur, .error (.typeError "optional argument must be a context")) ∧
      ∀ (sel : CtxSel) (c : CContext), contextCheckVA cur sel = .ok c →
        (∀ e, rounding ≠ .none → getRound rounding = .error e → g cur self rounding sel = (c, .error e)) ∧
        (∀ wk, (rounding = .none ∧ wk = c ∨ ∃ m, rounding ≠ .none ∧ getRound rounding = .ok m ∧
            wk = { c with round := m }) →
          g cur self rounding sel = addStatusR c (op wk self).2 (op wk self).1) := by
    intro g hg
    subst hg
    refine ⟨rfl, fun sel c hc => ⟨fun e hr he => ?_, fun wk hwk => ?_⟩⟩
    · have : workCtx c rounding = .error e := by rw [workCtx_some c _ hr, he]; rfl
      simp only [cDecToIntegralOp, hc, this]
    · simp only [cDecToIntegralOp, hc, workCtx_eq c rounding wk hwk]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact key _ rfl
  · exact key _ rfl

/-- `divmod(x, y)` on `_decimal` operands (`nm_mpd_qdivmod`, _decimal.c:4626-4662) and
`Context.divmod(x, y)` (:6689-6723), for every libmpdec `mpd_qdivmod`, context and operands: the
number protocol returns `NotImplemented` (`none`) when either operand is not a Decimal or an int,
writing nothing, and `Context.divmod` raises `TypeError`, the first operand converted first;
otherwise one `mpd_qdivmod` call under the current context (the number protocol) or the context
gives the quotient and the remainder together, its status merged and raised once
(`DecAddStatusExact`). Raising `TypeError` from the number protocol (so that `__rdivmod__` is never
tried), or computing the two halves under different contexts, fails it. -/
def CDivmodExact : Prop :=
  ∀ (op : MpdOp2P) (c : CContext) (x y : Arg),
    (convertOpNI x = none → cNmDivmod op c x y = (c, .ok none)) ∧
    (∀ a, convertOpNI x = some a → convertOpNI y = none → cNmDivmod op c x y = (c, .ok none)) ∧
    (∀ a b, convertOpNI x = some a → convertOpNI y = some b →
      cNmDivmod op c x y = addStatusR c (op c a b).2 (some (op c a b).1)) ∧
    (∀ e, convertOpRaise x = .error e → cCtxDivmod op c x y = (c, .error e)) ∧
    (∀ a e, convertOpRaise x = .ok a → convertOpRaise y = .error e → cCtxDivmod op c x y = (c, .error e)) ∧
    (∀ a b, convertOpRaise x = .ok a → convertOpRaise y = .ok b →
      cCtxDivmod op c x y = addStatusR c (op c a b).2 (op c a b).1)

theorem cDivmodExact_proven : CDivmodExact := by
  intro op c x y
  refine ⟨fun h => ?_, fun a ha hb => ?_, fun a b ha hb => ?_, fun e h => ?_, fun a e ha hb => ?_,
    fun a b ha hb => ?_⟩
  · simp [cNmDivmod, h]
  · simp [cNmDivmod, ha, hb]
  · simp [cNmDivmod, ha, hb]
  · simp [cCtxDivmod, h]
  · simp [cCtxDivmod, ha, hb]
  · simp [cCtxDivmod, ha, hb]

/-- `Context.power(a, b, modulo=None)` (_decimal.c:6754-6799), for every libmpdec `mpd_qpow` and
`mpd_qpowmod`, context and operands, in source order: `a` and `b` are converted (`TypeError`
otherwise, `a` first), then `modulo` unless it is `None`; without a modulus `mpd_qpow`, with one
`mpd_qpowmod`, under the context; the status merged and raised (`DecAddStatusExact`). Converting
`modulo` before `b`, or calling `mpd_qpow` and reducing afterwards, fails it. -/
def CPowerExact : Prop :=
  ∀ (pw : MpdOp2) (pm : MpdOp3) (c : CContext) (x y : Arg) (m : Option Arg),
    (∀ e, convertOpRaise x = .error e → cCtxPower pw pm c x y m = (c, .error e)) ∧
    (∀ a e, convertOpRaise x = .ok a → convertOpRaise y = .error e → cCtxPower pw pm c x y m = (c, .error e)) ∧
    (∀ a b, convertOpRaise x = .ok a → convertOpRaise y = .ok b →
      (m = none → cCtxPower pw pm c x y m = addStatusR c (pw c a b).2 (pw c a b).1) ∧
      (∀ z e, m = some z → convertOpRaise z = .error e → cCtxPower pw pm c x y m = (c, .error e)) ∧
      (∀ z cm, m = some z → convertOpRaise z = .ok cm →
        cCtxPower pw pm c x y m = addStatusR c (pm c a b cm).2 (pm c a b cm).1))

theorem cPowerExact_proven : CPowerExact := by
  intro pw pm c x y m
  refine ⟨fun e h => ?_, fun a e ha hb => ?_, fun a b ha hb => ⟨fun hm => ?_, fun z e hm hz => ?_,
    fun z cm hm hz => ?_⟩⟩
  · simp [cCtxPower, h]
  · simp [cCtxPower, ha, hb]
  · subst hm; simp [cCtxPower, ha, hb]
  · subst hm; simp [cCtxPower, ha, hb, hz]
  · subst hm; simp [cCtxPower, ha, hb, hz]

/-- `Context._apply(x)` (_decimal.c:6984-6996 and `dec_apply`, :3151-3176), for every libmpdec
`mpd_qfinalize`, context and operand: `x` converted (`TypeError` otherwise), then rounded into the
context by `mpd_qfinalize` with the status merged and raised; the result is a `Decimal` (in
`_pydecimal` `_apply` returns its `str`). `Context.apply` is compiled only with
`EXTRA_FUNCTIONALITY`. Returning `x` unrounded fails it. -/
def CApplyExact : Prop :=
  ∀ (op : MpdOp1) (c : CContext) (x : Arg),
    (∀ e, convertOpRaise x = .error e → cCtxApply op c x = (c, .error e)) ∧
    (∀ a, convertOpRaise x = .ok a → cCtxApply op c x = addStatusR c (op c a).2 (op c a).1)

theorem cApplyExact_proven : CApplyExact := by
  intro op c x
  refine ⟨fun e h => ?_, fun a h => ?_⟩ <;> simp [cCtxApply, h]

/-- `Context.is_canonical(x)` and `Context.canonical(x)` (_decimal.c:6962-6975, :7020-7033): for a
`Decimal`, `True` and `x` itself (every `Decimal` is canonical, as in `_pydecimal`,
decimal-context-predicates-exact); anything else, an int included (unlike the other methods, no
conversion), raises `TypeError('argument must be a Decimal')` (`_pydecimal`'s messages differ:
"is_canonical requires a Decimal as an argument."). Converting an int, or returning False, fails it. -/
def CCanonicalExact : Prop :=
  (∀ d : Dec, cCtxIsCanonical (.dec d) = .ok true ∧ cCtxCanonical (.dec d) = .ok d) ∧
  (∀ x : Arg, (∀ d, x ≠ .dec d) →
    cCtxIsCanonical x = .error (.typeError "argument must be a Decimal") ∧
    cCtxCanonical x = .error (.typeError "argument must be a Decimal")) ∧
  (∀ d : Dec, cCtxIsCanonical (.dec d) = contextIsCanonical (.dec d) ∧ cCtxCanonical (.dec d) = contextCanonical (.dec d))

theorem cCanonicalExact_proven : CCanonicalExact := by
  refine ⟨fun d => ⟨rfl, rfl⟩, fun x hx => ?_, fun d => ⟨rfl, rfl⟩⟩
  cases x with
  | dec d => exact absurd rfl (hx d)
  | _ => exact ⟨rfl, rfl⟩

/-! ## `as_tuple`, `__complex__`, `__reduce__` -/

theorem toSci_int (c : Nat) : toSci (.fin false c 0) true = Nat.toDigits 10 c := by
  have hn : 0 < (Nat.toDigits 10 c).length := numDigits_pos c
  have h1 : (-6 : Int) < ((Nat.toDigits 10 c).length : Int) := by omega
  have h2 : ¬ (((Nat.toDigits 10 c).length : Int) ≤ 0) := by omega
  simp [toSci, sciFinite, h1, h2]

/-- `as_tuple()` ("Return a tuple representation of the number"), for every value: `_decimal`'s
tuple is `_pydecimal`'s (`AsTupleExactPy` pins it: the sign, the coefficient's digits as ints
reading back as the coefficient, the exponent, `(0,)` and `'F'` for an infinity, `()` for a NaN
without payload and its digits otherwise, `'n'`/`'N'`). Giving an infinity `()`, or a NaN without
payload `(0,)`, fails it. -/
def CAsTupleExact : Prop := ∀ d : Dec, cAsTuple d = asTuple d

theorem cAsTupleExact_proven : CAsTupleExact := by
  intro d
  rcases d with ⟨n, c, e⟩ | n | ⟨n, s, p⟩
  · cases n <;> simp [cAsTuple, asTuple, mpdSign, toSci_int]
  · rfl
  · by_cases hp : p = 0
    · subst hp; cases n <;> simp [cAsTuple, asTuple, mpdSign]
    · cases n <;> simp [cAsTuple, asTuple, mpdSign, hp, toSci_int]

/-- `complex(d)` for a `_decimal.Decimal` (`__complex__`, _decimal.c:5753-5772, over
`PyDec_AsFloat`, :4210-4241), for every value and current `capitals`: a signaling NaN raises
`ValueError('cannot convert signaling NaN to float')` (lower case `c`; `_pydecimal` says "Cannot"),
a quiet NaN gives the quiet NaN with its sign, an infinity the signed infinity, a finite value
`float()` of its `str()` (with the context's exponent letter, which `float()` reads either way);
the imaginary part is `+0.0`. The value is read from the slots, not through a subclass's
`__float__` or `__str__`. Dropping a NaN's sign, `-0.0` as imaginary part, or `_pydecimal`'s
message fails it. -/
def CComplexExact : Prop :=
  (∀ (caps : Bool) (d : Dec), cDecComplex caps d = (cDecAsFloat caps d).map (fun x => (x, F64.zero false))) ∧
  (∀ (caps : Bool) (neg : Bool) (p : Nat),
    cDecAsFloat caps (.nan neg true p) = .error (.valueError "cannot convert signaling NaN to float")) ∧
  (∀ (caps : Bool) (neg : Bool) (p : Nat),
    cDecAsFloat caps (.nan neg false p) = .ok (if neg then F64.qnan.neg else F64.qnan)) ∧
  (∀ (caps : Bool) (neg : Bool), cDecAsFloat caps (.inf neg) = .ok (F64.inf neg)) ∧
  (∀ (caps : Bool) (neg : Bool) (c : Nat) (e : Int),
    cDecAsFloat caps (.fin neg c e) = PyFloat_FromString (.str (cps (toSci (.fin neg c e) caps))))

theorem cComplexExact_proven : CComplexExact := by
  have hinf := fromStringInfNan_proven
  refine ⟨fun caps d => ?_, fun caps neg p => ?_, fun caps neg p => ?_, fun caps neg => ?_,
    fun caps neg c e => rfl⟩
  · unfold cDecComplex
    cases cDecAsFloat caps d <;> rfl
  · simp [cDecAsFloat, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp only [cDecAsFloat, Bool.false_eq_true, ↓reduceIte]
    cases neg
    · have := (hinf [] [] [] lowerNan (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [cps, lowerNan, toLower, bind, Except.bind] using this
    · have := (hinf [] [] [45] lowerNan (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [cps, lowerNan, toLower, bind, Except.bind] using this
  · cases neg
    · have := (hinf [] [] [] [73, 110, 102, 105, 110, 105, 116, 121] (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [cDecAsFloat, toSci, cps, lowerNan] using this
    · have := (hinf [] [] [45] [73, 110, 102, 105, 110, 105, 116, 121] (by simp) (by simp) (by simp) (by decide)).2.1
      simpa [cDecAsFloat, toSci, cps, lowerNan] using this

/-- `d.__reduce__()` for a `_decimal.Decimal` (_decimal.c:5951-5966), for every value, class and
current `capitals`: `(type(self), (str(self),))` with `str` spelled by libmpdec, which has no
int/str limit, so it never raises where `_pydecimal`'s `str` (decimal-dec-copy-exact) raises at a
4300-digit printed exponent, and agrees with it whenever that returns; with the default
capitals, `Decimal(str(d))` gives back `d` for every value within the C limits
(`StrRoundTripC`), so pickling round-trips. Returning `Decimal` for a subclass, or a
`_pydecimal`-style raising `str`, fails it. -/
def CDecReduceExact : Prop :=
  (∀ (cls : ClsId) (caps : Bool) (d : Dec), cDecReduce cls caps d = (cls, toSci d caps)) ∧
  (∀ (cls : ClsId) (caps : Bool) (d : Dec) (s : List Char), pyStr d caps = .ok s →
    cDecReduce cls caps d = (cls, s)) ∧
  (∀ (cls : ClsId) (d : Dec), InCLimits d → (∀ neg c e, d = .fin neg c e → (numDigits c : Int) + 5 ≤ mpdMaxPrec) →
    cParse (cDecReduce cls true d).2 = .ok d)

theorem cDecReduceExact_proven : CDecReduceExact := by
  refine ⟨fun cls caps d => rfl, fun cls caps d s h => ?_, fun cls d h1 h2 => strRoundTripC_proven d h1 h2⟩
  simp [cDecReduce, pyStr_toSci d caps s h]

end PyLean.Decimal
