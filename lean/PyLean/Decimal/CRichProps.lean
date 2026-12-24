import PyLean.Decimal.CRich

/-!
Properties of `_decimal`'s rich comparison, hash and number-protocol slots (CRich.lean).
-/

namespace PyLean.Decimal

open PyLean
open PyLean.Binary64

/-! ## Helpers -/

theorem decAddStatus_fst (c : CContext) (st : Status) :
    (decAddStatus c st).1 = { c with status := orBits c.status st } := by
  unfold decAddStatus
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- What `dec_addstatus` raises depends on the traps and the status only. -/
theorem decAddStatus_snd (c1 c2 : CContext) (st : Status) (h : c1.traps = c2.traps) :
    (decAddStatus c1 st).2 = (decAddStatus c2 st).2 := by
  unfold decAddStatus
  rw [h]
  by_cases h1 : (andBits st (orBits c2.traps [.mallocError])).isEmpty = true
  · simp only [h1, ↓reduceIte]
  · by_cases h2 : st.contains .mallocError = true
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
      cases flagsAsException (andBits c2.traps st) <;> rfl

theorem addStatusR_split {α : Type} (c : CContext) (st : Status) (r : α) :
    addStatusR c st r = ((decAddStatus c st).1, match (decAddStatus c st).2 with
      | none => .ok r
      | some e => .error e) := by
  unfold addStatusR
  rcases decAddStatus c st with ⟨c', o⟩
  cases o <;> rfl

theorem addStatusR_snd {α : Type} (c1 c2 : CContext) (st : Status) (r : α) (h : c1.traps = c2.traps) :
    (addStatusR c1 st r).2 = (addStatusR c2 st r).2 := by
  rw [addStatusR_split, addStatusR_split]
  simp only
  rw [decAddStatus_snd c1 c2 st h]

theorem addStatusR_status {α : Type} (c : CContext) (st : Status) (r : α) (b : Bit)
    (h : c.status.contains b = true) : (addStatusR c st r).1.status.contains b = true := by
  rw [addStatusR_split]
  simp only
  rw [decAddStatus_fst]
  show (orBits c.status st).contains b = true
  rw [contains_orBits, h]
  rfl

theorem addStatusR_traps {α : Type} (c : CContext) (st : Status) (r : α) :
    (addStatusR c st r).1.traps = c.traps := by
  rw [addStatusR_split]
  simp only
  rw [decAddStatus_fst]

theorem richFinish_snd (c1 c2 : CContext) (op : COp) (a b : Dec) (h : c1.traps = c2.traps) :
    (richFinish c1 op a b).2 = (richFinish c2 op a b).2 := by
  unfold richFinish
  rcases mpdQcmp a b with ⟨_ | o, st⟩
  · simp only
    split
    · exact addStatusR_snd _ _ _ _ h
    · rfl
  · rfl

theorem richFinish_status (c : CContext) (op : COp) (a b : Dec) (bit : Bit)
    (h : c.status.contains bit = true) : (richFinish c op a b).1.status.contains bit = true := by
  unfold richFinish
  rcases mpdQcmp a b with ⟨_ | o, st⟩
  · simp only
    split
    · exact addStatusR_status _ _ _ _ h
    · exact h
  · exact h

theorem richFinish_num (c : CContext) (op : COp) (a b : Dec) (ha : nanKind a = 0) (hb : nanKind b = 0) :
    richFinish c op a b = (c, .ok (some (op.holds (numOrder a b)))) := by
  simp [richFinish, mpdQcmp, ha, hb, cmpVal_exact a b ha hb]

theorem richFinish_nan (c : CContext) (op : COp) (a b : Dec) (h : nanKind a ≠ 0 ∨ nanKind b ≠ 0) :
    richFinish c op a b =
      (if nanKind a = 2 ∨ nanKind b = 2 ∨ op.isEqNe = false then addStatusR c [.invalidOperation] (some (op == .ne))
       else (c, .ok (some (op == .ne)))) := by
  simp only [richFinish, mpdQcmp, if_pos h]
  by_cases h2 : nanKind a = 2 ∨ nanKind b = 2 ∨ op.isEqNe = false
  · rw [if_pos h2]
    rcases h2 with h2 | h2 | h2 <;> simp [h2]
  · rw [if_neg h2]
    simp only [not_or] at h2
    obtain ⟨h2a, h2b, h2c⟩ := h2
    simp [h2a, h2b, h2c]

theorem rich_dec (cur : CContext) (v : Dec) (op : COp) (d : Dec) :
    cDecRichcompare cur v op (.dec d) = richFinish cur op v d := rfl

theorem cFromFloatExact_ok_of (c : CContext) (f : F64) (x : Dec) (hx : fromFloat f = .ok x) :
    ∃ c', (c'.traps = c.traps ∧ c'.status.contains = c.status.contains) ∧
      cFromFloatExact c (.float f) = (c', .ok x) := by
  obtain ⟨h1, h2⟩ := cFromFloatExact_float c f
  rw [hx] at h2
  refine ⟨(cFromFloatExact c (.float f)).1, ?_, ?_⟩
  · rcases h1 with h1 | h1 <;> rw [h1]
    · exact ⟨rfl, rfl⟩
    · refine ⟨rfl, ?_⟩
      funext b
      simp only [contains_orBits, List.contains_nil, Bool.or_false]
  · rw [← h2]

theorem cmpFloatTail_ok (c : CContext) (v : Dec) (f : F64) (x : Dec) (hx : fromFloat f = .ok x) :
    ∃ c', c'.traps = c.traps ∧ c'.status.contains .notImplemented = true ∧
      cmpFloatTail c v f = (c', .ok (some (v, x))) := by
  obtain ⟨c', ⟨ht, hs⟩, he⟩ := cFromFloatExact_ok_of { c with status := orBits c.status [.notImplemented] } f x hx
  refine ⟨c', ht, ?_, ?_⟩
  · rw [hs, contains_orBits]; simp
  · simp only [cmpFloatTail, he, crBind]

/-! ## `dec_richcompare` -/

/-- `dec_richcompare` over every context, value and operator, by operand kind:

* two Decimals without a NaN compare by their exact numeric order and write nothing; this is
  `_pydecimal`'s answer for `==` and `<` (`ComparisonsExact`);
* with a quiet NaN and no signaling one, `==` is False and `!=` True, nothing written;
* with a NaN under an ordering, or a signaling NaN under any operator, `InvalidOperation` is merged
  into the current context and raised when trapped, else the answer is `op == !=`;
* an int `n` (within `MPD_MAX_PREC` digits) compares as `Decimal(n)`;
* a float compares as `Decimal.from_float(f)` (exactly); under `==`/`!=` the `FloatOperation` flag
  is set and never raised; under an ordering `FloatOperation` raises when trapped (with the flag
  set), and otherwise is set too;
* a complex under `==`/`!=` is its real part as a float when its imaginary part is `0.0` or
  `-0.0`, and `NotImplemented` (nothing written) otherwise; under an ordering it is checked
  against `numbers.Rational` like any other object;
* an object for which `isinstance(w, Rational)` raises propagates that error, one that is not a
  Rational gives `NotImplemented`;
* a Rational with int `numerator` `n` and `denominator` `d`: a finite `v = ±co·10^e` compares as
  `v·d` (exactly, `±co·|d|·10^e` with the sign of `d` folded in) against `n`, so for `d > 0`
  as `v` against `n / d`; a product past `MPD_MAX_PREC` digits raises
  `ValueError('exact conversion for comparison failed')`; a special `v` is compared with `n`
  alone and the denominator is never read; an exception from reading `numerator` or `denominator`
  propagates. -/
def CRichCompareExact : Prop :=
  ∀ (cur : CContext) (v : Dec) (op : COp),
    (∀ d, nanKind v = 0 → nanKind d = 0 →
      cDecRichcompare cur v op (.dec d) = (cur, .ok (some (op.holds (numOrder v d)))) ∧
      ∀ (pc : Ctx) (fl : List Signal),
        (cDecRichcompare cur v .eq (.dec d)).2 = (Prod.fst <$> (richEq pc v (.dec d)).run fl) ∧
        (cDecRichcompare cur v .lt (.dec d)).2 = (Prod.fst <$> (richLt pc v (.dec d)).run fl)) ∧
    (∀ d, (nanKind v = 1 ∨ nanKind d = 1) → nanKind v ≠ 2 → nanKind d ≠ 2 → op.isEqNe = true →
      cDecRichcompare cur v op (.dec d) = (cur, .ok (some (op == .ne)))) ∧
    (∀ d, (nanKind v ≠ 0 ∨ nanKind d ≠ 0) → (op.isEqNe = false ∨ nanKind v = 2 ∨ nanKind d = 2) →
      cDecRichcompare cur v op (.dec d) = addStatusR cur [.invalidOperation] (some (op == .ne))) ∧
    (∀ n : Int, (numDigits n.natAbs : Int) ≤ mpdMaxPrec →
      cDecRichcompare cur v op (.int n) =
        cDecRichcompare { cur with status := orBits cur.status [] } v op (.dec (.fin (decide (n < 0)) n.natAbs 0))) ∧
    (∀ f x, fromFloat f = .ok x →
      (op.isEqNe = true ∨ cur.traps.contains .notImplemented = false →
        (cDecRichcompare cur v op (.float f)).2 = (cDecRichcompare cur v op (.dec x)).2 ∧
        (cDecRichcompare cur v op (.float f)).1.status.contains .notImplemented = true) ∧
      (op.isEqNe = false → cur.traps.contains .notImplemented = true →
        cDecRichcompare cur v op (.float f) =
          ({ cur with status := orBits cur.status [.notImplemented] }, .error (.named "FloatOperation" "~")))) ∧
    (∀ re im rv, op.isEqNe = true → F64.eq im (F64.zero false) = false →
      cDecRichcompare cur v op (.complex re im rv) = (cur, .ok none)) ∧
    (∀ re im rv, op.isEqNe = true → F64.eq im (F64.zero false) = true →
      cDecRichcompare cur v op (.complex re im rv) = cDecRichcompare cur v op (.float re)) ∧
    (∀ re im rv, op.isEqNe = false →
      cDecRichcompare cur v op (.complex re im rv) = cDecRichcompare cur v op (.other rv)) ∧
    (∀ rv ex, rv.isRational = .error ex → cDecRichcompare cur v op (.other rv) = (cur, .error ex)) ∧
    (∀ rv, rv.isRational = .ok false → cDecRichcompare cur v op (.other rv) = (cur, .ok none)) ∧
    (∀ rv ex, rv.isRational = .ok true → rv.numerator = .error ex →
      cDecRichcompare cur v op (.other rv) = (cur, .error ex)) ∧
    (∀ (s : Bool) (co : Nat) (e n d : Int) (rv : RatView), v = .fin s co e →
      rv.isRational = .ok true → rv.numerator = .ok (.int n) → rv.denominator = .ok (.int d) →
      (numDigits n.natAbs : Int) ≤ mpdMaxPrec → (numDigits d.natAbs : Int) ≤ mpdMaxPrec →
      ((numDigits (co * d.natAbs) : Int) ≤ mpdMaxPrec →
        (cDecRichcompare cur v op (.other rv)).2 =
          .ok (some (op.holds (finOrder (s != decide (d < 0)) (co * d.natAbs) e (decide (n < 0)) n.natAbs 0)))) ∧
      ((numDigits (co * d.natAbs) : Int) > mpdMaxPrec →
        (cDecRichcompare cur v op (.other rv)).2 = .error (.valueError "exact conversion for comparison failed"))) ∧
    (∀ (s : Bool) (co : Nat) (e n : Int) (rv : RatView) ex, v = .fin s co e →
      rv.isRational = .ok true → rv.numerator = .ok (.int n) → (numDigits n.natAbs : Int) ≤ mpdMaxPrec →
      rv.denominator = .error ex → (cDecRichcompare cur v op (.other rv)).2 = .error ex) ∧
    (∀ (n : Int) (rv : RatView), mpdIsSpecial v = true →
      rv.isRational = .ok true → rv.numerator = .ok (.int n) → (numDigits n.natAbs : Int) ≤ mpdMaxPrec →
      cDecRichcompare cur v op (.other rv) =
        cDecRichcompare { cur with status := orBits cur.status [] } v op (.dec (.fin (decide (n < 0)) n.natAbs 0)))

theorem holds_eq (o : Ordering) : COp.eq.holds o = decide (o = .eq) := by cases o <;> rfl
theorem holds_lt (o : Ordering) : COp.lt.holds o = decide (o = .lt) := by cases o <;> rfl

theorem cRichCompareExact_proven : CRichCompareExact := by
  intro cur v op
  refine ⟨fun d ha hb => ⟨richFinish_num cur op v d ha hb, fun pc fl => ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q1, q2, -⟩ := (comparisonsExact_proven pc v d fl).1 ha hb
    rw [rich_dec, rich_dec, richFinish_num cur _ v d ha hb, richFinish_num cur _ v d ha hb, q1, q2,
      holds_eq, holds_lt]
    exact ⟨rfl, rfl⟩
  · intro d h1 h2 h3 h4
    rw [rich_dec, richFinish_nan cur op v d (by rcases h1 with h1 | h1 <;> simp [h1])]
    rw [if_neg (by simp [h2, h3, h4])]
  · intro d h1 h2
    rw [rich_dec, richFinish_nan cur op v d h1, if_pos (by rcases h2 with h2 | h2 | h2 <;> simp [h2])]
  · intro n hn
    simp [cDecRichcompare, cConvertOpCmp, cFromLongExact_ok cur n hn, crBind]
  · intro f x hx
    obtain ⟨c', ht, hs, he⟩ := cmpFloatTail_ok cur v f x hx
    refine ⟨fun h => ?_, fun h1 h2 => ?_⟩
    · rcases h with h | h
      · have hc : cConvertOpCmp cur v (.float f) op = (c', .ok (some (v, x))) := by
          simp only [cConvertOpCmp, h, ↓reduceIte, he]
        simp only [cDecRichcompare, hc, crBind]
        exact ⟨richFinish_snd _ _ _ _ _ ht, richFinish_status _ _ _ _ _ hs⟩
      · have ha := addStatusR_single cur .notImplemented (by decide) ()
        rw [h] at ha
        obtain ⟨c'', ht', hs', he'⟩ := cmpFloatTail_ok { cur with status := orBits cur.status [.notImplemented] } v f x hx
        cases hq : op.isEqNe
        · have hc : cConvertOpCmp cur v (.float f) op = (c'', .ok (some (v, x))) := by
            simp only [cConvertOpCmp, hq, Bool.false_eq_true, ↓reduceIte, ha, he']
          simp only [cDecRichcompare, hc, crBind]
          exact ⟨richFinish_snd _ _ _ _ _ ht', richFinish_status _ _ _ _ _ hs'⟩
        · have hc : cConvertOpCmp cur v (.float f) op = (c', .ok (some (v, x))) := by
            simp only [cConvertOpCmp, hq, ↓reduceIte, he]
          simp only [cDecRichcompare, hc, crBind]
          exact ⟨richFinish_snd _ _ _ _ _ ht, richFinish_status _ _ _ _ _ hs⟩
    · have ha := addStatusR_single cur .notImplemented (by decide) ()
      rw [h2] at ha
      simp only [↓reduceIte] at ha
      simp only [cDecRichcompare, cConvertOpCmp, h1, Bool.false_eq_true, ↓reduceIte, ha, crBind]
      rfl
  · intro re im rv h1 h2
    simp [cDecRichcompare, cConvertOpCmp, h1, h2, crBind]
  · intro re im rv h1 h2
    simp [cDecRichcompare, cConvertOpCmp, h1, h2]
  · intro re im rv h1
    simp [cDecRichcompare, cConvertOpCmp, h1]
  · intro rv ex h
    cases op <;> simp [cDecRichcompare, cConvertOpCmp, cmpRatTail, h, crBind]
  · intro rv h
    cases op <;> simp [cDecRichcompare, cConvertOpCmp, cmpRatTail, h, crBind]
  · intro rv ex h1 h2
    cases op <;> simp [cDecRichcompare, cConvertOpCmp, cmpRatTail, cNumeratorAsDecimal, h1, h2, crBind]
  · intro s co e n d rv hv h1 h2 h3 hn hd
    subst hv
    have hm : ∀ c : CContext, cMultiplyByDenominator c s co e rv =
        crBind (cFromLongExact c (.int d)) fun c denom =>
          let (r, st) := mulByDenom s co e denom
          if st.isEmpty then (c, .ok r) else (c, .error (.valueError "exact conversion for comparison failed")) := by
      intro c; simp only [cMultiplyByDenominator, h3]
    have key : ∀ c : CContext, cmpRatTail c (.fin s co e) rv =
        crBind (cFromLongExact c (.int n)) fun c wd =>
          crBind (cMultiplyByDenominator c s co e rv) fun c vd => (c, .ok (some (vd, wd))) := by
      intro c; simp only [cmpRatTail, h1, cNumeratorAsDecimal, h2]
    have hconv : cConvertOpCmp cur (.fin s co e) (.other rv) op = cmpRatTail cur (.fin s co e) rv := rfl
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · simp only [cDecRichcompare, hconv, key, hm, cFromLongExact_ok _ n hn, cFromLongExact_ok _ d hd, crBind,
        mulByDenom]
      simp only [show ¬ ((numDigits (co * d.natAbs) : Int) > mpdMaxPrec) by omega, ↓reduceIte,
        List.isEmpty_nil]
      rw [richFinish_num _ _ _ _ rfl rfl]
      rfl
    · simp only [cDecRichcompare, hconv, key, hm, cFromLongExact_ok _ n hn, cFromLongExact_ok _ d hd, crBind,
        mulByDenom]
      simp only [hp, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
  · intro s co e n rv ex hv h1 h2 hn h3
    subst hv
    simp [cDecRichcompare, cConvertOpCmp, cmpRatTail, cNumeratorAsDecimal, cMultiplyByDenominator, h1, h2, h3,
      cFromLongExact_ok _ n hn, crBind]
  · intro n rv hs h1 h2 hn
    cases v with
    | fin => simp [mpdIsSpecial] at hs
    | inf neg =>
      simp [cDecRichcompare, cConvertOpCmp, cmpRatTail, cNumeratorAsDecimal, h1, h2, cFromLongExact_ok _ n hn,
        crBind]
    | nan neg sg p =>
      simp [cDecRichcompare, cConvertOpCmp, cmpRatTail, cNumeratorAsDecimal, h1, h2, cFromLongExact_ok _ n hn,
        crBind]

/-! ## `dec_hash` -/

/-- `dec_hash` over every reachable state of the object's `hash` field (-1 when the object is
made, then whatever a call stored): each call returns `_dec_hash`'s answer and leaves the field
reachable, so a value is computed once and then returned unchanged, and a signaling NaN raises
`TypeError('Cannot hash a signaling NaN value')` on every call (the field stays -1). The answers
follow the numeric hash rule of Built-in Types, "Hashing of numeric types": a finite value hashes
as the Fraction of the same value, `Decimal(n)` as the int `n`, an infinity as the float infinity
of its sign (`314159`, `-314159`), a quiet NaN by its identity; no successful answer is -1. -/
def CDecHashExact : Prop :=
  ∀ idHash : Int, idHash ≠ -1 →
    (∀ (cache : Int) (d : Dec), (cache = -1 ∨ cDecHashVal idHash d = .ok cache) →
      (cDecHash idHash cache d).2 = cDecHashVal idHash d ∧
      ((cDecHash idHash cache d).1 = -1 ∨ cDecHashVal idHash d = .ok (cDecHash idHash cache d).1)) ∧
    (∀ neg c e, cDecHashVal idHash (.fin neg c e) =
      .ok (PyLean.Fractions.hash (PyLean.Fractions.ofDecimal neg c e))) ∧
    (∀ n : Int, cDecHashVal idHash (.fin (decide (n < 0)) n.natAbs 0) = .ok (intHash n)) ∧
    (∀ x : F64, x.isInf = true → float_hash x = (cDecHashVal idHash (.inf x.sign)).toOption) ∧
    (∀ neg p, cDecHashVal idHash (.nan neg false p) = .ok idHash) ∧
    (∀ neg p, cDecHash idHash (-1) (.nan neg true p) =
      (-1, .error (.typeError "Cannot hash a signaling NaN value"))) ∧
    (∀ d h, cDecHashVal idHash d = .ok h → h ≠ -1)

theorem cDecHashExact_proven : CDecHashExact := by
  intro idHash hid
  refine ⟨fun cache d hc => ?_, fun neg c e => ?_, fun n => ?_, fun x hx => ?_, fun neg p => rfl,
    fun neg p => rfl, fun d h hd => ?_⟩
  · by_cases h1 : cache = -1
    · subst h1
      unfold cDecHash
      cases hv : cDecHashVal idHash d <;> simp
    · rcases hc with hc | hc
      · exact absurd hc h1
      · simp [cDecHash, h1, hc]
  · simp [cDecHashVal, hashConsistentC_proven.1 neg c e]
  · have h := hashConsistentC_proven.2 n
    simp only [cFromInt, bind, Except.bind] at h
    simp [cDecHashVal, h]
  · rw [(floatHashExact_proven x).2.1 hx]
    cases hs : x.sign <;> simp [cDecHashVal, cHash, hashInf, PyLean.Fractions.hashInf, Except.toOption]
  · cases d with
    | fin neg c e =>
      simp only [cDecHashVal, cHash, hashFinite, PyLean.Fractions.decimalHash, Except.ok.injEq] at hd
      rw [← hd]; split <;> omega
    | inf neg =>
      simp only [cDecHashVal, cHash, hashInf, PyLean.Fractions.hashInf, Except.ok.injEq] at hd
      rw [← hd]; cases neg <;> decide
    | nan neg sg p =>
      cases sg
      · simp only [cDecHashVal, cHash, Except.ok.injEq] at hd; rw [← hd]; exact hid
      · simp [cDecHashVal, cHash] at hd

/-! ## Number protocol -/

/-- `int(d)` (`nm_dec_as_long`): for every finite `±c·10^e` the integer `±c·10^e` when `e ≥ 0` and
`±(c // 10^-e)` otherwise (truncation toward zero, no digit limit), which is `_pydecimal`'s
`int()` whenever that has at most 4300 digits to convert; a NaN raises
`ValueError('cannot convert NaN to integer')` and an infinity
`OverflowError('cannot convert Infinity to integer')` (lower-case, unlike `_pydecimal`). -/
def CNmDecAsLongExact : Prop :=
  ∀ cur : CContext,
    (∀ neg c e, cNmDecAsLong cur (.fin neg c e) =
      .ok (let mag := if e ≥ 0 then c * 10 ^ e.toNat else c / 10 ^ e.natAbs
           if neg then -(mag : Int) else mag)) ∧
    (∀ neg c e, (if e ≥ 0 then numDigits c else max 1 ((numDigits c : Int) + e).toNat) ≤ maxStrDigits →
      cNmDecAsLong cur (.fin neg c e) = pyInt (.fin neg c e)) ∧
    (∀ neg s p, cNmDecAsLong cur (.nan neg s p) = .error (.valueError "cannot convert NaN to integer")) ∧
    (∀ neg, cNmDecAsLong cur (.inf neg) = .error (.overflowError "cannot convert Infinity to integer"))

theorem cNmDecAsLongExact_proven : CNmDecAsLongExact := by
  intro cur
  refine ⟨fun neg c e => ?_, fun neg c e hd => ?_, fun _ _ _ => rfl, fun _ => rfl⟩
  · have h := intConversionsC_proven .down neg c e
    simp only [roundSpec] at h
    simp only [cNmDecAsLong, h]
  · exact ((intTruncExact_proven neg c e).1 hd).2

/-- `bool(d)` (`nm_nonzero`): False exactly for a finite value with a zero coefficient (any sign
and exponent); NaNs and infinities are true; this is `_pydecimal`'s `__bool__` for every value. -/
def CNmNonzeroExact : Prop :=
  ∀ d : Dec, cNmNonzero d = decBool d ∧ (cNmNonzero d = false ↔ ∃ neg e, d = .fin neg 0 e)

theorem cNmNonzeroExact_proven : CNmNonzeroExact := by
  intro d
  cases d with
  | fin neg c e => cases c <;> simp [cNmNonzero, mpdIsZero, decBool, isZero]
  | inf neg => simp [cNmNonzero, mpdIsZero, decBool, isZero]
  | nan neg s p => simp [cNmNonzero, mpdIsZero, decBool, isZero]

/-- `pow(base, exp[, mod])` (`nm_mpd_qpow`), for every `mpd_qpow` and `mpd_qpowmod`:
`NotImplemented` with nothing written when the base, the exponent, or a modulus other than `None`
is not a Decimal or an int (the base checked first); otherwise one `mpd_qpow` (no modulus) or one
`mpd_qpowmod` (with the converted modulus) under the current context, its status merged and the
first trapped signal raised. -/
def CNmPowExact : Prop :=
  ∀ (pw : MpdOp2) (pm : MpdOp3) (c : CContext) (x y : Arg) (m : Option Arg),
    (convertOpNI x = none → cNmPow pw pm c x y m = (c, .ok none)) ∧
    (∀ a, convertOpNI x = some a → convertOpNI y = none → cNmPow pw pm c x y m = (c, .ok none)) ∧
    (∀ a b, convertOpNI x = some a → convertOpNI y = some b →
      cNmPow pw pm c x y none = addStatusR c (pw c a b).2 (some (pw c a b).1)) ∧
    (∀ a b z, convertOpNI x = some a → convertOpNI y = some b → convertOpNI z = none →
      cNmPow pw pm c x y (some z) = (c, .ok none)) ∧
    (∀ a b z cz, convertOpNI x = some a → convertOpNI y = some b → convertOpNI z = some cz →
      cNmPow pw pm c x y (some z) = addStatusR c (pm c a b cz).2 (some (pm c a b cz).1))

theorem cNmPowExact_proven : CNmPowExact := by
  intro pw pm c x y m
  refine ⟨fun h => ?_, fun a ha hb => ?_, fun a b ha hb => ?_, fun a b z ha hb hz => ?_,
    fun a b z cz ha hb hz => ?_⟩
  · simp [cNmPow, h]
  · simp [cNmPow, ha, hb]
  · simp [cNmPow, ha, hb]
  · simp [cNmPow, ha, hb, hz]
  · simp [cNmPow, ha, hb, hz]

/-- Open: `hash(Decimal(f)) == hash(f)` for every finite float `f` (Built-in Types, "Hashing of
numeric types"), through `dec_hash` on the exact conversion. The finite case needs the modular
inverse in `_dec_hash` joined to `_Py_HashDouble`'s mantissa loop; the infinity case is the
`x.isInf` conjunct of `CDecHashExact`. -/
def CDecHashFloat : Prop :=
  ∀ (idHash : Int) (f : F64) (x : Dec), f.isFinite = true → fromFloat f = .ok x →
    float_hash f = (cDecHashVal idHash x).toOption

end PyLean.Decimal
