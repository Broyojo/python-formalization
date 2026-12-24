import PyLean.Decimal.CNewProps
import PyLean.Decimal.CSignals
import PyLean.Decimal.ContextProps
import PyLean.Decimal.RoundTrip
import PyLean.Decimal.Diff

/-!
Whole-body statements for `_decimal`'s signal words, context templates, `_dec_settriple` and the
constructors (Modules/_decimal/_decimal.c, CPython 3.15.2), each quantified so that the wrong
functions named in its docstring fail.
-/

namespace PyLean.Decimal

open PyLean
open PyLean.Binary64

/-! ## `flags_as_exception` -/

theorem find?_some_iff_takeWhile (p : Signal → Bool) (s : Signal) : ∀ l : List Signal, l.Nodup →
    (l.find? p = some s ↔ s ∈ l ∧ p s = true ∧ ∀ t ∈ l.takeWhile (· ≠ s), p t = false)
  | [], _ => by simp
  | x :: xs, hn => by
    have hx : x ∉ xs := (List.nodup_cons.1 hn).1
    have ih := find?_some_iff_takeWhile p s xs (List.nodup_cons.1 hn).2
    by_cases e : x = s
    · subst e
      have htw : (x :: xs).takeWhile (fun t => decide (t ≠ x)) = [] := by simp
      rw [htw, List.find?_cons]
      cases hp : p x
      · simp only [List.mem_cons, true_or, Bool.false_eq_true, false_and, and_false, iff_false]
        intro h
        exact hx (List.mem_of_find?_eq_some h)
      · simp
    · have htw : (x :: xs).takeWhile (fun t => decide (t ≠ s)) = x :: xs.takeWhile (fun t => decide (t ≠ s)) := by
        simp [e]
      rw [htw, List.find?_cons]
      cases hp : p x
      · simp only [ih, List.forall_mem_cons, hp, true_and]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨List.mem_cons_of_mem _ h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          rcases List.mem_cons.1 h1 with h1 | h1
          · exact absurd h1.symm e
          · exact ⟨h1, h2, h3⟩
      · simp [hp, e]

/-- `flags_as_exception(state, flags)` (_decimal.c:418-430), for every status word: the result is
the first row of `signal_map` (_decimal.c:290-300: InvalidOperation, FloatOperation,
DivisionByZero, Overflow, Underflow, Subnormal, Inexact, Rounded, Clamped) whose flag meets the
word, exactly: `s` is returned iff `s` meets the word and no earlier row does. A word meeting no
row is `RuntimeError('internal error in flags_as_exception')` (`INTERNAL_ERROR_PTR`, :409-410,
`runtime_error_ptr`, :403-408). Smoke-tested on 3.15.2 with the C `_decimal`: with traps
`[Overflow, Inexact, Rounded]`, `create_decimal('1E+10')` under `Emax=5, prec=3` raises `Overflow`;
with traps `[Inexact, Rounded]` it raises `Inexact`. Wrong functions that fail: the last matching
row (`Rounded` for `Overflow|Inexact|Rounded`), the signal of the lowest bit set (`Clamped` first in
bit order), always `InvalidOperation`, `None` for a non-empty word. -/
def CFlagsAsExceptionFirst : Prop :=
  (∀ (st : Status) (s : Signal), flagsAsExceptionC st = .ok s ↔
    hasSignal st s = true ∧ ∀ t ∈ signalMap.takeWhile (· ≠ s), hasSignal st t = false) ∧
  (∀ st : Status, (∀ s, hasSignal st s = false) →
    flagsAsExceptionC st = .error (.named "RuntimeError" "internal error in flags_as_exception")) ∧
  flagsAsExceptionC [.inexact, .overflow, .rounded] = .ok .overflow ∧
  flagsAsExceptionC [.inexact, .rounded] = .ok .inexact

theorem cFlagsAsExceptionFirst_proven : CFlagsAsExceptionFirst := by
  refine ⟨fun st s => ?_, fun st h => ?_, by decide, by decide⟩
  · have key := find?_some_iff_takeWhile (hasSignal st) s signalMap signalMap_nodup
    unfold flagsAsExceptionC flagsAsException
    cases hf : signalMap.find? (hasSignal st) with
    | none =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro h1 h2
      have := key.2 ⟨signal_mem_map s, h1, h2⟩
      rw [hf] at this; cases this
    | some t =>
      rw [hf] at key
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl; exact ⟨(key.1 rfl).2.1, (key.1 rfl).2.2⟩
      · rintro ⟨h1, h2⟩; exact (Option.some.inj (key.2 ⟨signal_mem_map s, h1, h2⟩)).symm ▸ rfl
  · have : signalMap.find? (hasSignal st) = none := List.find?_eq_none.2 (fun x _ => by simp [h x])
    simp [flagsAsExceptionC, flagsAsException, this]

/-! ## `flags_as_list` -/

/-- The order `flags_as_list` emits: the `cond_map` rows (_decimal.c:303-313, without the
`EXTRA_FUNCTIONALITY` row), then `signal_map+1` (:290-300). -/
def flagsListOrder : List String :=
  ["InvalidOperation", "ConversionSyntax", "DivisionImpossible", "DivisionUndefined", "InvalidContext",
   "FloatOperation", "DivisionByZero", "Overflow", "Underflow", "Subnormal", "Inexact", "Rounded", "Clamped"]

theorem signal_mem_drop (s : Signal) : s ∈ signalMap.drop 1 ↔ s ≠ .invalidOperation := by
  cases s <;> decide

/-- `flags_as_list(state, flags)` (_decimal.c:448-478), the list a trapped signal's exception
carries, for every status word: an element is a `cond_map` condition whose own bit is set
(`InvalidOperation` for `MPD_Invalid_operation`, `ConversionSyntax`, `DivisionImpossible`,
`DivisionUndefined`, `InvalidContext`; no row for `MPD_Fpu_error` or `MPD_Malloc_error`) or a
signal after `InvalidOperation` whose flag meets the word, and the list is a sublist of the fixed
order `flagsListOrder` (conditions first, then signal order). A sublist of a duplicate-free list is
fixed by its members, so this is the full output for each of the 2^15 words. Smoke-tested on 3.15.2
with the C `_decimal`: traps `[Overflow, Inexact, Rounded]`, `create_decimal('1E+10')` under
`Emax=5, prec=3` raises with args `([Overflow, Inexact, Rounded],)`. Wrong functions that fail:
reordering or dropping entries when several signals are set, listing `InvalidOperation` once per
bit (`ieeeInvalid` gives each condition once and no `FpuError`), `_pydecimal`'s `Clamped`-first
order, listing `InvalidOperation` as a signal for `MPD_Division_undefined`. -/
def CFlagsAsListExact : Prop :=
  (∀ st : Status, (flagsAsList st).Sublist flagsListOrder ∧
    ∀ n : String, n ∈ flagsAsList st ↔
      ((n = "InvalidOperation" ∧ Bit.invalidOperation ∈ st) ∨ (n = "ConversionSyntax" ∧ Bit.conversionSyntax ∈ st) ∨
       (n = "DivisionImpossible" ∧ Bit.divisionImpossible ∈ st) ∨
       (n = "DivisionUndefined" ∧ Bit.divisionUndefined ∈ st) ∨ (n = "InvalidContext" ∧ Bit.invalidContext ∈ st)) ∨
      ∃ s : Signal, s ≠ .invalidOperation ∧ hasSignal st s = true ∧ s.name = n) ∧
  flagsListOrder.Nodup ∧
  flagsAsList [.inexact, .overflow, .rounded] = ["Overflow", "Inexact", "Rounded"] ∧
  flagsAsList allBits = flagsListOrder

theorem cFlagsAsListExact_proven : CFlagsAsListExact := by
  refine ⟨fun st => ⟨?_, fun n => ?_⟩, by decide, by decide, by decide⟩
  · have h1 : ((condMap.filter (fun p => st.contains p.1)).map (·.2)).Sublist (condMap.map (·.2)) :=
      List.filter_sublist.map _
    have h2 : (((signalMap.drop 1).filter (hasSignal st)).map Signal.name).Sublist
        ((signalMap.drop 1).map Signal.name) := List.filter_sublist.map _
    have := h1.append h2
    exact this
  · simp only [flagsAsList, List.mem_append, List.mem_map, List.mem_filter, condMap, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro (⟨p, ⟨hp, hc⟩, rfl⟩ | ⟨s, ⟨hs, hh⟩, rfl⟩)
      · left
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp_all
      · exact Or.inr ⟨s, (signal_mem_drop s).1 hs, hh, rfl⟩
    · rintro (h | ⟨s, hs, hh, rfl⟩)
      · left
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp_all
      · exact Or.inr ⟨s, ⟨(signal_mem_drop s).2 hs, hh⟩, rfl⟩

/-! ## `list_as_flags` and the list setters -/

theorem listAsFlags_bits : ∀ l : List SigKey, (∀ k ∈ l, k.isSig = true) →
    ∃ st, listAsFlags l = .ok st ∧ ∀ b : Bit, b ∈ st ↔ ∃ s, SigKey.sig s ∈ l ∧ b ∈ s.flagBits
  | [], _ => ⟨[], rfl, fun b => by simp⟩
  | k :: rest, h => by
    obtain ⟨st, hst, hb⟩ := listAsFlags_bits rest (fun k hk => h k (List.mem_cons_of_mem _ hk))
    cases k with
    | other => exact absurd (h _ (List.mem_cons_self ..)) (by simp [SigKey.isSig])
    | sig t =>
      refine ⟨orBits t.flagBits st, ?_, fun b => ?_⟩
      · simp only [listAsFlags, exceptionAsFlag, hst, bind, Except.bind, pure, Except.pure]
      · rw [mem_or, hb]
        constructor
        · rintro (h1 | ⟨s, hs, h2⟩)
          · exact ⟨t, List.mem_cons_self .., h1⟩
          · exact ⟨s, List.mem_cons_of_mem _ hs, h2⟩
        · rintro ⟨s, hs, h2⟩
          rcases List.mem_cons.1 hs with e | e
          · cases e; exact Or.inl h2
          · exact Or.inr ⟨s, e, h2⟩

/-- `list_as_flags(state, list)` (_decimal.c:503-524) and the list setters `context_settraps_list`
(:1144-1161) and `context_setstatus_list` (:1209-1227), for every context and every list of signal
classes: the new word holds a condition bit exactly when some listed signal's `signal_map` flag
holds it, so `InvalidOperation` sets all seven bits of `MPD_IEEE_Invalid_operation`
(libmpdec/mpdecimal.h:274-280), as C's `flags |= x` does; only the named word changes. After
`Context(traps=[InvalidOperation])` a `ConversionSyntax` status is trapped and raised as
`InvalidOperation`. A list with a non-signal element is the `KeyError` (`CSignalListsExact`,
`CSetWordExact`). Smoke-tested on 3.15.2 with the C `_decimal`:
`Context(traps=[InvalidOperation]).create_decimal('x')` raises `InvalidOperation` with args
`([ConversionSyntax],)`; `c2.traps = c1.flags` after `c1` flagged ConversionSyntax makes
`c2.create_decimal('y')` raise. Wrong functions that fail: storing only `MPD_Invalid_operation` for
`InvalidOperation` (ConversionSyntax then not trapped), OR-ing into the old word, setting `status`
for `traps`, dropping the last element. -/
def CListAsFlagsBits : Prop :=
  (∀ l : List SigKey, (∀ k ∈ l, k.isSig = true) →
    ∃ st, listAsFlags l = .ok st ∧ ∀ b : Bit, b ∈ st ↔ ∃ s, SigKey.sig s ∈ l ∧ b ∈ s.flagBits) ∧
  (∀ (c : CContext) (l : List SigKey), (∀ k ∈ l, k.isSig = true) →
    (∃ st, contextSettrapsList c l = .ok { c with traps := st } ∧
      ∀ b : Bit, b ∈ st ↔ ∃ s, SigKey.sig s ∈ l ∧ b ∈ s.flagBits) ∧
    (∃ st, contextSetstatusList c l = .ok { c with status := st } ∧
      ∀ b : Bit, b ∈ st ↔ ∃ s, SigKey.sig s ∈ l ∧ b ∈ s.flagBits)) ∧
  (∀ c : CContext, ∃ c', contextSettrapsList c [.sig .invalidOperation] = .ok c' ∧
    (∀ b ∈ ieeeInvalid, b ∈ c'.traps) ∧
    ∀ (α : Type) (r : α), (addStatusR c' [.conversionSyntax] r).2 = .error (.named "InvalidOperation" "~"))

theorem cListAsFlagsBits_proven : CListAsFlagsBits := by
  refine ⟨listAsFlags_bits, fun c l hl => ?_, fun c => ?_⟩
  · obtain ⟨st, hst, hb⟩ := listAsFlags_bits l hl
    exact ⟨⟨st, by simp [contextSettrapsList, hst, bind, Except.bind, pure, Except.pure], hb⟩,
      ⟨st, by simp [contextSetstatusList, hst, bind, Except.bind, pure, Except.pure], hb⟩⟩
  · have ho : orBits Signal.invalidOperation.flagBits [] = ieeeInvalid := by decide
    refine ⟨{ c with traps := ieeeInvalid }, ?_, fun b hb => hb, fun α r => ?_⟩
    · simp [contextSettrapsList, listAsFlags, exceptionAsFlag, ho, bind, Except.bind, pure, Except.pure]
    rw [addStatusR_single _ .conversionSyntax (by decide) r]
    rfl

/-! ## The `BasicContext` and `ExtendedContext` templates -/

/-- The arguments `_pydecimal` builds `BasicContext` from (_pydecimal.py:6172-6176). -/
def pyBasicArgs : CtxInit :=
  { prec := .int 9, rounding := .str "ROUND_HALF_UP"
    traps := .list [.sig .divisionByZero, .sig .overflow, .sig .invalidOperation, .sig .clamped, .sig .underflow]
    flags := .list [] }

/-- The arguments `_pydecimal` builds `ExtendedContext` from (_pydecimal.py:6178-6182). -/
def pyExtendedArgs : CtxInit :=
  { prec := .int 9, rounding := .str "ROUND_HALF_EVEN", traps := .list [], flags := .list [] }

/-- `init_basic_context` (_decimal.c:1601-1612) and `init_extended_context` (:1614-1624) as effects
on a context object, for every prior state of it: each overwrites the whole context, so the result
does not depend on it, and it equals what C's own `Context(...)` constructor (`context_new` and
`context_init`, :1435-1567, with the import-time template `dflt_ctx`) builds from the arguments
`_pydecimal` defines its templates with (_pydecimal.py:6172-6176, :6178-6182), so the twins'
templates agree. The observable attributes: `rounding` reads `ROUND_HALF_UP`/`ROUND_HALF_EVEN`,
and `repr` prints prec 9, Emin -999999, Emax 999999, capitals 1, clamp 0, no flags, and the traps
`[Clamped, InvalidOperation, DivisionByZero, Overflow, Underflow]`/`[]`. Smoke-tested on 3.15.2 with
the C `_decimal`: `repr(BasicContext)` and `repr(Context(prec=9, rounding=ROUND_HALF_UP,
traps=[DivisionByZero, Overflow, InvalidOperation, Clamped, Underflow], flags=[]))` are the same
string, as are the `ExtendedContext` pair. Wrong functions that fail: `traps = Underflow|Clamped`
(no OR with the default traps), `ROUND_HALF_EVEN` in `BasicContext`, keeping the object's previous
`status` or `capitals`, prec 28, trapping `Inexact`, leaving `ExtendedContext`'s traps at the
default. -/
def CTemplatesExact : Prop :=
  (∀ v : CContext, initBasicContext v = basicContextC ∧ initExtendedContext v = extendedContextC) ∧
  (∀ v : CContext, cContextCall dfltCtx pyBasicArgs = .ok (initBasicContext v)) ∧
  (∀ v : CContext, cContextCall dfltCtx pyExtendedArgs = .ok (initExtendedContext v)) ∧
  contextGetround basicContextC = "ROUND_HALF_UP" ∧ contextGetround extendedContextC = "ROUND_HALF_EVEN" ∧
  contextReprC basicContextC = "Context(prec=9, rounding=ROUND_HALF_UP, Emin=-999999, Emax=999999, capitals=1, clamp=0, flags=[], traps=[Clamped, InvalidOperation, DivisionByZero, Overflow, Underflow])" ∧
  contextReprC extendedContextC = "Context(prec=9, rounding=ROUND_HALF_EVEN, Emin=-999999, Emax=999999, capitals=1, clamp=0, flags=[], traps=[])"

set_option maxRecDepth 100000 in
theorem cTemplatesExact_proven : CTemplatesExact := by
  refine ⟨fun v => ⟨rfl, rfl⟩, fun v => ?_, fun v => ?_, rfl, rfl, by decide +kernel, by decide +kernel⟩
  · show cContextCall dfltCtx pyBasicArgs = .ok basicContextC
    decide +kernel
  · show cContextCall dfltCtx pyExtendedArgs = .ok extendedContextC
    decide +kernel

/-! ## `_dec_settriple` -/

/-- `_dec_settriple(dec, sign, v, exp)` (_decimal.c:2419-2438, `CONFIG_64`), for every prior `mpd_t`
state, sign `MPD_POS`/`MPD_NEG` (the precondition: its two callers pass `MPD_POS`), coefficient
word and exponent: the result holds the value `(-1)**sign * v * 10**exp`, one word, `digits` the
number of decimal digits of `v` (1 for 0), the low flags exactly `sign` (no special bit), and its
memory flags unchanged. Through its callers, `Decimal.imag` (`dec_imag`, :6011-6024) is `0` and
`_dec_mpd_radix` (:5157-5169) is `Decimal(10)`, `_pydecimal`'s `radix()` (`radixD`). Smoke-tested on
3.15.2 with the C `_decimal`: `Decimal(5).radix()` is `Decimal('10')`, `Decimal('-1.5').imag` is
`Decimal('0')`. Wrong functions that fail: ignoring `v` or `exp`, keeping the old exponent or
length, leaving `digits` at 0, setting the sign bit for `MPD_POS`, clearing the memory flags. -/
def CSettripleExact : Prop :=
  (∀ (m : MpdWords) (sign v : Nat) (exp : Int), (sign = 0 ∨ sign = 1) →
    (decSettriple m sign v exp).toDec = .fin (sign = 1) v exp ∧
    (decSettriple m sign v exp).digits = numDigits v ∧
    (decSettriple m sign v exp).len = 1 ∧
    (decSettriple m sign v exp).sgn = sign ∧
    (decSettriple m sign v exp).exp = exp ∧
    (decSettriple m sign v exp).mem = m.mem) ∧
  (∀ d : Dec, cDecImag d = .new decimalCls (.fin false 0 0)) ∧
  cDecMpdRadix = radixD ∧ numDigits 10 = 2 ∧ numDigits 0 = 1

theorem cSettripleExact_proven : CSettripleExact := by
  refine ⟨fun m sign v exp hs => ?_, fun d => rfl, rfl, by decide, by decide⟩
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · rcases hs with rfl | rfl <;>
      simp [decSettriple, mpdSetFlags, mpdSetdigits, MpdWords.toDec, wordsValue]
  · simp [decSettriple, mpdSetFlags, mpdSetdigits]

/-! ## Strings in `create_decimal` -/

theorem mpdPayloadL_not_fin (lim : Int) (neg sig : Bool) (r : List Char) (a : Bool) (co n : Nat) (e : Int) :
    mpdPayloadL lim neg sig r ≠ .fin a co n e := by
  unfold mpdPayloadL
  split
  · simp
  · split
    · simp
    · split <;> simp

theorem mpdSetStringL_fin_lim (lim lim' : Int) (s : List Char) (neg : Bool) (co n : Nat) (e : Int)
    (h : mpdSetStringL lim s = .fin neg co n e) : mpdSetStringL lim' s = .fin neg co n e := by
  unfold mpdSetStringL mpdBodyL at *
  simp only at *
  cases h1 : strneq "nan".toList (expSign s).2 false with
  | some r => simp only [h1] at h; exact absurd h (mpdPayloadL_not_fin _ _ _ _ _ _ _ _)
  | none =>
    cases h2 : strneq "snan".toList (expSign s).2 false with
    | some r => simp only [h1, h2] at h; exact absurd h (mpdPayloadL_not_fin _ _ _ _ _ _ _ _)
    | none => simp only [h1, h2] at h ⊢; exact h

/-- `Context.create_decimal(s)` for a str `s` (`_decimal_Context_create_decimal_impl`,
_decimal.c:3302-3307; `PyDec_FromObject`, :3216-3262; `PyDecType_FromUnicode`, :2382-2397;
`PyDecType_FromCString`, :2327-2346), for every rounding function `fin` (`mpd_qfinalize` under the
context), context and ASCII string (code points 1..127, which `numeric_as_ascii(u, 0, 0)` copies
unchanged): the text is parsed by `mpd_qset_string` with the NaN-payload limit `prec - clamp`; a
finite parse `(neg, co, e)` is `fin` of that value under the context, its status merged and raised
when trapped; a syntax error is the positive NaN with `ConversionSyntax` (raised as
`InvalidOperation` when trapped); an infinity is returned unrounded with no status; a NaN without
payload is kept, one with a payload goes through `fin`. So for an ordinary numeric string without
spaces or underscores, `create_decimal(s)` is `Decimal(s)` (`cParse`) rounded to the context.
Concretely, under `prec=3` (with `_pydecimal`'s `_fix` as `fin`, the difftest instance)
`create_decimal('1.23456')` is `Decimal('1.23')` with `Inexact` and `Rounded` set. Smoke-tested
on 3.15.2 with the C `_decimal`: `Context(prec=3).create_decimal('1.23456')` is `Decimal('1.23')`,
flags `Inexact` and `Rounded`; `create_decimal('12345')` is `Decimal('1.23E+4')`. Wrong functions
that fail: never rounding (`Decimal()`'s exact parse), rounding an infinity, the payload limit of
`mpd_maxcontext`, stripping whitespace. -/
def CCreateDecimalStr : Prop :=
  (∀ (fin : MpdOp1) (c : CContext) (s : List Char), (∀ ch ∈ s, 0 < ch.toNat ∧ ch.toNat ≤ 127) →
    (∀ neg co n e, mpdSetStringL (c.prec - c.clamp) s = .fin neg co n e →
      cCreateDecimal fin c (.str s) = (let (d, st) := fin c (.fin neg co e); addStatusR c st d)) ∧
    (mpdSetStringL (c.prec - c.clamp) s = .syntax →
      cCreateDecimal fin c (.str s) = ({ c with status := orBits c.status [.conversionSyntax] },
        if c.traps.contains .conversionSyntax then .error (.named "InvalidOperation" "~") else .ok nanPos)) ∧
    (∀ neg, mpdSetStringL (c.prec - c.clamp) s = .inf neg →
      cCreateDecimal fin c (.str s) = ({ c with status := orBits c.status [] }, .ok (.inf neg))) ∧
    (∀ neg sig p, mpdSetStringL (c.prec - c.clamp) s = .nan neg sig p 0 →
      cCreateDecimal fin c (.str s) = ({ c with status := orBits c.status [] }, .ok (.nan neg sig 0))) ∧
    (∀ neg sig p k, mpdSetStringL (c.prec - c.clamp) s = .nan neg sig p (k + 1) →
      cCreateDecimal fin c (.str s) = (let (d, st) := fin c (.nan neg sig p); addStatusR c st d))) ∧
  (∀ (fin : MpdOp1) (c : CContext) (s : List Char) (neg : Bool) (co : Nat) (e : Int),
    (∀ ch ∈ s, Plain ch) → cParse s = .ok (.fin neg co e) →
      cCreateDecimal fin c (.str s) = (let (d, st) := fin c (.fin neg co e); addStatusR c st d)) ∧
  cCreateDecimal finFix { dfltCtx with prec := 3 } (.str "1.23456".toList) =
    ({ dfltCtx with prec := 3, status := orBits [] [.inexact, .rounded] }, .ok (.fin false 123 (-2)))

theorem numericAsAsciiG_ff_ascii (s : List Char) (h : ∀ ch ∈ s, 0 < ch.toNat ∧ ch.toNat ≤ 127) :
    numericAsAsciiG false false s = s := by
  have : ∀ acc, numericAsAsciiG.go false acc s = some (acc.reverse ++ s) := by
    induction s with
    | nil => intro acc; simp [numericAsAsciiG.go]
    | cons x xs ih =>
      intro acc
      have hx := h x (by simp)
      simp only [numericAsAsciiG.go, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [if_pos hx, ih (fun c hc => h c (by simp [hc]))]
      simp
  simp [numericAsAsciiG, this]

set_option maxRecDepth 100000 in
theorem cCreateDecimalStr_proven : CCreateDecimalStr := by
  refine ⟨fun fin c s hs => ?_, fun fin c s neg co e hp hc => ?_, by decide +kernel⟩
  · have ha := numericAsAsciiG_ff_ascii s hs
    refine ⟨fun neg co n e h => ?_, fun h => ?_, fun neg h => ?_, fun neg sig p h => ?_, fun neg sig p k h => ?_⟩
    · simp [cCreateDecimal, cFromObject, cFromUnicode, cFromCString, ha, mpdQsetString, h]
    · simp only [cCreateDecimal, cFromObject, cFromUnicode, cFromCString, ha, mpdQsetString, h]
      exact convSyntax_result c
    · simp [cCreateDecimal, cFromObject, cFromUnicode, cFromCString, ha, mpdQsetString, h, addStatusR_nil]
    · simp [cCreateDecimal, cFromObject, cFromUnicode, cFromCString, ha, mpdQsetString, h, addStatusR_nil]
    · simp [cCreateDecimal, cFromObject, cFromUnicode, cFromCString, ha, mpdQsetString, h]
  · have hs : ∀ ch ∈ s, 0 < ch.toNat ∧ ch.toNat ≤ 127 := fun ch h => ⟨(hp ch h).1, (hp ch h).2.1⟩
    have ha := numericAsAsciiG_ff_ascii s hs
    have hn := numericAsAscii_plain s hp
    unfold cParse at hc
    rw [hn] at hc
    cases hm : mpdSetString s <;> rw [hm] at hc <;> simp only [reduceCtorEq, Except.ok.injEq] at hc
    rename_i neg' co' n' e'
    split at hc
    · simp only [Except.ok.injEq, Dec.fin.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      have h2 := mpdSetStringL_fin_lim mpdMaxPrec (c.prec - c.clamp) s _ _ _ _ (by rw [mpdSetStringL_max]; exact hm)
      simp [cCreateDecimal, cFromObject, cFromUnicode, cFromCString, ha, mpdQsetString, h2]
    · simp at hc

/-! ## `from_float`, `create_decimal_from_float`, `from_number`: the int and float paths -/

/-- `PyDecType_FromFloat(type, v, context)` (_decimal.c:2717-2736), reached from
`Context.create_decimal_from_float` (`_decimal_Context_create_decimal_from_float_impl`,
:3140-3148, `PyDec_FromFloat`), and `PyDecType_FromNumberExact` (:3059-3083) under
`Decimal.from_number` (`_decimal_Decimal_from_number_impl`, :3105-3122), for every rounding
function, context, class, subclass call and argument.

`create_decimal_from_float(n)` for an int is the exact int (`PyDecType_FromFloatExact` sends it to
`PyDecType_FromLongExact`, :2612-2614; the TypeError is :2615-2619) then rounded by `fin` under the context, with no
`FloatOperation`; any argument that is neither int nor float is `TypeError('argument must be int or
float')` with nothing written; a float is the `from_float` value rounded (`CFromFloatNumberExact`).
`from_number(n)` for an int is the exact int, a new `Decimal` (or the subclass's call on it); a
float when `FloatOperation` is not trapped merges `FloatOperation` and is `_pydecimal`'s
`from_float` value exactly (no rounding); `PyDecType_FromNumberExact` gives an int as a new object
of the requested class. The int hypothesis (at most `MPD_MAX_PREC` digits) holds for every int that
fits in memory. Twin difference on record: for other types `_pydecimal.from_number` raises
`TypeError('Cannot convert %r to Decimal')` (_pydecimal.py:715), C `'conversion from %s to Decimal
is not supported'`. Smoke-tested on 3.15.2 with the C `_decimal`:
`Context(prec=3).create_decimal_from_float(12345)` is `Decimal('1.23E+4')` with `Rounded` and no
`FloatOperation`; `create_decimal_from_float('1')` is the `TypeError`; `Decimal.from_number(-7)`
is `Decimal('-7')` with no `FloatOperation`; `Decimal.from_number(1.5)` sets `FloatOperation`;
`from_number(0.1)` is the exact binary value. Wrong functions that fail: refusing ints in
`create_decimal_from_float`, not rounding them, signalling `FloatOperation` for an int, `Decimal('0')`
for ints or floats in `from_number`, rounding a float in `from_number`, omitting `FloatOperation`. -/
def CFromFloatIntPaths : Prop :=
  (∀ (fin : MpdOp1) (c : CContext) (n : Int), (numDigits n.natAbs : Int) ≤ mpdMaxPrec →
    cFromFloat fin c (.int n) =
      (let c1 := { c with status := orBits c.status [] };
       let (r, st) := fin c1 (.fin (decide (n < 0)) n.natAbs 0); addStatusR c1 st r) ∧
    cCreateDecimalFromFloat fin c (.int n) =
      (let c1 := { c with status := orBits c.status [] };
       let (r, st) := fin c1 (.fin (decide (n < 0)) n.natAbs 0); addStatusR c1 st r)) ∧
  (∀ (fin : MpdOp1) (c : CContext) (v : CVal), (∀ n, v ≠ .int n) → (∀ f, v ≠ .float f) →
    cFromFloat fin c v = (c, .error (.typeError "argument must be int or float")) ∧
    cCreateDecimalFromFloat fin c v = (c, .error (.typeError "argument must be int or float"))) ∧
  (∀ (cls : ClsId) (c : CContext) (n : Int), (numDigits n.natAbs : Int) ≤ mpdMaxPrec →
    cFromNumberExact cls c (.int n) =
      ({ c with status := orBits c.status [] }, .ok (.new cls (.fin (decide (n < 0)) n.natAbs 0)))) ∧
  (∀ (β : Type) (call : NewDec → Py β) (type : ClsId) (cur : CContext) (n : Int),
    (numDigits n.natAbs : Int) ≤ mpdMaxPrec →
    cDecFromNumber call type cur (.int n) = ({ cur with status := orBits cur.status [] },
      if type == decimalCls then .ok (.dec (.new decimalCls (.fin (decide (n < 0)) n.natAbs 0)))
      else ClsOut.sub <$> call (.new decimalCls (.fin (decide (n < 0)) n.natAbs 0)))) ∧
  (∀ (β : Type) (call : NewDec → Py β) (type : ClsId) (cur : CContext) (f : F64) (d : Dec),
    cur.traps.contains .notImplemented = false → fromFloat f = .ok d →
    let c0 := { cur with status := orBits cur.status [.notImplemented] }
    ∃ c1 : CContext, (c1 = c0 ∨ c1 = { c0 with status := orBits c0.status [] }) ∧
      cDecFromNumber call type cur (.float f) =
        (c1, if type == decimalCls then .ok (.dec (.new decimalCls d)) else ClsOut.sub <$> call (.new decimalCls d))) ∧
  (∀ (cls : ClsId) (c : CContext) (f : F64) (d : Dec),
    c.traps.contains .notImplemented = false → fromFloat f = .ok d →
    let c0 := { c with status := orBits c.status [.notImplemented] }
    ∃ c1 : CContext, (c1 = c0 ∨ c1 = { c0 with status := orBits c0.status [] }) ∧
      cFromNumberExact cls c (.float f) = (c1, .ok (.new cls d)))

theorem cFromFloatIntPaths_proven : CFromFloatIntPaths := by
  refine ⟨fun fin c n h => ⟨?_, ?_⟩, fun fin c v h1 h2 => ⟨?_, ?_⟩, fun cls c n h => ?_,
    fun β call type cur n h => ?_, fun β call type cur f d ht hf => ?_, fun cls c f d ht hf => ?_⟩
  · simp [cFromFloat, cFromFloatExact, cFromLongExact_ok c n h, crBind]
  · simp [cCreateDecimalFromFloat, cFromFloat, cFromFloatExact, cFromLongExact_ok c n h, crBind]
  · cases v with
    | int n => exact absurd rfl (h1 n)
    | float f => exact absurd rfl (h2 f)
    | _ => rfl
  · cases v with
    | int n => exact absurd rfl (h1 n)
    | float f => exact absurd rfl (h2 f)
    | _ => rfl
  · simp [cFromNumberExact, mapNew, cFromLongExact_ok c n h, crBind, pyDecTypeNew]
  · simp [cDecFromNumber, cFromNumberExact, mapNew, cFromLongExact_ok cur n h, crBind, pyDecTypeNew]
    split <;> rfl
  · intro c0
    obtain ⟨h1, h2⟩ := cFromFloatExact_float c0 f
    rw [hf] at h2
    simp only [cDecFromNumber, cFromNumberExact]
    rw [floatOp_then]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    revert h1 h2
    cases cFromFloatExact c0 (.float f) with
    | mk c' r =>
      intro h1 h2
      simp only at h1 h2
      subst h2
      refine ⟨c', h1, ?_⟩
      simp only [crBind, mapNew, pyDecTypeNew]
      split <;> rfl
  · intro c0
    obtain ⟨h1, h2⟩ := cFromFloatExact_float c0 f
    rw [hf] at h2
    simp only [cFromNumberExact]
    rw [floatOp_then]
    simp only [ht, Bool.false_eq_true, ↓reduceIte]
    revert h1 h2
    cases cFromFloatExact c0 (.float f) with
    | mk c' r =>
      intro h1 h2
      simp only at h1 h2
      subst h2
      exact ⟨c', h1, rfl⟩

/-! ## `dectuple_as_str`: NaN texts and every digit check -/

/-- A digit item that passes `dectuple_as_str`'s three checks (`PyLong_Check`, `PyLong_AsLong`,
`0 <= l <= 9`). -/
def digitItems (ds : List Nat) : List PyVal := ds.map (fun k : Nat => PyVal.int (k : Int))

theorem tupleDigits_prefix_err (isInf : Bool) : ∀ ds : List Nat, (∀ k ∈ ds, k ≤ 9) →
    ∀ (l : List PyVal) (e : PyExc), tupleDigits isInf l = .error e → tupleDigits isInf (digitItems ds ++ l) = .error e
  | [], _, l, e, h => h
  | k :: ks, hd, l, e, h => by
    have hk := hd k (by simp)
    have ih := tupleDigits_prefix_err isInf ks (fun x hx => hd x (by simp [hx])) l e h
    have hl : pyLongAsLong (k : Int) = .ok k := by
      simp only [pyLongAsLong]; rw [if_neg (by omega)]
    have hr : ¬((k : Int) < 0 ∨ (k : Int) > 9) := by omega
    simp only [digitItems, List.map_cons, List.cons_append] at ih ⊢
    simp only [tupleDigits, PyVal.asInt?, hl, bind, Except.bind, hr, ↓reduceIte, ih]

/-- `dectuple_as_str` (_decimal.c:2779-2925) on the cases its other statement leaves: a NaN
exponent `'n'` gives `+NaN`/`-NaN` followed by the digits (the payload; no `0` for an empty
coefficient), `'N'` gives `sNaN` the same way; an exponent int outside `Py_ssize_t` is
`OverflowError('Python int too large to convert to C ssize_t')` (`PyLong_AsSsize_t`, :2847-2850);
and at any position after valid digits, a digit that is not an int (a str, a float, any other
object) or an int outside 0..9 (negative, or 10 and up within a C long) is
`ValueError('coefficient must be a tuple of digits')`, one outside a C long is
`OverflowError('Python int too large to convert to C long')` (`PyLong_AsLong`, before the range
check, :2888-2896). These reach `Decimal()` and `create_decimal` as the error (`CDecNewExact`,
`CCreateDecimalExact`). Smoke-tested on 3.15.2 with the C `_decimal`: `Decimal((0,(1,2),'n'))` is
`NaN12`, `Decimal((1,(1,2),'N'))` is `-sNaN12`, `Decimal((0,(),'n'))` is `NaN`; `(0,(-1,),0)`,
`(0,(1.0,),0)`, `(0,('1',),0)` raise the ValueError, `(0,(2**63,),0)` the C long OverflowError,
`(0,(1,),2**63)` and `(0,(1,),-2**63-1)` the ssize_t OverflowError. Wrong functions that fail:
`'n'` as `sNaN`, `'0'` for an empty NaN payload, accepting digit -1 or 10 anywhere, accepting a
float digit, reporting an out-of-long digit as ValueError, the range check before the overflow
check. -/
def CDectupleNanDigits : Prop :=
  (∀ (sg : Bool) (ds : List Nat), (∀ k ∈ ds, k ≤ 9) →
    dectupleAsStr [.val (.bool sg), .seq (digitItems ds), .val (.str "n")] =
      .ok ((if sg then '-' else '+') :: "NaN".toList ++ ds.map (fun k => Char.ofNat (48 + k))) ∧
    dectupleAsStr [.val (.bool sg), .seq (digitItems ds), .val (.str "N")] =
      .ok ((if sg then '-' else '+') :: "sNaN".toList ++ ds.map (fun k => Char.ofNat (48 + k)))) ∧
  (∀ (sg : Bool) (b : TItem) (x : Int), (x < -(2 ^ 63) ∨ x > 2 ^ 63 - 1) →
    dectupleAsStr [.val (.bool sg), b, .val (.int x)] =
      .error (.overflowError "Python int too large to convert to C ssize_t")) ∧
  (∀ (sg : Bool) (ds : List Nat) (bad : PyVal) (rest : List PyVal) (x : Int),
    (∀ k ∈ ds, k ≤ 9) → -(2 ^ 63) ≤ x → x ≤ 2 ^ 63 - 1 →
    (bad.asInt? = none → dectupleAsStr [.val (.bool sg), .seq (digitItems ds ++ bad :: rest), .val (.int x)] =
      .error (.valueError "coefficient must be a tuple of digits")) ∧
    (∀ l : Int, bad.asInt? = some l → -(2 ^ 63) ≤ l → l ≤ 2 ^ 63 - 1 → (l < 0 ∨ l > 9) →
      dectupleAsStr [.val (.bool sg), .seq (digitItems ds ++ bad :: rest), .val (.int x)] =
        .error (.valueError "coefficient must be a tuple of digits")) ∧
    (∀ l : Int, bad.asInt? = some l → (l < -(2 ^ 63) ∨ l > 2 ^ 63 - 1) →
      dectupleAsStr [.val (.bool sg), .seq (digitItems ds ++ bad :: rest), .val (.int x)] =
        .error (.overflowError "Python int too large to convert to C long")))

theorem cDectupleNanDigits_proven : CDectupleNanDigits := by
  have hsg : ∀ sg : Bool, ((if sg then (1 : Int) else 0) ≠ 0 ∧ (if sg then (1 : Int) else 0) ≠ 1) = False := by
    intro sg; cases sg <;> simp
  have hl0 : pyLongAsLong 0 = .ok 0 := by decide
  have hl1 : pyLongAsLong 1 = .ok 1 := by decide
  refine ⟨fun sg ds hd => ⟨?_, ?_⟩, fun sg b x hx => ?_, fun sg ds bad rest x hd h1 h2 => ⟨fun hb => ?_, fun l hb r1 r2 r3 => ?_, fun l hb r => ?_⟩⟩
  · have ht := tupleDigits_ok false ds hd
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    cases sg <;>
      simp_all [dectupleAsStr, digitItems, TItem.pv, PyVal.asInt?, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure, sequenceAsTuple]
  · have ht := tupleDigits_ok false ds hd
    simp only [Bool.false_eq_true, ↓reduceIte] at ht
    cases sg <;>
      simp_all [dectupleAsStr, digitItems, TItem.pv, PyVal.asInt?, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw, pure, Except.pure, sequenceAsTuple]
  · have : pyLongAsSsizeT x = .error (.overflowError "Python int too large to convert to C ssize_t") := by
      have g : x < mpdSsizeMin ∨ x > mpdSsizeMax := by simp only [mpdSsizeMin, mpdSsizeMax]; omega
      simp only [pyLongAsSsizeT, g, ↓reduceIte]
    cases sg <;>
      simp [dectupleAsStr, TItem.pv, PyVal.asInt?, hl0, hl1, this, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw]
  · have hh : tupleDigits false (bad :: rest) = .error (.valueError "coefficient must be a tuple of digits") := by
      simp [tupleDigits, hb, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    have hbad := tupleDigits_prefix_err false ds hd _ _ hh
    cases sg <;>
      simp [dectupleAsStr, TItem.pv, PyVal.asInt?, hl0, hl1, pyLongAsSsizeT_ok x h1 h2, bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw, pure, Except.pure, sequenceAsTuple, hbad]
  · have hll : pyLongAsLong l = .ok l := by simp only [pyLongAsLong]; rw [if_neg (by omega)]
    have hh : tupleDigits false (bad :: rest) = .error (.valueError "coefficient must be a tuple of digits") := by
      simp [tupleDigits, hb, hll, r3, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    have hbad := tupleDigits_prefix_err false ds hd _ _ hh
    cases sg <;>
      simp [dectupleAsStr, TItem.pv, PyVal.asInt?, hl0, hl1, pyLongAsSsizeT_ok x h1 h2, bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw, pure, Except.pure, sequenceAsTuple, hbad]
  · have hll : pyLongAsLong l = .error (.overflowError "Python int too large to convert to C long") := by
      simp only [pyLongAsLong, r, ↓reduceIte]
    have hh : tupleDigits false (bad :: rest) =
        .error (.overflowError "Python int too large to convert to C long") := by
      simp [tupleDigits, hb, hll, bind, Except.bind]
    have hbad := tupleDigits_prefix_err false ds hd _ _ hh
    cases sg <;>
      simp [dectupleAsStr, TItem.pv, PyVal.asInt?, hl0, hl1, pyLongAsSsizeT_ok x h1 h2, bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw, pure, Except.pure, sequenceAsTuple, hbad]

end PyLean.Decimal
