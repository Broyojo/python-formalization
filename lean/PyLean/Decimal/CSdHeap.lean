import PyLean.Decimal.CSignals

/-!
`SignalDict` operations that call Python code or write the context, on the heap of `CSignals.lean`
(Modules/_decimal/_decimal.c, CPython 3.15.2): `dict_as_flags` (:549-589), `signaldict_getitem`
(:702-716), `signaldict_setitem` (:719-751), `signaldict_richcompare` (:791-824), and what
`context_dealloc` (:1522-1529) leaves.

Python code that C calls (`__bool__`/`__len__` of a value through `PyObject_IsTrue`, `__eq__` of a
dict key through `PyDict_GetItemWithError`) is a function `SdHeap → SdHeap × Py _`: it may raise,
and it may change any context or `SignalDict`, this one included.
-/

namespace PyLean.Decimal

open PyLean

/-! ## Models -/

def Word.set (w : Word) (c : CContext) (f : Status) : CContext :=
  match w with
  | .traps => { c with traps := f }
  | .status => { c with status := f }

def SdHeap.setCtx (h : SdHeap) (cid : Nat) (c : CContext) : SdHeap :=
  { h with ctxs := upd h.ctxs cid (some c) }

/-- `signaldict_setitem`, _decimal.c:719-751, on the object `sd`; `value = none` is `NULL` (`del`),
`some t` a value with truth test `t`. In order: the `NULL` pointer check, the deletion, the key
(`exception_as_flag`), `PyObject_IsTrue(value)`, then `SdFlags(self) |= flag` or `&= ~flag`, which
reads and writes through the pointer as it is after the truth test ran, with no second check: a
`NULL` there is a crash (python/cpython#155493). -/
def sdSetitem (h : SdHeap) (sd : Nat) (key : SigKey) (value : Option (SdHeap → SdHeap × Py Bool)) :
    SdHeap × CRes Unit :=
  match h.view sd with
  | none => (h, .err invalidSd)
  | some _ =>
    match value with
    | none => (h, .err (.valueError "signal keys cannot be deleted"))
    | some truth =>
      match exceptionAsFlag key with
      | .error e => (h, .err e)
      | .ok flag =>
        match truth h with
        | (h, .error e) => (h, .err e)
        | (h, .ok x) =>
          match h.sds sd with
          | none => (h, .crash)
          | some (cid, w) =>
            match h.ctxs cid with
            | none => (h, .crash)
            | some c =>
              let word := w.get c
              (h.setCtx cid (w.set c (if x then orBits word flag else clearBits word flag)), .ok ())

/-- The comparison operators of `tp_richcompare`. -/
inductive SdCmp where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

/-- The right operand `w` of `signaldict_richcompare`. `SdFlagAddr(w)` is read before its type is
known (:798; python/cpython#158063): that is the pointer of a `SignalDict`; the item count
(`ma_used`, the first field after the object header) of a `dict` or `frozendict`, so 0 exactly for
an empty one; and for any other object the word stored there, `zero` saying whether it is 0 (an
empty list, `0.0`). Scope: an object of 16 bytes (`None`, `object()`) has no such word, and C reads
the memory after it; the model takes whatever is there as `zero`. -/
inductive SdRhs where
  | sd (id : Nat)
  | dict (d : AnyDict SdHeap)
  | other (zero : Bool)

/-- `SdFlagAddr(w) == NULL`. -/
def SdRhs.nullAt (h : SdHeap) : SdRhs → Bool
  | .sd id => (h.view id).isNone
  | .dict d => d.size h == 0
  | .other zero => zero

/-- Equality of two status words as `uint32_t`. -/
def wordEq (a b : Status) : Bool := andBits a allBits == andBits b allBits

/-- `signaldict_richcompare`, _decimal.c:791-824; `none` is `NotImplemented`. The `NULL` checks come
first, for every operator (:798-800); then only `==` and `!=` compare: with a `SignalDict` the two
words, with a dict the word against `dict_as_flags` (`DEC_INVALID_SIGNALS` cleared to
`NotImplemented`, `DEC_ERR_OCCURRED` returned, :808-816), whose Python code may have made the
pointer of `v` `NULL` before `SdFlags(v)` is read (:818): a crash (python/cpython#155493). -/
def sdRichcompare (h : SdHeap) (v : Nat) (w : SdRhs) (op : SdCmp) : SdHeap × CRes (Option Bool) :=
  if (h.view v).isNone || w.nullAt h then (h, .err invalidSd)
  else if op = .eq ∨ op = .ne then
    match w with
    | .sd id =>
      match h.view v, h.view id with
      | some a, some b => (h, .ok (some (wordEq a b != decide (op = .ne))))
      | _, _ => (h, .crash)
    | .dict d =>
      match dictAsFlagsS d h with
      | (h, .error (.invalid _)) => (h, .ok none)
      | (h, .error (.occurred e)) => (h, .err e)
      | (h, .ok flags) =>
        match h.view v with
        | some a => (h, .ok (some (wordEq a flags != decide (op = .ne))))
        | none => (h, .crash)
    | .other _ => (h, .ok none)
  else (h, .ok none)

/-! ## `dict_as_flags` -/

/-- The loop of `dict_as_flags` passing over the signals `l` without a failure, from state `s` to
`s'`: each signal is looked up and found, and its value's truth test returns; `bs` are the answers. -/
inductive DictRun {σ : Type} (d : AnyDict σ) : List Signal → σ → List Bool → σ → Prop
  | nil (s : σ) : DictRun d [] s [] s
  | cons {sg : Signal} {rest : List Signal} {s s1 s2 s3 : σ} {b : Bool} {bs : List Bool}
      (t : σ → σ × Py Bool) :
      d.lookup sg s = (s1, .ok (some t)) → t s1 = (s2, .ok b) → DictRun d rest s2 bs s3 →
      DictRun d (sg :: rest) s (b :: bs) s3

def wordOf (w : Status) : List Signal → List Bool → Status
  | sg :: r, b :: bs => wordOf (if b then orBits w sg.flagBits else w) r bs
  | _, _ => w

theorem dictFlagsLoop_run {σ : Type} {d : AnyDict σ} {l : List Signal} {s s' : σ} {bs : List Bool}
    (h : DictRun d l s bs s') :
    ∀ l2 w, dictFlagsLoop d (l ++ l2) w s = dictFlagsLoop d l2 (wordOf w l bs) s' := by
  induction h with
  | nil => intros; rfl
  | @cons sg rest s s1 s2 s3 b bs t h1 h2 _ ih =>
    intro l2 w
    cases b <;> simp [dictFlagsLoop, h1, h2, wordOf, ih]

theorem mem_wordOf : ∀ (l : List Signal) (bs : List Bool) (w : Status) (x : Bit),
    x ∈ wordOf w l bs ↔ x ∈ w ∨ ∃ p ∈ l.zip bs, p.2 = true ∧ x ∈ p.1.flagBits
  | [], _, w, x => by simp [wordOf]
  | _ :: _, [], w, x => by simp [wordOf]
  | sg :: r, b :: bs, w, x => by
    simp only [wordOf, List.zip_cons_cons, List.mem_cons, exists_eq_or_imp, mem_wordOf r bs]
    cases b <;> simp [mem_or, or_assoc]

theorem hasSignal_iff (st : Status) (s : Signal) : hasSignal st s = true ↔ ∃ x ∈ s.flagBits, x ∈ st := by
  simp [hasSignal, List.any_eq_true]

theorem lookup_keyed (w : Status) (s : Signal) :
    (keyed (flagsAsDict w)).find? (fun p => p.1 == .sig s) = some (.sig s, { truth := hasSignal w s }) := by
  cases s <;> simp [keyed, flagsAsDict, signalMap] <;> decide

theorem ofItems_state {σ : Type} (d : List (SigKey × SigVal)) (s : σ) :
    dictAsFlagsS (AnyDict.ofItems d) s = (s, (dictAsFlagsS (AnyDict.ofItems d) ()).2) := by
  have loop : ∀ (l : List Signal) (w : Status), dictFlagsLoop (AnyDict.ofItems d) l w s =
      (s, (dictFlagsLoop (AnyDict.ofItems (σ := Unit) d) l w ()).2) := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons sg r ih =>
      intro w
      simp only [dictFlagsLoop, AnyDict.ofItems] at ih ⊢
      cases d.find? (fun p => p.1 == .sig sg) with
      | none => rfl
      | some p =>
        simp only [Option.map_some]
        cases p.2.test with
        | error e => rfl
        | ok b => cases b <;> exact ih _
  unfold dictAsFlagsS
  by_cases h : d.length = 9
  · have h' : (AnyDict.ofItems (σ := σ) d).size s = 9 := h
    have h'' : (AnyDict.ofItems (σ := Unit) d).size () = 9 := h
    simp only [h', h'', ne_eq, not_true_eq_false, ↓reduceIte]
    exact loop _ _
  · have h' : (AnyDict.ofItems (σ := σ) d).size s ≠ 9 := h
    have h'' : (AnyDict.ofItems (σ := Unit) d).size () ≠ 9 := h
    simp only [h', h'', ne_eq, not_false_eq_true, ↓reduceIte]

/-- `dict_as_flags` (_decimal.c:549-589), for every argument, every dict and every behaviour of the
Python code it calls.

* Anything that is not a dict or frozendict (`None`, an int, a str, a list or tuple of signals) is
  `TypeError('argument must be a signal dict')`.
* A dict whose length is not 9 is `KeyError('invalid signal dict')` (kind `DEC_INVALID_SIGNALS`)
  before any lookup: no Python code has run.
* Otherwise the signals are looked up in `signal_map` order (InvalidOperation, FloatOperation,
  DivisionByZero, Overflow, Underflow, Subnormal, Inexact, Rounded, Clamped), each value's truth
  test right after its lookup. The first failure ends the run and later signals are not looked
  up: an exception of the lookup (a key's `__eq__`) or of the truth test (`__bool__`) comes out as
  it is, with kind `DEC_ERR_OCCURRED`; an absent signal is `KeyError('invalid signal dict')`, kind
  `DEC_INVALID_SIGNALS`.
* When all nine pass, the word has exactly the bits of the signals whose value is true, all seven
  `MPD_IEEE_Invalid_operation` bits for InvalidOperation.
* `flags_as_dict` followed by `dict_as_flags` keeps every signal (`ctx.flags = ctx.flags.copy()`).

Wrong functions that fail: accepting a list of signals, testing the length after the lookups,
`_signals` order (Clamped first), swallowing a `__bool__` error, reporting it as an invalid dict,
setting only `MPD_Invalid_operation` for InvalidOperation, treating an absent signal as false. -/
def DictAsFlagsExact : Prop :=
  (∀ v : CtxArg, (∀ d, v ≠ .dict d) →
    dictAsFlags v = .error (.typeError "argument must be a signal dict")) ∧
  (∀ {σ : Type} (d : AnyDict σ) (s : σ), d.size s ≠ 9 →
    dictAsFlagsS d s = (s, .error (.invalid (.keyError "'invalid signal dict'")))) ∧
  (∀ {σ : Type} (d : AnyDict σ) (s s' : σ) (bs : List Bool), d.size s = 9 →
    DictRun d signalMap s bs s' → ∃ w, dictAsFlagsS d s = (s', .ok w) ∧
      ∀ x, x ∈ w ↔ ∃ p ∈ signalMap.zip bs, p.2 = true ∧ x ∈ p.1.flagBits) ∧
  (∀ {σ : Type} (d : AnyDict σ) (s s1 s2 : σ) (pre post : List Signal) (sg : Signal) (bs : List Bool),
    d.size s = 9 → signalMap = pre ++ sg :: post → DictRun d pre s bs s1 →
    (∀ e, d.lookup sg s1 = (s2, .error e) → dictAsFlagsS d s = (s2, .error (.occurred e))) ∧
    (d.lookup sg s1 = (s2, .ok none) →
      dictAsFlagsS d s = (s2, .error (.invalid (.keyError "'invalid signal dict'")))) ∧
    (∀ t s3 e, d.lookup sg s1 = (s2, .ok (some t)) → t s2 = (s3, .error e) →
      dictAsFlagsS d s = (s3, .error (.occurred e)))) ∧
  signalMap = [.invalidOperation, .floatOperation, .divisionByZero, .overflow, .underflow,
    .subnormal, .inexact, .rounded, .clamped] ∧
  (∀ w : Status, ∃ w', dictAsFlags (.dict (keyed (flagsAsDict w))) = .ok w' ∧
    ∀ s, hasSignal w' s = hasSignal w s)

theorem dictAsFlagsExact_proven : DictAsFlagsExact := by
  refine ⟨fun v hv => ?_, fun d s h => ?_, fun d s s' bs h9 hr => ?_, fun d s s1 s2 pre post sg bs h9 hs hr => ?_,
    rfl, fun w => ?_⟩
  · cases v with
    | dict d => exact absurd rfl (hv d)
    | _ => rfl
  · simp [dictAsFlagsS, h]
  · refine ⟨wordOf [] signalMap bs, ?_, fun x => by simp [mem_wordOf]⟩
    have := dictFlagsLoop_run hr [] []
    simp only [List.append_nil] at this
    simp [dictAsFlagsS, h9, this, dictFlagsLoop]
  · have key : dictAsFlagsS d s = dictFlagsLoop d (sg :: post) (wordOf [] pre bs) s1 := by
      simp only [dictAsFlagsS, h9, ne_eq, not_true_eq_false, ↓reduceIte, hs]
      exact dictFlagsLoop_run hr _ _
    refine ⟨fun e he => ?_, fun he => ?_, fun t s3 e he ht => ?_⟩
    · rw [key]; simp [dictFlagsLoop, he]
    · rw [key]; simp [dictFlagsLoop, he]
    · rw [key]; simp [dictFlagsLoop, he, ht]
  · have run : ∀ l : List Signal, DictRun (AnyDict.ofItems (σ := Unit) (keyed (flagsAsDict w))) l ()
        (l.map (hasSignal w)) () := by
      intro l
      induction l with
      | nil => exact .nil _
      | cons sg r ih =>
        refine .cons (fun s => (s, .ok (hasSignal w sg))) ?_ rfl ih
        simp [AnyDict.ofItems, lookup_keyed, SigVal.test]
    have h := dictFlagsLoop_run (run signalMap) [] []
    simp only [List.append_nil] at h
    have h9 : (AnyDict.ofItems (σ := Unit) (keyed (flagsAsDict w))).size () = 9 := by
      simp [AnyDict.ofItems, keyed, flagsAsDict, signalMap]
    refine ⟨wordOf [] signalMap (signalMap.map (hasSignal w)), ?_, fun s => ?_⟩
    · simp [dictAsFlags, dictAsFlagsS, h9, h, dictFlagsLoop, Except.mapError]
    · rw [Bool.eq_iff_iff, hasSignal_iff]
      constructor
      · rintro ⟨x, hx, hm⟩
        rw [mem_wordOf] at hm
        obtain h0 | ⟨p, hp, h1, h2⟩ := hm
        · cases h0
        · have : p.2 = hasSignal w p.1 := by
            rw [List.zip_map_right, List.mem_map] at hp
            obtain ⟨q, hq, rfl⟩ := hp
            have : q.1 = q.2 := by
              have : ∀ l : List Signal, ∀ q ∈ l.zip l, q.1 = q.2 := by
                intro l; induction l with
                | nil => simp
                | cons a r ih => simp only [List.zip_cons_cons, List.mem_cons]; rintro q (rfl | h); rfl; exact ih q h
              exact this _ q hq
            simp [this]
          have hs : p.1 = s := by
            by_cases e : p.1 = s
            · exact e
            · have := flagBits_disjoint s p.1 e x h2
              simp at this
              exact absurd hx this
          rw [← hs, ← this, h1]
      · intro hs
        obtain ⟨x, hx⟩ := flagBits_nonempty s
        refine ⟨x, hx, ?_⟩
        rw [mem_wordOf]
        refine Or.inr ⟨(s, true), ?_, rfl, hx⟩
        rw [← hs]
        rw [List.zip_map_right, List.mem_map]
        refine ⟨(s, s), ?_, rfl⟩
        cases s <;> decide

/-! ## `signaldict_getitem`, `signaldict_setitem` -/

/-- `ctx.flags[key]` (`signaldict_getitem`, _decimal.c:702-716), for every heap, `SignalDict` and key:
`ValueError('invalid signal dict')` for a `NULL` pointer, whatever the key; for a signal, whether the
word has any of the signal's bits, so `flags[InvalidOperation]` is `True` when one of its seven
condition bits is set (`MPD_Division_undefined` alone after `ctx.divide(0, 0)`), and each signal
reads its own bits only; for any other key `KeyError(invalid_signals_err)`, by identity, whatever
the key's `__hash__` and `__eq__` would do. The method returns a value and writes nothing (`sdGetitem`
has no heap to return). Wrong functions that fail: testing one bit of InvalidOperation, the
complement, hashing the key (an unhashable key would be a `TypeError`), `False` for an unknown key. -/
def SdGetitemExact : Prop :=
  (∀ (h : SdHeap) sd key, h.view sd = none →
    sdGetitem h sd key = .error (.valueError "invalid signal dict")) ∧
  (∀ (h : SdHeap) sd w s, h.view sd = some w → ∃ b, sdGetitem h sd (.sig s) = .ok b ∧
    (b = true ↔ ∃ x ∈ s.flagBits, x ∈ w)) ∧
  (∀ (h : SdHeap) sd w r hs eq hv prev, h.view sd = some w →
    sdGetitem h sd (.other r hs eq hv prev) = .error (.keyError invalidSignalsKeyStr)) ∧
  Signal.invalidOperation.flagBits = [.conversionSyntax, .divisionImpossible, .divisionUndefined,
    .fpuError, .invalidContext, .invalidOperation, .mallocError] ∧
  (∀ s : Signal, s ≠ .invalidOperation → s.flagBits.length = 1) ∧
  (∀ (s t : Signal) (x : Bit), x ∈ s.flagBits → x ∈ t.flagBits → s = t)

theorem flagBits_inj (s t : Signal) (x : Bit) (h1 : x ∈ s.flagBits) (h2 : x ∈ t.flagBits) : s = t := by
  by_cases e : s = t
  · exact e
  · have := flagBits_disjoint t s e x h1
    simp at this
    exact absurd h2 this

theorem sdGetitemExact_proven : SdGetitemExact := by
  refine ⟨fun h sd key hv => ?_, fun h sd w s hv => ⟨hasSignal w s, ?_, hasSignal_iff w s⟩,
    fun h sd w r hs eq hv prev hw => ?_, rfl, fun s hs => ?_, fun s t x h1 h2 => flagBits_inj s t x h1 h2⟩
  · simp [sdGetitem, hv, signaldictGetitem, invalidSd, invalidSdMsg]
  · simp [sdGetitem, hv, signaldictGetitem, exceptionAsFlag, bind, Except.bind, pure, Except.pure, hasSignal]
  · simp [sdGetitem, hw, signaldictGetitem, exceptionAsFlag, bind, Except.bind]
  · cases s <;> first | exact absurd rfl hs | rfl

theorem setCtx_view_other (h : SdHeap) (sd sd' cid : Nat) (w : Word) (c : CContext) (f : Status)
    (hs : h.sds sd = some (cid, w)) (hc : h.ctxs cid = some c) (hne : h.sds sd' ≠ h.sds sd) :
    (h.setCtx cid (w.set c f)).view sd' = h.view sd' := by
  simp only [SdHeap.view, SdHeap.setCtx]
  rw [hs] at hne
  cases e : h.sds sd' with
  | none => rfl
  | some p =>
    obtain ⟨cid', w'⟩ := p
    simp only [upd]
    by_cases ec : cid' = cid
    · subst ec
      have hw : w' ≠ w := fun hw => hne (by rw [e, hw])
      simp only [↓reduceIte, hc]
      cases w <;> cases w' <;> first | exact absurd rfl hw | rfl
    · simp [ec]

/-- `ctx.flags[key] = value` and `del ctx.flags[key]` (`signaldict_setitem`, _decimal.c:719-751), for
every heap, `SignalDict`, key and value, the value's `__bool__` running any Python code.

In order: `ValueError('invalid signal dict')` for a `NULL` pointer, for any key and value and for
`del`; `ValueError('signal keys cannot be deleted')` for `del`, before the key is looked at;
`KeyError(invalid_signals_err)` for a key that is not a signal, before the value's truth test runs;
an exception of the truth test comes out as it is, with nothing written; otherwise the word the
pointer reads after the truth test gains (true) or loses (false) exactly the signal's bits, all
seven for InvalidOperation, in that one word of that one context: every other context, and every
`SignalDict` with another pointer, is as the truth test left it. When the truth test made the
pointer `NULL` (it dropped the last reference to the context, or called `__init__` on the
`SignalDict`), the write goes through `NULL` and crashes (python/cpython#155493, open: a duplicate,
not reported here).

Wrong functions that fail: always raising, checking the key before the deletion, testing the value
first, clearing one bit of InvalidOperation, writing the word read before the truth test, writing
`traps` for `flags`. -/
def SdSetitemExact : Prop :=
  (∀ (h : SdHeap) sd key value, h.view sd = none →
    sdSetitem h sd key value = (h, .err (.valueError "invalid signal dict"))) ∧
  (∀ (h : SdHeap) sd key w, h.view sd = some w →
    sdSetitem h sd key none = (h, .err (.valueError "signal keys cannot be deleted"))) ∧
  (∀ (h : SdHeap) sd w r hs eq hv prev t, h.view sd = some w →
    sdSetitem h sd (.other r hs eq hv prev) (some t) = (h, .err (.keyError invalidSignalsKeyStr))) ∧
  (∀ (h h' : SdHeap) sd w s t e, h.view sd = some w → t h = (h', .error e) →
    sdSetitem h sd (.sig s) (some t) = (h', .err e)) ∧
  (∀ (h h' : SdHeap) sd w s t b cid wd c, h.view sd = some w → t h = (h', .ok b) →
    h'.sds sd = some (cid, wd) → h'.ctxs cid = some c →
    ∃ word, sdSetitem h sd (.sig s) (some t) = (h'.setCtx cid (wd.set c word), .ok ()) ∧
      (∀ x, x ∈ word ↔ if b then x ∈ wd.get c ∨ x ∈ s.flagBits else x ∈ wd.get c ∧ x ∉ s.flagBits) ∧
      (h'.setCtx cid (wd.set c word)).view sd = some word ∧
      (∀ sd', h'.sds sd' ≠ h'.sds sd → (h'.setCtx cid (wd.set c word)).view sd' = h'.view sd')) ∧
  (∀ (h h' : SdHeap) sd w s t b, h.view sd = some w → t h = (h', .ok b) → h'.sds sd = none →
    sdSetitem h sd (.sig s) (some t) = (h', .crash))

theorem Word.get_set (w : Word) (c : CContext) (f : Status) : w.get (w.set c f) = f := by cases w <;> rfl

theorem sdSetitemExact_proven : SdSetitemExact := by
  refine ⟨fun h sd key value hv => ?_, fun h sd key w hv => ?_, fun h sd w r hs eq hv prev t hw => ?_,
    fun h h' sd w s t e hv ht => ?_, fun h h' sd w s t b cid wd c hv ht hs hc => ?_,
    fun h h' sd w s t b hv ht hs => ?_⟩
  · simp [sdSetitem, hv, invalidSd, invalidSdMsg]
  · simp [sdSetitem, hv]
  · simp [sdSetitem, hw, exceptionAsFlag]
  · simp [sdSetitem, hv, exceptionAsFlag, ht]
  · refine ⟨if b then orBits (wd.get c) s.flagBits else clearBits (wd.get c) s.flagBits, ?_, fun x => ?_, ?_,
      fun sd' hne => setCtx_view_other h' sd sd' cid wd c _ hs hc hne⟩
    · simp [sdSetitem, hv, exceptionAsFlag, ht, hs, hc]
    · cases b <;> simp [mem_or, mem_clear]
    · simp [SdHeap.view, SdHeap.setCtx, hs, upd, Word.get_set]
  · simp [sdSetitem, hv, exceptionAsFlag, ht, hs]

/-! ## `signaldict_richcompare` -/

theorem wordEq_iff (a b : Status) : wordEq a b = true ↔ ∀ x, x ∈ a ↔ x ∈ b := by
  have hf : ∀ c : Status, andBits c allBits = allBits.filter (fun x => c.contains x) := by
    intro c
    simp only [andBits]
    apply List.filter_congr
    intro x hx
    simp [hx]
  simp only [wordEq, beq_iff_eq, hf]
  constructor
  · intro h x
    have : x ∈ allBits.filter (fun x => a.contains x) ↔ x ∈ allBits.filter (fun x => b.contains x) := by rw [h]
    simpa [bit_mem] using this
  · intro h
    apply List.filter_congr
    intro x _
    rw [Bool.eq_iff_iff]
    simpa using h x

/-- `==`, `!=` and the ordering operators of a `SignalDict` (`signaldict_richcompare`,
_decimal.c:791-824), for every heap, operand and operator.

* `ValueError('invalid signal dict')` when the pointer of the left operand is `NULL`, or that of a
  `SignalDict` on the right, for every operator, the ordering ones included; and also when the
  right operand is not a `SignalDict` but the word C reads there is 0: an empty dict or frozendict
  (`ctx.flags == {}` raises), an empty list, `0.0` (the unchecked read of python/cpython#158063).
* The ordering operators are otherwise `NotImplemented` (so `<` is a `TypeError`), with no Python
  code run.
* `==` with a `SignalDict` is true exactly when the two raw words are equal bit for bit
  (`decimal-c-signaldict-eq-items` records what that breaks), `!=` its negation.
* With a non-empty dict the word is compared with the one `dict_as_flags` gives, read after the
  dict's Python code ran; an invalid dict (wrong length, a signal missing) is `NotImplemented`,
  its exception cleared; an exception of a key's `__eq__` or a value's `__bool__` propagates; a
  pointer made `NULL` by that code is a crash (python/cpython#155493, open: a duplicate).
* Any other object is `NotImplemented`.

Wrong functions that fail: always `True`, `!=` equal to `==`, comparing by signal, swallowing a
`__bool__` error, an ordering operator that skips the `NULL` check, comparing the word read before the
dict's code ran. -/
def SdRichcompareExact : Prop :=
  (∀ (h : SdHeap) v w op, h.view v = none →
    sdRichcompare h v w op = (h, .err (.valueError "invalid signal dict"))) ∧
  (∀ (h : SdHeap) v w op, w.nullAt h = true →
    sdRichcompare h v w op = (h, .err (.valueError "invalid signal dict"))) ∧
  (∀ (h : SdHeap) v a w op, h.view v = some a → w.nullAt h = false → op ≠ .eq → op ≠ .ne →
    sdRichcompare h v w op = (h, .ok none)) ∧
  (∀ (h : SdHeap) v id a b, h.view v = some a → h.view id = some b →
    ∃ r, sdRichcompare h v (.sd id) .eq = (h, .ok (some r)) ∧
      sdRichcompare h v (.sd id) .ne = (h, .ok (some (!r))) ∧ (r = true ↔ ∀ x, x ∈ a ↔ x ∈ b)) ∧
  (∀ (h h' : SdHeap) v a d, h.view v = some a → d.size h ≠ 0 →
    (∀ flags a', dictAsFlagsS d h = (h', .ok flags) → h'.view v = some a' →
      ∃ r, sdRichcompare h v (.dict d) .eq = (h', .ok (some r)) ∧
        sdRichcompare h v (.dict d) .ne = (h', .ok (some (!r))) ∧ (r = true ↔ ∀ x, x ∈ a' ↔ x ∈ flags)) ∧
    (∀ e, dictAsFlagsS d h = (h', .error (.invalid e)) → ∀ op, op = .eq ∨ op = .ne →
      sdRichcompare h v (.dict d) op = (h', .ok none)) ∧
    (∀ e, dictAsFlagsS d h = (h', .error (.occurred e)) → ∀ op, op = .eq ∨ op = .ne →
      sdRichcompare h v (.dict d) op = (h', .err e)) ∧
    (∀ flags, dictAsFlagsS d h = (h', .ok flags) → h'.view v = none → ∀ op, op = .eq ∨ op = .ne →
      sdRichcompare h v (.dict d) op = (h', .crash))) ∧
  (∀ (h : SdHeap) v a op, h.view v = some a → sdRichcompare h v (.other false) op = (h, .ok none)) ∧
  (∀ (h : SdHeap) id d z, SdRhs.nullAt h (.sd id) = (h.view id).isNone ∧
    SdRhs.nullAt h (.dict d) = decide (d.size h = 0) ∧ SdRhs.nullAt h (.other z) = z)

theorem sdRichcompareExact_proven : SdRichcompareExact := by
  refine ⟨fun h v w op hv => ?_, fun h v w op hw => ?_, fun h v a w op hv hw h1 h2 => ?_,
    fun h v id a b hv hi => ⟨wordEq a b, ?_, ?_, wordEq_iff a b⟩, fun h h' v a d hv hd => ?_,
    fun h v a op hv => ?_, fun h id d z => ⟨rfl, ?_, rfl⟩⟩
  · simp [sdRichcompare, hv, invalidSd, invalidSdMsg]
  · simp [sdRichcompare, hw, invalidSd, invalidSdMsg]
  · simp [sdRichcompare, hv, hw, h1, h2]
  · simp [sdRichcompare, hv, hi, SdRhs.nullAt]
  · simp [sdRichcompare, hv, hi, SdRhs.nullAt]
  · refine ⟨fun flags a' he ha => ⟨wordEq a' flags, ?_, ?_, wordEq_iff a' flags⟩, fun e he op ho => ?_,
      fun e he op ho => ?_, fun flags he ha op ho => ?_⟩
    · simp [sdRichcompare, hv, SdRhs.nullAt, hd, he, ha]
    · simp [sdRichcompare, hv, SdRhs.nullAt, hd, he, ha]
    · simp [sdRichcompare, hv, SdRhs.nullAt, hd, he, ho]
    · simp [sdRichcompare, hv, SdRhs.nullAt, hd, he, ho]
    · simp [sdRichcompare, hv, SdRhs.nullAt, hd, he, ha, ho]
  · by_cases ho : op = .eq ∨ op = .ne <;> simp [sdRichcompare, hv, SdRhs.nullAt, ho]
  · simp only [SdRhs.nullAt]; exact (Bool.beq_eq_decide_eq _ _)

/-! ## `context_dealloc` -/

/-- `context_dealloc` (_decimal.c:1522-1529: `context_clear`, then the object is freed), as what
Python can see of it: a `ctx.traps` or `ctx.flags` that outlives its context. For every heap and
live context: the context is gone; `len`, `iter`, `repr`, `copy`, `[]`, `[]=`, `del` and all six
comparisons of either of its `SignalDict`s raise `ValueError('invalid signal dict')`, whatever the
key, value or right operand, and change nothing; every other context is as it was, and so is
every other `SignalDict` (pointer and word); and no pointer is left into a context that is gone
(gh-146011). Wrong functions that fail: freeing the context without `context_clear` (a dangling
pointer, not `WF`), clearing only `traps`, clearing every context's `SignalDict`s, leaving the last
word readable. `h.WF` and `h.Linked cid` are type invariants (`context_new` establishes them,
`ContextNewExact`). -/
def ContextDeallocExact : Prop :=
  ∀ (h : SdHeap) (cid : Nat), h.WF → h.Linked cid →
    (contextDeallocH h cid).ctxs cid = none ∧
    (∀ i, i ≠ cid → (contextDeallocH h cid).ctxs i = h.ctxs i) ∧
    (∀ sd, sd = h.trapsOf cid ∨ sd = h.flagsOf cid →
      sdLen (contextDeallocH h cid) sd = .error (.valueError "invalid signal dict") ∧
      sdIter (contextDeallocH h cid) sd = .error (.valueError "invalid signal dict") ∧
      sdRepr (contextDeallocH h cid) sd = .error (.valueError "invalid signal dict") ∧
      sdCopy (contextDeallocH h cid) sd = .error (.valueError "invalid signal dict") ∧
      (∀ key, sdGetitem (contextDeallocH h cid) sd key = .error (.valueError "invalid signal dict")) ∧
      (∀ key value, sdSetitem (contextDeallocH h cid) sd key value =
        (contextDeallocH h cid, .err (.valueError "invalid signal dict"))) ∧
      (∀ w op, sdRichcompare (contextDeallocH h cid) sd w op =
        (contextDeallocH h cid, .err (.valueError "invalid signal dict")))) ∧
    (∀ sd, sd ≠ h.trapsOf cid → sd ≠ h.flagsOf cid →
      (contextDeallocH h cid).sds sd = h.sds sd ∧ (contextDeallocH h cid).view sd = h.view sd) ∧
    (contextDeallocH h cid).WF

theorem contextDeallocExact_proven : ContextDeallocExact := by
  intro h cid hw hl
  have hnull : ∀ sd, sd = h.trapsOf cid ∨ sd = h.flagsOf cid → (contextDeallocH h cid).view sd = none := by
    intro sd hs
    have : (contextDeallocH h cid).sds sd = none := by
      simp only [contextDeallocH, contextClear, upd]
      rcases hs with e | e <;> simp [e]
    simp [SdHeap.view, this]
  refine ⟨by simp [contextDeallocH, upd], fun i hi => by simp [contextDeallocH, contextClear, upd, hi],
    fun sd hs => ?_, fun sd h1 h2 => ?_, dealloc_wf h cid hw hl⟩
  · have hv := hnull sd hs
    refine ⟨by simp [sdLen, hv, signaldictLen, invalidSdMsg], by simp [sdIter, hv, signaldictIter, invalidSdMsg],
      by simp [sdRepr, hv, signaldictRepr, invalidSdMsg], by simp [sdCopy, hv, signaldictCopy, invalidSdMsg],
      fun key => sdGetitemExact_proven.1 _ sd key hv, fun key value => sdSetitemExact_proven.1 _ sd key value hv,
      fun w op => sdRichcompareExact_proven.1 _ sd w op hv⟩
  · have hs : (contextDeallocH h cid).sds sd = h.sds sd := by simp [contextDeallocH, contextClear, upd, h1, h2]
    refine ⟨hs, ?_⟩
    simp only [SdHeap.view, hs]
    cases e : h.sds sd with
    | none => rfl
    | some p =>
      obtain ⟨c, w⟩ := p
      have : c ≠ cid := by
        intro ec
        subst ec
        rcases hl.2.2.2.2 sd w e with e' | e'
        · exact h1 e'
        · exact h2 e'
      simp [contextDeallocH, contextClear, upd, this]

end PyLean.Decimal
