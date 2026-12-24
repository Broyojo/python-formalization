import PyLean.Decimal.CCtxObjProps

/-!
`_decimal`'s signal words and `SignalDict` objects as Python sees them (Modules/_decimal/_decimal.c,
CPython 3.15.2): `flags_as_exception`, `exception_as_flag`, `flags_as_list`, `signals_as_list`,
`list_as_flags`; the `SignalDict` slots `signaldict_init`, `_len`, `_iter`, `_repr`, `copy`; the
context's `traps`/`flags` attributes (`context_getattr`), their setters, and what `context_clear`
leaves behind; `rounding`; `repr(context)`; the `BasicContext` and `ExtendedContext` templates.

A `SignalDict` holds a pointer `flags` into a context's `mpd_context_t` (its `traps` or `status`
word), or `NULL`. `SdHeap` keeps the contexts by id, the two `SignalDict` objects each context
created (`context_new`, :1450-1466), and every `SignalDict` object's pointer. A `SignalDict` holds
no reference to its context, so a context can die while its `SignalDict`s live; since gh-146011
`context_clear` sets their pointers to `NULL` first (:1504-1514).

Scope: classes by identity (`PyDecSignalDict_Check` is `SdArg.sd`); `PyObject_GenericGetAttr` is a
parameter (`generic`), which may run any descriptor and raise.
-/

namespace PyLean.Decimal

open PyLean

/-! ## The heap of contexts and `SignalDict`s -/

/-- Which word of a context a `SignalDict` points at: `&ctx->traps` or `&ctx->status`. -/
inductive Word where
  | traps
  | status
  deriving Repr, DecidableEq, Inhabited

def Word.get (c : CContext) : Word → Status
  | .traps => c.traps
  | .status => c.status

/-- Contexts by id, the ids of each context's `traps` and `flags` `SignalDict` objects
(`((PyDecContextObject *)ctx)->traps`, `->flags`), and each `SignalDict` object's pointer:
`none` for `NULL`, `some (cid, w)` for word `w` of context `cid`. -/
structure SdHeap where
  ctxs : Nat → Option CContext
  trapsOf : Nat → Nat
  flagsOf : Nat → Nat
  sds : Nat → Option (Nat × Word)

/-- No `SignalDict` points into a context that is gone (what gh-146011 established). -/
def SdHeap.WF (h : SdHeap) : Prop := ∀ sd cid w, h.sds sd = some (cid, w) → (h.ctxs cid).isSome

/-- Context `cid` is alive with its two `SignalDict`s pointing at its `traps` and `status`, and no
other `SignalDict` points into it (only `context_new` makes such pointers, :1450-1466). -/
def SdHeap.Linked (h : SdHeap) (cid : Nat) : Prop :=
  (h.ctxs cid).isSome ∧ h.trapsOf cid ≠ h.flagsOf cid ∧
  h.sds (h.trapsOf cid) = some (cid, .traps) ∧ h.sds (h.flagsOf cid) = some (cid, .status) ∧
  ∀ sd w, h.sds sd = some (cid, w) → sd = h.trapsOf cid ∨ sd = h.flagsOf cid

/-- `SdFlagAddr(self)` and `SdFlags(self)` (_decimal.c:246-247): the word a `SignalDict` reads, or
`none` for a `NULL` pointer. (A pointer into a dead context is excluded by `SdHeap.WF`.) -/
def SdHeap.view (h : SdHeap) (sd : Nat) : SigObj :=
  match h.sds sd with
  | none => none
  | some (cid, w) =>
    match h.ctxs cid with
    | some c => some (w.get c)
    | none => none

/-- `signaldict_init`, _decimal.c:674-680: `SdFlagAddr(self) = NULL`, whatever the arguments, and
success. It runs for `SignalDict()` and for `ctx.traps.__init__()` alike. -/
def signaldictInit (h : SdHeap) (sd : Nat) : SdHeap := { h with sds := upd h.sds sd none }

/-- The `SignalDict` slots on the object `sd` of a heap (`signaldict_len`, :682-689;
`signaldict_iter`, :691-699; `signaldict_repr`, :762-788; `signaldict_copy`, :826-834;
`signaldict_getitem`, :701-716). -/
def sdLen (h : SdHeap) (sd : Nat) : Py Nat := signaldictLen (h.view sd)
def sdIter (h : SdHeap) (sd : Nat) : Py (List Signal) := signaldictIter (h.view sd)
def sdRepr (h : SdHeap) (sd : Nat) : Py String := signaldictRepr (h.view sd)
def sdCopy (h : SdHeap) (sd : Nat) : Py SigDict := signaldictCopy (h.view sd)
def sdGetitem (h : SdHeap) (sd : Nat) (k : SigKey) : Py Bool := signaldictGetitem (h.view sd) k

/-! ## `context_getattr` and `context_clear` -/

/-- An attribute name: a str (`PyUnicode_Check`, subclasses included), whose code points
`PyUnicode_CompareWithASCIIString` compares with the C string (Objects/unicodeobject.c:11124-11166:
equal only for the same length, so `"traps\x00"` is not `"traps"`), or another object. -/
inductive AttrName where
  | str (s : String)
  | other

/-- What `context_getattr` returns: a `SignalDict` object by id (a new reference to the same
object), or what `PyObject_GenericGetAttr` returns. -/
inductive AttrOut (β : Type) where
  | sd (id : Nat)
  | generic (r : β)

/-- `context_getattr`, _decimal.c:1296-1313: for a str equal to `"traps"` or `"flags"` the
context's `SignalDict` object itself, before any lookup on the type; otherwise
`PyObject_GenericGetAttr(self, name)` (`generic`: `prec`, `Emax`, ... through the getset table, the
methods, or `AttributeError`; a non-str name is its `TypeError`). -/
def contextGetattr {β : Type} (generic : AttrName → Py β) (h : SdHeap) (cid : Nat) (name : AttrName) :
    Py (AttrOut β) :=
  match name with
  | .str s =>
    if s == "traps" then .ok (.sd (h.trapsOf cid))
    else if s == "flags" then .ok (.sd (h.flagsOf cid))
    else AttrOut.generic <$> generic name
  | .other => AttrOut.generic <$> generic name

/-- `context_clear`, _decimal.c:1498-1519 (the context's `tp_clear`, also run by `context_dealloc`,
:1522-1529): the `flags` pointers of its two `SignalDict`s become `NULL` (gh-146011), then
`Py_CLEAR` drops the context's references to them (no Python-visible effect beyond their
lifetime). -/
def contextClear (h : SdHeap) (cid : Nat) : SdHeap :=
  { h with sds := upd (upd h.sds (h.trapsOf cid) none) (h.flagsOf cid) none }

/-- `context_dealloc` (excluded row, :1521-1529): `context_clear`, then the context is gone. -/
def contextDeallocH (h : SdHeap) (cid : Nat) : SdHeap :=
  { contextClear h cid with ctxs := upd h.ctxs cid none }

/-! ## The `traps` and `flags` setters -/

/-- The value assigned to `ctx.traps` or `ctx.flags` (or passed to `Context()` as other than a
list): a `SignalDict` object (`PyDecSignalDict_Check`), or another object. -/
inductive SdArg where
  | sd (id : Nat)
  | val (v : CtxArg)

/-- A C outcome: a value, a Python exception, or a crash of the interpreter. -/
inductive CRes (α : Type) where
  | ok (a : α)
  | err (e : PyExc)
  | crash
  deriving Repr, DecidableEq

/-- `context_settraps_dict`, _decimal.c:1163-1186, and `context_setstatus_dict`, :1229-1252: a
`SignalDict` gives `SdFlags(value)`, read through its pointer without a `NULL` check (a `NULL`
pointer is a crash); anything else goes through `dict_as_flags` (its error is returned); then
`mpd_qsettraps`/`mpd_qsetstatus` (libmpdec/context.c:237-255, refusing only bits above
`MPD_Max_status`, which no signal word has, so its `INTERNAL_ERROR_INT` is unreachable). -/
def contextSetWordDict (w : Word) (h : SdHeap) (c : CContext) (v : SdArg) : CRes CContext :=
  let set (f : Status) : CContext := match w with
    | .traps => { c with traps := f }
    | .status => { c with status := f }
  match v with
  | .sd id =>
    match h.view id with
    | none => .crash
    | some f => .ok (set f)
  | .val v =>
    match dictAsFlags v with
    | .ok f => .ok (set f)
    | .error e => .err e

def contextSettrapsDictH (h : SdHeap) (c : CContext) (v : SdArg) : CRes CContext := contextSetWordDict .traps h c v
def contextSetstatusDictH (h : SdHeap) (c : CContext) (v : SdArg) : CRes CContext := contextSetWordDict .status h c v

/-! ## `rounding` -/

/-- `context_getround`, _decimal.c:898-905: `state->round_map[mpd_getround(CTX(self))]`, the
module's interned string for the mode (`round_map` is filled from `mpd_round_string`,
:7938-7941, in `mpd_rnd_t` order, which `Rounding.name` names). -/
def contextGetround (c : CContext) : String := c.round.name

/-! ## Properties -/

theorem flagsAsExceptionC_io (st : Status) (h : hasSignal st .invalidOperation = true) :
    flagsAsExceptionC st = .ok .invalidOperation := by
  simp [flagsAsExceptionC, flagsAsException, signalMap, h]

theorem flagsAsExceptionC_has (st : Status) (s : Signal) (h : flagsAsExceptionC st = .ok s) :
    hasSignal st s = true := by
  unfold flagsAsExceptionC at h
  split at h
  · rename_i t ht
    cases h
    exact List.find?_some ht
  · cases h

theorem listAsFlags_ok_iff : ∀ (l : List SigKey),
    (∀ k ∈ l, k.isSig = true) → ∃ st, listAsFlags l = .ok st ∧
      ∀ s, hasSignal st s = decide (SigKey.sig s ∈ l)
  | [], _ => ⟨[], rfl, fun s => by simp [hasSignal_nil]⟩
  | k :: rest, h => by
    obtain ⟨st, hst, hs⟩ := listAsFlags_ok_iff rest (fun k hk => h k (List.mem_cons_of_mem _ hk))
    cases k with
    | other => exact absurd (h _ (List.mem_cons_self ..)) (by simp [SigKey.isSig])
    | sig t =>
      refine ⟨orBits t.flagBits st, ?_, fun s => ?_⟩
      · simp only [listAsFlags, exceptionAsFlag, hst, bind, Except.bind, pure, Except.pure]
      · rw [hasSignal_or, hasSignal_flagBits, hs]
        by_cases e : t = s
        · subst e; simp
        · have : SigKey.sig s ≠ SigKey.sig t := fun h' => e (by cases h'; rfl)
          simp [e, this]

theorem listAsFlags_err : ∀ (l : List SigKey), (∃ k ∈ l, k.isSig = false) →
    listAsFlags l = .error (.keyError invalidSignalsKeyStr)
  | [], ⟨_, hk, _⟩ => by cases hk
  | k :: rest, ⟨k', hk', hs⟩ => by
    cases k with
    | other => rfl
    | sig t =>
      rcases List.mem_cons.1 hk' with e | e
      · subst e; cases hs
      · simp only [listAsFlags, exceptionAsFlag, listAsFlags_err rest ⟨k', e, hs⟩, bind, Except.bind]

theorem signalMap_nodup : signalMap.Nodup := by decide

/-- The signal lists of a status word (_decimal.c:418-524), for every word and every list.

`flags_as_exception` gives the first `signal_map` row that meets the word, so `InvalidOperation`
wins whenever any of its seven condition bits is set (`_pydecimal`'s `_raise_error` takes the
signal of the condition instead, and lists start at `Clamped`), each signal's own word gives that
signal, the result always meets the word, and the empty word is
`RuntimeError('internal error in flags_as_exception')` (`runtime_error_ptr`, unreachable from
`dec_addstatus`, which calls it only with a non-empty trapped word). `exception_as_flag` takes a
signal class to its flag and refuses anything else with `KeyError(invalid_signals_err)`.
`flags_as_list` (the argument of a trapped signal's exception) lists the `cond_map` conditions
first and then the signals after `InvalidOperation`: a full `IEEE_Invalid_operation` word lists
the five conditions and not `FpuError`/`MallocError` (no `cond_map` row without
`EXTRA_FUNCTIONALITY`), a lone `MPD_Division_undefined` lists `DivisionUndefined`, every other
signal lists itself. `signals_as_list` lists exactly the signals the word meets, each once, in
`signal_map` order. `list_as_flags` of a list of signals is a word meeting exactly those signals;
any element that is not a signal class (an int, a str, an instance) is the `KeyError`, whatever
precedes it. Wrong functions that fail: `_pydecimal`'s Clamped-first order, listing
`InvalidOperation` for each of its bits, ignoring non-signal elements, a `KeyError` with another
text. -/
def CSignalListsExact : Prop :=
  (∀ st : Status, hasSignal st .invalidOperation = true → flagsAsExceptionC st = .ok .invalidOperation) ∧
  (∀ s : Signal, flagsAsExceptionC s.flagBits = .ok s) ∧
  (∀ st s, flagsAsExceptionC st = .ok s → hasSignal st s = true) ∧
  flagsAsExceptionC [] = .error (.named "RuntimeError" "internal error in flags_as_exception") ∧
  (∀ s : Signal, exceptionAsFlag (.sig s) = .ok s.flagBits) ∧
  (∀ r hs eq hv prev, exceptionAsFlag (.other r hs eq hv prev) = .error (.keyError invalidSignalsKeyStr)) ∧
  flagsAsList ieeeInvalid = ["InvalidOperation", "ConversionSyntax", "DivisionImpossible", "DivisionUndefined",
    "InvalidContext"] ∧
  flagsAsList [.divisionUndefined] = ["DivisionUndefined"] ∧
  flagsAsList [.fpuError] = [] ∧
  (∀ s : Signal, s ≠ .invalidOperation → flagsAsList s.flagBits = [s.name]) ∧
  (∀ st s, s ∈ signalsAsList st ↔ hasSignal st s = true) ∧
  (∀ st, (signalsAsList st).Nodup ∧ (signalsAsList st).Sublist signalMap) ∧
  (∀ l : List SigKey, (∀ k ∈ l, k.isSig = true) → ∃ st, listAsFlags l = .ok st ∧
      ∀ s, hasSignal st s = decide (SigKey.sig s ∈ l)) ∧
  (∀ l : List SigKey, (∃ k ∈ l, k.isSig = false) → listAsFlags l = .error (.keyError invalidSignalsKeyStr))

theorem cSignalListsExact_proven : CSignalListsExact := by
  refine ⟨flagsAsExceptionC_io, fun s => by cases s <;> decide, flagsAsExceptionC_has, by decide,
    fun s => rfl, fun _ _ _ _ _ => rfl, by decide, by decide, by decide,
    fun s hs => by cases s <;> first | exact absurd rfl hs | decide,
    fun st s => by simp [signalsAsList, signal_mem_map],
    fun st => ⟨(List.filter_sublist).nodup signalMap_nodup, List.filter_sublist⟩,
    listAsFlags_ok_iff, listAsFlags_err⟩

theorem view_init_same (h : SdHeap) (sd : Nat) : (signaldictInit h sd).view sd = none := by
  simp [signaldictInit, SdHeap.view, upd]

theorem view_init_other (h : SdHeap) (sd sd' : Nat) (hne : sd' ≠ sd) :
    (signaldictInit h sd).view sd' = h.view sd' := by
  simp [signaldictInit, SdHeap.view, upd, hne]

theorem view_clear_traps (h : SdHeap) (cid : Nat) : (contextClear h cid).view (h.trapsOf cid) = none := by
  unfold contextClear SdHeap.view
  by_cases e : h.trapsOf cid = h.flagsOf cid <;> simp [upd, e]

theorem view_clear_flags (h : SdHeap) (cid : Nat) : (contextClear h cid).view (h.flagsOf cid) = none := by
  simp [contextClear, SdHeap.view, upd]

theorem view_clear_other (h : SdHeap) (cid sd : Nat) (h1 : sd ≠ h.trapsOf cid) (h2 : sd ≠ h.flagsOf cid) :
    (contextClear h cid).view sd = h.view sd := by
  simp [contextClear, SdHeap.view, upd, h1, h2]

theorem dealloc_wf (h : SdHeap) (cid : Nat) (hw : h.WF) (hl : h.Linked cid) : (contextDeallocH h cid).WF := by
  intro sd c w hs
  obtain ⟨_, _, _, _, honly⟩ := hl
  simp only [contextDeallocH, contextClear, upd] at hs ⊢
  by_cases e1 : sd = h.flagsOf cid
  · simp [e1] at hs
  · by_cases e2 : sd = h.trapsOf cid
    · simp [e1, e2] at hs
    · simp only [e1, e2, if_false] at hs
      by_cases ec : c = cid
      · subst ec
        rcases honly sd w hs with e | e
        · exact absurd e e2
        · exact absurd e e1
      · simp only [ec, if_false]; exact hw sd c w hs

/-- The `SignalDict` slots and the context's `traps`/`flags` attributes (_decimal.c:674-834,
:1296-1313, :1498-1519), for every heap.

A live `SignalDict` (its pointer reads a word `w`) has length 9, iterates the nine signals in
`signal_map` order, prints `{<class 'decimal.InvalidOperation'>:True, ...}` with each signal's bit
test, and copies to a plain dict of the nine signals. `signaldict_init` makes the pointer `NULL`
and touches nothing else, so `type(ctx.traps)()` and `ctx.traps.__init__()` leave a `SignalDict`
whose `len`, `iter`, `repr`, `copy` and `[]` all raise `ValueError('invalid signal dict')`
(`value_error_int`/`value_error_ptr`), while the context's word is unchanged. `ctx.traps` and
`ctx.flags` are the context's own two `SignalDict` objects (the same object each time, not a copy),
found before `PyObject_GenericGetAttr`, which every other name reaches. `context_clear` makes both
pointers `NULL`, leaves every other `SignalDict` and every context as they were, and after the
context is freed no pointer dangles (gh-146011): a surviving `ctx.traps` raises the `ValueError`.
Wrong functions that fail: `ctx.traps` returning a copy, a `SignalDict()` that is empty instead of
invalid, `context_clear` leaving the pointers, the repr in `_pydecimal`'s `Clamped`-first order. -/
def CSignalDictExact : Prop :=
  (∀ (h : SdHeap) sd w, h.view sd = some w →
    sdLen h sd = .ok 9 ∧ sdIter h sd = .ok signalMap ∧
    sdRepr h sd = .ok ("{" ++ ", ".intercalate (signalMap.map (fun s =>
      s!"<class '{s.fqname}'>:" ++ (if hasSignal w s then "True" else "False"))) ++ "}") ∧
    sdCopy h sd = .ok (signalMap.map (fun s => (s, hasSignal w s)))) ∧
  (∀ (h : SdHeap) sd k,
    sdLen (signaldictInit h sd) sd = .error (.valueError "invalid signal dict") ∧
    sdIter (signaldictInit h sd) sd = .error (.valueError "invalid signal dict") ∧
    sdRepr (signaldictInit h sd) sd = .error (.valueError "invalid signal dict") ∧
    sdCopy (signaldictInit h sd) sd = .error (.valueError "invalid signal dict") ∧
    sdGetitem (signaldictInit h sd) sd k = .error (.valueError "invalid signal dict") ∧
    (signaldictInit h sd).ctxs = h.ctxs ∧
    ∀ sd', sd' ≠ sd → (signaldictInit h sd).view sd' = h.view sd') ∧
  (sdRepr { ctxs := fun _ => some dfltCtx, trapsOf := fun _ => 0, flagsOf := fun _ => 1,
            sds := fun i => if i = 0 then some (0, .traps) else none } 0 =
    .ok "{<class 'decimal.InvalidOperation'>:True, <class 'decimal.FloatOperation'>:False, <class 'decimal.DivisionByZero'>:True, <class 'decimal.Overflow'>:True, <class 'decimal.Underflow'>:False, <class 'decimal.Subnormal'>:False, <class 'decimal.Inexact'>:False, <class 'decimal.Rounded'>:False, <class 'decimal.Clamped'>:False}") ∧
  (∀ {β : Type} (generic : AttrName → Py β) (h : SdHeap) cid,
    contextGetattr generic h cid (.str "traps") = .ok (.sd (h.trapsOf cid)) ∧
    contextGetattr generic h cid (.str "flags") = .ok (.sd (h.flagsOf cid)) ∧
    (∀ s, s ≠ "traps" → s ≠ "flags" → contextGetattr generic h cid (.str s) = AttrOut.generic <$> generic (.str s)) ∧
    contextGetattr generic h cid .other = AttrOut.generic <$> generic .other ∧
    (h.Linked cid → ∃ c, h.ctxs cid = some c ∧ h.view (h.trapsOf cid) = some c.traps ∧
      h.view (h.flagsOf cid) = some c.status)) ∧
  (∀ (h : SdHeap) cid,
    (contextClear h cid).view (h.trapsOf cid) = none ∧ (contextClear h cid).view (h.flagsOf cid) = none ∧
    (contextClear h cid).ctxs = h.ctxs ∧
    (∀ sd, sd ≠ h.trapsOf cid → sd ≠ h.flagsOf cid → (contextClear h cid).view sd = h.view sd) ∧
    (h.WF → h.Linked cid → (contextDeallocH h cid).WF ∧
      sdLen (contextDeallocH h cid) (h.trapsOf cid) = .error (.valueError "invalid signal dict") ∧
      sdRepr (contextDeallocH h cid) (h.flagsOf cid) = .error (.valueError "invalid signal dict")))

set_option maxRecDepth 100000 in
theorem cSignalDictExact_proven : CSignalDictExact := by
  refine ⟨fun h sd w hv => ?_, fun h sd k => ?_, by decide +kernel, fun generic h cid => ?_, fun h cid => ?_⟩
  · simp [sdLen, sdIter, sdRepr, sdCopy, hv, signaldictLen, signaldictIter, signaldictRepr,
      signaldictCopy, flagsAsDict]
  · refine ⟨?_, ?_, ?_, ?_, ?_, rfl, fun sd' hne => view_init_other h sd sd' hne⟩ <;>
      simp [sdLen, sdIter, sdRepr, sdCopy, sdGetitem, view_init_same, signaldictLen, signaldictIter,
        signaldictRepr, signaldictCopy, signaldictGetitem, invalidSd, invalidSdMsg]
  · refine ⟨rfl, rfl, fun s h1 h2 => ?_, rfl, fun hl => ?_⟩
    · simp [contextGetattr, h1, h2]
    · obtain ⟨hc, _, ht, hf, _⟩ := hl
      cases e : h.ctxs cid with
      | none => rw [e] at hc; cases hc
      | some c => exact ⟨c, rfl, by simp [SdHeap.view, ht, e, Word.get], by simp [SdHeap.view, hf, e, Word.get]⟩
  · refine ⟨view_clear_traps h cid, view_clear_flags h cid, rfl, fun sd h1 h2 => view_clear_other h cid sd h1 h2,
      fun hw hl => ⟨dealloc_wf h cid hw hl, ?_, ?_⟩⟩
    · have : (contextDeallocH h cid).view (h.trapsOf cid) = none := by
        unfold contextDeallocH contextClear SdHeap.view
        by_cases e : h.trapsOf cid = h.flagsOf cid <;> simp [upd, e]
      simp [sdLen, this, signaldictLen, invalidSdMsg]
    · have : (contextDeallocH h cid).view (h.flagsOf cid) = none := by
        simp [contextDeallocH, contextClear, SdHeap.view, upd]
      simp [sdRepr, this, signaldictRepr, invalidSdMsg]

/-- `ctx.traps = v` and `ctx.flags = v` (and the non-list branches of `Context(traps=v, flags=v)`),
and their list forms (`context_settraps_list`, _decimal.c:1144-1161; `context_setstatus_list`,
:1209-1227), for every heap, context and value.

A list of signal classes replaces the word with exactly those signals (it does not merge with the
old word); a list with any other element is `KeyError(invalid_signals_err)` and nothing changes.
A `SignalDict` whose pointer reads a word copies that word; a dict goes through `dict_as_flags`
(its `TypeError`/`KeyError` returned, nothing changed); a `SignalDict` whose pointer is `NULL`
(`SignalDict()`, `ctx.traps.__init__()`, or one that outlived its context) crashes the
interpreter: `SdFlags(value)` reads through it without the check every slot makes. Only the
named word changes. Wrong functions that fail: OR-ing into the old traps, setting `status` for
`traps`, treating a `NULL` `SignalDict` as invalid (`ValueError`), refusing a `SignalDict`. -/
def CSetWordExact : Prop :=
  (∀ (c : CContext) (l : List SigKey), (∀ k ∈ l, k.isSig = true) →
    (∃ st, contextSettrapsList c l = .ok { c with traps := st } ∧ ∀ s, hasSignal st s = decide (SigKey.sig s ∈ l)) ∧
    (∃ st, contextSetstatusList c l = .ok { c with status := st } ∧ ∀ s, hasSignal st s = decide (SigKey.sig s ∈ l))) ∧
  (∀ (c : CContext) (l : List SigKey), (∃ k ∈ l, k.isSig = false) →
    contextSettrapsList c l = .error (.keyError invalidSignalsKeyStr) ∧
    contextSetstatusList c l = .error (.keyError invalidSignalsKeyStr)) ∧
  (∀ (h : SdHeap) (c : CContext) id w, h.view id = some w →
    contextSettrapsDictH h c (.sd id) = .ok { c with traps := w } ∧
    contextSetstatusDictH h c (.sd id) = .ok { c with status := w }) ∧
  (∀ (h : SdHeap) (c : CContext) id, h.view id = none →
    contextSettrapsDictH h c (.sd id) = .crash ∧ contextSetstatusDictH h c (.sd id) = .crash) ∧
  (∀ (h : SdHeap) (c : CContext) v,
    (∀ f, dictAsFlags v = .ok f → contextSettrapsDictH h c (.val v) = .ok { c with traps := f } ∧
      contextSetstatusDictH h c (.val v) = .ok { c with status := f }) ∧
    (∀ e, dictAsFlags v = .error e → contextSettrapsDictH h c (.val v) = .err e ∧
      contextSetstatusDictH h c (.val v) = .err e)) ∧
  (∀ c : CContext, dictAsFlags (.obj none) = .error (.typeError "argument must be a signal dict") ∧
    contextSettrapsDictH ⟨fun _ => none, id, id, fun _ => none⟩ c (.val (.obj none)) =
      .err (.typeError "argument must be a signal dict"))

theorem cSetWordExact_proven : CSetWordExact := by
  refine ⟨fun c l hl => ?_, fun c l hl => ?_, fun h c id w hv => ?_, fun h c id hv => ?_, fun h c v => ?_,
    fun c => ⟨rfl, rfl⟩⟩
  · obtain ⟨st, hst, hs⟩ := listAsFlags_ok_iff l hl
    exact ⟨⟨st, by simp [contextSettrapsList, hst, bind, Except.bind, pure, Except.pure], hs⟩,
      ⟨st, by simp [contextSetstatusList, hst, bind, Except.bind, pure, Except.pure], hs⟩⟩
  · have e := listAsFlags_err l hl
    exact ⟨by simp [contextSettrapsList, e, bind, Except.bind], by simp [contextSetstatusList, e, bind, Except.bind]⟩
  · exact ⟨by simp [contextSettrapsDictH, contextSetWordDict, hv], by simp [contextSetstatusDictH, contextSetWordDict, hv]⟩
  · exact ⟨by simp [contextSettrapsDictH, contextSetWordDict, hv], by simp [contextSetstatusDictH, contextSetWordDict, hv]⟩
  · refine ⟨fun f hf => ?_, fun e he => ?_⟩
    · exact ⟨by simp [contextSettrapsDictH, contextSetWordDict, hf], by simp [contextSetstatusDictH, contextSetWordDict, hf]⟩
    · exact ⟨by simp [contextSettrapsDictH, contextSetWordDict, he], by simp [contextSetstatusDictH, contextSetWordDict, he]⟩

/-- Invariant: Python code cannot crash the interpreter. Assigning any object to `ctx.traps` or
`ctx.flags` returns or raises. -/
def CSetWordNoCrash : Prop :=
  ∀ (h : SdHeap) (c : CContext) (v : SdArg), contextSettrapsDictH h c v ≠ .crash

/-- Refuted: `c.traps = type(c.traps)()` (a `SignalDict` just initialised, pointer `NULL`) crashes;
so does `Context(flags=t)` with a `t` that outlived its context (`context_clear` made it `NULL`). -/
theorem cSetWordNoCrash_refuted : ¬CSetWordNoCrash := by
  intro hno
  let h0 : SdHeap := { ctxs := fun i => if i = 0 then some dfltCtx else none, trapsOf := fun _ => 1,
                       flagsOf := fun _ => 2, sds := fun i => if i = 1 then some (0, .traps)
                         else if i = 2 then some (0, .status) else none }
  -- `SignalDict()`: a new object (id 3) whose `signaldict_init` sets its pointer to `NULL`.
  have := hno h0 dfltCtx (.sd 3)
  exact this (by simp [contextSettrapsDictH, contextSetWordDict, SdHeap.view, h0])

/-- The `rounding` attribute (`context_getround`, _decimal.c:898-905; `context_setround`,
:1084-1102, through `getround` and `type_error_int`), for every context and value.

Assigning a str equal to a mode name sets that mode (only the mode changes), and reading it back
gives that name; reading always gives one of the eight names; any other value, a str subclass
holding another text, or an object whose `__eq__` says yes (no `__eq__` is called) is
`TypeError(invalid_rounding_err)`, the exact constant, and nothing changes (`mpd_qsetround`'s
failure, `INTERNAL_ERROR_INT`, is unreachable after `getround`). Wrong functions that fail:
returning the mode's index, a fixed name, `_pydecimal`'s message for a non-str
(`"valid values for rounding are:..."` with other spacing is a different constant), accepting
`'round_up'`. -/
def CRoundingAttrExact : Prop :=
  (∀ (c : CContext) (r : Rounding), contextSetround c (.str r.name) = .ok { c with round := r } ∧
    contextGetround { c with round := r } = r.name) ∧
  (∀ c : CContext, contextGetround c ∈ roundingModes.map Rounding.name) ∧
  (∀ (c : CContext) (s : String), roundingOfName s = none →
    contextSetround c (.str s) = .error (.typeError invalidRoundingErr)) ∧
  (∀ (c : CContext) (v : CtxArg), (∀ s, v ≠ .str s) → contextSetround c v = .error (.typeError invalidRoundingErr)) ∧
  roundingOfName "round_up" = none ∧
  invalidRoundingErr = "valid values for rounding are:\n  [ROUND_CEILING, ROUND_FLOOR, ROUND_UP, ROUND_DOWN,\n   ROUND_HALF_UP, ROUND_HALF_DOWN, ROUND_HALF_EVEN,\n   ROUND_05UP]"

theorem cRoundingAttrExact_proven : CRoundingAttrExact := by
  refine ⟨fun c r => ⟨?_, rfl⟩, fun c => ?_, fun c s hs => ?_, fun c v hv => ?_, by decide, rfl⟩
  · simp [contextSetround, getRound_name, bind, Except.bind, pure, Except.pure]
  · unfold contextGetround; cases c.round <;> decide
  · simp [contextSetround, getRound, hs, bind, Except.bind]
  · cases v with
    | str s => exact absurd rfl (hv s)
    | _ => rfl

/-- `repr(context)` (`context_repr`, _decimal.c:1569-1599, with `mpd_lsnprint_signals`,
libmpdec/io.c:1534-1575) and the `BasicContext`/`ExtendedContext` templates (`init_basic_context`,
_decimal.c:1601-1612; `init_extended_context`, :1614-1624), for every context.

The repr prints prec, the mode name, Emin, Emax, capitals, clamp and the two words; a word lists
its signals in status-bit order with `InvalidOperation` once, at its first bit (so the default
traps print `[InvalidOperation, DivisionByZero, Overflow]`, where `_pydecimal` prints
`[DivisionByZero, Overflow, InvalidOperation]`). `BasicContext` is `dflt_ctx` with prec 9,
`ROUND_HALF_UP`, traps `InvalidOperation`, `DivisionByZero`, `Overflow`, `Underflow`, `Clamped`
(the docs: "All traps are enabled ... except Inexact, Rounded, and Subnormal"; `FloatOperation`,
added later, is not trapped in either twin), no flags, capitals 1; `ExtendedContext` has prec 9,
`ROUND_HALF_EVEN`, no traps, no flags. `CTemplatesExact` (CPins.lean) relates them to
`_pydecimal`'s templates (_pydecimal.py:6172-6176, :6178-6182). Wrong functions that fail: listing `InvalidOperation` for
each of its bits, `signal_map` order, `ROUND_HALF_EVEN` in `BasicContext`, trapping `Inexact`. -/
def CContextReprExact : Prop :=
  (∀ c : CContext, contextReprC c =
    s!"Context(prec={c.prec}, rounding={c.round.name}, Emin={c.emin}, Emax={c.emax}, " ++
    s!"capitals={c.capitals}, clamp={c.clamp}, flags={lsnprintSignals c.status}, " ++
    s!"traps={lsnprintSignals c.traps})") ∧
  lsnprintSignals dfltCtx.traps = "[InvalidOperation, DivisionByZero, Overflow]" ∧
  lsnprintSignals ieeeInvalid = "[InvalidOperation]" ∧
  lsnprintSignals [.divisionByZero, .divisionUndefined] = "[DivisionByZero, InvalidOperation]" ∧
  lsnprintSignals [] = "[]" ∧
  contextReprC basicContextC = "Context(prec=9, rounding=ROUND_HALF_UP, Emin=-999999, Emax=999999, capitals=1, clamp=0, flags=[], traps=[Clamped, InvalidOperation, DivisionByZero, Overflow, Underflow])" ∧
  contextReprC extendedContextC = "Context(prec=9, rounding=ROUND_HALF_EVEN, Emin=-999999, Emax=999999, capitals=1, clamp=0, flags=[], traps=[])" ∧
  (basicContextC.prec = 9 ∧ basicContextC.round = .halfUp ∧ basicContextC.status = [] ∧
    basicContextC.capitals = 1 ∧ basicContextC.clamp = 0 ∧ basicContextC.emax = 999999 ∧
    basicContextC.emin = -999999 ∧
    ∀ s, hasSignal basicContextC.traps s = decide (s ∈ [Signal.divisionByZero, .overflow, .invalidOperation, .clamped, .underflow])) ∧
  (extendedContextC.prec = 9 ∧ extendedContextC.round = .halfEven ∧ extendedContextC.status = [] ∧
    extendedContextC.traps = [] ∧ extendedContextC.capitals = 1 ∧ extendedContextC.clamp = 0)

set_option maxRecDepth 100000 in
theorem cContextReprExact_proven : CContextReprExact := by
  refine ⟨fun c => rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s => by cases s <;> decide⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

end PyLean.Decimal
