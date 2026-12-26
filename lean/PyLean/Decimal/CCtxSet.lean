import PyLean.Decimal.CSdHeap

/-!
Writing a `_decimal` context (Modules/_decimal/_decimal.c, CPython 3.15.2): the setters of `prec`,
`Emin`, `Emax`, `capitals` and `clamp` (:954-1011, :1105-1121, :1255-1272), `context_setattr`
(:1316-1334), `context_new` (:1435-1486) and `Context.__init__` (`context_init_impl`, :1557-1567, and
`context_setattrs`, :1337-1395), on the heap of `CSignals.lean`.

A failing call keeps what was written before the failure, so every function returns the heap beside
its outcome. Python code called by `dict_as_flags` may change the heap; the context being written
stays alive during the call (the caller holds a reference to it), which the theorems state as
`h'.ctxs cid = some c'`; without it the model says `.crash`, an outcome C cannot reach.
-/

namespace PyLean.Decimal

open PyLean

/-! ## Models -/

/-- `PyLong_AsSsize_t(NULL)`: `PyErr_BadInternalCall()` (Objects/longobject.c:713-716), a `SystemError`
whose text holds the C file and line (`~`). It is reached by `type(ctx).prec.__delete__(ctx)`: the
getset descriptor calls the setter with `NULL`, past `context_setattr`'s own check. -/
def ssizeNull : PyExc := .named "SystemError" "~bad argument to internal function"

/-- The setter of a numeric field on the context `cid`: `set` is `contextSetprec`, `contextSetemin`,
`contextSetemax`, `contextSetcapitals` or `contextSetclamp` (CContext.lean), whose first statement is
`PyLong_AsSsize_t(value)` and which writes only when it succeeds; `value = none` is `NULL`. -/
def ctxNumSetter (set : CContext → CtxArg → Py CContext) (h : SdHeap) (cid : Nat) (value : Option CtxArg) :
    SdHeap × CRes Unit :=
  match h.ctxs cid with
  | none => (h, .crash)
  | some c =>
    match value with
    | none => (h, .err ssizeNull)
    | some v =>
      match set c v with
      | .error e => (h, .err e)
      | .ok c' => (h.setCtx cid c', .ok ())

/-- A value assigned to an attribute of a context or passed to `Context()`: a `SignalDict`, a dict or
frozendict whose lookups and truth tests may run any Python code, or a value of `CtxArg`. -/
inductive SetVal where
  | sd (id : Nat)
  | dict (d : AnyDict SdHeap)
  | val (v : CtxArg)

/-- `PyAnyDict_Check`. (A `SignalDict` is not a dict: its bases are `SignalDictMixin` and
`MutableMapping`.) -/
def SetVal.anyDict : SetVal → Option (AnyDict SdHeap)
  | .dict d => some d
  | .val (.dict l) => some (.ofItems l)
  | _ => none

/-- The value as the numeric setters and `getround` see it: a `SignalDict` or a dict is neither an int
nor a str. -/
def SetVal.arg : SetVal → CtxArg
  | .val v => v
  | _ => .obj

/-- `value != Py_None`, negated. -/
def SetVal.isNone : SetVal → Bool
  | .val .none => true
  | _ => false

/-- `ctx = CTX(self); mpd_qsettraps(ctx, flags)` or `mpd_qsetstatus` (it refuses only bits no signal
word has, so its `INTERNAL_ERROR_INT` is unreachable). -/
def writeWord (w : Word) (h : SdHeap) (cid : Nat) (f : Status) : SdHeap × CRes Unit :=
  match h.ctxs cid with
  | none => (h, .crash)
  | some c => (h.setCtx cid (w.set c f), .ok ())

/-- `context_settraps_dict`, _decimal.c:1164-1186, and `context_setstatus_dict`, :1230-1252, with the
heap: a `SignalDict` is read through its pointer with no `NULL` check (a crash,
python/cpython#161389); anything else goes to `dict_as_flags`; then the word is written. -/
def ctxSetWordH (w : Word) (h : SdHeap) (cid : Nat) (v : SetVal) : SdHeap × CRes Unit :=
  match v with
  | .sd id =>
    match h.view id with
    | none => (h, .crash)
    | some f => writeWord w h cid f
  | v =>
    match v.anyDict with
    | none => (h, .err notSignalDict)
    | some d =>
      match dictAsFlagsS d h with
      | (h, .error e) => (h, .err e.exc)
      | (h, .ok f) => writeWord w h cid f

/-- `context_settraps_list`, _decimal.c:1145-1161, and `context_setstatus_list`, :1210-1227. -/
def ctxSetWordList (w : Word) (h : SdHeap) (cid : Nat) (l : List SigKey) : SdHeap × CRes Unit :=
  match listAsFlags l with
  | .error e => (h, .err e)
  | .ok f => writeWord w h cid f

/-- `PyObject_GenericSetAttr(self, name, value)` and its effect on the heap. -/
abbrev GenericSet := SdHeap → Nat → AttrName → SetVal → SdHeap × CRes Unit

/-- `context_setattr`, _decimal.c:1316-1334; `value = none` is `NULL` (`del ctx.x`). -/
def contextSetattrH (generic : GenericSet) (h : SdHeap) (cid : Nat) (name : AttrName)
    (value : Option SetVal) : SdHeap × CRes Unit :=
  match value with
  | none => (h, .err (.named "AttributeError" "context attributes cannot be deleted"))
  | some v =>
    match name with
    | .str s =>
      if s == "traps" then ctxSetWordH .traps h cid v
      else if s == "flags" then ctxSetWordH .status h cid v
      else generic h cid name v
    | .other => generic h cid name v

/-- `context_getsets`, _decimal.c:1759-1773 (without the `EXTRA_FUNCTIONALITY` rows): the setter of
each name. -/
def ctxGetset : String → Option (CContext → CtxArg → Py CContext)
  | "prec" => some contextSetprec
  | "Emax" => some contextSetemax
  | "Emin" => some contextSetemin
  | "rounding" => some contextSetround
  | "capitals" => some contextSetcapitals
  | "clamp" => some contextSetclamp
  | _ => none

/-- `PyObject_GenericSetAttr` on a context whose type is `Context`, or a subclass that does not
redefine the name: a getset descriptor is a data descriptor, so its setter is called (Objects/object.c,
`_PyObject_GenericSetAttrWithDict`); every other name (a method, an unknown name, a name a subclass
defines, a name that is not a str) is `rest`. -/
def ctxGeneric (rest : GenericSet) : GenericSet := fun h cid name v =>
  match name with
  | .str s =>
    match ctxGetset s with
    | some set => ctxNumSetter set h cid (some v.arg)
    | none => rest h cid name v
  | .other => rest h cid name v

/-- The keyword arguments of `Context.__init__`; `None` when not given. -/
structure InitArgs where
  prec : SetVal := .val .none
  rounding : SetVal := .val .none
  emin : SetVal := .val .none
  emax : SetVal := .val .none
  capitals : SetVal := .val .none
  clamp : SetVal := .val .none
  flags : SetVal := .val .none
  traps : SetVal := .val .none

/-- `if (x != Py_None && set(self, x) < 0) return -1;` and then the rest. -/
def initStep (x : SetVal) (set : SdHeap → SdHeap × CRes Unit) (k : SdHeap → SdHeap × CRes Unit)
    (h : SdHeap) : SdHeap × CRes Unit :=
  if x.isNone then k h
  else
    match set h with
    | (h, .ok ()) => k h
    | (h, .err e) => (h, .err e)
    | (h, .crash) => (h, .crash)

/-- The `traps` and `status` branches of `context_setattrs`, _decimal.c:1361-1392: `PyList_Check`
first, else the dict setter. -/
def ctxSetWordAny (w : Word) (h : SdHeap) (cid : Nat) (v : SetVal) : SdHeap × CRes Unit :=
  match v with
  | .val (.list l) => ctxSetWordList w h cid l
  | v => ctxSetWordH w h cid v

/-- `context_init_impl`, _decimal.c:1557-1567, which is `context_setattrs`, :1337-1395: each argument
that is not `None`, in the order prec, rounding, Emin, Emax, capitals, clamp, traps, flags, through its
setter; the first failure returns, leaving what was already written. -/
def contextInitH (h : SdHeap) (cid : Nat) (a : InitArgs) : SdHeap × CRes Unit :=
  initStep a.prec (fun h => ctxNumSetter contextSetprec h cid (some a.prec.arg)) (
  initStep a.rounding (fun h => ctxNumSetter contextSetround h cid (some a.rounding.arg)) (
  initStep a.emin (fun h => ctxNumSetter contextSetemin h cid (some a.emin.arg)) (
  initStep a.emax (fun h => ctxNumSetter contextSetemax h cid (some a.emax.arg)) (
  initStep a.capitals (fun h => ctxNumSetter contextSetcapitals h cid (some a.capitals.arg)) (
  initStep a.clamp (fun h => ctxNumSetter contextSetclamp h cid (some a.clamp.arg)) (
  initStep a.traps (fun h => ctxSetWordAny .traps h cid a.traps) (
  initStep a.flags (fun h => ctxSetWordAny .status h cid a.flags) (
  fun h => (h, .ok ()))))))))) h

/-- `context_new`, _decimal.c:1435-1486: a new object `cid`; two calls of `SignalDict()` (`t`, then `f`),
each through `signaldict_init`, so with a `NULL` pointer; `*ctx = *CTX(default_context_template)`, or
`dflt_ctx` when there is no template yet (only while the module is being initialised); the two pointers
set to the new context's own `traps` and `status` words; `CtxCaps(self) = 1`. `args` and `kwds` are
`Py_UNUSED`. The exact type and a subclass differ only in the allocator (:1442-1447). -/
def contextNewH {α : Type} (template : Option CContext) (h : SdHeap) (cid t f : Nat) (_args : α) : SdHeap :=
  let h := signaldictInit h t
  let h := signaldictInit h f
  let ctx := match template with
    | some c => c
    | none => dfltCtx
  { ctxs := upd h.ctxs cid (some { ctx with capitals := 1 })
    trapsOf := upd h.trapsOf cid t
    flagsOf := upd h.flagsOf cid f
    sds := upd (upd h.sds t (some (cid, .traps))) f (some (cid, .status)) }

/-! ## The numeric setters -/

/-- What a numeric setter does, for every heap, live context `cid` holding `c`, and value: an int or
bool `n` outside `Py_ssize_t` is the `OverflowError`; an `n` that `good` admits is stored by `upd` and
nothing else changes; any other `n` is `ValueError(msg)`; anything that is not an int (a float, a str,
`None`, an object with `__index__`) is `TypeError('an integer is required')`; a `NULL` value is the
`SystemError`. Every refusal returns the heap it was given: the context is unchanged. -/
def SetterSpec (set : CContext → CtxArg → Py CContext) (good : Int → Prop) (store : CContext → Int → CContext)
    (msg : String) : Prop :=
  ∀ (h : SdHeap) (cid : Nat) (c : CContext), h.ctxs cid = some c →
    (∀ v n, intValue v = some n → (n < -(2 ^ 63) ∨ 2 ^ 63 - 1 < n) →
      ctxNumSetter set h cid (some v) =
        (h, .err (.overflowError "Python int too large to convert to C ssize_t"))) ∧
    (∀ v n, intValue v = some n → good n →
      ctxNumSetter set h cid (some v) = (h.setCtx cid (store c n), .ok ())) ∧
    (∀ v n, intValue v = some n → -(2 ^ 63) ≤ n → n ≤ 2 ^ 63 - 1 → ¬good n →
      ctxNumSetter set h cid (some v) = (h, .err (.valueError msg))) ∧
    (∀ v, intValue v = none →
      ctxNumSetter set h cid (some v) = (h, .err (.typeError "an integer is required"))) ∧
    ctxNumSetter set h cid none = (h, .err (.named "SystemError" "~bad argument to internal function"))

theorem longAsSsize_spec (v : CtxArg) :
    (∀ n, intValue v = some n → longAsSsize v =
      if n < -(2 ^ 63) ∨ 2 ^ 63 - 1 < n then
        .error (.overflowError "Python int too large to convert to C ssize_t") else .ok n) ∧
    (intValue v = none → longAsSsize v = .error (.typeError "an integer is required")) := by
  constructor
  · intro n hn
    cases v with
    | int m =>
      simp only [intValue, Option.some.injEq] at hn
      subst hn
      simp only [longAsSsize, mpdSsizeMin, mpdSsizeMax, gt_iff_lt]
    | bool b =>
      simp only [intValue, Option.some.injEq] at hn
      subst hn
      cases b <;> rfl
    | _ => simp [intValue] at hn
  · intro hn
    cases v <;> first | rfl | (simp [intValue] at hn)

/-- The bodies of the five setters share one shape. -/
theorem setterSpec_of (set : CContext → CtxArg → Py CContext) (good : Int → Prop) [DecidablePred good]
    (store : CContext → Int → CContext) (msg : String)
    (hs : ∀ c v, set c v = (longAsSsize v).bind (fun n => if good n then .ok (store c n) else .error (.valueError msg)))
    (hg : ∀ n, good n → -(2 ^ 63) ≤ n ∧ n ≤ 2 ^ 63 - 1) : SetterSpec set good store msg := by
  intro h cid c hc
  refine ⟨fun v n hn hr => ?_, fun v n hn hgn => ?_, fun v n hn h1 h2 hb => ?_, fun v hn => ?_, ?_⟩
  · simp only [ctxNumSetter, hc, hs, (longAsSsize_spec v).1 n hn, if_pos hr, Except.bind]
  · have := hg n hgn
    simp only [ctxNumSetter, hc, hs, (longAsSsize_spec v).1 n hn,
      if_neg (show ¬(n < -(2 ^ 63) ∨ 2 ^ 63 - 1 < n) by omega), Except.bind, if_pos hgn]
  · simp only [ctxNumSetter, hc, hs, (longAsSsize_spec v).1 n hn,
      if_neg (show ¬(n < -(2 ^ 63) ∨ 2 ^ 63 - 1 < n) by omega), Except.bind, if_neg hb]
  · simp only [ctxNumSetter, hc, hs, (longAsSsize_spec v).2 hn, Except.bind]
  · simp only [ctxNumSetter, hc, ssizeNull]

/-- The setters of `prec`, `Emin`, `Emax`, `capitals` and `clamp` (`context_setprec`, _decimal.c:954-971;
`context_setemin`, :974-991; `context_setemax`, :994-1011; `context_setcapitals`, :1105-1121;
`context_setclamp`, :1255-1272), each in full by `SetterSpec`: the values stored are exactly
`1 <= prec <= MAX_PREC`, `MIN_EMIN <= Emin <= 0`, `0 <= Emax <= MAX_EMAX`, `capitals` and `clamp` 0 or 1
(MAX_PREC = MAX_EMAX = -MIN_EMIN = 999999999999999999 on a 64-bit build), a bool counting as 0 or 1;
every other argument is refused with the exact exception, the context unchanged. `clamp = 2**32` is
the `ValueError`, not 0: `BOUNDS_CHECK` (:1264) takes a value outside C `int` to `INT_MAX` before the
cast. The limits above are where `_pydecimal` differs: it accepts `prec = 10**18`, `Emax = 10**18` and
`Emin = -10**18`.

Wrong functions that fail: `prec = 0` accepted, no upper limit, `__index__` called, an `OverflowError` for
MAX_PREC + 1, `clamp` cast to `int` without the bounds check, a refusal that stores first, `Emin` stored in
`Emax`, a setter that ignores its argument. -/
def CtxSettersExact : Prop :=
  SetterSpec contextSetprec (fun n => 1 ≤ n ∧ n ≤ 999999999999999999) (fun c n => { c with prec := n })
    "valid range for prec is [1, MAX_PREC]" ∧
  SetterSpec contextSetemin (fun n => -999999999999999999 ≤ n ∧ n ≤ 0) (fun c n => { c with emin := n })
    "valid range for Emin is [MIN_EMIN, 0]" ∧
  SetterSpec contextSetemax (fun n => 0 ≤ n ∧ n ≤ 999999999999999999) (fun c n => { c with emax := n })
    "valid range for Emax is [0, MAX_EMAX]" ∧
  SetterSpec contextSetcapitals (fun n => n = 0 ∨ n = 1) (fun c n => { c with capitals := n })
    "valid values for capitals are 0 or 1" ∧
  SetterSpec contextSetclamp (fun n => n = 0 ∨ n = 1) (fun c n => { c with clamp := n })
    "valid values for clamp are 0 or 1"

theorem ctxSettersExact_proven : CtxSettersExact := by
  refine ⟨setterSpec_of _ _ _ _ (fun c v => ?_) (fun n h => by omega),
    setterSpec_of _ _ _ _ (fun c v => ?_) (fun n h => by omega),
    setterSpec_of _ _ _ _ (fun c v => ?_) (fun n h => by omega),
    setterSpec_of _ _ _ _ (fun c v => ?_) (fun n h => by omega),
    setterSpec_of _ _ _ _ (fun c v => ?_) (fun n h => by omega)⟩
  · simp only [contextSetprec, bind]
    cases longAsSsize v with
    | error e => rfl
    | ok n =>
      simp only [Except.bind]
      have hm : mpdMaxPrec = 999999999999999999 := rfl
      by_cases g : 1 ≤ n ∧ n ≤ 999999999999999999
      · rw [if_pos g]; split <;> first | rfl | (exfalso; omega)
      · rw [if_neg g]; split <;> first | rfl | (exfalso; omega)
  · simp only [contextSetemin, bind]
    cases longAsSsize v with
    | error e => rfl
    | ok n =>
      simp only [Except.bind]
      have hm : mpdMinEmin = -999999999999999999 := rfl
      by_cases g : -999999999999999999 ≤ n ∧ n ≤ 0
      · rw [if_pos g]; split <;> first | rfl | (exfalso; omega)
      · rw [if_neg g]; split <;> first | rfl | (exfalso; omega)
  · simp only [contextSetemax, bind]
    cases longAsSsize v with
    | error e => rfl
    | ok n =>
      simp only [Except.bind]
      have hm : mpdMaxEmax = 999999999999999999 := rfl
      by_cases g : 0 ≤ n ∧ n ≤ 999999999999999999
      · rw [if_pos g]; split <;> first | rfl | (exfalso; omega)
      · rw [if_neg g]; split <;> first | rfl | (exfalso; omega)
  · simp only [contextSetcapitals, bind]
    cases longAsSsize v with
    | error e => rfl
    | ok n =>
      simp only [Except.bind]
      by_cases g : n = 0 ∨ n = 1
      · rw [if_pos g]; split <;> first | rfl | (exfalso; omega)
      · rw [if_neg g]; split <;> first | rfl | (exfalso; omega)
  · simp only [contextSetclamp, bind]
    cases longAsSsize v with
    | error e => rfl
    | ok n =>
      simp only [Except.bind]
      by_cases hb : n < -(2 ^ 31) ∨ 2 ^ 31 - 1 < n
      · rw [if_pos hb, if_neg (show ¬(n = 0 ∨ n = 1) by omega)]; split <;> first | rfl | (exfalso; omega)
      · rw [if_neg hb]
        by_cases g : n = 0 ∨ n = 1
        · rw [if_pos g]; split <;> first | rfl | (exfalso; omega)
        · rw [if_neg g]; split <;> first | rfl | (exfalso; omega)

/-! ## `context_setattr` -/

/-- `ctx.name = value` and `del ctx.name` (`context_setattr`, _decimal.c:1316-1334), for every heap,
context, name and value, and every `PyObject_GenericSetAttr`.

* Deleting any attribute, `traps` and `flags` and a name that is not a str included, is
  `AttributeError('context attributes cannot be deleted')`, before the name is looked at.
* `traps` and `flags` are caught before the type is consulted (a subclass property named `traps` is
  never reached), and write their own word and nothing else: a `SignalDict` copies the word its pointer
  reads, and with a `NULL` pointer crashes the interpreter (python/cpython#161389, recorded by
  `decimal-c-signaldict-null-settraps`); a dict or frozendict gives the word of `dict_as_flags`
  (`DictAsFlagsExact`), written into the context as the dict's Python code left it; an error of
  `dict_as_flags` is raised, of either kind, and nothing is written after it; anything else, a list of
  signals included, is `TypeError('argument must be a signal dict')`.
* Every other str, and every name that is not a str, goes to `PyObject_GenericSetAttr` with the same
  arguments, and its outcome is returned (its `TypeError` for a name that is not a str, `'copy' is
  read-only`, a subclass instance's `__dict__`). For a plain `Context` the six getset names reach their
  setters (`CtxSettersExact`, `CRoundingAttrExact`).

Wrong functions that fail: swapping `traps` and `flags`, letting `del ctx.prec` reach the setter, accepting a
list for `traps`, OR-ing into the old word, a non-str name refused here, calling the generic function
first. -/
def ContextSetattrExact : Prop :=
  (∀ generic h cid name, contextSetattrH generic h cid name none =
    (h, .err (.named "AttributeError" "context attributes cannot be deleted"))) ∧
  (∀ generic h cid s v, s ≠ "traps" → s ≠ "flags" →
    contextSetattrH generic h cid (.str s) (some v) = generic h cid (.str s) v) ∧
  (∀ generic h cid v, contextSetattrH generic h cid .other (some v) = generic h cid .other v) ∧
  (∀ (generic : GenericSet) (h : SdHeap) (cid : Nat) (c : CContext) (name : String) (w : Word),
    h.ctxs cid = some c → (name, w) ∈ [("traps", Word.traps), ("flags", Word.status)] →
    (∀ id f, h.view id = some f →
      contextSetattrH generic h cid (.str name) (some (.sd id)) = (h.setCtx cid (w.set c f), .ok ())) ∧
    (∀ id, h.view id = none → contextSetattrH generic h cid (.str name) (some (.sd id)) = (h, .crash)) ∧
    (∀ v : CtxArg, (∀ l, v ≠ .dict l) → contextSetattrH generic h cid (.str name) (some (.val v)) =
      (h, .err (.typeError "argument must be a signal dict"))) ∧
    (∀ (v : SetVal) (d : AnyDict SdHeap) (h' : SdHeap), v.anyDict = some d →
      (∀ f c', dictAsFlagsS d h = (h', .ok f) → h'.ctxs cid = some c' →
        contextSetattrH generic h cid (.str name) (some v) = (h'.setCtx cid (w.set c' f), .ok ())) ∧
      (∀ e, dictAsFlagsS d h = (h', .error (.invalid e)) ∨ dictAsFlagsS d h = (h', .error (.occurred e)) →
        contextSetattrH generic h cid (.str name) (some v) = (h', .err e)))) ∧
  (∀ (rest : GenericSet) h cid v,
    contextSetattrH (ctxGeneric rest) h cid (.str "prec") (some v) = ctxNumSetter contextSetprec h cid (some v.arg) ∧
    contextSetattrH (ctxGeneric rest) h cid (.str "Emin") (some v) = ctxNumSetter contextSetemin h cid (some v.arg) ∧
    contextSetattrH (ctxGeneric rest) h cid (.str "Emax") (some v) = ctxNumSetter contextSetemax h cid (some v.arg) ∧
    contextSetattrH (ctxGeneric rest) h cid (.str "rounding") (some v) = ctxNumSetter contextSetround h cid (some v.arg) ∧
    contextSetattrH (ctxGeneric rest) h cid (.str "capitals") (some v) = ctxNumSetter contextSetcapitals h cid (some v.arg) ∧
    contextSetattrH (ctxGeneric rest) h cid (.str "clamp") (some v) = ctxNumSetter contextSetclamp h cid (some v.arg)) ∧
  (∀ (rest : GenericSet) h cid s v, s ∉ ["prec", "Emin", "Emax", "rounding", "capitals", "clamp", "traps", "flags"] →
    contextSetattrH (ctxGeneric rest) h cid (.str s) (some v) = rest h cid (.str s) v)

theorem ctxSetWordH_dict (w : Word) (h : SdHeap) (cid : Nat) (v : SetVal) (d : AnyDict SdHeap) (hv : v.anyDict = some d) :
    ctxSetWordH w h cid v = (match dictAsFlagsS d h with
      | (h, .error e) => (h, .err e.exc)
      | (h, .ok f) => writeWord w h cid f) := by
  cases v with
  | sd id => simp [SetVal.anyDict] at hv
  | dict d' => simp only [SetVal.anyDict, Option.some.injEq] at hv; subst hv; rfl
  | val v =>
    simp only [ctxSetWordH, hv]

theorem contextSetattrExact_proven : ContextSetattrExact := by
  refine ⟨fun _ _ _ _ => rfl, fun generic h cid s v h1 h2 => ?_, fun _ _ _ _ => rfl,
    fun generic h cid c name w hc hn => ?_, fun rest h cid v => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    fun rest h cid s v hs => ?_⟩
  · simp [contextSetattrH, h1, h2]
  · have hset : ∀ v, contextSetattrH generic h cid (.str name) (some v) = ctxSetWordH w h cid v := by
      intro v
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hn
      rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    refine ⟨fun id f hf => ?_, fun id hf => ?_, fun v hv => ?_, fun v d h' hv => ⟨fun f c' he hc' => ?_, fun e he => ?_⟩⟩
    · rw [hset]; simp [ctxSetWordH, hf, writeWord, hc]
    · rw [hset]; simp [ctxSetWordH, hf]
    · rw [hset]
      have : SetVal.anyDict (.val v) = none := by
        cases v with
        | dict l => exact absurd rfl (hv l)
        | _ => rfl
      simp [ctxSetWordH, this, notSignalDict]
    · rw [hset, ctxSetWordH_dict w h cid v d hv, he]; simp [writeWord, hc']
    · rw [hset, ctxSetWordH_dict w h cid v d hv]
      rcases he with he | he <;> rw [he] <;> rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs
    have hg : ctxGetset s = none := by
      unfold ctxGetset
      split <;> first | contradiction | rfl
    simp [contextSetattrH, h7, h8, ctxGeneric, hg]

/-! ## `context_new` -/

/-- `cid`, `t` and `f` are new objects: no context has id `cid`, and no live context owns `t` or `f`
(what the allocator guarantees). -/
def SdHeap.Fresh (h : SdHeap) (cid t f : Nat) : Prop :=
  h.ctxs cid = none ∧ t ≠ f ∧
  ∀ i, (h.ctxs i).isSome → h.trapsOf i ≠ t ∧ h.trapsOf i ≠ f ∧ h.flagsOf i ≠ t ∧ h.flagsOf i ≠ f

/-- `Context.__new__` (`context_new`, _decimal.c:1435-1486), for every template, heap, new objects and
arguments.

The new context holds the template (`DefaultContext`), or `dflt_ctx` (prec 28, Emax 999999, Emin -999999,
`ROUND_HALF_EVEN`, traps InvalidOperation, DivisionByZero and Overflow, no flags, clamp 0) before the
module has one: every field is copied, `status` included, so the template's flags are inherited, and
`capitals` alone is reset to 1 (both recorded as differences from `_pydecimal`:
`decimal-c-context-inherits-flags`, `decimal-c-context-ignores-default-capitals`). Its `traps` and `flags`
are two new `SignalDict`s, distinct, pointing at its own two words, read at once with the template's
values; no other context or `SignalDict` changes, the heap's invariants are kept, and every context that
was linked to its own two still is, so no two contexts share a `SignalDict`. The arguments are ignored:
`Context.__new__(Context, 1, x=2)` is `Context.__new__(Context)`.

Wrong functions that fail: resetting prec or the flags when the template has flags, keeping the template's
capitals, sharing the template's `SignalDict`s, both `SignalDict`s on one word, leaving their pointers `NULL`,
reading the arguments. -/
def ContextNewExact : Prop :=
  ∀ {α : Type} (template : Option CContext) (h : SdHeap) (cid t f : Nat) (args args' : α), h.WF → h.Fresh cid t f →
    let c := template.getD { prec := 28, emax := 999999, emin := -999999, traps := dfltCtx.traps, status := [],
                             round := .halfEven, clamp := 0, capitals := 1 }
    let h' := contextNewH template h cid t f args
    h'.ctxs cid = some { prec := c.prec, emax := c.emax, emin := c.emin, traps := c.traps, status := c.status,
                         round := c.round, clamp := c.clamp, capitals := 1 } ∧
    h'.trapsOf cid = t ∧ h'.flagsOf cid = f ∧
    h'.view t = some c.traps ∧ h'.view f = some c.status ∧
    h'.WF ∧ h'.Linked cid ∧
    (∀ i, i ≠ cid → h'.ctxs i = h.ctxs i ∧ h'.trapsOf i = h.trapsOf i ∧ h'.flagsOf i = h.flagsOf i) ∧
    (∀ sd, sd ≠ t → sd ≠ f → h'.sds sd = h.sds sd ∧ h'.view sd = h.view sd) ∧
    (∀ i, h.Linked i → h'.Linked i ∧ h'.view (h'.trapsOf i) = h.view (h.trapsOf i) ∧
      h'.view (h'.flagsOf i) = h.view (h.flagsOf i)) ∧
    contextNewH template h cid t f args' = h' ∧
    (∀ s, hasSignal dfltCtx.traps s = decide (s ∈ [Signal.invalidOperation, .divisionByZero, .overflow]))

theorem contextNewExact_proven : ContextNewExact := by
  intro α template h cid t f args args' hw hfr
  obtain ⟨hc, htf, hown⟩ := hfr
  intro c h'
  have hctx : h'.ctxs = upd h.ctxs cid (some { c with capitals := 1 }) := by
    cases template <;> rfl
  have hsds : ∀ sd, h'.sds sd = if sd = f then some (cid, .status) else if sd = t then some (cid, .traps) else h.sds sd := by
    intro sd
    simp only [h', contextNewH, signaldictInit, upd]
    by_cases e1 : sd = f
    · simp [e1]
    · by_cases e2 : sd = t <;> simp [e1, e2]
  have ht : h'.trapsOf = upd h.trapsOf cid t := rfl
  have hf : h'.flagsOf = upd h.flagsOf cid f := rfl
  have hold : ∀ sd i w, h.sds sd = some (i, w) → i ≠ cid := by
    intro sd i w hs e
    have := hw sd i w hs
    rw [e, hc] at this
    cases this
  have hother : ∀ sd, sd ≠ t → sd ≠ f → h'.sds sd = h.sds sd ∧ h'.view sd = h.view sd := by
    intro sd h1 h2
    have hs : h'.sds sd = h.sds sd := by simp [hsds, h1, h2]
    refine ⟨hs, ?_⟩
    simp only [SdHeap.view, hs]
    cases e : h.sds sd with
    | none => rfl
    | some p =>
      obtain ⟨i, w⟩ := p
      simp [hctx, upd, hold sd i w e]
  have hoi : ∀ i, i ≠ cid → h'.ctxs i = h.ctxs i ∧ h'.trapsOf i = h.trapsOf i ∧ h'.flagsOf i = h.flagsOf i := by
    intro i hi
    simp [hctx, ht, hf, upd, hi]
  refine ⟨by simp [hctx, upd], by simp [ht, upd], by simp [hf, upd], ?_, ?_, ?_, ?_, hoi, hother, fun i hl => ?_, rfl,
    fun s => by cases s <;> decide⟩
  · simp [SdHeap.view, hsds, htf, hctx, upd, Word.get]
  · simp [SdHeap.view, hsds, hctx, upd, Word.get]
  · intro sd i w hs
    rw [hsds] at hs
    simp only [hctx, upd]
    by_cases ei : i = cid
    · simp [ei]
    · split at hs
      · cases hs; exact absurd rfl ei
      · split at hs
        · cases hs; exact absurd rfl ei
        · simpa [ei] using hw sd i w hs
  · refine ⟨by simp [hctx, upd], by simp [ht, hf, upd, htf], by simp [ht, upd, hsds, htf], by simp [hf, upd, hsds], ?_⟩
    intro sd w hs
    rw [hsds] at hs
    simp only [ht, hf, upd, ↓reduceIte]
    split at hs
    · rename_i e; exact Or.inr e
    · split at hs
      · rename_i e; exact Or.inl e
      · exact absurd rfl (hold sd cid w hs)
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hl
    obtain ⟨o1, o2, o3, o4⟩ := hown i h1
    have hi : i ≠ cid := by
      intro e
      rw [e, hc] at h1
      cases h1
    obtain ⟨e1, e2, e3⟩ := hoi i hi
    have v1 := hother _ o1 o2
    have v2 := hother _ o3 o4
    refine ⟨⟨by rw [e1]; exact h1, by rw [e2, e3]; exact h2, by rw [e2, v1.1]; exact h3, by rw [e3, v2.1]; exact h4, ?_⟩,
      by rw [e2]; exact v1.2, by rw [e3]; exact v2.2⟩
    intro sd w hs
    rw [e2, e3]
    rw [hsds] at hs
    split at hs
    · cases hs; exact absurd rfl hi
    · split at hs
      · cases hs; exact absurd rfl hi
      · exact h5 sd w hs

/-! ## `context_init_impl` -/

/-- One keyword argument as an assignment: `None` does nothing, a list for `traps` or `flags` is the
list setter (which `ctx.traps = [...]` refuses), anything else is `ctx.name = value`. -/
def kwAssign (rest : GenericSet) (cid : Nat) (name : String) (v : SetVal) (h : SdHeap) : SdHeap × CRes Unit :=
  match v with
  | .val .none => (h, .ok ())
  | .val (.list l) =>
    if name = "traps" then ctxSetWordList .traps h cid l
    else if name = "flags" then ctxSetWordList .status h cid l
    else contextSetattrH (ctxGeneric rest) h cid (.str name) (some v)
  | v => contextSetattrH (ctxGeneric rest) h cid (.str name) (some v)

/-- Assignments one after another; the first that does not succeed ends the run. -/
def runAssign (rest : GenericSet) (cid : Nat) : List (String × SetVal) → SdHeap → SdHeap × CRes Unit
  | [], h => (h, .ok ())
  | (n, v) :: r, h =>
    match kwAssign rest cid n v h with
    | (h, .ok ()) => runAssign rest cid r h
    | (h, .err e) => (h, .err e)
    | (h, .crash) => (h, .crash)

theorem initStep_assign (rest : GenericSet) (cid : Nat) (n : String) (v : SetVal)
    (set : SdHeap → SdHeap × CRes Unit) (k : SdHeap → SdHeap × CRes Unit) (r : List (String × SetVal))
    (hk : ∀ h, k h = runAssign rest cid r h) (hs : v.isNone = false → ∀ h, set h = kwAssign rest cid n v h) (h : SdHeap) :
    initStep v set k h = runAssign rest cid ((n, v) :: r) h := by
  by_cases hv : v.isNone = true
  · have : v = .val .none := by
      cases v with
      | val v => cases v <;> first | rfl | (simp [SetVal.isNone] at hv)
      | _ => simp [SetVal.isNone] at hv
    subst this
    simp [initStep, SetVal.isNone, runAssign, kwAssign, hk]
  · have hv' : v.isNone = false := by simpa using hv
    simp only [initStep, hv', Bool.false_eq_true, ↓reduceIte, runAssign, hs hv']
    cases kwAssign rest cid n v h with
    | mk h' r' => cases r' <;> simp [hk]

/-- An argument that is not `None` and not a list for `traps`/`flags` is assigned as an attribute. -/
theorem kwAssign_num (rest : GenericSet) (cid : Nat) (n : String) (set : CContext → CtxArg → Py CContext)
    (hn : ctxGetset n = some set) (h1 : n ≠ "traps") (h2 : n ≠ "flags") (v : SetVal) (hv : v.isNone = false) (h : SdHeap) :
    ctxNumSetter set h cid (some v.arg) = kwAssign rest cid n v h := by
  have key : contextSetattrH (ctxGeneric rest) h cid (.str n) (some v) = ctxNumSetter set h cid (some v.arg) := by
    simp [contextSetattrH, h1, h2, ctxGeneric, hn]
  cases v with
  | val v =>
    cases v with
    | none => simp [SetVal.isNone] at hv
    | _ => simp only [kwAssign, h1, h2, ↓reduceIte, key]
  | _ => simp only [kwAssign, key]

theorem kwAssign_word (rest : GenericSet) (cid : Nat) (n : String) (w : Word)
    (hn : (n, w) = ("traps", Word.traps) ∨ (n, w) = ("flags", Word.status)) (v : SetVal) (hv : v.isNone = false) (h : SdHeap) :
    ctxSetWordAny w h cid v = kwAssign rest cid n v h := by
  simp only [Prod.mk.injEq] at hn
  rcases hn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    cases v with
    | val v =>
      cases v with
      | none => simp [SetVal.isNone] at hv
      | _ => rfl
    | _ => rfl

/-- `Context.__init__` (`context_init_impl`, _decimal.c:1557-1567, all of `context_setattrs`, :1337-1395),
for every heap, live context and arguments, also when it is called again on a context in use.

* It is the assignments `ctx.prec = prec`, `ctx.rounding = rounding`, `ctx.Emin = Emin`, `ctx.Emax = Emax`,
  `ctx.capitals = capitals`, `ctx.clamp = clamp`, `ctx.traps = traps`, `ctx.flags = flags`, in that order,
  `None` skipping its own field alone, and the first one that fails ends it with that exception
  (`runAssign`); each assignment is `ContextSetattrExact` and `CtxSettersExact`. Only a list differs: for
  `traps` and `flags` it is taken (`list_as_flags`), where the attribute refuses it.
* What was assigned before the failure stays: `ctx.__init__(prec=p, clamp=7)` raises `ValueError('valid
  values for clamp are 0 or 1')` with `prec` changed.
* With a valid value for every field and lists of signals, the context holds exactly those values, the two
  words meeting exactly the listed signals; with no arguments nothing changes.
* A list holding anything but signals is `KeyError(invalid_signals_err)`, the numbers already written.

Wrong functions that fail: ignoring the arguments, `flags` before `traps`, `Emax` before `Emin` (which of two
errors is raised), undoing the first fields on failure, `None` resetting a field, merging the lists into the
old words. -/
def CInitExact : Prop :=
  (∀ (rest : GenericSet) (h : SdHeap) (cid : Nat) (a : InitArgs), contextInitH h cid a =
    runAssign rest cid [("prec", a.prec), ("rounding", a.rounding), ("Emin", a.emin), ("Emax", a.emax),
      ("capitals", a.capitals), ("clamp", a.clamp), ("traps", a.traps), ("flags", a.flags)] h) ∧
  (∀ (h : SdHeap) (cid : Nat), contextInitH h cid {} = (h, .ok ())) ∧
  (∀ (h : SdHeap) (cid : Nat) (c : CContext) (p k : Int), h.ctxs cid = some c →
    1 ≤ p → p ≤ 999999999999999999 → -(2 ^ 63) ≤ k → k ≤ 2 ^ 63 - 1 → k ≠ 0 → k ≠ 1 →
    contextInitH h cid { prec := .val (.int p), clamp := .val (.int k) } =
      (h.setCtx cid { c with prec := p }, .err (.valueError "valid values for clamp are 0 or 1"))) ∧
  (∀ (h : SdHeap) (cid : Nat) (c : CContext) (p emin emax caps clamp : Int) (r : Rounding) (tl fl : List SigKey),
    h.ctxs cid = some c → 1 ≤ p → p ≤ 999999999999999999 → -999999999999999999 ≤ emin → emin ≤ 0 →
    0 ≤ emax → emax ≤ 999999999999999999 → (caps = 0 ∨ caps = 1) → (clamp = 0 ∨ clamp = 1) →
    (∀ k ∈ tl, k.isSig = true) → (∀ k ∈ fl, k.isSig = true) →
    ∃ tw fw, contextInitH h cid
        { prec := .val (.int p), rounding := .val (.str r.name), emin := .val (.int emin), emax := .val (.int emax),
          capitals := .val (.int caps), clamp := .val (.int clamp), traps := .val (.list tl), flags := .val (.list fl) } =
        (h.setCtx cid { prec := p, emax := emax, emin := emin, traps := tw, status := fw, round := r, clamp := clamp,
                        capitals := caps }, .ok ()) ∧
      (∀ s, hasSignal tw s = decide (SigKey.sig s ∈ tl)) ∧ (∀ s, hasSignal fw s = decide (SigKey.sig s ∈ fl))) ∧
  (∀ (h : SdHeap) (cid : Nat) (c : CContext) (p : Int) (l : List SigKey), h.ctxs cid = some c →
    1 ≤ p → p ≤ 999999999999999999 → (∃ k ∈ l, k.isSig = false) →
    contextInitH h cid { prec := .val (.int p), traps := .val (.list l) } =
      (h.setCtx cid { c with prec := p }, .err (.keyError invalidSignalsKeyStr)))

theorem setCtx_get (h : SdHeap) (cid : Nat) (c : CContext) : (h.setCtx cid c).ctxs cid = some c := by
  simp [SdHeap.setCtx, upd]

theorem setCtx_setCtx (h : SdHeap) (cid : Nat) (c c' : CContext) :
    (h.setCtx cid c).setCtx cid c' = h.setCtx cid c' := by
  simp only [SdHeap.setCtx, SdHeap.mk.injEq, and_self, and_true]
  funext i
  simp only [upd]
  split <;> rfl

theorem cInitExact_proven : CInitExact := by
  obtain ⟨sp, semin, semax, scaps, sclamp⟩ := ctxSettersExact_proven
  refine ⟨fun rest h cid a => ?_, fun h cid => rfl, fun h cid c p k hc h1 h2 h3 h4 h5 h6 => ?_,
    fun h cid c p emin emax caps clamp r tl fl hc p1 p2 m1 m2 x1 x2 hca hcl ht hf => ?_,
    fun h cid c p l hc h1 h2 hl => ?_⟩
  · unfold contextInitH
    refine initStep_assign rest cid "prec" a.prec _ _ _ (fun h => ?_) (fun hv h => kwAssign_num rest cid _ _ rfl (by decide) (by decide) _ hv h) h
    refine initStep_assign rest cid "rounding" a.rounding _ _ _ (fun h => ?_) (fun hv h => kwAssign_num rest cid _ _ rfl (by decide) (by decide) _ hv h) h
    refine initStep_assign rest cid "Emin" a.emin _ _ _ (fun h => ?_) (fun hv h => kwAssign_num rest cid _ _ rfl (by decide) (by decide) _ hv h) h
    refine initStep_assign rest cid "Emax" a.emax _ _ _ (fun h => ?_) (fun hv h => kwAssign_num rest cid _ _ rfl (by decide) (by decide) _ hv h) h
    refine initStep_assign rest cid "capitals" a.capitals _ _ _ (fun h => ?_) (fun hv h => kwAssign_num rest cid _ _ rfl (by decide) (by decide) _ hv h) h
    refine initStep_assign rest cid "clamp" a.clamp _ _ _ (fun h => ?_) (fun hv h => kwAssign_num rest cid _ _ rfl (by decide) (by decide) _ hv h) h
    refine initStep_assign rest cid "traps" a.traps _ _ _ (fun h => ?_) (fun hv h => kwAssign_word rest cid _ _ (.inl rfl) _ hv h) h
    exact initStep_assign rest cid "flags" a.flags _ _ [] (fun h => rfl) (fun hv h => kwAssign_word rest cid _ _ (.inr rfl) _ hv h) h
  · have e1 := (sp h cid c hc).2.1 (.int p) p rfl ⟨h1, h2⟩
    have e2 := (sclamp _ cid _ (setCtx_get h cid { c with prec := p })).2.2.1 (.int k) k rfl h3 h4 (by omega)
    simp [contextInitH, initStep, SetVal.isNone, SetVal.arg, e1, e2]
  · obtain ⟨tw, htw, hts⟩ := listAsFlags_ok_iff tl ht
    obtain ⟨fw, hfw, hfs⟩ := listAsFlags_ok_iff fl hf
    refine ⟨tw, fw, ?_, hts, hfs⟩
    have e1 := (sp h cid c hc).2.1 (.int p) p rfl ⟨p1, p2⟩
    have er : ∀ (g : SdHeap) (c : CContext), g.ctxs cid = some c →
        ctxNumSetter contextSetround g cid (some (.str r.name)) = (g.setCtx cid { c with round := r }, .ok ()) := by
      intro g c hg
      simp [ctxNumSetter, hg, contextSetround, getRound_name, bind, Except.bind, pure, Except.pure]
    have e2 := er _ _ (setCtx_get h cid { c with prec := p })
    have e3 := (semin _ cid _ (setCtx_get h cid { c with prec := p, round := r })).2.1 (.int emin) emin rfl ⟨m1, m2⟩
    have e4 := (semax _ cid _ (setCtx_get h cid { c with prec := p, round := r, emin := emin })).2.1 (.int emax) emax rfl ⟨x1, x2⟩
    have e5 := (scaps _ cid _ (setCtx_get h cid { c with prec := p, round := r, emin := emin, emax := emax })).2.1 (.int caps) caps rfl hca
    have e6 := (sclamp _ cid _ (setCtx_get h cid { c with prec := p, round := r, emin := emin, emax := emax, capitals := caps })).2.1 (.int clamp) clamp rfl hcl
    simp only [setCtx_setCtx] at e2 e3 e4 e5 e6
    simp [contextInitH, initStep, SetVal.isNone, SetVal.arg, e1, e2, e3, e4, e5, e6, ctxSetWordAny, ctxSetWordList,
      htw, hfw, writeWord, setCtx_get, setCtx_setCtx, Word.set]
  · have e1 := (sp h cid c hc).2.1 (.int p) p rfl ⟨h1, h2⟩
    simp [contextInitH, initStep, SetVal.isNone, SetVal.arg, e1, ctxSetWordAny, ctxSetWordList, listAsFlags_err l hl]

end PyLean.Decimal
