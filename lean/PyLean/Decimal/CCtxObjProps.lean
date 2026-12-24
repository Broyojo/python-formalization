import PyLean.Decimal.CCtxObj

/-!
Properties of `_decimal`'s `Context` objects (CCtxObj.lean): copies, pickling, clearing,
`Etiny`/`Etop`, `IEEEContext`, and the current context.
-/

namespace PyLean.Decimal

open PyLean

/-! ## Lemmas -/

theorem upd_same' {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by simp [upd]

theorem upd_other' {α : Type} (f : Nat → α) (i j : Nat) (v : α) (h : j ≠ i) : upd f i v j = f j := by
  simp [upd, h]

theorem cctx_eta (c : CContext) :
    ({ prec := c.prec, emax := c.emax, emin := c.emin, traps := c.traps, status := c.status,
       round := c.round, clamp := c.clamp, capitals := c.capitals } : CContext) = c := by
  cases c; rfl

theorem contextCopyH_eq (h : CHeap) (c : CContext) : contextCopyH h c = h.alloc c := by
  cases c; rfl

theorem any_or_distrib (l : List Bit) (p q : Bit → Bool) :
    l.any (fun x => p x || q x) = (l.any p || l.any q) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.any_cons, ih]
    cases p y <;> cases q y <;> simp

theorem hasSignal_or (a b : Status) (s : Signal) :
    hasSignal (orBits a b) s = (hasSignal a s || hasSignal b s) := by
  simp only [hasSignal]
  rw [← any_or_distrib]
  apply any_congr'
  intro x _
  have := mem_or a b x
  cases h1 : a.contains x <;> cases h2 : b.contains x <;> cases h3 : (orBits a b).contains x <;>
    simp_all

theorem hasSignal_nil (s : Signal) : hasSignal [] s = false := by
  cases s <;> rfl

theorem hasSignal_flagBits (s t : Signal) : hasSignal t.flagBits s = decide (t = s) := by
  cases s <;> cases t <;> decide

theorem signal_mem_map (s : Signal) : s ∈ signalMap := by cases s <;> decide

/-- `list_as_flags` of a list of signals: the union of their bits. -/
theorem listAsFlags_sigs (l : List Signal) :
    listAsFlags (l.map .sig) = .ok (l.foldr (fun s acc => orBits s.flagBits acc) []) := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, listAsFlags, exceptionAsFlag, ih, bind, Except.bind, pure, Except.pure,
      List.foldr_cons]

theorem hasSignal_foldr (l : List Signal) (s : Signal) :
    hasSignal (l.foldr (fun s acc => orBits s.flagBits acc) []) s = decide (s ∈ l) := by
  induction l with
  | nil => simp [hasSignal_nil]
  | cons t rest ih =>
    simp only [List.foldr_cons, hasSignal_or, hasSignal_flagBits, ih, List.mem_cons]
    by_cases h : t = s
    · subst h; simp
    · have : s ≠ t := fun e => h e.symm
      simp [h, this]

theorem hasSignal_signalsAsList (st : Status) (s : Signal) :
    hasSignal ((signalsAsList st).foldr (fun s acc => orBits s.flagBits acc) []) s = hasSignal st s := by
  rw [hasSignal_foldr]
  simp [signalsAsList, signal_mem_map]

theorem getRound_name (r : Rounding) : getRound (.str r.name) = .ok r := by
  cases r <;> rfl

/-! ## `Context.copy`, `Context.__copy__` -/

/-- What a copy of the context `self` holding `c` leaves: a new object at `h.next`, which no object
used, holding `c` (every field: prec, Emin, Emax, rounding, capitals, clamp, flags, traps) and of
class `decimal.Context`; every other object, the managers and the current context unchanged. -/
def CopyOutcome (h : CHeap) (self : Nat) (c : CContext) (r : Py (Nat × CHeap)) : Prop :=
  ∃ h', r = .ok (h.next, h') ∧ h.ctxs h.next = none ∧ self ≠ h.next ∧
    h'.ctxs h.next = some c ∧ h'.cls h.next = ctxClsC ∧
    (∀ i, i ≠ h.next → h'.ctxs i = h.ctxs i ∧ h'.cls i = h.cls i) ∧
    h'.var = h.var ∧ h'.mgrs = h.mgrs ∧ h'.next = h.next + 1

/-- `ctx.copy()` and `ctx.__copy__()` ("Return a duplicate of the context", the docstring at
_decimal.c:1690-1693): for every heap and every context `self`, a new `decimal.Context` object
(not `self`, and a plain `Context` for a subclass instance, as `_pydecimal`'s `Context(...)` makes)
whose fields are all `self`'s, the flags included; nothing else changes, so later changes to either
object do not show in the other. Returning `self`, clearing the flags, resetting capitals to 1 or
keeping the subclass fails it. -/
def CCtxCopyExact : Prop :=
  ∀ (h : CHeap) (self : Nat) (c : CContext), h.WF → h.ctxs self = some c →
    CopyOutcome h self c (cCtxCopy h self) ∧ CopyOutcome h self c (cCtxDunderCopy h self) ∧
    contextCopyH h c = h.alloc c

theorem copyOutcome_alloc (h : CHeap) (self : Nat) (c : CContext) (hw : h.WF) (hs : h.ctxs self = some c) :
    CopyOutcome h self c (.ok (h.alloc c)) := by
  have hn := (hw h.next (Nat.le_refl _)).1
  have hne : self ≠ h.next := by
    intro e; subst e; rw [hn] at hs; cases hs
  refine ⟨_, rfl, hn, hne, ?_, ?_, fun i hi => ⟨?_, ?_⟩, rfl, rfl, rfl⟩
  · simp [CHeap.alloc, upd_same']
  · simp [CHeap.alloc, upd_same']
  · simp [CHeap.alloc, upd_other' _ _ _ _ hi]
  · simp [CHeap.alloc, upd_other' _ _ _ _ hi]

theorem cCtxCopyExact_proven : CCtxCopyExact := by
  intro h self c hw hs
  have ho := copyOutcome_alloc h self c hw hs
  refine ⟨?_, ?_, contextCopyH_eq h c⟩
  · simpa [cCtxCopy, CHeap.self, hs, contextCopyH_eq, bind, Except.bind, pure, Except.pure] using ho
  · simpa [cCtxDunderCopy, CHeap.self, hs, contextCopyH_eq, bind, Except.bind, pure, Except.pure] using ho

/-! ## `Context.__reduce__` -/

/-- The values a context holds whatever was assigned: each setter refuses values outside these
(`context_setprec`, `_setemin`, `_setemax`, `_setcapitals`, `_setclamp`, _decimal.c:954-1011,
:1105-1121, :1255-1272; `IEEEContext` and the templates are inside them). -/
def CContext.Valid (c : CContext) : Prop :=
  1 ≤ c.prec ∧ c.prec ≤ mpdMaxPrec ∧ mpdMinEmin ≤ c.emin ∧ c.emin ≤ 0 ∧ 0 ≤ c.emax ∧
  c.emax ≤ mpdMaxEmax ∧ (c.capitals = 0 ∨ c.capitals = 1) ∧ (c.clamp = 0 ∨ c.clamp = 1)

/-- `ctx.__reduce__()` ("Return state information for pickling"): for every context `self`,
`(type(self), (prec, rounding name, Emin, Emax, capitals, clamp, flags, traps))` with flags and
traps the lists of signals set, in `signal_map` order (InvalidOperation, FloatOperation,
DivisionByZero, Overflow, Underflow, Subnormal, Inexact, Rounded, Clamped); and for a context
with valid fields, calling `Context` with those arguments (any `DefaultContext`) gives back a
context with the same prec, rounding, Emin, Emax, capitals and clamp and the same signals set in
flags and traps, so pickling round-trips. (The raw status bits can differ: `flags` lists
InvalidOperation for any of its seven condition bits, and `Context(flags=[InvalidOperation])` sets
all seven; that is `decimal-c-signaldict-eq-raw-bits`.) Returning `Context` for a subclass,
dropping the flags, or listing signals that are not set fails it. -/
def CCtxReduceExact : Prop :=
  (∀ (h : CHeap) (self : Nat) (c : CContext), h.ctxs self = some c →
    cCtxReduce h self = .ok (h.cls self,
      { prec := .int c.prec, rounding := .str c.round.name, emin := .int c.emin, emax := .int c.emax,
        capitals := .int c.capitals, clamp := .int c.clamp
        flags := .list ((signalMap.filter (hasSignal c.status)).map .sig)
        traps := .list ((signalMap.filter (hasSignal c.traps)).map .sig) })) ∧
  (∀ (h : CHeap) (self : Nat) (c t : CContext) (r : Nat × CtxInit), h.ctxs self = some c → c.Valid →
    cCtxReduce h self = .ok r →
    ∃ c', cContextCall t r.2 = .ok c' ∧ c'.prec = c.prec ∧ c'.round = c.round ∧ c'.emin = c.emin ∧
      c'.emax = c.emax ∧ c'.capitals = c.capitals ∧ c'.clamp = c.clamp ∧
      (∀ s, hasSignal c'.status s = hasSignal c.status s) ∧ (∀ s, hasSignal c'.traps s = hasSignal c.traps s))

theorem cCtxReduceExact_proven : CCtxReduceExact := by
  refine ⟨fun h self c hs => ?_, fun h self c t r hs hv hr => ?_⟩
  · simp [cCtxReduce, CHeap.self, hs, signalsAsList, bind, Except.bind, pure, Except.pure]
  · simp only [cCtxReduce, CHeap.self, hs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    obtain ⟨hp1, hp2, he1, he2, hx1, hx2, hcap, hcl⟩ := hv
    refine ⟨{ (contextNew t) with
        prec := c.prec, round := c.round, emin := c.emin, emax := c.emax,
        capitals := c.capitals, clamp := c.clamp,
        traps := (signalsAsList c.traps).foldr (fun s acc => orBits s.flagBits acc) [],
        status := (signalsAsList c.status).foldr (fun s acc => orBits s.flagBits acc) [] }, ?_,
      rfl, rfl, rfl, rfl, rfl, rfl, hasSignal_signalsAsList c.status, hasSignal_signalsAsList c.traps⟩
    simp only [cContextCall, contextSetattrs, setprec_ok _ _ hp1 hp2, contextSetround, getRound_name,
      setemin_ok _ _ he1 he2, setemax_ok _ _ hx1 hx2, setcapitals_ok _ _ hcap, setclamp_ok _ _ hcl,
      contextSettrapsList, contextSetstatusList, listAsFlags_sigs, bind, Except.bind, pure, Except.pure]

/-! ## `Etiny`, `Etop` -/

/-- `ctx.Etiny()` is `Emin - prec + 1` and `ctx.Etop()` is `Emax - prec + 1` (their docstrings,
_decimal.c:921-944), for every context; for a `_pydecimal` context holding the same values
(`Corresponds`), they are the `Etiny()`/`Etop()` `_pydecimal`'s `_fix` uses (`Ctx.etiny`,
`Ctx.etop`, decimal-fix-exact), since prec is at least 1. Off-by-one (`Emin - prec`) or swapping
Emin and Emax fails it. -/
def CEtinyEtopExact : Prop :=
  (∀ c : CContext, cEtiny c = c.emin - c.prec + 1 ∧ cEtop c = c.emax - c.prec + 1) ∧
  (∀ (p : PyContext) (c : CContext), Corresponds p c → 1 ≤ c.prec →
    cEtiny c = p.toCtx.etiny ∧ cEtop c = p.toCtx.etop)

theorem cEtinyEtopExact_proven : CEtinyEtopExact := by
  refine ⟨fun c => ⟨by simp only [cEtiny]; omega, by simp only [cEtop]; omega⟩, fun p c hc hp => ?_⟩
  obtain ⟨h1, _, h3, h4, _⟩ := hc
  simp only [cEtiny, cEtop, Ctx.etiny, Ctx.etop, PyContext.toCtx, h1, h3, h4]
  constructor <;> omega

/-! ## `clear_traps`, `clear_flags` -/

/-- `ctx.clear_traps()` ("Set all traps to False") clears the traps of `self` and nothing else:
flags, the other fields and every other object are unchanged; `ctx.clear_flags()` ("Reset all
flags to False") clears the flags likewise. Clearing both, or replacing the object (a copy), fails it. -/
def CClearExact : Prop :=
  ∀ (h : CHeap) (self : Nat) (c : CContext), h.ctxs self = some c →
    (∃ h', cCtxClearTraps h self = .ok h' ∧ h'.ctxs self = some { c with traps := [] } ∧
      (∀ i, i ≠ self → h'.ctxs i = h.ctxs i) ∧ h'.cls = h.cls ∧ h'.var = h.var ∧ h'.next = h.next) ∧
    (∃ h', cCtxClearFlags h self = .ok h' ∧ h'.ctxs self = some { c with status := [] } ∧
      (∀ i, i ≠ self → h'.ctxs i = h.ctxs i) ∧ h'.cls = h.cls ∧ h'.var = h.var ∧ h'.next = h.next)

theorem cClearExact_proven : CClearExact := by
  intro h self c hs
  refine ⟨⟨h.set self { c with traps := [] }, ?_, ?_, fun i hi => ?_, rfl, rfl, rfl⟩,
    ⟨h.set self { c with status := [] }, ?_, ?_, fun i hi => ?_, rfl, rfl, rfl⟩⟩
  · simp [cCtxClearTraps, CHeap.self, hs, bind, Except.bind, pure, Except.pure]
  · simp [CHeap.set, upd_same']
  · simp [CHeap.set, upd_other' _ _ _ _ hi]
  · simp [cCtxClearFlags, CHeap.self, hs, bind, Except.bind, pure, Except.pure]
  · simp [CHeap.set, upd_same']
  · simp [CHeap.set, upd_other' _ _ _ _ hi]

/-! ## `IEEEContext` -/

/-- `IEEEContext(bits)` ("Return a context, initialized as one of the IEEE interchange formats",
_decimal.c:1628-1638), for every heap and argument: a non-integer is refused by the clinic
converter (`TypeError`), an int beyond ssize_t `OverflowError`; an int that is not positive, above
`IEEE_CONTEXT_MAX_BITS` = 512 or not a multiple of 32 raises `ValueError("argument must be a
multiple of 32, with a maximum of 512")`; otherwise a new context at `h.next` with
`prec = 9·bits/32 - 2`, `Emax = 3·2**(bits/16 + 3)`, `Emin = 1 - Emax`, `ROUND_HALF_EVEN`,
`clamp = 1`, capitals 1, no trap and no flag set: decimal32, decimal64 and decimal128 have the
IEEE 754 parameters (7, 96), (16, 384), (34, 6144), as `_pydecimal`'s `IEEEContext`
(decimal-ieee-context-exact). It agrees with `ieeeContextC`, the value the difftest checks. -/
def CIEEEContextExact : Prop :=
  (∀ (h : CHeap) (v : CtxArg) (e : PyExc), longAsSsize v = .error e → cIEEEContext h v = .error e) ∧
  (∀ (h : CHeap) (bits : Int), mpdSsizeMin ≤ bits → bits ≤ mpdSsizeMax →
    (bits ≤ 0 ∨ bits > 512 ∨ bits % 32 ≠ 0) →
    cIEEEContext h (.int bits) = .error (.valueError "argument must be a multiple of 32, with a maximum of 512")) ∧
  (∀ (h : CHeap) (bits : Int), ¬ (bits ≤ 0 ∨ bits > 512 ∨ bits % 32 ≠ 0) →
    cIEEEContext h (.int bits) = .ok (h.alloc
      { prec := 9 * (bits / 32) - 2,
        emax := 3 * 2 ^ (bits / 16 + 3).toNat, emin := 1 - 3 * 2 ^ (bits / 16 + 3).toNat,
        round := .halfEven, traps := [], status := [], clamp := 1, capitals := 1 })) ∧
  (∀ (h : CHeap) (t : CContext) (v : CtxArg), cIEEEContext h v = (fun c => h.alloc c) <$> ieeeContextC t v)

theorem cIEEEContextExact_proven : CIEEEContextExact := by
  refine ⟨fun h v e he => ?_, fun h bits h1 h2 hb => ?_, fun h bits hb => ?_, fun h t v => ?_⟩
  · simp [cIEEEContext, he, bind, Except.bind]
  · have hs := longAsSsize_ok bits h1 h2
    by_cases g : bits ≤ 0 ∨ bits > 2 ^ 31 - 1
    · simp only [cIEEEContext, hs, bind, Except.bind, if_pos g, mpdIeeeMaxBits]; rfl
    · have g2 : bits ≤ 0 ∨ bits > mpdIeeeMaxBits ∨ bits % 32 ≠ 0 := by simp only [mpdIeeeMaxBits]; omega
      simp only [cIEEEContext, hs, bind, Except.bind, if_neg g, if_pos g2]; rfl
  · have h1 : mpdSsizeMin ≤ bits := by simp only [mpdSsizeMin]; omega
    have h2 : bits ≤ mpdSsizeMax := by simp only [mpdSsizeMax]; omega
    have g : ¬(bits ≤ 0 ∨ bits > 2 ^ 31 - 1) := by omega
    have g2 : ¬(bits ≤ 0 ∨ bits > mpdIeeeMaxBits ∨ bits % 32 ≠ 0) := by simpa [mpdIeeeMaxBits] using hb
    simp only [cIEEEContext, longAsSsize_ok bits h1 h2, bind, Except.bind, if_neg g, if_neg g2, pure,
      Except.pure]
  · unfold cIEEEContext ieeeContextC
    cases longAsSsize v with
    | error e => rfl
    | ok bits =>
      simp only [bind, Except.bind]
      by_cases g : bits ≤ 0 ∨ bits > 2 ^ 31 - 1
      · simp only [if_pos g]; rfl
      · simp only [if_neg g]
        by_cases g2 : bits ≤ 0 ∨ bits > mpdIeeeMaxBits ∨ bits % 32 ≠ 0
        · simp only [if_pos g2]; rfl
        · simp only [if_neg g2, pure, Except.pure, contextNew]; rfl

/-! ## The current context -/

/-- `getcontext()` ("Get the current default context"), for every heap whose templates are
contexts: when a context is current, that object itself, nothing changed (so two calls give the
same object); when none is (a new thread or `contextvars` context), a new object at `h.next` holding
`DefaultContext`'s values with its flags cleared and class `decimal.Context`, which becomes current,
and a second call returns it. Returning a copy of the current context, or not clearing the
template's flags, fails it. -/
def CGetcontextExact : Prop :=
  (∀ (h : CHeap) (o : Nat), h.var = some o → cGetcontext h = .ok (o, h) ∧ cGetCurrentContext h = .ok (o, h)) ∧
  (∀ (h : CHeap) (t : CContext), h.var = none → h.ctxs h.dc = some t → h.WF →
    ∃ h', cGetcontext h = .ok (h.next, h') ∧ h.ctxs h.next = none ∧
      h'.ctxs h.next = some { t with status := [] } ∧ h'.cls h.next = ctxClsC ∧
      h'.var = some h.next ∧ (∀ i, i ≠ h.next → h'.ctxs i = h.ctxs i) ∧ h'.next = h.next + 1 ∧
      cGetcontext h' = .ok (h.next, h'))

theorem cGetcontextExact_proven : CGetcontextExact := by
  refine ⟨fun h o hv => ?_, fun h t hv ht hw => ?_⟩
  · simp [cGetcontext, cGetCurrentContext, currentContextH, hv]
  · have hn := (hw h.next (Nat.le_refl _)).1
    refine ⟨{ ((h.alloc t).2.set h.next { t with status := [] }) with var := some h.next },
      ?_, hn, ?_, ?_, rfl, fun i hi => ?_, rfl, ?_⟩
    · simp only [cGetcontext, cGetCurrentContext, currentContextH, hv, initCurrentContextH, CHeap.self,
        ht, contextCopyH_eq, bind, Except.bind, pure, Except.pure]
      simp [CHeap.alloc, upd_same']
    · simp [CHeap.set, upd_same']
    · simp [CHeap.set, CHeap.alloc, upd_same']
    · simp [CHeap.set, CHeap.alloc, upd_other' _ _ _ _ hi]
    · simp [cGetcontext, cGetCurrentContext, currentContextH]

/-- `setcontext(v)` ("Set a new default context"), for every heap: an object that is not a context
raises `TypeError('argument must be a context')` and changes nothing; one of the three templates
(DefaultContext, BasicContext, ExtendedContext) is not installed itself but a new copy at `h.next`
with its values and flags cleared ("This is the current behavior of decimal.py", _decimal.c:1993);
any other context becomes current itself, with no new object, so later changes to it are seen by
`getcontext()`. Installing a copy of a non-template, or a template itself, fails it. -/
def CSetcontextExact : Prop :=
  (∀ (h : CHeap) (v : Nat), h.ctxs v = none →
    cSetcontext h v = .error (.typeError "argument must be a context")) ∧
  (∀ (h : CHeap) (v : Nat) (c : CContext), h.ctxs v = some c → (v = h.dc ∨ v = h.bc ∨ v = h.ec) →
    ∃ h', cSetcontext h v = .ok h' ∧ h'.var = some h.next ∧ h'.ctxs h.next = some { c with status := [] } ∧
      h'.cls h.next = ctxClsC ∧ (∀ i, i ≠ h.next → h'.ctxs i = h.ctxs i) ∧ h'.next = h.next + 1) ∧
  (∀ (h : CHeap) (v : Nat) (c : CContext), h.ctxs v = some c → ¬(v = h.dc ∨ v = h.bc ∨ v = h.ec) →
    cSetcontext h v = .ok { h with var := some v } ∧ cGetcontext { h with var := some v } = .ok (v, { h with var := some v }))

theorem cSetcontextExact_proven : CSetcontextExact := by
  refine ⟨fun h v hv => ?_, fun h v c hv ht => ?_, fun h v c hv ht => ?_⟩
  · simp [cSetcontext, cSetCurrentContext, contextCheckH, hv, bind, Except.bind]
  · refine ⟨{ ((h.alloc c).2.set h.next { c with status := [] }) with var := some h.next },
      ?_, rfl, ?_, ?_, fun i hi => ?_, rfl⟩
    · simp only [cSetcontext, cSetCurrentContext, contextCheckH, hv, if_pos ht, CHeap.self,
        contextCopyH_eq, bind, Except.bind, pure, Except.pure]
      simp [CHeap.alloc, upd_same']
    · simp [CHeap.set, upd_same']
    · simp [CHeap.set, CHeap.alloc, upd_same']
    · simp [CHeap.set, CHeap.alloc, upd_other' _ _ _ _ hi]
  · refine ⟨?_, ?_⟩
    · simp [cSetcontext, cSetCurrentContext, contextCheckH, hv, if_neg ht, bind, Except.bind, pure, Except.pure]
    · simp [cGetcontext, cGetCurrentContext, currentContextH]

/-- `localcontext(ctx=None, **kwargs)` ("Return a context manager for a copy of the supplied
context"), for every heap with a current context `g` (when there is none, `getcontext()`'s case
above runs first and stays): a `ctx` that is not `None` and not a context raises
`TypeError('optional argument must be a context')`; otherwise the keywords are applied by
`context_setattrs` to a copy of `ctx` (of `g` for `None`), an error there (a refused value)
propagates with nothing changed, and on success a new manager holds that copy, a new object, and
`g`, captured now. `__enter__` makes the copy current and returns it; `__exit__` makes `g` current
again, whatever was current in between (the twin difference recorded as
decimal-localcontext-twins). Copying lazily at `__enter__`, applying the keywords to `ctx` itself,
or restoring the context current at `__enter__` fails it. -/
def CLocalcontextExact : Prop :=
  ∀ (h : CHeap) (g : Nat) (gc : CContext) (a : CtxInit), h.var = some g → h.ctxs g = some gc → h.WF →
    (∀ o, h.ctxs o = none → cLocalcontextH h (.obj o) a = (h, .error (.typeError "optional argument must be a context"))) ∧
    (∀ (l : LocalArgH) (lc : CContext), (l = .none ∧ lc = gc ∨ ∃ o, l = .obj o ∧ h.ctxs o = some lc) →
      (∀ e, contextSetattrs lc a = .error e → cLocalcontextH h l a = (h, .error e)) ∧
      (∀ lc', contextSetattrs lc a = .ok lc' →
        ∃ h', cLocalcontextH h l a = (h', .ok (h.next + 1)) ∧ h.ctxs h.next = none ∧
          h'.ctxs h.next = some lc' ∧ h'.mgrs (h.next + 1) = some { loc := h.next, glob := g } ∧
          (∀ i, i ≠ h.next → h'.ctxs i = h.ctxs i) ∧ h'.var = h.var ∧
          (∀ h2, h2.mgrs (h.next + 1) = some { loc := h.next, glob := g } →
              cMgrSetLocal h2 (h.next + 1) = (cSetcontext h2 h.next).map (fun h3 => (h.next, h3))) ∧
          (∀ h2, h2.mgrs (h.next + 1) = some { loc := h.next, glob := g } → h2.ctxs g = some gc →
              ¬(g = h2.dc ∨ g = h2.bc ∨ g = h2.ec) →
              cMgrRestoreGlobal h2 (h.next + 1) = .ok { h2 with var := some g })))

theorem cLocalcontextExact_proven : CLocalcontextExact := by
  intro h g gc a hv hg hw
  have hn := (hw h.next (Nat.le_refl _)).1
  refine ⟨fun o ho => ?_, fun l lc hl => ⟨fun e he => ?_, fun lc' hok => ?_⟩⟩
  · simp [cLocalcontextH, currentContextH, hv, ho]
  · rcases hl with ⟨rfl, rfl⟩ | ⟨o, rfl, ho⟩
    · simp [cLocalcontextH, currentContextH, hv, CHeap.self, hg, he]
    · simp [cLocalcontextH, currentContextH, hv, CHeap.self, ho, he]
  · let al := h.alloc lc
    let h2 := al.2.set al.1 lc'
    have hres : cLocalcontextH h l a = ({ h2 with
        mgrs := upd h2.mgrs h2.next (some { loc := al.1, glob := g }), next := h2.next + 1 }, .ok h2.next) := by
      rcases hl with ⟨rfl, rfl⟩ | ⟨o, rfl, ho⟩
      · simp only [cLocalcontextH, currentContextH, hv, CHeap.self, hg, contextCopyH_eq, hok]; rfl
      · simp only [cLocalcontextH, currentContextH, hv, CHeap.self, ho, contextCopyH_eq, hok]; rfl
    refine ⟨_, hres, hn, ?_, ?_, fun i hi => ?_, rfl, fun h2 => ?_, fun h2 hm hg2 ht => ?_⟩
    · simp [h2, al, CHeap.set, CHeap.alloc, upd_same']
    · simp [h2, al, CHeap.set, CHeap.alloc, upd_same']
    · simp [h2, al, CHeap.set, CHeap.alloc, upd_other' _ _ _ _ hi]
    · intro hm
      simp only [cMgrSetLocal, CHeap.mgr, hm, bind, Except.bind, cSetcontext]
      cases cSetCurrentContext h2 h.next <;> rfl
    · simp [cMgrRestoreGlobal, CHeap.mgr, hm, cSetCurrentContext, contextCheckH, hg2, if_neg ht,
        bind, Except.bind, pure, Except.pure]

end PyLean.Decimal
