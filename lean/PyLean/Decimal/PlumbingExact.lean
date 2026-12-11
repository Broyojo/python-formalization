import PyLean.Decimal.Plumbing
import PyLean.Decimal.ContextExact

/-!
The context plumbing of `_pydecimal`, by identity (`Plumbing.lean`): what each function returns
and what it does to the heap of contexts, dicts, lists and the current-context variable.

Hypotheses are type invariants: a context's scalars are values `__setattr__` stored
(`CtxCell.Valid`), ids below `Heap.next` are the only ones in use (`CtxCell.Below`), and
`DefaultContext` is a context once the module is imported.
-/

namespace PyLean.Decimal

open PyLean

/-- A context's attributes are values `Context.__setattr__` accepted (_pydecimal.py:4030-4053):
`prec >= 1`, `Emin <= 0`, `Emax >= 0`, `capitals` and `clamp` in `{0, 1}`, and a non-str
`rounding` object equal to the mode it stands for. Type invariant: every assignment goes through
`__setattr__`. -/
def CtxCell.Valid (c : CtxCell) : Prop :=
  1 ≤ c.prec ∧ c.emin ≤ 0 ∧ 0 ≤ c.emax ∧ (c.capitals = 0 ∨ c.capitals = 1) ∧
    (c.clamp = 0 ∨ c.clamp = 1) ∧
    ∀ id eq st, c.roundingObj = some (id, eq, st) → eqIn eq roundingModes = .ok (some c.rounding)

/-- The objects a context holds were allocated before `h.next` (heap invariant). -/
def CtxCell.Below (c : CtxCell) (n : Nat) : Prop := c.flags < n ∧ c.traps < n ∧ c.ignored < n

/-- What `_set_signal_dict` does with the dicts `t` (traps, checked first) and `f` (flags),
then `k` when both are accepted. -/
def checkDicts {α : Type} (t f : List (SigKey × SigVal)) (k : Py α) : Py α :=
  match setSignalDict (.dict t) with
  | .error e => .error e
  | .ok _ =>
    match setSignalDict (.dict f) with
    | .error e => .error e
    | .ok _ => k

/-! ## Lemmas -/

theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v i = v := by simp [upd]

theorem upd_other {α : Type} (f : Nat → α) (i j : Nat) (v : α) (h : j ≠ i) : upd f i v j = f j := by
  simp [upd, h]

theorem roundingArg_view (h : Heap) (c : CtxCell) : (h.view c).roundingArg = c.roundingArg := rfl

theorem pySetattr_rounding_cell (p : PyContext) (c : CtxCell)
    (hv : ∀ id eq st, c.roundingObj = some (id, eq, st) → eqIn eq roundingModes = .ok (some c.rounding)) :
    pySetattr p "rounding" c.roundingArg = .ok { p with rounding := c.rounding, roundingObj := c.roundingObj } := by
  unfold CtxCell.roundingArg
  cases hr : c.roundingObj with
  | none => simp [pySetattr, roundingOfName_name, pure, Except.pure]
  | some x =>
    obtain ⟨id, eq, st⟩ := x
    simp [pySetattr, hv id eq st hr, bind, Except.bind, pure, Except.pure]

theorem orElse_int (n : Int) (d : CtxArg) : orElseArg (.int n) d = .int n := rfl

theorem orElse_rounding (c : CtxCell) (d : CtxArg) : orElseArg c.roundingArg d = c.roundingArg := by
  unfold CtxCell.roundingArg; cases c.roundingObj <;> rfl

theorem orElse_rounding' (h : Heap) (c : CtxCell) :
    orElseArg CtxArg.none (h.view c).roundingArg = c.roundingArg := rfl

/-- The six scalar assignments of `Context.__init__` with a valid context's attributes succeed
and store them; `k` is what follows. -/
theorem scalars_bind {α : Type} (p : PyContext) (c : CtxCell) (hv : c.Valid) (k : PyContext → Py α) :
    (do
      let p ← pySetattr p "prec" (.int c.prec)
      let p ← pySetattr p "rounding" c.roundingArg
      let p ← pySetattr p "Emin" (.int c.emin)
      let p ← pySetattr p "Emax" (.int c.emax)
      let p ← pySetattr p "capitals" (.int c.capitals)
      let p ← pySetattr p "clamp" (.int c.clamp)
      k p : Py α) =
      k { p with prec := c.prec, rounding := c.rounding, roundingObj := c.roundingObj,
                 emin := c.emin, emax := c.emax, capitals := c.capitals, clamp := c.clamp } := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hv
  have e1 : ¬ c.prec < 1 := by omega
  have e2 : ¬ c.emin > 0 := by omega
  have e3 : ¬ c.emax < 0 := by omega
  have e4 : ¬ (c.capitals < 0 ∨ c.capitals > 1) := by omega
  have e5 : ¬ (c.clamp < 0 ∨ c.clamp > 1) := by omega
  rw [pySetattr_prec, if_neg e1, ok_bind, pySetattr_rounding_cell _ c h6, ok_bind, pySetattr_emin,
    if_neg e2, ok_bind, pySetattr_emax, if_neg e3, ok_bind, pySetattr_capitals, if_neg e4, ok_bind,
    pySetattr_clamp, if_neg e5, ok_bind]

theorem checkDicts_bind {α : Type} (t f : List (SigKey × SigVal)) (k : Py α) :
    (do let _ ← setSignalDict (.dict t); let _ ← setSignalDict (.dict f); k) = checkDicts t f k := by
  unfold checkDicts
  cases setSignalDict (.dict t) <;> cases setSignalDict (.dict f) <;> rfl

/-- `Context(...)` whose six scalar arguments (or `DefaultContext`'s, for `None`) are a valid
context `c`'s attributes: they are stored, and what is left is `_ignored_flags`, `traps`, `flags`. -/
theorem hInit_eq (h : Heap) (dcc c : CtxCell) (hdc : h.ctxs h.dc = some dcc) (hv : c.Valid) (a : HInit)
    (hp : orElseArg a.prec (.int (h.view dcc).prec) = .int c.prec)
    (hr : orElseArg a.rounding (h.view dcc).roundingArg = c.roundingArg)
    (he1 : orElseArg a.emin (.int (h.view dcc).emin) = .int c.emin)
    (he2 : orElseArg a.emax (.int (h.view dcc).emax) = .int c.emax)
    (hc1 : orElseArg a.capitals (.int (h.view dcc).capitals) = .int c.capitals)
    (hc2 : orElseArg a.clamp (.int (h.view dcc).clamp) = .int c.clamp) :
    hInit h a = (do
      let (ig, h) := match a.ignored with
        | none => h.allocList []
        | some i => (i, h)
      let (t, h) ← hSigArg h (h.dicts dcc.traps) a.traps
      let _ ← setSignalDict (.dict (h.dicts t))
      let (f, h) ← hSigArg h zeroFlags a.flags
      let _ ← setSignalDict (.dict (h.dicts f))
      return h.allocCtx { c with flags := f, traps := t, ignored := ig }) := by
  unfold hInit
  simp only [Heap.ctx, hdc, ok_bind]
  rw [hp, hr, he1, he2, hc1, hc2, scalars_bind _ c hv]
  rfl

/-- `Context(prec, rounding, ..., f, t, _ignored_flags)` with a valid context's attributes and two
dict objects: the dicts are checked, traps first, and the new context holds exactly them. -/
theorem hInit_copyArgs (h : Heap) (dcc c : CtxCell) (hdc : h.ctxs h.dc = some dcc) (hv : c.Valid)
    (f t : Nat) :
    hInit h (copyArgs c (.ref f) (.ref t)) =
      checkDicts (h.dicts t) (h.dicts f) (.ok (h.allocCtx { c with flags := f, traps := t })) := by
  rw [hInit_eq h dcc c hdc hv _ rfl (orElse_rounding c _) rfl rfl rfl rfl, ← checkDicts_bind]
  rfl

/-! ## `_shallow_copy` and `copy` -/

/-- `Context._shallow_copy` (_pydecimal.py:4089-4094) of a context `c` gives a new context, at a
new id, that holds the same `flags` and `traps` dicts and `_ignored_flags` list as `c`, with
the same attributes; nothing else in the heap changes. The dicts are checked as `Context()`
checks them (traps first), so one that no longer is a signal dict raises. -/
def PlShallowCopyExact : Prop :=
  ∀ (h : Heap) (cid : Nat) (c dcc : CtxCell), h.ctxs cid = some c → c.Valid →
    h.ctxs h.dc = some dcc →
    hShallowCopy h cid = checkDicts (h.dicts c.traps) (h.dicts c.flags)
      (.ok (h.next, { h with ctxs := upd h.ctxs h.next (some c), next := h.next + 1 }))

theorem plShallowCopyExact_proven : PlShallowCopyExact := by
  intro h cid c dcc hc hv hdc
  simp only [hShallowCopy, Heap.ctx, hc, ok_bind]
  rw [hInit_copyArgs h dcc c hdc hv]
  rfl

/-- The heap after `copy` of the context `c`: two new dicts at `next` and `next + 1` with the
items of `c`'s flags and traps, and the new context at `next + 2`. -/
def copyHeap (h : Heap) (c : CtxCell) : Heap :=
  { h with dicts := upd (upd h.dicts h.next (h.dicts c.flags)) (h.next + 1) (h.dicts c.traps)
           ctxs := upd h.ctxs (h.next + 2) (some { c with flags := h.next, traps := h.next + 1 })
           next := h.next + 3 }

/-- `Context.copy` (and `__copy__`, _pydecimal.py:4096-4103) of a context `c` gives a new context
at `next + 2` holding two new dicts, at `next` and `next + 1`, with the items of `c`'s flags and
traps (other keys included, in order), the same attributes and the same `_ignored_flags` list
(it is passed, not copied); nothing else changes. -/
def PlCopyExact : Prop :=
  ∀ (h : Heap) (cid : Nat) (c dcc : CtxCell), h.ctxs cid = some c → c.Valid → c.Below h.next →
    h.ctxs h.dc = some dcc →
    hCopy h cid = checkDicts (h.dicts c.traps) (h.dicts c.flags) (.ok (h.next + 2, copyHeap h c))

theorem plCopyExact_proven : PlCopyExact := by
  intro h cid c dcc hc hv hb hdc
  obtain ⟨_, ht, _⟩ := hb
  simp only [hCopy, Heap.ctx, hc, ok_bind, Heap.allocDict]
  rw [hInit_copyArgs _ dcc c (by simpa using hdc) hv]
  have e3 : upd h.dicts h.next (h.dicts c.flags) c.traps = h.dicts c.traps := upd_other _ _ _ _ (by omega)
  have e4 : h.next + 1 ≠ h.next := by omega
  simp only [e3, upd_same, upd_other _ _ _ _ e4.symm, Heap.allocCtx, copyHeap]

/-! ## `clear_flags`, `clear_traps` -/

/-- `Context.clear_flags` (_pydecimal.py:4079-4082) sets every value of the flags dict object to
`0`, in place: its keys stay, in order, so every context holding that dict (a `_shallow_copy`,
a `Context(flags=d)`) sees the change; no other dict, no context and not the current context
changes. `clear_traps` (:4084-4087) does the same to the traps dict. -/
def PlClearExact : Prop :=
  ∀ (h : Heap) (cid : Nat) (c : CtxCell), h.ctxs cid = some c →
    (∃ h', hClearFlags h cid = .ok h' ∧ h'.ctxs = h.ctxs ∧ h'.next = h.next ∧ h'.var = h.var ∧
      h'.lists = h.lists ∧ (∀ i, i ≠ c.flags → h'.dicts i = h.dicts i) ∧
      (h'.dicts c.flags).map (·.1) = (h.dicts c.flags).map (·.1) ∧
      ∀ p ∈ h'.dicts c.flags, p.2 = { truth := false }) ∧
    (∃ h', hClearTraps h cid = .ok h' ∧ h'.ctxs = h.ctxs ∧ h'.next = h.next ∧ h'.var = h.var ∧
      h'.lists = h.lists ∧ (∀ i, i ≠ c.traps → h'.dicts i = h.dicts i) ∧
      (h'.dicts c.traps).map (·.1) = (h.dicts c.traps).map (·.1) ∧
      ∀ p ∈ h'.dicts c.traps, p.2 = { truth := false })

theorem zeroValues_keys (d : List (SigKey × SigVal)) : (zeroValues d).map (·.1) = d.map (·.1) := by
  simp [zeroValues]

theorem zeroValues_vals (d : List (SigKey × SigVal)) : ∀ p ∈ zeroValues d, p.2 = { truth := false } := by
  intro p hp
  simp only [zeroValues, List.mem_map] at hp
  obtain ⟨q, _, rfl⟩ := hp
  rfl

theorem plClearExact_proven : PlClearExact := by
  intro h cid c hc
  refine ⟨⟨h.setDict c.flags (zeroValues (h.dicts c.flags)), by simp [hClearFlags, Heap.ctx, hc, pure, Except.pure, bind, Except.bind],
    rfl, rfl, rfl, rfl, fun i hi => upd_other _ _ _ _ hi, ?_, ?_⟩,
    ⟨h.setDict c.traps (zeroValues (h.dicts c.traps)), by simp [hClearTraps, Heap.ctx, hc, pure, Except.pure, bind, Except.bind],
    rfl, rfl, rfl, rfl, fun i hi => upd_other _ _ _ _ hi, ?_, ?_⟩⟩
  · simp only [Heap.setDict, upd_same]; exact zeroValues_keys _
  · simp only [Heap.setDict, upd_same]; exact zeroValues_vals _
  · simp only [Heap.setDict, upd_same]; exact zeroValues_keys _
  · simp only [Heap.setDict, upd_same]; exact zeroValues_vals _

/-! ## `_ignore_flags`, `_ignore_all_flags`, `_regard_flags` -/

/-- `Context._ignore_flags(*flags)` (_pydecimal.py:4131-4136) returns the flags as a list and
makes `_ignored_flags` a new list (at `next`), the old one followed by the flags; the old list
object is left as it was, so a copy sharing it does not see the change. `_ignore_all_flags`
(:4127-4129) is the same with the nine signals in `_signals` order. -/
def PlIgnoreFlagsExact : Prop :=
  ∀ (h : Heap) (cid : Nat) (c : CtxCell) (fl : List Signal), h.ctxs cid = some c →
    hIgnoreFlags h cid fl =
      .ok (fl, { h with lists := upd h.lists h.next (h.lists c.ignored ++ fl), next := h.next + 1
                        ctxs := upd h.ctxs cid (some { c with ignored := h.next }) }) ∧
    hIgnoreAllFlags h cid =
      .ok ([.clamped, .divisionByZero, .inexact, .overflow, .rounded, .underflow, .invalidOperation,
            .subnormal, .floatOperation],
          { h with lists := upd h.lists h.next (h.lists c.ignored ++
              [.clamped, .divisionByZero, .inexact, .overflow, .rounded, .underflow,
               .invalidOperation, .subnormal, .floatOperation]), next := h.next + 1
                   ctxs := upd h.ctxs cid (some { c with ignored := h.next }) })

theorem plIgnoreFlagsExact_proven : PlIgnoreFlagsExact := by
  intro h cid c fl hc
  constructor <;> simp [hIgnoreAllFlags, hIgnoreFlags, Heap.ctx, hc, Heap.allocList, Heap.setCtx, pySignals,
    pure, Except.pure, bind, Except.bind]

/-- Each flag is removed in turn from one list: the result after all of them, or the
`ValueError` at the first one missing, the removals before it kept. -/
def removeSpec (lists : Nat → List Signal) (lid : Nat) : List RegArg → (Nat → List Signal) × Option PyExc
  | [] => (lists, none)
  | .sig f :: fs =>
    if f ∈ lists lid then removeSpec (upd lists lid ((lists lid).erase f)) lid fs
    else (lists, some (.valueError "list.remove(x): x not in list"))
  | .seq _ :: _ => (lists, some (.valueError "list.remove(x): x not in list"))

/-- `Context._regard_flags(*flags)` (_pydecimal.py:4138-4143) removes the flags (the elements of
a tuple or list given first) one by one from the `_ignored_flags` list object, in place, so a
context sharing the list (`copy` passes it on) sees the removals; a flag that is not there raises
`ValueError('list.remove(x): x not in list')` with the earlier removals kept. Only that list
changes. -/
def PlRegardFlagsExact : Prop :=
  ∀ (h : Heap) (cid : Nat) (c : CtxCell) (fl : List RegArg), h.ctxs cid = some c →
    let r := removeSpec h.lists c.ignored (match fl with
      | .seq l :: _ => l.map RegArg.sig
      | fl => fl)
    (hRegardFlags h cid fl).1 = { h with lists := r.1 } ∧ (hRegardFlags h cid fl).2 = r.2

theorem removeEach_spec : ∀ (fl : List RegArg) (h : Heap) (lid : Nat),
    removeEach h lid fl = ({ h with lists := (removeSpec h.lists lid fl).1 }, (removeSpec h.lists lid fl).2)
  | [], h, lid => rfl
  | .seq _ :: _, h, lid => rfl
  | .sig f :: fs, h, lid => by
    simp only [removeEach, removeSpec]
    split
    · rw [removeEach_spec fs]; rfl
    · rfl

theorem plRegardFlagsExact_proven : PlRegardFlagsExact := by
  intro h cid c fl hc
  simp only [hRegardFlags, Heap.ctx, hc, removeEach_spec]
  cases fl with
  | nil => exact ⟨rfl, rfl⟩
  | cons a rest => cases a <;> exact ⟨rfl, rfl⟩

/-! ## `_set_rounding` -/

/-- `Context._set_rounding(type)` (_pydecimal.py:4156-4173) returns the object `rounding` held
before, after assigning `type` through `__setattr__`: a mode name is stored, any other string
raises `TypeError('<s>: invalid rounding mode')` and leaves the context as it was; whatever
`__setattr__` does with other values (`pySetattr`) is what happens. -/
def PlSetRoundingExact : Prop :=
  ∀ (h : Heap) (cid : Nat) (c : CtxCell) (v : CtxArg), h.ctxs cid = some c →
    hSetRounding h cid v =
      (match pySetattr (h.view c) "rounding" v with
       | .error e => .error e
       | .ok p => .ok (c.roundingArg, h.setCtx cid (c.setScalars p))) ∧
    (∀ r : Rounding, hSetRounding h cid (.str r.name) =
      .ok (c.roundingArg, h.setCtx cid { c with rounding := r, roundingObj := none })) ∧
    (∀ s : String, roundingOfName s = none →
      hSetRounding h cid (.str s) = .error (.typeError s!"{s}: invalid rounding mode"))

theorem plSetRoundingExact_proven : PlSetRoundingExact := by
  intro h cid c v hc
  have main : ∀ v, hSetRounding h cid v =
      (match pySetattr (h.view c) "rounding" v with
       | .error e => .error e
       | .ok p => .ok (c.roundingArg, h.setCtx cid (c.setScalars p))) := by
    intro v
    simp only [hSetRounding, hSetattr, Heap.ctx, hc, ok_bind, Heap.deref]
    cases pySetattr (h.view c) "rounding" v <;> simp [bind, Except.bind, pure, Except.pure]
  refine ⟨main v, fun r => ?_, fun s hs => ?_⟩
  · rw [main]; simp [pySetattr, roundingOfName_name, pure, Except.pure, CtxCell.setScalars, Heap.view]
  · rw [main]
    simp [pySetattr, hs, invalidRoundingExc, CtxArg.pct, pctExc, CtxArg.strErr, roundingMsg, throw,
      throwThe, MonadExceptOf.throw]

/-! ## `__delattr__` -/

/-- `Context.__delattr__` (_pydecimal.py:4055-4056) refuses every attribute name with
`AttributeError('<name> cannot be deleted')`. -/
def PlDelattrExact : Prop :=
  ∀ name : String, pyDelattrMsg name = .error (.named "AttributeError" (name ++ " cannot be deleted"))

theorem plDelattrExact_proven : PlDelattrExact := by
  intro name; rfl

/-! ## `__reduce__` -/

/-- `Context.__reduce__` (_pydecimal.py:4059-4064) gives the object's own class (a `Context`
subclass pickles as itself) and the attributes and, for flags and traps, the keys whose value is
true, in the dicts' insertion order (any other key a dict holds included); for a context whose
dicts hold the nine signals and nothing else, those are the signals set, in the dict's order. -/
def PlReduceExact : Prop :=
  ∀ (typeOf : Nat → Nat) (h : Heap) (cid : Nat) (c : CtxCell), h.ctxs cid = some c →
    hReduce typeOf h cid = .ok (typeOf cid, ⟨c.prec, c.roundingArg, c.emin, c.emax, c.capitals, c.clamp,
      ((h.dicts c.flags).filter (fun p => p.2.truth)).map Prod.fst,
      ((h.dicts c.traps).filter (fun p => p.2.truth)).map Prod.fst⟩) ∧
    ∀ d : SigDict, h.dicts c.flags = keyed d →
      (hReduce typeOf h cid).map (·.2.flags) = .ok ((d.filter (·.2)).map (fun p => SigKey.sig p.1))

theorem plReduceExact_proven : PlReduceExact := by
  intro typeOf h cid c hc
  refine ⟨by simp [hReduce, Heap.ctx, hc, setKeys, pure, Except.pure, bind, Except.bind], fun d hd => ?_⟩
  simp only [hReduce, Heap.ctx, hc, ok_bind, setKeys, hd, keyed]
  simp [pure, Except.pure, Except.map, List.filter_map, Function.comp_def]

/-! ## `__repr__` -/

/-- `f.__name__` for a key of a flags or traps dict: a signal's class name; `kn k` for any other
key (the dicts are plain mutable dicts, so `c.flags[int] = 1` puts the class `int` there, whose
`__name__` is `'int'`; most objects raise `AttributeError`). -/
def keyNameOf (kn : SigKey → Py String) : SigKey → Py String
  | .sig s => .ok s.name
  | k => kn k

/-- One item of `[f.__name__ for f, v in d.items() if v]`: `bool(v)` (through `type(v).__bool__`,
which can raise), then for a true value `f.__name__`; `none` for an item the `if` drops. -/
def nameItem (kn : SigKey → Py String) (p : SigKey × SigVal) : Py (Option String) := do
  let b ← p.2.test
  if b then return some (← keyNameOf kn p.1) else return none

/-- The comprehension as Python evaluates it: the items in order, each one's test then name, the
first exception raised by either propagating; the kept names in order. -/
def nameList (kn : SigKey → Py String) (d : List (SigKey × SigVal)) : Py (List String) :=
  (d.mapM (nameItem kn)).map List.reduceOption

/-- `Context.__repr__` (_pydecimal.py:4066-4077) for every context whose ints print (at most 4300
digits) and whose rounding prints as `r`, and whatever its flags and traps dicts hold: the
attributes in order, then `flags=[...]` and `traps=[...]` listing `__name__` of every key whose
value tests true, in the dict's order (`nameList`: each value's `bool()`, which may be any object's
`__bool__`, then the key's `__name__`), signals or not. An int of more than 4300 digits raises the
int/str-limit `ValueError` (`%d`), `prec` first; a rounding object whose `str()` raises raises
that, after `prec`; the failing names and failing truth tests are `PlReprLimit`'s. -/
def PlReprExact : Prop :=
  ∀ (kn : SigKey → Py String) (h : Heap) (cid : Nat) (c : CtxCell) (r : String) (fl tr : List String),
    h.ctxs cid = some c → roundingText c = .ok r →
    numDigits c.prec.natAbs ≤ maxStrDigits → numDigits c.emin.natAbs ≤ maxStrDigits →
    numDigits c.emax.natAbs ≤ maxStrDigits → numDigits c.capitals.natAbs ≤ maxStrDigits →
    numDigits c.clamp.natAbs ≤ maxStrDigits →
    nameList kn (h.dicts c.flags) = .ok fl →
    nameList kn (h.dicts c.traps) = .ok tr →
    hRepr kn h cid = .ok
      (s!"Context(prec={c.prec}, rounding={r}, Emin={c.emin}, Emax={c.emax}, capitals={c.capitals}, clamp={c.clamp}" ++ ", " ++ "flags=[" ++
      ", ".intercalate fl ++ "]" ++ ", " ++ "traps=[" ++ ", ".intercalate tr ++ "]" ++ ")")

/-- The error side of `PlReprExact`, field by field in the format's order: `%d` of `prec`, then
`str()` of the rounding object, then `%d` of `Emin`, `Emax`, `capitals`, `clamp` (each int past
4300 digits raises the limit `ValueError`, so `Context(Emin=-10**5000)` cannot be printed even
with a small `prec`), then the flags comprehension and the traps comprehension: the first item
whose value's `bool()` raises (`c.flags[Inexact] = obj` with a raising `__bool__`), or whose key,
with a true value, has no `__name__`, raises that exception. -/
def PlReprLimit : Prop :=
  ∀ (kn : SigKey → Py String) (h : Heap) (cid : Nat) (c : CtxCell), h.ctxs cid = some c →
    (maxStrDigits < numDigits c.prec.natAbs → hRepr kn h cid = .error (.valueError limitToStrMsg)) ∧
    (numDigits c.prec.natAbs ≤ maxStrDigits → ∀ e, roundingText c = .error e → hRepr kn h cid = .error e) ∧
    (numDigits c.prec.natAbs ≤ maxStrDigits → ∀ r, roundingText c = .ok r →
      (maxStrDigits < numDigits c.emin.natAbs ∨ maxStrDigits < numDigits c.emax.natAbs ∨
        maxStrDigits < numDigits c.capitals.natAbs ∨ maxStrDigits < numDigits c.clamp.natAbs) →
      hRepr kn h cid = .error (.valueError limitToStrMsg)) ∧
    (numDigits c.prec.natAbs ≤ maxStrDigits → numDigits c.emin.natAbs ≤ maxStrDigits →
      numDigits c.emax.natAbs ≤ maxStrDigits → numDigits c.capitals.natAbs ≤ maxStrDigits →
      numDigits c.clamp.natAbs ≤ maxStrDigits → ∀ r, roundingText c = .ok r →
      (∀ e, nameList kn (h.dicts c.flags) = .error e → hRepr kn h cid = .error e) ∧
      (∀ fl e, nameList kn (h.dicts c.flags) = .ok fl → nameList kn (h.dicts c.traps) = .error e →
        hRepr kn h cid = .error e))

theorem setNamesH_keyed (kn : SigKey → Py String) : ∀ d : SigDict,
    setNamesH kn (keyed d) = .ok ((d.filter (·.2)).map (·.1.name))
  | [] => rfl
  | (s, b) :: rest => by
    have ih := setNamesH_keyed kn rest
    simp only [keyed] at ih
    cases b <;> simp [setNamesH, keyed, ih, SigVal.test, bind, Except.bind, pure, Except.pure]

theorem toString_string (s : String) : toString s = s := rfl

theorem intercalate3 (a b c : String) : ", ".intercalate [a, b, c] = a ++ ", " ++ b ++ ", " ++ c := rfl

theorem pctD_ok (n : Int) (h : numDigits n.natAbs ≤ maxStrDigits) : pctD n = .ok (toString n) := by
  simp [pctD, strLimit, Nat.not_lt.2 h, bind, Except.bind, pure, Except.pure]

/-- The recursive comprehension is the item-by-item `mapM` followed by dropping the `none`s. -/
theorem setNamesH_eq_nameList (kn : SigKey → Py String) : ∀ d : List (SigKey × SigVal),
    setNamesH kn d = nameList kn d
  | [] => rfl
  | (k, v) :: rest => by
    have ih := setNamesH_eq_nameList kn rest
    unfold nameList at ih ⊢
    simp only [setNamesH, List.mapM_cons, nameItem]
    cases hv : v.test with
    | error e => rfl
    | ok b =>
      cases b
      · simp only [bind, Except.bind, Bool.false_eq_true, ↓reduceIte, ih, pure, Except.pure]
        cases List.mapM (nameItem kn) rest <;> rfl
      · cases k with
        | sig s =>
          simp only [keyNameOf, bind, Except.bind, pure, Except.pure, ↓reduceIte, ih]
          cases List.mapM (nameItem kn) rest <;> rfl
        | other =>
          simp only [keyNameOf, bind, Except.bind, pure, Except.pure, ↓reduceIte, ih]
          cases kn _ <;> cases List.mapM (nameItem kn) rest <;> rfl

theorem plReprExact_proven : PlReprExact := by
  intro kn h cid c r fl tr hc hr h1 h2 h3 h4 h5 hf ht
  rw [← setNamesH_eq_nameList] at hf ht
  simp only [hRepr, Heap.ctx, hc, ok_bind, pctD_ok _ h1, pctD_ok _ h2, pctD_ok _ h3, pctD_ok _ h4,
    pctD_ok _ h5, hr, hf, ht, toString_string, intercalate3, pure, Except.pure]
  simp only [String.append_assoc]

/-- Signal-only dicts (what `Context()` builds): the names of the set signals, in order. -/
theorem plRepr_keyed (kn : SigKey → Py String) (fd : SigDict) :
    nameList kn (keyed fd) = .ok ((fd.filter (·.2)).map (·.1.name)) := by
  rw [← setNamesH_eq_nameList]; exact setNamesH_keyed kn fd

theorem pctD_err (n : Int) (h : maxStrDigits < numDigits n.natAbs) :
    pctD n = .error (.valueError limitToStrMsg) := by
  simp [pctD, strLimit, h, bind, Except.bind]

theorem plReprLimit_proven : PlReprLimit := by
  intro kn h cid c hc
  refine ⟨fun hl => ?_, fun h1 e he => ?_, fun h1 r hr hany => ?_,
    fun h1 h2 h3 h4 h5 r hr => ⟨fun e he => ?_, fun fl e hf he => ?_⟩⟩
  · simp [hRepr, Heap.ctx, hc, pctD, strLimit, hl, bind, Except.bind]
  · simp only [hRepr, Heap.ctx, hc, ok_bind, pctD_ok _ h1, he]; rfl
  · simp only [hRepr, Heap.ctx, hc, ok_bind, pctD_ok _ h1, hr]
    by_cases h2 : maxStrDigits < numDigits c.emin.natAbs
    · rw [pctD_err _ h2]; rfl
    rw [pctD_ok _ (Nat.le_of_not_lt h2), ok_bind]
    by_cases h3 : maxStrDigits < numDigits c.emax.natAbs
    · rw [pctD_err _ h3]; rfl
    rw [pctD_ok _ (Nat.le_of_not_lt h3), ok_bind]
    by_cases h4 : maxStrDigits < numDigits c.capitals.natAbs
    · rw [pctD_err _ h4]; rfl
    rw [pctD_ok _ (Nat.le_of_not_lt h4), ok_bind]
    have h5 : maxStrDigits < numDigits c.clamp.natAbs := by omega
    rw [pctD_err _ h5]; rfl
  · rw [← setNamesH_eq_nameList] at he
    simp only [hRepr, Heap.ctx, hc, ok_bind, pctD_ok _ h1, pctD_ok _ h2, pctD_ok _ h3, pctD_ok _ h4,
      pctD_ok _ h5, hr, he]; rfl
  · rw [← setNamesH_eq_nameList] at hf he
    simp only [hRepr, Heap.ctx, hc, ok_bind, pctD_ok _ h1, pctD_ok _ h2, pctD_ok _ h3, pctD_ok _ h4,
      pctD_ok _ h5, hr, hf, he]; rfl

/-! ## `getcontext`, `setcontext` -/

/-- `getcontext()` (_pydecimal.py:358-370) returns the current context when there is one and
changes nothing. When there is none it builds `Context()` from `DefaultContext` `d` and makes it
current: a new empty `_ignored_flags` list (at `next`), a new dict with `d`'s traps items (at
`next + 1`, checked as a signal dict, so a `DefaultContext.traps` mutated into a non-signal dict
raises), a new flags dict with every signal `0` in `_signals` order (at `next + 2`), and the
context itself, with `d`'s attributes, at `next + 3`. -/
def PlGetcontextExact : Prop :=
  ∀ (h : Heap),
    (∀ o, h.var = some o → hGetcontext h = .ok (o, h)) ∧
    ∀ d : CtxCell, h.var = none → h.ctxs h.dc = some d → d.Valid → d.Below h.next →
      hGetcontext h = checkDicts (h.dicts d.traps) zeroFlags
        (.ok (h.next + 3,
          { h with lists := upd h.lists h.next []
                   dicts := upd (upd h.dicts (h.next + 1) (h.dicts d.traps)) (h.next + 2) zeroFlags
                   ctxs := upd h.ctxs (h.next + 3)
                     (some { d with flags := h.next + 2, traps := h.next + 1, ignored := h.next })
                   next := h.next + 4, var := some (h.next + 3) }))

theorem zeroFlags_ok : ∃ r, setSignalDict (.dict zeroFlags) = .ok r :=
  ⟨_, setSignalDict_keyed clearDict0 clearDict0_total⟩

theorem plGetcontextExact_proven : PlGetcontextExact := by
  intro h
  refine ⟨fun o ho => by simp [hGetcontext, ho], fun d hv hdc hval hb => ?_⟩
  obtain ⟨_, ht, _⟩ := hb
  have e1 : upd h.dicts (h.next + 1) (h.dicts d.traps) (h.next + 1) = h.dicts d.traps := upd_same _ _ _
  have e2 : upd (upd h.dicts (h.next + 1) (h.dicts d.traps)) (h.next + 2) zeroFlags (h.next + 2) =
      zeroFlags := upd_same _ _ _
  simp only [hGetcontext, hv]
  rw [hInit_eq h d d hdc hval {} rfl (orElse_rounding' _ _) rfl rfl rfl rfl]
  simp only [hSigArg, Heap.allocList, Heap.allocDict, ok_bind, upd_same]
  unfold checkDicts
  cases setSignalDict (.dict (h.dicts d.traps)) <;> cases setSignalDict (.dict zeroFlags) <;> rfl

/-- A context `c` that is a template (`DefaultContext`, `BasicContext`, `ExtendedContext`). -/
def Heap.isTemplate (h : Heap) (o : Nat) : Prop := o = h.dc ∨ o = h.bc ∨ o = h.ec

instance (h : Heap) (o : Nat) : Decidable (h.isTemplate o) := by unfold Heap.isTemplate; infer_instance

/-- `setcontext(o)` (_pydecimal.py:372-377): any object that is not a template becomes the
current context as it is, a `Context` or not, and nothing else changes; a template `c` is
replaced by its `copy()` (`PlCopyExact`), whose new flags dict is then cleared, so the template's
own dicts are untouched. -/
def PlSetcontextExact : Prop :=
  ∀ (h : Heap) (o : Nat),
    (¬ h.isTemplate o → hSetcontext h o = .ok { h with var := some o }) ∧
    ∀ c dcc : CtxCell, h.isTemplate o → h.ctxs o = some c → c.Valid → c.Below h.next →
      h.ctxs h.dc = some dcc →
      hSetcontext h o = checkDicts (h.dicts c.traps) (h.dicts c.flags)
        (.ok { (copyHeap h c).setDict h.next (zeroValues (h.dicts c.flags)) with var := some (h.next + 2) })

theorem copyHeap_ctx (h : Heap) (c : CtxCell) : (copyHeap h c).ctxs (h.next + 2) = some { c with flags := h.next, traps := h.next + 1 } :=
  upd_same _ _ _

theorem copyHeap_dict (h : Heap) (c : CtxCell) : (copyHeap h c).dicts h.next = h.dicts c.flags := by
  simp only [copyHeap]; rw [upd_other _ _ _ _ (by omega), upd_same]

theorem plSetcontextExact_proven : PlSetcontextExact := by
  intro h o
  refine ⟨fun hn => ?_, fun c dcc ht hc hv hb hdc => ?_⟩
  · unfold Heap.isTemplate at hn
    simp [hSetcontext, hn, pure, Except.pure]
  · unfold Heap.isTemplate at ht
    simp only [hSetcontext, ht, if_true]
    rw [plCopyExact_proven h o c dcc hc hv hb hdc]
    unfold checkDicts
    cases setSignalDict (.dict (h.dicts c.traps)) <;> cases setSignalDict (.dict (h.dicts c.flags)) <;>
      simp [hClearFlags, Heap.ctx, copyHeap_ctx, copyHeap_dict, bind, Except.bind, pure, Except.pure]

/-! ## `_ContextManager` and `localcontext` -/

/-- The heap after `_ContextManager(ctx)`: `ctx.copy()` (`copyHeap`), then the manager at
`next + 3`, its `new_context` the copy, `saved_context` unset. -/
def mgrHeap (h : Heap) (c : CtxCell) : Heap :=
  { copyHeap h c with mgrs := upd h.mgrs (h.next + 3) (some { newContext := h.next + 2 }), next := h.next + 4 }

/-- `_ContextManager.__init__(new_context)` (_pydecimal.py:3941-3942) stores `new_context.copy()`
(`PlCopyExact`): a new context, never the one given; an object that is not a context has no `copy`. -/
def PlMgrInitExact : Prop :=
  ∀ (h : Heap) (cid : Nat),
    (h.ctxs cid = none → hMgrInit h cid = .error (noAttr "copy")) ∧
    ∀ c dcc : CtxCell, h.ctxs cid = some c → c.Valid → c.Below h.next → h.ctxs h.dc = some dcc →
      hMgrInit h cid = checkDicts (h.dicts c.traps) (h.dicts c.flags) (.ok (h.next + 3, mgrHeap h c))

theorem plMgrInitExact_proven : PlMgrInitExact := by
  intro h cid
  refine ⟨fun hn => by simp [hMgrInit, hCopy, Heap.ctx, hn, bind, Except.bind], fun c dcc hc hv hb hdc => ?_⟩
  simp only [hMgrInit]
  rw [plCopyExact_proven h cid c dcc hc hv hb hdc]
  unfold checkDicts
  cases setSignalDict (.dict (h.dicts c.traps)) <;> cases setSignalDict (.dict (h.dicts c.flags)) <;> rfl

/-- `_ContextManager.__enter__` (_pydecimal.py:3943-3946) saves the context current when it runs
(`getcontext()`, which creates one when there is none, `PlGetcontextExact`), not the one current
when the manager was made, makes `new_context` current and returns it. Entering the same manager
twice saves `new_context` the second time, so two exits leave `new_context` current. -/
def PlMgrEnterExact : Prop :=
  ∀ (h : Heap) (m : Nat) (mc : MgrCell), h.mgrs m = some mc → ¬ h.isTemplate mc.newContext →
    (∀ o, h.var = some o →
      hMgrEnter h m = .ok (mc.newContext,
        { h with mgrs := upd h.mgrs m (some { mc with saved := some o }), var := some mc.newContext })) ∧
    (∀ e, hGetcontext h = .error e → hMgrEnter h m = .error e) ∧
    (∀ s h1, hGetcontext h = .ok (s, h1) → ¬ h1.isTemplate mc.newContext →
      hMgrEnter h m = .ok (mc.newContext, { h1 with mgrs := upd h1.mgrs m (some { mc with saved := some s }),
                                                    var := some mc.newContext })) ∧
    (∀ o, h.var = some o → ¬ h.isTemplate o →
      ((do
        let (_, h) ← hMgrEnter h m
        let (_, h) ← hMgrEnter h m
        let h ← hMgrExit h m
        hMgrExit h m : Py Heap).map (·.var)) = .ok (some mc.newContext))

/-- `_ContextManager.__exit__` (_pydecimal.py:3947-3948) makes the saved context current again;
before any `__enter__` it raises `AttributeError`. -/
def PlMgrExitExact : Prop :=
  ∀ (h : Heap) (m : Nat) (mc : MgrCell), h.mgrs m = some mc →
    (mc.saved = none → hMgrExit h m =
      .error (.named "AttributeError" "'_ContextManager' object has no attribute 'saved_context'")) ∧
    ∀ s, mc.saved = some s → hMgrExit h m = hSetcontext h s

theorem setcontext_plain (h : Heap) (o : Nat) (hn : ¬ h.isTemplate o) :
    hSetcontext h o = .ok { h with var := some o } := (plSetcontextExact_proven h o).1 hn

theorem setcontext_ne (h : Heap) (o : Nat) (h1 : o ≠ h.dc) (h2 : o ≠ h.bc) (h3 : o ≠ h.ec) :
    hSetcontext h o = .ok { h with var := some o } := by
  simp [hSetcontext, h1, h2, h3, pure, Except.pure]

theorem plMgrEnterExact_proven : PlMgrEnterExact := by
  intro h m mc hm hn
  have n1 : mc.newContext ≠ h.dc := fun e => hn (Or.inl e)
  have n2 : mc.newContext ≠ h.bc := fun e => hn (Or.inr (Or.inl e))
  have n3 : mc.newContext ≠ h.ec := fun e => hn (Or.inr (Or.inr e))
  refine ⟨fun o ho => ?_, fun e he => ?_, fun sv h1 hg hn1 => ?_, fun o ho hot => ?_⟩
  · simp [hMgrEnter, Heap.mgr, hm, hGetcontext, ho, setcontext_ne, n1, n2, n3, bind, Except.bind, pure,
      Except.pure]
  · simp [hMgrEnter, Heap.mgr, hm, he, bind, Except.bind]
  · have m1 : mc.newContext ≠ h1.dc := fun e => hn1 (Or.inl e)
    have m2 : mc.newContext ≠ h1.bc := fun e => hn1 (Or.inr (Or.inl e))
    have m3 : mc.newContext ≠ h1.ec := fun e => hn1 (Or.inr (Or.inr e))
    simp [hMgrEnter, Heap.mgr, hm, hg, setcontext_ne, m1, m2, m3, bind, Except.bind, pure, Except.pure]
  · have o1 : o ≠ h.dc := fun e => hot (Or.inl e)
    have o2 : o ≠ h.bc := fun e => hot (Or.inr (Or.inl e))
    have o3 : o ≠ h.ec := fun e => hot (Or.inr (Or.inr e))
    simp [hMgrEnter, hMgrExit, Heap.mgr, hm, hGetcontext, ho, setcontext_ne, n1, n2, n3, o1, o2, o3, upd_same, bind,
      Except.bind, pure, Except.pure, Except.map]

theorem plMgrExitExact_proven : PlMgrExitExact := by
  intro h m mc hm
  exact ⟨fun hs => by simp [hMgrExit, Heap.mgr, hm, hs, bind, Except.bind],
    fun s hs => by simp [hMgrExit, Heap.mgr, hm, hs, bind, Except.bind]⟩

/-- `localcontext(ctx=None, **kwargs)` (_pydecimal.py:381-424): `ctx=None` stands for
`getcontext()` (which creates the current context when there is none, `PlGetcontextExact`); the
manager holds `ctx.copy()` (`PlMgrInitExact`), never `ctx` itself, and no context becomes current
(that waits for `__enter__`). The keywords are then assigned to the copy in the order given: a
key outside the eight attribute names raises `TypeError("'<key>' is an invalid keyword argument
for this function")` when reached, after the keys before it were assigned; each other key goes
through `Context.__setattr__`, so `None` is refused like any other non-int
(`localcontext(prec=None)` raises `TypeError('prec must be an integer')`). When the call raises
after `getcontext()` ran, the state `getcontext()` left stays (when `getcontext()` itself
raises, e.g. `Context()` refusing a `DefaultContext.traps` holding a non-signal key, the heap is
the one before the call: no current context is set): with no current context, the new
`Context()` it made is current afterwards (`localcontext(foo=1)` raises and still sets it). -/
def PlLocalcontextExact : Prop :=
  ∀ (h : Heap) (kw : List (String × HArg)),
    (∀ ctx r, hLocalcontext h ctx kw = .ok r ↔ hLocalcontextSt h ctx kw = .ok r) ∧
    (∀ o h1, hGetcontext h = .ok (o, h1) → h1.var = some o ∧
      ∀ e, hLocalcontext h1 (some o) kw = .error e → hLocalcontextSt h none kw = .error (e, h1)) ∧
    (∀ e, hGetcontext h = .error e → hLocalcontextSt h none kw = .error (e, h)) ∧
    (∀ c e, hLocalcontext h (some c) kw = .error e → hLocalcontextSt h (some c) kw = .error (e, h)) ∧
    (∀ o, h.var = some o → hLocalcontext h none kw = hLocalcontext h (some o) kw) ∧
    (h.var = none → hLocalcontext h none kw = (do
      let (o, h1) ← hGetcontext h
      hLocalcontext h1 (some o) kw)) ∧
    (∀ cid c dcc, h.ctxs cid = some c → c.Valid → c.Below h.next → h.ctxs h.dc = some dcc →
      hLocalcontext h (some cid) kw = checkDicts (h.dicts c.traps) (h.dicts c.flags)
        ((hApplyKwargs (mgrHeap h c) (h.next + 2) kw).map (fun h' => (h.next + 3, h')))) ∧
    (∀ n key v rest, hApplyKwargs h n ((key, v) :: rest) =
      if key ∈ contextAttributes then (hSetattr h n key v) >>= fun h => hApplyKwargs h n rest
      else .error (.typeError s!"'{key}' is an invalid keyword argument for this function")) ∧
    (∀ n c name v, h.ctxs n = some c → name ∈ ["prec", "Emin", "Emax", "capitals", "clamp", "rounding"] →
      hSetattr h n name (.arg v) = (pySetattr (h.view c) name v).map (fun p => h.setCtx n (c.setScalars p))) ∧
    (∀ n c, h.ctxs n = some c →
      hApplyKwargs h n [("prec", .arg .none)] = .error (.typeError "prec must be an integer"))

theorem hLocalcontext_some (h : Heap) (c : Nat) (kw : List (String × HArg)) :
    hLocalcontext h (some c) kw = (do
      let (m, h) ← hMgrInit h c
      let mc ← h.mgr m
      let h ← hApplyKwargs h mc.newContext kw
      return (m, h)) := by
  simp only [hLocalcontext, hLocalcontextSt, pure, Except.pure]
  split <;> rename_i heq <;> split at heq <;> simp_all

theorem hLocalcontext_none (h : Heap) (kw : List (String × HArg)) :
    hLocalcontext h none kw = (do
      let (o, h1) ← hGetcontext h
      hLocalcontext h1 (some o) kw) := by
  cases hg : hGetcontext h with
  | error e => simp [hLocalcontext, hLocalcontextSt, hg, bind, Except.bind]
  | ok p =>
    obtain ⟨o, h1⟩ := p
    simp only [hLocalcontext, hLocalcontextSt, hg, bind, Except.bind, pure, Except.pure]

theorem hGetcontext_var {h h1 : Heap} {o : Nat} (hg : hGetcontext h = .ok (o, h1)) : h1.var = some o := by
  unfold hGetcontext at hg
  split at hg
  · rename_i o' ho; cases hg; exact ho
  · revert hg; cases hInit h {} <;> simp [bind, Except.bind, pure, Except.pure]
    all_goals (intro ha hb; subst ha hb; rfl)

theorem plLocalcontextExact_proven : PlLocalcontextExact := by
  intro h kw
  refine ⟨fun ctx r => ?_, fun o h1 hg => ⟨hGetcontext_var hg, fun e he => ?_⟩,
    fun e he => by simp [hLocalcontextSt, he], fun c e he => ?_,
    fun o ho => ?_, fun ho => ?_, fun cid c dcc hc hv hb hdc => ?_, fun n key v rest => ?_,
    fun n c name v hc hn => ?_, fun n c hc => ?_⟩
  · unfold hLocalcontext
    constructor
    · split <;> simp_all
    · intro hr; simp [hr]
  · revert he
    simp only [hLocalcontext, hLocalcontextSt, hg, pure, Except.pure]
    split <;> rename_i heq <;> split at heq <;> simp_all
  · revert he
    simp only [hLocalcontext, hLocalcontextSt, pure, Except.pure]
    split <;> rename_i heq <;> split at heq <;> simp_all
  · rw [hLocalcontext_none]
    simp [hGetcontext, ho, bind, Except.bind]
  · rw [hLocalcontext_none]
  · rw [hLocalcontext_some]
    simp only [pure, Except.pure, ok_bind]
    rw [plMgrInitExact_proven h cid |>.2 c dcc hc hv hb hdc]
    unfold checkDicts
    cases setSignalDict (.dict (h.dicts c.traps)) <;> cases setSignalDict (.dict (h.dicts c.flags)) <;>
      try rfl
    simp only [ok_bind, Heap.mgr, mgrHeap, upd_same]
    cases hApplyKwargs _ _ kw <;> rfl
  · simp only [hApplyKwargs]
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hn
    have hf : (name == "flags" || name == "traps") = false := by
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hi : (name == "_ignored_flags") = false := by
      rcases hn with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [hSetattr, Heap.ctx, hc, ok_bind, Heap.deref, hf, hi]
    cases pySetattr (h.view c) name v <;> rfl
  · simp [hApplyKwargs, contextAttributes, hSetattr, Heap.ctx, hc, Heap.deref, pySetattr, setIntegerCheck,
      intValue, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    rfl

/-! ## The twins' context managers -/

/-- `_pydecimal` and `_decimal` leave the same context current after
`cm = localcontext(); setcontext(x); with cm: pass`. -/
def PlLocalcontextTwins : Prop :=
  ∀ (h : Heap) (x : Nat),
    ((do
      let (m, h) ← hLocalcontext h none []
      let h ← hSetcontext h x
      let (_, h) ← hMgrEnter h m
      hMgrExit h m : Py Heap).map (·.var)) =
    ((do
      let (m, h) ← cLocalcontext h none
      let h ← hSetcontext h x
      let h ← cMgrEnter h m
      cMgrExit h m : Py Heap).map (·.var))

/-- `DefaultContext`'s attributes (_pydecimal.py:6157-6165), with its dicts at 1 and 2. -/
def demoCell : CtxCell :=
  { prec := 28, rounding := .halfEven, emin := -999999, emax := 999999, capitals := 1, clamp := 0,
    flags := 1, traps := 2, ignored := 3 }

/-- `DefaultContext` (0), its dicts (1, 2) and list (3), two other templates (4, 5), the current
context 6 and another context 7, all with the default attributes. -/
def demoHeap : Heap :=
  { ctxs := fun i => if i = 0 ∨ i = 6 ∨ i = 7 then some demoCell else none
    dicts := fun i => if i = 1 then zeroFlags else if i = 2 then keyed defaultContext.traps else []
    lists := fun _ => [], mgrs := fun _ => none, next := 8, var := some 6, dc := 0, bc := 4, ec := 5 }

theorem plLocalcontextTwins_refuted : ¬ PlLocalcontextTwins := by
  intro hall
  have := hall demoHeap 7
  revert this
  decide

end PyLean.Decimal
