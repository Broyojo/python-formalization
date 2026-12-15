import PyLean.CoreLibs.Functools.Descr
import PyLean.CoreLibs.Functools.PartialProps

/-!
Whole-body laws of the descriptor bodies in Descr.lean, one per function. Each quantifies over every heap and
every world, so over every attribute read, `__get__`, `__self__` and `__bool__` user code can supply, raising
or not, and pins the exact result, heap and exception of each path.
-/

namespace PyLean.CoreLibs.Functools.Descr

open PyLean PyLean.CoreLibs.Functools

variable {σ : Type}

/-! ### `_PlaceholderType.__repr__` -/

/-- `eval(repr(x), vars(functools))` is `Placeholder`: for any module namespace and class state before
Lib/functools.py:295 runs, any lookup of further attributes, and any instance `x` (one made with
`object.__new__` too), the text `__repr__` returns evaluates in the module to the object `Placeholder` is bound
to, and every later `_PlaceholderType()` returns that same object. Doc: functools.rst describes `Placeholder`
as a singleton named by that global. -/
def PlaceholderReprEval : Prop :=
  ∀ (ns : NS) (s : PhState) (attr : Nat → List Char → Option Nat) (x : Nat),
    evalDotted (moduleInit ns s).1 attr (phRepr x) = .ok (placeholderNewPy s).1 ∧
    (placeholderNewPy (moduleInit ns s).2).1 = (placeholderNewPy s).1

theorem split_placeholder : splitDots "Placeholder".toList = ["Placeholder".toList] := by decide +kernel
theorem ident_placeholder : (["Placeholder".toList].all isIdent) = true := by decide +kernel
theorem locals_placeholder : (["Placeholder".toList].contains "<locals>".toList) = false := by decide +kernel

theorem lookup_placeholder (ns : NS) (p : Nat) : nsLookup (("Placeholder", p) :: ns) "Placeholder".toList = some p := by
  simp [nsLookup, List.find?]

theorem placeholderReprEval_proven : PlaceholderReprEval := by
  intro ns s attr x
  refine ⟨?_, ?_⟩
  · simp only [evalDotted, moduleInit, phRepr, placeholderRepr, split_placeholder, ident_placeholder,
      lookup_placeholder]
    simp [pure, Except.pure]
  · cases h : s.inst <;> simp [moduleInit, placeholderNewPy, h]

/-! ### `_PlaceholderType.__reduce__` -/

/-- Pickling round-trips exactly the singleton: through Lib/pickle.py, `pickle.loads(pickle.dumps(x))` is `x`
when `x` is the object Lib/functools.py:295 bound to `Placeholder`, and for any other instance (one made with
`object.__new__`) it is the `PicklingError` naming `repr(x)`, for any namespace, class state and attribute
lookup. Doc: the pickle docs for a `__reduce__` that returns a string. -/
def PlaceholderPickle : Prop :=
  ∀ (ns : NS) (s : PhState) (attr : Nat → List Char → Option Nat) (x : Nat),
    pickleRoundTrip (moduleInit ns s).1 attr "functools" (phRepr x) (moduleInit ns s).2 x (phReduce x) =
      if x = (placeholderNewPy s).1 then .ok x
      else .error (.named "PicklingError" (notSameMsg "Placeholder" "functools" "Placeholder"))

/-- The message as CPython prints it. -/
example : notSameMsg "Placeholder" "functools" "Placeholder" =
    "Can't pickle Placeholder: it's not the same object as functools.Placeholder" := by decide +kernel

theorem placeholderPickle_proven : PlaceholderPickle := by
  intro ns s attr x
  simp only [pickleRoundTrip, phReduce, placeholderReduce, split_placeholder, locals_placeholder,
    Bool.false_eq_true, ite_false, walkPath, moduleInit, lookup_placeholder, phRepr, placeholderRepr,
    Option.bind_some, List.foldlM_nil]
  by_cases hx : x = (placeholderNewPy s).1
  · subst hx; simp [pure]
  · have : (placeholderNewPy s).1 ≠ x := fun e => hx e.symm
    simp [hx, this]

/-! ### `partialmethod.__isabstractmethod__` -/

/-- `getattr(self.func, "__isabstractmethod__", False)`, for every world and heap: no `func` attribute is the
`AttributeError`; an `AttributeError` (or a subclass) from the read gives the object `False`; any other
exception propagates with the heap the read left; a value is returned as the very object read, not `bool()` of
it. And `abc` (`_PyObject_IsAbstract`) finds the `partialmethod` abstract exactly when, and failing exactly
how, it finds `self.func` so. Type invariant: `None`, `False` and `True` are three objects. -/
def PmAbstractLaw : Prop :=
  ∀ (σ : Type) (W : OWorld σ) (h : OHeap σ) (self : Ref), W.Wf →
    (h.pms self = none →
      pmIsAbstract W self h = (.error (pmNoAttr "func"), h)) ∧
    ∀ p, h.pms self = some p →
      (∀ e h', getattrH W p.func "__isabstractmethod__" h = (.error e, h') →
        pmIsAbstract W self h = if isAttr W e then (.ok W.falseR, h') else (.error e, h')) ∧
      (∀ v h', getattrH W p.func "__isabstractmethod__" h = (.ok v, h') →
        pmIsAbstract W self h = (.ok v, h')) ∧
      isAbstractVia W (pmIsAbstract W self) h = isAbstractVia W (getattrH W p.func "__isabstractmethod__") h

theorem isTrue_false {σ : Type} (W : OWorld σ) (hw : W.Wf) (h : OHeap σ) : isTrue W W.falseR h = (.ok false, h) := by
  have : W.falseR ≠ W.trueR := hw.2.2
  simp [isTrue, this]

/-- The read with a default, seen by `abc`, is the read itself. -/
theorem isAbstractVia_getattrD {σ : Type} (W : OWorld σ) (hw : W.Wf) (o : Ref) (h : OHeap σ) :
    isAbstractVia W (getattrD W o "__isabstractmethod__" W.falseR) h =
      isAbstractVia W (getattrH W o "__isabstractmethod__") h := by
  simp only [isAbstractVia, getattrD]
  rcases hr : getattrH W o "__isabstractmethod__" h with ⟨r, h'⟩
  cases r with
  | error e =>
    by_cases ha : isAttr W e = true
    · simp [ha, isTrue_false W hw]
    · simp [ha]
  | ok v => simp

theorem pmAbstractLaw_proven : PmAbstractLaw := by
  intro σ W h self hw
  refine ⟨fun hn => by simp [pmIsAbstract, pmRead, hn], fun p hp => ⟨?_, ?_, ?_⟩⟩
  · intro e h' he; simp [pmIsAbstract, pmRead, hp, getattrD, he]
  · intro v h' hv; simp [pmIsAbstract, pmRead, hp, getattrD, hv]
  · have : pmIsAbstract W self = fun h' => match pmRead h' self "func" with
        | .error e => (.error e, h')
        | .ok p => getattrD W p.func "__isabstractmethod__" W.falseR h' := rfl
    rw [← isAbstractVia_getattrD W hw]
    simp [isAbstractVia, pmIsAbstract, pmRead, hp]

/-! ### `singledispatchmethod.__isabstractmethod__` -/

/-- `getattr(self.func, '__isabstractmethod__', False)` on a `singledispatchmethod`, for every world and heap:
an exception from `self.func` (the `AttributeError` when `__dict__` has no `func`) propagates; then as for
`partialmethod`: `AttributeError` gives `False`, any other exception propagates, a value is returned as it is.
And `abc` finds the descriptor abstract exactly when it finds `self.func` so. Type invariant: `None`, `False`
and `True` are three objects. -/
def SdmAbstractLaw : Prop :=
  ∀ (σ : Type) (W : OWorld σ) (h : OHeap σ) (self : Ref), W.Wf →
    (∀ d, h.sdms self = some d → d.lookup "func" = none →
      sdmIsAbstract W self h = (.error (attrErr "'singledispatchmethod' object has no attribute 'func'"), h)) ∧
    (∀ e h', getattrH W self "func" h = (.error e, h') → sdmIsAbstract W self h = (.error e, h')) ∧
    ∀ f h1, getattrH W self "func" h = (.ok f, h1) →
      (∀ e h', getattrH W f "__isabstractmethod__" h1 = (.error e, h') →
        sdmIsAbstract W self h = if isAttr W e then (.ok W.falseR, h') else (.error e, h')) ∧
      (∀ v h', getattrH W f "__isabstractmethod__" h1 = (.ok v, h') → sdmIsAbstract W self h = (.ok v, h')) ∧
      isAbstractVia W (sdmIsAbstract W self) h = isAbstractVia W (getattrH W f "__isabstractmethod__") h1

theorem sdmAbstractLaw_proven : SdmAbstractLaw := by
  intro σ W h self hw
  refine ⟨fun d hd hf => by simp [sdmIsAbstract, getattrH, hd, hf], fun e h' he => by simp [sdmIsAbstract, he],
    fun f h1 hf => ⟨?_, ?_, ?_⟩⟩
  · intro e h' he; simp [sdmIsAbstract, hf, getattrD, he]
  · intro v h' hv; simp [sdmIsAbstract, hf, getattrD, hv]
  · rw [← isAbstractVia_getattrD W hw]
    simp [isAbstractVia, sdmIsAbstract, hf]

/-! ### `partialmethod._make_unbound_method` -/

/-- A `partialmethod` as `_partial_new` leaves it, Lib/functools.py:352-356: `_phcount` and `_merger` are what
`_partial_prepare_merger` gives for `args` (the flattening branch keeps the pair of the inner object, which
was built the same way). Type invariant. -/
def PmInv (p : PmRec) : Prop := p.phcount = phCount p.args ∧ p.merger = (prepareMerger p.args).2

/-- `_make_unbound_method`, for every world and heap. Making it: the new function is the next identity, and
its `__partialmethod__` is `self` itself, by identity; `__isabstractmethod__` is the object the property read,
`False` for an `AttributeError`; any other exception from the read propagates. Calling it (any later heap):
no positional argument is the `TypeError` for `cls_or_self`; otherwise the closure reads `self` as it is then,
and calls `self.func(cls_or_self, *filled, **{**self.keywords, **keywords})`, where the call's arguments fill
the placeholders left to right, or raises the `TypeError` naming `_phcount` and the count when there are too
few. Type invariant: `PmInv` of the `partialmethod` at call time. -/
def MakeUnboundLaw : Prop :=
  ∀ (σ : Type) (W : OWorld σ) (h : OHeap σ) (self : Ref),
    (h.pms self = none →
      makeUnbound W self h =
        (.error (pmNoAttr "func"), { h with next := h.next + 1 })) ∧
    (∀ p, h.pms self = some p →
      (∀ e h2, getattrH W p.func "__isabstractmethod__" { h with next := h.next + 1 } = (.error e, h2) →
        makeUnbound W self h =
          if isAttr W e then (.ok h.next, { h2 with fns := upd h2.fns h.next ⟨self, W.falseR⟩ })
          else (.error e, h2)) ∧
      (∀ v h2, getattrH W p.func "__isabstractmethod__" { h with next := h.next + 1 } = (.ok v, h2) →
        makeUnbound W self h = (.ok h.next, { h2 with fns := upd h2.fns h.next ⟨self, v⟩ }))) ∧
    (∀ (u : UFn) kw, methodCall W u [] kw h = (.error (.typeError missingSelfMsg), h)) ∧
    (∀ (u : UFn) first rest kw, h.pms u.pm = none →
      methodCall W u (first :: rest) kw h =
        (.error (pmNoAttr "_phcount"), h)) ∧
    (∀ (u : UFn) first rest kw p, h.pms u.pm = some p → PmInv p →
      methodCall W u (first :: rest) kw h =
        if p.phcount ≠ 0 ∧ rest.length < p.phcount then
          (.error (.typeError (missingMethodMsg p.phcount rest.length)), h)
        else W.call p.func (first :: fillCall p.args rest) (mergeKw p.keywords kw) h)

theorem methodCall_law {σ : Type} (W : OWorld σ) (h : OHeap σ) (u : UFn) (first : Ref) (rest : List Ref)
    (kw : List (String × Ref)) (p : PmRec) (hp : h.pms u.pm = some p) (hi : PmInv p) :
    methodCall W u (first :: rest) kw h =
      if p.phcount ≠ 0 ∧ rest.length < p.phcount then
        (.error (.typeError (missingMethodMsg p.phcount rest.length)), h)
      else W.call p.func (first :: fillCall p.args rest) (mergeKw p.keywords kw) h := by
  obtain ⟨hc, hm⟩ := hi
  simp only [methodCall, pmRead, hp, hc, hm]
  by_cases h0 : phCount p.args = 0
  · simp only [h0, ne_eq, not_true_eq_false, ite_false, false_and]
    rw [fillCall_no_ph _ _ h0]
    simp
  · have hg := itemget_merger p.args (rest.map PArg.val)
    simp only [h0, ne_eq, not_false_eq_true, ite_true, true_and, prepareMerger_some _ h0, hg,
      List.length_map]
    by_cases hl : rest.length < phCount p.args
    · have h1 : ¬ phCount p.args ≤ rest.length := by omega
      simp [hl, h1]
    · have h1 : phCount p.args ≤ rest.length := by omega
      simp only [h1, hl, ite_true, ite_false]
      rw [fillCall_eq_takeFill _ _ h1]
      simp

theorem makeUnboundLaw_proven : MakeUnboundLaw := by
  intro σ W h self
  refine ⟨fun hn => by simp [makeUnbound, pmIsAbstract, pmRead, hn], fun p hp => ⟨?_, ?_⟩,
    fun u kw => rfl, fun u first rest kw hn => by simp [methodCall, pmRead, hn],
    fun u first rest kw p hp hi => methodCall_law W h u first rest kw p hp hi⟩
  · intro e h2 he
    by_cases ha : isAttr W e = true
    · simp [makeUnbound, pmIsAbstract, pmRead, hp, getattrD, he, ha]
    · simp [makeUnbound, pmIsAbstract, pmRead, hp, getattrD, he, ha]
  · intro v h2 hv
    simp [makeUnbound, pmIsAbstract, pmRead, hp, getattrD, hv]

/-! ### `partialmethod.__get__` -/

/-- The instance-method outcome of Lib/functools.py:485-489 from heap `h`: `_make_unbound_method()`, then
`function.__get__(obj, cls)`, which is the function itself for `obj is None` and otherwise a new bound method
whose `__self__` is `obj` and whose `__func__` is that function. -/
def UnboundOut (W : OWorld σ) (self obj : Ref) (h : OHeap σ) (out : Py Ref × OHeap σ) : Prop :=
  match makeUnbound W self h with
  | (.error e, h') => out = (.error e, h')
  | (.ok f, h') =>
    if obj = W.noneR then out = (.ok f, h')
    else out = (.ok h'.next, { h' with next := h'.next + 1, bound := upd h'.bound h'.next (obj, f) })

/-- `partialmethod.__get__(obj, cls)`, for every world and heap, by what `getattr(self.func, "__get__", None)`
and the calls after it do. An exception from the read other than `AttributeError` propagates. With no
`__get__` (an `AttributeError`) or a `__get__` that is `None`, the result is the instance method of
`_make_unbound_method`: the docs' "non-descriptor callables as instance methods". Otherwise `get(obj, cls)`
runs and its exception propagates; if it returns `self.func` (by identity, `self.func` read after the call)
the result is again the instance method; if it returns anything else, `new_func`, the result is
`partial(new_func, *self.args, **self.keywords)` (its exception propagates), with `__self__` copied from
`new_func` when both the read and the assignment succeed, left alone on an `AttributeError` from either, and
any other exception from either propagating. A `partial` that is `None` falls back to the instance method too. -/
def PmGetLaw : Prop :=
  ∀ (σ : Type) (W : OWorld σ) (h : OHeap σ) (self obj cls : Ref),
    (h.pms self = none →
      pmGet W self obj cls h = (.error (pmNoAttr "func"), h)) ∧
    ∀ p0, h.pms self = some p0 →
      (∀ e h1, getattrH W p0.func "__get__" h = (.error e, h1) → isAttr W e = false →
        pmGet W self obj cls h = (.error e, h1)) ∧
      (∀ e h1, getattrH W p0.func "__get__" h = (.error e, h1) → isAttr W e = true →
        UnboundOut W self obj h1 (pmGet W self obj cls h)) ∧
      (∀ h1, getattrH W p0.func "__get__" h = (.ok W.noneR, h1) → UnboundOut W self obj h1 (pmGet W self obj cls h)) ∧
      ∀ get h1, getattrH W p0.func "__get__" h = (.ok get, h1) → get ≠ W.noneR →
        (∀ e h2, W.call get [obj, cls] [] h1 = (.error e, h2) → pmGet W self obj cls h = (.error e, h2)) ∧
        ∀ nf h2, W.call get [obj, cls] [] h1 = (.ok nf, h2) →
          (h2.pms self = none →
            pmGet W self obj cls h = (.error (pmNoAttr "func"), h2)) ∧
          ∀ p, h2.pms self = some p →
            (nf = p.func → UnboundOut W self obj h2 (pmGet W self obj cls h)) ∧
            (nf ≠ p.func →
              (∀ e h3, W.mkPartial nf p.args p.keywords h2 = (.error e, h3) → pmGet W self obj cls h = (.error e, h3)) ∧
              ∀ r h3, W.mkPartial nf p.args p.keywords h2 = (.ok r, h3) →
                let done := fun (h' : OHeap σ) (out : Py Ref × OHeap σ) =>
                  if r = W.noneR then UnboundOut W self obj h' out else out = (.ok r, h')
                (∀ e h4, getattrH W nf "__self__" h3 = (.error e, h4) →
                  if isAttr W e then done h4 (pmGet W self obj cls h) else pmGet W self obj cls h = (.error e, h4)) ∧
                ∀ v h4, getattrH W nf "__self__" h3 = (.ok v, h4) →
                  (∀ e h5, W.setattr r "__self__" v h4 = (.error e, h5) →
                    if isAttr W e then done h5 (pmGet W self obj cls h) else pmGet W self obj cls h = (.error e, h5)) ∧
                  (∀ h5, W.setattr r "__self__" v h4 = (.ok (), h5) → done h5 (pmGet W self obj cls h)))

theorem pmFinish_none {σ : Type} (W : OWorld σ) (self obj : Ref) (h : OHeap σ) :
    UnboundOut W self obj h (pmFinish W self obj W.noneR h) := by
  simp only [UnboundOut, pmFinish, ite_true]
  rcases hm : makeUnbound W self h with ⟨r, h'⟩
  cases r with
  | error e => simp
  | ok f =>
    simp only [funcGet]
    split <;> simp

theorem pmFinish_spec {σ : Type} (W : OWorld σ) (self obj r : Ref) (h : OHeap σ) :
    (if r = W.noneR then UnboundOut W self obj h (pmFinish W self obj r h)
      else pmFinish W self obj r h = (.ok r, h)) := by
  by_cases hr : r = W.noneR
  · subst hr; simpa using pmFinish_none W self obj h
  · simp [hr, pmFinish]

theorem pmGetLaw_proven : PmGetLaw := by
  intro σ W h self obj cls
  refine ⟨fun hn => by simp [pmGet, pmRead, hn], fun p0 hp0 => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro e h1 he ha
    simp [pmGet, pmRead, hp0, getattrD, he, ha]
  · intro e h1 he ha
    have := pmFinish_none W self obj h1
    simpa [pmGet, pmRead, hp0, getattrD, he, ha] using this
  · intro h1 he
    have := pmFinish_none W self obj h1
    simpa [pmGet, pmRead, hp0, getattrD, he] using this
  · intro get h1 hg hgn
    have hgD : getattrD W p0.func "__get__" W.noneR h = (.ok get, h1) := by simp [getattrD, hg]
    refine ⟨fun e h2 hc => by simp [pmGet, pmRead, hp0, hgD, hgn, hc], fun nf h2 hc => ⟨?_, ?_⟩⟩
    · intro hn; simp [pmGet, pmRead, hp0, hgD, hgn, hc, hn]
    · intro p hp
      refine ⟨fun hnf => ?_, fun hnf => ⟨?_, ?_⟩⟩
      · have := pmFinish_none W self obj h2
        simpa [pmGet, pmRead, hp0, hgD, hgn, hc, hp, hnf] using this
      · intro e h3 hm; simp [pmGet, pmRead, hp0, hgD, hgn, hc, hp, hnf, hm]
      · intro r h3 hm
        have hs := pmFinish_spec W self obj r
        refine ⟨fun e h4 hse => ?_, fun v h4 hsv => ⟨fun e h5 hst => ?_, fun h5 hst => ?_⟩⟩
        · by_cases ha : isAttr W e = true
          · simpa [pmGet, pmRead, hp0, hgD, hgn, hc, hp, hnf, hm, hse, ha] using hs h4
          · simp [pmGet, pmRead, hp0, hgD, hgn, hc, hp, hnf, hm, hse, ha]
        · by_cases ha : isAttr W e = true
          · simpa [pmGet, pmRead, hp0, hgD, hgn, hc, hp, hnf, hm, hsv, hst, ha] using hs h5
          · simp [pmGet, pmRead, hp0, hgD, hgn, hc, hp, hnf, hm, hsv, hst, ha]
        · simpa [pmGet, pmRead, hp0, hgD, hgn, hc, hp, hnf, hm, hsv, hst] using hs h5

/-! ### `_singledispatchmethod_get.__wrapped__` -/

/-- `self._unbound.func`, for every world and heap, as the body returns it and as `g.__wrapped__` sees it:
with no `_unbound` in the getter's `__dict__`, `__getattr__` raises a bare `AttributeError`; on a
`singledispatchmethod` the result is the very object its `__dict__` holds as `func` (what
`singledispatchmethod.__init__` stored at :1028), with the heap unchanged, and with no `func` the body raises
the `AttributeError` naming it, which `g.__wrapped__` turns into the bare one from `__getattr__`; on any other
object it is that object's `func` read, an `AttributeError` again becoming the bare one and any other exception
propagating. -/
def SdmWrappedLaw : Prop :=
  ∀ (σ : Type) (W : OWorld σ) (h : OHeap σ) (g : Ref),
    ((h.getters g).bind (·.lookup "_unbound") = none →
      sdmWrapped W g h = (.error (attrErr ""), h) ∧ getterProp W sdmWrapped g h = (.error (attrErr ""), h)) ∧
    ∀ u, (h.getters g).bind (·.lookup "_unbound") = some u →
      (∀ d f, h.sdms u = some d → d.lookup "func" = some f →
        sdmWrapped W g h = (.ok f, h) ∧ getterProp W sdmWrapped g h = (.ok f, h)) ∧
      (∀ d, h.sdms u = some d → d.lookup "func" = none →
        sdmWrapped W g h = (.error (attrErr "'singledispatchmethod' object has no attribute 'func'"), h) ∧
        getterProp W sdmWrapped g h = (.error (attrErr ""), h)) ∧
      (h.sdms u = none →
        sdmWrapped W g h = W.getattr u "func" h ∧
        (∀ e h', W.getattr u "func" h = (.error e, h') →
          getterProp W sdmWrapped g h = if isAttr W e then (.error (attrErr ""), h') else (.error e, h')) ∧
        (∀ v h', W.getattr u "func" h = (.ok v, h') → getterProp W sdmWrapped g h = (.ok v, h')))

theorem sdmWrappedLaw_proven : SdmWrappedLaw := by
  intro σ W h g
  have hAE : isAttr W (attrErr "") = true := by simp [isAttr, attrErr, PyExc.className]
  have hAE2 : isAttr W (attrErr "'singledispatchmethod' object has no attribute 'func'") = true := by
    simp [isAttr, attrErr, PyExc.className]
  refine ⟨fun hn => ?_, fun u hu => ⟨fun d f hd hf => ?_, fun d hd hf => ?_, fun hn => ⟨?_, ?_, ?_⟩⟩⟩
  · simp [getterProp, sdmWrapped, getterUnbound, hn, hAE]
  · simp [getterProp, sdmWrapped, getterUnbound, hu, getattrH, hd, hf]
  · simp [getterProp, sdmWrapped, getterUnbound, hu, getattrH, hd, hf, hAE2]
  · simp [sdmWrapped, getterUnbound, hu, getattrH, hn]
  · intro e h' he
    simp [getterProp, sdmWrapped, getterUnbound, hu, getattrH, hn, he]
  · intro v h' hv
    simp [getterProp, sdmWrapped, getterUnbound, hu, getattrH, hn, hv]

/-! ### `_singledispatchmethod_get.register` -/

/-- `self._unbound.register`, for every world and heap, as the body returns it and as `g.register` sees it:
with no `_unbound`, the bare `AttributeError`; on a `singledispatchmethod` whose `__dict__` shadows
`register`, that very object; otherwise a new bound method, the next identity, whose `__self__` is the
descriptor itself and whose `__func__` is `singledispatchmethod.register`, so `g.register == u.register`: it is
exactly what reading `register` on the descriptor gives; on any other object, that object's `register` read,
with an `AttributeError` becoming the bare one. -/
def SdmGetRegisterLaw : Prop :=
  ∀ (σ : Type) (W : OWorld σ) (h : OHeap σ) (g : Ref),
    ((h.getters g).bind (·.lookup "_unbound") = none →
      sdmGetRegister W g h = (.error (attrErr ""), h) ∧
      getterProp W sdmGetRegister g h = (.error (attrErr ""), h)) ∧
    ∀ u, (h.getters g).bind (·.lookup "_unbound") = some u →
      (∀ d v, h.sdms u = some d → d.lookup "register" = some v →
        sdmGetRegister W g h = (.ok v, h) ∧ getterProp W sdmGetRegister g h = (.ok v, h)) ∧
      (∀ d, h.sdms u = some d → d.lookup "register" = none →
        (sdmGetRegister W g h).1 = .ok h.next ∧
        (sdmGetRegister W g h).2.bound h.next = some (u, W.registerFn) ∧
        (sdmGetRegister W g h).2.next = h.next + 1 ∧
        (∀ r, r ≠ h.next → (sdmGetRegister W g h).2.bound r = h.bound r) ∧
        sdmGetRegister W g h = getattrH W u "register" h ∧
        getterProp W sdmGetRegister g h = sdmGetRegister W g h) ∧
      (h.sdms u = none →
        sdmGetRegister W g h = W.getattr u "register" h ∧
        (∀ e h', W.getattr u "register" h = (.error e, h') →
          getterProp W sdmGetRegister g h = if isAttr W e then (.error (attrErr ""), h') else (.error e, h')) ∧
        (∀ v h', W.getattr u "register" h = (.ok v, h') → getterProp W sdmGetRegister g h = (.ok v, h')))

theorem sdmGetRegisterLaw_proven : SdmGetRegisterLaw := by
  intro σ W h g
  have hAE : isAttr W (attrErr "") = true := by simp [isAttr, attrErr, PyExc.className]
  refine ⟨fun hn => ?_, fun u hu => ⟨fun d v hd hv => ?_, fun d hd hv => ?_, fun hn => ⟨?_, ?_, ?_⟩⟩⟩
  · simp [getterProp, sdmGetRegister, getterUnbound, hn, hAE]
  · simp [getterProp, sdmGetRegister, getterUnbound, hu, getattrH, hd, hv]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [sdmGetRegister, getterUnbound, hu, getattrH, hd, hv]
    · simp [sdmGetRegister, getterUnbound, hu, getattrH, hd, hv, upd]
    · simp [sdmGetRegister, getterUnbound, hu, getattrH, hd, hv]
    · intro r hr; simp [sdmGetRegister, getterUnbound, hu, getattrH, hd, hv, upd, hr]
    · simp [sdmGetRegister, getterUnbound, hu]
    · simp [getterProp, sdmGetRegister, getterUnbound, hu, getattrH, hd, hv]
  · simp [sdmGetRegister, getterUnbound, hu, getattrH, hn]
  · intro e h' he
    simp [getterProp, sdmGetRegister, getterUnbound, hu, getattrH, hn, he]
  · intro v h' hv
    simp [getterProp, sdmGetRegister, getterUnbound, hu, getattrH, hn, hv]

/-! ### Witnesses, each the behaviour CPython 3.15.2 shows for the same objects -/

/-- A world: `F` (20) raises an `AttributeError` subclass for `__isabstractmethod__` and has no `__get__`. -/
def wW : OWorld Unit :=
  { getattr := fun o name h =>
      if o = 20 ∧ name = "__isabstractmethod__" then (.error (.named "AbsErr" "abs"), h)
      else (.error (attrErr "~absent"), h)
    setattr := fun _ _ _ h => (.ok (), h)
    call := fun _ _ _ h => (.ok 999, h)
    mkPartial := fun _ _ _ h => (.ok h.next, { h with next := h.next + 1 })
    nbBool := fun _ h => (.ok true, h)
    attrSub := fun n => n == "AbsErr"
    noneR := 0, falseR := 1, trueR := 2, registerFn := 3 }

/-- `partialmethod(F, Placeholder, 101)`, a `singledispatchmethod(F)` (40) with one getter (50) and one whose
`_unbound` was deleted (51). -/
def wH : OHeap Unit :=
  { pms := fun r => if r = 10 then some ⟨20, [.ph, .val 101], [], 1, (prepareMerger [PArg.ph, .val 101]).2⟩ else none
    fns := fun _ => none, bound := fun _ => none
    sdms := fun r => if r = 40 then some [("dispatcher", 41), ("func", 20)] else none
    getters := fun r => if r = 50 then some [("_unbound", 40)] else if r = 51 then some [] else none
    next := 1000, ext := () }

-- `partialmethod(F).__isabstractmethod__` is `False` when the read raises an `AttributeError` subclass.
example : (pmIsAbstract wW 10 wH).1 = .ok 1 := by decide +kernel
-- `_method(0)` with one placeholder and no further argument.
example : (methodCall wW ⟨10, 1⟩ [5] [] wH).1 =
    .error (.typeError "missing positional arguments in 'partialmethod' call; expected at least 1, got 0") := by
  decide +kernel
example : (methodCall wW ⟨10, 1⟩ [] [] wH).1 = .error (.typeError
    "partialmethod._make_unbound_method.<locals>._method() missing 1 required positional argument: 'cls_or_self'") := by
  decide +kernel
-- `pm.__get__(obj, C)` for `F` without `__get__`: a new bound method over a new `_method` whose
-- `__partialmethod__` is `pm` and whose `__isabstractmethod__` is `False`.
example : (pmGet wW 10 11 12 wH).1 = .ok 1001 ∧ (pmGet wW 10 11 12 wH).2.bound 1001 = some (11, 1000) ∧
    (pmGet wW 10 11 12 wH).2.fns 1000 = some ⟨10, 1⟩ := by decide +kernel
-- `pm.__get__(None, C)` is the `_method` itself.
example : (pmGet wW 10 0 12 wH).1 = .ok 1000 ∧ (pmGet wW 10 0 12 wH).2.fns 1000 = some ⟨10, 1⟩ := by
  decide +kernel
-- `getter.__wrapped__` is `F`; with `_unbound` deleted it is the bare `AttributeError`.
example : (getterProp wW sdmWrapped 50 wH).1 = .ok 20 ∧
    (getterProp wW sdmWrapped 51 wH).1 = .error (attrErr "") := by decide +kernel
-- `getter.register` is a bound method of the descriptor and `singledispatchmethod.register`.
example : (getterProp wW sdmGetRegister 50 wH).1 = .ok 1000 ∧
    (getterProp wW sdmGetRegister 50 wH).2.bound 1000 = some (40, 3) := by decide +kernel
-- `singledispatchmethod(F).__isabstractmethod__` is `False`, and `abc` does not count it.
example : (sdmIsAbstract wW 40 wH).1 = .ok 1 ∧ (isAbstractVia wW (sdmIsAbstract wW 40) wH).1 = .ok false := by
  decide +kernel
-- `eval(repr(x))` for an instance that is not the singleton is still `Placeholder`, and pickling it fails.
example : evalDotted (moduleInit [] {}).1 (fun _ _ => none) (phRepr 1) = .ok 0 := by decide +kernel
example : pickleRoundTrip (moduleInit [] {}).1 (fun _ _ => none) "functools" (phRepr 1) (moduleInit [] {}).2 1
    (phReduce 1) = .error (.named "PicklingError"
      "Can't pickle Placeholder: it's not the same object as functools.Placeholder") := by decide +kernel

end PyLean.CoreLibs.Functools.Descr
