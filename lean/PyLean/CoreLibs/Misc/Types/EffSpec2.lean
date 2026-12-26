import PyLean.CoreLibs.Misc.Types.EffSpec

/-!
What `DynamicClassAttribute`, `_GeneratorWrapper` and `coroutine` do, on every path and in every world, in the form of
`EffSpec.lean`: a statement per body and a theorem that only the mirror satisfies it.
-/

namespace PyLean.CoreLibs.Misc.Types.Eff

open PyLean PyLean.CoreLibs.Functools.Eff

section
variable {σ α β : Type}

/-! ### `DynamicClassAttribute` -/

/-- `DynamicClassAttribute.__init__(self, fget, fset, fdel, doc)`; an argument left out is `None`. The three functions are
stored as they are, `None` too. `__doc__` is `doc` when that is true, and otherwise `fget.__doc__`, read only then (of
`None` too, when there is no `fget`). `overwrite_doc` says whether `doc` is `None`, so it is `False` for an empty `doc`.
`__isabstractmethod__` is the truth of `fget.__isabstractmethod__`, a missing one counting as `False`. The first exception
of a read, a truth test or a store is the outcome, and the stores after it are not made. -/
def DcaInitIs (f : {σ : Type} → TWorld σ → Ref → Ref → Ref → Ref → Ref → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (self fget fset fdel doc : Ref) (s : σ),
    let r := f W self fget fset fdel doc s
    let rest (d : Ref) (s : σ) : Prop :=
      Then (W.setattr self "__doc__" d s) r fun _ s =>
      Then (W.setattr self "overwrite_doc" (W.bool (decide (doc = W.none))) s) r fun _ s =>
      AttrThen W fget "__isabstractmethod__" s r fun a s =>
      Then (W.truth (a.getD (W.bool false)) s) r fun b s => r = W.setattr self "__isabstractmethod__" (W.bool b) s
    Then (W.setattr self "fget" fget s) r fun _ s =>
    Then (W.setattr self "fset" fset s) r fun _ s =>
    Then (W.setattr self "fdel" fdel s) r fun _ s =>
    Then (W.truth doc s) r fun t s =>
      (t = true → rest doc s) ∧ (t = false → Then (W.getattr fget "__doc__" s) r rest)

def DcaInitBody : Prop := DcaInitIs fun {_} W self g s d doc => dcaInit W self g s d doc

theorem dcaInitBody_proven : DcaInitBody := by
  intro σ W self g fs fd doc s
  dsimp only
  generalize hR : dcaInit W self g fs fd doc s = R
  replace hR := hR.symm
  simp only [dcaInit] at hR
  step; step; step
  have key : ∀ d s, R = (W.setattr self "__doc__" d >>= fun _ =>
      W.setattr self "overwrite_doc" (W.bool (decide (doc = W.none))) >>= fun _ =>
      getattrD W.toEWorld g "__isabstractmethod__" (W.bool false) >>= fun a =>
      W.truth a >>= fun b => W.setattr self "__isabstractmethod__" (W.bool b)) s →
      Then (W.setattr self "__doc__" d s) R fun _ s =>
      Then (W.setattr self "overwrite_doc" (W.bool (decide (doc = W.none))) s) R fun _ s =>
      AttrThen W g "__isabstractmethod__" s R fun a s =>
      Then (W.truth (a.getD (W.bool false)) s) R fun b s => R = W.setattr self "__isabstractmethod__" (W.bool b) s := by
    intro d s hR
    step; step
    exact attr_getattrD hR fun v s hR => then_run hR fun b s _ hR => hR
  refine then_run hR ?_
  intro t s _ hR
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
  · exact key doc s hR
  · exact then_run hR fun d s _ hR => key d s hR

theorem dcaInit_unique {f : {σ : Type} → TWorld σ → Ref → Ref → Ref → Ref → Ref → EM σ Unit} (hf : DcaInitIs f)
    (W : TWorld σ) (self g fs fd doc : Ref) (s : σ) : f W self g fs fd doc s = dcaInit W self g fs fd doc s := by
  have h := hf σ W self g fs fd doc s
  have h' := dcaInitBody_proven σ W self g fs fd doc s
  dsimp only at h h'
  generalize f W self g fs fd doc s = R at h ⊢
  generalize dcaInit W self g fs fd doc s = R' at h' ⊢
  det; det; det; det
  cases a
  · replace h := h.2 rfl
    replace h' := h'.2 rfl
    det; det; det
    refine attr_det h h' ?_
    intro v s h h'
    det
    exact h.trans h'.symm
  · replace h := h.1 rfl
    replace h' := h'.1 rfl
    det; det
    refine attr_det h h' ?_
    intro v s h h'
    det
    exact h.trans h'.symm

/-- `DynamicClassAttribute.__get__(self, instance)`. Through the class (`instance` is `None`) it asks for the truth of
`self.__isabstractmethod__`: true gives the descriptor itself, false raises a bare `AttributeError()`, which sends the
lookup to `__getattr__`. Through an instance, an `fget` that is `None` is `AttributeError("unreadable attribute")`;
otherwise the result, exception and state are those of `fget(instance)`, called once. -/
def DcaGetIs (f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (self inst : Ref) (s : σ),
    let r := f W self inst s
    (inst = W.none → Then (W.getattr self "__isabstractmethod__" s) r fun a s => Then (W.truth a s) r fun b s =>
      (b = true → r = (.ok self, s)) ∧ (b = false → r = (.error (.named "AttributeError" ""), s))) ∧
    (inst ≠ W.none → Then (W.getattr self "fget" s) r fun g s =>
      (g = W.none → r = (.error (.named "AttributeError" "unreadable attribute"), s)) ∧
      (g ≠ W.none → Then (W.getattr self "fget" s) r fun g s => r = W.call g [inst] [] s))

/-- `__set__(self, instance, value)`: an `fset` that is `None` is `AttributeError("can't set attribute")`; otherwise
`fset(instance, value)` is called once, its result dropped, its exception and its state kept. -/
def DcaSetIs (f : {σ : Type} → TWorld σ → Ref → Ref → Ref → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (self inst value : Ref) (s : σ),
    let r := f W self inst value s
    Then (W.getattr self "fset" s) r fun g s =>
      (g = W.none → r = (.error (.named "AttributeError" "can't set attribute"), s)) ∧
      (g ≠ W.none → Then (W.getattr self "fset" s) r fun g s => Then (W.call g [inst, value] [] s) r fun _ s => r = (.ok (), s))

/-- `__delete__(self, instance)`: an `fdel` that is `None` is `AttributeError("can't delete attribute")`; otherwise
`fdel(instance)` is called once, its result dropped, its exception and its state kept. -/
def DcaDeleteIs (f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Unit) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (self inst : Ref) (s : σ),
    let r := f W self inst s
    Then (W.getattr self "fdel" s) r fun g s =>
      (g = W.none → r = (.error (.named "AttributeError" "can't delete attribute"), s)) ∧
      (g ≠ W.none → Then (W.getattr self "fdel" s) r fun g s => Then (W.call g [inst] [] s) r fun _ s => r = (.ok (), s))

def DcaDescriptorBody : Prop :=
  DcaGetIs (fun {_} W a i => dcaGet W a i) ∧ DcaSetIs (fun {_} W a i v => dcaSet W a i v) ∧
  DcaDeleteIs (fun {_} W a i => dcaDelete W a i)

theorem dcaDescriptorBody_proven : DcaDescriptorBody := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ W self inst s
    dsimp only
    generalize hR : dcaGet W self inst s = R
    replace hR := hR.symm
    unfold dcaGet at hR
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_left h] at hR
      step; step
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> (subst h; exact hR)
    · rw [ite_eq_right h] at hR
      step
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [ite_eq_left h] at hR; exact hR
      · rw [ite_eq_right h] at hR
        step
        exact hR
  · intro σ W self inst v s
    dsimp only
    generalize hR : dcaSet W self inst v s = R
    replace hR := hR.symm
    simp only [dcaSet] at hR
    step
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_left h] at hR; exact hR
    · rw [ite_eq_right h] at hR
      step; step
      exact hR
  · intro σ W self inst s
    dsimp only
    generalize hR : dcaDelete W self inst s = R
    replace hR := hR.symm
    simp only [dcaDelete] at hR
    step
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_left h] at hR; exact hR
    · rw [ite_eq_right h] at hR
      step; step
      exact hR

theorem dcaGet_unique {f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref} (hf : DcaGetIs f) (W : TWorld σ)
    (self i : Ref) (s : σ) : f W self i s = dcaGet W self i s := by
  have h := hf σ W self i s
  have h' := dcaDescriptorBody_proven.1 σ W self i s
  by_cases hi : i = W.none
  · replace h := h.1 hi
    replace h' := h'.1 hi
    det; det
    cases a
    · exact (h.2 rfl).trans (h'.2 rfl).symm
    · exact (h.1 rfl).trans (h'.1 rfl).symm
  · replace h := h.2 hi
    replace h' := h'.2 hi
    det
    by_cases hg : a = W.none
    · exact (h.1 hg).trans (h'.1 hg).symm
    · replace h := h.2 hg
      replace h' := h'.2 hg
      det
      exact h.trans h'.symm

theorem dcaSet_unique {f : {σ : Type} → TWorld σ → Ref → Ref → Ref → EM σ Unit} (hf : DcaSetIs f) (W : TWorld σ)
    (self i v : Ref) (s : σ) : f W self i v s = dcaSet W self i v s := by
  have h := hf σ W self i v s
  have h' := dcaDescriptorBody_proven.2.1 σ W self i v s
  det
  by_cases hg : a = W.none
  · exact (h.1 hg).trans (h'.1 hg).symm
  · replace h := h.2 hg
    replace h' := h'.2 hg
    det; det
    exact h.trans h'.symm

theorem dcaDelete_unique {f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Unit} (hf : DcaDeleteIs f) (W : TWorld σ)
    (self i : Ref) (s : σ) : f W self i s = dcaDelete W self i s := by
  have h := hf σ W self i s
  have h' := dcaDescriptorBody_proven.2.2 σ W self i s
  det
  by_cases hg : a = W.none
  · exact (h.1 hg).trans (h'.1 hg).symm
  · replace h := h.2 hg
    replace h' := h'.2 hg
    det; det
    exact h.trans h'.symm

/-- The end of `getter`, `setter` and `deleter`: `type(self)`, taken before (`cls`), is called with the three functions and
the doc. Its result, whatever it is, gets `self.overwrite_doc` as its `overwrite_doc` and is returned. Nothing is stored
on `self`. An exception of the constructor, the read or the store is the outcome. -/
def CopyIs (W : TWorld σ) (self cls fget fset fdel doc : Ref) (r : Py Ref × σ) (s : σ) : Prop :=
  Then (W.call cls [fget, fset, fdel, doc] [] s) r fun result s =>
  Then (W.getattr self "overwrite_doc" s) r fun ow s =>
  Then (W.setattr result "overwrite_doc" ow s) r fun _ s => r = (.ok result, s)

/-- `getter(self, fget)`: when `self.overwrite_doc` is true, `fget.__doc__` is read, and it is the doc of the copy when it
is true; otherwise the doc is `self.__doc__`, which is read only then. `fset` and `fdel` are those of `self`. The
class called is `type(self)`, a subclass's own constructor for a subclass. -/
def DcaGetterIs (f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (self fget : Ref) (s : σ),
    let r := f W self fget s
    let copy (fdoc : Ref) (s : σ) : Prop :=
      let cls := W.typeOf self s
      Then (W.getattr self "fset" s) r fun fset s => Then (W.getattr self "fdel" s) r fun fdel s =>
      Then (W.truth fdoc s) r fun t s =>
        (t = true → CopyIs W self cls fget fset fdel fdoc r s) ∧
        (t = false → Then (W.getattr self "__doc__" s) r fun d s => CopyIs W self cls fget fset fdel d r s)
    Then (W.getattr self "overwrite_doc" s) r fun ow s => Then (W.truth ow s) r fun o s =>
      (o = true → Then (W.getattr fget "__doc__" s) r copy) ∧ (o = false → copy W.none s)

/-- `setter(self, fset)`: a copy with the `fget`, `fdel` and `__doc__` of `self`; no attribute of `fset` is read. -/
def DcaSetterIs (f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (self fset : Ref) (s : σ),
    let r := f W self fset s
    let cls := W.typeOf self s
    Then (W.getattr self "fget" s) r fun fget s => Then (W.getattr self "fdel" s) r fun fdel s =>
    Then (W.getattr self "__doc__" s) r fun d s => CopyIs W self cls fget fset fdel d r s

/-- `deleter(self, fdel)`: a copy with the `fget`, `fset` and `__doc__` of `self`; no attribute of `fdel` is read. -/
def DcaDeleterIs (f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (self fdel : Ref) (s : σ),
    let r := f W self fdel s
    let cls := W.typeOf self s
    Then (W.getattr self "fget" s) r fun fget s => Then (W.getattr self "fset" s) r fun fset s =>
    Then (W.getattr self "__doc__" s) r fun d s => CopyIs W self cls fget fset fdel d r s

def DcaCopiesBody : Prop :=
  DcaGetterIs (fun {_} W a g => dcaGetter W a g) ∧ DcaSetterIs (fun {_} W a g => dcaSetter W a g) ∧
  DcaDeleterIs (fun {_} W a g => dcaDeleter W a g)

theorem copy_run {W : TWorld σ} {self cls g fs fd d : Ref} {R : Py Ref × σ} {s : σ}
    (hR : R = (W.call cls [g, fs, fd, d] [] >>= fun x => copyOverwrite W self x) s) : CopyIs W self cls g fs fd d R s := by
  simp only [copyOverwrite] at hR
  refine then_run hR fun x s _ hR => then_run hR fun o s _ hR => then_run hR fun _ s _ hR => hR

theorem copy_det {W : TWorld σ} {self cls g fs fd d : Ref} {R R' : Py Ref × σ} {s : σ}
    (h : CopyIs W self cls g fs fd d R s) (h' : CopyIs W self cls g fs fd d R' s) : R = R' :=
  then_det h h' fun _ _ _ h h' => then_det h h' fun _ _ _ h h' => then_det h h' fun _ _ _ h h' => h.trans h'.symm

theorem dcaCopiesBody_proven : DcaCopiesBody := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ W self g s
    dsimp only
    generalize hR : dcaGetter W self g s = R
    replace hR := hR.symm
    simp only [dcaGetter] at hR
    step
    refine then_run hR ?_
    intro o s _ hR
    have key : ∀ fdoc s, R = (W.type self >>= fun cls => W.getattr self "fset" >>= fun fs => W.getattr self "fdel" >>= fun fd =>
        W.truth fdoc >>= fun t => if t = true then (pure fdoc >>= fun d =>
          W.call cls [g, fs, fd, d] [] >>= fun x => copyOverwrite W self x)
        else (W.getattr self "__doc__" >>= fun d =>
          W.call cls [g, fs, fd, d] [] >>= fun x => copyOverwrite W self x)) s →
        Then (W.getattr self "fset" s) R fun fs s' => Then (W.getattr self "fdel" s') R fun fd s' =>
        Then (W.truth fdoc s') R fun t s' =>
          (t = true → CopyIs W self (W.typeOf self s) g fs fd fdoc R s') ∧
          (t = false → Then (W.getattr self "__doc__" s') R fun d s' => CopyIs W self (W.typeOf self s) g fs fd d R s') := by
      intro fdoc s hR
      rw [bind_run] at hR
      refine then_run hR fun fs s _ hR => then_run hR fun fd s _ hR => then_run hR fun t s _ hR => ?_
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
      · exact copy_run hR
      · exact then_run hR fun d s _ hR => copy_run hR
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
    · exact then_run hR fun d s _ hR => key d s hR
    · exact key _ s (hR.trans (congrFun (ite_eq_right (by decide)) s))
  · intro σ W self g s
    dsimp only
    generalize hR : dcaSetter W self g s = R
    replace hR := hR.symm
    simp only [dcaSetter] at hR
    rw [bind_run] at hR
    exact then_run hR fun _ s _ hR => then_run hR fun _ s _ hR => then_run hR fun _ s _ hR => copy_run hR
  · intro σ W self g s
    dsimp only
    generalize hR : dcaDeleter W self g s = R
    replace hR := hR.symm
    simp only [dcaDeleter] at hR
    rw [bind_run] at hR
    exact then_run hR fun _ s _ hR => then_run hR fun _ s _ hR => then_run hR fun _ s _ hR => copy_run hR

theorem dcaGetter_unique {f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref} (hf : DcaGetterIs f) (W : TWorld σ)
    (self g : Ref) (s : σ) : f W self g s = dcaGetter W self g s := by
  have h := hf σ W self g s
  have h' := dcaCopiesBody_proven.1 σ W self g s
  dsimp only at h h'
  generalize f W self g s = R at h ⊢
  generalize dcaGetter W self g s = R' at h' ⊢
  det; det
  cases a
  · replace h := h.2 rfl
    replace h' := h'.2 rfl
    det; det; det
    cases a
    · exact then_det (h.2 rfl) (h'.2 rfl) fun _ _ _ h h' => copy_det h h'
    · exact copy_det (h.1 rfl) (h'.1 rfl)
  · replace h := h.1 rfl
    replace h' := h'.1 rfl
    det; det; det; det
    cases a
    · exact then_det (h.2 rfl) (h'.2 rfl) fun _ _ _ h h' => copy_det h h'
    · exact copy_det (h.1 rfl) (h'.1 rfl)

theorem dcaSetter_unique {f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref} (hf : DcaSetterIs f) (W : TWorld σ)
    (self g : Ref) (s : σ) : f W self g s = dcaSetter W self g s := by
  have h := hf σ W self g s
  have h' := dcaCopiesBody_proven.2.1 σ W self g s
  det; det; det
  exact copy_det h h'

theorem dcaDeleter_unique {f : {σ : Type} → TWorld σ → Ref → Ref → EM σ Ref} (hf : DcaDeleterIs f) (W : TWorld σ)
    (self g : Ref) (s : σ) : f W self g s = dcaDeleter W self g s := by
  have h := hf σ W self g s
  have h' := dcaCopiesBody_proven.2.2 σ W self g s
  det; det; det
  exact copy_det h h'

/-! ### `_GeneratorWrapper` -/

/-- `_GeneratorWrapper.__init__(self, gen)`: it reads `gen.__class__`, `gen.__name__` and `gen.__qualname__`, in this order,
and stores `gen`, whether the first is the class `GeneratorType` itself (a subclass or another class that claims to be a
generator does not count), and the two names, any objects, with `None` for a missing one. An exception of the first read,
or one of the others that is no `AttributeError`, is the outcome. -/
def WrapperInitIs (f : {σ : Type} → TWorld σ → Ref → EM σ GW) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (gen : Ref) (s : σ),
    let r := f W gen s
    Then (W.getattr gen "__class__" s) r fun c s =>
      AttrThen W gen "__name__" s r fun n s => AttrThen W gen "__qualname__" s r fun q s =>
        r = (.ok ⟨gen, decide (c = W.glob "GeneratorType"), n.getD W.none, q.getD W.none⟩, s)

/-- `_GeneratorWrapper.__iter__`, and `__await__`, which is the same function: of the wrapper object `self` that
`_GeneratorWrapper(gen)` made in the state `s`, it is `gen` itself when `gen.__class__` was `GeneratorType` then, and
`self` otherwise; no attribute of `gen` is read again. No other function of the class stores to the attributes, so this
holds after any calls of them. -/
def WrapperIterIs (g : Ref → GW → Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (self gen : Ref) (s s1 s2 : σ) (c : Ref) (w : GW),
    W.getattr gen "__class__" s = (.ok c, s1) → wrapperInit W gen s = (.ok w, s2) →
    (c = W.glob "GeneratorType" → g self w = gen) ∧ (c ≠ W.glob "GeneratorType" → g self w = self)

def WrapperInitBody : Prop := WrapperInitIs (fun {_} W g => wrapperInit W g) ∧ WrapperIterIs wrapperIter

theorem wrapperInitBody_proven : WrapperInitBody := by
  have h0 : WrapperInitIs (fun {_} W g => wrapperInit W g) := by
    intro σ W gen s
    dsimp only
    generalize hR : wrapperInit W gen s = R
    replace hR := hR.symm
    simp only [wrapperInit] at hR
    step
    exact attr_getattrD hR fun n s hR => attr_getattrD hR fun q s hR => hR
  refine ⟨h0, ?_⟩
  intro σ W self gen s s1 s2 c w hc hw
  have h := (h0 σ W gen s).2 c s1 hc
  dsimp only at h
  rw [hw] at h
  have e : w.wrapped = gen ∧ w.isgen = decide (c = W.glob "GeneratorType") := by
    have k2 : ∀ (n : Option Ref) (s : σ), (AttrThen W gen "__qualname__" s ((.ok w, s2) : Py GW × σ) fun q s =>
        ((.ok w, s2) : Py GW × σ) = (.ok ⟨gen, decide (c = W.glob "GeneratorType"), n.getD W.none, q.getD W.none⟩, s)) →
        w.wrapped = gen ∧ w.isgen = decide (c = W.glob "GeneratorType") := by
      intro n s h
      have fin : ∀ (q : Option Ref) (s : σ), ((.ok w, s2) : Py GW × σ) =
          (.ok ⟨gen, decide (c = W.glob "GeneratorType"), n.getD W.none, q.getD W.none⟩, s) →
          w.wrapped = gen ∧ w.isgen = decide (c = W.glob "GeneratorType") := by
        intro q s h
        have := Except.ok.inj (congrArg Prod.fst h)
        subst this
        exact ⟨rfl, rfl⟩
      rcases hq : W.getattr gen "__qualname__" s with ⟨e | q, s3⟩
      · cases he : W.isAttr e
        · exact nomatch congrArg Prod.fst ((h.2 e s3 hq).2 he)
        · exact fin none s3 ((h.2 e s3 hq).1 he)
      · exact fin (some q) s3 (h.1 q s3 hq)
    rcases hn : W.getattr gen "__name__" s1 with ⟨e | n, s3⟩
    · cases he : W.isAttr e
      · exact nomatch congrArg Prod.fst ((h.2 e s3 hn).2 he)
      · exact k2 none s3 ((h.2 e s3 hn).1 he)
    · exact k2 (some n) s3 (h.1 n s3 hn)
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> simp only [wrapperIter, e.1, e.2, h, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]

theorem wrapperInit_unique {f : {σ : Type} → TWorld σ → Ref → EM σ GW} (hf : WrapperInitIs f) (W : TWorld σ)
    (g : Ref) (s : σ) : f W g s = wrapperInit W g s := by
  have h := hf σ W g s
  have h' := wrapperInitBody_proven.1 σ W g s
  det
  exact attr_det h h' fun n s h h' => attr_det h h' fun q s h h' => h.trans h'.symm

/-- `st` is a `str` with the characters `t`, as far as `st.replace('GEN_', 'CORO_')` goes: looking the method up runs no
code, and calling it gives the `str` in which every `GEN_`, from the left, is `CORO_`. -/
def IsStr (W : TWorld σ) (st : Ref) (t : List Char) : Prop :=
  ∃ m, (∀ s, W.getattr st "replace" s = (.ok m, s)) ∧
    ∀ s, W.call m [W.str "GEN_", W.str "CORO_"] [] s = (.ok (W.str (String.ofList (genToCoro t))), s)

/-- `_GeneratorWrapper.cr_state`: one read of `gi_state` of the wrapped object, one read of `replace` of what that gave,
and the result of calling it with `'GEN_'` and `'CORO_'`, any object. An exception of a step is the outcome: a `gi_state`
without `replace` is an `AttributeError`. When `gi_state` is a `str`, the result is that text with every `GEN_` made
`CORO_` and nothing else changed: `p0 GEN_ p1 GEN_ ... pn`, no `GEN_` in any `pi`, becomes `p0 CORO_ p1 CORO_ ... pn`.
So the four states of a generator become the four of a coroutine. -/
def CrStateIs (f : {σ : Type} → TWorld σ → GW → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (w : GW) (s : σ),
    let r := f W w s
    Then (W.getattr w.wrapped "gi_state" s) r fun st s =>
      (Then (W.getattr st "replace" s) r fun m s => r = W.call m [W.str "GEN_", W.str "CORO_"] [] s) ∧
      (∀ parts : List (List Char), parts ≠ [] → (∀ p ∈ parts, ¬ "GEN_".toList <:+: p) →
        IsStr W st (List.intercalate "GEN_".toList parts) →
        r = (.ok (W.str (String.ofList (List.intercalate "CORO_".toList parts))), s)) ∧
      (∀ t ∈ ["CREATED", "RUNNING", "SUSPENDED", "CLOSED"], IsStr W st ("GEN_" ++ t).toList →
        r = (.ok (W.str ("CORO_" ++ t)), s))

def CrStateBody : Prop := CrStateIs fun {_} W w => crState W w

theorem genToCoro_app : ∀ p : List Char, ¬ "GEN_".toList <:+: p → ∀ rest : List Char,
    (rest = [] ∨ "GEN_".toList <+: rest) → genToCoro (p ++ rest) = p ++ genToCoro rest
  | [], _, _, _ => rfl
  | c :: p, h, rest, hr => by
    have ih := genToCoro_app p (fun h' => h (h'.trans (List.suffix_cons c p).isInfix)) rest hr
    have hn : ¬ "GEN_".toList <+: (c :: p) ++ rest := by
      intro hp
      by_cases hl : 4 ≤ (c :: p).length
      · exact h ((List.prefix_of_prefix_length_le hp (List.prefix_append _ _) (by simpa using hl)).isInfix)
      · rcases hr with rfl | ⟨r, rfl⟩
        · rw [List.append_nil] at hp; exact h hp.isInfix
        · match p, hl with
          | [], _ => simp [List.cons_prefix_cons] at hp
          | [_], _ => simp [List.cons_prefix_cons] at hp
          | [_, _], _ => simp [List.cons_prefix_cons] at hp
          | _ :: _ :: _ :: _, hl => simp at hl
    rw [List.cons_append, List.cons_append, ← ih]
    rw [List.cons_append] at hn
    generalize p ++ rest = q at hn ⊢
    refine genToCoro.eq_2 c q fun r hc hq => hn ?_
    subst hc hq
    exact ⟨r, rfl⟩

theorem genToCoro_parts : ∀ parts : List (List Char), (∀ p ∈ parts, ¬ "GEN_".toList <:+: p) →
    genToCoro (List.intercalate "GEN_".toList parts) = List.intercalate "CORO_".toList parts
  | [], _ => rfl
  | [p], h => by
    have := genToCoro_app p (h p (by simp)) [] (.inl rfl)
    simpa [List.intercalate, genToCoro] using this
  | p :: q :: ps, h => by
    have ih := genToCoro_parts (q :: ps) fun x hx => h x (by simp [hx])
    have e : ∀ sep : List Char, List.intercalate sep (p :: q :: ps) = p ++ (sep ++ List.intercalate sep (q :: ps)) := by
      intro sep; simp [List.intercalate]
    rw [e, e, genToCoro_app p (h p (by simp)) _ (.inr (List.prefix_append _ _)), ← ih]
    rfl

theorem crStateBody_proven : CrStateBody := by
  intro σ W w s
  dsimp only
  generalize hR : crState W w s = R
  replace hR := hR.symm
  simp only [crState] at hR
  step
  have str : ∀ t, IsStr W a t → R = (.ok (W.str (String.ofList (genToCoro t))), s) := by
    rintro t ⟨m, h1, h2⟩
    rw [hR, bind_run, h1]
    exact h2 s
  refine ⟨then_run hR fun m s _ hR => hR, fun parts _ hp h => ?_, fun t ht h => ?_⟩
  · rw [str _ h, genToCoro_parts parts hp]
  · rw [str _ h]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> rfl

theorem crState_unique {f : {σ : Type} → TWorld σ → GW → EM σ Ref} (hf : CrStateIs f) (W : TWorld σ) (w : GW) (s : σ) :
    f W w s = crState W w s := by
  have h := hf σ W w s
  have h' := crStateBody_proven σ W w s
  det
  replace h := h.1
  replace h' := h'.1
  det
  exact h.trans h'.symm

/-! ### `coroutine` -/

/-- `functools.wraps(func)(wrapped)`: a new function, given the attributes of `func` by `update_wrapper` (stated in
Lib/functools.py's entries), whose exceptions come out and whose result is that function. -/
def WrapIs (W : TWorld σ) (func : Ref) (r : Py Ref × σ) (s : σ) : Prop :=
  let w := W.newWrapped func s
  r = updateWrapper W.toEWorld w.1 func (W.glob "WRAPPER_ASSIGNMENTS") (W.glob "WRAPPER_UPDATES") w.2

/-- `coroutine(func)`.

* `func` not callable: the `TypeError`, and nothing is read.
* `func.__class__` is `FunctionType` itself, and the class of `func.__code__` (`None` when missing) is `CodeType` itself:
  the flags `func.__code__.co_flags`, read anew, decide. With a bit of `0x180` the result is `func`, and nothing is
  stored. Else with `0x20`, `func.__code__` becomes what `func.__code__.replace(co_flags=flags | 0x100)` returns, no other
  argument given, and the result is `func` itself. Else `func` is wrapped (`WrapIs`), as any plain function.
* Anything else is wrapped, and `__code__` is not looked at unless the first test was true.
* The first exception of any step is the outcome.

The last conjunct says which case it is for flags that are the `int` `n`. -/
def CoroutineIs (f : {σ : Type} → TWorld σ → Ref → EM σ Ref) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (func : Ref) (s : σ),
    let r := f W func s
    let mark (s : σ) : Prop :=
      Then (W.getattr func "__code__" s) r fun co s => Then (W.getattr co "replace" s) r fun rep s =>
      Then (W.getattr co "co_flags" s) r fun flags s => Then (W.binop "|" flags (W.int 0x100) s) r fun flags s =>
      Then (W.call rep [] [("co_flags", flags)] s) r fun new s =>
      Then (W.setattr func "__code__" new s) r fun _ s => r = (.ok func, s)
    (W.callable func s = false → r = (.error (.typeError "types.coroutine() expects a callable"), s)) ∧
    (W.callable func s = true → Then (W.getattr func "__class__" s) r fun c s =>
      (c ≠ W.glob "FunctionType" → WrapIs W func r s) ∧
      (c = W.glob "FunctionType" → AttrThen W func "__code__" s r fun co s =>
        Then (W.getattr (co.getD W.none) "__class__" s) r fun c s =>
          (c ≠ W.glob "CodeType" → WrapIs W func r s) ∧
          (c = W.glob "CodeType" → Then (W.getattr func "__code__" s) r fun co s =>
            Then (W.getattr co "co_flags" s) r fun flags s =>
              (Then (W.binop "&" flags (W.int 0x180) s) r fun x s => Then (W.truth x s) r fun t s =>
                (t = true → r = (.ok func, s)) ∧
                (t = false → Then (W.binop "&" flags (W.int 0x20) s) r fun x s => Then (W.truth x s) r fun t s =>
                  (t = true → mark s) ∧ (t = false → WrapIs W func r s))) ∧
              (∀ n : Nat, flags = W.int n →
                (n &&& 0x180 ≠ 0 → r = (.ok func, s)) ∧
                (n &&& 0x180 = 0 → n &&& 0x20 ≠ 0 → mark s) ∧
                (n &&& 0x180 = 0 → n &&& 0x20 = 0 → WrapIs W func r s)))))

/-- A call `wrapped(*args, **kwargs)` of the function that `coroutine(func)` made. `func(*args, **kwargs)` is called once,
with those arguments; its exception is the outcome. With `coro` its result:

* `coro.__class__` is `CoroutineType`: the result is `coro`.
* a second read of `coro.__class__` gives `GeneratorType`, and `coro.gi_code.co_flags & 0x100` is true: `coro`.
* otherwise `isinstance(coro, Generator)`, and only when that is true `isinstance(coro, Coroutine)`, of
  `_collections_abc`: a generator that is no coroutine gives `_GeneratorWrapper(coro)`, whose `__init__` can raise; all
  else gives `coro`, the same object.
* The first exception of any of these is the outcome. -/
def WrappedCallIs (f : {σ : Type} → TWorld σ → Ref → List Ref → List (String × Ref) → EM σ CoOut) : Prop :=
  ∀ (σ : Type) (W : TWorld σ) (func : Ref) (args : List Ref) (kw : List (String × Ref)) (s : σ),
    let r := f W func args kw s
    Then (W.call func args kw s) r fun coro s =>
      let same (s : σ) : Prop := r = (.ok (.obj coro), s)
      let classify (s : σ) : Prop :=
        Then (W.isAbc coro .generator s) r fun g s =>
          (g = false → same s) ∧
          (g = true → Then (W.isAbc coro .coroutine s) r fun c s =>
            (c = true → same s) ∧
            (c = false → Then (wrapperInit W coro s) r fun w s => r = (.ok (.wrapper w), s)))
      Then (W.getattr coro "__class__" s) r fun c s =>
        (c = W.glob "CoroutineType" → same s) ∧
        (c ≠ W.glob "CoroutineType" → Then (W.getattr coro "__class__" s) r fun c s =>
          (c ≠ W.glob "GeneratorType" → classify s) ∧
          (c = W.glob "GeneratorType" → Then (W.getattr coro "gi_code" s) r fun code s =>
            Then (W.getattr code "co_flags" s) r fun flags s => Then (W.binop "&" flags (W.int 0x100) s) r fun x s =>
            Then (W.truth x s) r fun t s => (t = true → same s) ∧ (t = false → classify s)))

def CoroutineBody : Prop := CoroutineIs (fun {_} W f => coroutine W f) ∧ WrappedCallIs (fun {_} W f a k => wrappedCall W f a k)

theorem coroutineBody_proven : CoroutineBody := by
  constructor
  · intro σ W func s
    dsimp only
    generalize hR : coroutine W func s = R
    replace hR := hR.symm
    simp only [coroutine] at hR
    rw [bind_run] at hR
    simp only [EWorld.isCallable] at hR
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hR; exact hR
    rw [h] at hR
    replace hR : R = _ := hR.trans (congrFun (ite_eq_right (by decide)) s)
    step
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_right h] at hR; exact hR
    rw [ite_eq_left h] at hR
    refine attr_getattrD hR ?_
    intro co s hR
    step
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_right h] at hR; exact hR
    rw [ite_eq_left h] at hR
    step
    refine then_run hR ?_
    intro flags s _ hR
    have mark : ∀ s, R = (W.getattr func "__code__" >>= fun co => W.getattr co "replace" >>= fun rep =>
        W.getattr co "co_flags" >>= fun flags => W.binop "|" flags (W.int 0x100) >>= fun flags =>
        W.call rep [] [("co_flags", flags)] >>= fun new => W.setattr func "__code__" new >>= fun _ => pure func) s →
        Then (W.getattr func "__code__" s) R fun co s => Then (W.getattr co "replace" s) R fun rep s =>
        Then (W.getattr co "co_flags" s) R fun flags s => Then (W.binop "|" flags (W.int 0x100) s) R fun flags s =>
        Then (W.call rep [] [("co_flags", flags)] s) R fun new s =>
        Then (W.setattr func "__code__" new s) R fun _ s => R = (.ok func, s) := by
      intro s hR
      step; step; step; step; step; step
      exact hR
    constructor
    · step; step
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
      · exact hR
      · replace hR : R = _ := hR.trans (congrFun (ite_eq_right (by decide)) s)
        step; step
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
        · exact mark s hR
        · exact hR
    · rintro n rfl
      have e : ∀ k : Nat, W.binop "&" (W.int n) (W.int k) s = (.ok (W.int (n &&& k : Nat)), s) := fun k => W.and_int n k s
      have e1 := e 0x180
      have e2 := e 0x20
      rw [bind_run] at hR
      erw [e1] at hR
      dsimp only at hR
      rw [bind_run, W.truth_int] at hR
      dsimp only at hR
      refine ⟨fun h => ?_, fun h h2 => ?_, fun h h2 => ?_⟩
      · rw [decide_eq_true h] at hR; exact hR
      all_goals
        rw [decide_eq_false (by simpa using h)] at hR
        replace hR : R = _ := hR.trans (congrFun (ite_eq_right (by decide)) s)
        rw [bind_run] at hR
        erw [e2] at hR
        dsimp only at hR
        rw [bind_run, W.truth_int] at hR
        dsimp only at hR
      · rw [decide_eq_true h2] at hR; exact mark s hR
      · rw [decide_eq_false (by simpa using h2)] at hR; exact hR
  · intro σ W func args kw s
    dsimp only
    generalize hR : wrappedCall W func args kw s = R
    replace hR := hR.symm
    simp only [wrappedCall] at hR
    refine then_run hR ?_
    intro coro s _ hR
    have classify : ∀ s, R = (W.isAbc coro .generator >>= fun g => if g = true then (W.isAbc coro .coroutine >>= fun c =>
          if c = true then pure (CoOut.obj coro) else wrapperInit W coro >>= fun w => pure (CoOut.wrapper w))
          else pure (CoOut.obj coro)) s →
        Then (W.isAbc coro .generator s) R fun g s =>
          (g = false → R = (.ok (.obj coro), s)) ∧
          (g = true → Then (W.isAbc coro .coroutine s) R fun c s =>
            (c = true → R = (.ok (.obj coro), s)) ∧
            (c = false → Then (wrapperInit W coro s) R fun w s => R = (.ok (.wrapper w), s))) := by
      intro s hR
      step
      refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
      · exact hR
      · replace hR : R = _ := hR.trans (congrFun (ite_eq_left rfl) s)
        step
        refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
        · exact hR
        · replace hR : R = _ := hR.trans (congrFun (ite_eq_right (by decide)) s)
          step
          exact hR
    generalize hC : (W.isAbc coro .generator >>= fun g => if g = true then (W.isAbc coro .coroutine >>= fun c =>
          if c = true then pure (CoOut.obj coro) else wrapperInit W coro >>= fun w => pure (CoOut.wrapper w))
          else pure (CoOut.obj coro)) = C at hR classify
    have hR : R = (W.getattr coro "__class__" >>= fun c => if c = W.glob "CoroutineType" then pure (.obj coro) else
        W.getattr coro "__class__" >>= fun c => if c = W.glob "GeneratorType" then
          (W.getattr coro "gi_code" >>= fun code => W.getattr code "co_flags" >>= fun flags =>
            W.binop "&" flags (W.int 0x100) >>= fun x => W.truth x >>= fun t => if t = true then pure (.obj coro) else C)
          else C) s := by
      rw [hR]
      simp only [awaitableE, bind_run]
      rcases W.getattr coro "__class__" s with ⟨_ | c, s⟩
      · rfl
      dsimp only
      by_cases h : c = W.glob "CoroutineType"
      · simp only [h, ite_true, pure_run]
      simp only [h, ite_false, bind_run]
      rcases W.getattr coro "__class__" s with ⟨_ | c, s⟩
      · rfl
      dsimp only
      by_cases h : c = W.glob "GeneratorType"
      · simp only [h, ite_true, bind_run]
        rcases W.getattr coro "gi_code" s with ⟨_ | code, s⟩
        · rfl
        dsimp only
        rcases W.getattr code "co_flags" s with ⟨_ | fl, s⟩
        · rfl
        dsimp only
        rcases W.binop "&" fl (W.int 0x100) s with ⟨_ | x, s⟩
        · rfl
        dsimp only
      · simp only [h, ite_false, pure_run, Bool.false_eq_true]
    step
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_left h] at hR; exact hR
    rw [ite_eq_right h] at hR
    step
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [ite_eq_right h] at hR; exact classify s hR
    rw [ite_eq_left h] at hR
    step; step; step; step
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h
    · exact hR
    · exact classify s (hR.trans (congrFun (ite_eq_right (by decide)) s))

theorem coroutine_unique {f : {σ : Type} → TWorld σ → Ref → EM σ Ref} (hf : CoroutineIs f) (W : TWorld σ) (g : Ref)
    (s : σ) : f W g s = coroutine W g s := by
  have h := hf σ W g s
  have h' := coroutineBody_proven.1 σ W g s
  dsimp only at h h'
  generalize f W g s = R at h ⊢
  generalize coroutine W g s = R' at h' ⊢
  cases hc : W.callable g s
  · exact (h.1 hc).trans (h'.1 hc).symm
  replace h := h.2 hc
  replace h' := h'.2 hc
  det
  by_cases hf : a = W.glob "FunctionType"
  case neg => exact (h.1 hf).trans (h'.1 hf).symm
  refine attr_det (h.2 hf) (h'.2 hf) ?_
  intro co s h h'
  det
  by_cases hf : a = W.glob "CodeType"
  case neg => exact (h.1 hf).trans (h'.1 hf).symm
  replace h := h.2 hf
  replace h' := h'.2 hf
  det; det
  replace h := h.1
  replace h' := h'.1
  det; det
  cases a
  case true => exact (h.1 rfl).trans (h'.1 rfl).symm
  replace h := h.2 rfl
  replace h' := h'.2 rfl
  det; det
  cases a
  case false => exact (h.2 rfl).trans (h'.2 rfl).symm
  replace h := h.1 rfl
  replace h' := h'.1 rfl
  det; det; det; det; det; det
  exact h.trans h'.symm

theorem wrappedCall_unique {f : {σ : Type} → TWorld σ → Ref → List Ref → List (String × Ref) → EM σ CoOut}
    (hf : WrappedCallIs f) (W : TWorld σ) (g : Ref) (args : List Ref) (kw : List (String × Ref)) (s : σ) :
    f W g args kw s = wrappedCall W g args kw s := by
  have h := hf σ W g args kw s
  have h' := coroutineBody_proven.2 σ W g args kw s
  dsimp only at h h'
  generalize f W g args kw s = R at h ⊢
  generalize wrappedCall W g args kw s = R' at h' ⊢
  refine then_det h h' ?_
  intro coro s _ h h'
  have classify : ∀ {s : σ},
      (Then (W.isAbc coro .generator s) R fun g s => (g = false → R = (.ok (.obj coro), s)) ∧
        (g = true → Then (W.isAbc coro .coroutine s) R fun c s => (c = true → R = (.ok (.obj coro), s)) ∧
          (c = false → Then (wrapperInit W coro s) R fun w s => R = (.ok (.wrapper w), s)))) →
      (Then (W.isAbc coro .generator s) R' fun g s => (g = false → R' = (.ok (.obj coro), s)) ∧
        (g = true → Then (W.isAbc coro .coroutine s) R' fun c s => (c = true → R' = (.ok (.obj coro), s)) ∧
          (c = false → Then (wrapperInit W coro s) R' fun w s => R' = (.ok (.wrapper w), s)))) → R = R' := by
    intro s h h'
    det
    cases a
    · exact (h.1 rfl).trans (h'.1 rfl).symm
    replace h := h.2 rfl
    replace h' := h'.2 rfl
    det
    cases a
    · exact then_det (h.2 rfl) (h'.2 rfl) fun _ _ _ h h' => h.trans h'.symm
    · exact (h.1 rfl).trans (h'.1 rfl).symm
  det
  by_cases hc : a = W.glob "CoroutineType"
  · exact (h.1 hc).trans (h'.1 hc).symm
  replace h := h.2 hc
  replace h' := h'.2 hc
  det
  by_cases hc : a = W.glob "GeneratorType"
  case neg => exact classify (h.1 hc) (h'.1 hc)
  replace h := h.2 hc
  replace h' := h'.2 hc
  det; det; det; det
  cases a
  · exact classify (h.2 rfl) (h'.2 rfl)
  · exact (h.1 rfl).trans (h'.1 rfl).symm

end

end PyLean.CoreLibs.Misc.Types.Eff
