import PyLean.TypeObj.MethObj

/-!
What the functions of `TypeObj/MethObj.lean` do, exactly, for every pair of objects and every state. A specification is a predicate
on a function `F`; `x_unique` says that the mirror is the only function that satisfies it. `MethObjWrong.lean` refutes wrong ones.
-/

namespace PyLean.TypeObj.MethObj

open PyLean PyLean.TypeObj PyLean.TypeObj.ObjProto PyLean.TypeObj.DescrObj

section
variable {σ α : Type}

/-! ## `meth_richcompare`, `method_richcompare` -/

abbrev CompareFn := ∀ (σ α : Type) [DecidableEq α], MWorld σ α → σ → Ref α → Ref α → CmpOp → Res σ α (Ref α)

/-- `==` and `!=` of `a` and `b` have the outcome `eq` and its opposite, in the state `s1`. -/
def Answers (F : CompareFn) (σ α : Type) [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α) (s1 : σ) (eq : Bool) : Prop :=
  F σ α w s a b .eq = (s1, .ok (.bool eq)) ∧ F σ α w s a b .ne = (s1, .ok (.bool !eq))

/-- An ordering, or a side that is no built-in method, gives `NotImplemented`. Else `==` is `True` exactly when both have the same
`__self__`, by identity (or none), and the same C function, and `!=` is the opposite. No Python code runs. -/
def MethCompareSpec (F : CompareFn) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α),
    (∀ op, op ≠ .eq → op ≠ .ne → F σ α w s a b op = (s, .ok .notImpl)) ∧
    (∀ op, isCFunction w s a = false ∨ isCFunction w s b = false → F σ α w s a b op = (s, .ok .notImpl)) ∧
    (isCFunction w s a = true → isCFunction w s b = true →
      ((w.cfun a).self = (w.cfun b).self → (w.cfun a).ml.fn = (w.cfun b).ml.fn → Answers F σ α w s a b s true) ∧
      ((w.cfun a).self ≠ (w.cfun b).self → Answers F σ α w s a b s false) ∧
      ((w.cfun a).ml.fn ≠ (w.cfun b).ml.fn → Answers F σ α w s a b s false))

/-- An ordering, or a side whose type is not `method`, gives `NotImplemented`. Else `__func__ == __func__` is asked once, as
`PyObject_RichCompareBool` does (the same object is equal without `__eq__`): its exception is the outcome of `==` and of `!=`; when it
is false the methods are unequal, and when it is true they are equal exactly when `__self__` is the same object. -/
def MethodCompareSpec (F : CompareFn) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α),
    (∀ op, op ≠ .eq → op ≠ .ne → F σ α w s a b op = (s, .ok .notImpl)) ∧
    (∀ op, w.typeOf s a ≠ w.methodT ∨ w.typeOf s b ≠ w.methodT → F σ α w s a b op = (s, .ok .notImpl)) ∧
    (w.typeOf s a = w.methodT → w.typeOf s b = w.methodT →
      ∀ s1 r, pyObjectRichCompareBool w.toWorld s .none (some (w.meth a).func) (some (w.meth b).func) .eq = (s1, r) →
        (∀ x, r = .error x → F σ α w s a b .eq = (s1, .error x) ∧ F σ α w s a b .ne = (s1, .error x)) ∧
        (r = .ok false → Answers F σ α w s a b s1 false) ∧
        (r = .ok true → (w.meth a).self = (w.meth b).self → Answers F σ α w s a b s1 true) ∧
        (r = .ok true → (w.meth a).self ≠ (w.meth b).self → Answers F σ α w s a b s1 false))

def MethCompareAny : Prop := MethCompareSpec @methRichcompare

/-- And two methods of the same function and the same object are equal without any call. -/
def MethodCompareAny : Prop := MethodCompareSpec @methodRichcompareC ∧
  ∀ (σ α : Type) [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α), w.typeOf s a = w.methodT → w.typeOf s b = w.methodT →
    w.meth a = w.meth b → Answers @methodRichcompareC σ α w s a b s true

theorem methCompareAny_proven : MethCompareAny := by
  intro σ α _ w s a b
  refine ⟨fun op h1 h2 => by simp [methRichcompare, h1, h2], fun op h => ?_, fun ha hb => ⟨fun h1 h2 => ?_, fun h => ?_, fun h => ?_⟩⟩
  · rcases h with h | h <;> simp [methRichcompare, h]
  · constructor <;> simp [methRichcompare, ha, hb, h1, h2]
  · constructor <;> simp [methRichcompare, ha, hb, h]
  · constructor <;> simp [methRichcompare, ha, hb, h]

theorem methodCompare_spec : MethodCompareSpec @methodRichcompareC := by
  intro σ α _ w s a b
  refine ⟨fun op h1 h2 => by simp [methodRichcompareC, h1, h2], fun op h => ?_, fun ha hb s1 r hr => ⟨fun x h => ?_, fun h => ?_,
    fun h h1 => ?_, fun h h1 => ?_⟩⟩
  · rcases h with h | h <;> simp [methodRichcompareC, h]
  · subst h; constructor <;> simp [methodRichcompareC, ha, hb, hr]
  · subst h; constructor <;> simp [methodRichcompareC, ha, hb, hr]
  · subst h; constructor <;> simp [methodRichcompareC, ha, hb, hr, h1]
  · subst h; constructor <;> simp [methodRichcompareC, ha, hb, hr, h1]

theorem methodCompareAny_proven : MethodCompareAny := by
  refine ⟨methodCompare_spec, fun σ α _ w s a b ha hb h => ?_⟩
  exact ((methodCompare_spec σ α w s a b).2.2 ha hb s (.ok true) (by simp [pyObjectRichCompareBool, h])).2.2.1 rfl (by rw [h])

theorem answers_det {F G : CompareFn} {σ α : Type} [DecidableEq α] {w : MWorld σ α} {s s1 : σ} {a b : Ref α} {eq : Bool}
    (p : Answers F σ α w s a b s1 eq) (q : Answers G σ α w s a b s1 eq) (op : CmpOp) (h : op = .eq ∨ op = .ne) :
    F σ α w s a b op = G σ α w s a b op := by
  rcases h with rfl | rfl
  · exact p.1.trans q.1.symm
  · exact p.2.trans q.2.symm

theorem methCompare_unique {F : CompareFn} (hF : MethCompareSpec F) {σ α : Type} [DecidableEq α] (w : MWorld σ α) (s : σ)
    (a b : Ref α) (op : CmpOp) : F σ α w s a b op = methRichcompare w s a b op := by
  have p := hF σ α w s a b
  have q := methCompareAny_proven σ α w s a b
  by_cases hop : op = .eq ∨ op = .ne
  · cases ha : isCFunction w s a with
    | false => exact (p.2.1 op (.inl ha)).trans (q.2.1 op (.inl ha)).symm
    | true =>
      cases hb : isCFunction w s b with
      | false => exact (p.2.1 op (.inr hb)).trans (q.2.1 op (.inr hb)).symm
      | true =>
        have p := p.2.2 ha hb
        have q := q.2.2 ha hb
        by_cases h1 : (w.cfun a).self = (w.cfun b).self
        · by_cases h2 : (w.cfun a).ml.fn = (w.cfun b).ml.fn
          · exact answers_det (G := @methRichcompare) (p.1 h1 h2) (q.1 h1 h2) op hop
          · exact answers_det (G := @methRichcompare) (p.2.2 h2) (q.2.2 h2) op hop
        · exact answers_det (G := @methRichcompare) (p.2.1 h1) (q.2.1 h1) op hop
  · have h1 : op ≠ .eq := fun h => hop (.inl h)
    have h2 : op ≠ .ne := fun h => hop (.inr h)
    exact (p.1 op h1 h2).trans (q.1 op h1 h2).symm

theorem methodCompare_unique {F : CompareFn} (hF : MethodCompareSpec F) {σ α : Type} [DecidableEq α] (w : MWorld σ α) (s : σ)
    (a b : Ref α) (op : CmpOp) : F σ α w s a b op = methodRichcompareC w s a b op := by
  have p := hF σ α w s a b
  have q := methodCompare_spec σ α w s a b
  by_cases hop : op = .eq ∨ op = .ne
  · by_cases ha : w.typeOf s a = w.methodT
    · by_cases hb : w.typeOf s b = w.methodT
      · rcases hr : pyObjectRichCompareBool w.toWorld s .none (some (w.meth a).func) (some (w.meth b).func) .eq with ⟨s1, r⟩
        have p := p.2.2 ha hb s1 r hr
        have q := q.2.2 ha hb s1 r hr
        rcases r with x | b
        · rcases hop with rfl | rfl
          · exact (p.1 x rfl).1.trans (q.1 x rfl).1.symm
          · exact (p.1 x rfl).2.trans (q.1 x rfl).2.symm
        · cases b with
          | false => exact answers_det (G := @methodRichcompareC) (p.2.1 rfl) (q.2.1 rfl) op hop
          | true =>
            by_cases h : (w.meth a).self = (w.meth b).self
            · exact answers_det (G := @methodRichcompareC) (p.2.2.1 rfl h) (q.2.2.1 rfl h) op hop
            · exact answers_det (G := @methodRichcompareC) (p.2.2.2 rfl h) (q.2.2.2 rfl h) op hop
      · exact (p.2.1 op (.inr hb)).trans (q.2.1 op (.inr hb)).symm
    · exact (p.2.1 op (.inl ha)).trans (q.2.1 op (.inl ha)).symm
  · have h1 : op ≠ .eq := fun h => hop (.inl h)
    have h2 : op ≠ .ne := fun h => hop (.inr h)
    exact (p.1 op h1 h2).trans (q.1 op h1 h2).symm

/-! ## `meth_hash`, `method_hash` -/

abbrev HashFn := ∀ (σ α : Type), MWorld σ α → σ → Ref α → Res σ α Int

/-- `r` is the hash made from `h`: `h` itself, or -2 for the -1 that means an exception. -/
def HashOf (h : Int) (s : σ) (r : Res σ α Int) : Prop := (h = -1 → r = (s, .ok (-2))) ∧ (h ≠ -1 → r = (s, .ok h))

/-- The hash is the xor of `Py_HashPointer` of `__self__` (0 when it is `NULL`) and of the address of the C function, with -1 turned
into -2. Nothing is called and nothing raised. -/
def MethHashSpec (F : HashFn) : Prop :=
  ∀ (σ α : Type) (w : MWorld σ α) (s : σ) (a : Ref α),
    HashOf (hashPointer (addrOf w (w.cfun a).self) ^^^ hashPointer (w.cfun a).ml.fn).toInt s (F σ α w s a)

/-- `hash(__func__)` is asked once, and its exception passed on; else the hash is the xor of `Py_HashPointer` of `__self__`, whose
own `__hash__` is not called, and of that value, with -1 turned into -2. -/
def MethodHashSpec (F : HashFn) : Prop :=
  ∀ (σ α : Type) (w : MWorld σ α) (s s1 : σ) (a : Ref α),
    (∀ x, w.pyHash s (w.meth a).func = (s1, .error x) → F σ α w s a = (s1, .error x)) ∧
    (∀ y, w.pyHash s (w.meth a).func = (s1, .ok y) →
      HashOf (hashPointer (w.addr (w.meth a).self) ^^^ BitVec.ofInt 64 y).toInt s1 (F σ α w s a))

/-- And equal built-in methods hash equal. -/
def MethHashAny : Prop := MethHashSpec @methHash ∧
  ∀ (σ α : Type) [DecidableEq α] (w : MWorld σ α) (s : σ) (a b : Ref α),
    methRichcompare w s a b .eq = (s, .ok (.bool true)) → methHash w s a = methHash w s b

/-- And equal bound methods hash equal wherever their functions, which are equal, do. -/
def MethodHashAny : Prop := MethodHashSpec @methodHashC ∧
  ∀ (σ α : Type) [DecidableEq α] (w : MWorld σ α) (s s1 s2 : σ) (a b : Ref α),
    methodRichcompareC w s a b .eq = (s1, .ok (.bool true)) → w.pyHash s2 (w.meth a).func = w.pyHash s2 (w.meth b).func →
    methodHashC w s2 a = methodHashC w s2 b

theorem toInt_neg_one (x : BitVec 64) : x.toInt = -1 ↔ x = -1 := by
  constructor
  · intro e; exact BitVec.eq_of_toInt_eq (by rw [e]; decide)
  · rintro rfl; decide

theorem hashOf_run (x : BitVec 64) (s : σ) :
    HashOf x.toInt s ((s, .ok (if x = -1 then -2 else x).toInt) : Res σ α Int) := by
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [toInt_neg_one] at e
    have e2 : (-2 : BitVec 64).toInt = -2 := by decide
    simp only [e, ite_true, e2]
  · rw [Ne, toInt_neg_one] at e
    simp only [e, ite_false]

theorem hashOf_det {h : Int} {s : σ} {r r' : Res σ α Int} (p : HashOf h s r) (q : HashOf h s r') : r = r' := by
  by_cases e : h = -1
  · exact (p.1 e).trans (q.1 e).symm
  · exact (p.2 e).trans (q.2 e).symm

theorem methHash_spec : MethHashSpec @methHash := fun _ _ _ s _ => hashOf_run _ s

theorem methodHash_spec : MethodHashSpec @methodHashC := by
  intro σ α w s s1 a
  refine ⟨fun x h => by simp only [methodHashC, h], fun y h => ?_⟩
  simp only [methodHashC, h]
  exact hashOf_run _ s1

theorem methHashAny_proven : MethHashAny := by
  refine ⟨methHash_spec, fun σ α _ w s a b h => ?_⟩
  have p := methCompareAny_proven σ α w s a b
  cases ha : isCFunction w s a with
  | false => rw [p.2.1 .eq (.inl ha)] at h; simp at h
  | true =>
    cases hb : isCFunction w s b with
    | false => rw [p.2.1 .eq (.inr hb)] at h; simp at h
    | true =>
      have p := p.2.2 ha hb
      by_cases h1 : (w.cfun a).self = (w.cfun b).self
      · by_cases h2 : (w.cfun a).ml.fn = (w.cfun b).ml.fn
        · simp only [methHash, h1, h2]
        · rw [(p.2.2 h2).1] at h; simp at h
      · rw [(p.2.1 h1).1] at h; simp at h

theorem methodHashAny_proven : MethodHashAny := by
  refine ⟨methodHash_spec, fun σ α _ w s s1 s2 a b h hh => ?_⟩
  have p := methodCompare_spec σ α w s a b
  by_cases ha : w.typeOf s a = w.methodT
  · by_cases hb : w.typeOf s b = w.methodT
    · rcases hr : pyObjectRichCompareBool w.toWorld s .none (some (w.meth a).func) (some (w.meth b).func) .eq with ⟨s3, r⟩
      have p := p.2.2 ha hb s3 r hr
      rcases r with x | e
      · rw [(p.1 x rfl).1] at h; simp at h
      · cases e with
        | false => rw [(p.2.1 rfl).1] at h; simp at h
        | true =>
          by_cases h1 : (w.meth a).self = (w.meth b).self
          · simp only [methodHashC, h1, hh]
          · rw [(p.2.2.2 rfl h1).1] at h; simp at h
    · rw [p.2.1 .eq (.inr hb)] at h; simp at h
  · rw [p.2.1 .eq (.inl ha)] at h; simp at h

theorem methHash_unique {F : HashFn} (hF : MethHashSpec F) {σ α : Type} (w : MWorld σ α) (s : σ) (a : Ref α) :
    F σ α w s a = methHash w s a := hashOf_det (hF σ α w s a) (methHash_spec σ α w s a)

theorem methodHash_unique {F : HashFn} (hF : MethodHashSpec F) {σ α : Type} (w : MWorld σ α) (s : σ) (a : Ref α) :
    F σ α w s a = methodHashC w s a := by
  rcases h : w.pyHash s (w.meth a).func with ⟨s1, x | y⟩
  · exact ((hF σ α w s s1 a).1 x h).trans ((methodHash_spec σ α w s s1 a).1 x h).symm
  · exact hashOf_det ((hF σ α w s s1 a).2 y h) ((methodHash_spec σ α w s s1 a).2 y h)

/-! ## `meth_reduce` -/

abbrev ReduceFn := ∀ (σ α : Type), MWorld σ α → σ → Ref α → Res σ α (Reduced α)

/-- Without `__self__`, or when that is a module, it is the name, and nothing is looked up. Else `getattr` is looked up once in the
builtins of the frame: an exception of the lookup is passed on, a missing one is `AttributeError('getattr')`, and otherwise the
result is `(f, (__self__, name))` with `f` whatever is bound there. -/
def MethReduceSpec (F : ReduceFn) : Prop :=
  ∀ (σ α : Type) (w : MWorld σ α) (s : σ) (a : Ref α),
    ((w.cfun a).self = .none → F σ α w s a = (s, .ok (.name (w.cfun a).ml.name))) ∧
    ∀ o, (w.cfun a).self = some o →
      (w.isModule s o = true → F σ α w s a = (s, .ok (.name (w.cfun a).ml.name))) ∧
      (w.isModule s o = false →
        (∀ s1 x, w.lookupGetattr s = (s1, .error x) → F σ α w s a = (s1, .error x)) ∧
        (∀ s1, w.lookupGetattr s = (s1, .ok .none) →
          F σ α w s a = (s1, .error { cls := "AttributeError", msg := "getattr", attrErr := true })) ∧
        (∀ s1 f, w.lookupGetattr s = (s1, .ok (some f)) → F σ α w s a = (s1, .ok (.call f o (w.cfun a).ml.name))))

def MethReduceAny : Prop := MethReduceSpec @methReduceC

theorem methReduceAny_proven : MethReduceAny := by
  intro σ α w s a
  refine ⟨fun h => by simp [methReduceC, h], fun o h => ⟨fun h1 => by simp [methReduceC, h, h1], fun h1 => ⟨fun s1 x h2 => ?_,
    fun s1 h2 => ?_, fun s1 f h2 => ?_⟩⟩⟩ <;> simp [methReduceC, h, h1, getBuiltinGetattr, h2, DescrObj.attrErr]

theorem methReduce_unique {F : ReduceFn} (hF : MethReduceSpec F) {σ α : Type} (w : MWorld σ α) (s : σ) (a : Ref α) :
    F σ α w s a = methReduceC w s a := by
  have p := hF σ α w s a
  have q := methReduceAny_proven σ α w s a
  cases h : (w.cfun a).self with
  | none => exact (p.1 h).trans (q.1 h).symm
  | some o =>
    have p := p.2 o h
    have q := q.2 o h
    cases h1 : w.isModule s o with
    | true => exact (p.1 h1).trans (q.1 h1).symm
    | false =>
      have p := p.2 h1
      have q := q.2 h1
      rcases h2 : w.lookupGetattr s with ⟨s1, x | _ | f⟩
      · exact (p.1 _ _ h2).trans (q.1 _ _ h2).symm
      · exact (p.2.1 _ h2).trans (q.2.1 _ h2).symm
      · exact (p.2.2 _ _ h2).trans (q.2.2 _ _ h2).symm

/-! ## `cfunction_enter_call` -/

abbrev EnterFn := ∀ (σ α : Type), MWorld σ α → σ → Ref α → Res σ α Nat

/-- With room on the C stack it gives the C function of the object, `ml_meth`, for its caller to run, and changes nothing. Else there
is none to run, and the exception is `RecursionError('Stack overflow (used N kB) while calling a Python object')`. -/
def EnterCallSpec (F : EnterFn) : Prop :=
  ∀ (σ α : Type) (w : MWorld σ α) (s : σ) (f : Ref α),
    (w.stack s = .none → F σ α w s f = (s, .ok (w.cfun f).ml.fn)) ∧
    (∀ kb, w.stack s = some kb → F σ α w s f = (s, .error
      { cls := "RecursionError", msg := "Stack overflow (used " ++ toString kb ++ " kB) while calling a Python object" }))

def EnterCallAny : Prop := EnterCallSpec @cfunctionEnterCall

theorem enterCallAny_proven : EnterCallAny := by
  intro σ α w s f
  refine ⟨fun h => by simp only [cfunctionEnterCall, h], fun kb h => ?_⟩
  simp only [cfunctionEnterCall, h, stackErr]
  congr 3
  show "Stack overflow (used " ++ toString kb ++ " kB)" ++ " while calling a Python object" = _
  rw [String.append_assoc]
  rfl

theorem enterCall_unique {F : EnterFn} (hF : EnterCallSpec F) {σ α : Type} (w : MWorld σ α) (s : σ) (f : Ref α) :
    F σ α w s f = cfunctionEnterCall w s f := by
  cases h : w.stack s with
  | none => exact ((hF σ α w s f).1 h).trans ((enterCallAny_proven σ α w s f).1 h).symm
  | some kb => exact ((hF σ α w s f).2 kb h).trans ((enterCallAny_proven σ α w s f).2 kb h).symm

/-! ## `meth_dealloc`, `method_dealloc` -/

abbrev DeallocFn := ∀ (σ α : Type), MWorld σ α → (Ref α → σ → σ) → Ref α → List (WRef σ α) → σ → σ × List (Exn α)

/-- One weak reference: a callback runs with the reference already dead, on the state the one before left; its exception is kept
and stops nothing. -/
def callback (acc : σ × List (Exn α)) : WRef σ α → σ × List (Exn α)
  | .basic => acc
  | .cb f => ((f false acc.1).1, acc.2 ++ (f false acc.1).2.toList)

/-- First the callbacks of all weak references, in their order; then the objects of `released` are let go, in this order. The
exceptions of the callbacks go to `sys.unraisablehook`, in order. -/
def DeallocSpec (released : ∀ {σ α : Type}, MWorld σ α → Ref α → List (Ref α)) (F : DeallocFn) : Prop :=
  ∀ (σ α : Type) (w : MWorld σ α) (drop : Ref α → σ → σ) (self : Ref α) (l : List (WRef σ α)) (s : σ),
    let after := l.foldl callback (s, [])
    F σ α w drop self l s = ((released w self).foldl (fun s o => drop o s) after.1, after.2)

/-- The defining class, for a `METH_METHOD` function only, then `__self__`, then `__module__`, each when there is one. -/
def methReleased (w : MWorld σ α) (self : Ref α) : List (Ref α) :=
  (if (w.cfun self).ml.flags &&& 0x200 ≠ 0 then (w.cfun self).cls.toList else []) ++ (w.cfun self).self.toList ++
    (w.cfun self).module.toList

/-- `__func__`, then `__self__`. -/
def methodReleased (w : MWorld σ α) (self : Ref α) : List (Ref α) := [(w.meth self).func, (w.meth self).self]

def MethDeallocAny : Prop := DeallocSpec methReleased @methDealloc
def MethodDeallocAny : Prop := DeallocSpec methodReleased @methodDealloc

theorem clear_fold : ∀ (l : List (WRef σ α)) (s : σ) (xs : List (Exn α)),
    l.foldl callback (s, xs) = ((clearWeakRefs l s).1, xs ++ (clearWeakRefs l s).2)
  | [], s, xs => by simp [clearWeakRefs]
  | .basic :: l, s, xs => clear_fold l s xs
  | .cb f :: l, s, xs => by
    simp only [List.foldl_cons, callback, clearWeakRefs]
    rw [clear_fold l]
    simp

theorem ftClear_fold (l : List (WRef σ α)) (s : σ) : ftClearWeakrefs l s = l.foldl callback (s, []) := by
  rw [clear_fold l s []]
  cases l <;> simp [ftClearWeakrefs, clearWeakRefs]

theorem xdecref_fold (drop : Ref α → σ → σ) (o : Option (Ref α)) (s : σ) :
    xdecref drop o s = o.toList.foldl (fun s o => drop o s) s := by
  cases o <;> rfl

theorem getClass_toList (m : CFun α) : (getClass m).toList = if m.ml.flags &&& 0x200 ≠ 0 then m.cls.toList else [] := by
  show (if m.ml.flags &&& 0x200 ≠ 0 then m.cls else .none).toList = _
  split <;> rfl

theorem methDeallocAny_proven : MethDeallocAny := by
  intro σ α w drop self l s
  simp only [methDealloc, ftClear_fold, xdecref_fold, methReleased, getClass_toList, List.foldl_append]

theorem methodDeallocAny_proven : MethodDeallocAny := by
  intro σ α w drop self l s
  simp only [methodDealloc, ftClear_fold, xdecref_fold, methodReleased]
  rfl

end

end PyLean.TypeObj.MethObj
