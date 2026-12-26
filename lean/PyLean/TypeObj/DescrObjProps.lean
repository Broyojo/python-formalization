import PyLean.TypeObj.DescrObj

/-!
Specifications of the bodies in `TypeObj/DescrObj.lean`, as predicates on candidate functions.
Each fixes its function completely (`..._unique`); `TypeObj/DescrObjWrong.lean` refutes them for
wrong functions.
-/

namespace PyLean.TypeObj.DescrObj

open PyLean PyLean.TypeObj PyLean.TypeObj.ObjProto

variable {σ α : Type}

/-- `obj` is an instance of `t`: its real type is `t` or a subtype. -/
def Instance (w : DWorld σ α) (s : σ) (obj t : Ref α) : Prop :=
  w.typeOf s obj = t ∨ w.isSubtype s (w.typeOf s obj) t = true

/-- The name an error message shows for the descriptor `d`: its `d_name`, or `?` when that is
`NULL` or not a `str`. -/
def Shown (w : DWorld σ α) (d : Descr α) (t : String) : Prop :=
  (∃ n, d.name = some n ∧ w.isStr n = true ∧ t = w.strText n) ∨
  ((∀ n, d.name = some n → w.isStr n = false) ∧ t = "?")

theorem shown_descrNameV (w : DWorld σ α) (d : Descr α) : Shown w d (descrNameV w d) := by
  rcases h : d.name with _ | n
  · exact .inr ⟨by simp [h], by simp [descrNameV, descrName, h]⟩
  · cases hs : w.isStr n
    · exact .inr ⟨by simp [h, hs], by simp [descrNameV, descrName, h, hs]⟩
    · exact .inl ⟨n, h, hs, by simp [descrNameV, descrName, h, hs]⟩

theorem shown_eq {w : DWorld σ α} {d : Descr α} {t : String} (h : Shown w d t) :
    t = descrNameV w d := by
  rcases h with ⟨n, h, hs, rfl⟩ | ⟨h, rfl⟩
  · simp [descrNameV, descrName, h, hs]
  · rcases hn : d.name with _ | n
    · simp [descrNameV, descrName, hn]
    · simp [descrNameV, descrName, hn, h n hn]

theorem typeCheck_iff [DecidableEq α] (w : DWorld σ α) (s : σ) (obj t : Ref α) :
    typeCheck w s obj t = true ↔ Instance w s obj t := by
  simp [typeCheck, Instance]

/-! ## `descr_check` -/

abbrev CheckFn := ∀ (σ α : Type) [DecidableEq α], DWorld σ α → σ → Ref α → Ref α → Res σ α Unit

/-- `descr_check(descr, obj)`: an instance of `d_type` (by its real type, not `__class__`) is
accepted; anything else is the `TypeError` with the descriptor's name and the two type names, each
cut at 100 bytes. Either way nothing changes. -/
def DescrCheckSpec (F : CheckFn) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : DWorld σ α) (s : σ) (self obj : Ref α),
    (Instance w s obj (w.descr self).type → F σ α w s self obj = (s, .ok ())) ∧
    (¬ Instance w s obj (w.descr self).type → ∀ t, Shown w (w.descr self) t →
      F σ α w s self obj = (s, .error { cls := "TypeError", msg :=
        s!"descriptor '{t}' for '{trunc 100 (w.tpName s (w.descr self).type)}' objects doesn't apply to a '{trunc 100 (w.tpName s (w.typeOf s obj))}' object" }))

def DescrCheckAny : Prop := DescrCheckSpec @descrCheck

theorem descrCheckAny_proven : DescrCheckAny := by
  intro σ α _ w s self obj
  refine ⟨fun h => ?_, fun h t ht => ?_⟩
  · simp [descrCheck, (typeCheck_iff w s obj _).2 h]
  · have : typeCheck w s obj (w.descr self).type = false := by
      rw [← Bool.not_eq_true, typeCheck_iff]; exact h
    simp [descrCheck, this, shown_eq ht, ObjProto.typeErr]

theorem descrCheck_unique {F : CheckFn} (hF : DescrCheckSpec F) {σ α : Type} [DecidableEq α]
    (w : DWorld σ α) (s : σ) (self obj : Ref α) : F σ α w s self obj = descrCheck w s self obj := by
  by_cases h : Instance w s obj (w.descr self).type
  · rw [(hF σ α w s self obj).1 h, (descrCheckAny_proven σ α w s self obj).1 h]
  · rw [(hF σ α w s self obj).2 h _ (shown_descrNameV w _),
      (descrCheckAny_proven σ α w s self obj).2 h _ (shown_descrNameV w _)]

/-! ## `method_get`, `wrapperdescr_get` -/

abbrev GetFn := ∀ (σ α : Type) [DecidableEq α],
  DWorld σ α → σ → Ref α → Option (Ref α) → Option (Ref α) → Res σ α (Got α)

/-- The making of the new object `r`: the `MemoryError` when there is no memory for it. -/
def Makes (w : DWorld σ α) (s : σ) (r : Got α) (out : Res σ α (Got α)) : Prop :=
  (∀ x, w.oom s = some x → out = (s, .error x)) ∧ (w.oom s = .none → out = (s, .ok r))

theorem makes_unique {w : DWorld σ α} {s : σ} {r : Got α} {a b : Res σ α (Got α)}
    (ha : Makes w s r a) (hb : Makes w s r b) : a = b := by
  cases h : w.oom s with
  | none => rw [ha.2 h, hb.2 h]
  | some x => rw [ha.1 x h, hb.1 x h]

/-- `descr.__get__(obj, type)` of a method descriptor. With no object it is the descriptor. An
object `descr_check` refuses gives its error. Else, for a C function that does not take its
defining class, a new builtin method of this C function on this object, with no module and no
class, whatever `type` is; for one that does (`METH_METHOD`), a `type` that is given and is not a
type is the `TypeError` naming the type of `type` in full, and otherwise the new builtin method
also holds `d_type`, not `type`. A calling convention `PyCMethod_New` does not know, which
`PyDescr_NewMethod` (:927-970) refuses to make a descriptor of, is its `SystemError`. No Python
code runs. -/
def MethodGetSpec (F : GetFn) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : DWorld σ α) (s : σ) (self : Ref α) (type : Option (Ref α)),
    F σ α w s self .none type = (s, .ok (.ref self)) ∧
    ∀ obj,
      (∀ s1 x, descrCheck w s self obj = (s1, .error x) → F σ α w s self (some obj) type = (s1, .error x)) ∧
      (Instance w s obj (w.descr self).type →
        let ml := (w.descr self).method
        (ml.flags &&& 0x200 ≠ 0 → ∀ t, type = some t → w.isType s t = false →
          ∀ n, Shown w (w.descr self) n → F σ α w s self (some obj) type = (s, .error { cls := "TypeError", msg :=
            s!"descriptor '{n}' needs a type, not '{w.tpName s (w.typeOf s t)}', as arg 2" })) ∧
        ((ml.flags &&& 0x200 ≠ 0 → ∀ t, type = some t → w.isType s t = true) →
          (knownFlags ml.flags = false → F σ α w s self (some obj) type =
            (s, .error { cls := "SystemError", msg := s!"{ml.name}() method: bad call flags" })) ∧
          (knownFlags ml.flags = true →
            (ml.flags &&& 0x200 ≠ 0 →
              Makes w s (.builtin ml obj .none (some (w.descr self).type)) (F σ α w s self (some obj) type)) ∧
            (ml.flags &&& 0x200 = 0 →
              Makes w s (.builtin ml obj .none .none) (F σ α w s self (some obj) type)))))

/-- `descr.__get__(obj, type)` of a slot wrapper: the descriptor itself with no object, the error
of `descr_check` for an object it refuses, and else a new method-wrapper of this descriptor and
this object. `type` is not looked at, and no Python code runs. -/
def WrapperdescrGetSpec (F : GetFn) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : DWorld σ α) (s : σ) (self : Ref α) (type : Option (Ref α)),
    F σ α w s self .none type = (s, .ok (.ref self)) ∧
    ∀ obj,
      (∀ s1 x, descrCheck w s self obj = (s1, .error x) → F σ α w s self (some obj) type = (s1, .error x)) ∧
      (Instance w s obj (w.descr self).type →
        Makes w s (.wrapper self obj) (F σ α w s self (some obj) type))

def MethodGetAny : Prop := MethodGetSpec @methodGet
def WrapperdescrGetAny : Prop := WrapperdescrGetSpec @wrapperdescrGet

theorem methodGetAny_proven : MethodGetAny := by
  intro σ α _ w s self type
  refine ⟨rfl, fun obj => ⟨fun s1 x h => by simp [methodGet, h], fun hi => ?_⟩⟩
  have hc := (descrCheckAny_proven σ α w s self obj).1 hi
  refine ⟨?_, ?_⟩
  · intro hm t ht hn n hs
    subst ht
    simp [methodGet, hc, METH_METHOD, hm, hn, shown_eq hs, ObjProto.typeErr]
  · intro ht
    by_cases hm : (w.descr self).method.flags &&& 0x200 = 0
    · have e : methodGet w s self (some obj) type =
          pyCMethodNew w s (w.descr self).method obj .none .none := by
        simp [methodGet, hc, METH_METHOD, hm]
      rw [e]
      refine ⟨fun hk => by simp [pyCMethodNew, hk, sysErr], fun hk => ⟨fun h => absurd hm h, fun _ => ⟨?_, ?_⟩⟩⟩
      · intro x hx; simp [pyCMethodNew, hk, METH_METHOD, hm, hx]
      · intro hx; simp [pyCMethodNew, hk, METH_METHOD, hm, hx]
    · have e : methodGet w s self (some obj) type =
          pyCMethodNew w s (w.descr self).method obj .none (some (w.descr self).type) := by
        cases type with
        | none => simp [methodGet, hc, METH_METHOD, hm]
        | some t => simp [methodGet, hc, METH_METHOD, hm, ht hm t rfl]
      rw [e]
      refine ⟨fun hk => by simp [pyCMethodNew, hk, sysErr], fun hk => ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd h hm⟩⟩
      · intro x hx; simp [pyCMethodNew, hk, METH_METHOD, hm, hx]
      · intro hx; simp [pyCMethodNew, hk, METH_METHOD, hm, hx]

theorem descrCheck_refuses [DecidableEq α] {w : DWorld σ α} {s : σ} {self obj : Ref α}
    (h : ¬ Instance w s obj (w.descr self).type) : ∃ s1 x, descrCheck w s self obj = (s1, .error x) :=
  ⟨_, _, (descrCheckAny_proven σ α w s self obj).2 h _ (shown_descrNameV w _)⟩

theorem methodGet_unique {F : GetFn} (hF : MethodGetSpec F) {σ α : Type} [DecidableEq α]
    (w : DWorld σ α) (s : σ) (self : Ref α) (obj type : Option (Ref α)) :
    F σ α w s self obj type = methodGet w s self obj type := by
  have a := hF σ α w s self type
  have b := methodGetAny_proven σ α w s self type
  cases obj with
  | none => rw [a.1, b.1]
  | some obj =>
    by_cases hi : Instance w s obj (w.descr self).type
    · have a := (a.2 obj).2 hi
      have b := (b.2 obj).2 hi
      by_cases hm : (w.descr self).method.flags &&& 0x200 = 0
      · have a := a.2 (fun h => absurd hm h)
        have b := b.2 (fun h => absurd hm h)
        cases hk : knownFlags (w.descr self).method.flags
        · rw [a.1 hk, b.1 hk]
        · exact makes_unique ((a.2 hk).2 hm) ((b.2 hk).2 hm)
      · by_cases ht : ∀ t, type = some t → w.isType s t = true
        · have a := a.2 (fun _ => ht)
          have b := b.2 (fun _ => ht)
          cases hk : knownFlags (w.descr self).method.flags
          · rw [a.1 hk, b.1 hk]
          · exact makes_unique ((a.2 hk).1 hm) ((b.2 hk).1 hm)
        · cases type with
          | none => exact absurd (fun t h => nomatch h) ht
          | some t =>
            have hn : w.isType s t = false := by
              cases h : w.isType s t
              · rfl
              · exact absurd (fun t' e => by cases e; exact h) ht
            rw [a.1 hm t rfl hn _ (shown_descrNameV w _), b.1 hm t rfl hn _ (shown_descrNameV w _)]
    · obtain ⟨s1, x, h⟩ := descrCheck_refuses hi
      rw [(a.2 obj).1 s1 x h, (b.2 obj).1 s1 x h]

theorem wrapperdescrGetAny_proven : WrapperdescrGetAny := by
  intro σ α _ w s self type
  refine ⟨rfl, fun obj => ⟨fun s1 x h => by simp [wrapperdescrGet, h], fun hi => ?_⟩⟩
  have hc := (descrCheckAny_proven σ α w s self obj).1 hi
  exact ⟨fun x hx => by simp [wrapperdescrGet, hc, pyWrapperNew, hx],
    fun hx => by simp [wrapperdescrGet, hc, pyWrapperNew, hx]⟩

theorem wrapperdescrGet_unique {F : GetFn} (hF : WrapperdescrGetSpec F) {σ α : Type}
    [DecidableEq α] (w : DWorld σ α) (s : σ) (self : Ref α) (obj type : Option (Ref α)) :
    F σ α w s self obj type = wrapperdescrGet w s self obj type := by
  have a := hF σ α w s self type
  have b := wrapperdescrGetAny_proven σ α w s self type
  cases obj with
  | none => rw [a.1, b.1]
  | some obj =>
    by_cases hi : Instance w s obj (w.descr self).type
    · exact makes_unique ((a.2 obj).2 hi) ((b.2 obj).2 hi)
    · obtain ⟨s1, x, h⟩ := descrCheck_refuses hi
      rw [(a.2 obj).1 s1 x h, (b.2 obj).1 s1 x h]

/-! ## `descr_reduce`, `wrapper_reduce` -/

abbrev ReduceFn := ∀ (σ α : Type), DWorld σ α → σ → Ref α → Res σ α (GetattrCall α)

/-- `(getattr, (obj, name))` with whatever the frame's builtins bind to `getattr`, looked up once:
an exception of the lookup is passed on, and a missing one is `AttributeError('getattr')`. The
state is the one the lookup leaves. A `NULL` name (no descriptor has one: `descr_new`, :915-919)
is a `SystemError`. -/
def GetattrOf (w : DWorld σ α) (s : σ) (obj : Ref α) (name : Option (Ref α))
    (out : Res σ α (GetattrCall α)) : Prop :=
  (∀ s1 x, w.lookupGetattr s = (s1, .error x) → out = (s1, .error x)) ∧
  (∀ s1, w.lookupGetattr s = (s1, .ok .none) →
    out = (s1, .error { cls := "AttributeError", msg := "getattr", attrErr := true })) ∧
  (∀ s1 f, w.lookupGetattr s = (s1, .ok (some f)) →
    (∀ n, name = some n → out = (s1, .ok ⟨f, obj, n⟩)) ∧
    (name = .none → out = (s1, .error { cls := "SystemError", msg := "NULL object passed to Py_BuildValue" })))

/-- `descr.__reduce__()` is `(getattr, (d_type, d_name))`. -/
def DescrReduceSpec (F : ReduceFn) : Prop :=
  ∀ (σ α : Type) (w : DWorld σ α) (s : σ) (self : Ref α),
    GetattrOf w s (w.descr self).type (w.descr self).name (F σ α w s self)

/-- `wrapper.__reduce__()` is `(getattr, (self, d_name))` with the wrapped object and the name of
the wrapped descriptor. -/
def WrapperReduceSpec (F : ReduceFn) : Prop :=
  ∀ (σ α : Type) (w : DWorld σ α) (s : σ) (self : Ref α),
    GetattrOf w s (w.wrapper self).self (w.descr (w.wrapper self).descr).name (F σ α w s self)

def DescrReduceAny : Prop := DescrReduceSpec @descrReduce
def WrapperReduceAny : Prop := WrapperReduceSpec @wrapperReduce

theorem buildGetattr_spec (w : DWorld σ α) (s : σ) (obj : Ref α) (name : Option (Ref α)) :
    GetattrOf w s obj name (buildGetattr obj name (getBuiltinGetattr w s)) := by
  refine ⟨fun s1 x h => ?_, fun s1 h => ?_, fun s1 f h => ⟨fun n hn => ?_, fun hn => ?_⟩⟩
  · simp [getBuiltinGetattr, h, buildGetattr]
  · simp [getBuiltinGetattr, h, buildGetattr, attrErr]
  · subst hn; simp [getBuiltinGetattr, h, buildGetattr]
  · subst hn; simp [getBuiltinGetattr, h, buildGetattr, sysErr]

theorem getattrOf_unique {w : DWorld σ α} {s : σ} {obj : Ref α} {name : Option (Ref α)}
    {a b : Res σ α (GetattrCall α)} (ha : GetattrOf w s obj name a) (hb : GetattrOf w s obj name b) :
    a = b := by
  rcases h : w.lookupGetattr s with ⟨s1, x | _ | f⟩
  · rw [ha.1 _ _ h, hb.1 _ _ h]
  · rw [ha.2.1 _ h, hb.2.1 _ h]
  · cases hn : name with
    | none => rw [(ha.2.2 _ _ h).2 hn, (hb.2.2 _ _ h).2 hn]
    | some n => rw [(ha.2.2 _ _ h).1 n hn, (hb.2.2 _ _ h).1 n hn]

theorem descrReduceAny_proven : DescrReduceAny := fun _ _ w s _ => buildGetattr_spec w s _ _
theorem wrapperReduceAny_proven : WrapperReduceAny := fun _ _ w s _ => buildGetattr_spec w s _ _

theorem descrReduce_unique {F : ReduceFn} (hF : DescrReduceSpec F) {σ α : Type} (w : DWorld σ α)
    (s : σ) (self : Ref α) : F σ α w s self = descrReduce w s self :=
  getattrOf_unique (hF σ α w s self) (descrReduceAny_proven σ α w s self)

theorem wrapperReduce_unique {F : ReduceFn} (hF : WrapperReduceSpec F) {σ α : Type}
    (w : DWorld σ α) (s : σ) (self : Ref α) : F σ α w s self = wrapperReduce w s self :=
  getattrOf_unique (hF σ α w s self) (wrapperReduceAny_proven σ α w s self)

/-! ## `wrapper_richcompare`, `wrapper_hash` -/

abbrev CmpFn := ∀ (σ α : Type) [DecidableEq α],
  DWorld σ α → σ → Ref α → Ref α → CmpOp → Res σ α (Ref α)

/-- An ordering, or a side whose type is not exactly `method-wrapper`, gives `NotImplemented`.
Else `==` is `True` exactly when both wrap the same descriptor and the same object, by identity,
and `!=` is the opposite. No `__eq__` of the wrapped objects is called. -/
def WrapperCompareSpec (F : CmpFn) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : DWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp),
    (op ≠ .eq → op ≠ .ne → F σ α w s a b op = (s, .ok .notImpl)) ∧
    (w.typeOf s a ≠ w.wrapperT → F σ α w s a b op = (s, .ok .notImpl)) ∧
    (w.typeOf s b ≠ w.wrapperT → F σ α w s a b op = (s, .ok .notImpl)) ∧
    (w.typeOf s a = w.wrapperT → w.typeOf s b = w.wrapperT →
      (w.wrapper a = w.wrapper b →
        F σ α w s a b .eq = (s, .ok (.bool true)) ∧ F σ α w s a b .ne = (s, .ok (.bool false))) ∧
      (w.wrapper a ≠ w.wrapper b →
        F σ α w s a b .eq = (s, .ok (.bool false)) ∧ F σ α w s a b .ne = (s, .ok (.bool true))))

abbrev HashFn := ∀ (σ α : Type), DWorld σ α → σ → Ref α → Res σ α Int

/-- `hash(wrapper)` is the xor of the address hashes of the wrapped object and of the descriptor,
with -1, which would mean an error, turned into -2. The wrapped object's own `__hash__` is not
called, so nothing is raised and nothing changes. -/
def WrapperHashSpec (F : HashFn) : Prop :=
  ∀ (σ α : Type) (w : DWorld σ α) (s : σ) (self : Ref α) (h : Int),
    h = (hashPointer (w.addr (w.wrapper self).self) ^^^ hashPointer (w.addr (w.wrapper self).descr)).toInt →
    (h = -1 → F σ α w s self = (s, .ok (-2))) ∧ (h ≠ -1 → F σ α w s self = (s, .ok h))

def WrapperCompareAny : Prop := WrapperCompareSpec @wrapperRichcompare

/-- And equal wrappers hash equal. -/
def WrapperHashAny : Prop := WrapperHashSpec @wrapperHash ∧
  ∀ (σ α : Type) [DecidableEq α] (w : DWorld σ α) (s : σ) (a b : Ref α),
    (wrapperRichcompare w s a b .eq).2 = .ok (.bool true) → wrapperHash w s a = wrapperHash w s b

theorem wrapper_ext {x y : Wrapper α} : x = y ↔ x.descr = y.descr ∧ x.self = y.self := by
  cases x; cases y; simp

theorem wrapperCompareAny_proven : WrapperCompareAny := by
  intro σ α _ w s a b op
  refine ⟨fun h1 h2 => by simp [wrapperRichcompare, h1, h2], fun h => by simp [wrapperRichcompare, h],
    fun h => by simp [wrapperRichcompare, h], fun ha hb => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp [wrapperRichcompare, ha, hb, h]
  · rw [Ne, wrapper_ext] at h
    simp [wrapperRichcompare, ha, hb, h]

theorem wrapperCompare_unique {F : CmpFn} (hF : WrapperCompareSpec F) {σ α : Type} [DecidableEq α]
    (w : DWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) :
    F σ α w s a b op = wrapperRichcompare w s a b op := by
  have p := hF σ α w s a b op
  have q := wrapperCompareAny_proven σ α w s a b op
  by_cases ha : w.typeOf s a = w.wrapperT
  · by_cases hb : w.typeOf s b = w.wrapperT
    · have p' := p.2.2.2 ha hb
      have q' := q.2.2.2 ha hb
      by_cases e : op = .eq
      · subst e
        by_cases h : w.wrapper a = w.wrapper b
        · rw [(p'.1 h).1, (q'.1 h).1]
        · rw [(p'.2 h).1, (q'.2 h).1]
      · by_cases n : op = .ne
        · subst n
          by_cases h : w.wrapper a = w.wrapper b
          · rw [(p'.1 h).2, (q'.1 h).2]
          · rw [(p'.2 h).2, (q'.2 h).2]
        · rw [p.1 e n, q.1 e n]
    · rw [p.2.2.1 hb, q.2.2.1 hb]
  · rw [p.2.1 ha, q.2.1 ha]

theorem wrapperHash_spec : WrapperHashSpec @wrapperHash := by
  intro σ α w s self h hh
  have key : ∀ x : BitVec 64, x.toInt = -1 ↔ x = -1 := by
    intro x
    constructor
    · intro e; exact BitVec.eq_of_toInt_eq (by rw [e]; decide)
    · rintro rfl; decide
  refine ⟨fun e => ?_, fun e => ?_⟩
  · rw [hh, key] at e
    have e2 : (-2 : BitVec 64).toInt = -2 := by decide
    simp only [wrapperHash, e, ite_true, e2]
  · rw [hh, Ne, key] at e
    simp only [wrapperHash, e, ite_false, hh]

theorem wrapperHashAny_proven : WrapperHashAny := by
  refine ⟨wrapperHash_spec, fun σ α _ w s a b h => ?_⟩
  have p := wrapperCompareAny_proven σ α w s a b .eq
  by_cases ha : w.typeOf s a = w.wrapperT
  · by_cases hb : w.typeOf s b = w.wrapperT
    · by_cases e : w.wrapper a = w.wrapper b
      · simp [wrapperHash, e]
      · rw [((p.2.2.2 ha hb).2 e).1] at h; simp at h
    · rw [p.2.2.1 hb] at h; simp at h
  · rw [p.2.1 ha] at h; simp at h

theorem wrapperHash_unique {F : HashFn} (hF : WrapperHashSpec F) {σ α : Type} (w : DWorld σ α)
    (s : σ) (self : Ref α) : F σ α w s self = wrapperHash w s self := by
  have a := hF σ α w s self _ rfl
  have b := wrapperHash_spec σ α w s self _ rfl
  by_cases h : (hashPointer (w.addr (w.wrapper self).self) ^^^ hashPointer (w.addr (w.wrapper self).descr)).toInt = -1
  · rw [a.1 h, b.1 h]
  · rw [a.2 h, b.2 h]

/-! ## `property_descr_get` -/

abbrev PGetFn := ∀ (σ α : Type) [DecidableEq α],
  DWorld σ α → σ → Ref α → Option (Ref α) → Option (Ref α) → Res σ α (Ref α)

/-- The `AttributeError` for a property without a getter, its text made by `text` from `repr(q)`
of the qualified name of the object's type, taken in the state `s`; an exception of that `repr`
replaces it. -/
def NoGetter (w : DWorld σ α) (s : σ) (q : Out α) (text : String → String) (out : Res σ α (Ref α)) : Prop :=
  (∀ s1 x, reprText w s q = (s1, .error x) → out = (s1, .error x)) ∧
  (∀ s1 b, reprText w s q = (s1, .ok b) →
    out = (s1, .error { cls := "AttributeError", msg := text b, attrErr := true }))

/-- `prop.__get__(obj, type)`. With no object, or `None`, it is the property. With a getter it is
the getter called once with the object, its result or exception. Without one it is an
`AttributeError`: `property %R of %R object has no getter` when `prop_name` is set, the `repr` of
the name taken first and an exception of either `repr` passed on instead; `property of %R object
has no getter` when it is not; `property has no getter` if there is no memory for the type's name.
With no getter the name is only `prop_name`: `property_name` asks for `__name__` of the getter, so
that lookup, and its exception, cannot happen here. `type` is not looked at. -/
def PropertyGetSpec (F : PGetFn) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : DWorld σ α) (s : σ) (self : Ref α) (type : Option (Ref α)),
    F σ α w s self .none type = (s, .ok self) ∧
    F σ α w s self (some .none) type = (s, .ok self) ∧
    ∀ obj, obj ≠ .none →
      (∀ g, (w.prop s self).get = some g → F σ α w s self (some obj) type = w.call s g [obj]) ∧
      ((w.prop s self).get = .none →
        (∀ x, w.qualName s (w.typeOf s obj) = .error x →
          F σ α w s self (some obj) type =
            (s, .error { cls := "AttributeError", msg := "property has no getter", attrErr := true })) ∧
        ∀ q, w.qualName s (w.typeOf s obj) = .ok q →
          ((w.prop s self).name = .none →
            NoGetter w s q (fun b => s!"property of {b} object has no getter") (F σ α w s self (some obj) type)) ∧
          ∀ n, (w.prop s self).name = some n →
            (∀ s1 x, reprText w s (.ref n) = (s1, .error x) → F σ α w s self (some obj) type = (s1, .error x)) ∧
            (∀ s1 a, reprText w s (.ref n) = (s1, .ok a) →
              NoGetter w s1 q (fun b => s!"property {a} of {b} object has no getter") (F σ α w s self (some obj) type)))

def PropertyGetAny : Prop := PropertyGetSpec @propertyDescrGet

theorem noGetter_unique {w : DWorld σ α} {s : σ} {q : Out α} {t : String → String}
    {a b : Res σ α (Ref α)} (ha : NoGetter w s q t a) (hb : NoGetter w s q t b) : a = b := by
  rcases h : reprText w s q with ⟨s1, x | y⟩
  · rw [ha.1 _ _ h, hb.1 _ _ h]
  · rw [ha.2 _ _ h, hb.2 _ _ h]

theorem propertyGetAny_proven : PropertyGetAny := by
  intro σ α _ w s self type
  refine ⟨rfl, rfl, fun obj ho => ⟨fun g hg => ?_, fun hg => ⟨fun x hx => ?_, fun q hq => ⟨fun hn => ⟨?_, ?_⟩, fun n hn => ⟨?_, fun s1 a ha => ⟨?_, ?_⟩⟩⟩⟩⟩⟩
  · cases obj <;> simp_all [propertyDescrGet]
  · cases hn : (w.prop s self).name <;> cases obj <;>
      simp_all [propertyDescrGet, propertyName, attrErr]
  · intro s1 x h
    cases obj <;> simp_all [propertyDescrGet, propertyName]
  · intro s1 b h
    cases obj <;> simp_all [propertyDescrGet, propertyName, attrErr]
  · intro s1 x h
    cases obj <;> simp_all [propertyDescrGet, propertyName]
  · intro s2 x h
    cases obj <;> simp_all [propertyDescrGet, propertyName]
  · intro s2 b h
    cases obj <;> simp_all [propertyDescrGet, propertyName, attrErr]

theorem propertyGet_unique {F : PGetFn} (hF : PropertyGetSpec F) {σ α : Type} [DecidableEq α]
    (w : DWorld σ α) (s : σ) (self : Ref α) (obj type : Option (Ref α)) :
    F σ α w s self obj type = propertyDescrGet w s self obj type := by
  have a := hF σ α w s self type
  have b := propertyGetAny_proven σ α w s self type
  cases obj with
  | none => rw [a.1, b.1]
  | some obj =>
    by_cases ho : obj = .none
    · subst ho; rw [a.2.1, b.2.1]
    · have a := a.2.2 obj ho
      have b := b.2.2 obj ho
      cases hg : (w.prop s self).get with
      | some g => rw [a.1 g hg, b.1 g hg]
      | none =>
        have a := a.2 hg
        have b := b.2 hg
        cases hq : w.qualName s (w.typeOf s obj) with
        | error x => rw [a.1 x hq, b.1 x hq]
        | ok q =>
          cases hn : (w.prop s self).name with
          | none => exact noGetter_unique ((a.2 q hq).1 hn) ((b.2 q hq).1 hn)
          | some n =>
            have a := (a.2 q hq).2 n hn
            have b := (b.2 q hq).2 n hn
            rcases hr : reprText w s (.ref n) with ⟨s1, x | t⟩
            · rw [a.1 _ _ hr, b.1 _ _ hr]
            · exact noGetter_unique (a.2 _ _ hr) (b.2 _ _ hr)

/-! ## `property_copy` -/

abbrev CopyFn := ∀ (σ α : Type) [DecidableEq α],
  DWorld σ α → σ → Ref α → Option (Ref α) → Option (Ref α) → Option (Ref α) → Res σ α (Ref α)

/-- `v` is what the copy uses for an accessor: the argument when it is given and not `None`, else
the accessor of the old property, `None` when it has none. -/
def Chosen (arg old : Option (Ref α)) (v : Ref α) : Prop :=
  (∀ a, arg = some a → a ≠ .none → v = a) ∧
  ((arg = .none ∨ arg = some .none) → (∀ o, old = some o → v = o) ∧ (old = .none → v = .none))

/-- `property_copy(old, get, set, del)`, behind `getter`, `setter` and `deleter`. With `g`, `t`
and `d` the accessors `Chosen`, it calls the class of `old` (a subclass too) once with
`(g, t, d, doc)`. `doc` is `None` when the docstring of `old` came from its getter and `g` is not
`None`, so that the new getter's is used, and else the `prop_doc` of `old`, or `None`. An exception
of the call is passed on. Its result is returned, whatever it is; when it is a property (or an
instance of a subclass) it first gets the `prop_name` that `old` has after the call. -/
def PropertyCopySpec (F : CopyFn) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : DWorld σ α) (s : σ) (old : Ref α) (get set del : Option (Ref α))
    (g t d doc : Ref α),
    let p := w.prop s old
    Chosen get p.get g → Chosen set p.set t → Chosen del p.del d →
    (p.getterDoc = true → g ≠ .none → doc = .none) →
    ((p.getterDoc = false ∨ g = .none) → (∀ x, p.doc = some x → doc = x) ∧ (p.doc = .none → doc = .none)) →
    (∀ s1 x, w.call s (w.typeOf s old) [g, t, d, doc] = (s1, .error x) →
      F σ α w s old get set del = (s1, .error x)) ∧
    (∀ s1 new, w.call s (w.typeOf s old) [g, t, d, doc] = (s1, .ok new) →
      (Instance w s1 new w.propertyT →
        F σ α w s old get set del = (w.setPropName s1 new (w.prop s1 old).name, .ok new)) ∧
      (¬ Instance w s1 new w.propertyT → F σ α w s old get set del = (s1, .ok new)))

def PropertyCopyAny : Prop := PropertyCopySpec @propertyCopy

theorem chosen_eq [DecidableEq α] {arg old : Option (Ref α)} {v : Ref α} (h : Chosen arg old v) :
    v = copyArg arg old := by
  by_cases c : arg = .none ∨ arg = some .none
  · have h := h.2 c
    simp only [copyArg, c, ite_true]
    cases ho : old with
    | none => exact h.2 ho
    | some o => exact h.1 o ho
  · simp only [copyArg, c, ite_false]
    cases arg with
    | none => simp at c
    | some a => exact h.1 a rfl (fun e => c (.inr (by rw [e])))

theorem chosen_copyArg [DecidableEq α] (arg old : Option (Ref α)) : Chosen arg old (copyArg arg old) := by
  refine ⟨fun a h hn => by subst h; simp [copyArg, hn], fun h => ⟨fun o ho => ?_, fun ho => ?_⟩⟩
  · simp [copyArg, h, ho]
  · simp [copyArg, h, ho]

/-- The docstring `property_copy` passes on. -/
def copyDoc [DecidableEq α] (p : Prop' α) (g : Ref α) : Ref α :=
  if p.getterDoc ∧ g ≠ .none then .none else p.doc.getD .none

theorem propertyCopyAny_proven : PropertyCopyAny := by
  intro σ α _ w s old get set del g t d doc p hg ht hd h1 h2
  have hdoc : doc = copyDoc p g := by
    unfold copyDoc
    by_cases c : p.getterDoc = true ∧ g ≠ .none
    · rw [ite_eq_left c]; exact h1 c.1 c.2
    · rw [ite_eq_right c]
      have : p.getterDoc = false ∨ g = .none := by
        cases hb : p.getterDoc
        · exact .inl rfl
        · exact .inr (Classical.not_not.mp fun e => c ⟨hb, e⟩)
      have h2 := h2 this
      cases hp : p.doc with
      | none => exact h2.2 hp
      | some x => exact h2.1 x hp
  have e : propertyCopy w s old get set del =
      match w.call s (w.typeOf s old) [g, t, d, doc] with
      | (s, .error x) => (s, .error x)
      | (s, .ok new) =>
        if typeCheck w s new w.propertyT then (w.setPropName s new (w.prop s old).name, .ok new)
        else (s, .ok new) := by
    rw [hdoc, chosen_eq hg, chosen_eq ht, chosen_eq hd]; rfl
  refine ⟨fun s1 x h => by rw [e, h], fun s1 new h => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rw [e, h]; simp [(typeCheck_iff w s1 new _).2 hi]
  · rw [e, h]
    have : typeCheck w s1 new w.propertyT = false := by
      rw [← Bool.not_eq_true, typeCheck_iff]; exact hi
    simp [this]

theorem propertyCopy_unique {F : CopyFn} (hF : PropertyCopySpec F) {σ α : Type} [DecidableEq α]
    (w : DWorld σ α) (s : σ) (old : Ref α) (get set del : Option (Ref α)) :
    F σ α w s old get set del = propertyCopy w s old get set del := by
  have side1 : (w.prop s old).getterDoc = true → copyArg get (w.prop s old).get ≠ .none →
      copyDoc (w.prop s old) (copyArg get (w.prop s old).get) = .none := by
    intro a b; simp [copyDoc, a, b]
  have side2 : ((w.prop s old).getterDoc = false ∨ copyArg get (w.prop s old).get = .none) →
      (∀ x, (w.prop s old).doc = some x → copyDoc (w.prop s old) (copyArg get (w.prop s old).get) = x) ∧
      ((w.prop s old).doc = .none → copyDoc (w.prop s old) (copyArg get (w.prop s old).get) = .none) := by
    intro c
    have c : ¬ ((w.prop s old).getterDoc = true ∧ copyArg get (w.prop s old).get ≠ .none) := by
      rintro ⟨a, b⟩; rcases c with c | c
      · rw [a] at c; cases c
      · exact b c
    exact ⟨fun x h => by rw [copyDoc, ite_eq_right c, h]; rfl, fun h => by rw [copyDoc, ite_eq_right c, h]; rfl⟩
  have a := hF σ α w s old get set del _ _ _ _ (chosen_copyArg _ _) (chosen_copyArg _ _)
    (chosen_copyArg _ _) side1 side2
  have b := propertyCopyAny_proven σ α w s old get set del _ _ _ _ (chosen_copyArg _ _)
    (chosen_copyArg _ _) (chosen_copyArg _ _) side1 side2
  rcases h : w.call s (w.typeOf s old) [copyArg get (w.prop s old).get, copyArg set (w.prop s old).set,
      copyArg del (w.prop s old).del, copyDoc (w.prop s old) (copyArg get (w.prop s old).get)] with ⟨s1, x | new⟩
  · rw [a.1 _ _ h, b.1 _ _ h]
  · by_cases hi : Instance w s1 new w.propertyT
    · rw [(a.2 _ _ h).1 hi, (b.2 _ _ h).1 hi]
    · rw [(a.2 _ _ h).2 hi, (b.2 _ _ h).2 hi]

end PyLean.TypeObj.DescrObj
