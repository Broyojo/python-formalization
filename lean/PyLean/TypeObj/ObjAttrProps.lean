import PyLean.TypeObj.ObjAttr

/-!
Specifications of the bodies in `TypeObj/ObjAttr.lean`, as predicates on candidate functions.
Each fixes its function completely (`..._unique`); `TypeObj/ObjAttrWrong.lean` refutes it for
wrong functions.
-/

namespace PyLean.TypeObj.ObjProto

open PyLean PyLean.TypeObj

variable {σ α : Type}

/-! ## The instance dict -/

/-- What looking a name up in the instance gives. -/
inductive Ans (α : Type) where
  | found (r : Ref α)
  | missing
  /-- the lookup in the dict raised -/
  | raised (x : Exn α)
  /-- the dict could not be made -/
  | noDict (x : Exn α)

def dictAns : Except (Exn α) (Option (Ref α)) → Ans α
  | .ok (some r) => .found r
  | .ok none => .missing
  | .error x => .raised x

/-- The dict an object without inline values holds, if any: in the managed slot, or where
`tp_dictoffset` says. -/
def heldDict (w : AWorld σ α) (s : σ) (tp obj : Ref α) : Option (Ref α) :=
  if w.managedDict s tp then w.slotRead s obj .managed
  else (computedDictPointer w s obj).bind (w.slotRead s obj)

/-- `InInstance w s tp obj name dict s' a`: in the state `s` the generic lookup of `name` in the
instance ends in the state `s'` with the answer `a`. `dict` is the caller's dict or `none`. -/
inductive InInstance (w : AWorld σ α) (s : σ) (tp obj name : Ref α) : Option (Ref α) → σ → Ans α → Prop where
  /-- the caller's dict is used and nothing else -/
  | given (d : Ref α) (s' : σ) (r : Except (Exn α) (Option (Ref α))) :
      w.dictGet s d name = (s', r) → InInstance w s tp obj name (some d) s' (dictAns r)
  /-- inline values answer for an exact `str`, and no dict is made -/
  | inline (r : Option (Ref α)) :
      w.inlineValues s tp = true → w.isStrExact name = true → w.tryInline s obj name = some r →
      InInstance w s tp obj name none s (dictAns (.ok r))
  /-- inline values that are not valid any more, or a name of a `str` subclass: the dict is
  made. That can fail... -/
  | unmade (s' : σ) (x : Exn α) :
      w.inlineValues s tp = true → (w.isStrExact name = true → w.tryInline s obj name = none) →
      w.materialize s obj = (s', .error x) → InInstance w s tp obj name none s' (.noDict x)
  /-- ...or give a dict, which is then asked -/
  | made (s1 s' : σ) (d : Ref α) (r : Except (Exn α) (Option (Ref α))) :
      w.inlineValues s tp = true → (w.isStrExact name = true → w.tryInline s obj name = none) →
      w.materialize s obj = (s1, .ok d) → w.dictGet s1 d name = (s', r) →
      InInstance w s tp obj name none s' (dictAns r)
  | held (d : Ref α) (s' : σ) (r : Except (Exn α) (Option (Ref α))) :
      w.inlineValues s tp = false → heldDict w s tp obj = some d → w.dictGet s d name = (s', r) →
      InInstance w s tp obj name none s' (dictAns r)
  | bare :
      w.inlineValues s tp = false → heldDict w s tp obj = none →
      InInstance w s tp obj name none s .missing

/-- The same for the two method lookups, which never make a dict. -/
inductive InInstanceM (w : AWorld σ α) (s : σ) (tp obj name : Ref α) : σ → Ans α → Prop where
  | inline (r : Option (Ref α)) :
      w.inlineValues s tp = true → w.tryInline s obj name = some r →
      InInstanceM w s tp obj name s (dictAns (.ok r))
  | held (d : Ref α) (s' : σ) (r : Except (Exn α) (Option (Ref α))) :
      (w.inlineValues s tp = true → w.tryInline s obj name = none) →
      heldDict w s tp obj = some d → w.dictGet s d name = (s', r) →
      InInstanceM w s tp obj name s' (dictAns r)
  | bare :
      (w.inlineValues s tp = true → w.tryInline s obj name = none) →
      heldDict w s tp obj = none → InInstanceM w s tp obj name s .missing

/-! ## `_PyObject_GenericGetAttrWithDict` -/

/-- The result `out` is what the call `r` gave, except that with `sup` an `AttributeError`
(subclasses included) becomes `NULL` with no exception. -/
def Handed (sup : Bool) (r : Res σ α (Ref α)) (out : Res σ α (Option (Ref α))) : Prop :=
  (∀ s v, r = (s, .ok v) → out = (s, .ok (some v))) ∧
  (∀ s x, r = (s, .error x) → sup = true → x.attrErr = true → out = (s, .ok none)) ∧
  (∀ s x, r = (s, .error x) → sup = false ∨ x.attrErr = false → out = (s, .error x))

/-- The `AttributeError` for a missing name, with its `name` and `obj` set. -/
def missingErr (w : AWorld σ α) (s : σ) (tp obj name : Ref α) : Exn α :=
  { cls := "AttributeError", attrErr := true, name := some name, obj := some obj,
    msg := s!"'{trunc 100 (w.tpName s tp)}' object has no attribute '{w.strText name}'" }

/-- `_PyObject_GenericGetAttrWithDict(obj, name, dict, suppress)` for every object, class, name
and dict:
* a name that is not a `str` raises the `TypeError` with its type's name cut at 200 bytes, and
  nothing is looked up; a failing `PyType_Ready` is passed on;
* a data descriptor found in the type is called with the object and its type, and the instance is
  not looked at;
* otherwise the instance is asked (`InInstance`): a value found there is returned, whatever the
  type has; failing to make the dict raises, `suppress` or not; an exception of the lookup is
  passed on, except that with `suppress` an `AttributeError` counts as not found;
* then a descriptor with `__get__` is called, after the instance, and anything else found in the
  type is returned as it is;
* a name found nowhere is `NULL` without an exception with `suppress`, else the `AttributeError`
  with `name` and `obj` set;
* `suppress` drops an `AttributeError` of a descriptor, and no other exception. -/
def GenericGetAttrSpec (F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → Ref α → Option (Ref α) → Bool →
    Res σ α (Option (Ref α))) : Prop :=
  ∀ (σ α : Type) (w : AWorld σ α) (s : σ) (obj name : Ref α) (dict : Option (Ref α)) (sup : Bool),
    (w.isStr name = false → F w s obj name dict sup =
      (s, .error { cls := "TypeError", msg := s!"attribute name must be string, not '{trunc 200 (w.tpName s (w.typeOf s name))}'" })) ∧
    (w.isStr name = true →
      (∀ s1 x, w.ready s (w.typeOf s obj) = (s1, some x) → F w s obj name dict sup = (s1, .error x)) ∧
      ∀ s1 s2 descr, w.ready s (w.typeOf s obj) = (s1, none) →
        w.lookup s1 (w.typeOf s obj) name = (s2, descr) →
        (∀ d f, descr = some d → w.descrGet s2 (w.typeOf s2 d) = some f →
          w.descrSet s2 (w.typeOf s2 d) = true →
          Handed sup (f s2 d obj (w.typeOf s2 obj)) (F w s obj name dict sup)) ∧
        ((∀ d, descr = some d → w.descrGet s2 (w.typeOf s2 d) = none ∨ w.descrSet s2 (w.typeOf s2 d) = false) →
          ∀ s3 a, InInstance w s2 (w.typeOf s obj) obj name dict s3 a →
            (∀ r, a = .found r → F w s obj name dict sup = (s3, .ok (some r))) ∧
            (∀ x, a = .noDict x → F w s obj name dict sup = (s3, .error x)) ∧
            (∀ x, a = .raised x → sup = false ∨ x.attrErr = false → F w s obj name dict sup = (s3, .error x)) ∧
            ((a = .missing ∨ ∃ x, a = .raised x ∧ sup = true ∧ x.attrErr = true) →
              (∀ d f, descr = some d → w.descrGet s2 (w.typeOf s2 d) = some f →
                Handed sup (f s3 d obj (w.typeOf s3 obj)) (F w s obj name dict sup)) ∧
              (∀ d, descr = some d → w.descrGet s2 (w.typeOf s2 d) = none →
                F w s obj name dict sup = (s3, .ok (some d))) ∧
              (descr = none → sup = true → F w s obj name dict sup = (s3, .ok none)) ∧
              (descr = none → sup = false →
                F w s obj name dict sup = (s3, .error (missingErr w s3 (w.typeOf s obj) obj name))))))

def ObjectGenericGetAttrAny : Prop := GenericGetAttrSpec genericGetAttrWithDict

theorem handed_suppressed (sup : Bool) (r : Res σ α (Ref α)) : Handed sup r (suppressed sup r) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s v rfl; rfl
  · rintro s x rfl rfl h; simp [suppressed, h]
  · rintro s x rfl h; rcases h with rfl | h
    · simp [suppressed]
    · simp [suppressed, h]

theorem handed_unique {sup : Bool} {r : Res σ α (Ref α)} {a b : Res σ α (Option (Ref α))}
    (ha : Handed sup r a) (hb : Handed sup r b) : a = b := by
  rcases r with ⟨s, x | v⟩
  · by_cases h : sup = false ∨ x.attrErr = false
    · rw [ha.2.2 _ _ rfl h, hb.2.2 _ _ rfl h]
    · have h1 : sup = true := by cases sup <;> simp_all
      have h2 : x.attrErr = true := by cases e : x.attrErr <;> simp_all
      rw [ha.2.1 _ _ rfl h1 h2, hb.2.1 _ _ rfl h1 h2]
  · rw [ha.1 _ _ rfl, hb.1 _ _ rfl]

theorem setContext_noAttrErr (w : AWorld σ α) (s : σ) (tp obj name : Ref α) :
    setContext w s (noAttrErr w s tp name) obj name = (s, missingErr w s tp obj name) := by
  simp [setContext, noAttrErr, setExcField, missingErr]

theorem inInstance_total (w : AWorld σ α) (s : σ) (tp obj name : Ref α) (dict : Option (Ref α)) :
    ∃ s' a, InInstance w s tp obj name dict s' a := by
  cases dict with
  | some d => exact ⟨_, _, .given d _ _ rfl⟩
  | none =>
    cases hi : w.inlineValues s tp with
    | false =>
      cases hd : heldDict w s tp obj with
      | none => exact ⟨_, _, .bare hi hd⟩
      | some d => exact ⟨_, _, .held d _ _ hi hd rfl⟩
    | true =>
      have rest : (w.isStrExact name = true → w.tryInline s obj name = none) →
          ∃ s' a, InInstance w s tp obj name none s' a := by
        intro hn
        rcases hm : w.materialize s obj with ⟨s1, x | d⟩
        · exact ⟨_, _, .unmade _ _ hi hn hm⟩
        · exact ⟨_, _, .made _ _ _ _ hi hn hm rfl⟩
      cases he : w.isStrExact name with
      | false => exact rest (by simp [he])
      | true =>
        cases ht : w.tryInline s obj name with
        | none => exact rest (fun _ => ht)
        | some r => exact ⟨_, _, .inline r hi he ht⟩

theorem inInstanceM_total (w : AWorld σ α) (s : σ) (tp obj name : Ref α) :
    ∃ s' a, InInstanceM w s tp obj name s' a := by
  have rest : (w.inlineValues s tp = true → w.tryInline s obj name = none) →
      ∃ s' a, InInstanceM w s tp obj name s' a := by
    intro hn
    cases hd : heldDict w s tp obj with
    | none => exact ⟨_, _, .bare hn hd⟩
    | some d => exact ⟨_, _, .held d _ _ hn hd rfl⟩
  cases hi : w.inlineValues s tp with
  | false => exact rest (by simp [hi])
  | true =>
    cases ht : w.tryInline s obj name with
    | none => exact rest (fun _ => ht)
    | some r => exact ⟨_, _, .inline r hi ht⟩

/-- The end of the generic lookup, from the answer of the instance on. -/
def genericTail (w : AWorld σ α) (sup : Bool) (tp obj name : Ref α) (descr : Option (Ref α))
    (f : Option (σ → Ref α → Ref α → Ref α → Res σ α (Ref α))) (s : σ) :
    Ans α → Res σ α (Option (Ref α))
  | .found r => (s, .ok (some r))
  | .noDict x => (s, .error x)
  | .raised x => if sup && x.attrErr then genericTail w sup tp obj name descr f s .missing else (s, .error x)
  | .missing =>
    match descr, f with
    | some d, some f => suppressed sup (f s d obj (w.typeOf s obj))
    | some d, none => (s, .ok (some d))
    | none, _ => if !sup then (s, .error (missingErr w s tp obj name)) else (s, .ok none)
termination_by a => match a with | .raised _ => 1 | _ => 0

/-- The mirror from the test for a data descriptor on, which failed. -/
def genericRest (w : AWorld σ α) (s : σ) (sup : Bool) (tp obj name : Ref α) (dict descr : Option (Ref α))
    (f : Option (σ → Ref α → Ref α → Ref α → Res σ α (Ref α))) : Res σ α (Option (Ref α)) :=
  match genericFound w s tp obj name dict with
  | (s, .inl r) => (s, r)
  | (s, .inr dict) =>
    match genericGot w s name dict sup with
    | (s, some r) => (s, r)
    | (s, none) => genericEnd w s tp obj name descr f sup

theorem genericEnd_eq (w : AWorld σ α) (s : σ) (sup : Bool) (tp obj name : Ref α) (descr : Option (Ref α))
    (f : Option (σ → Ref α → Ref α → Ref α → Res σ α (Ref α))) :
    genericEnd w s tp obj name descr f sup = genericTail w sup tp obj name descr f s .missing := by
  unfold genericEnd genericTail
  cases descr <;> cases f <;> simp [setContext_noAttrErr]

theorem genericGot_eq (w : AWorld σ α) (s : σ) (sup : Bool) (tp obj name d : Ref α) (descr : Option (Ref α))
    (f : Option (σ → Ref α → Ref α → Ref α → Res σ α (Ref α))) :
    (match genericGot w s name (some d) sup with
    | (s, some r) => (s, r)
    | (s, none) => genericEnd w s tp obj name descr f sup) =
    genericTail w sup tp obj name descr f (w.dictGet s d name).1 (dictAns (w.dictGet s d name).2) := by
  rcases h : w.dictGet s d name with ⟨s', x | _ | r⟩
  · cases hx : sup && x.attrErr
    · simp only [genericGot, h, hx, dictAns, genericTail]; rfl
    · simp only [genericGot, h, hx, dictAns, genericTail, genericEnd_eq, ite_true]
  · simp only [genericGot, h, dictAns, genericEnd_eq]
  · simp only [genericGot, h, dictAns, genericTail]

theorem genericRest_eq (w : AWorld σ α) (s s3 : σ) (sup : Bool) (tp obj name : Ref α)
    (dict descr : Option (Ref α)) (f : Option (σ → Ref α → Ref α → Ref α → Res σ α (Ref α)))
    (a : Ans α) (hi : InInstance w s tp obj name dict s3 a) :
    genericRest w s sup tp obj name dict descr f = genericTail w sup tp obj name descr f s3 a := by
  cases hi with
  | given d s' r h =>
    have := genericGot_eq w s sup tp obj name d descr f
    simp only [h] at this
    simp only [genericRest, genericFound, this]
  | inline r h1 h2 h3 =>
    cases r <;> simp [genericRest, genericFound, h1, h2, h3, genericGot, genericEnd_eq, dictAns, genericTail]
  | unmade s' x h1 h2 h3 =>
    have e : (if w.isStrExact name then w.tryInline s obj name else none) = none := by
      split
      · next c => exact h2 c
      · rfl
    simp only [genericRest, genericFound, h1, e, h3, genericTail, ite_true]
  | made s1 s' d r h1 h2 h3 h4 =>
    have e : (if w.isStrExact name then w.tryInline s obj name else none) = none := by
      split
      · next c => exact h2 c
      · rfl
    have := genericGot_eq w s1 sup tp obj name d descr f
    simp only [h4] at this
    simp only [genericRest, genericFound, h1, e, h3, this, ite_true]
  | held d s' r h1 h2 h3 =>
    have := genericGot_eq w s sup tp obj name d descr f
    simp only [h3] at this
    have e : genericFound w s tp obj name none = (s, .inr (some d)) := by
      unfold heldDict at h2
      unfold genericFound
      cases hm : w.managedDict s tp
      · cases hc : computedDictPointer w s obj <;> simp_all
      · simp_all
    simp only [genericRest, e, this]
  | bare h1 h2 =>
    have e : genericFound w s tp obj name none = (s, .inr none) := by
      unfold heldDict at h2
      unfold genericFound
      cases hm : w.managedDict s tp
      · cases hc : computedDictPointer w s obj <;> simp_all
      · simp_all
    simp only [genericRest, e, genericGot, genericEnd_eq]

theorem generic_inst (w : AWorld σ α) (s s1 s2 s3 : σ) (obj name : Ref α) (dict descr : Option (Ref α))
    (sup : Bool) (a : Ans α) (h0 : w.isStr name = true)
    (h1 : w.ready s (w.typeOf s obj) = (s1, none))
    (h2 : w.lookup s1 (w.typeOf s obj) name = (s2, descr))
    (hd : ∀ d, descr = some d → w.descrGet s2 (w.typeOf s2 d) = none ∨ w.descrSet s2 (w.typeOf s2 d) = false)
    (hi : InInstance w s2 (w.typeOf s obj) obj name dict s3 a) :
    genericGetAttrWithDict w s obj name dict sup =
      genericTail w sup (w.typeOf s obj) obj name descr
        (descr.bind fun d => w.descrGet s2 (w.typeOf s2 d)) s3 a := by
  rw [← genericRest_eq w s2 s3 sup _ obj name dict descr _ a hi]
  unfold genericGetAttrWithDict genericRest
  simp only [h0, h1, h2, Bool.not_true, Bool.false_eq_true, ite_false]
  cases descr with
  | none => rfl
  | some d =>
    cases hg : w.descrGet s2 (w.typeOf s2 d) with
    | none => simp only [Option.bind_some, hg]; rfl
    | some g =>
      have hs : w.descrSet s2 (w.typeOf s2 d) = false := by
        rcases hd d rfl with h | h
        · simp [hg] at h
        · exact h
      simp only [Option.bind_some, hg, hs]; rfl

theorem objectGenericGetAttrAny_proven : ObjectGenericGetAttrAny := by
  intro σ α w s obj name dict sup
  refine ⟨fun h => by simp [genericGetAttrWithDict, h, nameTypeErr, typeErr], fun h0 => ⟨?_, ?_⟩⟩
  · intro s1 x h; simp [genericGetAttrWithDict, h0, h]
  · intro s1 s2 descr h1 h2
    refine ⟨?_, ?_⟩
    · rintro d f rfl hf hs
      have : genericGetAttrWithDict w s obj name dict sup = suppressed sup (f s2 d obj (w.typeOf s2 obj)) := by
        simp [genericGetAttrWithDict, h0, h1, h2, hf, hs]
      simp only [this]; exact handed_suppressed _ _
    · intro hd s3 a hi
      have e := generic_inst w s s1 s2 s3 obj name dict descr sup a h0 h1 h2 hd hi
      simp only [e]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro r rfl; simp [genericTail]
      · rintro x rfl; simp [genericTail]
      · rintro x rfl hx; rcases hx with rfl | hx <;> simp [genericTail, *]
      · intro ha
        have hm : ∀ f, genericTail w sup (w.typeOf s obj) obj name descr f s3 a =
            genericTail w sup (w.typeOf s obj) obj name descr f s3 .missing := by
          intro f
          rcases ha with rfl | ⟨x, rfl, h1, h2⟩
          · rfl
          · rw [genericTail]; simp [h1, h2]
        simp only [hm]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rintro d f rfl hf; simp only [genericTail, Option.bind_some, hf]; exact handed_suppressed _ _
        · rintro d rfl hf; simp only [genericTail, Option.bind_some, hf]
        · rintro rfl rfl; simp [genericTail]
        · rintro rfl rfl; simp [genericTail]

theorem genericGetAttr_unique {F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → Ref α → Option (Ref α) → Bool →
    Res σ α (Option (Ref α))} (hF : GenericGetAttrSpec F) {σ α : Type} (w : AWorld σ α) (s : σ)
    (obj name : Ref α) (dict : Option (Ref α)) (sup : Bool) :
    F w s obj name dict sup = genericGetAttrWithDict w s obj name dict sup := by
  obtain ⟨a0, a⟩ := hF σ α w s obj name dict sup
  obtain ⟨b0, b⟩ := objectGenericGetAttrAny_proven σ α w s obj name dict sup
  cases h0 : w.isStr name with
  | false => exact (a0 h0).trans (b0 h0).symm
  | true =>
    obtain ⟨a1, a⟩ := a h0
    obtain ⟨b1, b⟩ := b h0
    rcases h1 : w.ready s (w.typeOf s obj) with ⟨s1, _ | x⟩
    case some => exact (a1 _ _ h1).trans (b1 _ _ h1).symm
    rcases h2 : w.lookup s1 (w.typeOf s obj) name with ⟨s2, descr⟩
    obtain ⟨a2, a⟩ := a _ _ _ h1 h2
    obtain ⟨b2, b⟩ := b _ _ _ h1 h2
    by_cases hd : ∀ d, descr = some d → w.descrGet s2 (w.typeOf s2 d) = none ∨ w.descrSet s2 (w.typeOf s2 d) = false
    · obtain ⟨s3, r, hi⟩ := inInstance_total w s2 (w.typeOf s obj) obj name dict
      obtain ⟨a3, a4, a5, a6⟩ := a hd _ _ hi
      obtain ⟨b3, b4, b5, b6⟩ := b hd _ _ hi
      have miss : (r = .missing ∨ ∃ x, r = .raised x ∧ sup = true ∧ x.attrErr = true) →
          F w s obj name dict sup = genericGetAttrWithDict w s obj name dict sup := by
        intro hm
        obtain ⟨c1, c2, c3, c4⟩ := a6 hm
        obtain ⟨d1, d2, d3, d4⟩ := b6 hm
        cases descr with
        | none =>
          cases sup
          · exact (c4 rfl rfl).trans (d4 rfl rfl).symm
          · exact (c3 rfl rfl).trans (d3 rfl rfl).symm
        | some d =>
          cases hg : w.descrGet s2 (w.typeOf s2 d) with
          | none => exact (c2 d rfl hg).trans (d2 d rfl hg).symm
          | some f => exact handed_unique (c1 d f rfl hg) (d1 d f rfl hg)
      cases r with
      | found r => exact (a3 r rfl).trans (b3 r rfl).symm
      | noDict x => exact (a4 x rfl).trans (b4 x rfl).symm
      | missing => exact miss (.inl rfl)
      | raised x =>
        by_cases h : sup = false ∨ x.attrErr = false
        · exact (a5 x rfl h).trans (b5 x rfl h).symm
        · exact miss (.inr ⟨x, rfl, (Bool.not_eq_false _).mp fun c => h (.inl c),
            (Bool.not_eq_false _).mp fun c => h (.inr c)⟩)
    · simp only [Classical.not_forall, not_or] at hd
      obtain ⟨d, h, hg, hs⟩ := hd
      obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hg
      exact handed_unique (a2 d f h hf (by simpa using hs)) (b2 d f h hf (by simpa using hs))

/-! ## `PyObject_GetAttr`, `PyObject_GetOptionalAttr` -/

/-- A call that returned an object, or raised. -/
def lift (r : Res σ α (Ref α)) : Res σ α (Option (Ref α)) := (r.1, r.2.map some)

/-- The result `out` is what the call `r` gave; when it raised, `_PyObject_SetAttributeErrorContext`
has run: an `AttributeError` (subclasses included) that has neither `name` nor `obj` yet gets
both, first `name`, then `obj`, and when setting one of them raises that exception replaces it. -/
def WithContext (w : AWorld σ α) (v name : Ref α) (r out : Res σ α (Option (Ref α))) : Prop :=
  (∀ s o, r = (s, .ok o) → out = (s, .ok o)) ∧
  (∀ s x, r = (s, .error x) → x.attrErr = false ∨ x.name ≠ none ∨ x.obj ≠ none → out = (s, .error x)) ∧
  (∀ s x, r = (s, .error x) → x.attrErr = true → x.name = none → x.obj = none →
    (x.hooked = false → out = (s, .error { x with name := some name, obj := some v })) ∧
    (x.hooked = true →
      (∀ s1 y, w.excSetattr s x .name name = (s1, .error y) → out = (s1, .error y)) ∧
      ∀ s1 x1, w.excSetattr s x .name name = (s1, .ok x1) →
        (x1.hooked = true → ∀ s2, (∀ y, w.excSetattr s1 x1 .obj v = (s2, .error y) → out = (s2, .error y)) ∧
          (∀ x2, w.excSetattr s1 x1 .obj v = (s2, .ok x2) → out = (s2, .error x2))) ∧
        (x1.hooked = false → out = (s1, .error { x1 with obj := some v }))))

/-- `PyObject_GetAttr(v, name)`: a name that is not a `str` raises the `TypeError`, whatever `v`
is. Else `tp_getattro` is called if there is one, else `tp_getattr` with the name in UTF-8
(whose failure is raised as it is), and the `AttributeError` of a type with neither has the exact
text; each result is handed on `WithContext`. It never returns `NULL` without an exception. -/
def GetAttrSpec (F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → Ref α → Res σ α (Option (Ref α))) : Prop :=
  ∀ (σ α : Type) (w : AWorld σ α) (s : σ) (v name : Ref α),
    (w.isStr name = false → F w s v name =
      (s, .error { cls := "TypeError", msg := s!"attribute name must be string, not '{trunc 200 (w.tpName s (w.typeOf s name))}'" })) ∧
    (∀ s', F w s v name ≠ (s', .ok none)) ∧
    (w.isStr name = true →
      (w.getattro s (w.typeOf s v) = .generic →
        WithContext w v name (genericGetAttrWithDict w s v name none false) (F w s v name)) ∧
      (w.getattro s (w.typeOf s v) = .type → WithContext w v name (lift (w.typeGetattro s v name)) (F w s v name)) ∧
      (w.getattro s (w.typeOf s v) = .module → WithContext w v name (lift (w.moduleGetattro s v name)) (F w s v name)) ∧
      (∀ f, w.getattro s (w.typeOf s v) = .other f → WithContext w v name (lift (f s v name)) (F w s v name)) ∧
      (w.getattro s (w.typeOf s v) = .null →
        (∀ g, w.getattr s (w.typeOf s v) = some g →
          (∀ x, w.utf8 name = .error x → F w s v name = (s, .error x)) ∧
          (∀ t, w.utf8 name = .ok t → WithContext w v name (lift (g s v t)) (F w s v name))) ∧
        (w.getattr s (w.typeOf s v) = none →
          F w s v name = (s, .error (missingErr w s (w.typeOf s v) v name)))))

def ObjectGetAttrAny : Prop := GetAttrSpec pyObjectGetAttr

/-- `PyObject_GetOptionalAttr(v, name, &result)`: 1 with the value (`.ok (some r)`), 0 for a
missing attribute, with no exception left (`.ok none`), or -1 with an exception. A name that is
not a `str` raises. The generic slot is run with `suppress`; the type and module slots are asked
not to raise for a missing name; after any other `tp_getattro`, or `tp_getattr`, an
`AttributeError` (subclasses included, from the type slot too) is dropped and gives 0, and any
other exception is passed on; a type with neither slot gives 0. -/
def GetOptionalAttrSpec (F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → Ref α → Res σ α (Option (Ref α))) : Prop :=
  ∀ (σ α : Type) (w : AWorld σ α) (s : σ) (v name : Ref α),
    (w.isStr name = false → F w s v name =
      (s, .error { cls := "TypeError", msg := s!"attribute name must be string, not '{trunc 200 (w.tpName s (w.typeOf s name))}'" })) ∧
    (w.isStr name = true →
      (w.getattro s (w.typeOf s v) = .generic →
        F w s v name = genericGetAttrWithDict w s v name none true) ∧
      (w.getattro s (w.typeOf s v) = .type →
        (∀ s1 o, w.typeGetSup s v name = (s1, .ok o) → F w s v name = (s1, .ok o)) ∧
        (∀ s1 x, w.typeGetSup s v name = (s1, .error x) → x.attrErr = true → F w s v name = (s1, .ok none)) ∧
        (∀ s1 x, w.typeGetSup s v name = (s1, .error x) → x.attrErr = false → F w s v name = (s1, .error x))) ∧
      (w.getattro s (w.typeOf s v) = .module → F w s v name = w.moduleGetSup s v name) ∧
      (∀ f, w.getattro s (w.typeOf s v) = .other f → Handed true (f s v name) (F w s v name)) ∧
      (w.getattro s (w.typeOf s v) = .null →
        (∀ g, w.getattr s (w.typeOf s v) = some g →
          (∀ x, w.utf8 name = .error x → F w s v name = (s, .error x)) ∧
          (∀ t, w.utf8 name = .ok t → Handed true (g s v t) (F w s v name))) ∧
        (w.getattr s (w.typeOf s v) = none → F w s v name = (s, .ok none))))

def ObjectGetOptionalAttrAny : Prop := GetOptionalAttrSpec pyObjectGetOptionalAttr

/-- :1338-1340 as a function of the result so far. -/
def ctxOf (w : AWorld σ α) (v name : Ref α) : Res σ α (Option (Ref α)) → Res σ α (Option (Ref α))
  | (s, .ok r) => (s, .ok r)
  | (s, .error x) => ((setContext w s x v name).1, .error (setContext w s x v name).2)

theorem withContext_ctxOf (w : AWorld σ α) (v name : Ref α) (r : Res σ α (Option (Ref α))) :
    WithContext w v name r (ctxOf w v name r) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro s o rfl; rfl
  · rintro s x rfl h
    have : setContext w s x v name = (s, x) := by
      unfold setContext
      rcases h with h | h | h
      · simp [h]
      · cases h1 : x.attrErr <;> simp [Option.isSome_iff_ne_none.mpr h]
      · cases h1 : x.attrErr <;> simp [Option.isSome_iff_ne_none.mpr h]
    simp [ctxOf, this]
  · rintro s x rfl h1 h2 h3
    refine ⟨fun h => ?_, fun h => ⟨fun s1 y hy => ?_, fun s1 x1 hx => ⟨fun h' s2 => ⟨fun y hy => ?_, fun x2 hy => ?_⟩, fun h' => ?_⟩⟩⟩
    · simp [ctxOf, setContext, setExcField, h1, h2, h3, h]
    · simp [ctxOf, setContext, setExcField, h1, h2, h3, h, hy]
    · simp [ctxOf, setContext, setExcField, h1, h2, h3, h, hx, h', hy]
    · simp [ctxOf, setContext, setExcField, h1, h2, h3, h, hx, h', hy]
    · simp [ctxOf, setContext, setExcField, h1, h2, h3, h, hx, h']

theorem withContext_unique {w : AWorld σ α} {v name : Ref α} {r a b : Res σ α (Option (Ref α))}
    (ha : WithContext w v name r a) (hb : WithContext w v name r b) : a = b := by
  rcases r with ⟨s, x | o⟩
  · by_cases h : x.attrErr = false ∨ x.name ≠ none ∨ x.obj ≠ none
    · rw [ha.2.1 _ _ rfl h, hb.2.1 _ _ rfl h]
    · have h1 : x.attrErr = true := by cases e : x.attrErr <;> simp_all
      have h2 : x.name = none := Classical.byContradiction fun c => h (.inr (.inl c))
      have h3 : x.obj = none := Classical.byContradiction fun c => h (.inr (.inr c))
      obtain ⟨a1, a2⟩ := ha.2.2 _ _ rfl h1 h2 h3
      obtain ⟨b1, b2⟩ := hb.2.2 _ _ rfl h1 h2 h3
      cases hh : x.hooked with
      | false => rw [a1 hh, b1 hh]
      | true =>
        obtain ⟨a1, a2⟩ := a2 hh
        obtain ⟨b1, b2⟩ := b2 hh
        rcases e : w.excSetattr s x .name name with ⟨s1, y | x1⟩
        · rw [a1 _ _ e, b1 _ _ e]
        · obtain ⟨a3, a4⟩ := a2 _ _ e
          obtain ⟨b3, b4⟩ := b2 _ _ e
          cases h' : x1.hooked with
          | false => rw [a4 h', b4 h']
          | true =>
            rcases e' : w.excSetattr s1 x1 .obj v with ⟨s2, y | x2⟩
            · rw [(a3 h' s2).1 _ e', (b3 h' s2).1 _ e']
            · rw [(a3 h' s2).2 _ e', (b3 h' s2).2 _ e']
  · rw [ha.1 _ _ rfl, hb.1 _ _ rfl]

theorem suppressed_false (r : Res σ α (Ref α)) : suppressed false r = lift r := by
  rcases r with ⟨s, x | v⟩ <;> rfl

theorem getAttr_ctx (w : AWorld σ α) (s : σ) (v name : Ref α) (h : w.isStr name = true) :
    pyObjectGetAttr w s v name =
      match callGetattro w s v name (w.getattro s (w.typeOf s v)) with
      | some r => ctxOf w v name r
      | none =>
        match w.getattr s (w.typeOf s v) with
        | some g =>
          match w.utf8 name with
          | .error x => (s, .error x)
          | .ok str => ctxOf w v name (suppressed false (g s v str))
        | none => ctxOf w v name (s, .error (noAttrErr w s (w.typeOf s v) name)) := by
  unfold pyObjectGetAttr
  simp only [h, Bool.not_true, Bool.false_eq_true, ite_false]
  cases callGetattro w s v name (w.getattro s (w.typeOf s v)) with
  | some r => rcases r with ⟨s, x | o⟩ <;> rfl
  | none =>
    simp only []
    cases w.getattr s (w.typeOf s v) with
    | none => rfl
    | some g =>
      cases w.utf8 name with
      | error x => rfl
      | ok t =>
        simp only []
        rcases suppressed false (g s v t) with ⟨s, x | o⟩ <;> rfl

/-- Without `suppress` a `NULL` always comes with an exception. -/
theorem generic_ne_null (w : AWorld σ α) (s s' : σ) (obj name : Ref α) (dict : Option (Ref α)) :
    genericGetAttrWithDict w s obj name dict false ≠ (s', .ok none) := by
  have hs : ∀ (r : Res σ α (Ref α)), suppressed false r ≠ (s', .ok none) := by
    rintro ⟨s, x | v⟩ <;> simp [suppressed]
  obtain ⟨b0, b⟩ := objectGenericGetAttrAny_proven σ α w s obj name dict false
  cases h0 : w.isStr name with
  | false => intro h; have := (b0 h0).symm.trans h; simp at this
  | true =>
    obtain ⟨b1, b⟩ := b h0
    rcases h1 : w.ready s (w.typeOf s obj) with ⟨s1, _ | x⟩
    case some => intro h; have := (b1 _ _ h1).symm.trans h; simp at this
    rcases h2 : w.lookup s1 (w.typeOf s obj) name with ⟨s2, descr⟩
    by_cases hd : ∀ d, descr = some d → w.descrGet s2 (w.typeOf s2 d) = none ∨ w.descrSet s2 (w.typeOf s2 d) = false
    · obtain ⟨s3, r, hi⟩ := inInstance_total w s2 (w.typeOf s obj) obj name dict
      rw [generic_inst w s s1 s2 s3 obj name dict descr false r h0 h1 h2 hd hi]
      cases r with
      | found r => simp [genericTail]
      | noDict x => simp [genericTail]
      | raised x => simp [genericTail]
      | missing =>
        unfold genericTail
        split
        · exact hs _
        · simp
        · simp
    · simp only [Classical.not_forall, not_or] at hd
      obtain ⟨d, h, hg, hc⟩ := hd
      obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hg
      have := handed_unique ((b _ _ _ h1 h2).1 d f h hf (by simpa using hc)) (handed_suppressed false _)
      intro h; exact hs _ (this.symm.trans h)

theorem ctxOf_ne_null (w : AWorld σ α) (v name : Ref α) (r : Res σ α (Option (Ref α))) (s' : σ)
    (h : ∀ s', r ≠ (s', .ok none)) : ctxOf w v name r ≠ (s', .ok none) := by
  rcases r with ⟨s, x | o⟩
  · simp [ctxOf]
  · intro e; exact h s' e

theorem objectGetAttrAny_proven : ObjectGetAttrAny := by
  intro σ α w s v name
  have hl : ∀ (r : Res σ α (Ref α)) s', lift r ≠ (s', .ok none) := by
    rintro ⟨s, x | v⟩ s' <;> simp [lift, Except.map]
  refine ⟨fun h => by simp [pyObjectGetAttr, h, nameTypeErr, typeErr], ?_, fun h => ?_⟩
  · intro s'
    cases h : w.isStr name with
    | false => simp [pyObjectGetAttr, h]
    | true =>
      simp only [getAttr_ctx w s v name h]
      cases w.getattro s (w.typeOf s v) with
      | generic => exact ctxOf_ne_null _ _ _ _ _ fun _ => generic_ne_null _ _ _ _ _ _
      | type => simp only [callGetattro, suppressed_false]; exact ctxOf_ne_null _ _ _ _ _ (hl _)
      | module => simp only [callGetattro, suppressed_false]; exact ctxOf_ne_null _ _ _ _ _ (hl _)
      | other f => simp only [callGetattro, suppressed_false]; exact ctxOf_ne_null _ _ _ _ _ (hl _)
      | null =>
        simp only [callGetattro]
        cases w.getattr s (w.typeOf s v) with
        | none => simp [ctxOf]
        | some g =>
          cases w.utf8 name with
          | error x => simp
          | ok t => simp only [suppressed_false]; exact ctxOf_ne_null _ _ _ _ _ (hl _)
  · simp only [getAttr_ctx w s v name h]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e; simp only [e, callGetattro]; exact withContext_ctxOf _ _ _ _
    · intro e; simp only [e, callGetattro, suppressed_false]; exact withContext_ctxOf _ _ _ _
    · intro e; simp only [e, callGetattro, suppressed_false]; exact withContext_ctxOf _ _ _ _
    · intro f e; simp only [e, callGetattro, suppressed_false]; exact withContext_ctxOf _ _ _ _
    · intro e
      simp only [e, callGetattro]
      refine ⟨fun g hg => ⟨fun x hx => ?_, fun t ht => ?_⟩, fun hg => ?_⟩
      · simp only [hg, hx]
      · simp only [hg, ht, suppressed_false]; exact withContext_ctxOf _ _ _ _
      · simp only [hg, ctxOf, setContext_noAttrErr]

theorem getAttr_unique {F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → Ref α → Res σ α (Option (Ref α))}
    (hF : GetAttrSpec F) {σ α : Type} (w : AWorld σ α) (s : σ) (v name : Ref α) :
    F w s v name = pyObjectGetAttr w s v name := by
  obtain ⟨a0, -, a⟩ := hF σ α w s v name
  obtain ⟨b0, -, b⟩ := objectGetAttrAny_proven σ α w s v name
  cases h : w.isStr name with
  | false => exact (a0 h).trans (b0 h).symm
  | true =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := a h
    obtain ⟨b1, b2, b3, b4, b5⟩ := b h
    cases e : w.getattro s (w.typeOf s v) with
    | generic => exact withContext_unique (a1 e) (b1 e)
    | type => exact withContext_unique (a2 e) (b2 e)
    | module => exact withContext_unique (a3 e) (b3 e)
    | other f => exact withContext_unique (a4 f e) (b4 f e)
    | null =>
      cases hg : w.getattr s (w.typeOf s v) with
      | none => exact ((a5 e).2 hg).trans ((b5 e).2 hg).symm
      | some g =>
        cases hu : w.utf8 name with
        | error x => exact (((a5 e).1 g hg).1 x hu).trans (((b5 e).1 g hg).1 x hu).symm
        | ok t => exact withContext_unique (((a5 e).1 g hg).2 t hu) (((b5 e).1 g hg).2 t hu)

theorem objectGetOptionalAttrAny_proven : ObjectGetOptionalAttrAny := by
  intro σ α w s v name
  have hh : ∀ r : Res σ α (Ref α), Handed true r (match r with
      | (s, .ok r) => (s, .ok (some r))
      | (s, .error x) => if !x.attrErr then (s, .error x) else (s, .ok none)) := by
    rintro ⟨s, x | v⟩
    · refine ⟨by simp, ?_, ?_⟩
      · rintro _ _ ⟨⟩ _ h; simp [h]
      · rintro _ _ ⟨⟩ h; simp at h; simp [h]
    · refine ⟨?_, by simp, by simp⟩
      rintro _ _ ⟨⟩; rfl
  refine ⟨fun h => by simp [pyObjectGetOptionalAttr, h, nameTypeErr, typeErr], fun h => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro e; simp [pyObjectGetOptionalAttr, h, e]
  · intro e
    refine ⟨?_, ?_, ?_⟩
    · intro s1 o he; cases o <;> simp [pyObjectGetOptionalAttr, h, e, he]
    · intro s1 x he hx; simp [pyObjectGetOptionalAttr, h, e, he, hx]
    · intro s1 x he hx; simp [pyObjectGetOptionalAttr, h, e, he, hx]
  · intro e; simp [pyObjectGetOptionalAttr, h, e]
  · intro f e
    simp only [pyObjectGetOptionalAttr, h, e, Bool.not_true, Bool.false_eq_true, ite_false]; exact hh _
  · intro e
    refine ⟨fun g hg => ⟨fun x hx => by simp [pyObjectGetOptionalAttr, h, e, hg, hx], fun t ht => ?_⟩,
      fun hg => by simp [pyObjectGetOptionalAttr, h, e, hg]⟩
    simp only [pyObjectGetOptionalAttr, h, e, hg, ht, Bool.not_true, Bool.false_eq_true, ite_false]
    exact hh _

theorem getOptionalAttr_unique {F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → Ref α → Res σ α (Option (Ref α))}
    (hF : GetOptionalAttrSpec F) {σ α : Type} (w : AWorld σ α) (s : σ) (v name : Ref α) :
    F w s v name = pyObjectGetOptionalAttr w s v name := by
  obtain ⟨a0, a⟩ := hF σ α w s v name
  obtain ⟨b0, b⟩ := objectGetOptionalAttrAny_proven σ α w s v name
  cases h : w.isStr name with
  | false => exact (a0 h).trans (b0 h).symm
  | true =>
    obtain ⟨a1, a2, a3, a4, a5⟩ := a h
    obtain ⟨b1, b2, b3, b4, b5⟩ := b h
    cases e : w.getattro s (w.typeOf s v) with
    | generic => exact (a1 e).trans (b1 e).symm
    | type =>
      rcases ht : w.typeGetSup s v name with ⟨s1, x | o⟩
      · cases hx : x.attrErr with
        | false => exact ((a2 e).2.2 _ _ ht hx).trans ((b2 e).2.2 _ _ ht hx).symm
        | true => exact ((a2 e).2.1 _ _ ht hx).trans ((b2 e).2.1 _ _ ht hx).symm
      · exact ((a2 e).1 _ _ ht).trans ((b2 e).1 _ _ ht).symm
    | module => exact (a3 e).trans (b3 e).symm
    | other f => exact handed_unique (a4 f e) (b4 f e)
    | null =>
      cases hg : w.getattr s (w.typeOf s v) with
      | none => exact ((a5 e).2 hg).trans ((b5 e).2 hg).symm
      | some g =>
        cases hu : w.utf8 name with
        | error x => exact (((a5 e).1 g hg).1 x hu).trans (((b5 e).1 g hg).1 x hu).symm
        | ok t => exact handed_unique (((a5 e).1 g hg).2 t hu) (((b5 e).1 g hg).2 t hu)

/-! ## `_PyObject_GetDictPtr` -/

/-- `_PyObject_GetDictPtr(obj)`: the place of the object's dict pointer, or `NULL`, and never an
exception. For a type without a managed dict it is `obj + tp_dictoffset`, counted from the end of
the object (its size rounded up to a multiple of 8) when the offset is negative, and `NULL` for
offset 0. For a managed dict it is the managed slot; when that is still empty and the type has
inline values the dict is made first, and a failure to make it is dropped and gives `NULL`. -/
def GetDictPtrSpec (F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → σ × Option DictSlot) : Prop :=
  ∀ (σ α : Type) (w : AWorld σ α) (s : σ) (obj : Ref α),
    (w.managedDict s (w.typeOf s obj) = false →
      (w.dictoffset s (w.typeOf s obj) = 0 → F w s obj = (s, none)) ∧
      (w.dictoffset s (w.typeOf s obj) > 0 → F w s obj = (s, some (.at (w.dictoffset s (w.typeOf s obj))))) ∧
      (w.dictoffset s (w.typeOf s obj) < 0 →
        ∀ size : Int, size % 8 = 0 →
          w.basicsize s (w.typeOf s obj) + (w.obSize s obj).natAbs * w.itemsize s (w.typeOf s obj) ≤ size →
          size < w.basicsize s (w.typeOf s obj) + (w.obSize s obj).natAbs * w.itemsize s (w.typeOf s obj) + 8 →
          F w s obj = (s, some (.at (size + w.dictoffset s (w.typeOf s obj)))))) ∧
    (w.managedDict s (w.typeOf s obj) = true →
      (w.slotRead s obj .managed ≠ none ∨ w.inlineValues s (w.typeOf s obj) = false → F w s obj = (s, some .managed)) ∧
      (w.slotRead s obj .managed = none → w.inlineValues s (w.typeOf s obj) = true →
        (∀ s1 d, w.materialize s obj = (s1, .ok d) → F w s obj = (s1, some .managed)) ∧
        (∀ s1 x, w.materialize s obj = (s1, .error x) → F w s obj = (s1, none))))

def ObjectGetDictPtrAny : Prop := GetDictPtrSpec getDictPtr

theorem objectGetDictPtrAny_proven : ObjectGetDictPtrAny := by
  intro σ α w s obj
  refine ⟨fun h => ⟨fun h1 => ?_, fun h1 => ?_, fun h1 size h2 h3 h4 => ?_⟩, fun h => ⟨fun h1 => ?_, fun h1 h2 => ⟨fun s1 d h3 => ?_, fun s1 d h3 => ?_⟩⟩⟩
  · simp [getDictPtr, computedDictPointer, h, h1]
  · have a : ¬ w.dictoffset s (w.typeOf s obj) = 0 := by omega
    have b : ¬ w.dictoffset s (w.typeOf s obj) < 0 := by omega
    simp [getDictPtr, computedDictPointer, h, a, b]
  · have a : ¬ w.dictoffset s (w.typeOf s obj) = 0 := by omega
    have e : (if w.obSize s obj < 0 then -w.obSize s obj else w.obSize s obj) = ((w.obSize s obj).natAbs : Int) := by
      split <;> omega
    simp only [getDictPtr, computedDictPointer, h, a, h1, e, Bool.not_false, ite_true, ite_false, Prod.mk.injEq, true_and,
      Option.some.injEq, DictSlot.at.injEq]
    generalize ((w.obSize s obj).natAbs : Int) * w.itemsize s (w.typeOf s obj) = m at *
    omega
  · rcases h1 with h1 | h1
    · obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp h1
      simp [getDictPtr, h, hd]
    · cases hd : w.slotRead s obj .managed <;> simp [getDictPtr, h, hd, h1]
  · simp [getDictPtr, h, h1, h2, h3]
  · simp [getDictPtr, h, h1, h2, h3]

theorem getDictPtr_unique {F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → σ × Option DictSlot}
    (hF : GetDictPtrSpec F) {σ α : Type} (w : AWorld σ α) (s : σ) (obj : Ref α) :
    F w s obj = getDictPtr w s obj := by
  obtain ⟨a1, a2⟩ := hF σ α w s obj
  obtain ⟨b1, b2⟩ := objectGetDictPtrAny_proven σ α w s obj
  cases h : w.managedDict s (w.typeOf s obj) with
  | false =>
    obtain ⟨a1, a2, a3⟩ := a1 h
    obtain ⟨b1, b2, b3⟩ := b1 h
    by_cases h1 : w.dictoffset s (w.typeOf s obj) = 0
    · exact (a1 h1).trans (b1 h1).symm
    · by_cases h2 : w.dictoffset s (w.typeOf s obj) > 0
      · exact (a2 h2).trans (b2 h2).symm
      · have h3 : w.dictoffset s (w.typeOf s obj) < 0 := by omega
        have e := fun h4 h5 h6 => (a3 h3 ((w.basicsize s (w.typeOf s obj) + (w.obSize s obj).natAbs * w.itemsize s (w.typeOf s obj) + 7) / 8 * 8) h4 h5 h6).trans (b3 h3 _ h4 h5 h6).symm
        generalize w.basicsize s (w.typeOf s obj) + (w.obSize s obj).natAbs * w.itemsize s (w.typeOf s obj) = m at e
        exact e (by omega) (by omega) (by omega)
  | true =>
    obtain ⟨a1, a2⟩ := a2 h
    obtain ⟨b1, b2⟩ := b2 h
    by_cases h1 : w.slotRead s obj .managed ≠ none ∨ w.inlineValues s (w.typeOf s obj) = false
    · exact (a1 h1).trans (b1 h1).symm
    · have h2 : w.slotRead s obj .managed = none := Classical.byContradiction fun c => h1 (.inl c)
      have h3 : w.inlineValues s (w.typeOf s obj) = true := by
        cases e : w.inlineValues s (w.typeOf s obj) <;> simp_all
      rcases e : w.materialize s obj with ⟨s1, x | d⟩
      · exact ((a2 h2 h3).2 _ _ e).trans ((b2 h2 h3).2 _ _ e).symm
      · exact ((a2 h2 h3).1 _ _ e).trans ((b2 h2 h3).1 _ _ e).symm

end PyLean.TypeObj.ObjProto
