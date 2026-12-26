import PyLean.TypeObj.ObjAttrProps

/-!
`_PyObject_GetMethod` and its twin `_PyObject_GetMethodStackRef` (`Objects/object.c`, 3.15.2):
one specification of the lookup, `MethodLookup`, instantiated with what each function returns and
with what each does with a descriptor found last, which is where the bodies differ.
-/

namespace PyLean.TypeObj.ObjProto

open PyLean PyLean.TypeObj

variable {σ α ω : Type}

abbrev DescrGet (σ α : Type) := σ → Ref α → Ref α → Ref α → Res σ α (Ref α)

/-- The lookup of `name` as a method of `obj`; `out` is the state and what is returned. `val` is
what is returned for an ordinary value or an exception, `meth d` for the method descriptor `d`
found in the type, and `late s d f out` what happens in the state `s` to a descriptor `d` that is
neither a method descriptor nor a data descriptor, whose `__get__` is `f`, once the instance does
not have the name. In order:
* a failing `PyType_Ready` is passed on;
* when `tp_getattro` is not the generic one, or the name is not an exact `str`, the value is that
  of `PyObject_GetAttr`, or its exception;
* a data descriptor found in the type is called, and the instance is not looked at;
* a value found in the instance is returned, whatever the type has, and an exception of that
  lookup is passed on (an `AttributeError` too);
* then a method descriptor of the type is returned uncalled, another descriptor goes to `late`,
  and anything else is an ordinary value;
* a name found nowhere raises the `AttributeError` with `name` and `obj` set. -/
def MethodLookup (w : AWorld σ α) (s : σ) (obj name : Ref α) (val : Except (Exn α) (Ref α) → ω)
    (meth : Ref α → ω) (late : σ → Ref α → DescrGet σ α → σ × ω → Prop) (out : σ × ω) : Prop :=
  (∀ s1 x, w.ready s (w.typeOf s obj) = (s1, some x) → out = (s1, val (.error x))) ∧
  ∀ s1, w.ready s (w.typeOf s obj) = (s1, none) →
    (w.getattro s1 (w.typeOf s obj) ≠ .generic ∨ w.isStrExact name = false →
      (∀ s2 r, pyObjectGetAttr w s1 obj name = (s2, .ok (some r)) → out = (s2, val (.ok r))) ∧
      (∀ s2 x, pyObjectGetAttr w s1 obj name = (s2, .error x) → out = (s2, val (.error x)))) ∧
    (w.getattro s1 (w.typeOf s obj) = .generic → w.isStrExact name = true →
      ∀ s2 descr, w.lookup s1 (w.typeOf s obj) name = (s2, descr) →
        (∀ d f, descr = some d → w.methodDescr s2 (w.typeOf s2 d) = false →
          w.descrGet s2 (w.typeOf s2 d) = some f → w.descrSet s2 (w.typeOf s2 d) = true →
          ∀ s3 r, f s2 d obj (w.typeOf s2 obj) = (s3, r) → out = (s3, val r)) ∧
        ((∀ d, descr = some d → w.methodDescr s2 (w.typeOf s2 d) = true ∨
            w.descrGet s2 (w.typeOf s2 d) = none ∨ w.descrSet s2 (w.typeOf s2 d) = false) →
          ∀ s3 a, InInstanceM w s2 (w.typeOf s obj) obj name s3 a →
            (∀ r, a = .found r → out = (s3, val (.ok r))) ∧
            (∀ x, a = .raised x → out = (s3, val (.error x))) ∧
            (a = .missing →
              (∀ d, descr = some d → w.methodDescr s2 (w.typeOf s2 d) = true → out = (s3, meth d)) ∧
              (∀ d f, descr = some d → w.methodDescr s2 (w.typeOf s2 d) = false →
                w.descrGet s2 (w.typeOf s2 d) = some f → late s3 d f out) ∧
              (∀ d, descr = some d → w.methodDescr s2 (w.typeOf s2 d) = false →
                w.descrGet s2 (w.typeOf s2 d) = none → out = (s3, val (.ok d))) ∧
              (descr = none → out = (s3, val (.error (missingErr w s3 (w.typeOf s obj) obj name)))))))

/-- What `_PyObject_GetMethod` returns for a value or an exception: 0 both times. -/
def gmVal : Except (Exn α) (Ref α) → GM α
  | .ok r => { code := 0, method := some r }
  | .error x => { code := 0, method := none, exc := some x }

/-- `_PyObject_GetMethod(obj, name, &method)`: 1 with the descriptor for a method descriptor of
the type (unbound), and otherwise 0 with the value, or 0 with `NULL` and an exception, as
`MethodLookup` says. A descriptor found last is called with the object and its type of then. -/
def GetMethodSpec (F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → Ref α → σ × GM α) : Prop :=
  ∀ (σ α : Type) (w : AWorld σ α) (s : σ) (obj name : Ref α),
    MethodLookup w s obj name gmVal (fun d => { code := 1, method := some d })
      (fun s3 d f out => ∀ s4 r, f s3 d obj (w.typeOf s3 obj) = (s4, r) → out = (s4, gmVal r))
      (F w s obj name)

/-- What `_PyObject_GetMethodStackRef` leaves for a value (0) or an exception (-1): `*self` is
cleared both times. -/
def gmsVal : Except (Exn α) (Ref α) → GMS α
  | .ok r => { code := 0, self := none, method := some r }
  | .error x => { code := -1, self := none, method := none, exc := some x }

/-- `_PyObject_GetMethodStackRef(ts, &self, name, &method)`: 1 with the descriptor and `*self`
kept for a method descriptor of the type; 0 with the value, or -1 with an exception, and `*self`
cleared otherwise, as `MethodLookup` says. A descriptor found last is not called when it is an
exact `classmethod` (1 with the wrapped callable, and `*self` is the type) or an exact
`staticmethod` (0 with the wrapped callable); any other is called with the object and the type
the object had at the start. -/
def GetMethodStackRefSpec (F : ∀ {σ α : Type} [DecidableEq α], AWorld σ α → σ → Ref α → Ref α → σ × GMS α) : Prop :=
  ∀ (σ α : Type) [DecidableEq α] (w : AWorld σ α) (s : σ) (obj name : Ref α),
    MethodLookup w s obj name gmsVal (fun d => { code := 1, self := some obj, method := some d })
      (fun s3 d f out =>
        (w.typeOf s3 d = w.classmethodT →
          out = (s3, { code := 1, self := some (w.typeOf s obj), method := some (w.wrapped s3 d) })) ∧
        (w.typeOf s3 d ≠ w.classmethodT → w.typeOf s3 d = w.staticmethodT →
          out = (s3, { code := 0, self := none, method := some (w.wrapped s3 d) })) ∧
        (w.typeOf s3 d ≠ w.classmethodT → w.typeOf s3 d ≠ w.staticmethodT →
          ∀ s4 r, f s3 d obj (w.typeOf s obj) = (s4, r) → out = (s4, gmsVal r)))
      (F w s obj name)

def ObjectGetMethodAny : Prop := GetMethodSpec getMethod
def ObjectGetMethodStackRefAny : Prop := GetMethodStackRefSpec getMethodStackRef

/-- The common tree of the two mirrors. -/
def methodTree (w : AWorld σ α) (s : σ) (obj name : Ref α) (val : Except (Exn α) (Ref α) → ω)
    (meth : Ref α → ω) (late : σ → Ref α → DescrGet σ α → σ × ω) (null : ω) : σ × ω :=
  let tp := w.typeOf s obj
  match w.ready s tp with
  | (s, some x) => (s, val (.error x))
  | (s, none) =>
  if !isGeneric (w.getattro s tp) || !w.isStrExact name then
    match pyObjectGetAttr w s obj name with
    | (s, .ok (some r)) => (s, val (.ok r))
    | (s, .ok none) => (s, null)
    | (s, .error x) => (s, val (.error x))
  else
  match w.lookup s tp name with
  | (s, none) =>
    match methodDict w s tp obj name with
    | .inl attr => (s, val (.ok attr))
    | .inr dict => tail s tp dict none
  | (s, some d) =>
    if w.methodDescr s (w.typeOf s d) then
      match methodDict w s tp obj name with
      | .inl attr => (s, val (.ok attr))
      | .inr dict => tail s tp dict (some (fun s => (s, meth d)))
    else
      match w.descrGet s (w.typeOf s d) with
      | none =>
        match methodDict w s tp obj name with
        | .inl attr => (s, val (.ok attr))
        | .inr dict => tail s tp dict (some (fun s => (s, val (.ok d))))
      | some f =>
        if w.descrSet s (w.typeOf s d) then
          match f s d obj (w.typeOf s obj) with
          | (s, r) => (s, val r)
        else
          match methodDict w s tp obj name with
          | .inl attr => (s, val (.ok attr))
          | .inr dict => tail s tp dict (some (fun s => late s d f))
where
  tail (s : σ) (tp : Ref α) (dict : Option (Ref α)) (found : Option (σ → σ × ω)) : σ × ω :=
    let last := fun s => match found with
      | some k => k s
      | none => (s, val (.error (missingErr w s tp obj name)))
    match dict with
    | none => last s
    | some d =>
      match w.dictGet s d name with
      | (s, .ok (some r)) => (s, val (.ok r))
      | (s, .ok none) => last s
      | (s, .error x) => (s, val (.error x))

theorem gmCall_lift (r : Res σ α (Ref α)) : gmCall (lift r) = (r.1, gmVal r.2) := by
  rcases r with ⟨s, x | v⟩ <;> rfl

theorem gmsCall_lift (r : Res σ α (Ref α)) : gmsCall (lift r) = (r.1, gmsVal r.2) := by
  rcases r with ⟨s, x | v⟩ <;> rfl

theorem getMethod_tree (w : AWorld σ α) (s : σ) (obj name : Ref α) :
    getMethod w s obj name = methodTree w s obj name gmVal (fun d => { code := 1, method := some d })
      (fun s d f => ((f s d obj (w.typeOf s obj)).1, gmVal (f s d obj (w.typeOf s obj)).2))
      { code := 0, method := none } := by
  unfold getMethod methodTree
  dsimp only
  rcases w.ready s (w.typeOf s obj) with ⟨s1, _ | x⟩
  case some => rfl
  simp only []
  split
  · rcases pyObjectGetAttr w s1 obj name with ⟨s2, x | _ | r⟩ <;> rfl
  rcases hl : w.lookup s1 (w.typeOf s obj) name with ⟨s2, _ | d⟩
  · simp only [hl, Option.bind_none, Bool.false_eq_true, ite_false, setContext_noAttrErr]
    cases methodDict w s2 (w.typeOf s obj) obj name with
    | inl a => rfl
    | inr dict =>
      cases dict with
      | none => rfl
      | some d => rcases h : w.dictGet s2 d name with ⟨s3, x | _ | r⟩ <;> simp only [methodTree.tail, h] <;> rfl
  · simp only [hl, Option.bind_some]
    cases hm : w.methodDescr s2 (w.typeOf s2 d) with
    | true =>
      simp only [ite_true]
      cases methodDict w s2 (w.typeOf s obj) obj name with
      | inl a => rfl
      | inr dict =>
        cases dict with
        | none => rfl
        | some d => rcases h : w.dictGet s2 d name with ⟨s3, x | _ | r⟩ <;> simp only [methodTree.tail, h] <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hg : w.descrGet s2 (w.typeOf s2 d) with
      | none =>
        simp only []
        cases methodDict w s2 (w.typeOf s obj) obj name with
        | inl a => rfl
        | inr dict =>
          cases dict with
          | none => rfl
          | some d => rcases h : w.dictGet s2 d name with ⟨s3, x | _ | r⟩ <;> simp only [methodTree.tail, h] <;> rfl
      | some f =>
        cases hs : w.descrSet s2 (w.typeOf s2 d) with
        | true => simp only [ite_true, suppressed_false, gmCall_lift]
        | false =>
          simp only [Bool.false_eq_true, ite_false, suppressed_false, gmCall_lift]
          cases methodDict w s2 (w.typeOf s obj) obj name with
          | inl a => rfl
          | inr dict =>
            cases dict with
            | none => rfl
            | some d => rcases h : w.dictGet s2 d name with ⟨s3, x | _ | r⟩ <;> simp only [methodTree.tail, h, gmVal]

/-- `late` of `_PyObject_GetMethodStackRef`. -/
def lateS [DecidableEq α] (w : AWorld σ α) (tp obj : Ref α) (s : σ) (d : Ref α) (f : DescrGet σ α) :
    σ × GMS α :=
  if w.typeOf s d = w.classmethodT then
    (s, { code := 1, self := some tp, method := some (w.wrapped s d) })
  else if w.typeOf s d = w.staticmethodT then
    (s, { code := 0, self := none, method := some (w.wrapped s d) })
  else ((f s d obj tp).1, gmsVal (f s d obj tp).2)

theorem getMethodStackRef_tree [DecidableEq α] (w : AWorld σ α) (s : σ) (obj name : Ref α) :
    getMethodStackRef w s obj name = methodTree w s obj name gmsVal
      (fun d => { code := 1, self := some obj, method := some d })
      (lateS w (w.typeOf s obj) obj) { code := -1, self := none, method := none } := by
  unfold getMethodStackRef methodTree
  dsimp only
  rcases w.ready s (w.typeOf s obj) with ⟨s1, _ | x⟩
  case some => rfl
  simp only []
  split
  · rcases pyObjectGetAttr w s1 obj name with ⟨s2, x | _ | r⟩ <;> rfl
  rcases hl : w.lookup s1 (w.typeOf s obj) name with ⟨s2, _ | d⟩
  · simp only [hl, Option.bind_none, Bool.false_eq_true, ite_false, setContext_noAttrErr]
    cases methodDict w s2 (w.typeOf s obj) obj name with
    | inl a => rfl
    | inr dict =>
      cases dict with
      | none => rfl
      | some d => rcases h : w.dictGet s2 d name with ⟨s3, x | _ | r⟩ <;> simp only [methodTree.tail, h] <;> rfl
  · simp only [hl, Option.bind_some]
    cases hm : w.methodDescr s2 (w.typeOf s2 d) with
    | true =>
      simp only [ite_true]
      cases methodDict w s2 (w.typeOf s obj) obj name with
      | inl a => rfl
      | inr dict =>
        cases dict with
        | none => rfl
        | some d => rcases h : w.dictGet s2 d name with ⟨s3, x | _ | r⟩ <;> simp only [methodTree.tail, h] <;> rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hg : w.descrGet s2 (w.typeOf s2 d) with
      | none =>
        simp only []
        cases methodDict w s2 (w.typeOf s obj) obj name with
        | inl a => rfl
        | inr dict =>
          cases dict with
          | none => rfl
          | some d => rcases h : w.dictGet s2 d name with ⟨s3, x | _ | r⟩ <;> simp only [methodTree.tail, h] <;> rfl
      | some f =>
        cases hs : w.descrSet s2 (w.typeOf s2 d) with
        | true => simp only [ite_true, suppressed_false, gmsCall_lift]
        | false =>
          simp only [Bool.false_eq_true, ite_false, suppressed_false, gmsCall_lift]
          cases methodDict w s2 (w.typeOf s obj) obj name with
          | inl a => rfl
          | inr dict =>
            cases dict with
            | none => rfl
            | some d => rcases h : w.dictGet s2 d name with ⟨s3, x | _ | r⟩ <;> simp only [methodTree.tail, h] <;> rfl

theorem inInstanceM_dict (w : AWorld σ α) (s s3 : σ) (tp obj name : Ref α) (a : Ans α)
    (hi : InInstanceM w s tp obj name s3 a) (val : Except (Exn α) (Ref α) → ω)
    (found : Option (σ → σ × ω)) :
    (match methodDict w s tp obj name with
    | .inl attr => (s, val (.ok attr))
    | .inr dict => methodTree.tail w obj name val s tp dict found) =
    match a with
    | .found r => (s3, val (.ok r))
    | .raised x | .noDict x => (s3, val (.error x))
    | .missing => match found with
      | some k => k s3
      | none => (s3, val (.error (missingErr w s3 tp obj name))) := by
  have held : (w.inlineValues s tp = true → w.tryInline s obj name = none) →
      methodDict w s tp obj name = .inr (heldDict w s tp obj) := by
    intro h
    unfold methodDict heldDict
    have e : (if w.inlineValues s tp then w.tryInline s obj name else none) = none := by
      split
      · next c => exact h c
      · rfl
    simp only [e]
    cases w.managedDict s tp
    · cases computedDictPointer w s obj <;> rfl
    · rfl
  cases hi with
  | inline r h1 h2 =>
    cases r <;> simp [methodDict, h1, h2, dictAns, methodTree.tail]
  | held d s' r h1 h2 h3 =>
    simp only [held h1, h2, methodTree.tail, h3]
    rcases r with x | _ | r <;> rfl
  | bare h1 h2 => simp only [held h1, h2, methodTree.tail]

theorem methodTree_spec (w : AWorld σ α) (s : σ) (obj name : Ref α) (val : Except (Exn α) (Ref α) → ω)
    (meth : Ref α → ω) (late : σ → Ref α → DescrGet σ α → σ × ω) (null : ω)
    (lateP : σ → Ref α → DescrGet σ α → σ × ω → Prop) (hl : ∀ s d f, lateP s d f (late s d f)) :
    MethodLookup w s obj name val meth lateP (methodTree w s obj name val meth late null) := by
  refine ⟨fun s1 x h => by simp [methodTree, h], fun s1 h => ⟨fun hc => ?_, fun hg he s2 descr h2 => ⟨?_, fun hd s3 a hi => ?_⟩⟩⟩
  · have c : (!isGeneric (w.getattro s1 (w.typeOf s obj)) || !w.isStrExact name) = true := by
      rcases hc with hc | hc
      · cases e : w.getattro s1 (w.typeOf s obj) <;> simp_all [isGeneric]
      · simp [hc]
    refine ⟨fun s2 r hr => ?_, fun s2 r hr => ?_⟩ <;> simp only [methodTree, h, c, ite_true, hr]
  · rintro d f rfl hm hf hs s3 r hr
    simp [methodTree, h, hg, isGeneric, he, h2, hm, hf, hs, hr]
  · have e := inInstanceM_dict w s2 s3 (w.typeOf s obj) obj name a hi val
    have : ∀ found, (match descr with
        | none => found = none
        | some d => if w.methodDescr s2 (w.typeOf s2 d) then found = some (fun s => (s, meth d))
          else match w.descrGet s2 (w.typeOf s2 d) with
            | none => found = some (fun s => (s, val (.ok d)))
            | some f => found = some (fun s => late s d f)) →
        methodTree w s obj name val meth late null = (match methodDict w s2 (w.typeOf s obj) obj name with
          | .inl attr => (s2, val (.ok attr))
          | .inr dict => methodTree.tail w obj name val s2 (w.typeOf s obj) dict found) := by
      intro found hfound
      unfold methodTree
      simp only [h, hg, he, isGeneric, h2, Bool.not_true, Bool.or_self, Bool.false_eq_true, ite_false]
      cases descr with
      | none => subst hfound; rfl
      | some d =>
        simp only []
        cases hm : w.methodDescr s2 (w.typeOf s2 d) with
        | true => simp only [hm, ite_true] at hfound; subst hfound; rfl
        | false =>
          simp only [hm, Bool.false_eq_true, ite_false] at hfound
          cases hf : w.descrGet s2 (w.typeOf s2 d) with
          | none => simp only [hf] at hfound; subst hfound; rfl
          | some f =>
            simp only [hf] at hfound
            subst hfound
            have hs : w.descrSet s2 (w.typeOf s2 d) = false := by
              rcases hd d rfl with c | c | c
              · simp [hm] at c
              · simp [hf] at c
              · exact c
            simp only [hs, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_⟩
    · rintro r rfl
      cases descr with
      | none => rw [this none rfl, e]
      | some d =>
        cases hm : w.methodDescr s2 (w.typeOf s2 d) with
        | true => rw [this (some _) (by simp only [hm, ite_true]; rfl), e]
        | false =>
          cases hf : w.descrGet s2 (w.typeOf s2 d) with
          | none => rw [this (some _) (by simp only [hm, hf, Bool.false_eq_true, ite_false]; rfl), e]
          | some f => rw [this (some _) (by simp only [hm, hf, Bool.false_eq_true, ite_false]; rfl), e]
    · rintro r rfl
      cases descr with
      | none => rw [this none rfl, e]
      | some d =>
        cases hm : w.methodDescr s2 (w.typeOf s2 d) with
        | true => rw [this (some _) (by simp only [hm, ite_true]; rfl), e]
        | false =>
          cases hf : w.descrGet s2 (w.typeOf s2 d) with
          | none => rw [this (some _) (by simp only [hm, hf, Bool.false_eq_true, ite_false]; rfl), e]
          | some f => rw [this (some _) (by simp only [hm, hf, Bool.false_eq_true, ite_false]; rfl), e]
    · rintro rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro d rfl hm
        rw [this (some _) (by simp only [hm, ite_true]; rfl), e]
      · rintro d f rfl hm hf
        rw [this (some _) (by simp only [hm, hf, Bool.false_eq_true, ite_false]; rfl), e]
        exact hl _ _ _
      · rintro d rfl hm hf
        rw [this (some _) (by simp only [hm, hf, Bool.false_eq_true, ite_false]; rfl), e]
      · rintro rfl
        rw [this none rfl, e]

theorem objectGetMethodAny_proven : ObjectGetMethodAny := by
  intro σ α w s obj name
  simp only [getMethod_tree]
  exact methodTree_spec _ _ _ _ _ _ _ _ _ fun s d f s4 r h => by simp only [h]

theorem objectGetMethodStackRefAny_proven : ObjectGetMethodStackRefAny := by
  intro σ α _ w s obj name
  simp only [getMethodStackRef_tree]
  refine methodTree_spec _ _ _ _ _ _ _ _ _ fun s d f => ⟨fun h => ?_, fun h h' => ?_, fun h h' s4 r hr => ?_⟩
  · simp only [lateS, h, ite_true]
  · rw [lateS, ite_eq_right h, ite_eq_left h']
  · simp only [lateS, h, h', hr, ite_false]

theorem methodLookup_unique {w : AWorld σ α} {s : σ} {obj name : Ref α}
    {val : Except (Exn α) (Ref α) → ω} {meth : Ref α → ω} {late : σ → Ref α → DescrGet σ α → σ × ω → Prop}
    (hl : ∀ s d f a b, late s d f a → late s d f b → a = b) {x y : σ × ω}
    (hx : MethodLookup w s obj name val meth late x) (hy : MethodLookup w s obj name val meth late y) :
    x = y := by
  rcases h1 : w.ready s (w.typeOf s obj) with ⟨s1, _ | e⟩
  case some => rw [hx.1 _ _ h1, hy.1 _ _ h1]
  obtain ⟨a1, a2⟩ := hx.2 _ h1
  obtain ⟨b1, b2⟩ := hy.2 _ h1
  by_cases hc : w.getattro s1 (w.typeOf s obj) ≠ .generic ∨ w.isStrExact name = false
  · rcases hr : pyObjectGetAttr w s1 obj name with ⟨s2, e | _ | r⟩
    · rw [(a1 hc).2 _ _ hr, (b1 hc).2 _ _ hr]
    · exact absurd hr ((objectGetAttrAny_proven σ α w s1 obj name).2.1 s2)
    · rw [(a1 hc).1 _ _ hr, (b1 hc).1 _ _ hr]
  · have hg : w.getattro s1 (w.typeOf s obj) = .generic := Classical.byContradiction fun c => hc (.inl c)
    have he : w.isStrExact name = true := (Bool.not_eq_false _).mp fun c => hc (.inr c)
    rcases h2 : w.lookup s1 (w.typeOf s obj) name with ⟨s2, descr⟩
    obtain ⟨a3, a4⟩ := a2 hg he _ _ h2
    obtain ⟨b3, b4⟩ := b2 hg he _ _ h2
    by_cases hd : ∀ d, descr = some d → w.methodDescr s2 (w.typeOf s2 d) = true ∨
            w.descrGet s2 (w.typeOf s2 d) = none ∨ w.descrSet s2 (w.typeOf s2 d) = false
    · obtain ⟨s3, r, hi⟩ := inInstanceM_total w s2 (w.typeOf s obj) obj name
      obtain ⟨a5, a6, a7⟩ := a4 hd _ _ hi
      obtain ⟨b5, b6, b7⟩ := b4 hd _ _ hi
      cases r with
      | found r => rw [a5 _ rfl, b5 _ rfl]
      | raised r => rw [a6 _ rfl, b6 _ rfl]
      | noDict x => 
        generalize hq : Ans.noDict x = q at hi
        cases hi with
        | inline r _ _ => cases r <;> simp [dictAns] at hq
        | held d _ r _ _ _ => rcases r with _ | _ | _ <;> simp [dictAns] at hq
        | bare _ _ => simp at hq
      | missing =>
        obtain ⟨a8, a9, a10, a11⟩ := a7 rfl
        obtain ⟨b8, b9, b10, b11⟩ := b7 rfl
        cases descr with
        | none => rw [a11 rfl, b11 rfl]
        | some d =>
          cases hm : w.methodDescr s2 (w.typeOf s2 d) with
          | true => rw [a8 _ rfl hm, b8 _ rfl hm]
          | false =>
            cases hf : w.descrGet s2 (w.typeOf s2 d) with
            | none => rw [a10 _ rfl hm hf, b10 _ rfl hm hf]
            | some f => exact hl _ _ _ _ _ (a9 _ _ rfl hm hf) (b9 _ _ rfl hm hf)
    · simp only [Classical.not_forall, not_or] at hd
      obtain ⟨d, h, hm, hn, hs⟩ := hd
      obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp hn
      have hm := (Bool.not_eq_true _).mp hm
      have hs := (Bool.not_eq_false _).mp hs
      rcases hr : f s2 d obj (w.typeOf s2 obj) with ⟨s3, r⟩
      rw [a3 d f h hm hf hs _ _ hr, b3 d f h hm hf hs _ _ hr]

theorem getMethod_unique {F : ∀ {σ α : Type}, AWorld σ α → σ → Ref α → Ref α → σ × GM α}
    (hF : GetMethodSpec F) {σ α : Type} (w : AWorld σ α) (s : σ) (obj name : Ref α) :
    F w s obj name = getMethod w s obj name := by
  refine methodLookup_unique ?_ (hF σ α w s obj name) (objectGetMethodAny_proven σ α w s obj name)
  intro s3 d f a b ha hb
  rw [ha _ _ rfl, hb _ _ rfl]

theorem getMethodStackRef_unique {F : ∀ {σ α : Type} [DecidableEq α], AWorld σ α → σ → Ref α → Ref α → σ × GMS α}
    (hF : GetMethodStackRefSpec F) {σ α : Type} [DecidableEq α] (w : AWorld σ α) (s : σ)
    (obj name : Ref α) : F w s obj name = getMethodStackRef w s obj name := by
  refine methodLookup_unique ?_ (hF σ α w s obj name) (objectGetMethodStackRefAny_proven σ α w s obj name)
  intro s3 d f a b ha hb
  by_cases h1 : w.typeOf s3 d = w.classmethodT
  · rw [ha.1 h1, hb.1 h1]
  · by_cases h2 : w.typeOf s3 d = w.staticmethodT
    · rw [ha.2.1 h1 h2, hb.2.1 h1 h2]
    · rw [ha.2.2 h1 h2 _ _ rfl, hb.2.2 h1 h2 _ _ rfl]

end PyLean.TypeObj.ObjProto
