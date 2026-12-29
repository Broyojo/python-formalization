import PyLean.TextLibs.EtC.Make

/-! The laws of `Make.lean`. Each function is an argument `f` of its law, so that a wrong one can be put there. `self` is an element, an invariant of the type. A law writes the heap after the call down in full: what it does not name is as before. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω β : Type}

/-- The text or tail of a new element -/
abbrev noText (E : IO ω) : Slot := ⟨E.none, false⟩
/-- A new block, with room for four children -/
abbrev block (attrib : Option Obj) : Extra := ⟨attrib, [], 4, true⟩
/-- The block that an element has after it was given the dict `d`: the old one if `d` is an exact dict without a pair; else, also for an empty frozendict and an empty dict of a subclass, a new one with `d` and no children. -/
def Given (E : IO ω) (d : Obj) (w : ω) (old new : Option Extra) : Prop :=
  (E.isDictExact d = true → E.dictAt d w = [] → new = old) ∧ (E.isDictExact d = false ∨ E.dictAt d w ≠ [] → new = some (block (some d)))
/-- `y` is `x` with room for `n` more: the same if there is room, else a new array of the size of the formula. -/
def Room (x : Extra) (n : Nat) (y : Extra) : Prop := let m := x.children.length + n
  (m ≤ x.allocated → y = x) ∧ (x.allocated < m → y = { x with allocated := m / 8 + (if m < 9 then 3 else 6) + m, inline := false })
/-- Fewer than 2**59 children: an array of more has no place in memory. -/
def Small (o : Option Extra) (n : Nat) : Prop := ((o.map (·.children.length)).getD 0) + n < 2 ^ 59

def ListJoinLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E l s, f E l s = E.join E.emptyStr l s
def IsEmptyDictLaw (f : IO ω → Obj → M ω Bool) : Prop := ∀ E x s,
  (E.isDictExact x = true → E.dictAt x s.w = [] → f E x s = (.ok true, s)) ∧ (E.isDictExact x = false ∨ E.dictAt x s.w ≠ [] → f E x s = (.ok false, s))
/-- The attrib is the object itself, or NULL. An old block is lost, with its children. -/
def CreateExtraLaw (f : Obj → Option Obj → M ω Unit) : Prop := ∀ self a s, f self a s = (.ok (), s.put self { s.get self with extra := some ⟨a, [], 4, true⟩ })
def ClearExtraLaw (f : Obj → M ω Unit) : Prop := ∀ self s, ((s.get self).extra = none → f self s = (.ok (), s)) ∧
  ((s.get self).extra ≠ none → f self s = (.ok (), s.put self { s.get self with extra := none }))
/-- A new element of the type Element itself, with the tag and the dict object that were given; no copy is made. -/
def NewElementLaw (f : IO ω → Obj → Option Obj → M ω Obj) : Prop := ∀ E tag s, let e : Elem := ⟨E.elementType, tag, noText E, noText E, none⟩
  f E tag none s = (.ok s.next, s.add e) ∧ ∀ d x, Given E d s.w none x → f E tag (some d) s = (.ok s.next, s.add { e with extra := x })
/-- A new element of the type that is asked for, with None three times, whatever the arguments are -/
def ElementNewLaw (f : IO ω → Obj → List Obj → Option Obj → M ω Obj) : Prop := ∀ E type args kwds s,
  f E type args kwds s = (.ok s.next, s.add ⟨type, E.none, noText E, noText E, none⟩)
/-- The keywords as attributes: `attrib` is taken out of them; it has to be a dict or frozendict, and is copied, not used; without it the dict is a new one; then all other keywords are put into the copy. -/
def Keywords (E : IO ω) (k : Obj) (s : S ω) (z : Except Exc β × S ω) (then_ : Obj → S ω → Prop) : Prop :=
  Then (E.popAttrib k) s z fun a s =>
    (a = none → Then E.newDict s z fun d s => Then (E.update d k) s z fun _ s => then_ d s) ∧
    ∀ x, a = some x → (E.isAnyDict x = false → z = (.error (typeError ("attrib must be dict or frozendict, not " ++ E.fullName x)), s)) ∧
      (E.isAnyDict x = true → Then (E.copyAsDict x) s z fun d s => Then (E.update d k) s z fun _ s => then_ d s)
def FromKeywordsLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E k s, Keywords E k s (f E k s) fun d s' => f E k s = (.ok d, s')
/-- The arguments of `Element(...)`: one or two by position, all else by keyword. The dict by position goes first, and the keywords are put into its copy, also one with the name `attrib`. If there are attributes, the element gets a new block, and its old children are gone; if there are none, it keeps its old block, with its children. Then tag, text and tail are set. After an exception the element is as it was. -/
def InitLaw (f : IO ω → Obj → List Obj → Option Obj → M ω Unit) : Prop := ∀ E self s,
  let Set (tag : Obj) (z : Except Exc Unit × S ω) (d : Obj) (s : S ω) := ∀ x, Given E d s.w (s.get self).extra x → z = (.ok (), s.put self { s.get self with tag := tag, text := noText E, tail := noText E, extra := x })
  (∀ k, f E self [] k s = (.error (typeError "Element() takes at least 1 argument (0 given)"), s)) ∧
  (∀ a b c l k, f E self (a :: b :: c :: l) k s = (.error (typeError s!"Element() takes at most 2 arguments ({l.length + 3} given)"), s)) ∧
  ∀ tag, f E self [tag] none s = (.ok (), s.put self { s.get self with tag := tag, text := noText E, tail := noText E }) ∧
    (∀ k, let z := f E self [tag] (some k) s; Keywords E k s z (Set tag z)) ∧
    ∀ a, (∀ k, E.isAnyDict a = false → f E self [tag, a] k s = (.error (typeError ("Element() argument 2 must be dict or frozendict, not " ++ E.fullName a)), s)) ∧
      (E.isAnyDict a = true →
        (let z := f E self [tag, a] none s; Then (E.copyAsDict a) s z (Set tag z)) ∧
        ∀ k, let z := f E self [tag, a] (some k) s; Then (E.copyAsDict a) s z fun d s => Then (E.update d k) s z fun _ s => Set tag z d s)
/-- After it there is a block with room for `n` more children. The children and the attributes stay. -/
def ResizeLaw (f : Obj → Nat → M ω Unit) : Prop := ∀ self n s, let x := (s.get self).extra.getD (block none)
  (x.children.length + n < 2 ^ 59 → ∀ y, Room x n y → f self n s = (.ok (), s.put self { s.get self with extra := some y })) ∧
  (2 ^ 60 ≤ x.children.length + n → x.allocated < x.children.length + n → f self n s = (.error (.py (.named "MemoryError" "")), s.put self { s.get self with extra := some x }))
def RaiseTypeErrorLaw (f : IO ω → Obj → M ω Unit) : Prop := ∀ E x s, f E x s = (.error (typeError ("expected an Element, not \"" ++ cut 200 (E.tpName x) ++ "\"")), s)
/-- What `append` does to the block of an element: `x` becomes its last child. -/
def Appended (s : S ω) (self x : Obj) (y : Extra) : Prop := let o := (s.get self).extra.getD (block none)
  ∃ r, Room o 1 r ∧ y = { r with children := o.children ++ [x] }
def AddSubelementLaw (f : IO ω → Obj → Obj → M ω Unit) : Prop := ∀ E self x s, Small (s.get self).extra 1 →
  (isElem x s = false → f E self x s = (.error (typeError ("expected an Element, not \"" ++ cut 200 (E.tpName x) ++ "\"")), s)) ∧
  (isElem x s = true → ∀ y, Appended s self x y → f E self x s = (.ok (), s.put self { s.get self with extra := some y }))
/-- The dict object in the block, always the same one; if there is none, a new dict is put there and is the answer. -/
def GetAttribLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s x, (s.get self).extra = some x →
  (∀ d, x.attrib = some d → f E self s = (.ok d, s)) ∧
  (x.attrib = none → Then E.newDict s (f E self s) fun d s' => ∀ y, (s'.get self).extra = some y → f E self s = (.ok d, s'.put self { s'.get self with extra := some { y with attrib := some d } }))
/-- A list with the flag is joined with `''`; the answer takes its place, without the flag, so that the next call gives the same object. If that raises, the list stays. Anything else is the answer as it is, a list without the flag too. -/
def Joined (E : IO ω) (p : Slot) (s : S ω) (z : Except Exc Obj × S ω) (keep : Slot → S ω → S ω) : Prop :=
  (p.joined = true → E.isListExact p.obj = true → Then (E.join E.emptyStr p.obj) s z fun t s' => z = (.ok t, keep ⟨t, false⟩ s')) ∧
  (p.joined = false ∨ E.isListExact p.obj = false → z = (.ok p.obj, s))
def GetTextLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s, Joined E (s.get self).text s (f E self s) fun p s => s.put self { s.get self with text := p }
def GetTailLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s, Joined E (s.get self).tail s (f E self s) fun p s => s.put self { s.get self with tail := p }
/-- `SubElement(parent, tag, attrib, **kwds)`. The dict by position has to be a dict, a frozendict does not do; a dict of the keyword `attrib` may be a frozendict. The new element has the type Element, whatever the type of the parent is, and becomes its last child. -/
def SubelementLaw (f : IO ω → List Obj → Option Obj → M ω Obj) : Prop := ∀ E s, E.none ≠ s.next →
  let New (parent tag : Obj) (z : Except Exc Obj × S ω) (x : Option Extra) (s : S ω) :=
    let e : Elem := ⟨E.elementType, tag, noText E, noText E, x⟩
    parent ≠ s.next → Small (s.get parent).extra 1 → ∀ y, Appended s parent s.next y → z = (.ok s.next, (s.add e).put parent { s.get parent with extra := some y })
  let Set (parent tag : Obj) (z : Except Exc Obj × S ω) (d : Obj) (s : S ω) := ∀ x, Given E d s.w none x → New parent tag z x s
  (∀ k, f E [] k s = (.error (typeError "SubElement() takes at least 2 arguments (0 given)"), s)) ∧
  (∀ p k, f E [p] k s = (.error (typeError "SubElement() takes at least 2 arguments (1 given)"), s)) ∧
  (∀ a b c d l k, f E (a :: b :: c :: d :: l) k s = (.error (typeError s!"SubElement() takes at most 3 arguments ({l.length + 4} given)"), s)) ∧
  ∀ p tag, let type (x : Obj) := if x = E.none then "None" else cut 50 (E.tpName x)
    (isElem p s = false → ∀ k (a : Option Obj), f E (p :: tag :: a.toList) k s = (.error (typeError ("SubElement() argument 1 must be xml.etree.ElementTree.Element, not " ++ type p)), s)) ∧
    (isElem p s = true →
      (let z := f E [p, tag] none s; New p tag z none s) ∧
      (∀ k, let z := f E [p, tag] (some k) s; Keywords E k s z (Set p tag z)) ∧
      ∀ a, (∀ k, E.isDict a = false → f E [p, tag, a] k s = (.error (typeError ("SubElement() argument 3 must be dict, not " ++ type a)), s)) ∧
        (E.isDict a = true →
          (let z := f E [p, tag, a] none s; Then (E.copyDict a) s z (Set p tag z)) ∧
          ∀ k, let z := f E [p, tag, a] (some k) s; Then (E.copyDict a) s z fun d s => Then (E.update d k) s z fun _ s => Set p tag z d s))
def TagGetterLaw (f : Obj → M ω Obj) : Prop := ∀ self s, f self s = (.ok (s.get self).tag, s)
/-- As `GetAttribLaw`; an element without a block gets one. So the next call gives the same dict. -/
def AttribGetterLaw (f : IO ω → Obj → M ω Obj) : Prop := ∀ E self s,
  let New (s : S ω) (z : Except Exc Obj × S ω) := Then E.newDict s z fun d s' => ∀ y, (s'.get self).extra = some y → z = (.ok d, s'.put self { s'.get self with extra := some { y with attrib := some d } })
  (∀ x d, (s.get self).extra = some x → x.attrib = some d → f E self s = (.ok d, s)) ∧
  (∀ x, (s.get self).extra = some x → x.attrib = none → New s (f E self s)) ∧
  ((s.get self).extra = none → New (s.put self { s.get self with extra := some (block none) }) (f E self s))
abbrev noDelete : Exc := .py (.named "AttributeError" "can't delete element attribute")
def TagSetterLaw (f : Obj → Option Obj → M ω Unit) : Prop := ∀ self s, f self none s = (.error noDelete, s) ∧ ∀ v, f self (some v) s = (.ok (), s.put self { s.get self with tag := v })
/-- Any object, also a list, is stored as it is and without the flag, so that it is never joined. -/
def TextSetterLaw (f : Obj → Option Obj → M ω Unit) : Prop := ∀ self s, f self none s = (.error noDelete, s) ∧ ∀ v, f self (some v) s = (.ok (), s.put self { s.get self with text := ⟨v, false⟩ })
def TailSetterLaw (f : Obj → Option Obj → M ω Unit) : Prop := ∀ self s, f self none s = (.error noDelete, s) ∧ ∀ v, f self (some v) s = (.ok (), s.put self { s.get self with tail := ⟨v, false⟩ })
/-- The dict or frozendict itself is stored, no copy. The children stay. -/
def AttribSetterLaw (f : IO ω → Obj → Option Obj → M ω Unit) : Prop := ∀ E self s, f E self none s = (.error noDelete, s) ∧
  ∀ v, (E.isAnyDict v = false → f E self (some v) s = (.error (typeError ("attrib must be dict or frozendict, not " ++ E.fullName v)), s)) ∧
    (E.isAnyDict v = true → f E self (some v) s = (.ok (), s.put self { s.get self with extra := some { (s.get self).extra.getD (block none) with attrib := some v } }))
/-- `_set_joined_ptr`: the pointer is stored with its flag, and nothing else changes. -/
def SetTextLaw (f : Obj → Slot → M ω Unit) : Prop := ∀ self p s, f self p s = (.ok (), s.put self { s.get self with text := p })
def SetTailLaw (f : Obj → Slot → M ω Unit) : Prop := ∀ self p s, f self p s = (.ok (), s.put self { s.get self with tail := p })

theorem listJoin_law : ListJoinLaw (ω := ω) listJoin := fun _ _ _ => rfl
theorem isEmptyDict_law : IsEmptyDictLaw (ω := ω) isEmptyDict := by
  intro E x s
  refine ⟨fun a b => by simp [isEmptyDict, a, b], fun h => ?_⟩
  rcases h with h | h <;> simp [isEmptyDict, h]
theorem createExtra_law : CreateExtraLaw (ω := ω) createExtra := fun _ _ _ => rfl
theorem clearExtra_law : ClearExtraLaw (ω := ω) clearExtra := by
  intro self s
  refine ⟨fun h => by simp [clearExtra, h], fun h => ?_⟩
  cases c : (s.get self).extra with
  | none => exact absurd c h
  | some x => simp [clearExtra, c]
theorem given_run {E : IO ω} {d w old x} (h : Given E d w old x) : (if E.isDictExact d = true ∧ E.dictAt d w = [] then old else some (block (some d))) = x := by
  split
  · rename_i c; exact (h.1 c.1 c.2).symm
  · rename_i c; refine (h.2 ?_).symm
    by_cases a : E.isDictExact d = true
    · exact .inr fun b => c ⟨a, b⟩
    · exact .inl (by simpa using a)
/-- The step that all functions have that take a dict: a new block, or the element as it is -/
theorem store_run {E : IO ω} {self d : Obj} {s : S ω} {old x} (ho : (s.get self).extra = old) (h : Given E d s.w old x) :
    (isEmptyDict E d s = (.ok false, s) ∧ x = some (block (some d))) ∨ (isEmptyDict E d s = (.ok true, s) ∧ x = (s.get self).extra) := by
  by_cases c : E.isDictExact d = true ∧ E.dictAt d s.w = []
  · right; exact ⟨by simp [isEmptyDict, c.1, c.2], (h.1 c.1 c.2).trans ho.symm⟩
  · left
    have c' : E.isDictExact d = false ∨ E.dictAt d s.w ≠ [] := by
      by_cases a : E.isDictExact d = true
      · exact .inr fun b => c ⟨a, b⟩
      · exact .inl (by simpa using a)
    refine ⟨?_, h.2 c'⟩
    rcases c' with c' | c' <;> simp [isEmptyDict, c']
theorem newElement_law : NewElementLaw (ω := ω) newElement := by
  intro E tag s
  refine ⟨by simp [newElement], fun d x h => ?_⟩
  have h' : Given E d (s.add ⟨E.elementType, tag, noText E, noText E, none⟩).w none x := h
  rcases store_run (self := s.next) (by simp) h' with ⟨a, b⟩ | ⟨a, b⟩
  · simp [newElement, a, b, createExtra, staticChildren]
  · simp only [get_add] at b; simp [newElement, a, b]
theorem elementNew_law : ElementNewLaw (ω := ω) elementNew := fun _ _ _ _ _ => rfl
theorem keywords_run {E : IO ω} {k : Obj} {s : S ω} {z : Except Exc β × S ω} {t : Obj → S ω → Prop} {g : Obj → M ω β}
    (hz : z = (attribFromKeywords E k >>= g) s) (H : ∀ d s, z = g d s → t d s) : Keywords E k s z t := by
  subst hz
  rcases hp : E.popAttrib k s with ⟨_ | _ | a, s1⟩ <;> simp only [attribFromKeywords, Keywords, Then, bind_run, hp, pure_run, err_run, ite_run] at H ⊢
  · refine ⟨fun _ => ?_, fun x h => nomatch h⟩
    rcases hn : E.newDict s1 with ⟨_ | d, s2⟩ <;> simp only [hn] at H ⊢
    rcases hu : E.update d k s2 with ⟨_ | u, s3⟩ <;> simp only [hu] at H ⊢
    exact H d s3 rfl
  · refine ⟨fun h => (nomatch h), fun x h => ?_⟩
    cases h
    refine ⟨fun c => by simp [c, toString], fun c => ?_⟩
    simp only [c, Bool.true_eq_false, if_false] at H ⊢
    rcases hn : E.copyAsDict a s1 with ⟨_ | d, s2⟩ <;> simp only [hn] at H ⊢
    rcases hu : E.update d k s2 with ⟨_ | u, s3⟩ <;> simp only [hu] at H ⊢
    exact H d s3 rfl
theorem fromKeywords_law : FromKeywordsLaw (ω := ω) attribFromKeywords := fun E k s =>
  keywords_run (g := pure) (by simp only [bind_run]; split <;> simp_all) fun _ _ h => h
/-- `element_init` after the dict -/
def initEnd (E : IO ω) (self tag : Obj) (attrib : Option Obj) : M ω Unit := do
  match attrib with
  | some d => if (← isEmptyDict E d) = false then createExtra self (some d)
  | none => pure ()
  upd self fun e => { e with tag := tag }
  setText self ⟨E.none, false⟩
  setTail self ⟨E.none, false⟩
theorem initEnd_run {E : IO ω} {self tag d : Obj} {s : S ω} {x} (h : Given E d s.w (s.get self).extra x) :
    initEnd E self tag (some d) s = (.ok (), s.put self { s.get self with tag := tag, text := noText E, tail := noText E, extra := x }) := by
  rcases store_run (self := self) rfl h with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [initEnd, a, b, createExtra, staticChildren, setText, setTail]
theorem init_law : InitLaw (ω := ω) elementInit := by
  intro E self s Set
  refine ⟨fun k => rfl, fun a b c l k => ?_, fun tag => ⟨?_, fun k => ?_, fun a => ⟨fun k h => ?_, fun h => ⟨?_, fun k => ?_⟩⟩⟩⟩
  · simp [elementInit, takes]; rfl
  · simp [elementInit, initWith, setText, setTail]
  · refine keywords_run (g := fun d => initEnd E self tag (some d)) ?_ fun d s' hz x hx => ?_
    · simp only [elementInit, initWith, initEnd, bind_run, pure_run]
    · rw [hz, initEnd_run hx]
  · simp [elementInit, initWith, h, typeError, toString]
  · have : elementInit E self [tag, a] none s = (E.copyAsDict a >>= fun d => initEnd E self tag (some d)) s := by
      simp only [elementInit, initWith, initEnd, bind_run, pure_run, h, ite_run, Bool.true_eq_false, if_false]
    simp only [this, bind_run, Then]
    cases E.copyAsDict a s with
    | mk r s1 => cases r with
      | error e => rfl
      | ok d => intro x hx; exact initEnd_run hx
  · have : elementInit E self [tag, a] (some k) s = (E.copyAsDict a >>= fun d => E.update d k >>= fun _ => initEnd E self tag (some d)) s := by
      simp only [elementInit, initWith, initEnd, bind_run, pure_run, h, ite_run, Bool.true_eq_false, if_false]
    simp only [this, bind_run, Then]
    cases E.copyAsDict a s with
    | mk r s1 => cases r with
      | error e => rfl
      | ok d => simp only; cases hu : E.update d k s1 with
        | mk r s2 => cases r with
          | error e => rfl
          | ok u => intro x hx; simp only; exact initEnd_run hx
theorem resize_run {self : Obj} {n : Nat} {s : S ω} {x y : Extra} (hx : (s.get self).extra.getD (block none) = x) (h : x.children.length + n < 2 ^ 59) (hy : Room x n y) :
    resize self n s = (.ok (), if (s.get self).extra = some y then s else s.put self { s.get self with extra := some y }) := by
  subst hx
  have big : ∀ m, m < 2 ^ 59 → (if m / 8 + (if m < 9 then 3 else 6) + m = 0 then 1 else m / 8 + (if m < 9 then 3 else 6) + m) = m / 8 + (if m < 9 then 3 else 6) + m ∧ ¬(m / 8 + (if m < 9 then 3 else 6) + m > maxS / 8) := by
    intro m hm; unfold maxS; constructor
    · rw [if_neg]; split <;> omega
    · split <;> omega
  cases c : (s.get self).extra with
  | none =>
    simp only [c, Option.getD_none, List.length_nil, Nat.zero_add] at h hy
    simp only [resize, bind_run, now_run, ite_run, c, Option.isNone_none, if_true, createExtra, upd_run, get_put, Option.getD_some, List.length_nil, Nat.zero_add, staticChildren]
    by_cases r : n ≤ 4
    · have := hy.1 (by simpa using r); subst this
      rw [if_neg (by omega)]; simp
    · have := hy.2 (by simp; omega); subst this
      rw [if_pos (by omega)]; simp only [(big n h).1, if_neg (big n h).2, put_put, err_run]; simp
  | some x =>
    simp only [c, Option.getD_some] at h hy
    generalize hm : x.children.length + n = m at h
    simp only [resize, bind_run, now_run, ite_run, c, Option.isNone_some, Bool.false_eq_true, if_false, pure_run, Option.getD_some, hm]
    by_cases r : m ≤ x.allocated
    · have := hy.1 (by rw [hm]; exact r); subst this
      rw [if_neg (by omega)]; simp
    · have := hy.2 (by rw [hm]; omega); subst this
      have ne : ¬(some x = some { x with allocated := m / 8 + (if m < 9 then 3 else 6) + m, inline := false }) := fun h => by
        have := congrArg Extra.allocated (Option.some.inj h); simp only at this; omega
      rw [if_pos (by omega)]; simp only [(big m h).1, if_neg (big m h).2, upd_run, hm, if_neg ne]
theorem put_self {s : S ω} {a : Obj} (h : (s.el a).isSome) : s.put a (s.get a) = s := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 h
  simp only [S.put, S.get, he, Option.getD_some]
  cases s; congr 1; funext x; split
  · rename_i c; subst c; exact he.symm
  · rfl
theorem extra_isSome {s : S ω} {a : Obj} {x} (h : (s.get a).extra = some x) : (s.el a).isSome := by
  cases c : s.el a with
  | none => simp [S.get, c, noElem] at h
  | some e => rfl
/-- After it the element has the new block; a put on top of it does not see how. -/
theorem resize_put {self : Obj} {n : Nat} {s : S ω} {x y : Extra} (hx : (s.get self).extra.getD (block none) = x) (h : x.children.length + n < 2 ^ 59) (hy : Room x n y) :
    resize self n s = (.ok (), s.put self { s.get self with extra := some y }) := by
  rw [resize_run hx h hy]; split
  · rename_i c; rw [← c]; exact congrArg _ (put_self (extra_isSome c)).symm
  · rfl
theorem resize_law : ResizeLaw (ω := ω) resize := by
  intro self n s x
  refine ⟨fun h y hy => resize_put rfl h hy, fun h r => ?_⟩
  have big : maxS / 8 < (if (x.children.length + n) / 8 + (if x.children.length + n < 9 then 3 else 6) + (x.children.length + n) = 0 then 1 else (x.children.length + n) / 8 + (if x.children.length + n < 9 then 3 else 6) + (x.children.length + n)) := by
    unfold maxS; rw [if_neg (by omega)]; omega
  cases c : (s.get self).extra with
  | none =>
    have hx : x = block none := by simp [x, c]
    rw [hx] at big r ⊢
    simp only [resize, bind_run, now_run, ite_run, c, Option.isNone_none, if_true, createExtra, upd_run, get_put, Option.getD_some, staticChildren, if_pos r, gt_iff_lt, if_pos big, err_run]
  | some y =>
    have hx : x = y := by simp [x, c]
    rw [hx] at big r ⊢
    simp only [resize, bind_run, now_run, ite_run, c, Option.isNone_some, Bool.false_eq_true, if_false, pure_run, Option.getD_some, gt_iff_lt, if_pos r, if_pos big, err_run]
    rw [← c, put_self (extra_isSome c)]
theorem raiseTypeError_law : RaiseTypeErrorLaw (ω := ω) (fun E => raiseTypeError E) := fun _ _ _ => rfl
theorem small_len {o : Option Extra} {n : Nat} (h : Small o n) : (o.getD (block none)).children.length + n < 2 ^ 59 := by cases o <;> simpa [Small] using h
theorem room_children {x y : Extra} {n : Nat} (h : Room x n y) : y.children = x.children ∧ y.attrib = x.attrib := by
  by_cases c : x.children.length + n ≤ x.allocated
  · rw [h.1 c]; exact ⟨rfl, rfl⟩
  · rw [h.2 (Nat.lt_of_not_le c)]; exact ⟨rfl, rfl⟩
theorem addSubelement_law : AddSubelementLaw (ω := ω) addSubelement := by
  intro E self x s hs
  refine ⟨fun h => by simp [addSubelement, h, raiseTypeError, toString], fun h y ⟨r, hr, hy⟩ => ?_⟩
  subst hy
  simp only [addSubelement, bind_run, now_run, h, ite_run, Bool.true_eq_false, if_false, resize_put rfl (small_len hs) hr, upd_run, get_put, put_put, Option.map_some, (room_children hr).1]
theorem getAttrib_law : GetAttribLaw (ω := ω) getAttrib := by
  intro E self s x hx
  refine ⟨fun d h => by simp [getAttrib, hx, h], fun h => ?_⟩
  simp only [getAttrib, bind_run, now_run, hx, h, Option.bind_some, Then]
  rcases E.newDict s with ⟨_ | d, s'⟩
  · rfl
  · intro y hy; simp [hy]
theorem getText_law : GetTextLaw (ω := ω) getText := by
  intro E self s
  refine ⟨fun a b => ?_, fun h => ?_⟩
  · simp only [getText, bind_run, now_run, a, b, and_self, if_true, ite_run, listJoin, Then]
    rcases E.join E.emptyStr (s.get self).text.obj s with ⟨_ | d, s'⟩ <;> rfl
  · rcases h with h | h <;> simp [getText, h]
theorem getTail_law : GetTailLaw (ω := ω) getTail := by
  intro E self s
  refine ⟨fun a b => ?_, fun h => ?_⟩
  · simp only [getTail, bind_run, now_run, a, b, and_self, if_true, ite_run, listJoin, Then]
    rcases E.join E.emptyStr (s.get self).tail.obj s with ⟨_ | d, s'⟩ <;> rfl
  · rcases h with h | h <;> simp [getTail, h]
/-- `subelement` after the dict -/
def subEnd (E : IO ω) (parent tag : Obj) (attrib : Option Obj) : M ω Obj := do
  let elem ← newElement E tag attrib
  addSubelement E parent elem
  return elem
theorem subEnd_run {E : IO ω} {p tag : Obj} {a : Option Obj} {x} {s : S ω} (hn : newElement E tag a s = (.ok s.next, s.add ⟨E.elementType, tag, noText E, noText E, x⟩))
    (hp : p ≠ s.next) (hs : Small (s.get p).extra 1) {y} (hy : Appended s p s.next y) :
    subEnd E p tag a s = (.ok s.next, (s.add ⟨E.elementType, tag, noText E, noText E, x⟩).put p { s.get p with extra := some y }) := by
  have g := get_add_ne s ⟨E.elementType, tag, noText E, noText E, x⟩ hp
  have := (addSubelement_law E p s.next (s.add ⟨E.elementType, tag, noText E, noText E, x⟩) (by rw [g]; exact hs)).2 (by simp [isElem, S.add]) y (by simp only [Appended, g]; exact hy)
  simp only [subEnd, bind_run, hn, this, pure_run, g]
theorem subEnd_given {E : IO ω} {p tag d : Obj} {x} {s : S ω} (h : Given E d s.w none x) (hp : p ≠ s.next) (hs : Small (s.get p).extra 1) {y} (hy : Appended s p s.next y) :
    subEnd E p tag (some d) s = (.ok s.next, (s.add ⟨E.elementType, tag, noText E, noText E, x⟩).put p { s.get p with extra := some y }) :=
  subEnd_run ((newElement_law E tag s).2 d x h) hp hs hy
theorem subelement_law : SubelementLaw (ω := ω) subelement := by
  intro E s _ New Set
  refine ⟨fun k => rfl, fun p k => by simp [subelement, takes]; try rfl, fun a b c d l k => ?_, fun p tag => ?_⟩
  · simp [subelement, takes, show ¬l.length + 1 + 1 + 1 + 1 < 2 by omega]; rfl
  refine ⟨fun h k a => ?_, fun h => ⟨?_, fun k => ?_, fun a => ⟨fun k h' => ?_, fun h' => ⟨?_, fun k => ?_⟩⟩⟩⟩
  · cases a <;> simp [subelement, subWith, h, mustBe] <;> rfl
  · intro z hp hs y hy
    have : subelement E [p, tag] none s = subEnd E p tag none s := by simp [subelement, subWith, subEnd, h]
    exact this.trans (subEnd_run (newElement_law E tag s).1 hp hs hy)
  · refine keywords_run (g := fun d => subEnd E p tag (some d)) ?_ fun d s' hz x hx hp hs y hy => ?_
    · simp only [subelement, subWith, subEnd, bind_run, pure_run, now_run, h, ite_run, Bool.true_eq_false, if_false]
    · rw [hz, subEnd_given hx hp hs hy]
  · simp [subelement, subWith, h, h', mustBe]; rfl
  · have : subelement E [p, tag, a] none s = (E.copyDict a >>= fun d => subEnd E p tag (some d)) s := by
      simp only [subelement, subWith, subEnd, bind_run, pure_run, now_run, h, h', ite_run, Bool.true_eq_false, if_false]
    simp only [this, bind_run, Then]
    rcases E.copyDict a s with ⟨_ | d, s1⟩
    · rfl
    · exact fun x hx hp hs y hy => subEnd_given hx hp hs hy
  · have : subelement E [p, tag, a] (some k) s = (E.copyDict a >>= fun d => E.update d k >>= fun _ => subEnd E p tag (some d)) s := by
      simp only [subelement, subWith, subEnd, bind_run, pure_run, now_run, h, h', ite_run, Bool.true_eq_false, if_false]
    simp only [this, bind_run, Then]
    rcases E.copyDict a s with ⟨_ | d, s1⟩
    · rfl
    · simp only; rcases E.update d k s1 with ⟨_ | u, s2⟩
      · rfl
      · exact fun x hx hp hs y hy => subEnd_given hx hp hs hy
theorem tagGetter_law : TagGetterLaw (ω := ω) tagGetter := fun _ _ => rfl
theorem textGetter_law : GetTextLaw (ω := ω) textGetter := getText_law
theorem tailGetter_law : GetTailLaw (ω := ω) tailGetter := getTail_law
theorem attribGetter_law : AttribGetterLaw (ω := ω) attribGetter := by
  intro E self s New
  have some_ : ∀ x, (s.get self).extra = some x → attribGetter E self s = getAttrib E self s := fun x h => by simp [attribGetter, h]
  refine ⟨fun x d h h' => by rw [some_ x h]; exact (getAttrib_law E self s x h).1 d h', fun x h h' => by rw [some_ x h]; exact (getAttrib_law E self s x h).2 h', fun h => ?_⟩
  have : attribGetter E self s = getAttrib E self (s.put self { s.get self with extra := some (block none) }) := by simp [attribGetter, h, createExtra, staticChildren]
  rw [this]; exact (getAttrib_law E self (s.put self { s.get self with extra := some (block none) }) _ (by rw [get_put])).2 rfl
theorem tagSetter_law : TagSetterLaw (ω := ω) tagSetter := fun _ _ => ⟨rfl, fun _ => rfl⟩
theorem textSetter_law : TextSetterLaw (ω := ω) textSetter := fun _ _ => ⟨rfl, fun _ => rfl⟩
theorem tailSetter_law : TailSetterLaw (ω := ω) tailSetter := fun _ _ => ⟨rfl, fun _ => rfl⟩
theorem attribSetter_law : AttribSetterLaw (ω := ω) attribSetter := by
  intro E self s
  refine ⟨rfl, fun v => ⟨fun h => by simp [attribSetter, h, toString], fun h => ?_⟩⟩
  cases c : (s.get self).extra <;> simp [attribSetter, h, c, createExtra, staticChildren]
theorem setText_law : SetTextLaw (ω := ω) setText := fun _ _ _ => rfl
theorem setTail_law : SetTailLaw (ω := ω) setTail := fun _ _ _ => rfl
end PyLean.TextLibs.EtC
