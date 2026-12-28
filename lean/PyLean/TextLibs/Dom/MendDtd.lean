import PyLean.TextLibs.Dom.MendFindWrong

/-! `Element.setAttributeNS` (Lib/xml/dom/minidom.py:773-788) in a document whose DTD declares attributes of the element: `attr.isId` (:451-465) asks the info then -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-- `attr.isId` (:451-465); `inf` is `doc._get_elem_info(elem)` for the owner of the attribute -/
def isIdOf (inf : Option (T → Bool)) (a : Nat) (h : H) : R Bool :=
  if (h.nd a).isId = true then (.ok true, h) else
  if (h.nd a).doc = none ∨ (h.nd a).owner = none then (.ok false, h) else
  match inf with
  | none => (.ok false, h)
  | some f => if full (h.nd a).ns = true then (.error isIdNSErr, h) else (.ok (f (h.nd a).name), h)
def setAttributeNSI (inf : Option (T → Bool)) (e : Nat) (ns : Option T) (q v : T) (h : H) : R Unit :=
  match getAttributeNodeNS e (ns, some (nssplit q).2) h with
  | none => setAttributeNS e ns q v h
  | some a =>
    bnd (if v ≠ (h.nd a).data then bnd (setValue a v h) fun _ h => bnd (isIdOf inf a h) fun b h => (.ok (), clearIf b e h) else (.ok (), h)) fun _ h =>
    if (h.nd a).pre ≠ (nssplit q).1 then bnd (setPrefix a (nssplit q).1 h) fun _ h => (.ok (), setName a q h) else (.ok (), h)
abbrev SetNS := Option (T → Bool) → Nat → Option T → T → T → H → R Unit
/-- Without a declaration for the element, `OtherPrefixLaw` holds. With one, for an attribute a of e in a namespace that setIdAttribute has not made an ID: a new value is set, in a and in its Text, and then TypeError is raised, before the prefix and the name are changed. -/
def DtdLaw (f : SetNS) : Prop := OtherPrefixLaw (f none) ∧ ∀ (i : T → Bool) (h : H) (e : Nat) (l : List Nat) (a t : Nat) (r : List Nat) (ns : Option T) (q v : T), Has h e l → a ∈ l → keyOf h a = (ns, some (nssplit q).2) →
  full ns = true → (h.nd a).isId = false → (h.nd a).doc ≠ none → (h.nd a).kids = t :: r → (h.nd a).data ≠ v →
  ∃ h', f (some i) e ns q v h = (.error (err "TypeError" "ElementInfo.isIdNS() missing 2 required positional arguments: 'auri' and 'aname'"), h') ∧ h'.top = h.top ∧ ∀ x, But { h.nd x with data := if x = a ∨ x = t then v else (h.nd x).data } (h'.nd x)
theorem isIdOf_none (a : Nat) (h : H) : isIdOf none a h = (.ok (h.nd a).isId, h) := by
  unfold isIdOf; split
  · next q => rw [q]
  · next q => rw [Bool.not_eq_true] at q; rw [q]; split <;> rfl
theorem setAttributeNSI_none : setAttributeNSI none = setAttributeNS := by
  funext e ns q v h
  unfold setAttributeNSI; simp only [isIdOf_none]
  cases g : getAttributeNodeNS e (ns, some (nssplit q).2) h with
  | none => rfl
  | some a => unfold setAttributeNS; simp only [g]; rfl
theorem dtdLaw_proven : DtdLaw setAttributeNSI := by
  refine ⟨by rw [setAttributeNSI_none]; exact otherPrefixLaw_proven, fun i h e l a t r ns q v w ha hk hn hi hd ht hv => ?_⟩
  have g2 : getAttributeNodeNS e (ns, some (nssplit q).2) h = some a := by rw [(get_node w).2, ← hk]; exact dget_mem (keyOf h) w.keys ha
  have ta := (w.attr a ha).1
  have tt := (w.attr a ha).2 t (by rw [ht]; exact .head _)
  have tna : t ≠ a := by rintro rfl; rw [ta] at tt; cases tt
  obtain ⟨h1, e1, t1, _, all⟩ := (setValueLaw_proven h a v).2 t r ht tna
  have b := (all a).2.1
  have n1 : (h1.nd a).ns = ns := by have q := congrArg Nd.ns b; exact q.trans (congrArg Prod.fst hk)
  have n2 : (h1.nd a).isId = false := by have q := congrArg Nd.isId b; exact q.trans hi
  have n3 : (h1.nd a).doc = (h.nd a).doc := by have q := congrArg Nd.doc b; exact q
  have n4 : (h1.nd a).owner = some e := by have q := congrArg Nd.owner b; exact q.trans (w.own a ha)
  refine ⟨h1, ?_, t1, fun x => (all x).2.1⟩
  unfold setAttributeNSI; rw [g2]; simp only []
  rw [if_pos (Ne.symm hv), e1]; simp only [bnd_ok]
  have : isIdOf (some i) a h1 = (.error isIdNSErr, h1) := by
    unfold isIdOf; rw [if_neg (by rw [n2]; simp), if_neg (by rw [n3, n4]; simp [hd])]; simp only []; rw [if_pos (by rw [n1]; exact hn)]
  rw [this]; rfl

/-- `<r p:k="1"/>` with p for the namespace u, of the document 3 -/
def shopNS : H := heap [{ ty := 1, name := cs "r", doc := some 3, parent := some 3, attrs := some [(cs "p:k", 1)], attrsNS := some [((some (cs "u"), some (cs "k")), 1)] },
  { ty := 2, name := cs "p:k", ns := some (cs "u"), pre := some (cs "p"), loc := some (some (cs "k")), data := cs "1", kids := [2], owner := some 0, doc := some 3 }, { ty := 3, name := cs "#text", data := cs "1", parent := some 1 }, { ty := 9, name := cs "#document", kids := [0] }]
theorem shopNS_has : Has shopNS 0 [1] := by
  refine ⟨rfl, .inl ⟨by decide, by decide⟩, by decide, by decide, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · rw [List.mem_singleton.1 ha]; rfl
  · rw [List.mem_singleton.1 ha]; exact ⟨rfl, fun t ht => by rw [List.mem_singleton.1 (show t ∈ [2] from ht)]; rfl⟩
  · rw [List.mem_singleton.1 ha]; intro h; exact absurd h (by decide)
  · intro x z hx
    match x with
    | 0 => cases hx; rfl
    | 1 => cases hx; rfl
    | 2 => cases hx
    | 3 => cases hx
    | k + 4 => cases hx
theorem dtd_part {f : SetNS} (H : DtdLaw f) : ∃ h', f (some fun _ => true) 0 (some (cs "u")) (cs "q:k") (cs "2") shopNS = (.error isIdNSErr, h') ∧ (h'.nd 1).data = cs "2" ∧ (h'.nd 1).name = cs "p:k" := by
  obtain ⟨h', e, _, p⟩ := H.2 (fun _ => true) shopNS 0 [1] 1 2 [] (some (cs "u")) (cs "q:k") (cs "2") shopNS_has (.head _) (by decide) rfl rfl (by decide) rfl (by decide)
  refine ⟨h', e, ?_⟩
  have q := congrArg Nd.data (p 1); have q' := congrArg Nd.name (p 1); exact ⟨q, q'⟩
/-- the infos of the DTD are not asked -/
theorem dtd_wrong1 : ¬ DtdLaw fun _ => setAttributeNSI none := fun H => by
  obtain ⟨h', e, _⟩ := dtd_part H; have : _ = (none : Option Unit) := congrArg (·.1.toOption) e; revert this; decide
/-- isIdNS is asked before the value is set -/
theorem dtd_wrong2 : ¬ DtdLaw fun i e ns q v h => match getAttributeNodeNS e (ns, some (nssplit q).2) h with
    | some a => bnd (isIdOf i a h) fun _ h => setAttributeNSI i e ns q v h
    | none => setAttributeNSI i e ns q v h := fun H => by
  obtain ⟨h', e, d⟩ := dtd_part H; have := snd_of e; subst this; revert d; decide
/-- the prefix and the name are changed before isIdNS is asked -/
theorem dtd_wrong3 : ¬ DtdLaw fun i e ns q v h => bnd (setAttributeNSI none e ns q v h) fun _ h => match i, getAttributeNodeNS e (ns, some (nssplit q).2) h with
    | some _, some a => bnd (isIdOf i a h) fun _ h => (.ok (), h)
    | _, _ => (.ok (), h) := fun H => by
  obtain ⟨h', e, _, d⟩ := dtd_part H; have := snd_of e; subst this; revert d; decide
end PyLean.TextLibs.Dom.Mend
