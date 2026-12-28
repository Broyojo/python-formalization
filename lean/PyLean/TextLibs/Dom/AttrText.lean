import PyLean.TextLibs.Dom.AttrSet
import PyLean.TextLibs.Dom.Text

/-! `setAttribute` and `setAttributeNS` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- The numbers from `top` on are free: e, its attributes, their Texts and the documents are below. -/
structure Free (h : H) (e : Nat) (l : List Nat) : Prop where
  elem : e < h.top
  attr : ∀ a ∈ l, a < h.top ∧ ∀ t ∈ (h.nd a).kids, t < h.top
  doc : ∀ n d, (h.nd n).doc = some d → d < h.top

/-- The new attribute: node `h.top` with its Text, node `h.top + 1`, which has no document -/
structure Fresh (h h' : H) (e : Nat) (q : T) (ns : Option T) (loc : Option T) (pre : Option T) (v : T) : Prop where
  attr : But { ty := 2, name := q, ns := ns, pre := pre, loc := loc.map some, data := v, kids := [h.top + 1], owner := some e, doc := (h.nd e).doc } (h'.nd h.top)
  text : But { ty := 3, name := cs "#text", data := v } (h'.nd (h.top + 1))

/-- The heap with a new attribute that is in no element yet -/
def made (h : H) (e : Nat) (q : T) (ns : Option T) (loc : Option T) (pre : Option T) (v : T) : H :=
  { nd := fun j => if j = h.top then { ty := 2, name := q, ns := ns, pre := pre, loc := loc.map some, data := v, kids := [h.top + 1], doc := (h.nd e).doc }
      else if j = h.top + 1 then { ty := 3, name := cs "#text", data := v } else h.nd j, top := h.top + 2 }
theorem made_eq (h : H) (e : Nat) (q : T) (ns loc pre : Option T) (v : T) (he : e < h.top) (f : Nat → H → R Unit) :
    (match newAttr q ns loc pre h with | (a, h) => bnd (setValue a v h) fun _ h => f a (h.upd a fun x => { x with doc := (h.nd e).doc })) = f h.top (made h e q ns loc pre v) := by
  unfold newAttr newText alloc
  simp only [if_true]
  have hn : h.top + 1 ≠ h.top := by omega
  have k0 : ∀ (x : H), (x.upd h.top fun x => { x with data := v }).nd h.top = { x.nd h.top with data := v } := fun x => by simp [upd_nd]
  unfold setValue
  simp only [k0]
  simp only [H.sKids, upd_nd, if_true, clearOwner, if_neg (Ne.symm hn), if_neg hn, bnd_ok]
  congr 1
  unfold made H.upd
  simp only [H.mk.injEq]
  have e1 : e ≠ h.top := by omega
  have e2 : e ≠ h.top + 1 := by omega
  refine ⟨?_, by simp⟩
  funext j
  by_cases j1 : j = h.top
  · subst j1; simp [e1, e2]
  · by_cases j2 : j = h.top + 1
    · subst j2; simp
    · simp [j1, j2]

/-- `setAttribute(n, v)` (`ns` = None, the localName is what is behind the first colon) and `setAttributeNS(ns, n, v)`: when e has no attribute of that name (of that key), a new one comes to the end, and those that have the same key (the same name) go. When e has it, only its value changes, and that of its first Text; the attributes stay the same nodes in the same order. -/
def SetTextLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat) (q v : T), Has h e l →
  (Free h e l → q ∉ l.map (fun a => (h.nd a).name) → ∃ h', setAttribute e q v h = (.ok (), h') ∧
    Has h' e (l.filter (fun a => keyOf h a ≠ (none, some (afterColon q))) ++ [h.top]) ∧ Fresh h h' e q none none none v ∧ ∀ x < h.top, (h'.nd x).name = (h.nd x).name ∧ (h'.nd x).data = (h.nd x).data ∧ keyOf h' x = keyOf h x) ∧
  (∀ ns, Free h e l → (ns, some (nssplit q).2) ∉ l.map (keyOf h) → ∃ h', setAttributeNS e ns q v h = (.ok (), h') ∧
    Has h' e (l.filter (fun a => (h.nd a).name ≠ q) ++ [h.top]) ∧ Fresh h h' e q ns (some (nssplit q).2) (nssplit q).1 v ∧ ∀ x < h.top, (h'.nd x).name = (h.nd x).name ∧ (h'.nd x).data = (h.nd x).data ∧ keyOf h' x = keyOf h x)

theorem made_has {h : H} {e : Nat} {l : List Nat} (w : Has h e l) (f : Free h e l) (q : T) (ns loc pre : Option T) (v : T) :
    Has (made h e q ns loc pre v) e l ∧ (∀ x < h.top, (made h e q ns loc pre v).nd x = h.nd x ∧ keyOf (made h e q ns loc pre v) x = keyOf h x) := by
  have o : ∀ x < h.top, (made h e q ns loc pre v).nd x = h.nd x := fun x hx => by
    unfold made; simp only; rw [if_neg (by omega), if_neg (by omega)]
  have k : ∀ x < h.top, keyOf (made h e q ns loc pre v) x = keyOf h x := fun x hx => by unfold keyOf localName; rw [o x hx]
  have c1 : (table (fun a => ((made h e q ns loc pre v).nd a).name) l) = table (fun a => (h.nd a).name) l := table_congr _ fun a ha => by rw [o a (f.attr a ha).1]
  have c2 : (table (keyOf (made h e q ns loc pre v)) l) = table (keyOf h) l := table_congr _ fun a ha => k a (f.attr a ha).1
  have m1 : l.map (fun a => ((made h e q ns loc pre v).nd a).name) = l.map fun a => (h.nd a).name := List.map_congr_left fun a ha => by rw [o a (f.attr a ha).1]
  have m2 : l.map (keyOf (made h e q ns loc pre v)) = l.map (keyOf h) := List.map_congr_left fun a ha => k a (f.attr a ha).1
  refine ⟨⟨by rw [o e f.elem]; exact w.ty, by rw [o e f.elem, c1, c2]; exact w.dicts, by rw [m1]; exact w.names, by rw [m2]; exact w.keys, ?_, ?_, ?_, ?_⟩, fun x hx => ⟨o x hx, k x hx⟩⟩
  · intro a ha; rw [o a (f.attr a ha).1]; exact w.own a ha
  · intro a ha; rw [o a (f.attr a ha).1]; exact ⟨(w.attr a ha).1, fun t ht => by rw [o t ((f.attr a ha).2 t ht)]; exact (w.attr a ha).2 t ht⟩
  · intro a ha; rw [o a (f.attr a ha).1]; exact w.idDoc a ha
  · intro n d hd
    have hd' : ∃ m, (h.nd m).doc = some d := by
      by_cases n1 : n = h.top
      · subst n1; unfold made at hd; simp at hd; exact ⟨e, hd⟩
      · by_cases n2 : n = h.top + 1
        · subst n2; unfold made at hd; simp at hd
        · unfold made at hd; simp only [if_neg n1, if_neg n2] at hd; exact ⟨n, hd⟩
    obtain ⟨m, hm⟩ := hd'
    rw [o d (f.doc m d hm)]; exact w.docs m d hm

theorem put_new {h : H} {e : Nat} {l : List Nat} (w : Has h e l) (f : Free h e l) (q : T) (ns loc pre : Option T) (v : T) (k : Key)
    (hk : k = (ns, match loc with | some x => some x | none => some (afterColon q))) :
    ∃ h' r, setAttributeNode e h.top (made h e q ns loc pre v) = (.ok r, h') ∧ Has h' e (l.filter (fun a => (h.nd a).name ≠ q ∧ keyOf h a ≠ k) ++ [h.top]) ∧ Fresh h h' e q ns loc pre v ∧
      ∀ x < h.top, (h'.nd x).name = (h.nd x).name ∧ (h'.nd x).data = (h.nd x).data ∧ keyOf h' x = keyOf h x := by
  obtain ⟨w1, o⟩ := made_has w f q ns loc pre v
  have t0 : (made h e q ns loc pre v).nd h.top = { ty := 2, name := q, ns := ns, pre := pre, loc := loc.map some, data := v, kids := [h.top + 1], doc := (h.nd e).doc } := by unfold made; simp
  have t1 : (made h e q ns loc pre v).nd (h.top + 1) = { ty := 3, name := cs "#text", data := v } := by unfold made; simp
  have kt : keyOf (made h e q ns loc pre v) h.top = k := by
    unfold keyOf localName; rw [t0, hk]; cases loc <;> simp
  obtain ⟨h', r, e1, W, _, a3, a4, a5⟩ := (setNodeLaw_proven _ e h.top l w1 (by rw [t0]) (by rw [t0]; simp [t1]) (by rw [t0]; simp)).2 (by rw [t0]; exact .inl rfl)
  have oth : others (made h e q ns loc pre v) l h.top = l.filter (fun a => (h.nd a).name ≠ q ∧ keyOf h a ≠ k) := by
    unfold others; apply List.filter_congr; intro b hb
    have := (f.attr b hb).1
    rw [kt, (o b this).1, (o b this).2, t0]
    have : b ≠ h.top := by omega
    simp [this]
  refine ⟨h', r, e1, by rw [← oth]; exact W, ⟨?_, ?_⟩, fun x hx => ?_⟩
  · have := a5 (fun hm => by have := (f.attr _ hm).1; omega) (by have := f.elem; omega) (fun b hb hm => by rw [(o b (f.attr b hb).1).1] at hm; have := (f.attr b hb).2 _ hm; omega)
    rw [t0] at this; exact this
  · have := a4 (h.top + 1) (by have := f.elem; omega) (by omega) (fun b hb _ => ⟨by have := (f.attr b hb).1; omega, fun hm => by rw [(o b (f.attr b hb).1).1] at hm; have := (f.attr b hb).2 _ hm; omega⟩)
    rw [t1] at this; exact this
  · obtain ⟨b1, b2, b3, _⟩ := a3 x
    exact ⟨by rw [b1, (o x hx).1], by rw [b3, (o x hx).1], by rw [b2, (o x hx).2]⟩

theorem setTextLaw_proven : SetTextLaw := by
  intro h e l q v w
  constructor
  · intro f hq
    obtain ⟨h', r, e1, W, F, r1⟩ := put_new w f q none none none v (none, some (afterColon q)) rfl
    refine ⟨h', ?_, ?_, F, r1⟩
    · unfold setAttribute
      rw [(get_node w).1, dget_none _ hq]
      have := made_eq h e q none none none v f.elem fun a h => bnd (setAttributeNode e a h) fun _ h => (.ok (), h)
      simp only [e1, bnd_ok] at this
      exact this
    · have : l.filter (fun a => (h.nd a).name ≠ q ∧ keyOf h a ≠ (none, some (afterColon q))) = l.filter (fun a => keyOf h a ≠ (none, some (afterColon q))) := by
        apply List.filter_congr; intro b hb
        have : (h.nd b).name ≠ q := fun hh => hq (hh ▸ List.mem_map_of_mem (f := fun a => (h.nd a).name) hb)
        simp [this]
      rw [← this]; exact W
  · intro ns f hq
    obtain ⟨h', r, e1, W, F, r1⟩ := put_new w f q ns (some (nssplit q).2) (nssplit q).1 v (ns, some (nssplit q).2) rfl
    refine ⟨h', ?_, ?_, F, r1⟩
    · unfold setAttributeNS
      simp only []
      rw [(get_node w).2, dget_none _ hq]
      have := made_eq h e q ns (some (nssplit q).2) (nssplit q).1 v f.elem fun a h => bnd (setAttributeNode e a h) fun _ h => (.ok (), h)
      simp only [e1, bnd_ok] at this
      exact this
    · have : l.filter (fun a => (h.nd a).name ≠ q ∧ keyOf h a ≠ (ns, some (nssplit q).2)) = l.filter (fun a => (h.nd a).name ≠ q) := by
        apply List.filter_congr; intro b hb
        have : keyOf h b ≠ (ns, some (nssplit q).2) := fun hh => hq (hh ▸ List.mem_map_of_mem hb)
        simp [this]
      rw [← this]; exact W

/-- `Attr._set_value`, and so `a.value = v`, `a.nodeValue = v`: the value and the data of the first Text are v, the id cache of the document of the ownerElement is empty, and nothing else changes; without a Text the value is set and then IndexError comes. -/
def SetValueLaw : Prop := ∀ (h : H) (a : Nat) (v : T),
  ((h.nd a).kids = [] → setValue a v h = (.error (err "IndexError" "list index out of range"), h.sData a v)) ∧
  (∀ t r, (h.nd a).kids = t :: r → t ≠ a → ∃ h', setValue a v h = (.ok (), h') ∧ h'.top = h.top ∧ (∀ e, (h.nd a).owner = some e → Emptied h' e) ∧ ∀ x, (h'.nd x).count = (h.nd x).count ∧
    But { h.nd x with data := if x = a ∨ x = t then v else (h.nd x).data } (h'.nd x) ∧ ((h.nd a).owner = none → h'.nd x = { h.nd x with data := if x = a ∨ x = t then v else (h.nd x).data }))
theorem setValueLaw_proven : SetValueLaw := by
  intro h a v
  constructor
  · intro hk
    unfold setValue; simp only [upd_nd, if_true, hk]; rfl
  · intro t r hk ta
    have hh : ∀ x, (((h.upd a fun x => { x with data := v }).upd t fun x => { x with data := v }).nd x) = { h.nd x with data := if x = a ∨ x = t then v else (h.nd x).data } := by
      intro x; simp only [upd_nd]
      by_cases x1 : x = a <;> by_cases x2 : x = t <;> simp [x1, x2, ta]
    have E : setValue a v h = (.ok (), (clearOwner a ((h.upd a fun x => { x with data := v }).upd t fun x => { x with data := v })).upd t fun x => { x with data := v }) := by
      unfold setValue; simp only [upd_nd, if_true, hk]
    refine ⟨_, E, ?_, ?_, fun x => ?_⟩
    · unfold clearOwner; split
      · simp [clearId_top]
      · rfl
    · intro e he
      have : clearOwner a ((h.upd a fun x => { x with data := v }).upd t fun x => { x with data := v }) = clearId e ((h.upd a fun x => { x with data := v }).upd t fun x => { x with data := v }) := by
        unfold clearOwner; rw [hh]; simp only [he]
      rw [this]
      have E1 := emptied_clear ((h.upd a fun x => { x with data := v }).upd t fun x => { x with data := v }) e
      intro d hd
      have f : ∀ (g : H) x, ((g.upd t fun x => { x with data := v }).nd x).ty = (g.nd x).ty ∧ ((g.upd t fun x => { x with data := v }).nd x).doc = (g.nd x).doc ∧
          ((g.upd t fun x => { x with data := v }).nd x).cache = (g.nd x).cache ∧ ((g.upd t fun x => { x with data := v }).nd x).stack = (g.nd x).stack := fun g x => by
        simp only [upd_nd]; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have := E1 d (by unfold docOf at hd ⊢; rw [(f _ e).1, (f _ e).2.1] at hd; exact hd)
      rw [(f _ d).2.2.1, (f _ d).2.2.2]; exact this
    · unfold clearOwner
      rw [hh]
      cases ho : (h.nd a).owner with
      | none =>
        simp only [ho]
        have : (((h.upd a fun x => { x with data := v }).upd t fun x => { x with data := v }).upd t fun x => { x with data := v }).nd x = { h.nd x with data := if x = a ∨ x = t then v else (h.nd x).data } := by
          rw [upd_nd, hh]; split
          · next x2 => simp [x2]
          · rfl
        rw [this]; exact ⟨rfl, rfl, fun _ => rfl⟩
      | some e =>
        simp only [ho]
        obtain ⟨b1, b2⟩ := clearId_but e ((h.upd a fun x => { x with data := v }).upd t fun x => { x with data := v }) x
        rw [hh] at b1 b2
        refine ⟨?_, ?_, fun hh => by cases hh⟩
        · rw [upd_nd]; by_cases x2 : x = t
          · rw [if_pos x2]; exact b2
          · rw [if_neg x2]; exact b2
        · rw [upd_nd]; by_cases x2 : x = t
          · rw [if_pos x2, b1]; unfold But; simp [x2]
          · rw [if_neg x2]; exact b1

/-- The value of an attribute that is there. With a new prefix the prefix and the name of the node change too, but `_attrs` keeps it under the old name. -/
def ChangeLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat) (a : Nat) (v : T), Has h e l → a ∈ l → (h.nd a).data ≠ v →
  setAttribute e (h.nd a).name v h = bnd (setValue a v h) (fun _ h1 => (.ok (), if (h1.nd a).isId = true then clearId e h1 else h1)) ∧
  setAttribute e (h.nd a).name (h.nd a).data h = (.ok (), h) ∧
  ∀ ns q, keyOf h a = (ns, some (nssplit q).2) → (h.nd a).pre = (nssplit q).1 → setAttributeNS e ns q (h.nd a).data h = (.ok (), h) ∧ setAttributeNS e ns q v h = setAttribute e (h.nd a).name v h
theorem clearOwner_pre (a : Nat) (g : H) (x : Nat) : ((clearOwner a g).nd x).pre = (g.nd x).pre := by
  unfold clearOwner; split
  · rw [(clearId_but _ _ _).1]
  · rfl
theorem upd_pre (g : H) (i x : Nat) (v : T) : ((g.upd i fun x => { x with data := v }).nd x).pre = (g.nd x).pre := by rw [upd_nd]; split <;> rfl
theorem setValue_pre (h : H) (a : Nat) (v : T) : ((setValue a v h).2.nd a).pre = (h.nd a).pre := by
  unfold setValue
  simp only []
  split
  · exact upd_pre _ _ _ _
  · simp only [upd_pre, clearOwner_pre]
theorem changeLaw_proven : ChangeLaw := by
  intro h e l a v w ha hv
  have g1 : getAttributeNode e (h.nd a).name h = some a := by rw [(get_node w).1]; exact dget_mem (fun a => (h.nd a).name) w.names ha
  have E : setAttribute e (h.nd a).name v h = bnd (setValue a v h) (fun _ h1 => (.ok (), if (h1.nd a).isId = true then clearId e h1 else h1)) := by
    unfold setAttribute; rw [g1]; simp only [if_pos (Ne.symm hv)]; rfl
  refine ⟨E, by unfold setAttribute; rw [g1]; simp, fun ns q hk hp => ?_⟩
  have g2 : getAttributeNodeNS e (ns, some (nssplit q).2) h = some a := by rw [(get_node w).2, ← hk]; exact dget_mem (keyOf h) w.keys ha
  constructor
  · unfold setAttributeNS; simp only [g2]; simp [hp]
  · rw [E]; unfold setAttributeNS; simp only [g2, if_pos (Ne.symm hv)]
    have pp := setValue_pre h a v
    cases hs : setValue a v h with
    | mk r h1 =>
      rw [hs] at pp
      cases r with
      | error _ => rfl
      | ok _ =>
        simp only [bnd_ok, clearIf]
        have : ((if (h1.nd a).isId = true then clearId e h1 else h1).nd a).pre = (nssplit q).1 := by
          rw [← hp, ← pp]; split
          · rw [(clearId_but e h1 a).1]
          · rfl
        rw [if_neg (by rw [this]; simp)]
end PyLean.TextLibs.Dom
