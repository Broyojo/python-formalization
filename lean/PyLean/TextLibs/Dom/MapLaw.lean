import PyLean.TextLibs.Dom.AttrText

/-! `NamedNodeMap` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-- The dicts are made, which `e.attributes` does (:917-919). -/
def Made (h : H) (e : Nat) : Prop := (h.nd e).attrs ≠ none
theorem made_dicts {h : H} {e : Nat} {l : List Nat} (w : Has h e l) (m : Made h e) : attrsOf h e = table (fun a => (h.nd a).name) l ∧ attrsNSOf h e = table (keyOf h) l := by
  rcases w.dicts with d | d
  · unfold attrsOf attrsNSOf; rw [d.1, d.2]; exact ⟨rfl, rfl⟩
  · exact absurd d.1 m

/-- `m[i]` of a list as Python has it, with None where that is an IndexError: i from the start, or from the end if it is negative -/
def At (l : List Nat) (i : Int) (r : Option Nat) : Prop :=
  (∀ a b x, l = a ++ x :: b → i = a.length ∨ i = -((b.length : Int) + 1) → r = some x) ∧ (i ≥ l.length ∨ i < -(l.length : Int) → r = none)
/-- Reading: the methods of the map of e, whose attributes are l -/
def MapGetLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat), Has h e l → Made h e →
  mapItems e h = l.map (fun a => ((h.nd a).name, (h.nd a).data)) ∧ mapItemsNS e h = l.map (fun a => (keyOf h a, (h.nd a).data)) ∧
  (attrsOf h e).map (·.1) = l.map (fun a => (h.nd a).name) ∧ (attrsNSOf h e).map (·.1) = l.map (keyOf h) ∧ (attrsOf h e).map (·.2) = l ∧ (attrsOf h e).length = l.length ∧
  (∀ i, At l i (mapItem e i h)) ∧
  (∀ a ∈ l, mapGet e (h.nd a).name h = .ok a ∧ mapGetNS e (keyOf h a) h = .ok a) ∧
  (∀ n, n ∉ l.map (fun a => (h.nd a).name) → mapGet e n h = .error (keyErr n)) ∧ (∀ k, k ∉ l.map (keyOf h) → mapGetNS e k h = .error (keyErrNS k))
theorem pick_map (f : α → β) (l : List α) (i : Int) : pick (l.map f) i = (pick l i).map f := by
  unfold pick; simp only [List.length_map, List.getElem?_map]; split
  · rfl
  · split <;> rfl
theorem pick_at (l : List Nat) (i : Int) : At l i (pick l i) := by
  constructor
  · rintro a b x rfl (rfl | rfl)
    · unfold pick; rw [if_pos (by omega)]; simp
    · unfold pick; rw [if_neg (by omega), if_pos (by simp; omega)]
      have : (((a ++ x :: b).length : Int) + -((b.length : Int) + 1)).toNat = a.length := by simp; omega
      rw [this]; simp
  · intro hi
    unfold pick
    split
    · rw [List.getElem?_eq_none (by omega)]
    · split
      · omega
      · rfl
theorem pick_mem {l : List Nat} {i : Int} {x : Nat} (h : pick l i = some x) : x ∈ l := by
  unfold pick at h; split at h
  · exact List.mem_of_getElem? h
  · split at h
    · exact List.mem_of_getElem? h
    · cases h
theorem mapGetLaw_proven : MapGetLaw := by
  intro h e l w m
  obtain ⟨d1, d2⟩ := made_dicts w m
  have k1 : (attrsOf h e).map (·.1) = l.map (fun a => (h.nd a).name) := by rw [d1]; simp [table]
  refine ⟨by unfold mapItems; rw [d1]; simp [table], by unfold mapItemsNS; rw [d1]; simp [table], k1, by rw [d2]; simp [table, Function.comp_def], by rw [d1]; simp [table, Function.comp_def], by rw [d1]; simp [table], fun i => ?_, fun a ha => ?_, fun n hn => ?_, fun k hk => ?_⟩
  · have : mapItem e i h = pick l i := by
      unfold mapItem; rw [k1, pick_map]
      cases hp : pick l i with
      | none => rfl
      | some x => simp only [Option.map_some]; rw [d1]; exact dget_mem (fun a => (h.nd a).name) w.names (pick_mem hp)
    rw [this]; exact pick_at l i
  · unfold mapGet mapGetNS; rw [d1, d2, dget_mem (fun a => (h.nd a).name) w.names ha, dget_mem (keyOf h) w.keys ha]; exact ⟨rfl, rfl⟩
  · unfold mapGet; rw [d1, dget_none _ hn]
  · unfold mapGetNS; rw [d2, dget_none _ hk]

/-! ### An attribute goes -/
/-- The dicts of e are those of the attributes l', and the ids in it are m fewer; nothing else of e differs. -/
def Shrunk (h h' : H) (e : Nat) (l' : List Nat) (m : Int) : Prop :=
  But { h.nd e with attrs := some (table (fun a => (h.nd a).name) l'), attrsNS := some (table (keyOf h) l'), magic := (h.nd e).magic - m } (h'.nd e)
/-- `Attr.unlink` of an attribute o of e: it leaves the dicts and has no children, its Text has neither parent nor document; its ownerElement stays, and if it was an id, the two counts are one less. -/
def UnlinkAttrLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat) (o : Nat), Has h e l → o ∈ l → ∃ h', attrUnlink o h = (.ok (), h') ∧ Has h' e (l.erase o) ∧ h'.top = h.top ∧
  Shrunk h h' e (l.erase o) (if (h.nd o).isId = true then 1 else 0) ∧ But { h.nd o with kids := [], isId := false } (h'.nd o) ∧
  (∀ t ∈ (h.nd o).kids, But { h.nd t with parent := none, doc := none, prev := none, next := none } (h'.nd t)) ∧
  (∀ x, x ≠ e → x ≠ o → x ∉ (h.nd o).kids → But (h.nd x) (h'.nd x)) ∧
  (∀ d, (h'.nd d).count = (h.nd d).count - (if (h.nd o).isId = true ∧ (h.nd o).doc = some d then 1 else 0)) ∧ ∀ d, (h'.nd d).cache = (h.nd d).cache ∧ (h'.nd d).stack = (h.nd d).stack
theorem unlinkAttrLaw_proven : UnlinkAttrLaw := by
  intro h e l o w ho
  have ho2 := w.attr o ho
  have oe : o ≠ e := by rintro rfl; rw [w.ty] at ho2; cases ho2.1
  have eO := Ne.symm oe
  have te : e ∉ (h.nd o).kids := fun hm => by have := ho2.2 e hm; rw [w.ty] at this; cases this
  have tO : o ∉ (h.nd o).kids := fun hm => by have := ho2.2 o hm; rw [ho2.1] at this; cases this
  obtain ⟨h2, e2, t2, n1, n2, n3⟩ := unlinkOwner_ok w ho
  have k2 : (h2.nd o).kids = (h.nd o).kids := by rw [n2]
  have E : attrUnlink o h = (.ok (), (((h.nd o).kids.foldl (fun h k => unlinkLeaf k h) h2).sKids o [])) := by
    unfold attrUnlink; simp only [e2, bnd_ok, k2]
  have r1 : (((h.nd o).kids.foldl (fun h k => unlinkLeaf k h) h2).sKids o []).nd e = h2.nd e := by simp only [H.sKids, upd_nd, if_neg eO, fold_leaf, if_neg te]
  have r2 : (((h.nd o).kids.foldl (fun h k => unlinkLeaf k h) h2).sKids o []).nd o = { h.nd o with kids := [], isId := false } := by
    simp only [H.sKids, upd_nd, if_true, fold_leaf, if_neg tO, n2]
  have r3 : ∀ t ∈ (h.nd o).kids, (((h.nd o).kids.foldl (fun h k => unlinkLeaf k h) h2).sKids o []).nd t = { h2.nd t with parent := none, doc := none, prev := none, next := none } := fun t ht => by
    have t1 : t ≠ o := by rintro rfl; exact tO ht
    simp only [H.sKids, upd_nd, if_neg t1, fold_leaf, if_pos ht]
  have r4 : ∀ x, x ≠ e → x ≠ o → x ∉ (h.nd o).kids → (((h.nd o).kids.foldl (fun h k => unlinkLeaf k h) h2).sKids o []).nd x = h2.nd x := fun x x1 x2 x3 => by
    simp only [H.sKids, upd_nd, if_neg x2, fold_leaf, if_neg x3]
  have cs : ∀ x, x = o ∨ x = e ∨ x ∈ (h.nd o).kids ∨ (x ≠ e ∧ x ≠ o ∧ x ∉ (h.nd o).kids) := fun x => by
    by_cases x1 : x = o; · exact .inl x1
    by_cases x2 : x = e; · exact .inr (.inl x2)
    by_cases x3 : x ∈ (h.nd o).kids; · exact .inr (.inr (.inl x3))
    exact .inr (.inr (.inr ⟨x2, x1, x3⟩))
  have tne : ∀ t ∈ (h.nd o).kids, t ≠ e ∧ t ≠ o := fun t ht => ⟨by rintro rfl; exact te ht, by rintro rfl; exact tO ht⟩
  generalize hg : ((h.nd o).kids.foldl (fun h k => unlinkLeaf k h) h2).sKids o [] = g at *
  have gt : g.top = h.top := by rw [← hg]; simp [H.sKids, fold_top, t2]
  have K0 : ∀ x, (g.nd x).ty = (h.nd x).ty ∧ (g.nd x).name = (h.nd x).name ∧ (g.nd x).loc = (h.nd x).loc ∧ (g.nd x).ns = (h.nd x).ns ∧ (g.nd x).owner = (h.nd x).owner ∧ (g.nd x).data = (h.nd x).data := by
    intro x
    rcases cs x with rfl | rfl | x3 | ⟨x1, x2, x3⟩
    · rw [r2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [r1, n1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [r3 x x3, n3 x (tne x x3).1 (tne x x3).2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [r4 x x1 x2 x3, n3 x x1 x2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have K : Keeps h g := ⟨fun x => (K0 x).1, fun x => (K0 x).2.1, fun x => keyOf_eq (K0 x).1 (K0 x).2.2.1 (K0 x).2.1 (K0 x).2.2.2.1, fun x => (K0 x).2.2.2.2.1, fun x => (K0 x).2.2.2.2.2⟩
  have nl := nodup_of_map _ w.names
  have w' : Has h e l := w
  have me : ∀ a ∈ l.erase o, a ∈ l ∧ g.nd a = { h.nd a with count := (g.nd a).count } := fun a ha => by
    have h1 := (nl.mem_erase_iff).1 ha
    have h2 := (w.attr a h1.2).1
    have x1 : a ≠ e := fun e1 => by rw [e1, w.ty] at h2; cases h2
    have x3 : a ∉ (h.nd o).kids := fun hm => by have := ho2.2 a hm; rw [h2] at this; cases this
    exact ⟨h1.2, by rw [r4 a x1 h1.1 x3, n3 a x1 h1.1]⟩
  have ke : keyOf g = keyOf h := funext K.key
  refine ⟨g, E, ⟨by rw [K.ty]; exact w.ty, .inl ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, gt, by rw [Shrunk, r1, n1]; rfl, by rw [r2]; rfl, ?_, ?_, ?_, ?_⟩
  · rw [ke, r1, n1]; simp only [K.name]; constructor <;> first | rfl | trivial
  · simp only [K.name]; exact w.names.sublist ((List.erase_sublist).map _)
  · rw [ke]; exact w.keys.sublist ((List.erase_sublist).map _)
  · intro a ha; rw [K.owner]; exact w.own a (me a ha).1
  · intro a ha; refine ⟨by rw [K.ty]; exact (w.attr a (me a ha).1).1, fun t ht => ?_⟩
    rw [K.ty]; rw [(me a ha).2] at ht; exact (w.attr a (me a ha).1).2 t ht
  · intro a ha hi; rw [(me a ha).2] at hi ⊢; exact w.idDoc a (me a ha).1 hi
  · intro n d hd
    rw [K.ty]
    rcases cs n with rfl | rfl | x3 | ⟨x1, x2, x3⟩
    · rw [r2] at hd; exact w.docs n d hd
    · rw [r1, n1] at hd; exact w.docs n d hd
    · rw [r3 n x3] at hd; cases hd
    · rw [r4 n x1 x2 x3, n3 n x1 x2] at hd; exact w.docs n d hd
  · intro t ht; rw [r3 t ht, n3 t (tne t ht).1 (tne t ht).2]; rfl
  · intro x x1 x2 x3; rw [r4 x x1 x2 x3, n3 x x1 x2]; rfl
  · intro d
    rcases cs d with rfl | rfl | x3 | ⟨x1, x2, x3⟩
    · have : (h.nd d).doc ≠ some d := fun hh => by have := w.docs d d hh; rw [ho2.1] at this; cases this
      rw [r2]; simp [this]
    · have : (h.nd o).doc ≠ some d := fun hh => by have := w.docs o d hh; rw [w.ty] at this; cases this
      rw [r1, n1]; simp [this]
    · rw [r3 d x3, n3 d (tne d x3).1 (tne d x3).2]
    · rw [r4 d x1 x2 x3, n3 d x1 x2]
  · intro d
    rcases cs d with rfl | rfl | x3 | ⟨x1, x2, x3⟩
    · rw [r2]; exact ⟨rfl, rfl⟩
    · rw [r1, n1]; exact ⟨rfl, rfl⟩
    · rw [r3 d x3, n3 d (tne d x3).1 (tne d x3).2]; exact ⟨rfl, rfl⟩
    · rw [r4 d x1 x2 x3, n3 d x1 x2]; exact ⟨rfl, rfl⟩

/-- `del m[name]`, `del m[key]`: like `Attr.unlink`, with empty id caches; without the attribute KeyError. `removeNamedItem(NS)`: the attribute keeps its Text and its isId and has no ownerElement; without it NotFoundErr. -/
def MapDelLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat), Has h e l → Made h e →
  (∀ a ∈ l, (∀ k, k = .inl (h.nd a).name ∨ k = .inr (keyOf h a) → mapDel e k h = attrUnlink a (clearId e h)) ∧
    ∃ h', removeNamedItem e (h.nd a).name h = (.ok a, h') ∧ removeNamedItemNS e (keyOf h a) h = (.ok a, h') ∧ Has h' e (l.erase a) ∧ Emptied h' e ∧
      Shrunk h h' e (l.erase a) 0 ∧ But { h.nd a with owner := none } (h'.nd a) ∧ (∀ x, x ≠ e → x ≠ a → But (h.nd x) (h'.nd x)) ∧ ∀ x, (h'.nd x).count = (h.nd x).count) ∧
  (∀ n, n ∉ l.map (fun a => (h.nd a).name) → mapDel e (.inl n) h = (.error (keyErr n), h) ∧ removeNamedItem e n h = (.error notFound, h)) ∧
  (∀ k, k ∉ l.map (keyOf h) → mapDel e (.inr k) h = (.error (keyErrNS k), h) ∧ removeNamedItemNS e k h = (.error notFound, h))
theorem mapDelLaw_proven : MapDelLaw := by
  intro h e l w m
  obtain ⟨_, _, _, _, _, _, _, G1, G2, G3⟩ := mapGetLaw_proven h e l w m
  obtain ⟨d1, d2⟩ := made_dicts w m
  refine ⟨fun a ha => ⟨?_, ?_⟩, fun n hn => ?_, fun k hk => ?_⟩
  · rintro k (rfl | rfl)
    · unfold mapDel; simp only [(G1 a ha).1, w.own a ha]
    · unfold mapDel; simp only [(G1 a ha).2, w.own a ha]
  · obtain ⟨wc, kc⟩ := has_clear e w
    have b := clearId_but e h
    have mc : Made (clearId e h) e := by unfold Made; rw [(b e).1]; exact m
    obtain ⟨c1, c2⟩ := made_dicts wc mc
    have nm : ∀ x, ((clearId e h).nd x).name = (h.nd x).name := fun x => by rw [(b x).1]
    have ke : keyOf (clearId e h) = keyOf h := funext kc
    simp only [nm] at c1; rw [ke] at c2
    have ae : a ≠ e := fun hh => by have := (w.attr a ha).1; rw [hh, w.ty] at this; cases this
    have ea := Ne.symm ae
    have g1 := dget_mem (fun a => (h.nd a).name) w.names ha
    have g2 := dget_mem (keyOf h) w.keys ha
    have p1 := ddel_mem (fun a => (h.nd a).name) w.names ha
    have p2 := ddel_mem (keyOf h) w.keys ha
    let A := table (fun a => (h.nd a).name) (l.erase a)
    let B := table (keyOf h) (l.erase a)
    let g := (sAttrsNS e (some B) (sAttrs e (some A) (clearId e h))).upd a fun x => { x with owner := none }
    have comm : sAttrs e (some A) (sAttrsNS e (some B) (clearId e h)) = sAttrsNS e (some B) (sAttrs e (some A) (clearId e h)) := by
      unfold sAttrs sAttrsNS H.upd; simp only [H.mk.injEq, and_true]; funext j; split <;> rfl
    have k3 : keyOf (sAttrs e (some A) (clearId e h)) a = keyOf h a := by rw [← kc]; apply keyOf_eq <;> simp [sAttrs, upd_nd, ae]
    have k4 : ((sAttrsNS e (some B) (clearId e h)).nd a).name = (h.nd a).name := by simp [sAttrsNS, upd_nd, ae, nm]
    have q1 : attrsNSOf (sAttrs e (some A) (clearId e h)) e = table (keyOf h) l := by rw [← c2]; simp [attrsNSOf, sAttrs, upd_nd]
    have q2 : attrsOf (sAttrsNS e (some B) (clearId e h)) e = table (fun a => (h.nd a).name) l := by rw [← c1]; simp [attrsOf, sAttrsNS, upd_nd]
    have E1 : removeNamedItem e (h.nd a).name h = (.ok a, g) := by
      unfold removeNamedItem; rw [d1, g1]
      simp only [nm, c1, g1, p1, Option.isNone_some, Bool.false_eq_true, if_false]
      simp only [show table (fun a => (h.nd a).name) (l.erase a) = A from rfl, k3, q1, g2, p2, Option.isNone_some, Bool.false_eq_true, if_false]; rfl
    have E2 : removeNamedItemNS e (keyOf h a) h = (.ok a, g) := by
      unfold removeNamedItemNS; rw [d2, g2]
      simp only [kc, c2, g2, p2, Option.isNone_some, Bool.false_eq_true, if_false]
      simp only [show table (keyOf h) (l.erase a) = B from rfl, k4, q2, g1, p1, Option.isNone_some, Bool.false_eq_true, if_false]
      simp only [show table (fun a => (h.nd a).name) (l.erase a) = A from rfl, comm]; rfl
    have ge : But { h.nd e with attrs := some A, attrsNS := some B } (g.nd e) := by simp only [g, sAttrs, sAttrsNS, upd_nd, if_neg ea, if_true]; rw [(b e).1]; rfl
    have ga : But { h.nd a with owner := none } (g.nd a) := by simp only [g, sAttrs, sAttrsNS, upd_nd, if_neg ae, if_true]; rw [(b a).1]; rfl
    have gx : ∀ x, x ≠ e → x ≠ a → But (h.nd x) (g.nd x) := fun x x1 x2 => by simp only [g, sAttrs, sAttrsNS, upd_nd, if_neg x1, if_neg x2]; exact (b x).1
    have K0 : ∀ x, (g.nd x).ty = (h.nd x).ty ∧ (g.nd x).name = (h.nd x).name ∧ (g.nd x).loc = (h.nd x).loc ∧ (g.nd x).ns = (h.nd x).ns ∧ (g.nd x).kids = (h.nd x).kids ∧ (g.nd x).doc = (h.nd x).doc ∧ (g.nd x).isId = (h.nd x).isId := fun x => by
      by_cases x1 : x = e
      · subst x1; rw [ge]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases x2 : x = a
        · subst x2; rw [ga]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [gx x x1 x2]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have kg : keyOf g = keyOf h := funext fun x => keyOf_eq (K0 x).1 (K0 x).2.2.1 (K0 x).2.1 (K0 x).2.2.2.1
    have nl := nodup_of_map _ w.names
    refine ⟨g, E1, E2, ⟨by rw [(K0 e).1]; exact w.ty, .inl ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, by simpa [Shrunk] using ge, ga, gx, fun x => ?_⟩
    · rw [kg, ge]; simp only [(K0 _).2.1]; exact ⟨rfl, rfl⟩
    · simp only [(K0 _).2.1]; exact w.names.sublist ((List.erase_sublist).map _)
    · rw [kg]; exact w.keys.sublist ((List.erase_sublist).map _)
    · intro b hb
      have hb' := (nl.mem_erase_iff).1 hb
      have be : b ≠ e := fun hh => by have := (w.attr b hb'.2).1; rw [hh, w.ty] at this; cases this
      rw [gx b be hb'.1]; exact w.own b hb'.2
    · intro b hb
      have hb' := (nl.mem_erase_iff).1 hb
      rw [(K0 b).1, (K0 b).2.2.2.2.1]; exact ⟨(w.attr b hb'.2).1, fun t ht => by rw [(K0 t).1]; exact (w.attr b hb'.2).2 t ht⟩
    · intro b hb hi
      have hb' := (nl.mem_erase_iff).1 hb
      rw [(K0 b).2.2.2.2.2.2] at hi; rw [(K0 b).2.2.2.2.2.1]; exact w.idDoc b hb'.2 hi
    · intro n d hd; rw [(K0 n).2.2.2.2.2.1] at hd; rw [(K0 d).1]; exact w.docs n d hd
    · intro d hd
      have : docOf (clearId e h) e = some d := by
        unfold docOf at hd ⊢; rw [(K0 e).1, (K0 e).2.2.2.2.2.1] at hd; rw [(b e).1]; exact hd
      have := emptied_clear h e d this
      simp only [g, sAttrs, sAttrsNS, upd_nd]; split <;> (repeat' split) <;> exact this
    · simp only [g, sAttrs, sAttrsNS, upd_nd]; split <;> (repeat' split) <;> exact (b x).2
  · unfold mapDel; simp only [G2 n hn]
    exact ⟨trivial, by unfold removeNamedItem; rw [d1, dget_none _ hn]⟩
  · unfold mapDel; simp only [G3 k hk]
    exact ⟨trivial, by unfold removeNamedItemNS; rw [d2, dget_none _ hk]⟩

/-! ### An attribute comes -/
theorem joined {h3 g : H} {e a : Nat} {l' : List Nat} (w3 : Has h3 e l') (n3 : Made h3 e) (ae : a ≠ e) (ta : (h3.nd a).ty = 2) (tk : ∀ t ∈ (h3.nd a).kids, (h3.nd t).ty = 3)
    (hi : (h3.nd a).isId = true → (h3.nd a).doc ≠ none) (nn : (h3.nd a).name ∉ l'.map fun b => (h3.nd b).name) (nk : keyOf h3 a ∉ l'.map (keyOf h3))
    (p1 : ∀ x, x ≠ e → x ≠ a → But (h3.nd x) (g.nd x)) (p2 : But { h3.nd a with owner := some e } (g.nd a))
    (p3 : But { h3.nd e with attrs := some (dput (h3.nd a).name a (attrsOf h3 e)), attrsNS := some (dput (keyOf h3 a) a (attrsNSOf h3 e)) } (g.nd e)) :
    Has g e (l' ++ [a]) ∧ ∀ x, (g.nd x).name = (h3.nd x).name ∧ (g.nd x).data = (h3.nd x).data ∧ keyOf g x = keyOf h3 x := by
  have D := w3.dicts.resolve_right fun d => n3 d.1
  have fin : ∀ x, (g.nd x).ty = (h3.nd x).ty ∧ (g.nd x).name = (h3.nd x).name ∧ (g.nd x).loc = (h3.nd x).loc ∧ (g.nd x).ns = (h3.nd x).ns ∧
      (g.nd x).owner = (if x = a then some e else (h3.nd x).owner) ∧ (g.nd x).data = (h3.nd x).data ∧ (g.nd x).doc = (h3.nd x).doc ∧ (g.nd x).kids = (h3.nd x).kids ∧ (g.nd x).isId = (h3.nd x).isId := by
    intro x
    by_cases x1 : x = a
    · subst x1; rw [p2]; simp
    · by_cases x2 : x = e
      · subst x2; rw [p3]; simp [x1]
      · rw [p1 x x2 x1]; simp [x1]
  have keF : ∀ x, keyOf g x = keyOf h3 x := fun x => keyOf_eq (fin x).1 (fin x).2.2.1 (fin x).2.1 (fin x).2.2.2.1
  have keF' : keyOf g = keyOf h3 := funext keF
  refine ⟨?_, fun x => ⟨(fin x).2.1, (fin x).2.2.2.2.2.1, keF x⟩⟩
  refine ⟨by rw [(fin e).1]; exact w3.ty, .inl ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [(fin _).2.1]; rw [p3]; simp only [attrsOf, D.1, Option.getD_some]; congr 1; exact dput_new (fun b => (h3.nd b).name) nn
  · rw [keF', p3]; simp only [attrsNSOf, D.2, Option.getD_some]; congr 1; exact dput_new (keyOf h3) nk
  · simp only [(fin _).2.1, List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]; exact ⟨w3.names, by simp, by rintro x hx y hy rfl; simp only [List.mem_singleton] at hy; exact nn (hy ▸ hx)⟩
  · rw [keF']; simp only [List.map_append, List.map_cons, List.map_nil]
    rw [List.nodup_append]; exact ⟨w3.keys, by simp, by rintro x hx y hy rfl; simp only [List.mem_singleton] at hy; exact nk (hy ▸ hx)⟩
  · intro b hb; rw [(fin b).2.2.2.2.1]; split
    · rfl
    · next hh => exact w3.own b (by simpa [hh] using hb)
  · intro b hb
    by_cases hba : b = a
    · subst hba; exact ⟨by rw [(fin b).1]; exact ta, fun t ht => by rw [(fin b).2.2.2.2.2.2.2.1] at ht; rw [(fin t).1]; exact tk t ht⟩
    · have hb' : b ∈ l' := by simpa [hba] using hb
      exact ⟨by rw [(fin b).1]; exact (w3.attr b hb').1, fun t ht => by rw [(fin b).2.2.2.2.2.2.2.1] at ht; rw [(fin t).1]; exact (w3.attr b hb').2 t ht⟩
  · intro b hb hib
    rw [(fin b).2.2.2.2.2.2.2.2] at hib; rw [(fin b).2.2.2.2.2.2.1]
    by_cases hba : b = a
    · subst hba; exact hi hib
    · exact w3.idDoc b (by simpa [hba] using hb) hib
  · intro n d hd; rw [(fin n).2.2.2.2.2.2.1] at hd; rw [(fin d).1]; exact w3.docs n d hd

/-- `setNamedItem(a)` (`setNamedItemNS` calls it, `m[...] = a` calls it and gives nothing back): what is no Attr is refused. An Attr takes the place of the one with its name, which is the result and may be a itself; it comes to the end. This is for an a whose key no attribute of another name has; and an a that another element owns is not refused. -/
def MapSetLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat) (a : Nat), Has h e l → Made h e →
  ((h.nd a).ty ≠ 2 → setNamedItem e a h = (.error ⟨"HierarchyRequestErr", [.s (rep h a ++ cs " cannot be child of <xml.dom.minidom.NamedNodeMap object at @?>")]⟩, h) ∧
    setItemNode e a h = (.error (err "TypeError" "value must be a string or Attr object"), h)) ∧
  ((h.nd a).ty = 2 → (∀ t ∈ (h.nd a).kids, (h.nd t).ty = 3) → ((h.nd a).isId = true → (h.nd a).doc ≠ none) → (∀ b ∈ l, (h.nd b).name ≠ (h.nd a).name → keyOf h b ≠ keyOf h a) →
    ∃ h', setNamedItem e a h = (.ok (l.find? fun b => (h.nd b).name = (h.nd a).name), h') ∧ setItemNode e a h = (.ok (), h') ∧ Has h' e ((l.filter fun b => (h.nd b).name ≠ (h.nd a).name) ++ [a]) ∧
      Emptied h' e ∧ ∀ x, (h'.nd x).name = (h.nd x).name ∧ (h'.nd x).data = (h.nd x).data ∧ keyOf h' x = keyOf h x)
theorem mapSetLaw_proven : MapSetLaw := by
  intro h e l a w m
  refine ⟨fun t => ⟨by unfold setNamedItem; rw [if_pos t], by unfold setItemNode; rw [if_pos t]⟩, fun ta tk hi hk => ?_⟩
  have ae : a ≠ e := by rintro rfl; rw [w.ty] at ta; cases ta
  obtain ⟨d1, d2⟩ := made_dicts w m
  -- the old one goes
  obtain ⟨h1, e1, w1, m1, K, tk1, hi1⟩ : ∃ h1, (match l.find? (fun b => (h.nd b).name = (h.nd a).name) with | some o => attrUnlink o h | none => (.ok (), h)) = (.ok (), h1) ∧
      Has h1 e (l.filter fun b => (h.nd b).name ≠ (h.nd a).name) ∧ Made h1 e ∧ (∀ x, (h1.nd x).ty = (h.nd x).ty ∧ (h1.nd x).name = (h.nd x).name ∧ (h1.nd x).data = (h.nd x).data ∧ keyOf h1 x = keyOf h x) ∧
      (∀ t ∈ (h1.nd a).kids, t ∈ (h.nd a).kids) ∧ ((h1.nd a).isId = true → (h1.nd a).doc ≠ none) := by
    cases hf : l.find? (fun b => (h.nd b).name = (h.nd a).name) with
    | none =>
      have : (l.filter fun b => (h.nd b).name ≠ (h.nd a).name) = l := by
        rw [List.filter_eq_self]; intro b hb; have := List.find?_eq_none.1 hf b hb; simpa using this
      exact ⟨h, rfl, by rw [this]; exact w, m, fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ h => h, hi⟩
    | some o =>
      have ho := List.mem_of_find?_eq_some hf
      have no : (h.nd o).name = (h.nd a).name := by simpa using List.find?_some hf
      obtain ⟨h1, e1, w1, _, s1, s2, s3, s4, _⟩ := unlinkAttrLaw_proven h e l o w ho
      have ho2 := w.attr o ho
      have fl : (l.filter fun b => (h.nd b).name ≠ (h.nd a).name) = l.erase o := by
        rw [(nodup_of_map _ w.names).erase_eq_filter]; apply List.filter_congr; intro b hb
        have : (h.nd b).name = (h.nd a).name ↔ b = o := ⟨fun hh => by
          have x1 := dget_mem (fun a => (h.nd a).name) w.names hb
          have x2 := dget_mem (fun a => (h.nd a).name) w.names ho
          simp only [hh] at x1; simp only [no] at x2; rw [x1] at x2; exact Option.some.inj x2, fun hh => hh ▸ no⟩
        by_cases hh : b = o
        · simp [hh, no]
        · have h9 : (h.nd b).name ≠ (h.nd a).name := fun h8 => hh (this.1 h8)
          simp [hh, h9]
      have cs : ∀ x, x = o ∨ x = e ∨ x ∈ (h.nd o).kids ∨ (x ≠ e ∧ x ≠ o ∧ x ∉ (h.nd o).kids) := fun x => by
        by_cases x1 : x = o; · exact .inl x1
        by_cases x2 : x = e; · exact .inr (.inl x2)
        by_cases x3 : x ∈ (h.nd o).kids; · exact .inr (.inr (.inl x3))
        exact .inr (.inr (.inr ⟨x2, x1, x3⟩))
      have K0 : ∀ x, (h1.nd x).ty = (h.nd x).ty ∧ (h1.nd x).name = (h.nd x).name ∧ (h1.nd x).loc = (h.nd x).loc ∧ (h1.nd x).ns = (h.nd x).ns ∧ (h1.nd x).data = (h.nd x).data := fun x => by
        rcases cs x with rfl | rfl | x3 | ⟨x1, x2, x3⟩
        · rw [s2]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [s1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [s3 x x3]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        · rw [s4 x x1 x2 x3]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      refine ⟨h1, e1, by rw [fl]; exact w1, by unfold Made; rw [s1]; simp, fun x => ⟨(K0 x).1, (K0 x).2.1, (K0 x).2.2.2.2, keyOf_eq (K0 x).1 (K0 x).2.2.1 (K0 x).2.1 (K0 x).2.2.2.1⟩, ?_, ?_⟩
      · by_cases x1 : a = o
        · intro t ht; rw [x1, s2] at ht; cases ht
        · rw [s4 a ae x1 fun hm => by have := ho2.2 a hm; rw [ta] at this; cases this]; exact fun _ h => h
      · by_cases x1 : a = o
        · intro ht; rw [x1, s2] at ht; cases ht
        · rw [s4 a ae x1 fun hm => by have := ho2.2 a hm; rw [ta] at this; cases this]; exact hi
  let g0 := (sAttrsNS e (some (dput (keyOf h1 a) a (attrsNSOf h1 e))) (sAttrs e (some (dput (h1.nd a).name a (attrsOf h1 e))) h1)).upd a fun x => { x with owner := some e }
  have k3 : ∀ v, keyOf (sAttrs e v h1) a = keyOf h1 a := fun v => by apply keyOf_eq <;> simp [sAttrs, upd_nd, ae]
  have q1 : ∀ v, attrsNSOf (sAttrs e v h1) e = attrsNSOf h1 e := fun v => by simp [attrsNSOf, sAttrs, upd_nd]
  have E : setNamedItem e a h = (.ok (l.find? fun b => (h.nd b).name = (h.nd a).name), clearId e g0) := by
    unfold setNamedItem
    rw [if_neg (by simp [ta]), d1, find_eq_dget]
    simp only []
    refine (congrArg (fun r => bnd r _) e1).trans ?_
    simp only [bnd_ok, k3, q1]; rfl
  have b := clearId_but e g0
  have ea := Ne.symm ae
  obtain ⟨W, R⟩ := joined (g := clearId e g0) w1 m1 ae (by rw [(K a).1]; exact ta) (fun t ht => by rw [(K t).1]; exact tk t (tk1 t ht)) hi1
    (by simp only [(K _).2.1]; simp) (by simp only [(K _).2.2.2, List.mem_map, not_exists, not_and]; intro x hx
                                         have hx' : x ∈ l ∧ (h.nd x).name ≠ (h.nd a).name := by simpa using hx
                                         exact hk x hx'.1 hx'.2)
    (fun x x1 x2 => by have := (b x).1; unfold But at this ⊢; rw [this]; simp only [g0, sAttrs, sAttrsNS, upd_nd, if_neg x1, if_neg x2])
    (by have := (b a).1; unfold But at this ⊢; rw [this]; simp only [g0, sAttrs, sAttrsNS, upd_nd, if_neg ae, if_true])
    (by have := (b e).1; unfold But at this ⊢; rw [this]; simp only [g0, sAttrs, sAttrsNS, upd_nd, if_neg ea, if_true])
  refine ⟨_, E, by unfold setItemNode; rw [if_neg (by simp [ta]), E]; rfl, W, fun d hd => ?_, fun x => ⟨by rw [(R x).1, (K x).2.1], by rw [(R x).2.1, (K x).2.2.1], by rw [(R x).2.2, (K x).2.2.2]⟩⟩
  exact emptied_clear g0 e d hd
end PyLean.TextLibs.Dom
