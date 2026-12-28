import PyLean.TextLibs.Dom.TreeLaw
import PyLean.TextLibs.Dom.Attr

/-! What the attribute methods of Element do, and when its two dicts agree -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### Dicts whose values are the nodes of a list -/
section dict
variable {κ : Type} [DecidableEq κ] (f : Nat → κ)
def table (l : List Nat) : List (κ × Nat) := l.map fun a => (f a, a)
theorem dget_mem {l : List Nat} (nd : (l.map f).Nodup) {a : Nat} (ha : a ∈ l) : dget (f a) (table f l) = some a := by
  induction l with
  | nil => cases ha
  | cons x r ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [table, List.map_cons, dget]
    rcases List.mem_cons.1 ha with rfl | h
    · simp
    · rw [if_neg (fun e : f x = f a => nd.1 (by rw [e]; exact List.mem_map_of_mem h))]; exact ih nd.2 h
theorem dget_none {l : List Nat} {k : κ} (h : k ∉ l.map f) : dget k (table f l) = none := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [table, List.map_cons, dget]
    rw [if_neg (Ne.symm h.1)]; exact ih h.2
theorem dget_some {l : List Nat} {k : κ} {a : Nat} (h : dget k (table f l) = some a) : a ∈ l ∧ f a = k := by
  induction l with
  | nil => cases h
  | cons x r ih =>
    simp only [table, List.map_cons, dget] at h
    split at h
    · next e => cases h; exact ⟨.head _, e⟩
    · have := ih h; exact ⟨.tail _ this.1, this.2⟩
theorem dget_isNone {l : List Nat} {k : κ} : dget k (table f l) = none ↔ k ∉ l.map f := by
  constructor
  · intro h hk
    induction l with
    | nil => cases hk
    | cons x r ih =>
      simp only [table, List.map_cons, dget] at h
      split at h
      · cases h
      · next e =>
        simp only [List.map_cons, List.mem_cons] at hk
        rcases hk with hk | hk
        · exact e hk.symm
        · exact ih h hk
  · exact dget_none f
theorem ddel_mem {l : List Nat} (nd : (l.map f).Nodup) {a : Nat} (ha : a ∈ l) : ddel (f a) (table f l) = table f (l.erase a) := by
  induction l with
  | nil => cases ha
  | cons x r ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [table, List.map_cons, ddel]
    by_cases e : x = a
    · subst e; simp
    · have hr : a ∈ r := (List.mem_cons.1 ha).resolve_left (Ne.symm e)
      rw [if_neg (fun e : f x = f a => nd.1 (by rw [e]; exact List.mem_map_of_mem hr)), List.erase_cons_tail (by simpa using e)]
      simp only [List.map_cons]
      congr 1; exact ih nd.2 hr
theorem dput_new {l : List Nat} {a : Nat} (h : f a ∉ l.map f) : dput (f a) a (table f l) = table f (l ++ [a]) := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp only [table, List.map_cons, dput, List.cons_append]
    rw [if_neg (Ne.symm h.1)]; congr 1; exact ih h.2
theorem table_congr {g : Nat → κ} {l : List Nat} (h : ∀ a ∈ l, g a = f a) : table g l = table f l := by
  apply List.map_congr_left; intro a ha; rw [h a ha]
theorem nodup_of_map {l : List Nat} (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons x r ih =>
    simp only [List.map_cons, List.nodup_cons] at h ⊢
    exact ⟨fun hx => h.1 (List.mem_map_of_mem hx), ih h.2⟩
end dict

/-- An ownerDocument is a Document. -/
def Docs (h : H) : Prop := ∀ n d, (h.nd n).doc = some d → (h.nd d).ty = 9
/-- `l` are the attribute nodes of the element e, in order: both dicts have just these, `_attrs` under their names, `_attrsNS` under their (namespaceURI, localName), or neither dict is made yet. -/
structure Has (h : H) (e : Nat) (l : List Nat) : Prop where
  ty : (h.nd e).ty = 1
  dicts : ((h.nd e).attrs = some (table (fun a => (h.nd a).name) l) ∧ (h.nd e).attrsNS = some (table (keyOf h) l)) ∨
    ((h.nd e).attrs = none ∧ (h.nd e).attrsNS = none ∧ l = [])
  names : (l.map fun a => (h.nd a).name).Nodup
  keys : (l.map (keyOf h)).Nodup
  own : ∀ a ∈ l, (h.nd a).owner = some e
  attr : ∀ a ∈ l, (h.nd a).ty = 2 ∧ (∀ t ∈ (h.nd a).kids, (h.nd t).ty = 3)
  /-- An attribute that is an id has a document. -/
  idDoc : ∀ a ∈ l, (h.nd a).isId = true → (h.nd a).doc ≠ none
  docs : Docs h

/-- `y`, but for the id cache and the count of ids, which only a Document has: as in `x` -/
def But (x y : Nd) : Prop := y = { x with cache := y.cache, stack := y.stack, count := y.count }
theorem But.refl (x : Nd) : But x x := rfl

/-- The attribute o has left e: it has no children, is no id and has the ownerDocument of e, but its ownerElement still is e; its Text has neither parent nor document; the caches of ids are empty for e's document. -/
structure Left (h h' : H) (e o : Nat) : Prop where
  attr : But { h.nd o with kids := [], isId := false, doc := (h.nd e).doc } (h'.nd o)
  text : ∀ t ∈ (h.nd o).kids, But { h.nd t with parent := none, doc := none, prev := none, next := none } (h'.nd t)
  elem : But { h.nd e with attrs := (h'.nd e).attrs, attrsNS := (h'.nd e).attrsNS, magic := (h.nd e).magic - (if (h.nd o).isId = true then 1 else 0) } (h'.nd e)
  other : ∀ x, x ≠ e → x ≠ o → x ∉ (h.nd o).kids → But (h.nd x) (h'.nd x)
  count : ∀ d, (h'.nd d).count = (h.nd d).count - (if (h.nd o).isId = true ∧ (h.nd o).doc = some d then 1 else 0)
  cache : Emptied h' e
  top : h'.top = h.top

theorem fold_leaf (l : List Nat) (h : H) (x : Nat) : (l.foldl (fun h k => unlinkLeaf k h) h).nd x =
    if x ∈ l then { h.nd x with parent := none, doc := none, prev := none, next := none } else h.nd x := by
  induction l generalizing h with
  | nil => simp
  | cons a r ih =>
    rw [List.foldl_cons, ih]
    unfold unlinkLeaf
    by_cases h1 : x ∈ r <;> by_cases h2 : x = a <;> simp [h1, h2, upd_nd]
theorem fold_top (l : List Nat) (h : H) : (l.foldl (fun h k => unlinkLeaf k h) h).top = h.top := by
  induction l generalizing h with
  | nil => rfl
  | cons a r ih => rw [List.foldl_cons, ih]; rfl

theorem localName_eq {h h' : H} {n : Nat} (h1 : (h'.nd n).ty = (h.nd n).ty) (h2 : (h'.nd n).loc = (h.nd n).loc) (h3 : (h'.nd n).name = (h.nd n).name) : localName h' n = localName h n := by
  unfold localName; simp only [h1, h2, h3]
theorem keyOf_eq {h h' : H} {n : Nat} (h1 : (h'.nd n).ty = (h.nd n).ty) (h2 : (h'.nd n).loc = (h.nd n).loc) (h3 : (h'.nd n).name = (h.nd n).name) (h4 : (h'.nd n).ns = (h.nd n).ns) : keyOf h' n = keyOf h n := by
  unfold keyOf; rw [localName_eq h1 h2 h3, h4]

/-- The fields that `clearId` does not touch -/
theorem clearId_but (e : Nat) (h : H) (x : Nat) : But (h.nd x) ((clearId e h).nd x) ∧ ((clearId e h).nd x).count = (h.nd x).count := by
  unfold clearId
  split
  · simp only [H.sClear, upd_nd]; split <;> exact ⟨rfl, rfl⟩
  · split
    · simp only [H.sClear, upd_nd]; split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
theorem But.trans {x y z : Nd} (h1 : But x y) (h2 : But y z) : But x z := by unfold But at *; rw [h2, h1]
theorem clearId_top (e : Nat) (h : H) : (clearId e h).top = h.top := by
  unfold clearId; split
  · rfl
  · split <;> rfl

/-- What `unlinkOwner` leaves when o is in the dicts of e -/
theorem unlinkOwner_ok {h : H} {e o : Nat} {l : List Nat} (w : Has h e l) (ho : o ∈ l) :
    ∃ h', unlinkOwner o h = (.ok (), h') ∧ h'.top = h.top ∧
      (h'.nd e) = { h.nd e with attrs := some (table (fun a => (h.nd a).name) (l.erase o)), attrsNS := some (table (keyOf h) (l.erase o)), magic := (h.nd e).magic - (if (h.nd o).isId = true then 1 else 0) } ∧
      (h'.nd o) = { h.nd o with isId := false } ∧
      ∀ x, x ≠ e → x ≠ o → h'.nd x = { h.nd x with count := (h.nd x).count - (if (h.nd o).isId = true ∧ (h.nd o).doc = some x then 1 else 0) } := by
  have ho1 := w.own o ho
  have ho2 := (w.attr o ho).1
  have oe : o ≠ e := by rintro rfl; rw [w.ty] at ho2; cases ho2
  have d12 : (h.nd e).attrs = some (table (fun a => (h.nd a).name) l) ∧ (h.nd e).attrsNS = some (table (keyOf h) l) := by
    rcases w.dicts with d | ⟨_, _, d3⟩
    · exact d
    · rw [d3] at ho; cases ho
  obtain ⟨d1, d2⟩ := d12
  have g1 := dget_mem (fun a => (h.nd a).name) w.names ho
  have g2 := dget_mem (keyOf h) w.keys ho
  have p1 := ddel_mem (fun a => (h.nd a).name) w.names ho
  have p2 := ddel_mem (keyOf h) w.keys ho
  unfold unlinkOwner
  simp only [ho1, d1, g1, p1, Option.isNone_some, Bool.false_eq_true, if_false]
  have k1 : keyOf (sAttrs e (some (table (fun a => (h.nd a).name) (l.erase o))) h) o = keyOf h o := by
    apply keyOf_eq <;> simp [sAttrs, upd_nd, oe]
  have n1 : ((sAttrs e (some (table (fun a => (h.nd a).name) (l.erase o))) h).nd e).attrsNS = some (table (keyOf h) l) := by simp [sAttrs, upd_nd, d2]
  simp only [n1, k1, g2, p2, Option.isNone_some, Bool.false_eq_true, if_false]
  have i1 : ((sAttrsNS e (some (table (keyOf h) (l.erase o))) (sAttrs e (some (table (fun a => (h.nd a).name) (l.erase o))) h)).nd o) = h.nd o := by simp [sAttrs, sAttrsNS, upd_nd, oe]
  rw [i1]
  by_cases hi : (h.nd o).isId = true
  · rw [if_pos hi]
    cases hd : (h.nd o).doc with
    | none => exact absurd hd (w.idDoc o ho hi)
    | some d =>
      have td := w.docs o d hd
      have de : d ≠ e := by rintro rfl; rw [w.ty] at td; cases td
      have dO : d ≠ o := by rintro rfl; rw [ho2] at td; cases td
      have eO := Ne.symm oe
      have r : ((((sAttrsNS e (some (table (keyOf h) (l.erase o))) (sAttrs e (some (table (fun a => (h.nd a).name) (l.erase o))) h)).upd o fun x => { x with isId := false }).upd e fun x => { x with magic := x.magic - 1 }).nd o).doc = some d := by
        simp [sAttrs, sAttrsNS, upd_nd, oe, hd]
      simp only [r]
      refine ⟨_, rfl, rfl, ?_, ?_, ?_⟩
      · simp [sAttrs, sAttrsNS, upd_nd, eO, Ne.symm de, hi]
      · simp [sAttrs, sAttrsNS, upd_nd, oe, Ne.symm dO, hd, ho1]
      · intro x x1 x2
        by_cases xd : x = d
        · subst xd; simp [sAttrs, sAttrsNS, upd_nd, x1, x2, hi]
        · simp [sAttrs, sAttrsNS, upd_nd, x1, x2, xd, Ne.symm xd, hi]
  · rw [if_neg hi]
    refine ⟨_, rfl, rfl, ?_, ?_, ?_⟩
    · simp [sAttrs, sAttrsNS, upd_nd, hi]
    · have hf : (h.nd o).isId = false := by simpa using hi
      rw [i1, ← hf, ← ho1]
    · intro x x1 x2; simp [sAttrs, sAttrsNS, upd_nd, x1, hi]

theorem has_clear {h : H} {e : Nat} {l : List Nat} (d : Nat) (w : Has h e l) : Has (clearId d h) e l ∧ ∀ a, keyOf (clearId d h) a = keyOf h a := by
  have b := fun x => (clearId_but d h x).1
  have ty : ∀ x, ((clearId d h).nd x).ty = (h.nd x).ty := fun x => by rw [b x]
  have nm : ∀ x, ((clearId d h).nd x).name = (h.nd x).name := fun x => by rw [b x]
  have k : ∀ a, keyOf (clearId d h) a = keyOf h a := fun a => keyOf_eq (ty a) (by rw [b a]) (nm a) (by rw [b a])
  have ke : keyOf (clearId d h) = keyOf h := funext k
  refine ⟨⟨by rw [ty]; exact w.ty, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, k⟩
  · rw [ke]; simp only [nm]
    have a1 : ((clearId d h).nd e).attrs = (h.nd e).attrs := by rw [b e]
    have a2 : ((clearId d h).nd e).attrsNS = (h.nd e).attrsNS := by rw [b e]
    rw [a1, a2]; exact w.dicts
  · simp only [nm]; exact w.names
  · rw [ke]; exact w.keys
  · intro a ha; have := w.own a ha; rw [b a]; exact this
  · intro a ha; have := w.attr a ha
    refine ⟨by rw [ty]; exact this.1, fun t ht => ?_⟩
    rw [ty]; rw [b a] at ht; exact this.2 t ht
  · intro a ha hi; rw [b a] at hi ⊢; exact w.idDoc a ha hi
  · intro n x hx; rw [ty]; rw [b n] at hx; exact w.docs n x hx

/-- `removeAttributeNode(o)` for an attribute of e -/
theorem removeAttr_ok {h : H} {e o : Nat} {l : List Nat} (w : Has h e l) (ho : o ∈ l) :
    ∃ h', removeAttributeNode e (some o) h = (.ok o, h') ∧ Left h h' e o ∧
      (h'.nd e).attrs = some (table (fun a => (h.nd a).name) (l.erase o)) ∧ (h'.nd e).attrsNS = some (table (keyOf h) (l.erase o)) := by
  have ho2 := w.attr o ho
  have oe : o ≠ e := by rintro rfl; rw [w.ty] at ho2; cases ho2.1
  have eO := Ne.symm oe
  have d1 : (h.nd e).attrs = some (table (fun a => (h.nd a).name) l) := by
    rcases w.dicts with d | ⟨_, _, d3⟩
    · exact d.1
    · rw [d3] at ho; cases ho
  have g1 := dget_mem (fun a => (h.nd a).name) w.names ho
  obtain ⟨w1, k1⟩ := has_clear e w
  have b := fun x => clearId_but e h x
  obtain ⟨h2, e2, t2, n1, n2, n3⟩ := unlinkOwner_ok w1 ho
  have nm : ∀ x, ((clearId e h).nd x).name = (h.nd x).name := fun x => by rw [(b x).1]
  have ke : keyOf (clearId e h) = keyOf h := funext k1
  have kO : ((clearId e h).nd o).kids = (h.nd o).kids := by rw [(b o).1]
  have iO : ((clearId e h).nd o).isId = (h.nd o).isId := by rw [(b o).1]
  have dO : ((clearId e h).nd o).doc = (h.nd o).doc := by rw [(b o).1]
  have k2 : (h2.nd o).kids = (h.nd o).kids := by rw [n2]; exact kO
  have te : e ∉ (h.nd o).kids := fun hm => by have := ho2.2 e hm; rw [w.ty] at this; cases this
  have tO : o ∉ (h.nd o).kids := fun hm => by have := ho2.2 o hm; rw [ho2.1] at this; cases this
  have E : removeAttributeNode e (some o) h = (.ok o, ((((h.nd o).kids.foldl (fun h k => unlinkLeaf k h) h2).sKids o []).upd o fun x => { x with doc := ((((h.nd o).kids.foldl (fun h k => unlinkLeaf k h) h2).sKids o []).nd e).doc })) := by
    unfold removeAttributeNode attrUnlink
    simp only [d1, g1, Option.isNone_some, Bool.false_eq_true, if_false, e2, bnd_ok, k2]
  have de : (((((h.nd o).kids.foldl (fun h k => unlinkLeaf k h) h2).sKids o []).nd e).doc) = (h.nd e).doc := by
    simp only [H.sKids, upd_nd, if_neg eO, fold_leaf, if_neg te, n1]; rw [(b e).1]
  rw [de] at E
  refine ⟨_, E, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [H.sKids, upd_nd, if_true, fold_leaf, if_neg tO, n2]; rw [(b o).1]; rfl
  · intro t ht
    have t1 : t ≠ o := by rintro rfl; exact tO ht
    have t2 : t ≠ e := by rintro rfl; exact te ht
    simp only [H.sKids, upd_nd, if_neg t1, fold_leaf, if_pos ht, n3 t t2 t1]; rw [(b t).1]; rfl
  · simp only [H.sKids, upd_nd, if_neg eO, fold_leaf, if_neg te, n1, iO]; rw [(b e).1]; rfl
  · intro x x1 x2 x3
    simp only [H.sKids, upd_nd, if_neg x2, fold_leaf, if_neg x3, n3 x x1 x2]; rw [(b x).1]; rfl
  · intro d
    simp only [H.sKids, upd_nd, fold_leaf]
    by_cases x2 : d = o
    · subst x2
      have : (h.nd d).doc ≠ some d := fun hh => by have := w.docs d d hh; rw [ho2.1] at this; cases this
      simp [tO, n2, (b d).2, this]
    · by_cases x1 : d = e
      · subst x1
        have : (h.nd o).doc ≠ some d := fun hh => by have := w.docs o d hh; rw [w.ty] at this; cases this
        simp [x2, te, n1, (b d).2, this]
      · by_cases x3 : d ∈ (h.nd o).kids
        · simp [x2, x3, n3 d x1 x2, (b d).2, iO, dO]
        · simp [x2, x3, n3 d x1 x2, (b d).2, iO, dO]
  · intro d hd
    have E1 := emptied_clear h e
    unfold docOf at hd
    simp only [H.sKids, upd_nd, if_neg eO, fold_leaf, if_neg te, n1] at hd
    have t1 : ((clearId e h).nd e).ty = 1 := w1.ty
    simp only [t1] at hd
    have hd' : ((clearId e h).nd e).doc = some d := by simpa using hd
    have E2 := E1 d (by unfold docOf; rw [t1]; simpa using hd')
    have t9 := w1.docs e d hd'
    have x1 : d ≠ e := by rintro rfl; rw [t1] at t9; cases t9
    have x2 : d ≠ o := by rintro rfl; rw [(b d).1, ho2.1] at t9; cases t9
    have x3 : d ∉ (h.nd o).kids := fun hm => by have := ho2.2 d hm; rw [(b d).1, this] at t9; cases t9
    simp only [H.sKids, upd_nd, if_neg x2, fold_leaf, if_neg x3, n3 d x1 x2]
    exact E2
  · simp [H.sKids, fold_top, t2, clearId_top]
  · simp only [H.sKids, upd_nd, if_neg eO, fold_leaf, if_neg te, n1, nm]
  · simp only [H.sKids, upd_nd, if_neg eO, fold_leaf, if_neg te, n1, ke]

/-- The names, keys and owners stay when an attribute leaves. -/
structure Keeps (h h' : H) : Prop where
  ty : ∀ x, (h'.nd x).ty = (h.nd x).ty
  name : ∀ x, (h'.nd x).name = (h.nd x).name
  key : ∀ x, keyOf h' x = keyOf h x
  owner : ∀ x, (h'.nd x).owner = (h.nd x).owner
  data : ∀ x, (h'.nd x).data = (h.nd x).data
theorem Left.keeps {h h' : H} {e o : Nat} (L : Left h h' e o) (hO : o ∉ (h.nd o).kids) (he : e ∉ (h.nd o).kids) (oe : o ≠ e) : Keeps h h' := by
  have ty : ∀ x, (h'.nd x).ty = (h.nd x).ty ∧ (h'.nd x).name = (h.nd x).name ∧ (h'.nd x).loc = (h.nd x).loc ∧ (h'.nd x).ns = (h.nd x).ns ∧ (h'.nd x).owner = (h.nd x).owner ∧ (h'.nd x).data = (h.nd x).data := by
    intro x
    by_cases x1 : x = o
    · subst x1; rw [L.attr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · by_cases x2 : x = e
      · subst x2; rw [L.elem]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases x3 : x ∈ (h.nd o).kids
        · rw [L.text x x3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [L.other x x2 x1 x3]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact ⟨fun x => (ty x).1, fun x => (ty x).2.1, fun x => keyOf_eq (ty x).1 (ty x).2.2.1 (ty x).2.1 (ty x).2.2.2.1, fun x => (ty x).2.2.2.2.1, fun x => (ty x).2.2.2.2.2⟩

theorem left_has {h h' : H} {e o : Nat} {l : List Nat} (w : Has h e l) (ho : o ∈ l) (L : Left h h' e o)
    (d1 : (h'.nd e).attrs = some (table (fun a => (h.nd a).name) (l.erase o))) (d2 : (h'.nd e).attrsNS = some (table (keyOf h) (l.erase o))) : Has h' e (l.erase o) ∧ Keeps h h' := by
  have ho2 := w.attr o ho
  have oe : o ≠ e := by rintro rfl; rw [w.ty] at ho2; cases ho2.1
  have te : e ∉ (h.nd o).kids := fun hm => by have := ho2.2 e hm; rw [w.ty] at this; cases this
  have tO : o ∉ (h.nd o).kids := fun hm => by have := ho2.2 o hm; rw [ho2.1] at this; cases this
  have K := L.keeps tO te oe
  have ke : keyOf h' = keyOf h := funext K.key
  have nl := nodup_of_map _ w.names
  have me : ∀ a ∈ l.erase o, a ∈ l ∧ a ≠ o ∧ a ≠ e ∧ a ∉ (h.nd o).kids := fun a ha => by
    have h1 := (nl.mem_erase_iff).1 ha
    have h2 := (w.attr a h1.2).1
    exact ⟨h1.2, h1.1, (fun e1 => by rw [e1, w.ty] at h2; cases h2), fun hm => by have := ho2.2 a hm; rw [h2] at this; cases this⟩
  refine ⟨⟨by rw [K.ty]; exact w.ty, .inl ⟨by simp only [d1, K.name], by rw [d2, ke]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, K⟩
  · simp only [K.name]; exact w.names.sublist ((List.erase_sublist).map _)
  · rw [ke]; exact w.keys.sublist ((List.erase_sublist).map _)
  · intro a ha; rw [K.owner]; exact w.own a (me a ha).1
  · intro a ha
    obtain ⟨a1, a2, a3, a4⟩ := me a ha
    refine ⟨by rw [K.ty]; exact (w.attr a a1).1, fun t ht => ?_⟩
    rw [K.ty]; rw [L.other a a3 a2 a4] at ht; exact (w.attr a a1).2 t ht
  · intro a ha hi
    obtain ⟨a1, a2, a3, a4⟩ := me a ha
    rw [L.other a a3 a2 a4] at hi ⊢; exact w.idDoc a a1 hi
  · intro n d hd
    rw [K.ty]
    by_cases x1 : n = o
    · subst x1; rw [L.attr] at hd; exact w.docs e d hd
    · by_cases x2 : n = e
      · subst x2; rw [L.elem] at hd; exact w.docs n d hd
      · by_cases x3 : n ∈ (h.nd o).kids
        · rw [L.text n x3] at hd; cases hd
        · rw [L.other n x2 x1 x3] at hd; exact w.docs n d hd

/-- `removeAttributeNode(node)`: None and a node whose name no attribute of e has are not found; an attribute of e leaves it, the others stay in their order. -/
def RemoveAttrLaw : Prop := ∀ (h : H) (e : Nat) (l : List Nat), Has h e l →
  removeAttributeNode e none h = (.error notFound, h) ∧
  (∀ o, (h.nd e).attrs ≠ none → (h.nd o).name ∉ l.map (fun a => (h.nd a).name) → removeAttributeNode e (some o) h = (.error notFound, h)) ∧
  ∀ o ∈ l, ∃ h', Left h h' e o ∧ Has h' e (l.erase o) ∧ removeAttributeNode e (some o) h = (.ok o, h') ∧
    removeAttribute e (h.nd o).name h = (.ok (), h') ∧ removeAttributeNS e (keyOf h o) h = (.ok (), h')
theorem get_node {h : H} {e : Nat} {l : List Nat} (w : Has h e l) : (∀ n, getAttributeNode e n h = dget n (table (fun a => (h.nd a).name) l)) ∧ ∀ k, getAttributeNodeNS e k h = dget k (table (keyOf h) l) := by
  unfold getAttributeNode getAttributeNodeNS
  rcases w.dicts with d | ⟨d1, d2, rfl⟩
  · simp [d.1, d.2]
  · simp [d1, d2, table, dget]
theorem removeAttrLaw_proven : RemoveAttrLaw := by
  intro h e l w
  refine ⟨rfl, fun o h1 h2 => ?_, fun o ho => ?_⟩
  · rcases w.dicts with d | d
    · unfold removeAttributeNode; simp only [d.1]
      rw [if_pos]; rw [dget_none _ h2]; rfl
    · exact absurd d.1 h1
  · obtain ⟨h', e1, L, d1, d2⟩ := removeAttr_ok w ho
    refine ⟨h', L, (left_has w ho L d1 d2).1, e1, ?_, ?_⟩
    · unfold removeAttribute; rw [(get_node w).1, dget_mem (fun a => (h.nd a).name) w.names ho]; simp only [e1, bnd_ok]
    · unfold removeAttributeNS; rw [(get_node w).2, dget_mem (keyOf h) w.keys ho]; simp only [e1, bnd_ok]
end PyLean.TextLibs.Dom
