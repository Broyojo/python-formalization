import PyLean.TextLibs.Dom.TreeEntry
import PyLean.TextLibs.Dom.AttrText
import PyLean.TextLibs.Dom.More

/-! `_clone_node`: the copy is an equal tree of new nodes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### Trees as values -/
/-- An attribute: name, value, namespaceURI, prefix, specified -/
abbrev Atr := T × T × Option T × Option T × Bool
inductive Tr
  | nil
  | el (name : T) (ns pre : Option T) (attrs : List Atr) (kids next : Tr)
  | leaf (ty : Nat) (name data : T) (next : Tr)
def Tr.size : Tr → Nat | .nil => 0 | .el _ _ _ _ k n => k.size + n.size + 1 | .leaf _ _ _ n => n.size + 1
def upAt (a : Atr) : Atr := (a.1, a.2.1, a.2.2.1, (nssplit a.1).1, a.2.2.2.2)
/-- The tree with each prefix as it stands in the name -/
def Tr.up : Tr → Tr
  | .nil => .nil
  | .el n ns _ l k r => .el n ns (nssplit n).1 (l.map upAt) k.up r.up
  | .leaf t n d r => .leaf t n d r.up
def atOf (h : H) (a : Nat) : Atr := ((h.nd a).name, (h.nd a).data, (h.nd a).ns, (h.nd a).pre, (h.nd a).spec)
/-- `l` are the attributes of c in both dicts, with different names and pairs, all in lo..hi; the local name of each is what stands behind the first colon of its name. -/
structure Att (h : H) (lo hi c : Nat) (l : List Nat) : Prop where
  names_ : attrsOf h c = table (fun a => (h.nd a).name) l
  keys_ : attrsNSOf h c = table (keyOf h) l
  names : (l.map fun a => (h.nd a).name).Nodup
  keys : (l.map (keyOf h)).Nodup
  each : ∀ a ∈ l, lo ≤ a ∧ a < hi ∧ (h.nd a).ty = 2 ∧ (h.nd a).owner = some c ∧ localName h a = some (afterColon (h.nd a).name)
def leafName (t : Nat) (n : T) : Prop := (t = 3 ∧ n = cs "#text") ∨ (t = 4 ∧ n = cs "#cdata-section") ∨ t = 7 ∨ (t = 8 ∧ n = cs "#comment")
/-- The nodes `l`, siblings in this order, with all that is below them are the trees t; their numbers and those of their attributes are in lo..hi, and their ownerDocuments satisfy `dc`. -/
inductive Desc (h : H) (dc : Option Nat → Prop) (lo hi : Nat) : List Nat → Tr → Prop
  | nil : Desc h dc lo hi [] .nil
  | el (c : Nat) (r la : List Nat) (k n : Tr) : lo ≤ c → c < hi → (h.nd c).ty = 1 → dc (h.nd c).doc → Att h lo hi c la → Desc h dc lo hi (h.nd c).kids k → Desc h dc lo hi r n →
      Desc h dc lo hi (c :: r) (.el (h.nd c).name (h.nd c).ns (h.nd c).pre (la.map (atOf h)) k n)
  | leaf (c : Nat) (r : List Nat) (n : Tr) : lo ≤ c → c < hi → leafName (h.nd c).ty (h.nd c).name → dc (h.nd c).doc → Desc h dc lo hi r n → Desc h dc lo hi (c :: r) (.leaf (h.nd c).ty (h.nd c).name (h.nd c).data n)

/-! ### What may change -/
/-- A node without its id cache; two dicts that are not made count as empty ones. -/
def norm (u : Nd) : Nd := { u with cache := [], stack := none, count := 0, attrs := some (u.attrs.getD []), attrsNS := some (u.attrsNS.getD []) }
/-- The same without parent and siblings -/
def lk (u : Nd) : Nd := { norm u with parent := none, prev := none, next := none }
theorem But.norm {u v : Nd} (b : But u v) : norm v = norm u := by unfold But at b; rw [b]; rfl
theorem lk_norm {u v : Nd} (e : norm u = norm v) : lk u = lk v := by unfold lk; rw [e]
theorem lk_f {u v : Nd} (e : lk u = lk v) : u.ty = v.ty ∧ u.name = v.name ∧ u.data = v.data ∧ u.ns = v.ns ∧ u.pre = v.pre ∧ u.loc = v.loc ∧ u.doc = v.doc ∧ u.kids = v.kids ∧ u.owner = v.owner ∧ u.spec = v.spec ∧ u.attrs.getD [] = v.attrs.getD [] ∧ u.attrsNS.getD [] = v.attrsNS.getD [] :=
  ⟨(by have h := congrArg Nd.ty e; exact h), (by have h := congrArg Nd.name e; exact h), (by have h := congrArg Nd.data e; exact h), (by have h := congrArg Nd.ns e; exact h), (by have h := congrArg Nd.pre e; exact h), (by have h := congrArg Nd.loc e; exact h), (by have h := congrArg Nd.doc e; exact h), (by have h := congrArg Nd.kids e; exact h), (by have h := congrArg Nd.owner e; exact h), (by have h := congrArg Nd.spec e; exact h), (by have h := congrArg Nd.attrs e; exact Option.some.inj h), (by have h := congrArg Nd.attrsNS e; exact Option.some.inj h)⟩
theorem norm_f {u v : Nd} (e : norm u = norm v) : u.parent = v.parent ∧ u.prev = v.prev ∧ u.next = v.next := ⟨(by have h := congrArg Nd.parent e; exact h), (by have h := congrArg Nd.prev e; exact h), (by have h := congrArg Nd.next e; exact h)⟩
theorem key_lk {h g : H} {a : Nat} (e : lk (g.nd a) = lk (h.nd a)) : keyOf g a = keyOf h a ∧ localName g a = localName h a := by
  have f := lk_f e
  have : localName g a = localName h a := by unfold localName; simp only []; rw [f.1, f.2.1, f.2.2.2.2.2.1]
  exact ⟨by unfold keyOf; rw [this, f.2.2.2.1], this⟩
theorem Att.frame {h g : H} {lo hi c : Nat} {l : List Nat} (A : Att h lo hi c l) (ec : lk (g.nd c) = lk (h.nd c)) (e : ∀ a ∈ l, lk (g.nd a) = lk (h.nd a)) : Att g lo hi c l := by
  have fc := lk_f ec
  have n : ∀ a ∈ l, (g.nd a).name = (h.nd a).name := fun a ha => (lk_f (e a ha)).2.1
  have k : ∀ a ∈ l, keyOf g a = keyOf h a := fun a ha => (key_lk (e a ha)).1
  refine ⟨?_, ?_, by rw [List.map_congr_left n]; exact A.names, by rw [List.map_congr_left k]; exact A.keys, fun a ha => ?_⟩
  · unfold attrsOf; rw [fc.2.2.2.2.2.2.2.2.2.2.1, table_congr _ n]; exact A.names_
  · unfold attrsNSOf; rw [fc.2.2.2.2.2.2.2.2.2.2.2, table_congr _ k]; exact A.keys_
  · obtain ⟨a1, a2, a3, a4, a5⟩ := A.each a ha
    have f := lk_f (e a ha)
    exact ⟨a1, a2, f.1.trans a3, f.2.2.2.2.2.2.2.2.1.trans a4, by rw [(key_lk (e a ha)).2, f.2.1]; exact a5⟩
theorem Desc.frame {h g : H} {dc : Option Nat → Prop} {lo hi lo' hi' : Nat} {l : List Nat} {t : Tr} (D : Desc h dc lo hi l t) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') (e : ∀ x, lo ≤ x → x < hi → lk (g.nd x) = lk (h.nd x)) : Desc g dc lo' hi' l t := by
  induction D with
  | nil => exact .nil
  | el c r la k n c1 c2 c3 c4 A _ _ i1 i2 =>
    have f := lk_f (e c c1 c2)
    have A' := A.frame (e c c1 c2) (fun a ha => e a (A.each a ha).1 (A.each a ha).2.1)
    have m : la.map (atOf h) = la.map (atOf g) := List.map_congr_left fun a ha => by
      have := lk_f (e a (A.each a ha).1 (A.each a ha).2.1); unfold atOf; rw [this.2.1, this.2.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.2.2.2.2.1]
    rw [← f.2.1, ← f.2.2.2.1, ← f.2.2.2.2.1, m]
    exact .el c r la k n (by omega) (by omega) (f.1.trans c3) (f.2.2.2.2.2.2.1 ▸ c4) ⟨A'.names_, A'.keys_, A'.names, A'.keys, fun a ha => by have := A'.each a ha; exact ⟨by omega, by omega, this.2.2⟩⟩ (f.2.2.2.2.2.2.2.1 ▸ i1) i2
  | leaf c r n c1 c2 c3 c4 _ i2 =>
    have f := lk_f (e c c1 c2)
    rw [← f.1, ← f.2.1, ← f.2.2.1]
    exact .leaf c r n (by omega) (by omega) (by rw [f.1, f.2.1]; exact c3) (f.2.2.2.2.2.2.1 ▸ c4) i2

/-- As `Links`, but the children of the nodes in B need not be linked with each other (minidom leaves the children of a copied Document so) -/
structure LinksB (B : Nat → Prop) (h : H) : Prop where
  chain : ∀ p, ¬ B p → (h.nd p).ty ≠ 2 → Chain h none (h.nd p).kids none
  free : ∀ c, (h.nd c).parent = none → (h.nd c).prev = none ∧ (h.nd c).next = none
  noAttr : ∀ c p, (h.nd c).parent = some p → (h.nd p).ty ≠ 2
/-- Consistent links but for B, and no node refers to a number that is free -/
structure GoodB (B : Nat → Prop) (h : H) : Prop where
  par : Par h
  links_ : LinksB B h
  low : ∀ n, (∀ k ∈ (h.nd n).kids, k < h.top) ∧ (∀ p, (h.nd n).parent = some p → p < h.top)
  free : ∀ n, h.top ≤ n → (h.nd n).parent = none ∧ (h.nd n).kids = []
abbrev Good (h : H) : Prop := GoodB (fun _ => False) h
theorem GoodB.links {h : H} (G : GoodB (fun _ => False) h) : Links h := ⟨fun p => G.links_.chain p id, G.links_.free, G.links_.noAttr⟩
section
variable {B : Nat → Prop}
/-- New nodes that stand nowhere -/
theorem GoodB.ext {h g : H} (G : GoodB B h) (t : h.top ≤ g.top) (o : ∀ x < h.top, (g.nd x).ty = (h.nd x).ty ∧ (g.nd x).kids = (h.nd x).kids ∧ (g.nd x).parent = (h.nd x).parent ∧ (g.nd x).prev = (h.nd x).prev ∧ (g.nd x).next = (h.nd x).next)
    (n : ∀ x, h.top ≤ x → (g.nd x).parent = none ∧ (g.nd x).prev = none ∧ (g.nd x).next = none ∧ ((g.nd x).kids = [] ∨ ((g.nd x).ty = 2 ∧ x < g.top ∧ ∀ k ∈ (g.nd x).kids, k < g.top))) : GoodB B g := by
  have lt : ∀ x, x < h.top ∨ h.top ≤ x := fun x => Nat.lt_or_ge x h.top
  refine ⟨⟨fun p c hc => ?_, fun p c hp hc => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨fun p nb hp => ?_, fun c hc => ?_, fun c p hc => ?_⟩, fun x => ⟨fun k hk => ?_, fun p hp => ?_⟩, fun x hx => ?_⟩
  · rcases lt c with l | l
    · rw [(o c l).2.2.1] at hc; have := (G.low c).2 p hc; rw [(o p this).2.1]; exact G.par.up p c hc
    · rw [(n c l).1] at hc; cases hc
  · rcases lt p with l | l
    · rw [(o p l).1] at hp; rw [(o p l).2.1] at hc; have := (G.low p).1 c hc; rw [(o c this).2.2.1]; exact G.par.down p c hp hc
    · rcases (n p l).2.2.2 with e | e
      · rw [e] at hc; cases hc
      · exact absurd e.1 hp
  · rcases lt p with l | l
    · rw [(o p l).1] at hp; rw [(o p l).2.1]; exact G.par.nodup p hp
    · rcases (n p l).2.2.2 with e | e
      · rw [e]; exact .nil
      · exact absurd e.1 hp
  · rcases lt p with l | l
    · rw [(o p l).1] at hp; rw [(o p l).2.1]; exact G.par.leaf p hp
    · rcases (n p l).2.2.2 with e | e
      · exact e
      · rw [e.1] at hp; cases hp
  · rcases lt p with l | l
    · rw [(o p l).1] at hp; rw [(o p l).2.1]
      exact chain_same h g _ _ _ (fun x hx => (o x ((G.low p).1 x hx)).2.2.2) (G.links_.chain p nb hp)
    · rcases (n p l).2.2.2 with e | e
      · rw [e]; trivial
      · exact absurd e.1 hp
  · rcases lt c with l | l
    · rw [(o c l).2.2.1] at hc; rw [(o c l).2.2.2.1, (o c l).2.2.2.2]; exact G.links_.free c hc
    · exact ⟨(n c l).2.1, (n c l).2.2.1⟩
  · rcases lt c with l | l
    · rw [(o c l).2.2.1] at hc; have := (G.low c).2 p hc; rw [(o p this).1]; exact G.links_.noAttr c p hc
    · rw [(n c l).1] at hc; cases hc
  · rcases lt x with l | l
    · rw [(o x l).2.1] at hk; have := (G.low x).1 k hk; omega
    · rcases (n x l).2.2.2 with e | e
      · rw [e] at hk; cases hk
      · exact e.2.2 k hk
  · rcases lt x with l | l
    · rw [(o x l).2.2.1] at hp; have := (G.low x).2 p hp; omega
    · rw [(n x l).1] at hp; cases hp
  · have l : h.top ≤ x := by omega
    refine ⟨(n x l).1, ?_⟩
    rcases (n x l).2.2.2 with e | e
    · exact e
    · omega
theorem norm5 {u v : Nd} (e : norm u = norm v) : u.ty = v.ty ∧ u.kids = v.kids ∧ u.parent = v.parent ∧ u.prev = v.prev ∧ u.next = v.next :=
  ⟨(lk_f (lk_norm e)).1, (lk_f (lk_norm e)).2.2.2.2.2.2.2.1, norm_f e⟩
theorem GoodB.congr {h g : H} (G : GoodB B h) (t : g.top = h.top) (o : ∀ x, norm (g.nd x) = norm (h.nd x)) : GoodB B g :=
  G.ext (by omega) (fun x _ => norm5 (o x)) fun x hx => by
    have f := norm5 (o x); have := G.free x hx; have l := G.links_.free x this.1
    exact ⟨f.2.2.1.trans this.1, f.2.2.2.1.trans l.1, f.2.2.2.2.trans l.2, .inl (f.2.1.trans this.2)⟩
theorem GoodB.alloc {h : H} (G : GoodB B h) (x : Nd) (h1 : x.kids = []) (h2 : x.parent = none ∧ x.prev = none ∧ x.next = none) : GoodB B (Dom.alloc x h).2 := by
  refine G.ext (Nat.le_succ _) (fun y hy => ?_) (fun y hy => ?_)
  · have : (Dom.alloc x h).2.nd y = h.nd y := if_neg (by omega)
    rw [this]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · by_cases e : y = h.top
    · have : (Dom.alloc x h).2.nd y = x := if_pos e
      rw [this]; exact ⟨h2.1, h2.2.1, h2.2.2, .inl h1⟩
    · have : (Dom.alloc x h).2.nd y = h.nd y := if_neg e
      rw [this]; have := G.free y hy; have l := G.links_.free y this.1
      exact ⟨this.1, l.1, l.2, .inl this.2⟩

/-! ### The attributes -/
theorem dput_none {κ : Type} [DecidableEq κ] (k : κ) (v : Nat) : ∀ l : List (κ × Nat), dget k l = none → dput k v l = l ++ [(k, v)]
  | [], _ => rfl
  | (n, w) :: r, h => by
    unfold dget at h
    by_cases e : n = k
    · rw [if_pos e] at h; cases h
    · rw [if_neg e] at h; unfold dput; rw [if_neg e, dput_none k v r h]; rfl
/-- `setAttributeNS` when nothing has the name or the pair: a new Attr and its Text, and two longer dicts -/
theorem attr_step {h : H} {c : Nat} (hc : c < h.top) (ns : Option T) (q v : T) (N : (h.nd c).attrs = none → (h.nd c).attrsNS = none ∨ (h.nd c).attrsNS = some []) (n1 : dget q (attrsOf h c) = none) (n2 : dget (ns, some (nssplit q).2) (attrsNSOf h c) = none) :
    ∃ g, setAttributeNS c ns q v h = (.ok (), g) ∧ g.top = h.top + 2 ∧ (∀ x, x ≠ c → x ≠ h.top → x ≠ h.top + 1 → norm (g.nd x) = norm (h.nd x)) ∧
      norm (g.nd c) = norm { h.nd c with attrs := some (attrsOf h c ++ [(q, h.top)]), attrsNS := some (attrsNSOf h c ++ [((ns, some (nssplit q).2), h.top)]) } ∧
      norm (g.nd h.top) = norm { ty := 2, name := q, ns := ns, pre := (nssplit q).1, loc := some (some (nssplit q).2), data := v, kids := [h.top + 1], owner := some c, doc := (h.nd c).doc } ∧
      norm (g.nd (h.top + 1)) = norm { ty := 3, name := cs "#text", data := v } := by
  let m := made h c q ns (some (nssplit q).2) (nssplit q).1 v
  have c1 : c ≠ h.top := by omega
  have c2 : c ≠ h.top + 1 := by omega
  have t0 : m.nd h.top = { ty := 2, name := q, ns := ns, pre := (nssplit q).1, loc := some (some (nssplit q).2), data := v, kids := [h.top + 1], doc := (h.nd c).doc } := by simp [m, made]
  have t1 : m.nd (h.top + 1) = { ty := 3, name := cs "#text", data := v } := by simp [m, made]
  have o : ∀ x, x ≠ h.top → x ≠ h.top + 1 → m.nd x = h.nd x := fun x h1 h2 => by simp [m, made, h1, h2]
  have en : ∀ x, x ≠ c → (ensure c m).nd x = m.nd x := fun x hx => by rw [ensure_nd, if_neg (fun h => hx h.1)]
  have ec : norm ((ensure c m).nd c) = norm (h.nd c) := by
    rw [ensure_nd, o c c1 c2]
    by_cases h1 : (h.nd c).attrs = none
    · rw [if_pos ⟨rfl, h1⟩]
      have h2 := N h1
      unfold norm
      rcases h2 with h2 | h2 <;> simp [h1, h2]
    · rw [if_neg (fun hh => h1 hh.2)]
  have ea : ((ensure c m).nd c).attrs ≠ none := by
    rw [ensure_nd]; split
    · simp
    · next hh => intro h0; exact hh ⟨rfl, h0⟩
  have fc := lk_f (lk_norm ec)
  have d1 : attrsOf (ensure c m) c = attrsOf h c := fc.2.2.2.2.2.2.2.2.2.2.1
  have d2 : attrsNSOf (ensure c m) c = attrsNSOf h c := fc.2.2.2.2.2.2.2.2.2.2.2
  have a0 : (ensure c m).nd h.top = m.nd h.top := en _ (Ne.symm c1)
  have k0 : keyOf (ensure c m) h.top = (ns, some (nssplit q).2) := by unfold keyOf localName; rw [a0, t0]; simp
  have e2 : setAttributeNode c h.top m = (.ok none, putAttr c h.top (ensure c m)) := by
    unfold setAttributeNode
    rw [if_neg (by rw [t0]; simp)]
    simp only [a0, t0, d1, n1, bnd_ok, k0, d2, n2, ne_eq, not_true, false_and, if_false]
    simp
  have E : setAttributeNS c ns q v h = (.ok (), putAttr c h.top (ensure c m)) := by
    unfold setAttributeNS
    simp only []
    have : getAttributeNodeNS c (ns, some (nssplit q).2) h = none := by
      unfold getAttributeNodeNS; unfold attrsNSOf at n2
      cases hh : (h.nd c).attrsNS with
      | none => rfl
      | some l => rw [hh] at n2; exact n2
    rw [this]
    have := made_eq h c q ns (some (nssplit q).2) (nssplit q).1 v hc fun a h => bnd (setAttributeNode c a h) fun _ h => (.ok (), h)
    simp only [e2, bnd_ok, m] at this
    exact this
  obtain ⟨p1, p2, p3⟩ := putAttr_nd c h.top (ensure c m) ea (Ne.symm c1)
  refine ⟨_, E, ?_, fun x x1 x2 x3 => ?_, ?_, ?_, ?_⟩
  · unfold putAttr; simp only [H.upd, sAttrs, sAttrsNS, ensure_top, clearId_top]; rfl
  · rw [(p1 x x1 x2).norm, en x x1, o x x2 x3]
  · rw [p3.norm, a0, t0, k0, d1, d2, dput_none _ _ _ n1, dput_none _ _ _ n2]
    have h1 := congrArg (fun u : Nd => norm { u with attrs := some (attrsOf h c ++ [(q, h.top)]), attrsNS := some (attrsNSOf h c ++ [((ns, some (nssplit q).2), h.top)]) }) ec
    exact h1
  · rw [p2.norm, a0, t0]
  · rw [(p1 _ (Ne.symm c2) (by omega)).norm, en _ (Ne.symm c2), t1]

/-- What a step of the copying may do to the nodes that were there: nothing but the id caches and two empty dicts in the place of none -/
def Still (h g : H) (c : Nat) : Prop := h.top ≤ g.top ∧ ∀ x < h.top, x ≠ c → norm (g.nd x) = norm (h.nd x)
theorem dget_append {κ : Type} [DecidableEq κ] (k n : κ) (v : Nat) : ∀ l : List (κ × Nat), dget k l = none → dget k (l ++ [(n, v)]) = if n = k then some v else none
  | [], _ => rfl
  | (m, w) :: r, h => by
    unfold dget at h
    by_cases e : m = k
    · rw [if_pos e] at h; cases h
    · rw [if_neg e] at h; rw [List.cons_append, dget, if_neg e]; exact dget_append k n v r h
theorem table_snoc {κ : Type} (f : Nat → κ) (l : List Nat) (a : Nat) : table f (l ++ [a]) = table f l ++ [(f a, a)] := by unfold table; simp
/-- The attributes of a source element -/
structure Src (h : H) (N : Nat) (la : List Nat) : Prop where
  names : (la.map fun a => (h.nd a).name).Nodup
  keys : (la.map (keyOf h)).Nodup
  each : ∀ a ∈ la, a < N ∧ localName h a = some (afterColon (h.nd a).name)
theorem attrs_loop (N c : Nat) (d : Nat) : ∀ (la lb : List Nat) (h : H), GoodB B h → N ≤ c → c < h.top → (h.nd c).ty = 1 → (h.nd c).doc = some d → ((h.nd c).attrs = none → (h.nd c).attrsNS = none ∨ (h.nd c).attrsNS = some []) → Att h (c + 1) h.top c lb → Src h N la →
    (∀ a ∈ la, ∀ b ∈ lb, (h.nd a).name ≠ (h.nd b).name ∧ keyOf h a ≠ keyOf h b) →
    ∃ g lb', cloneAttrs c la h = (.ok (), g) ∧ GoodB B g ∧ Still h g c ∧ Att g (c + 1) g.top c (lb ++ lb') ∧ lb'.map (atOf g) = la.map (fun a => upAt (atOf h a)) ∧ (∀ b ∈ lb', h.top ≤ b) ∧
      norm { g.nd c with attrs := none, attrsNS := none } = norm { h.nd c with attrs := none, attrsNS := none } := by
  intro la
  induction la with
  | nil => intro lb h G _ _ _ _ _ A _ _; exact ⟨h, [], rfl, G, ⟨Nat.le_refl _, fun _ _ _ => rfl⟩, by simpa using A, rfl, (fun _ h => by cases h), rfl⟩
  | cons a la ih =>
    intro lb h G nc ct ty dc an A S dis
    have aN := (S.each a (.head _)).1
    have al := (S.each a (.head _)).2
    have da := dis a (.head _)
    have ka : keyOf h a = ((h.nd a).ns, some (nssplit (h.nd a).name).2) := by unfold keyOf; rw [al]; rfl
    have n1 : dget (h.nd a).name (attrsOf h c) = none := by
      rw [A.names_]; refine dget_none (f := fun a => (h.nd a).name) (l := lb) (k := (h.nd a).name) fun hm => ?_
      obtain ⟨b, b1, b2⟩ := List.mem_map.1 hm; exact (da b b1).1 b2.symm
    have n2 : dget ((h.nd a).ns, some (nssplit (h.nd a).name).2) (attrsNSOf h c) = none := by
      rw [A.keys_, ← ka]; refine dget_none (f := keyOf h) (l := lb) (k := keyOf h a) fun hm => ?_
      obtain ⟨b, b1, b2⟩ := List.mem_map.1 hm; exact (da b b1).2 b2.symm
    obtain ⟨g, e1, tp, s1, s2, s3, s4⟩ := attr_step ct (h.nd a).ns (h.nd a).name (h.nd a).data an n1 n2
    have fc := lk_f (lk_norm s2)
    have ft := lk_f (lk_norm s3)
    have oldn : ∀ x < h.top, x ≠ c → norm (g.nd x) = norm (h.nd x) := fun x hx xc => s1 x xc (by omega) (by omega)
    have an2 : g.nd a = g.nd a := rfl
    have fa := lk_f (lk_norm (oldn a (by omega) (by omega)))
    have ks : keyOf g a = keyOf h a := (key_lk (lk_norm (oldn a (by omega) (by omega)))).1
    have ge : getAttributeNodeNS c (keyOf g a) g = some h.top := by
      have : attrsNSOf g c = attrsNSOf h c ++ [(((h.nd a).ns, some (nssplit (h.nd a).name).2), h.top)] := fc.2.2.2.2.2.2.2.2.2.2.2
      have h2 : dget (keyOf g a) (attrsNSOf g c) = some h.top := by rw [this, ks, ka, dget_append _ _ _ _ n2, if_pos rfl]
      unfold getAttributeNodeNS; unfold attrsNSOf at h2
      cases hh : (g.nd c).attrsNS with
      | none => rw [hh] at h2; cases h2
      | some l => rw [hh] at h2; exact h2
    let k := g.upd h.top fun x => { x with spec := (g.nd a).spec }
    have ko : ∀ x, x ≠ h.top → k.nd x = g.nd x := fun x hx => by simp only [k, upd_nd, if_neg hx]
    have kt : k.nd h.top = { g.nd h.top with spec := (g.nd a).spec } := by simp only [k, upd_nd, if_true]
    have ktop : k.top = h.top + 2 := tp
    have cT : c ≠ h.top := by omega
    have oldk : ∀ x < h.top, x ≠ c → norm (k.nd x) = norm (h.nd x) := fun x hx xc => by rw [ko x (by omega)]; exact oldn x hx xc
    have fT := lk_f (lk_norm s4)
    have nT := norm_f s4
    have nt := norm_f s3
    have nC := norm_f s2
    have keyT : keyOf k h.top = ((h.nd a).ns, some (nssplit (h.nd a).name).2) := by
      unfold keyOf localName; simp only [kt]; rw [ft.1, ft.2.2.2.1, ft.2.2.2.2.2.1]; simp
    have Gk : GoodB B k := by
      refine G.ext (by omega) (fun x hx => ?_) (fun x hx => ?_)
      · by_cases xc : x = c
        · subst xc; rw [ko x cT]; exact ⟨fc.1, fc.2.2.2.2.2.2.2.1, nC⟩
        · exact norm5 (oldk x hx xc)
      · by_cases x1 : x = h.top
        · subst x1; rw [kt]; exact ⟨nt.1, nt.2.1, nt.2.2, .inr ⟨ft.1, by omega, fun y hy => by
            have : y ∈ [h.top + 1] := by have h9 := ft.2.2.2.2.2.2.2.1; rw [h9] at hy; exact hy
            have := List.mem_singleton.1 this; omega⟩⟩
        · rw [ko x x1]
          by_cases x2 : x = h.top + 1
          · subst x2; exact ⟨nT.1, nT.2.1, nT.2.2, .inl fT.2.2.2.2.2.2.2.1⟩
          · have f := norm5 (s1 x (by omega) x1 x2); have := G.free x hx; have l := G.links_.free x this.1
            exact ⟨f.2.2.1.trans this.1, f.2.2.2.1.trans l.1, f.2.2.2.2.trans l.2, .inl (f.2.1.trans this.2)⟩
    have lbk : ∀ b ∈ lb, norm (k.nd b) = norm (h.nd b) := fun b hb => by have := A.each b hb; exact oldk b (by omega) (by omega)
    have nameT : (k.nd h.top).name = (h.nd a).name := by rw [kt]; exact ft.2.1
    have Ak : Att k (c + 1) k.top c (lb ++ [h.top]) := by
      have mn : ∀ b ∈ lb, (k.nd b).name = (h.nd b).name := fun b hb => (lk_f (lk_norm (lbk b hb))).2.1
      have mk : ∀ b ∈ lb, keyOf k b = keyOf h b := fun b hb => (key_lk (lk_norm (lbk b hb))).1
      refine ⟨?_, ?_, ?_, ?_, fun b hb => ?_⟩
      · have : attrsOf k c = attrsOf h c ++ [((h.nd a).name, h.top)] := by unfold attrsOf; rw [ko c cT]; exact fc.2.2.2.2.2.2.2.2.2.2.1
        rw [this, A.names_, table_snoc, table_congr _ mn, nameT]
      · have : attrsNSOf k c = attrsNSOf h c ++ [(((h.nd a).ns, some (nssplit (h.nd a).name).2), h.top)] := by unfold attrsNSOf; rw [ko c cT]; exact fc.2.2.2.2.2.2.2.2.2.2.2
        rw [this, A.keys_, table_snoc, table_congr _ mk, keyT]
      · rw [List.map_append, List.map_congr_left mn]
        refine List.nodup_append.2 ⟨A.names, by simp, fun x hx y hy => ?_⟩
        obtain ⟨b, b1, b2⟩ := List.mem_map.1 hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton, nameT] at hy
        rw [← b2, hy]; exact fun h => (da b b1).1 h.symm
      · rw [List.map_append, List.map_congr_left mk]
        refine List.nodup_append.2 ⟨A.keys, by simp, fun x hx y hy => ?_⟩
        obtain ⟨b, b1, b2⟩ := List.mem_map.1 hx
        simp only [List.map_cons, List.map_nil, List.mem_singleton, keyT] at hy
        rw [← b2, hy, ← ka]; exact fun h => (da b b1).2 h.symm
      · rcases List.mem_append.1 hb with hb | hb
        · obtain ⟨q1, q2, q3, q4, q5⟩ := A.each b hb
          have f := lk_f (lk_norm (lbk b hb))
          exact ⟨q1, by omega, f.1.trans q3, f.2.2.2.2.2.2.2.2.1.trans q4, by rw [(key_lk (lk_norm (lbk b hb))).2, f.2.1]; exact q5⟩
        · have := List.mem_singleton.1 hb; subst this
          refine ⟨by omega, by omega, by rw [kt]; exact ft.1, by rw [kt]; exact ft.2.2.2.2.2.2.2.2.1, ?_⟩
          have h2 := congrArg Prod.snd keyT
          rw [nameT]; exact h2
    have lak : ∀ x ∈ la, norm (k.nd x) = norm (h.nd x) := fun x hx => by have := (S.each x (.tail _ hx)).1; exact oldk x (by omega) (by omega)
    have mn : ∀ b ∈ la, (k.nd b).name = (h.nd b).name := fun b hb => (lk_f (lk_norm (lak b hb))).2.1
    have mk : ∀ b ∈ la, keyOf k b = keyOf h b := fun b hb => (key_lk (lk_norm (lak b hb))).1
    have Sn := S.names; have Sk := S.keys
    simp only [List.map_cons, List.nodup_cons] at Sn Sk
    have ck : (k.nd c).attrs ≠ none := by
      rw [ko c cT]; intro h0
      have : (g.nd c).attrs.getD [] = attrsOf h c ++ [((h.nd a).name, h.top)] := fc.2.2.2.2.2.2.2.2.2.2.1
      rw [h0] at this; simp at this
    obtain ⟨g', lb', r1, r2, r3, r4, r5, r6, r7⟩ := ih (lb ++ [h.top]) k Gk nc (by omega) (by rw [ko c cT]; exact fc.1.trans ty) (by rw [ko c cT]; exact fc.2.2.2.2.2.2.1.trans dc) (fun hh => absurd hh ck) Ak
      ⟨by rw [List.map_congr_left mn]; exact Sn.2, by rw [List.map_congr_left mk]; exact Sk.2, fun x hx => ⟨(S.each x (.tail _ hx)).1, by rw [(key_lk (lk_norm (lak x hx))).2, mn x hx]; exact (S.each x (.tail _ hx)).2⟩⟩
      (fun x hx b hb => by
        rw [mn x hx, mk x hx]
        rcases List.mem_append.1 hb with hb | hb
        · rw [(lk_f (lk_norm (lbk b hb))).2.1, (key_lk (lk_norm (lbk b hb))).1]; exact dis x (.tail _ hx) b hb
        · have := List.mem_singleton.1 hb; subst this
          rw [nameT, keyT, ← ka]
          exact ⟨fun h => Sn.1 (List.mem_map.2 ⟨x, hx, h⟩), fun h => Sk.1 (List.mem_map.2 ⟨x, hx, h⟩)⟩)
    have tk : norm (g'.nd h.top) = norm (k.nd h.top) := r3.2 h.top (by omega) (Ne.symm cT)
    refine ⟨g', h.top :: lb', ?_, r2, ⟨by have := r3.1; omega, fun x hx xc => (r3.2 x (by omega) xc).trans (oldk x hx xc)⟩, by simpa using r4, ?_, fun b hb => ?_, ?_⟩
    · unfold cloneAttrs; rw [e1, bnd_ok]; simp only [ge]; exact r1
    · rw [List.map_cons, List.map_cons, r5]
      congr 1
      · have f := lk_f (lk_norm tk)
        unfold atOf upAt; rw [f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.1, kt]
        show ((g.nd h.top).name, (g.nd h.top).data, (g.nd h.top).ns, (g.nd h.top).pre, (g.nd a).spec) = _
        rw [ft.2.1, ft.2.2.1, ft.2.2.2.1, ft.2.2.2.2.1, fa.2.2.2.2.2.2.2.2.2.1]
      · refine List.map_congr_left fun x hx => ?_
        have f := lk_f (lk_norm (lak x hx))
        unfold atOf; rw [f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.1]
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact Nat.le_refl _
      · have := r6 b hb; omega
    · rw [r7, ko c cT]
      have h1 := congrArg (fun u : Nd => norm { u with attrs := none, attrsNS := none }) s2
      exact h1

/-! ### Appending a copy -/
theorem chain_eq {h g : H} : ∀ (l : List Nat) (q e : Option Nat), Chain h q l e → Chain g q l e → ∀ x ∈ l, (g.nd x).prev = (h.nd x).prev ∧ (g.nd x).next = (h.nd x).next
  | [], _, _, _, _, _, hx => by cases hx
  | c :: r, q, e, A, B, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨B.1.trans A.1.symm, B.2.1.trans A.2.1.symm⟩
    · exact chain_eq r _ e A.2.2 B.2.2 x hx
theorem without_free {h : H} (G : GoodB B h) {e q : Nat} (he : (h.nd e).parent = none) (hq : (h.nd q).ty ≠ 2) : e ∉ (h.nd q).kids := fun hm => by
  have := G.par.down q e hq hm; rw [he] at this; cases this
theorem placed_step {h g : H} (G : Good h) {cc e : Nat} (hc : cc < h.top) (he : e < h.top) (ne : e ≠ cc) (c2 : (h.nd cc).ty ≠ 2) (pc : (h.nd cc).parent = none) (pe : (h.nd e).parent = none) (P : Placed h g cc e (without h e cc) []) :
    Good g ∧ g.top = h.top ∧ (g.nd cc).kids = (h.nd cc).kids ++ [e] ∧ (∀ y, y ≠ cc → lk (g.nd y) = lk (h.nd y)) ∧ (∀ y, y ≠ cc → y ≠ e → y ∉ (h.nd cc).kids → norm (g.nd y) = norm (h.nd y)) ∧
      norm { g.nd cc with kids := [] } = norm { h.nd cc with kids := [] } := by
  have W : ∀ q, without h e q = (h.nd q).kids := fun q => by unfold without; simp [pe]
  have L : Links g := P.links G.links (fun ⟨q, hq, _⟩ => by rw [pe] at hq; cases hq) c2
  have ks : ∀ q, q ≠ cc → (g.nd q).kids = (h.nd q).kids := fun q hq => by rw [P.lists q, if_neg hq, W]
  have kc : (g.nd cc).kids = (h.nd cc).kids ++ [e] := by rw [P.lists cc, if_pos rfl, W]
  have pn : ∀ y, y ≠ e → (g.nd y).parent = (h.nd y).parent := fun y hy => by rw [P.parent y, if_neg hy]
  have tp : g.top = h.top := P.rest.1
  have lkeq : ∀ y, (g.nd y).kids = (h.nd y).kids → lk (g.nd y) = lk (h.nd y) := fun y hy => by rw [(P.rest.2 y).1, hy]; rfl
  have pv : ∀ y, y ≠ e → y ∉ (h.nd cc).kids → (g.nd y).prev = (h.nd y).prev ∧ (g.nd y).next = (h.nd y).next := fun y ye yk => by
    cases hp : (h.nd y).parent with
    | none => have a := G.links.free y hp; have b := L.free y ((pn y ye).trans hp); exact ⟨b.1.trans a.1.symm, b.2.trans a.2.symm⟩
    | some q =>
      have mq := G.par.up q y hp
      have qc : q ≠ cc := fun h => yk (h ▸ mq)
      have tq := G.links.noAttr y q hp
      have a := G.links.chain q tq
      have b := L.chain q (by rw [P.rest.ty]; exact tq)
      rw [ks q qc] at b
      exact chain_eq _ _ _ a b y mq
  refine ⟨⟨P.par, ⟨fun p _ => L.chain p, L.free, L.noAttr⟩, fun x => ⟨fun k hk => ?_, fun p hp => ?_⟩, fun x hx => ?_⟩, tp, kc, fun y hy => lkeq y (ks y hy), fun y y1 y2 y3 => ?_, ?_⟩
  · rw [tp]
    by_cases xc : x = cc
    · subst xc; rw [kc] at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact (G.low x).1 k hk
      · rw [List.mem_singleton.1 hk]; exact he
    · rw [ks x xc] at hk; exact (G.low x).1 k hk
  · rw [tp]; rw [P.parent x] at hp
    by_cases xe : x = e
    · rw [if_pos xe] at hp; cases hp; exact hc
    · rw [if_neg xe] at hp; exact (G.low x).2 p hp
  · rw [tp] at hx; rw [pn x (by omega), ks x (by omega)]; exact G.free x hx
  · have v := pv y y2 y3
    rw [(P.rest.2 y).1, ks y y1, pn y y2, v.1, v.2]; rfl
  · have v := pv cc (Ne.symm ne) (without_free G pc c2)
    rw [(P.rest.2 cc).1, pn cc (Ne.symm ne), v.1, v.2]; rfl
theorem app_raw {h : H} {cc e : Nat} (tc : (h.nd cc).ty = 1 ∨ (h.nd cc).ty = 11) (pe : (h.nd e).parent = none) (te : (h.nd e).ty ∈ childTypes (h.nd cc).ty) (t11 : (h.nd e).ty ≠ 11) :
    appendChild 2 cc e h = (.ok e, (appendRaw cc e (clearIf (withKids (h.nd e).ty) cc h)).sNext e none) := by
  have k1 : childless (h.nd cc).ty = false := by rcases tc with t | t <;> rw [t] <;> decide
  have s := same_clearIf (withKids (h.nd e).ty) cc h
  unfold appendChild
  rw [if_neg (by simp [k1]), if_neg (by rcases tc with t | t <;> rw [t] <;> decide), if_neg (by rcases tc with t | t <;> rw [t] <;> decide), if_neg t11]
  unfold appendOne
  rw [if_neg (by simpa using te)]; dsimp only
  unfold leave; rw [s.parent, pe]; rfl
theorem app_step {h : H} (G : GoodB B h) {cc e : Nat} (hc : cc < h.top) (he : e < h.top) (ne : e ≠ cc) (tc : (h.nd cc).ty = 1 ∨ (h.nd cc).ty = 11) (pc : (h.nd cc).parent = none) (pe : (h.nd e).parent = none)
    (te : (h.nd e).ty ∈ childTypes (h.nd cc).ty) (t11 : (h.nd e).ty ≠ 11) :
    ∃ g, appendChild 2 cc e h = (.ok e, g) ∧ GoodB B g ∧ g.top = h.top ∧ (g.nd cc).kids = (h.nd cc).kids ++ [e] ∧ (∀ y, y ≠ cc → lk (g.nd y) = lk (h.nd y)) ∧ (∀ y, y ≠ cc → y ≠ e → y ∉ (h.nd cc).kids → norm (g.nd y) = norm (h.nd y)) ∧
      norm { g.nd cc with kids := [] } = norm { h.nd cc with kids := [] } := by
  have c2 : (h.nd cc).ty ≠ 2 := by rcases tc with t | t <;> rw [t] <;> decide
  obtain ⟨g, e1, P⟩ := ((appendLaw_proven h 1 cc e G.par t11).2.1 (by unfold Parent; first | exact tc | (rcases tc with t | t <;> simp [t])) te).1
  have eg : g = (appendRaw cc e (clearIf (withKids (h.nd e).ty) cc h)).sNext e none := (Prod.mk.inj (e1.symm.trans (app_raw tc pe te t11))).2
  have s := same_clearIf (withKids (h.nd e).ty) cc h
  have ek := without_free G pe c2
  have SB : ∀ x, (g.nd x).prev = (if x = e then (h.nd cc).kids.getLast? else (h.nd x).prev) ∧ (g.nd x).next = (if x = e then none else if (h.nd cc).kids.getLast? = some x then some e else (h.nd x).next) := fun x => by
    have := appendRaw_links cc e (clearIf (withKids (h.nd e).ty) cc h) (by rw [s.prev]; exact (G.links_.free e pe).1) (by rw [s.kids]; exact fun hh => ek (List.mem_of_getLast? hh)) x
    rw [s.kids, s.prev, s.next] at this; rw [eg]; exact this
  have W : ∀ q, without h e q = (h.nd q).kids := fun q => by unfold without; simp [pe]
  have ks : ∀ q, q ≠ cc → (g.nd q).kids = (h.nd q).kids := fun q hq => by rw [P.lists q, if_neg hq, W]
  have kc : (g.nd cc).kids = (h.nd cc).kids ++ [e] := by rw [P.lists cc, if_pos rfl, W]
  have pn : ∀ y, y ≠ e → (g.nd y).parent = (h.nd y).parent := fun y hy => by rw [P.parent y, if_neg hy]
  have tp : g.top = h.top := P.rest.1
  have pv : ∀ y, y ≠ e → y ∉ (h.nd cc).kids → (g.nd y).prev = (h.nd y).prev ∧ (g.nd y).next = (h.nd y).next := fun y ye yk => by
    rw [(SB y).1, (SB y).2, if_neg ye, if_neg ye, if_neg fun hh => yk (List.mem_of_getLast? hh)]; exact ⟨rfl, rfl⟩
  have L : LinksB B g := ⟨fun q nb tq => by
      rw [P.rest.ty] at tq
      by_cases qc : q = cc
      · subst qc; rw [kc]
        have C := G.links_.chain q nb tq
        have nd := G.par.nodup q tq
        rcases List.eq_nil_or_concat (h.nd q).kids with e0 | ⟨l, a, e0⟩
        · rw [e0]; have v := SB e; rw [if_pos rfl, if_pos rfl, e0] at v; exact ⟨v.1, v.2, trivial⟩
        · rw [List.concat_eq_append] at e0
          rw [e0] at C nd ek ⊢
          have la : (h.nd q).kids.getLast? = some a := by rw [e0]; simp
          have C1 := (chain_split h l [a] none none).1 C
          have ae : a ≠ e := fun hh => ek (by simp [hh])
          have va := SB a; have ve := SB e; rw [if_neg ae, if_neg ae, la, if_pos rfl] at va; rw [if_pos rfl, if_pos rfl, la] at ve
          rw [List.append_assoc]
          refine (chain_split g l ([a] ++ [e]) none none).2 ⟨chain_same h g l _ _ (fun x hx => ?_) (by simpa using C1.1), ⟨va.1.trans C1.2.1, va.2, ve.1, ve.2, trivial⟩⟩
          have xe : x ≠ e := fun hh => ek (by simp [← hh, hx])
          have xa : a ≠ x := fun hh => by
            rw [List.nodup_append] at nd; exact nd.2.2 x hx a (by simp) hh.symm
          rw [(SB x).1, (SB x).2, if_neg xe, if_neg xe, la, if_neg (fun hh => xa (Option.some.inj hh))]; exact ⟨rfl, rfl⟩
      · rw [ks q qc]
        refine chain_same h g _ _ _ (fun x hx => pv x ?_ ?_) (G.links_.chain q nb tq)
        · rintro rfl; exact without_free G pe tq hx
        · intro hk; have a := G.par.down cc x c2 hk; have b := G.par.down q x tq hx; rw [a] at b; exact qc (Option.some.inj b).symm,
    fun y hy => by
      have ye : y ≠ e := by rintro rfl; rw [P.parent y, if_pos rfl] at hy; cases hy
      rw [pn y ye] at hy
      have v := pv y ye (without_free G hy c2)
      rw [v.1, v.2]; exact G.links_.free y hy,
    fun y q hy => by
      rw [P.rest.ty]
      by_cases ye : y = e
      · subst ye; rw [P.parent y, if_pos rfl] at hy; cases hy; exact c2
      · rw [pn y ye] at hy; exact G.links_.noAttr y q hy⟩
  have lkeq : ∀ y, (g.nd y).kids = (h.nd y).kids → lk (g.nd y) = lk (h.nd y) := fun y hy => by rw [(P.rest.2 y).1, hy]; rfl
  refine ⟨g, e1, ⟨P.par, L, fun x => ⟨fun k hk => ?_, fun p hp => ?_⟩, fun x hx => ?_⟩, tp, kc, fun y hy => lkeq y (ks y hy), fun y y1 y2 y3 => ?_, ?_⟩
  · rw [tp]
    by_cases xc : x = cc
    · subst xc; rw [kc] at hk
      rcases List.mem_append.1 hk with hk | hk
      · exact (G.low x).1 k hk
      · rw [List.mem_singleton.1 hk]; exact he
    · rw [ks x xc] at hk; exact (G.low x).1 k hk
  · rw [tp]; rw [P.parent x] at hp
    by_cases xe : x = e
    · rw [if_pos xe] at hp; cases hp; exact hc
    · rw [if_neg xe] at hp; exact (G.low x).2 p hp
  · rw [tp] at hx; rw [pn x (by omega), ks x (by omega)]; exact G.free x hx
  · have v := pv y y2 y3
    rw [(P.rest.2 y).1, ks y y1, pn y y2, v.1, v.2]; rfl
  · have v := pv cc (Ne.symm ne) (without_free G pc c2)
    rw [(P.rest.2 cc).1, pn cc (Ne.symm ne), v.1, v.2]; rfl

/-! ### The copy -/
def IsD (d : Nat) (o : Option Nat) : Prop := o = some d
/-- What a copy with root e gives, in the heap g that comes from h -/
structure CopiedB (B : Nat → Prop) (h g : H) (e d : Nat) (u : Tr) : Prop where
  good : GoodB B g
  lo : h.top ≤ e
  hi : e < g.top
  old : ∀ y < h.top, norm (g.nd y) = norm (h.nd y)
  loose : (g.nd e).parent = none
  tree : Desc g (IsD d) h.top g.top [e] u
abbrev Copied (h g : H) (e d : Nat) (u : Tr) : Prop := CopiedB (fun _ => False) h g e d u
/-- The loop over the children: they are copied into cc one after the other. -/
def Many (B : Nat → Prop) (n N d : Nat) (deep : Bool) (h0 : H) (l : List Nat) (k : Tr) : Prop := ∀ (h : H) (cc : Nat), GoodB B h → N ≤ cc → cc < h.top → ((h.nd cc).ty = 1 ∨ (h.nd cc).ty = 11) → (h.nd cc).parent = none → (∀ x ∈ (h.nd cc).kids, N ≤ x) → (∀ x < N, lk (h.nd x) = lk (h0.nd x)) →
  ∃ g l', cloneKids (fun k h => cloneNode_ n k deep d h) cc l h = (.ok (), g) ∧ GoodB B g ∧ h.top ≤ g.top ∧ (g.nd cc).kids = (h.nd cc).kids ++ l' ∧ (∀ y < h.top, y ≠ cc → lk (g.nd y) = lk (h.nd y) ∧ (y ∉ (h.nd cc).kids → norm (g.nd y) = norm (h.nd y))) ∧
    norm { g.nd cc with kids := [] } = norm { h.nd cc with kids := [] } ∧ Desc g (IsD d) h.top g.top l' k.up
theorem Att.empties {h : H} {lo hi c : Nat} {l : List Nat} (A : Att h lo hi c l) : (h.nd c).attrs = none → (h.nd c).attrsNS = none ∨ (h.nd c).attrsNS = some [] := fun h0 => by
  have h1 := A.names_; unfold attrsOf at h1; rw [h0] at h1
  have h2 : l = [] := by cases l with | nil => rfl | cons a r => simp [table] at h1
  have h3 := A.keys_; unfold attrsNSOf at h3; rw [h2] at h3
  cases hh : (h.nd c).attrsNS with
  | none => exact .inl rfl
  | some m => rw [hh] at h3; exact .inr (congrArg some h3)
theorem ens_norm {h : H} {c : Nat} (E : (h.nd c).attrs = none → (h.nd c).attrsNS = none ∨ (h.nd c).attrsNS = some []) (x : Nat) : norm ((ensure c h).nd x) = norm (h.nd x) := by
  rw [ensure_nd]
  by_cases h1 : x = c ∧ (h.nd c).attrs = none
  · rw [if_pos h1, h1.1]; have h2 := E h1.2
    unfold norm; rcases h2 with h2 | h2 <;> simp [h1.2, h2]
  · rw [if_neg h1]
def Tr.cut : Bool → Tr → Tr | true, t => t | false, _ => .nil
theorem one_el {n N d : Nat} {deep : Bool} {h : H} {c : Nat} {la : List Nat} {k : Tr} (G : GoodB B h) (cN : c < N) (Nt : N ≤ h.top) (ty : (h.nd c).ty = 1) (dc : (h.nd c).doc ≠ none) (A : Att h 0 N c la)
    (M : deep = true → Many B n N d deep h (h.nd c).kids k) :
    ∃ g, cloneNode_ (n + 1) c deep d h = (.ok h.top, g) ∧ CopiedB B h g h.top d (Tr.el (h.nd c).name (h.nd c).ns (h.nd c).pre (la.map (atOf h)) (k.cut deep) .nil).up := by
  let u : Nd := { ty := 1, name := (h.nd c).name, ns := (h.nd c).ns, pre := (nssplit (h.nd c).name).1, doc := some d }
  let h1 := (alloc u h).2
  have a1 : createElementNS d (h.nd c).ns (h.nd c).name h = (h.top, h1) := by
    unfold createElementNS newElement withDoc alloc H.upd; simp only [h1, u, alloc, Prod.mk.injEq, H.mk.injEq, and_true, true_and]; funext j; by_cases e : j = h.top <;> simp [e]
  have n1 : ∀ y, y ≠ h.top → h1.nd y = h.nd y := fun y hy => if_neg hy
  have n0 : h1.nd h.top = u := if_pos rfl
  have G1 : GoodB B h1 := G.alloc u rfl ⟨rfl, rfl, rfl⟩
  have E1 : (h1.nd c).attrs = none → (h1.nd c).attrsNS = none ∨ (h1.nd c).attrsNS = some [] := by rw [n1 c (by omega)]; exact A.empties
  let h2 := ensure c h1
  have t2 : h2.top = h.top + 1 := ensure_top c h1
  have m2 : ∀ y, norm (h2.nd y) = norm (h1.nd y) := ens_norm E1
  have G2 : GoodB B h2 := G1.congr (ensure_top c h1) m2
  have e2 : h2.nd h.top = u := by show (ensure c h1).nd h.top = u; rw [ensure_nd, if_neg (fun hh => by omega), n0]
  have old2 : ∀ y < h.top, norm (h2.nd y) = norm (h.nd y) := fun y hy => by rw [m2, n1 y (by omega)]
  have fc := lk_f (lk_norm (old2 c (by omega)))
  have at2 : (attrsOf h2 c).map (·.2) = la := by
    have : attrsOf h2 c = attrsOf h c := fc.2.2.2.2.2.2.2.2.2.2.1
    rw [this, A.names_]; unfold table; simp [Function.comp_def]
  have nm : ∀ a ∈ la, (h2.nd a).name = (h.nd a).name ∧ keyOf h2 a = keyOf h a ∧ localName h2 a = localName h a ∧ atOf h2 a = atOf h a := fun a ha => by
    have q := lk_norm (old2 a (by have := (A.each a ha).2.1; omega)); have f := lk_f q
    exact ⟨f.2.1, (key_lk q).1, (key_lk q).2, by unfold atOf; rw [f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.1]⟩
  obtain ⟨g1, lb, r1, r2, r3, r4, r5, r6, r7⟩ := attrs_loop N h.top d la [] h2 G2 Nt (by omega) (by rw [e2]) (by rw [e2]) (fun _ => by rw [e2]; exact .inl rfl)
    ⟨by unfold attrsOf; rw [e2]; rfl, by unfold attrsNSOf; rw [e2]; rfl, .nil, .nil, fun _ h => by cases h⟩
    ⟨by rw [List.map_congr_left fun a ha => (nm a ha).1]; exact A.names, by rw [List.map_congr_left fun a ha => (nm a ha).2.1]; exact A.keys, fun a ha => ⟨(A.each a ha).2.1, by rw [(nm a ha).2.2.1, (nm a ha).1]; exact (A.each a ha).2.2.2.2⟩⟩
    (fun _ _ _ h => by cases h)
  have old1 : ∀ y < h.top, norm (g1.nd y) = norm (h.nd y) := fun y hy => (r3.2 y (by omega) (by omega)).trans (old2 y hy)
  rw [e2] at r7
  have p1 : (g1.nd h.top).ty = 1 := by have q := congrArg Nd.ty r7; exact q
  have p2 : (g1.nd h.top).name = (h.nd c).name := by have q := congrArg Nd.name r7; exact q
  have p3 : (g1.nd h.top).ns = (h.nd c).ns := by have q := congrArg Nd.ns r7; exact q
  have p4 : (g1.nd h.top).pre = (nssplit (h.nd c).name).1 := by have q := congrArg Nd.pre r7; exact q
  have p5 : (g1.nd h.top).doc = some d := by have q := congrArg Nd.doc r7; exact q
  have p6 : (g1.nd h.top).kids = [] := by have q := congrArg Nd.kids r7; exact q
  have p7 : (g1.nd h.top).parent = none := by have q := congrArg Nd.parent r7; exact q
  have ats : lb.map (atOf g1) = (la.map (atOf h)).map upAt := by
    rw [r5, List.map_map]; exact List.map_congr_left fun a ha => by rw [(nm a ha).2.2.2]; rfl
  have tg : h.top < g1.top := by have := r3.1; omega
  have A1 : Att g1 h.top g1.top h.top lb := by
    rw [List.nil_append] at r4; exact ⟨r4.names_, r4.keys_, r4.names, r4.keys, fun a ha => by have := r4.each a ha; exact ⟨by omega, this.2.1, this.2.2⟩⟩
  have S : cloneNode_ (n + 1) c deep d h = if deep = true then bnd (cloneKids (fun k h => cloneNode_ n k deep d h) h.top (h.nd c).kids g1) fun _ h' => (.ok h.top, h') else (.ok h.top, g1) := by
    rw [cloneNode_, if_neg dc]
    simp only [ty, a1]
    show bnd (cloneAttrs h.top ((attrsOf h2 c).map (·.2)) h2) _ = _
    have kk : (g1.nd c).kids = (h.nd c).kids := (lk_f (lk_norm (old1 c (by omega)))).2.2.2.2.2.2.2.1
    rw [at2, r1, bnd_ok]; simp only [kk]
  cases deep with
  | false =>
    refine ⟨g1, S, r2, Nat.le_refl _, tg, old1, p7, ?_⟩
    have D := Desc.el (dc := IsD d) h.top [] lb .nil .nil (Nat.le_refl _) tg p1 p5 A1 (by rw [p6]; exact .nil) .nil
    rw [p2, p3, p4, ats] at D; exact D
  | true =>
    obtain ⟨g2, l', s1, s2, s3, s4, s5, s6, s7⟩ := M rfl g1 h.top r2 Nt tg (.inl p1) p7 (by rw [p6]; intro x hx; cases hx) (fun x hx => lk_norm (old1 x (by omega)))
    rw [p6, List.nil_append] at s4
    refine ⟨g2, ?_, s2, Nat.le_refl _, by omega, fun y hy => ((s5 y (by omega) (by omega)).2 (by rw [p6]; simp)).trans (old1 y hy), ?_, ?_⟩
    · rw [S, if_pos rfl, s1]; rfl
    · have q := congrArg Nd.parent s6; exact Eq.trans q p7
    · have q1 : (g2.nd h.top).ty = (g1.nd h.top).ty := by have q := congrArg Nd.ty s6; exact q
      have q2 : (g2.nd h.top).name = (g1.nd h.top).name := by have q := congrArg Nd.name s6; exact q
      have q3 : (g2.nd h.top).ns = (g1.nd h.top).ns := by have q := congrArg Nd.ns s6; exact q
      have q4 : (g2.nd h.top).pre = (g1.nd h.top).pre := by have q := congrArg Nd.pre s6; exact q
      have q5 : (g2.nd h.top).doc = (g1.nd h.top).doc := by have q := congrArg Nd.doc s6; exact q
      have q6 : (g2.nd h.top).attrs.getD [] = (g1.nd h.top).attrs.getD [] := by have q := congrArg Nd.attrs s6; exact Option.some.inj q
      have q7 : (g2.nd h.top).attrsNS.getD [] = (g1.nd h.top).attrsNS.getD [] := by have q := congrArg Nd.attrsNS s6; exact Option.some.inj q
      have ol : ∀ a ∈ lb, lk (g2.nd a) = lk (g1.nd a) := fun a ha => (s5 a (A1.each a ha).2.1 (by have := (r4.each a (by simpa using ha)).1; omega)).1
      have A2 : Att g2 h.top g2.top h.top lb := by
        have ne : ∀ a ∈ lb, (g2.nd a).name = (g1.nd a).name := fun a ha => (lk_f (ol a ha)).2.1
        have ke : ∀ a ∈ lb, keyOf g2 a = keyOf g1 a := fun a ha => (key_lk (ol a ha)).1
        refine ⟨?_, ?_, by rw [List.map_congr_left ne]; exact A1.names, by rw [List.map_congr_left ke]; exact A1.keys, fun a ha => ?_⟩
        · rw [table_congr _ ne]; exact q6.trans A1.names_
        · rw [table_congr _ ke]; exact q7.trans A1.keys_
        · obtain ⟨b1, b2, b3, b4, b5⟩ := A1.each a ha; have f := lk_f (ol a ha)
          exact ⟨b1, by omega, f.1.trans b3, f.2.2.2.2.2.2.2.2.1.trans b4, by rw [(key_lk (ol a ha)).2, ne a ha]; exact b5⟩
      have at' : lb.map (atOf g2) = lb.map (atOf g1) := List.map_congr_left fun a ha => by
        have f := lk_f (ol a ha); unfold atOf; rw [f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.1]
      have D := Desc.el (dc := IsD d) h.top [] lb k.up .nil (Nat.le_refl _) (show h.top < g2.top by omega) (q1.trans p1) (q5.trans p5) A2 (by rw [s4]; exact s7.frame (by omega) (Nat.le_refl _) (fun _ _ _ => rfl)) .nil
      rw [q2, q3, q4, p2, p3, p4, at', ats] at D; exact D
theorem one_leaf {n d : Nat} {deep : Bool} {h : H} {c : Nat} (G : GoodB B h) (dc : (h.nd c).doc ≠ none) (L : leafName (h.nd c).ty (h.nd c).name) :
    ∃ g, cloneNode_ (n + 1) c deep d h = (.ok h.top, g) ∧ CopiedB B h g h.top d (.leaf (h.nd c).ty (h.nd c).name (h.nd c).data .nil) := by
  let u : Nd := { ty := (h.nd c).ty, name := (h.nd c).name, data := (h.nd c).data, doc := some d }
  have e1 : cloneNode_ (n + 1) c deep d h = (.ok h.top, (alloc u h).2) := by
    have C := createLaw_proven
    rw [cloneNode_, if_neg dc]
    rcases L with ⟨t, m⟩ | ⟨t, m⟩ | t | ⟨t, m⟩ <;> simp only [t] <;>
      (simp only [createTextNode, createCDATASection, createProcessingInstruction, createComment, newText, alloc, withDoc, H.sData, H.upd, u, t, Prod.mk.injEq, H.mk.injEq, and_true, true_and]; funext j; by_cases e : j = h.top <;> simp [e, *])
  have n0 : (alloc u h).2.nd h.top = u := if_pos rfl
  refine ⟨_, e1, G.alloc u rfl ⟨rfl, rfl, rfl⟩, Nat.le_refl _, Nat.lt_succ_self _, fun y hy => ?_, by rw [n0], ?_⟩
  · have : (alloc u h).2.nd y = h.nd y := if_neg (by omega)
    rw [this]
  · have D := Desc.leaf (h := (alloc u h).2) (dc := IsD d) (lo := h.top) (hi := h.top + 1) h.top [] .nil (Nat.le_refl _) (Nat.lt_succ_self _) (by rw [n0]; exact L) (by rw [n0]; rfl) .nil
    rw [n0] at D; exact D
theorem Desc.cons_el {h : H} {dc : Option Nat → Prop} {lo hi e : Nat} {l : List Nat} {a b c x k n : _} (D : Desc h dc lo hi [e] (.el a b c x k .nil)) (E : Desc h dc lo hi l n) : Desc h dc lo hi (e :: l) (.el a b c x k n) := by
  cases D with | el _ _ la _ _ h1 h2 h3 h4 h5 h6 h7 => exact .el _ _ la _ _ h1 h2 h3 h4 h5 h6 E
theorem Desc.cons_leaf {h : H} {dc : Option Nat → Prop} {lo hi e : Nat} {l : List Nat} {a b c n : _} (D : Desc h dc lo hi [e] (.leaf a b c .nil)) (E : Desc h dc lo hi l n) : Desc h dc lo hi (e :: l) (.leaf a b c n) := by
  cases D with | leaf _ _ _ h1 h2 h3 h4 h5 => exact .leaf _ _ _ h1 h2 h3 h4 E
theorem Desc.wide {h : H} {dc : Option Nat → Prop} {lo hi lo' hi' : Nat} {l : List Nat} {t : Tr} (D : Desc h dc lo hi l t) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Desc h dc lo' hi' l t := D.frame h1 h2 fun _ _ _ => rfl
theorem Desc.el_ty {h : H} {dc : Option Nat → Prop} {lo hi e : Nat} {l : List Nat} {a b c x k n : _} (D : Desc h dc lo hi (e :: l) (.el a b c x k n)) : (h.nd e).ty = 1 := by
  cases D with | el _ _ _ _ _ _ _ h3 => exact h3
theorem Desc.leaf_ty {h : H} {dc : Option Nat → Prop} {lo hi e : Nat} {l : List Nat} {a b c n : _} (D : Desc h dc lo hi (e :: l) (.leaf a b c n)) : leafName (h.nd e).ty (h.nd e).name := by
  cases D with | leaf _ _ _ _ _ h3 => exact h3
/-- One copy, then the others -/
theorem many_step {n N d : Nat} {h0 : H} {c : Nat} {r : List Nat} {u k : Tr} (M : Many B n N d true h0 r k) (ty5 : ∀ g e, Desc g (IsD d) 0 g.top [e] u → (g.nd e).ty = 1 ∨ leafName (g.nd e).ty (g.nd e).name)
    (O : ∀ h, GoodB B h → N ≤ h.top → (∀ x < N, lk (h.nd x) = lk (h0.nd x)) → ∃ g, cloneNode_ n c true d h = (.ok h.top, g) ∧ CopiedB B h g h.top d u) :
    ∀ (h : H) (cc : Nat), GoodB B h → N ≤ cc → cc < h.top → ((h.nd cc).ty = 1 ∨ (h.nd cc).ty = 11) → (h.nd cc).parent = none → (∀ x ∈ (h.nd cc).kids, N ≤ x) → (∀ x < N, lk (h.nd x) = lk (h0.nd x)) →
  ∃ g l', cloneKids (fun k h => cloneNode_ n k true d h) cc (c :: r) h = (.ok (), g) ∧ GoodB B g ∧ h.top ≤ g.top ∧ (g.nd cc).kids = (h.nd cc).kids ++ h.top :: l' ∧ (∀ y < h.top, y ≠ cc → lk (g.nd y) = lk (h.nd y) ∧ (y ∉ (h.nd cc).kids → norm (g.nd y) = norm (h.nd y))) ∧
    norm { g.nd cc with kids := [] } = norm { h.nd cc with kids := [] } ∧ Desc g (IsD d) h.top g.top [h.top] u ∧ Desc g (IsD d) h.top g.top l' k.up := by
  intro h cc G Nc ct tc pc kN s0
  obtain ⟨g1, e1, O1⟩ := O h G (by omega) s0
  have oc := norm5 (O1.old cc ct)
  have ty5' := ty5 g1 h.top (O1.tree.wide (Nat.zero_le _) (Nat.le_refl _))
  have tc1 : (g1.nd cc).ty = 1 ∨ (g1.nd cc).ty = 11 := by rw [oc.1]; exact tc
  have ho := O1.hi
  obtain ⟨g2, e2, G2, t2, k2, l2, nn2, c2⟩ := app_step O1.good (cc := cc) (e := h.top) (by omega) O1.hi (by omega) tc1 (by rw [oc.2.2.1]; exact pc) O1.loose
    (by rcases ty5' with t | ⟨t, _⟩ | ⟨t, _⟩ | t | ⟨t, _⟩ <;> rcases tc1 with w | w <;> rw [t, w] <;> decide) (by rcases ty5' with t | ⟨t, _⟩ | ⟨t, _⟩ | t | ⟨t, _⟩ <;> rw [t] <;> decide)
  rw [oc.2.1] at k2 nn2
  have tc2 : (g2.nd cc).ty = (g1.nd cc).ty := by have q := congrArg Nd.ty c2; exact q
  have pc2 : (g2.nd cc).parent = (g1.nd cc).parent := by have q := congrArg Nd.parent c2; exact q
  obtain ⟨g3, l', e3, G3, t3, k3, l3, c3, D3⟩ := M g2 cc G2 Nc (by omega) (by rw [tc2]; exact tc1) (by rw [pc2, oc.2.2.1]; exact pc) (by rw [k2]; intro x hx; rcases List.mem_append.1 hx with hx | hx; exact kN x hx; rw [List.mem_singleton.1 hx]; omega)
    (fun x hx => by rw [l2 x (by omega), lk_norm (O1.old x (by omega))]; exact s0 x hx)
  have step : ∀ y, h.top ≤ y → y < g1.top → lk (g3.nd y) = lk (g1.nd y) := fun y h1 h2 => by rw [(l3 y (by omega) (by omega)).1, l2 y (by omega)]
  refine ⟨g3, l', ?_, G3, by omega, by rw [k3, k2, List.append_assoc]; rfl, fun y hy yc => ⟨?_, fun yk => ?_⟩, ?_, O1.tree.frame (Nat.le_refl _) (by omega) step, D3.wide (by omega) (Nat.le_refl _)⟩
  · unfold cloneKids; simp only [e1, bnd_ok, e2]; exact e3
  · rw [(l3 y (by omega) yc).1, l2 y yc, lk_norm (O1.old y hy)]
  · have n1 : y ≠ h.top := by omega
    rw [(l3 y (by omega) yc).2 (by rw [k2]; simp [yk, n1]), nn2 y yc n1 yk, O1.old y hy]
  · rw [c3, c2]; have q := congrArg (fun u : Nd => norm { u with kids := [] }) (O1.old cc ct); exact q
theorem Att.wide {h : H} {lo hi lo' hi' c : Nat} {l : List Nat} (A : Att h lo hi c l) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') : Att h lo' hi' c l :=
  ⟨A.names_, A.keys_, A.names, A.keys, fun a ha => by have := A.each a ha; exact ⟨by omega, by omega, this.2.2⟩⟩
theorem many {N d : Nat} {h0 : H} {l : List Nat} {t : Tr} (D : Desc h0 (· ≠ none) 0 N l t) : ∀ n, t.size ≤ n → Many B n N d true h0 l t := by
  induction D with
  | nil => intro n _ h cc G _ _ _ _ _ _; exact ⟨h, [], rfl, G, Nat.le_refl _, by simp, fun _ _ _ => ⟨rfl, fun _ => rfl⟩, rfl, .nil⟩
  | el c r la k t' c1 c2 c3 c4 A Dk Dr ik ir =>
    intro n hn
    simp only [Tr.size] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro h cc G q1 q2 q3 q4 q5 q6
    obtain ⟨g, l', w1, w2, w3, w4, w5, w6, w7, w8⟩ := many_step (c := c) (u := (Tr.el (h0.nd c).name (h0.nd c).ns (h0.nd c).pre (la.map (atOf h0)) k .nil).up) (ir (m + 1) (by omega))
      (fun g e D => .inl D.el_ty)
      (fun h G Nt s0 => by
        have f := lk_f (s0 c c2)
        have at' : la.map (atOf h) = la.map (atOf h0) := List.map_congr_left fun a ha => by
          have f := lk_f (s0 a (A.each a ha).2.1); unfold atOf; rw [f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2.2.2.2.2.1]
        have := one_el (n := m) (d := d) (deep := true) (k := k) G c2 Nt (f.1.trans c3) (by rw [f.2.2.2.2.2.2.1]; exact c4) (A.frame (s0 c c2) fun a ha => s0 a (A.each a ha).2.1)
          (fun _ => by rw [f.2.2.2.2.2.2.2.1]; exact fun h' cc a b c' d' e' f' g' => ik m (by omega) h' cc a b c' d' e' f' (fun x hx => (g' x hx).trans (s0 x hx)))
        rw [f.2.1, f.2.2.2.1, f.2.2.2.2.1, at'] at this; exact this) h cc G q1 q2 q3 q4 q5 q6
    exact ⟨g, h.top :: l', w1, w2, w3, w4, w5, w6, w7.cons_el w8⟩
  | leaf c r t' c1 c2 c3 c4 Dr ir =>
    intro n hn
    simp only [Tr.size] at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    intro h cc G q1 q2 q3 q4 q5 q6
    obtain ⟨g, l', w1, w2, w3, w4, w5, w6, w7, w8⟩ := many_step (c := c) (u := .leaf (h0.nd c).ty (h0.nd c).name (h0.nd c).data .nil) (ir (m + 1) (by omega))
      (fun g e D => .inr D.leaf_ty)
      (fun h G Nt s0 => by
        have f := lk_f (s0 c c2)
        have := one_leaf (n := m) (d := d) (deep := true) G (by rw [f.2.2.2.2.2.2.1]; exact c4) (by rw [f.1, f.2.1]; exact c3)
        rw [f.1, f.2.1, f.2.2.1] at this; exact this) h cc G q1 q2 q3 q4 q5 q6
    exact ⟨g, h.top :: l', w1, w2, w3, w4, w5, w6, w7.cons_leaf w8⟩

end
/-- The tree without what is below its root -/
def Tr.flat : Tr → Tr | .el a b c l _ n => .el a b c l .nil n | t => t
/-- Each prefix is what stands before the first colon of the name. -/
def Tr.Std : Tr → Prop
  | .nil => True
  | .el n _ p l k r => p = (nssplit n).1 ∧ (∀ a ∈ l, a.2.2.2.1 = (nssplit a.1).1) ∧ k.Std ∧ r.Std
  | .leaf _ _ _ r => r.Std
def copyOf (deep : Bool) (t : Tr) : Tr := (if deep = true then t else t.flat).up
/-- `_clone_node`, `Node.cloneNode` and `Document.importNode` on an Element, a Text, a CDATASection, a ProcessingInstruction or a Comment x, with the tree t at x: the result is a new node c with a tree of new nodes, equal to t, or to its root with the attributes if not deep, but each prefix is now what stands in the name; their ownerDocument is d (that of x for cloneNode); c has no parent; the links are consistent; and each old node has all it had, but the id caches may be empty and an Element may have two empty dicts in the place of none. -/
def CloneLaw : Prop := ∀ (h : H) (x d n : Nat) (deep : Bool) (t : Tr), Good h → Desc h (· ≠ none) 0 h.top [x] t → t.size ≤ n →
  (∃ g c, cloneNode_ n x deep d h = (.ok c, g) ∧ importNode n d x deep h = (.ok c, g) ∧ Copied h g c d (copyOf deep t)) ∧
  (∀ o, (h.nd x).doc = some o → ∃ g c, cloneNode n x deep h = (.ok (some c), g) ∧ Copied h g c o (copyOf deep t)) ∧
  (t.Std → t.up = t)
theorem up_std : ∀ t : Tr, t.Std → t.up = t
  | .nil, _ => rfl
  | .el n ns p l k r, h => by
    have : l.map upAt = l := by
      conv => rhs; rw [← List.map_id l]
      exact List.map_congr_left fun a ha => by unfold upAt; rw [← h.2.1 a ha]; rfl
    unfold Tr.up; rw [this, ← h.1, up_std k h.2.2.1, up_std r h.2.2.2]
  | .leaf _ _ _ r, h => by unfold Tr.up; rw [up_std r h]
theorem cloneLaw_proven : CloneLaw := by
  intro h x d n deep t G D hn
  have core : ∀ d, (h.nd x).ty ≠ 9 ∧ (h.nd x).ty ≠ 10 ∧ ∃ g, cloneNode_ n x deep d h = (.ok h.top, g) ∧ Copied h g h.top d (copyOf deep t) := fun d => by
    cases D with
    | el _ _ la k _ c1 c2 c3 c4 A Dk Dr =>
      cases Dr
      simp only [Tr.size] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨by rw [c3]; decide, by rw [c3]; decide, ?_⟩
      have := one_el (n := m) (d := d) (deep := deep) (k := k) G c2 (Nat.le_refl _) c3 c4 A (fun e => by subst e; exact many Dk m (by omega))
      cases deep <;> exact this
    | leaf _ _ _ c1 c2 c3 c4 Dr =>
      cases Dr
      simp only [Tr.size] at hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases c3 with ⟨t, _⟩ | ⟨t, _⟩ | t | ⟨t, _⟩ <;> rw [t] <;> decide
      · rcases c3 with ⟨t, _⟩ | ⟨t, _⟩ | t | ⟨t, _⟩ <;> rw [t] <;> decide
      · have := one_leaf (n := m) (d := d) (deep := deep) G c4 c3
        cases deep <;> exact this
  refine ⟨?_, fun o ho => ?_, up_std t⟩
  · obtain ⟨a, b, g, e, O⟩ := core d
    exact ⟨g, h.top, e, by unfold importNode; rw [if_neg a, if_neg b]; exact e, O⟩
  · obtain ⟨a, b, g, e, O⟩ := core o
    exact ⟨g, h.top, by unfold cloneNode; rw [if_neg a, if_neg b, ho]; simp only [Option.getD_some, e, bnd_ok], O⟩
end PyLean.TextLibs.Dom
