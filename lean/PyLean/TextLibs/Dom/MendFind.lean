import PyLean.TextLibs.Dom.MendAttr

/-! `Document.getElementById` (Lib/xml/dom/minidom.py:1755-1811), with the IDs of a DTD -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-! ### The body -/
/-- `_get_elem_info(node)`: the info of a node that a DTD has declared, here its method `isId(name)` -/
abbrev Infs := Nat → Option (T → Bool)
/-- `info.isIdNS(attr.namespaceURI, attr.localName)`: the method of ElementInfo (Lib/xml/dom/expatbuilder.py:108) wants four arguments. -/
def isIdNSErr : E := err "TypeError" "ElementInfo.isIdNS() missing 2 required positional arguments: 'auri' and 'aname'"
/-- `self._id_cache[attr.value] = node` -/
def remember (d : Nat) (v : T) (node : Nat) (h : H) : H := h.upd d fun x => { x with cache := dput v node x.cache }
/-- `for attr in node.attributes.values()` with an info (:1784-1802) -/
def byInfo (d node : Nat) (id : T) (f : T → Bool) : List Nat → Option Nat → H → R (Option Nat)
  | [], res, h => (.ok res, h)
  | a :: r, res, h =>
    if full (h.nd a).ns = true then (.error isIdNSErr, h)
    else if f (h.nd a).name = true then
      let v := (h.nd a).data
      let h := remember d v node h
      if v = id then byInfo d node id f r (some node) h else if (h.nd node).magic = 0 then (.ok res, h) else byInfo d node id f r res h
    else if (h.nd a).isId = true then
      let v := (h.nd a).data
      let h := remember d v node h
      if v = id then byInfo d node id f r (some node) h else if (h.nd node).magic = 1 then (.ok res, h) else byInfo d node id f r res h
    else byInfo d node id f r res h
/-- The same without an info (:1803-1808) -/
def bySet (d node : Nat) (id : T) : List Nat → Option Nat → H → R (Option Nat)
  | [], res, h => (.ok res, h)
  | a :: r, res, h =>
    if (h.nd a).isId = true then
      let v := (h.nd a).data
      let h := remember d v node h
      bySet d node id r (if v = id then some node else res) h
    else bySet d node id r res h
def look (inf : Infs) (d node : Nat) (id : T) (h : H) : R (Option Nat) := match inf node with
  | some f => let h := ensure node h; byInfo d node id f ((attrsOf h node).map (·.2)) none h
  | none => if (h.nd node).magic ≠ 0 then let h := ensure node h; bySet d node id ((attrsOf h node).map (·.2)) none h else (.ok none, h)
def kidsW (h : H) (x : Nat) : List Nat := (h.nd x).kids.filter fun c => withKids (h.nd c).ty
/-- `while stack: ...` (:1773-1810) -/
def search (inf : Infs) (d : Nat) (id : T) : Nat → H → R (Option Nat)
  | 0, h => (.error outOfFuel, h)
  | n + 1, h => match ((h.nd d).stack.getD []).getLast? with
    | none => (.ok none, h)
    | some node =>
      bnd (look inf d node id (h.upd d fun x => { x with stack := some ((x.stack.getD []).dropLast ++ kidsW h node) })) fun res h =>
      match res with
      | some r => (.ok (some r), h)
      | none => search inf d id n h
/-- `has`: `self._elem_info` is not empty. The number n bounds the nodes that are looked at. -/
def getById (has : Bool) (inf : Infs) (n d : Nat) (id : T) (h : H) : R (Option Nat) := match dget id (h.nd d).cache with
  | some e => (.ok (some e), h)
  | none =>
    if ¬ (has = true ∨ (h.nd d).count ≠ 0) then (.ok none, h) else
    match (h.nd d).stack with
    | none => match docElem h d with
      | some r => search inf d id n (h.upd d fun x => { x with stack := some [r] })
      | none => (.error (noneHas "childNodes"), h.upd d fun x => { x with stack := some [] })
    | some [] => (.ok none, h)
    | some _ => search inf d id n h

/-! ### What it finds -/
/-- e is r or an Element (or an entity reference) below it. -/
inductive Under (h : H) (r : Nat) : Nat → Prop
  | refl : Under h r r
  | step (p c : Nat) : Under h r p → c ∈ kidsW h p → Under h r c
/-- The attribute a of e is an ID: the DTD says so, or setIdAttribute has made it one. -/
def IsIdAttr (inf : Infs) (h : H) (e a : Nat) : Prop := (∃ f, inf e = some f ∧ f (h.nd a).name = true) ∨ (h.nd a).isId = true
/-- e has an attribute that is an ID with the value v. -/
def HasId (inf : Infs) (h : H) (e : Nat) (v : T) : Prop := ∃ a ∈ (attrsOf h e).map (·.2), IsIdAttr inf h e a ∧ (h.nd a).data = v
/-- What minidom keeps up for an Element: the two dicts of attributes are empty together, and `_magic_id_nodes` counts the attributes that setIdAttribute has made IDs. If the DTD declares something for the Element, then moreover: no attribute has a namespace, at most one is declared as an ID, and there is no ID of both kinds. (Without the first a TypeError comes, and without the last an ID can be missed: `noTypeError_refuted`, `declaredFound_refuted`.) -/
structure Fine (inf : Infs) (h : H) (e : Nat) : Prop where
  lazy : attrsOf h e = [] → attrsNSOf h e = []
  magic : (h.nd e).magic = (((attrsOf h e).map (·.2)).filter fun a => (h.nd a).isId).length
  plain : ∀ f, inf e = some f → ∀ a ∈ (attrsOf h e).map (·.2), full (h.nd a).ns = false
  one : ∀ f, inf e = some f → (((attrsOf h e).map (·.2)).filter fun a => f (h.nd a).name).length ≤ 1
  kind : ∀ f, inf e = some f → (h.nd e).magic = 0 ∨ ∀ a ∈ (attrsOf h e).map (·.2), f (h.nd a).name = false
/-- The trees at l have k nodes. -/
inductive Size (h : H) : List Nat → Nat → Prop
  | nil : Size h [] 0
  | cons (e : Nat) (r : List Nat) (a b : Nat) : Size h (kidsW h e) a → Size h r b → Size h (e :: r) (a + b + 1)
/-- The search of the document d can go on: what the cache has is right, and each ID that is not in the cache is in an Element below one of the stack. So it is when nothing has been searched yet (stack None, cache empty), which each change of the tree or of an attribute brings back, and so each call leaves it. -/
structure State (has : Bool) (inf : Infs) (h : H) (d root : Nat) : Prop where
  cache : ∀ v e, dget v (h.nd d).cache = some e → Under h root e ∧ HasId inf h e v
  stack : ((h.nd d).stack = none ∧ (h.nd d).cache = []) ∨ ∃ st, (h.nd d).stack = some st ∧ (∀ s ∈ st, Under h root s) ∧ ∀ e v, Under h root e → HasId inf h e v → dget v (h.nd d).cache ≠ none ∨ ∃ s ∈ st, Under h s e
  idle : has = false → (h.nd d).count = 0 → ∀ e v, Under h root e → ¬ HasId inf h e v
  fine : ∀ e, Under h root e → Fine inf h e
  finite : ∃ k, Size h [root] k
/-- The two id fields and dicts not yet made aside, a node is the same. -/
def nrm (u : Nd) : Nd := { u with cache := [], stack := none, attrs := some (u.attrs.getD []), attrsNS := some (u.attrsNS.getD []) }
def Kept (h g : H) (d : Nat) : Prop := g.top = h.top ∧ (∀ x, nrm (g.nd x) = nrm (h.nd x)) ∧ ∀ x ≠ d, (g.nd x).cache = (h.nd x).cache ∧ (g.nd x).stack = (h.nd x).stack
abbrev ById := Bool → Infs → Nat → Nat → T → H → R (Option Nat)
/-- `d.getElementById(id)` for a document with the documentElement root: an Element of the tree with an ID attribute of that value, if there is one, and None if and only if there is none, also when earlier searches have stopped half way. Only the cache and the stack of d change, and the search can go on. (Which one of several with the same ID comes out depends on the searches before.) A document without a documentElement raises AttributeError if it has infos or `_magic_id_count` is not 0, and only at the first call: the empty stack that it leaves gives None after that. -/
def ByIdLaw (f : ById) : Prop := ∀ (has : Bool) (inf : Infs) (d : Nat) (id : T) (h : H),
  (∀ root, docElem h d = some root → State has inf h d root → ∃ n0, ∀ n, n0 ≤ n → ∃ r g, f has inf n d id h = (.ok r, g) ∧ (∀ e, r = some e → Under h root e ∧ HasId inf h e id) ∧
    (r = none → ∀ e, Under h root e → ¬ HasId inf h e id) ∧ Kept h g d ∧ State has inf g d root) ∧
  (docElem h d = none → (h.nd d).cache = [] → ∀ n,
    ((has = true ∨ (h.nd d).count ≠ 0) → (h.nd d).stack = none → f has inf n d id h = (.error (err "AttributeError" "'NoneType' object has no attribute 'childNodes'"), h.upd d fun x => { x with stack := some [] })) ∧
    ((h.nd d).stack = some [] ∨ has = false ∧ (h.nd d).count = 0 → f has inf n d id h = (.ok none, h)))

/-! ### Proof -/
theorem dget_dput {κ : Type} [DecidableEq κ] (k n : κ) (v : Nat) (l : List (κ × Nat)) : dget k (dput n v l) = if n = k then some v else dget k l := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    obtain ⟨m, w⟩ := x
    unfold dput
    by_cases h1 : m = n
    · subst h1; rw [if_pos rfl]; unfold dget; by_cases h2 : m = k <;> simp [h2]
    · rw [if_neg h1]; unfold dget; rw [ih]
      by_cases h2 : m = k
      · subst h2; rw [if_pos rfl, if_neg (Ne.symm h1), if_pos rfl]
      · rw [if_neg h2, if_neg h2]
theorem nrm_f {u v : Nd} (e : nrm u = nrm v) : u.ty = v.ty ∧ u.name = v.name ∧ u.data = v.data ∧ u.ns = v.ns ∧ u.kids = v.kids ∧ u.isId = v.isId ∧ u.magic = v.magic ∧ u.count = v.count ∧ u.attrs.getD [] = v.attrs.getD [] :=
  ⟨(by have h := congrArg Nd.ty e; exact h), (by have h := congrArg Nd.name e; exact h), (by have h := congrArg Nd.data e; exact h), (by have h := congrArg Nd.ns e; exact h), (by have h := congrArg Nd.kids e; exact h), (by have h := congrArg Nd.isId e; exact h), (by have h := congrArg Nd.magic e; exact h), (by have h := congrArg Nd.count e; exact h), (by have h := congrArg Nd.attrs e; exact Option.some.inj h)⟩
theorem Kept.refl (h : H) (d : Nat) : Kept h h d := ⟨rfl, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩
theorem Kept.trans {a b c : H} {d : Nat} (k : Kept a b d) (l : Kept b c d) : Kept a c d := ⟨l.1.trans k.1, fun x => (l.2.1 x).trans (k.2.1 x), fun x hx => ⟨(l.2.2 x hx).1.trans (k.2.2 x hx).1, (l.2.2 x hx).2.trans (k.2.2 x hx).2⟩⟩
theorem Kept.symm' {h g : H} {d : Nat} (k : Kept h g d) (x : Nat) : nrm (h.nd x) = nrm (g.nd x) := (k.2.1 x).symm
section kept
variable {h g : H} (k : ∀ x, nrm (g.nd x) = nrm (h.nd x))
include k
theorem kidsW_kept (x : Nat) : kidsW g x = kidsW h x := by
  unfold kidsW; rw [(nrm_f (k x)).2.2.2.2.1]; apply List.filter_congr; intro c _; rw [(nrm_f (k c)).1]
theorem under_kept {r e : Nat} (u : Under h r e) : Under g r e := by
  induction u with
  | refl => exact .refl
  | step p c _ hc ih => exact .step p c ih (by rw [kidsW_kept k]; exact hc)
theorem attrsOf_kept (e : Nat) : attrsOf g e = attrsOf h e := (nrm_f (k e)).2.2.2.2.2.2.2.2
theorem hasId_kept {inf : Infs} {e : Nat} {v : T} (u : HasId inf h e v) : HasId inf g e v := by
  obtain ⟨a, ha, hi, hv⟩ := u
  have f := nrm_f (k a)
  exact ⟨a, by rw [attrsOf_kept k]; exact ha, by unfold IsIdAttr; rw [f.2.1, f.2.2.2.2.2.1]; exact hi, by rw [f.2.2.1]; exact hv⟩
theorem fine_kept {inf : Infs} {e : Nat} (u : Fine inf h e) : Fine inf g e := by
  have c1 : ∀ (q : Nd → Bool), (∀ x, q (g.nd x) = q (h.nd x)) → (((attrsOf g e).map (·.2)).filter fun a => q (g.nd a)) = ((attrsOf h e).map (·.2)).filter fun a => q (h.nd a) := fun q hq => by
    rw [attrsOf_kept k]; apply List.filter_congr; intro c _; rw [hq]
  refine ⟨fun hn => ?_, ?_, fun f hf a ha => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · have q : (g.nd e).attrsNS.getD [] = (h.nd e).attrsNS.getD [] := by have q := congrArg Nd.attrsNS (k e); exact Option.some.inj q
    unfold attrsNSOf; rw [q]; exact u.lazy (by rw [← attrsOf_kept k]; exact hn)
  · rw [c1 (fun n => n.isId) fun x => (nrm_f (k x)).2.2.2.2.2.1, (nrm_f (k e)).2.2.2.2.2.2.1]; exact u.magic
  · rw [attrsOf_kept k] at ha; rw [(nrm_f (k a)).2.2.2.1]; exact u.plain f hf a ha
  · rw [c1 (fun n => f n.name) fun x => by rw [(nrm_f (k x)).2.1]]; exact u.one f hf
  · rw [(nrm_f (k e)).2.2.2.2.2.2.1, attrsOf_kept k]
    rcases u.kind f hf with z | z
    · exact .inl z
    · exact .inr fun a ha => by rw [(nrm_f (k a)).2.1]; exact z a ha
theorem size_kept {l : List Nat} {n : Nat} (u : Size h l n) : Size g l n := by
  induction u with
  | nil => exact .nil
  | cons e r a b _ _ i1 i2 => exact .cons e r a b (by rw [kidsW_kept k]; exact i1) i2
end kept
theorem remember_kept (d : Nat) (v : T) (e : Nat) (h : H) : Kept h (remember d v e h) d :=
  ⟨rfl, fun x => by unfold remember; rw [upd_nd]; split <;> rfl, fun x hx => by unfold remember; rw [upd_nd, if_neg hx]; exact ⟨rfl, rfl⟩⟩
theorem remember_doc (d : Nat) (v : T) (e : Nat) (h : H) : ((remember d v e h).nd d).cache = dput v e (h.nd d).cache ∧ ((remember d v e h).nd d).stack = (h.nd d).stack := by
  unfold remember; rw [upd_nd, if_pos rfl]; exact ⟨rfl, rfl⟩
theorem ensure_kept (e d : Nat) {h : H} (hn : (h.nd e).attrs = none → attrsNSOf h e = []) : Kept h (ensure e h) d ∧ ((ensure e h).nd d).cache = (h.nd d).cache ∧ ((ensure e h).nd d).stack = (h.nd d).stack := by
  have q : ∀ x, ((ensure e h).nd x).cache = (h.nd x).cache ∧ ((ensure e h).nd x).stack = (h.nd x).stack := fun x => by
    rw [ensure_nd]; split
    · next c => rw [c.1]; exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  refine ⟨⟨ensure_top e h, fun x => ?_, fun x _ => q x⟩, q d⟩
  rw [ensure_nd]; split
  · next c =>
    have := hn c.2; unfold attrsNSOf at this
    rw [c.1]; unfold nrm; rw [c.2, this]; rfl
  · rfl

/-- What a pass over the attributes l of e leaves -/
structure Passed (inf : Infs) (h g : H) (d e : Nat) (id : T) (l : List Nat) (res r : Option Nat) : Prop where
  kept : Kept h g d
  stack : (g.nd d).stack = (h.nd d).stack
  have_ : ∀ a ∈ l, IsIdAttr inf h e a → dget (h.nd a).data (g.nd d).cache ≠ none
  more : ∀ v, dget v (h.nd d).cache ≠ none → dget v (g.nd d).cache ≠ none
  only : ∀ v x, dget v (g.nd d).cache = some x → dget v (h.nd d).cache = some x ∨ (x = e ∧ ∃ a ∈ l, IsIdAttr inf h e a ∧ (h.nd a).data = v)
  found : r ≠ none → r = res ∨ (r = some e ∧ ∃ a ∈ l, IsIdAttr inf h e a ∧ (h.nd a).data = id)
  missed : r = none → res = none ∧ ∀ a ∈ l, IsIdAttr inf h e a → (h.nd a).data ≠ id
theorem isIdAttr_kept {inf : Infs} {h g : H} (k : ∀ x, nrm (g.nd x) = nrm (h.nd x)) (e a : Nat) : IsIdAttr inf g e a ↔ IsIdAttr inf h e a := by
  unfold IsIdAttr; rw [(nrm_f (k a)).2.1, (nrm_f (k a)).2.2.2.2.2.1]
/-- One attribute that is an ID, and then the others -/
theorem passed_cons {inf : Infs} {h g : H} {d e a : Nat} {id : T} {r : List Nat} {res o : Option Nat} (hi : IsIdAttr inf h e a)
    (P : Passed inf (remember d (h.nd a).data e h) g d e id r (if (h.nd a).data = id then some e else res) o) : Passed inf h g d e id (a :: r) res o := by
  have k := remember_kept d (h.nd a).data e h
  obtain ⟨c1, c2⟩ := remember_doc d (h.nd a).data e h
  have dt : ∀ x, ((remember d (h.nd a).data e h).nd x).data = (h.nd x).data := fun x => (nrm_f (k.2.1 x)).2.2.1
  have ia := fun x => isIdAttr_kept (inf := inf) k.2.1 e x
  have mo := P.more; rw [c1] at mo
  refine ⟨k.trans P.kept, P.stack.trans c2, fun b hb hib => ?_, fun v hv => mo v (by rw [dget_dput]; split <;> simp_all), fun v x hx => ?_, fun hn => ?_, fun hn => ?_⟩
  · rcases List.mem_cons.1 hb with rfl | hb
    · exact mo _ (by rw [dget_dput, if_pos rfl]; simp)
    · have := P.have_ b hb ((ia b).2 hib); rwa [dt] at this
  · rcases P.only v x hx with q | ⟨q1, b, q2, q3, q4⟩
    · rw [c1, dget_dput] at q; split at q
      · next hv => cases q; exact .inr ⟨rfl, a, .head _, hi, hv⟩
      · exact .inl q
    · exact .inr ⟨q1, b, .tail _ q2, (ia b).1 q3, by rw [dt] at q4; exact q4⟩
  · rcases P.found hn with q | ⟨q1, b, q2, q3, q4⟩
    · split at q
      · next hv => exact .inr ⟨q, a, .head _, hi, hv⟩
      · exact .inl q
    · exact .inr ⟨q1, b, .tail _ q2, (ia b).1 q3, by rw [dt] at q4; exact q4⟩
  · obtain ⟨q1, q2⟩ := P.missed hn
    split at q1
    · cases q1
    · next hv =>
      refine ⟨q1, fun b hb hib => ?_⟩
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hv
      · have := q2 b hb ((ia b).2 hib); rwa [dt] at this
theorem passed_skip {inf : Infs} {h g : H} {d e a : Nat} {id : T} {r : List Nat} {res o : Option Nat} (hi : ¬ IsIdAttr inf h e a) (P : Passed inf h g d e id r res o) : Passed inf h g d e id (a :: r) res o := by
  refine ⟨P.kept, P.stack, fun b hb hib => ?_, P.more, fun v x hx => ?_, fun hn => ?_, fun hn => ⟨(P.missed hn).1, fun b hb hib => ?_⟩⟩
  · rcases List.mem_cons.1 hb with rfl | hb; exact absurd hib hi; exact P.have_ b hb hib
  · rcases P.only v x hx with q | ⟨q1, b, q2, q3⟩; exact .inl q; exact .inr ⟨q1, b, .tail _ q2, q3⟩
  · rcases P.found hn with q | ⟨q1, b, q2, q3⟩; exact .inl q; exact .inr ⟨q1, b, .tail _ q2, q3⟩
  · rcases List.mem_cons.1 hb with rfl | hb; exact absurd hib hi; exact (P.missed hn).2 b hb hib
/-- The loop ends here: nothing in l is an ID any more. -/
theorem passed_end {inf : Infs} (h : H) (d e : Nat) (id : T) (l : List Nat) (res : Option Nat) (hl : ∀ a ∈ l, ¬ IsIdAttr inf h e a) : Passed inf h h d e id l res res :=
  ⟨Kept.refl _ _, rfl, fun a ha hi => absurd hi (hl a ha), fun _ h => h, fun _ _ h => .inl h, fun _ => .inl rfl, fun hn => ⟨hn, fun a ha hi => absurd hi (hl a ha)⟩⟩
theorem bySet_ok (inf : Infs) (d e : Nat) (id : T) (ni : inf e = none) : ∀ (l : List Nat) (res : Option Nat) (h : H), ∃ r g, bySet d e id l res h = (.ok r, g) ∧ Passed inf h g d e id l res r := by
  intro l; induction l with
  | nil => intro res h; exact ⟨res, h, rfl, passed_end h d e id [] res fun _ h => by cases h⟩
  | cons a r ih =>
    intro res h
    unfold bySet
    by_cases hi : (h.nd a).isId = true
    · rw [if_pos hi]
      obtain ⟨o, g, e1, P⟩ := ih (if (h.nd a).data = id then some e else res) (remember d (h.nd a).data e h)
      exact ⟨o, g, e1, passed_cons (.inr hi) P⟩
    · rw [if_neg hi]
      obtain ⟨o, g, e1, P⟩ := ih res h
      exact ⟨o, g, e1, passed_skip (by rintro (⟨f, hf, _⟩ | hh); · rw [ni] at hf; cases hf
                                       · exact hi hh) P⟩
theorem filter_cons_len {l : List Nat} {a : Nat} {p : Nat → Bool} (ha : p a = true) (hl : ((a :: l).filter p).length ≤ 1) : ∀ b ∈ l, p b = false := by
  rw [List.filter_cons, if_pos ha] at hl
  have : l.filter p = [] := List.length_eq_zero_iff.1 (by simpa using hl)
  intro b hb; have := List.filter_eq_nil_iff.1 this b hb; simpa using this
/-- With an info, for the rest l of the attributes: `m` of them are IDs by setIdAttribute. -/
theorem byInfo_ok (inf : Infs) (d e : Nat) (id : T) (f : T → Bool) (hf : inf e = some f) : ∀ (l : List Nat) (res : Option Nat) (h : H),
    (∀ a ∈ l, full (h.nd a).ns = false) → (l.filter fun a => f (h.nd a).name).length ≤ 1 →
    ((h.nd e).magic = 0 ∧ (∀ a ∈ l, (h.nd a).isId = false) ∨ (∀ a ∈ l, f (h.nd a).name = false) ∧ ((h.nd e).magic = 1 → (l.filter fun a => (h.nd a).isId).length ≤ 1)) →
    ∃ r g, byInfo d e id f l res h = (.ok r, g) ∧ Passed inf h g d e id l res r := by
  intro l; induction l with
  | nil => intro res h _ _ _; exact ⟨res, h, rfl, passed_end h d e id [] res fun _ h => by cases h⟩
  | cons a r ih =>
    intro res h hp ho hk
    have k := remember_kept d (h.nd a).data e h
    have fr := fun x => nrm_f (k.2.1 x)
    have mg : ((remember d (h.nd a).data e h).nd e).magic = (h.nd e).magic := (fr e).2.2.2.2.2.2.1
    -- the hypotheses for the rest, here and after the cache was written
    have tl : ∀ {p : Nat → Bool}, ((a :: r).filter p).length ≤ 1 → (r.filter p).length ≤ 1 := fun {p} hh => by
      rw [List.filter_cons] at hh; split at hh
      · rw [List.length_cons] at hh; omega
      · exact hh
    have next : ∀ res', ∃ o g, byInfo d e id f r res' (remember d (h.nd a).data e h) = (.ok o, g) ∧ Passed inf (remember d (h.nd a).data e h) g d e id r res' o := fun res' => by
      refine ih res' _ (fun b hb => by rw [(fr b).2.2.2.1]; exact hp b (.tail _ hb)) ?_ ?_
      · simp only [(fr _).2.1]; exact tl ho
      · rw [mg]; simp only [(fr _).2.1, (fr _).2.2.2.2.2.1]
        rcases hk with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · exact .inl ⟨q1, fun b hb => q2 b (.tail _ hb)⟩
        · exact .inr ⟨fun b hb => q1 b (.tail _ hb), fun h1 => tl (q2 h1)⟩
    -- the loop is left: no other ID is behind
    have stop : (∀ b ∈ r, ¬ IsIdAttr inf h e b) → (h.nd a).data ≠ id → Passed inf (remember d (h.nd a).data e h) (remember d (h.nd a).data e h) d e id r (if (h.nd a).data = id then some e else res) res := fun hr hv => by
      rw [if_neg hv]; exact passed_end _ d e id r res fun b hb hi => hr b hb ((isIdAttr_kept k.2.1 e b).1 hi)
    unfold byInfo
    rw [if_neg (by rw [hp a (.head _)]; simp)]
    by_cases h1 : f (h.nd a).name = true
    · have hi : IsIdAttr inf h e a := .inl ⟨f, hf, h1⟩
      have m0 : (h.nd e).magic = 0 ∧ ∀ b ∈ a :: r, (h.nd b).isId = false := hk.resolve_right fun q => by rw [q.1 a (.head _)] at h1; cases h1
      rw [if_pos h1]; simp only []
      by_cases hv : (h.nd a).data = id
      · rw [if_pos hv]
        obtain ⟨o, g, e1, P⟩ := next (some e)
        exact ⟨o, g, e1, passed_cons hi (by rw [if_pos hv]; exact P)⟩
      · rw [if_neg hv, mg, if_pos m0.1]
        refine ⟨res, _, rfl, passed_cons hi (stop (fun b hb => ?_) hv)⟩
        rintro (⟨f', hf', hh⟩ | hh)
        · rw [hf] at hf'; cases hf'; have := filter_cons_len (p := fun a => f (h.nd a).name) h1 ho b hb; rw [this] at hh; cases hh
        · rw [m0.2 b (.tail _ hb)] at hh; cases hh
    · rw [if_neg h1]
      by_cases h2 : (h.nd a).isId = true
      · have hi : IsIdAttr inf h e a := .inr h2
        have m1 := hk.resolve_left fun q => by rw [q.2 a (.head _)] at h2; cases h2
        rw [if_pos h2]; simp only []
        by_cases hv : (h.nd a).data = id
        · rw [if_pos hv]
          obtain ⟨o, g, e1, P⟩ := next (some e)
          exact ⟨o, g, e1, passed_cons hi (by rw [if_pos hv]; exact P)⟩
        · rw [if_neg hv, mg]
          by_cases hm : (h.nd e).magic = 1
          · rw [if_pos hm]
            refine ⟨res, _, rfl, passed_cons hi (stop (fun b hb => ?_) hv)⟩
            rintro (⟨f', hf', hh⟩ | hh)
            · rw [hf] at hf'; cases hf'; rw [m1.1 b (.tail _ hb)] at hh; cases hh
            · have := filter_cons_len (p := fun a => (h.nd a).isId) h2 (m1.2 hm) b hb; rw [this] at hh; cases hh
          · rw [if_neg hm]
            obtain ⟨o, g, e1, P⟩ := next res
            exact ⟨o, g, e1, passed_cons hi (by rw [if_neg hv]; exact P)⟩
      · rw [if_neg h2]
        obtain ⟨o, g, e1, P⟩ := ih res h (fun b hb => hp b (.tail _ hb)) (tl ho) (by
          rcases hk with ⟨q1, q2⟩ | ⟨q1, q2⟩
          · exact .inl ⟨q1, fun b hb => q2 b (.tail _ hb)⟩
          · exact .inr ⟨fun b hb => q1 b (.tail _ hb), fun h1 => tl (q2 h1)⟩)
        refine ⟨o, g, e1, passed_skip ?_ P⟩
        rintro (⟨f', hf', hh⟩ | hh)
        · rw [hf] at hf'; cases hf'; exact h1 hh
        · exact h2 hh

/-- `Passed` counted from a heap that differs in lazy dicts only -/
theorem Passed.from {inf : Infs} {h h' g : H} {d e : Nat} {id : T} {l : List Nat} {res r : Option Nat} (k : Kept h h' d) (c : (h'.nd d).cache = (h.nd d).cache) (s : (h'.nd d).stack = (h.nd d).stack) (P : Passed inf h' g d e id l res r) : Passed inf h g d e id l res r := by
  have dt : ∀ x, (h'.nd x).data = (h.nd x).data := fun x => (nrm_f (k.2.1 x)).2.2.1
  have ia := fun x => isIdAttr_kept (inf := inf) k.2.1 e x
  refine ⟨k.trans P.kept, P.stack.trans s, fun a ha hi => by rw [← dt]; exact P.have_ a ha ((ia a).2 hi), by rw [← c]; exact P.more, fun v x hx => ?_, fun hn => ?_, fun hn => ⟨(P.missed hn).1, fun a ha hi => by rw [← dt]; exact (P.missed hn).2 a ha ((ia a).2 hi)⟩⟩
  · rw [← c]; rcases P.only v x hx with q | ⟨q1, b, q2, q3, q4⟩
    · exact .inl q
    · exact .inr ⟨q1, b, q2, (ia b).1 q3, by rw [← dt]; exact q4⟩
  · rcases P.found hn with q | ⟨q1, b, q2, q3, q4⟩
    · exact .inl q
    · exact .inr ⟨q1, b, q2, (ia b).1 q3, by rw [← dt]; exact q4⟩
theorem none_of_zero {l : List Nat} {p : Nat → Bool} {z : Int} (h : z = ((l.filter p).length : Int)) (h0 : z = 0) : ∀ a ∈ l, p a = false := fun a ha => by
  have q : (l.filter p).length = 0 := by omega
  have := List.filter_eq_nil_iff.1 (List.length_eq_zero_iff.1 q) a ha; simpa using this
theorem look_ok {inf : Infs} {d e : Nat} {id : T} {h : H} (F : Fine inf h e) : ∃ r g, look inf d e id h = (.ok r, g) ∧ Passed inf h g d e id ((attrsOf h e).map (·.2)) none r := by
  obtain ⟨k0, c0, s0⟩ := ensure_kept e d (h := h) fun hn => F.lazy (by unfold attrsOf; rw [hn]; rfl)
  have F' := fine_kept k0.2.1 F
  have ae : attrsOf (ensure e h) e = attrsOf h e := attrsOf_kept k0.2.1 e
  unfold look
  cases hf : inf e with
  | some f =>
    simp only []
    rw [ae]
    have mm := F'.magic; rw [ae] at mm
    have pl := F'.plain f hf; have oo := F'.one f hf; have kk := F'.kind f hf; rw [ae] at pl oo kk
    obtain ⟨r, g, e1, P⟩ := byInfo_ok inf d e id f hf ((attrsOf h e).map (·.2)) none (ensure e h) pl oo (by
      rcases kk with z | z
      · refine .inl ⟨z, fun a ha => ?_⟩
        exact none_of_zero mm z a ha
      · exact .inr ⟨z, fun h1 => by rw [h1] at mm; omega⟩)
    exact ⟨r, g, e1, P.from k0 c0 s0⟩
  | none =>
    simp only []
    by_cases m : (h.nd e).magic ≠ 0
    · rw [if_pos m, ae]
      obtain ⟨r, g, e1, P⟩ := bySet_ok inf d e id hf ((attrsOf h e).map (·.2)) none (ensure e h)
      exact ⟨r, g, e1, P.from k0 c0 s0⟩
    · rw [if_neg m]
      refine ⟨none, h, rfl, passed_end h d e id _ none fun a ha => ?_⟩
      have this := none_of_zero F.magic (Decidable.not_not.1 m) a ha
      rintro (⟨f', hf', _⟩ | hh)
      · rw [hf] at hf'; cases hf'
      · simp only [this] at hh; cases hh

/-! ### The walk -/
theorem Under.trans {h : H} {r s e : Nat} (a : Under h r s) (b : Under h s e) : Under h r e := by
  induction b with
  | refl => exact a
  | step p c _ hc ih => exact .step p c ih hc
theorem Under.split {h : H} {r e : Nat} (a : Under h r e) : e = r ∨ ∃ c ∈ kidsW h r, Under h c e := by
  induction a with
  | refl => exact .inl rfl
  | step p c _ hc ih =>
    rcases ih with rfl | ⟨b, hb, hu⟩
    · exact .inr ⟨c, hc, .refl⟩
    · exact .inr ⟨b, hb, .step p c hu hc⟩
theorem Size.append {h : H} {l m : List Nat} {a b : Nat} (x : Size h l a) (y : Size h m b) : Size h (l ++ m) (a + b) := by
  induction x with
  | nil => rw [Nat.zero_add]; exact y
  | cons e r p q s t _ i2 =>
    have := Size.cons e (r ++ m) p (q + b) s i2
    have q' : p + q + 1 + b = p + (q + b) + 1 := by omega
    rw [q']; exact this
theorem Size.parts {h : H} : ∀ {l m : List Nat} {n : Nat}, Size h (l ++ m) n → ∃ a b, Size h l a ∧ Size h m b ∧ n = a + b := by
  intro l; induction l with
  | nil => intro m n x; exact ⟨0, n, .nil, x, by omega⟩
  | cons e r ih =>
    intro m n x
    cases x with
    | cons _ _ p q s t => obtain ⟨a, b, h1, h2, h3⟩ := ih t; exact ⟨p + a + 1, b, .cons e r p a s h1, h2, by omega⟩
theorem Size.of_mem {h : H} {l : List Nat} {n : Nat} (x : Size h l n) {e : Nat} (he : e ∈ l) : ∃ k, Size h [e] k := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem he
  obtain ⟨_, b, _, y, _⟩ := x.parts
  cases y with
  | cons _ _ p q u _ => exact ⟨p + 0 + 1, .cons e [] p 0 u .nil⟩
theorem Size.under {h : H} {r e : Nat} {k : Nat} (x : Size h [r] k) (u : Under h r e) : ∃ j, Size h [e] j := by
  induction u with
  | refl => exact ⟨k, x⟩
  | step p c _ hc ih =>
    obtain ⟨j, y⟩ := ih
    cases y with
    | cons _ _ a b s _ => exact s.of_mem hc
theorem size_list {h : H} : ∀ l : List Nat, (∀ s ∈ l, ∃ j, Size h [s] j) → ∃ k, Size h l k := by
  intro l; induction l with
  | nil => intro _; exact ⟨0, .nil⟩
  | cons a r ih =>
    intro H
    obtain ⟨j, x⟩ := H a (.head _); obtain ⟨k, y⟩ := ih fun s hs => H s (.tail _ hs)
    exact ⟨j + k, x.append y⟩
/-- In the middle of a search -/
structure Mid (inf : Infs) (h : H) (d root : Nat) (st : List Nat) : Prop where
  is : (h.nd d).stack = some st
  cache : ∀ v e, dget v (h.nd d).cache = some e → Under h root e ∧ HasId inf h e v
  below : ∀ s ∈ st, Under h root s
  rest : ∀ e v, Under h root e → HasId inf h e v → dget v (h.nd d).cache ≠ none ∨ ∃ s ∈ st, Under h s e
theorem setStack_kept (h : H) (d : Nat) (s : Option (List Nat)) : Kept h (h.upd d fun x => { x with stack := s }) d ∧ ((h.upd d fun x => { x with stack := s }).nd d).stack = s ∧ ((h.upd d fun x => { x with stack := s }).nd d).cache = (h.nd d).cache :=
  ⟨⟨rfl, fun x => by rw [upd_nd]; split <;> rfl, fun x hx => by rw [upd_nd, if_neg hx]; exact ⟨rfl, rfl⟩⟩, by rw [upd_nd, if_pos rfl], by rw [upd_nd, if_pos rfl]⟩
theorem search_ok {inf : Infs} {d root : Nat} {id : T} : ∀ (k n : Nat) (h : H) (st : List Nat), k < n → Size h st k → (∀ e, Under h root e → Fine inf h e) → Mid inf h d root st → dget id (h.nd d).cache = none →
    ∃ r g st', search inf d id n h = (.ok r, g) ∧ Kept h g d ∧ Mid inf g d root st' ∧ (∀ e, r = some e → Under h root e ∧ HasId inf h e id) ∧ (r = none → ∀ e, Under h root e → ¬ HasId inf h e id) := by
  intro k; induction k with
  | zero =>
    intro n h st hn S F M hid
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : st = [] := by cases S with | nil => rfl
    subst this
    refine ⟨none, h, [], ?_, Kept.refl _ _, M, (fun e he => by cases he), fun _ e hu hh => ?_⟩
    · unfold search; rw [M.is]; rfl
    · rcases M.rest e id hu hh with q | ⟨s, hs, _⟩
      · exact q hid
      · cases hs
  | succ k ih =>
    intro n h st hn S F M hid
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rcases List.eq_nil_or_concat st with rfl | ⟨st0, node, rfl⟩
    · cases S
    rw [List.concat_eq_append] at S M
    obtain ⟨a, b, S1, S2, eab⟩ := S.parts
    obtain ⟨c, S3, ec⟩ : ∃ c, Size h (kidsW h node) c ∧ b = c + 1 := by cases S2 with | cons _ _ p q s t => cases t; exact ⟨p, s, by omega⟩
    have un : Under h root node := M.below node (by simp)
    have hs : ((h.nd d).stack.getD []).getLast? = some node := by rw [M.is]; simp
    obtain ⟨k1, t1, c1⟩ := setStack_kept h d (some (st0 ++ kidsW h node))
    have same : (h.upd d fun x => { x with stack := some ((x.stack.getD []).dropLast ++ kidsW h node) }) = h.upd d fun x => { x with stack := some (st0 ++ kidsW h node) } := by
      unfold H.upd; congr 1; funext j; split
      · next q => subst q; simp only [M.is]; simp
      · rfl
    obtain ⟨r, g, e1, P⟩ := look_ok (d := d) (id := id) (fine_kept k1.2.1 (F node un))
    have K : Kept h g d := k1.trans P.kept
    have ao := attrsOf_kept k1.2.1 node
    have ia := fun x => isIdAttr_kept (inf := inf) k1.2.1 node x
    have dt : ∀ x, ((h.upd d fun x => { x with stack := some (st0 ++ kidsW h node) }).nd x).data = (h.nd x).data := fun x => (nrm_f (k1.2.1 x)).2.2.1
    have M' : Mid inf g d root (st0 ++ kidsW h node) := by
      refine ⟨P.stack.trans t1, fun v e he => ?_, fun s hs => ?_, fun e v hu hh => ?_⟩
      · rcases P.only v e he with q | ⟨rfl, x, hx, hi, hv⟩
        · rw [c1] at q; have := M.cache v e q; exact ⟨under_kept K.2.1 this.1, hasId_kept K.2.1 this.2⟩
        · exact ⟨under_kept K.2.1 un, hasId_kept K.2.1 ⟨x, by rw [← ao]; exact hx, (ia x).1 hi, by rw [← dt]; exact hv⟩⟩
      · rcases List.mem_append.1 hs with q | q
        · exact under_kept K.2.1 (M.below s (by simp [q]))
        · exact under_kept K.2.1 (.step node s un q)
      · have hu' := under_kept (h := g) (g := h) (fun x => K.symm' x) hu
        have hh' := hasId_kept (h := g) (g := h) (fun x => K.symm' x) hh
        rcases M.rest e v hu' hh' with q | ⟨s, hs, us⟩
        · exact .inl (P.more v (by rw [c1]; exact q))
        · rcases List.mem_append.1 (by simpa using hs : s ∈ st0 ++ [node]) with q | q
          · exact .inr ⟨s, List.mem_append_left _ q, under_kept K.2.1 us⟩
          · rw [List.mem_singleton.1 q] at us
            rcases us.split with rfl | ⟨w, hw, uw⟩
            · obtain ⟨x, hx, hi, hv⟩ := hh'
              have := P.have_ x (by rw [ao]; exact hx) ((ia x).2 hi)
              rw [dt, hv] at this; exact .inl this
            · exact .inr ⟨w, List.mem_append_right _ hw, under_kept K.2.1 uw⟩
    unfold search
    rw [hs]; simp only []; rw [same, e1, bnd_ok]
    cases r with
    | some r =>
      refine ⟨some r, g, _, rfl, K, M', fun e he => ?_, (fun hh => by cases hh)⟩
      cases he
      rcases P.found (by simp) with q | ⟨q, x, hx, hi, hv⟩
      · cases q
      · cases q; exact ⟨un, x, by rw [← ao]; exact hx, (ia x).1 hi, by rw [← dt]; exact hv⟩
    | none =>
      have nid : dget id (g.nd d).cache = none := by
        cases hc : dget id (g.nd d).cache with
        | none => rfl
        | some y =>
          rcases P.only id y hc with q | ⟨_, x, hx, hi, hv⟩
          · rw [c1, hid] at q; cases q
          · exact absurd hv ((P.missed rfl).2 x hx hi)
      obtain ⟨r, g', st', e2, K2, M2, p1, p2⟩ := ih m g (st0 ++ kidsW h node) (by omega) (size_kept K.2.1 (by have := S1.append S3; have q : a + c = k := by omega
                                                                                                              rw [q] at this; exact this)) (fun e hu => fine_kept K.2.1 (F e (under_kept (fun x => K.symm' x) hu))) M' nid
      refine ⟨r, g', st', e2, K.trans K2, M2, fun e he => ?_, fun hn e hu hh => ?_⟩
      · have := p1 e he; exact ⟨under_kept (fun x => K.symm' x) this.1, hasId_kept (fun x => K.symm' x) this.2⟩
      · exact p2 hn e (under_kept K.2.1 hu) (hasId_kept K.2.1 hh)
theorem byIdLaw_proven : ByIdLaw getById := by
  refine fun has inf d id h => ⟨fun root hr S => ?_, fun hr hc n => ⟨fun hi hs => ?_, fun hh => ?_⟩⟩
  · cases hc : dget id (h.nd d).cache with
    | some e => refine ⟨0, fun n _ => ⟨some e, h, by unfold getById; rw [hc], fun e' he => ?_, (fun q => by cases q), Kept.refl _ _, S⟩⟩; cases he; exact S.cache id e hc
    | none =>
      by_cases hi : has = true ∨ (h.nd d).count ≠ 0
      · -- the search, from a stack
        have go : ∀ h1 st, Kept h h1 d → Mid inf h1 d root st → dget id (h1.nd d).cache = none → ∃ n0, ∀ n, n0 ≤ n → ∃ r g, search inf d id n h1 = (.ok r, g) ∧ (∀ e, r = some e → Under h root e ∧ HasId inf h e id) ∧
            (r = none → ∀ e, Under h root e → ¬ HasId inf h e id) ∧ Kept h g d ∧ State has inf g d root := fun h1 st K M hn => by
          obtain ⟨k0, S0⟩ := S.finite
          obtain ⟨k, S1⟩ := size_list (h := h1) st fun s hs => (size_kept K.2.1 S0).under (M.below s hs)
          refine ⟨k + 1, fun n hk => ?_⟩
          obtain ⟨r, g, st', e, K', M', p1, p2⟩ := search_ok k n h1 st (by omega) S1 (fun e hu => fine_kept K.2.1 (S.fine e (under_kept (fun x => K.symm' x) hu))) M hn
          have KK := K.trans K'
          refine ⟨r, g, e, fun e he => ?_, fun q e hu hh => p2 q e (under_kept K.2.1 hu) (hasId_kept K.2.1 hh), KK, ⟨M'.cache, .inr ⟨st', M'.is, M'.below, M'.rest⟩, fun h1 h2 e v hu hh => ?_, fun e hu => fine_kept KK.2.1 (S.fine e (under_kept (fun x => KK.symm' x) hu)), k0, size_kept KK.2.1 S0⟩⟩
          · have := p1 e he; exact ⟨under_kept (fun x => K.symm' x) this.1, hasId_kept (fun x => K.symm' x) this.2⟩
          · exact S.idle h1 (by rw [← (nrm_f (KK.2.1 d)).2.2.2.2.2.2.2.1]; exact h2) e v (under_kept (fun x => KK.symm' x) hu) (hasId_kept (fun x => KK.symm' x) hh)
        rcases S.stack with ⟨s1, s2⟩ | ⟨st, s1, s2, s3⟩
        · obtain ⟨k1, t1, c1⟩ := setStack_kept h d (some [root])
          have q := go _ [root] k1 ⟨t1, fun v e he => ?_, fun s hs => by rw [List.mem_singleton.1 hs]; exact .refl, fun e v hu _ => .inr ⟨root, .head _, hu⟩⟩ (by rw [c1]; exact hc)
          · obtain ⟨n0, q⟩ := q
            refine ⟨n0, fun n hn => ?_⟩
            obtain ⟨r, g, e, p⟩ := q n hn
            exact ⟨r, g, by unfold getById; rw [hc]; simp only []; rw [if_neg (by simp only [Decidable.not_not]; exact hi), s1]; simp only [hr]; exact e, p⟩
          · rw [c1, s2] at he; cases he
        · have M : Mid inf h d root st := ⟨s1, S.cache, s2, s3⟩
          cases st with
          | nil =>
            refine ⟨0, fun n _ => ⟨none, h, by unfold getById; rw [hc]; simp only []; rw [if_neg (by simp only [Decidable.not_not]; exact hi), s1], (fun e he => by cases he), fun _ e hu hh => ?_, Kept.refl _ _, S⟩⟩
            rcases s3 e id hu hh with q | ⟨s, hs, _⟩
            · exact q hc
            · cases hs
          | cons a r =>
            obtain ⟨n0, q⟩ := go h (a :: r) (Kept.refl _ _) M hc
            refine ⟨n0, fun n hn => ?_⟩
            obtain ⟨r, g, e, p⟩ := q n hn
            exact ⟨r, g, by unfold getById; rw [hc]; simp only []; rw [if_neg (by simp only [Decidable.not_not]; exact hi), s1]; exact e, p⟩
      · have hi' : has = false ∧ (h.nd d).count = 0 := by simpa using hi
        exact ⟨0, fun n _ => ⟨none, h, by unfold getById; rw [hc]; simp only []; rw [if_pos hi], (fun e he => by cases he), fun _ e hu => S.idle hi'.1 hi'.2 e id hu, Kept.refl _ _, S⟩⟩
  · unfold getById; rw [hc]; simp only [dget]; rw [if_neg (by simp only [Decidable.not_not]; exact hi), hs]; simp only [hr]; rfl
  · unfold getById; rw [hc]; simp only [dget]
    by_cases hi : has = true ∨ (h.nd d).count ≠ 0
    · rw [if_neg (by simp only [Decidable.not_not]; exact hi)]
      rcases hh with q | q
      · rw [q]
      · simp [q.1, q.2] at hi
    · rw [if_pos hi]
end PyLean.TextLibs.Dom.Mend
