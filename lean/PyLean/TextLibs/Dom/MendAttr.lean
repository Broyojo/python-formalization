import PyLean.TextLibs.Dom.Ids
import PyLean.TextLibs.Dom.Refute

/-! Attributes: what goes into the two dicts and out of them, for every case (Lib/xml/dom/minidom.py), each law with wrong functions that it excludes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom

/-! ### `d[k] = v` -/
/-- The dict d' is d after `d[k] = v`: a key that is there keeps its place, a new one comes to the end. -/
def Put {κ : Type} (k : κ) (v : Nat) (d d' : List (κ × Nat)) : Prop :=
  (k ∉ d.map (·.1) → d' = d ++ [(k, v)]) ∧ ∀ a w b, d = a ++ (k, w) :: b → k ∉ a.map (·.1) → d' = a ++ (k, v) :: b
theorem dput_put {κ : Type} [DecidableEq κ] (k : κ) (v : Nat) (d : List (κ × Nat)) : Put k v d (dput k v d) := by
  induction d with
  | nil => exact ⟨fun _ => rfl, fun a w b h => by cases a <;> cases h⟩
  | cons x r ih =>
    obtain ⟨n, w⟩ := x
    refine ⟨fun h => ?_, fun a w' b h hk => ?_⟩
    · simp only [List.map_cons, List.mem_cons, not_or] at h
      unfold dput; rw [if_neg (Ne.symm h.1), ih.1 h.2]; rfl
    · cases a with
      | nil => cases h; unfold dput; rw [if_pos rfl]; rfl
      | cons y a =>
        cases h
        simp only [List.map_cons, List.mem_cons, not_or] at hk
        unfold dput; rw [if_neg (Ne.symm hk.1), ih.2 a w' b rfl hk.2]; rfl

/-! ### `_set_attribute_node` (:954-963) and `NamedNodeMap.setNamedItem`, `setNamedItemNS` (:622-636) -/
/-- What storing the attribute a in the element e does: `_attrs[a.name] = a`, `_attrsNS[(a.namespaceURI, a.localName)] = a`, `a.ownerElement = e`; the id cache of e's document is empty and the search for ids begins anew; nothing else changes. -/
structure Stored (h h' : H) (e a : Nat) : Prop where
  dicts : ∃ d m, Put (h.nd a).name a (attrsOf h e) d ∧ Put (keyOf h a) a (attrsNSOf h e) m ∧ But { h.nd e with attrs := some d, attrsNS := some m } (h'.nd e)
  owner : But { h.nd a with owner := some e } (h'.nd a)
  cache : Emptied h' e
  other : ∀ x, x ≠ e → x ≠ a → But (h.nd x) (h'.nd x)
  count : ∀ x, (h'.nd x).count = (h.nd x).count
  top : h'.top = h.top
/-- e is an Element, a an Attr, and `_attrsNS` is not made without `_attrs`. -/
def Ready (h : H) (e a : Nat) : Prop := (h.nd e).ty = 1 ∧ (h.nd a).ty = 2 ∧ ((h.nd e).attrs = none → attrsNSOf h e = [])
def PutAttrLaw (f : Nat → Nat → H → H) : Prop := ∀ (h : H) (e a : Nat), Ready h e a → Stored h (f e a h) e a
theorem docOf_but {h g : H} {x : Nat} (b : But (h.nd x) (g.nd x)) : docOf g x = docOf h x := by unfold docOf; rw [b]
theorem ensure_clear (e : Nat) (h : H) : ensure e (clearId e h) = clearId e (ensure e h) := by
  have t1 : ((ensure e h).nd e).ty = (h.nd e).ty ∧ ((ensure e h).nd e).doc = (h.nd e).doc := by rw [ensure_nd]; split <;> exact ⟨rfl, rfl⟩
  have d1 : docOf (ensure e h) e = docOf h e := by unfold docOf; rw [t1.1, t1.2]
  have a1 : ((clearId e h).nd e).attrs = (h.nd e).attrs := by rw [(clearId_but e h e).1]
  have q : ∀ x, (ensure e (clearId e h)).nd x = (clearId e (ensure e h)).nd x := fun x => by
    rw [ensure_nd, a1, (docLaw_proven h e).2.2.2 e, (docLaw_proven h e).2.2.2 x, (docLaw_proven (ensure e h) e).2.2.2 x, ensure_nd, d1]
    by_cases c1 : x = e ∧ (h.nd e).attrs = none
    · rw [if_pos c1, if_pos c1, c1.1]; split <;> rfl
    · rw [if_neg c1, if_neg c1]
  have t : (ensure e (clearId e h)).top = (clearId e (ensure e h)).top := by rw [ensure_top, clearId_top, clearId_top, ensure_top]
  generalize ensure e (clearId e h) = g at q t; generalize clearId e (ensure e h) = g' at q t
  cases g; cases g'; simp only [H.mk.injEq]; exact ⟨funext q, t⟩
theorem ensure_id {e : Nat} {h : H} (n : (h.nd e).attrs ≠ none) : ensure e h = h := by unfold ensure; rw [if_neg n]
theorem ensure_twice (e : Nat) (h : H) : ensure e (ensure e h) = ensure e h := by
  have : ((ensure e h).nd e).attrs ≠ none := by rw [ensure_nd]; split; · simp
                                                · next c => exact fun h0 => c ⟨rfl, h0⟩
  exact ensure_id this
/-- The id parts of a Document: no other method step writes to them. -/
theorem putAttr_cache (e a : Nat) (h : H) (x : Nat) : ((putAttr e a h).nd x).cache = ((clearId e h).nd x).cache ∧ ((putAttr e a h).nd x).stack = ((clearId e h).nd x).stack ∧ ((putAttr e a h).nd x).count = ((clearId e h).nd x).count := by
  have E : ((ensure e (clearId e h)).nd x).cache = ((clearId e h).nd x).cache ∧ ((ensure e (clearId e h)).nd x).stack = ((clearId e h).nd x).stack ∧ ((ensure e (clearId e h)).nd x).count = ((clearId e h).nd x).count := by
    rw [ensure_nd]; split
    · next c => rw [c.1]; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  unfold putAttr
  simp only [sAttrs, sAttrsNS, upd_nd]
  by_cases x1 : x = e <;> by_cases x2 : x = a <;> simp only [x1, x2, if_true, if_false] <;> (try subst x1) <;> (try subst x2) <;> simp_all
theorem keyOf_ne (e a : Nat) (h : H) (v : Option (List (T × Nat))) (ae : a ≠ e) : keyOf (sAttrs e v h) a = keyOf h a := by
  unfold keyOf localName sAttrs; simp only [upd_nd, if_neg ae]
theorem putAttrLaw_proven : PutAttrLaw putAttr := by
  intro h e a ⟨te, ta, hd⟩
  have ae : a ≠ e := by rintro rfl; rw [te] at ta; cases ta
  have q1 : putAttr e a (ensure e h) = putAttr e a h := by unfold putAttr; rw [ensure_clear, ← ensure_clear e (ensure e h), ← ensure_clear, ensure_twice]
  have n0 : ((ensure e h).nd e).attrs ≠ none := by rw [ensure_nd]; split; · simp
                                                   · next c => exact fun h0 => c ⟨rfl, h0⟩
  obtain ⟨p1, p2, p3⟩ := putAttr_nd e a (ensure e h) n0 ae
  have o : ∀ x, x ≠ e → (ensure e h).nd x = h.nd x := fun x hx => by rw [ensure_nd, if_neg (by simp [hx])]
  have a1 : attrsOf (ensure e h) e = attrsOf h e := by
    unfold attrsOf; rw [ensure_nd]; split
    · next c => rw [c.2]; rfl
    · rfl
  have a2 : attrsNSOf (ensure e h) e = attrsNSOf h e := by
    unfold attrsNSOf; rw [ensure_nd]; split
    · next c => have := hd c.2; unfold attrsNSOf at this; rw [this]; rfl
    · rfl
  have k : keyOf (ensure e h) a = keyOf h a := by unfold keyOf localName; rw [o a ae]
  have ee : ∀ v w, ({ (ensure e h).nd e with attrs := some v, attrsNS := some w } : Nd) = { h.nd e with attrs := some v, attrsNS := some w } := fun v w => by rw [ensure_nd]; split <;> rfl
  rw [a1, a2, k, o a ae, ee] at p3
  rw [o a ae] at p2
  rw [q1] at p1 p2 p3
  refine ⟨⟨_, _, dput_put _ _ _, dput_put _ _ _, p3⟩, p2, fun d hd => ?_, fun x x1 x2 => by have := p1 x x1 x2; rwa [o x x1] at this, fun x => by rw [(putAttr_cache e a h x).2.2]; exact (clearId_but e h x).2, ?_⟩
  · have := emptied_clear h e d (by unfold docOf at hd ⊢; rw [p3] at hd; rw [(clearId_but e h e).1]; exact hd)
    rw [(putAttr_cache e a h d).1, (putAttr_cache e a h d).2.1]; exact this
  · unfold putAttr; simp only [sAttrs, sAttrsNS, upd_top, ensure_top, clearId_top]

/-- `setNamedItemNS` (:635-636) -/
def setNamedItemNS (e a : Nat) (h : H) : R (Option Nat) := setNamedItem e a h
/-- What is no Attr is refused. An Attr whose name no attribute of e has is stored, and the result is None, also when another attribute has its pair (which then loses its place in `_attrsNS`). If one has its name, that one is unlinked first, and it is the result; what its unlink raises comes out. The pair alone never decides which one goes. -/
def SetItemLaw (f : Nat → Nat → H → R (Option Nat)) : Prop := ∀ (h : H) (e a : Nat),
  ((h.nd a).ty ≠ 2 → f e a h = (.error ⟨"HierarchyRequestErr", [.s (rep h a ++ cs " cannot be child of <xml.dom.minidom.NamedNodeMap object at @?>")]⟩, h)) ∧
  ((h.nd e).ty = 1 → (h.nd a).ty = 2 →
    ((h.nd a).name ∉ (attrsOf h e).map (·.1) → ∃ h', f e a h = (.ok none, h') ∧ Stored h h' e a) ∧
    ∀ o, dget (h.nd a).name (attrsOf h e) = some o →
      (∀ x g, attrUnlink o h = (.error x, g) → f e a h = (.error x, g)) ∧
      ∀ g, attrUnlink o h = (.ok (), g) → (g.nd e).ty = 1 → (g.nd a).ty = 2 → ∃ h', f e a h = (.ok (some o), h') ∧ Stored g h' e a)
theorem store_ok (e a : Nat) (h : H) (te : (h.nd e).ty = 1) (ta : (h.nd a).ty = 2) :
    Stored h (clearId e (let h1 := sAttrs e (some (dput (h.nd a).name a (attrsOf h e))) h; let h2 := sAttrsNS e (some (dput (keyOf h1 a) a (attrsNSOf h1 e))) h1; h2.upd a fun x => { x with owner := some e })) e a := by
  have ae : a ≠ e := by rintro rfl; rw [te] at ta; cases ta
  have ea := Ne.symm ae
  have o2 : ∀ v, attrsNSOf (sAttrs e v h) e = attrsNSOf h e := fun v => by unfold attrsNSOf; simp only [sAttrs, upd_nd, if_true]
  simp only [keyOf_ne e a h _ ae, o2]
  generalize hg : (sAttrsNS e (some (dput (keyOf h a) a (attrsNSOf h e))) (sAttrs e (some (dput (h.nd a).name a (attrsOf h e))) h)).upd a (fun x => { x with owner := some e }) = g
  have b := clearId_but e g
  have g1 : g.nd e = { h.nd e with attrs := some (dput (h.nd a).name a (attrsOf h e)), attrsNS := some (dput (keyOf h a) a (attrsNSOf h e)) } := by
    rw [← hg]; simp only [sAttrs, sAttrsNS, upd_nd, if_neg ea, if_true]
  have g2 : g.nd a = { h.nd a with owner := some e } := by rw [← hg]; simp only [sAttrs, sAttrsNS, upd_nd, if_neg ae, if_true]
  have g3 : ∀ x, x ≠ e → x ≠ a → g.nd x = h.nd x := fun x x1 x2 => by rw [← hg]; simp only [sAttrs, sAttrsNS, upd_nd, if_neg x1, if_neg x2]
  refine ⟨⟨_, _, dput_put _ _ _, dput_put _ _ _, by rw [← g1]; exact (b e).1⟩, by rw [← g2]; exact (b a).1, emptied_clear g e, fun x x1 x2 => by rw [← g3 x x1 x2]; exact (b x).1, fun x => ?_, by rw [clearId_top, ← hg]; rfl⟩
  rw [(b x).2]
  by_cases x1 : x = e
  · rw [x1, g1]
  · by_cases x2 : x = a
    · rw [x2, g2]
    · rw [g3 x x1 x2]
theorem dget_none_iff {κ : Type} [DecidableEq κ] (k : κ) (l : List (κ × Nat)) : dget k l = none ↔ k ∉ l.map (·.1) := by
  induction l with
  | nil => simp [dget]
  | cons x r ih => obtain ⟨n, w⟩ := x; unfold dget; by_cases e : n = k
                   · simp [e]
                   · rw [if_neg e, ih]; simp [Ne.symm e]
theorem setItemLaw_proven : SetItemLaw setNamedItem ∧ SetItemLaw setNamedItemNS := by
  have : SetItemLaw setNamedItem := by
    intro h e a
    refine ⟨fun t => by unfold setNamedItem; rw [if_pos t], fun te ta => ⟨fun hn => ?_, fun o ho => ⟨fun x g hx => ?_, fun g hg te' ta' => ?_⟩⟩⟩
    · refine ⟨_, ?_, store_ok e a h te ta⟩
      unfold setNamedItem; rw [if_neg (by simp [ta])]; simp only [(dget_none_iff _ _).2 hn, bnd_ok]
    · unfold setNamedItem; rw [if_neg (by simp [ta])]; simp only [ho, hx, bnd_err]
    · refine ⟨_, ?_, store_ok e a g te' ta'⟩
      unfold setNamedItem; rw [if_neg (by simp [ta])]; simp only [ho, hg, bnd_ok]
  exact ⟨this, this⟩

/-! ### Wrong functions for these two -/
theorem fst_of {α : Type} {x : R α} {r : Except E α} {g : H} (e : x = (r, g)) : x.1 = r := by rw [e]
theorem snd_of {α : Type} {x : R α} {r : Except E α} {g : H} (e : x = (r, g)) : x.2 = g := by rw [e]
/-- The document 3 with the element 0, which has one attribute k; the id cache holds x, and a search has begun. The attributes 4 (name k), 5 (name p:k, no namespace) and 6 (name z) are in no element. -/
def shop : H := heap [{ ty := 1, name := cs "r", doc := some 3, parent := some 3, attrs := some [(cs "k", 1)], attrsNS := some [((none, some (cs "k")), 1)] }, { ty := 2, name := cs "k", data := cs "1", kids := [2], owner := some 0, doc := some 3 },
  { ty := 3, name := cs "#text", data := cs "1" }, { ty := 9, name := cs "#document", kids := [0], cache := [(cs "x", 0)], stack := some [], count := 1 }, { ty := 2, name := cs "k", doc := some 3 }, { ty := 2, name := cs "p:k", doc := some 3 }, { ty := 2, name := cs "z", doc := some 3 }]
theorem shop_has : Has shop 0 [1] := by
  refine ⟨rfl, .inl ⟨rfl, rfl⟩, by simp, by simp, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_, fun n d hd => ?_⟩
  · cases List.mem_singleton.1 ha; rfl
  · cases List.mem_singleton.1 ha; refine ⟨rfl, fun t ht => ?_⟩
    have : t = 2 := List.mem_singleton.1 ht
    subst this; rfl
  · cases List.mem_singleton.1 ha; intro h; cases h
  · match n, hd with
    | 0, h => cases h; rfl
    | 1, h => cases h; rfl
    | 2, h => cases h
    | 3, h => cases h
    | 4, h => cases h; rfl
    | 5, h => cases h; rfl
    | 6, h => cases h; rfl
    | n + 7, h => cases h
/-- without `_clear_id_cache(element)` -/
def putNoClear (e a : Nat) (h : H) : H :=
  let h := ensure e h
  let h := sAttrs e (some (dput (h.nd a).name a (attrsOf h e))) h
  let h := sAttrsNS e (some (dput (keyOf h a) a (attrsNSOf h e))) h
  h.upd a fun x => { x with owner := some e }
theorem putAttr_wrong1 : ¬ PutAttrLaw putNoClear := fun H => absurd ((H shop 0 6 ⟨rfl, rfl, by decide⟩).cache 3 (by decide)).1 (by decide)
/-- the cache cleared, but the stack of the search left -/
theorem putAttr_wrong2 : ¬ PutAttrLaw fun e a h => (putNoClear e a h).upd ((docOf h e).getD 0) fun x => { x with cache := [] } := fun H => absurd ((H shop 0 6 ⟨rfl, rfl, by decide⟩).cache 3 (by decide)).2 (by decide)
/-- `_attrsNS` forgotten -/
theorem putAttr_wrong3 : ¬ PutAttrLaw fun e a h => (sAttrsNS e (h.nd e).attrsNS (putAttr e a h)) := fun H => by
  obtain ⟨d, m, _, p, q⟩ := (H shop 0 6 ⟨rfl, rfl, by decide⟩).dicts
  rw [p.1 (by decide)] at q
  have t : ((sAttrsNS 0 (shop.nd 0).attrsNS (putAttr 0 6 shop)).nd 0).attrsNS = some (attrsNSOf shop 0 ++ [(keyOf shop 6, 6)]) := congrArg Nd.attrsNS q
  revert t; decide
/-- ownerElement forgotten -/
theorem putAttr_wrong4 : ¬ PutAttrLaw fun e a h => (putAttr e a h).upd a fun x => { x with owner := (h.nd a).owner } := fun H =>
  absurd (congrArg Nd.owner (H shop 0 6 ⟨rfl, rfl, by decide⟩).owner) (by decide)
/-- the one with the same pair is replaced, not the one with the same name -/
def setByPair (e a : Nat) (h : H) : R (Option Nat) :=
  if (h.nd a).ty ≠ 2 then setNamedItem e a h else
  let old := dget (keyOf h a) (attrsNSOf h e)
  bnd (match old with | some o => attrUnlink o h | none => (.ok (), h)) fun _ h => bnd (setNamedItem e a h) fun _ h => (.ok old, h)
theorem setItem_wrong1 : ¬ SetItemLaw setByPair := fun H => by
  obtain ⟨h', e, _⟩ := ((H shop 0 5).2 rfl rfl).1 (by decide)
  have := congrArg Except.toOption (fst_of e); revert this; decide
/-- the result is None -/
theorem setItem_wrong2 : ¬ SetItemLaw fun e a h => bnd (setNamedItem e a h) fun _ h => (.ok none, h) := fun H => by
  obtain ⟨h', e, _⟩ := (((H shop 0 4).2 rfl rfl).2 1 (by decide)).2 _ rfl (by decide) (by decide)
  have := congrArg Except.toOption (fst_of e); revert this; decide
/-- what is no Attr is let in -/
theorem setItem_wrong3 : ¬ SetItemLaw fun e a h => if (h.nd a).ty ≠ 2 then (.ok none, putAttr e a h) else setNamedItem e a h := fun H => by
  have := congrArg (fun r => r.1.toOption) ((H shop 0 2).1 (by decide)); revert this; decide
/-- the old one is replaced without its unlink -/
theorem setItem_wrong4 : ¬ SetItemLaw fun e a h => if (h.nd a).ty ≠ 2 then setNamedItem e a h else (.ok (dget (h.nd a).name (attrsOf h e)), putAttr e a h) := fun H => by
  obtain ⟨h', e, s⟩ := (((H shop 0 4).2 rfl rfl).2 1 (by decide)).2 _ rfl (by decide) (by decide)
  have := snd_of e; subst this
  have q := congrArg Nd.kids (s.other 1 (by decide) (by decide)); revert q; decide

/-! ### `setAttributeNS` (:773-788) on an attribute with the same pair and another prefix -/
/-- The namespace and the prefix that `Attr._set_prefix` (:417-423) refuses -/
def BadPrefix (ns p : Option T) : Prop := p = some (cs "xmlns") ∧ ns ≠ none ∧ ns ≠ some [] ∧ ns ≠ some (cs "http://www.w3.org/2000/xmlns/")
instance (ns p : Option T) : Decidable (BadPrefix ns p) := by unfold BadPrefix; infer_instance
/-- The attribute a of e has the pair (ns, local name of q), and its prefix is another than that of q. The node a stays in its place in both dicts, under the name that it had before: only the node gets the name q, the prefix of q and the value v, and its first Text the value; e keeps everything, so that `getAttributeNode` finds a under the old name; the cache is empty. With the prefix 'xmlns' for another namespace than that of XML namespaces NamespaceErr is raised, after the value has been set. An attribute without a Text gets the value and then IndexError is raised, if the value is new. -/
def OtherPrefixLaw (f : Nat → Option T → T → T → H → R Unit) : Prop := ∀ (h : H) (e : Nat) (l : List Nat) (a : Nat) (ns : Option T) (q v : T), Has h e l → a ∈ l →
  keyOf h a = (ns, some (nssplit q).2) → (h.nd a).pre ≠ (nssplit q).1 →
  ((h.nd a).kids = [] → (h.nd a).data ≠ v → f e ns q v h = (.error (err "IndexError" "list index out of range"), h.sData a v)) ∧
  ((h.nd a).kids ≠ [] ∨ (h.nd a).data = v → ∃ h', f e ns q v h = (if BadPrefix ns (nssplit q).1 then .error (err "NamespaceErr" "illegal use of 'xmlns' prefix for the wrong namespace") else .ok (), h') ∧ h'.top = h.top ∧
    But (if BadPrefix ns (nssplit q).1 then { h.nd a with data := v } else { h.nd a with name := q, pre := (nssplit q).1, data := v }) (h'.nd a) ∧
    (∀ x, x ≠ a → But (if (h.nd a).kids.head? = some x ∧ (h.nd a).data ≠ v then { h.nd x with data := v } else h.nd x) (h'.nd x)) ∧
    (¬ (BadPrefix ns (nssplit q).1 ∧ (h.nd a).data = v) → Emptied h' e) ∧
    getAttributeNode e (h.nd a).name h' = some a ∧ getAttributeNodeNS e (ns, some (nssplit q).2) h' = some a)
theorem named_but {h h' : H} {a : Nat} {y : Nd} (n : Named h h' a y) (x : Nat) : But (if x = a then y else h.nd x) (h'.nd x) := by
  rw [n.2 x]; simp only []; generalize (if x = a then y else h.nd x) = z; split <;> rfl
theorem named_empty {h h' : H} {a e : Nat} {y : Nd} (n : Named h h' a y) (o : (h.nd a).owner = some e) (d : docOf h' e = docOf h e) : Emptied h' e := by
  intro z hz; rw [d] at hz; rw [n.2 z]; simp only []; rw [if_pos ⟨e, o, hz⟩]; exact ⟨rfl, rfl⟩
theorem otherPrefixLaw_proven : OtherPrefixLaw setAttributeNS := by
  intro h e l a ns q v w ha hk hp
  have g2 : getAttributeNodeNS e (ns, some (nssplit q).2) h = some a := by rw [(get_node w).2, ← hk]; exact dget_mem (keyOf h) w.keys ha
  have g1 : getAttributeNode e (h.nd a).name h = some a := by rw [(get_node w).1]; exact dget_mem (fun a => (h.nd a).name) w.names ha
  have ow := w.own a ha
  have ta := (w.attr a ha).1
  have ae : a ≠ e := by rintro rfl; rw [w.ty] at ta; cases ta
  have hns : (h.nd a).ns = ns := congrArg Prod.fst hk
  have hloc : localName h a = some (nssplit q).2 := congrArg Prod.snd hk
  -- the first `if`
  have first : ((h.nd a).kids ≠ [] ∨ (h.nd a).data = v) → ∃ h1, (if v ≠ (h.nd a).data then bnd (setValue a v h) fun _ h => (.ok (), clearIf (h.nd a).isId e h) else (.ok (), h)) = ((.ok (), h1) : R Unit) ∧ h1.top = h.top ∧
      But { h.nd a with data := v } (h1.nd a) ∧ (∀ x, x ≠ a → But (if (h.nd a).kids.head? = some x ∧ (h.nd a).data ≠ v then { h.nd x with data := v } else h.nd x) (h1.nd x)) ∧ ((h.nd a).data ≠ v → Emptied h1 e) := fun hc => by
    by_cases hv : v = (h.nd a).data
    · refine ⟨h, by rw [if_neg (by simp [hv])], rfl, by rw [hv]; rfl, fun x _ => by rw [if_neg (by simp [hv])]; rfl, fun hh => absurd hv.symm hh⟩
    · rw [if_pos hv]
      have hk0 : (h.nd a).kids ≠ [] := hc.resolve_right (Ne.symm hv)
      cases hks : (h.nd a).kids with
      | nil => exact absurd hks hk0
      | cons t r =>
        have tt := (w.attr a ha).2 t (by rw [hks]; exact .head _)
        have tna : t ≠ a := by rintro rfl; rw [ta] at tt; cases tt
        obtain ⟨h1, e1, t1, em, all⟩ := (setValueLaw_proven h a v).2 t r hks tna
        have b1 : But { h.nd a with data := v } (h1.nd a) := by have := (all a).2.1; simpa using this
        have b2 : ∀ x, x ≠ a → But (if (h.nd a).kids.head? = some x ∧ (h.nd a).data ≠ v then { h.nd x with data := v } else h.nd x) (h1.nd x) := fun x hx => by
          have := (all x).2.1
          by_cases x2 : x = t
          · subst x2; rw [if_pos ⟨by rw [hks]; rfl, Ne.symm hv⟩]; simpa using this
          · rw [if_neg (by rw [hks]; simp [Ne.symm x2])]; simpa [hx, x2] using this
        have E := em e ow
        have de : docOf (clearIf (h1.nd a).isId e h1) e = docOf h1 e := by
          unfold clearIf; split
          · exact docOf_but (clearId_but e h1 e).1
          · rfl
        have C : ∀ x, But (h1.nd x) ((clearIf (h1.nd a).isId e h1).nd x) := fun x => by
          unfold clearIf; split
          · exact (clearId_but e h1 x).1
          · rfl
        rw [← hks]
        refine ⟨clearIf (h1.nd a).isId e h1, by rw [e1]; rfl, ?_, ?_, fun x hx => ?_, fun _ => ?_⟩
        · unfold clearIf; split
          · rw [clearId_top]; exact t1
          · exact t1
        · exact b1.trans (C a)
        · exact (b2 x hx).trans (C x)
        · unfold clearIf; split
          · exact emptied_clear h1 e
          · exact E
  constructor
  · intro k0 hv
    unfold setAttributeNS; simp only [g2, if_pos (Ne.symm hv), (setValueLaw_proven h a v).1 k0, bnd_err]
  · intro hc
    obtain ⟨h1, e1, t1, b1, b2, em⟩ := first hc
    have E : setAttributeNS e ns q v h = bnd (setPrefix a (nssplit q).1 h1) fun _ h => (.ok (), setName a q h) := by
      unfold setAttributeNS; simp only [g2, e1, bnd_ok]
      rw [if_pos (by rw [b1]; exact hp)]
    have ty1 : (h1.nd a).ty = 2 := by rw [b1]; exact ta
    have ow1 : (h1.nd a).owner = some e := by rw [b1]; exact ow
    have ns1 : (h1.nd a).ns = ns := by rw [b1]; exact hns
    have loc1 : localName h1 a = some (nssplit q).2 := by rw [← hloc]; unfold localName; rw [b1]
    have o1 : ∀ x, (h1.nd a).owner = some x → x ≠ a := fun x hx => by rw [ow1] at hx; cases hx; exact Ne.symm ae
    -- e is as it was, and so are its dicts
    have be : ∀ g : H, But (h.nd e) (g.nd e) → getAttributeNode e (h.nd a).name g = some a ∧ getAttributeNodeNS e (ns, some (nssplit q).2) g = some a := fun g b => by
      constructor
      · rw [← g1]; unfold getAttributeNode; rw [b]
      · rw [← g2]; unfold getAttributeNodeNS; rw [b]
    have et : ¬ ((h.nd a).kids.head? = some e ∧ (h.nd a).data ≠ v) := fun hh => by
      have := (w.attr a ha).2 e (List.mem_of_mem_head? hh.1); rw [w.ty] at this; cases this
    have be1 : But (h.nd e) (h1.nd e) := by have := b2 e (Ne.symm ae); rwa [if_neg et] at this
    obtain ⟨p1, p2⟩ := (nameLaw_proven h1 a ty1 o1).2 (nssplit q).1
    by_cases bad : BadPrefix ns (nssplit q).1
    · rw [E, p1 (by rw [ns1]; exact bad), if_pos bad, if_pos bad]
      exact ⟨h1, rfl, t1, b1, b2, fun hh => em fun hd => hh ⟨bad, hd⟩, be h1 be1⟩
    · obtain ⟨h2, e2, n2⟩ := p2 (by rw [ns1]; exact bad) _ loc1
      rw [E, e2, if_neg bad, if_neg bad, bnd_ok]
      have b2a := named_but n2 a; rw [if_pos rfl] at b2a
      have ow2 : (h2.nd a).owner = some e := by rw [b2a]; exact ow1
      have ty2 : (h2.nd a).ty = 2 := by rw [b2a]; exact ty1
      have n3 := (nameLaw_proven h2 a ty2 (fun x hx => by rw [ow2] at hx; cases hx; exact Ne.symm ae)).1 q
      have b3a := named_but n3 a; rw [if_pos rfl] at b3a
      have bx : ∀ x, x ≠ a → But (h1.nd x) ((setName a q h2).nd x) := fun x hx => by
        have r1 := named_but n2 x; rw [if_neg hx] at r1
        have r2 := named_but n3 x; rw [if_neg hx] at r2
        exact r1.trans r2
      refine ⟨_, rfl, by rw [n3.1, n2.1, t1], ?_, fun x hx => (b2 x hx).trans (bx x hx), fun _ => ?_, be _ (be1.trans (bx e (Ne.symm ae)))⟩
      · unfold But at *; rw [b3a, b2a, b1]
      · refine named_empty n3 ow2 (docOf_but ?_)
        have r2 := named_but n3 e; rwa [if_neg (Ne.symm ae)] at r2
/-- the name and the prefix stay as they were -/
theorem otherPrefix_wrong1 : ¬ OtherPrefixLaw fun e ns q v h => match getAttributeNodeNS e (ns, some (nssplit q).2) h with | some a => setValue a v h | none => setAttributeNS e ns q v h := fun H => by
  obtain ⟨h', e, _, b, _⟩ := (H shop 0 [1] 1 none (cs "p:k") (cs "2") shop_has (.head _) (by decide) (by decide)).2 (by decide)
  have := snd_of e; subst this
  have q := congrArg Nd.name b; revert q; decide
/-- the dict of the names gets the new name -/
theorem otherPrefix_wrong2 : ¬ OtherPrefixLaw fun e ns q v h => match setAttributeNS e ns q v h with | (r, g) => (r, sAttrs e ((g.nd e).attrs.map fun l => l.map fun p => ((g.nd p.2).name, p.2)) g) := fun H => by
  obtain ⟨h', e, _, _, _, _, b, _⟩ := (H shop 0 [1] 1 none (cs "p:k") (cs "2") shop_has (.head _) (by decide) (by decide)).2 (by decide)
  have := snd_of e; subst this; revert b; decide
/-- the prefix is checked before the value is set -/
theorem otherPrefix_wrong3 : ¬ OtherPrefixLaw fun e ns q v h => if BadPrefix ns (nssplit q).1 then (.error (err "NamespaceErr" "illegal use of 'xmlns' prefix for the wrong namespace"), h) else setAttributeNS e ns q v h := fun H => by
  obtain ⟨h', e, _, b, _⟩ := (H (one_ (some (cs "u")) (some (cs "p"))) 0 [1] 1 (some (cs "u")) (cs "xmlns:a") (cs "2") (one_has _ _) (.head _) (by decide) (by decide)).2 (by decide)
  have := snd_of e; subst this
  have q := congrArg Nd.data b; revert q; decide
/-- a new attribute is made instead -/
theorem otherPrefix_wrong4 : ¬ OtherPrefixLaw fun e ns q v h => setAttribute e q v h := fun H => by
  obtain ⟨h', e, t, _⟩ := (H shop 0 [1] 1 none (cs "p:k") (cs "2") shop_has (.head _) (by decide) (by decide)).2 (by decide)
  have := snd_of e; subst this; revert t; decide

/-! ### `removeAttribute` (:821-828), `removeAttributeNS` (:830-837) -/
def notSub : E := err "TypeError" "'NoneType' object is not subscriptable"
def removeByName (e : Nat) (n : T) (h : H) : R Unit := match (h.nd e).attrsNS with
  | none => (.error notFound, h)
  | some _ => match (h.nd e).attrs with
    | none => (.error notSub, h)
    | some l => match dget n l with
      | none => (.error notFound, h)
      | some a => bnd (removeAttributeNode e (some a) h) fun _ h => (.ok (), h)
def removeByPair (e : Nat) (k : Key) (h : H) : R Unit := match (h.nd e).attrsNS with
  | none => (.error notFound, h)
  | some l => match dget k l with
    | none => (.error notFound, h)
    | some a => bnd (removeAttributeNode e (some a) h) fun _ h => (.ok (), h)
/-- Without an attribute of that name (or pair) NotFoundErr() is raised and nothing changes, not even the cache, whether the dicts are made or not. With it, just that attribute leaves e; what else happens to the nodes is in `Left`. The result is None. -/
def RemoveKeyLaw {κ : Type} (key : H → Nat → κ) (f : Nat → κ → H → R Unit) : Prop := ∀ (h : H) (e : Nat) (l : List Nat), Has h e l →
  (∀ n, n ∉ l.map (key h) → f e n h = (.error ⟨"NotFoundErr", []⟩, h)) ∧ ∀ o ∈ l, ∃ h', f e (key h o) h = (.ok (), h') ∧ Left h h' e o ∧ Has h' e (l.erase o)
def nameOf (h : H) (a : Nat) : T := (h.nd a).name
theorem removeKeyLaw_proven : RemoveKeyLaw nameOf removeByName ∧ RemoveKeyLaw keyOf removeByPair := by
  constructor
  · intro h e l w
    have q : ∀ n, removeByName e n h = removeAttribute e n h := fun n => by
      unfold removeByName removeAttribute getAttributeNode
      rcases w.dicts with d | d
      · rw [d.1, d.2]; simp only []; cases dget n (table (fun a => (h.nd a).name) l) <;> rfl
      · rw [d.1, d.2.1]
    refine ⟨fun n hn => ?_, fun o ho => ?_⟩
    · rw [q]; unfold removeAttribute; rw [(get_node w).1, dget_none (fun a => (h.nd a).name) hn]; rfl
    · obtain ⟨h', L, w', _, e1, _⟩ := (removeAttrLaw_proven h e l w).2.2 o ho
      exact ⟨h', by rw [q]; exact e1, L, w'⟩
  · intro h e l w
    have q : ∀ n, removeByPair e n h = removeAttributeNS e n h := fun n => by
      unfold removeByPair removeAttributeNS getAttributeNodeNS; cases (h.nd e).attrsNS <;> rfl
    refine ⟨fun n hn => ?_, fun o ho => ?_⟩
    · rw [q]; unfold removeAttributeNS; rw [(get_node w).2, dget_none (keyOf h) hn]; rfl
    · obtain ⟨h', L, w', _, _, e1⟩ := (removeAttrLaw_proven h e l w).2.2 o ho
      exact ⟨h', by rw [q]; exact e1, L, w'⟩
/-- a name that is not there is passed over, as in the DOM of browsers -/
theorem remove_wrong1 : ¬ RemoveKeyLaw nameOf fun e n h => match removeByName e n h with | (.error _, h) => (.ok (), h) | r => r := fun H => by
  have := congrArg (fun r => r.1.toOption) ((H shop 0 [1] shop_has).1 (cs "z") (by decide)); revert this; decide
/-- the cache is emptied before the look-up -/
theorem remove_wrong2 : ¬ RemoveKeyLaw nameOf fun e n h => removeByName e n (clearId e h) := fun H => by
  have := congrArg (fun r => (r.2.nd 3).cache) ((H shop 0 [1] shop_has).1 (cs "z") (by decide)); revert this; decide
/-- KeyError comes out -/
theorem remove_wrong3 : ¬ RemoveKeyLaw keyOf fun e k h => match removeByPair e k h with | (.error _, h) => (.error (keyErrNS k), h) | r => r := fun H => by
  have := congrArg (fun r => match r.1 with | .error x => x.cls | _ => "") ((H shop 0 [1] shop_has).1 (none, none) (by decide)); revert this; decide
/-- the local name alone decides -/
theorem remove_wrong4 : ¬ RemoveKeyLaw keyOf fun e k h => removeByPair e (none, k.2) h := fun H => by
  have := congrArg (fun r => r.1.toOption) ((H shop 0 [1] shop_has).1 (some (cs "u"), some (cs "k")) (by decide)); revert this; decide
end PyLean.TextLibs.Dom.Mend
