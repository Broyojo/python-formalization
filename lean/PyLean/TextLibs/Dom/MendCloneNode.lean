import PyLean.TextLibs.Dom.MendCloneTree
import PyLean.TextLibs.Dom.Misc

/-! `_clone_node` for every class of node (Lib/xml/dom/minidom.py:1903-1982), and wrong functions that the law excludes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom.Mend

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Easy

/-- The copy of an Attr s: a new Attr c that no element owns, and its Text, the node after it, which has no ownerDocument. The name, the namespace and the value are those of s; prefix and localName come from the name; `specified` is True whatever it is in s. -/
structure AttrCopy (h g : H) (s d : Nat) : Prop where
  attr : g.nd h.top = { ty := 2, name := (h.nd s).name, ns := (h.nd s).ns, pre := (nssplit (h.nd s).name).1, loc := some (some (nssplit (h.nd s).name).2), data := (h.nd s).data, kids := [h.top + 1], spec := true, doc := some d }
  text : g.nd (h.top + 1) = { ty := 3, name := cs "#text", data := (h.nd s).data }
  old : ∀ y < h.top, g.nd y = h.nd y
  top : g.top = h.top + 2
theorem cloneNode_attr {h : H} {n s d : Nat} {deep : Bool} (st : s < h.top) (ty : (h.nd s).ty = 2) (dc : (h.nd s).doc ≠ none) : ∃ g, cloneNode_ (n + 1) s deep d h = (.ok h.top, g) ∧ AttrCopy h g s d := by
  have e1 := newAttr_ok d h (h.nd s).name (h.nd s).ns (some (nssplit (h.nd s).name).2) (nssplit (h.nd s).name).1
  let h1 := (alloc { ty := 3, name := cs "#text" } (alloc { ty := 2, name := (h.nd s).name, ns := (h.nd s).ns, pre := (nssplit (h.nd s).name).1, loc := some (some (nssplit (h.nd s).name).2), kids := [h.top + 1], doc := some d } h).2).2
  have e2 : createAttributeNS d (h.nd s).ns (h.nd s).name h = (.ok h.top, h1) := e1
  have a1 : ∀ y, h1.nd y = if y = h.top + 1 then { ty := 3, name := cs "#text" } else if y = h.top then { ty := 2, name := (h.nd s).name, ns := (h.nd s).ns, pre := (nssplit (h.nd s).name).1, loc := some (some (nssplit (h.nd s).name).2), kids := [h.top + 1], doc := some d } else h.nd y := fun _ => rfl
  have tn : h.top ≠ h.top + 1 := by omega
  have sn : s ≠ h.top ∧ s ≠ h.top + 1 := by omega
  let h2 := h1.upd h.top fun y => { y with spec := true }
  have a2 : ∀ y, h2.nd y = if y = h.top then { h1.nd h.top with spec := true } else h1.nd y := fun y => by show (H.upd _ _ _).nd y = _; rw [upd_nd]; split <;> simp_all
  have b2 : h2.nd h.top = { ty := 2, name := (h.nd s).name, ns := (h.nd s).ns, pre := (nssplit (h.nd s).name).1, loc := some (some (nssplit (h.nd s).name).2), kids := [h.top + 1], doc := some d, spec := true } := by
    rw [a2, if_pos rfl, a1, if_neg tn, if_pos rfl]
  have sd : (h2.nd s).data = (h.nd s).data := by rw [a2, if_neg sn.1, a1, if_neg sn.2, if_neg sn.1]
  obtain ⟨g, e3, t3, _, all⟩ := (setValueLaw_proven h2 h.top (h.nd s).data).2 (h.top + 1) [] (by rw [b2]) (Ne.symm tn)
  have q := fun x => (all x).2.2 (by rw [b2])
  refine ⟨g, ?_, ?_, ?_, fun y hy => ?_, by rw [t3]; rfl⟩
  · rw [cloneNode_, if_neg dc]; simp only [ty, e2, bnd_ok]
    have sd1 : (h2.nd s).data = (h.nd s).data := sd
    show bnd (setValue h.top (h2.nd s).data h2) _ = _
    rw [sd1, e3]; rfl
  · rw [q, b2]; simp
  · rw [q, a2, if_neg (Ne.symm tn), a1, if_pos rfl]; simp
  · rw [q, a2, if_neg (by omega), a1, if_neg (by omega), if_neg (by omega)]
    have : ¬ (y = h.top ∨ y = h.top + 1) := by omega
    simp [this]

abbrev CloneF := Fl → Nat → Nat → Bool → Nat → X → RX Nat
/-- `_clone_node(s, deep, d)` with n large enough, by the class of s. Refused: a node without ownerDocument (AttributeError), a DocumentType of the document d itself (AssertionError), an Entity, a Notation or another class (NotSupportedErr); then nothing is made and no handler called. Copied: a tree of an Element, a Text, a CDATASection, a ProcessingInstruction or a Comment; a DocumentFragment; an Attr; a DocumentType with its ids, and if deep its notations and entities, whose operation is NODE_IMPORTED. The handlers of each node that is copied are called with (operation, key, data, node, copy), for what is below a node before the node, and the operation is NODE_CLONED for a node of d and NODE_IMPORTED for others. If a handler raises, `Stops` says what has been called. -/
def CloneNodeLaw (f : CloneF) : Prop := (∀ n s deep d, Stops fun q => f q n s deep d) ∧ ∀ (x : X) (n s : Nat) (deep : Bool) (d : Nat),
  ((x.h.nd s).doc = none → ∀ q, f q (n + 1) s deep d x = (.error (err "AttributeError" "'NoneType' object has no attribute 'isSameNode'"), x)) ∧
  ((x.h.nd s).doc ≠ none → (x.h.nd s).ty ∉ [1, 2, 3, 4, 7, 8, 10, 11] → ∀ q, f q (n + 1) s deep d x = (.error ⟨"NotSupportedErr", [.s (cs "Cannot clone node " ++ rep x.h s)]⟩, x)) ∧
  (∀ t, Good x.h → Desc x.h (· ≠ none) 0 x.h.top [s] t → t.size ≤ n →
    ∃ g P, f quiet n s deep d x = (.ok x.h.top, { x with h := g, log := x.log ++ treeCalls x.h d x.ud (P ++ [(s, x.h.top)]) }) ∧ Copied x.h g x.h.top d (copyOf deep t) ∧
      (if deep = true then Pairs x.h g x.h.top g.top (skids x.h s) (skids g x.h.top) P else P = [])) ∧
  (∀ t, Good x.h → s < x.h.top → (x.h.nd s).ty = 11 → (x.h.nd s).doc ≠ none → Desc x.h (· ≠ none) 0 x.h.top (x.h.nd s).kids t → t.size ≤ n →
    ∃ g l P, f quiet (n + 1) s deep d x = (.ok x.h.top, { x with h := g, log := x.log ++ treeCalls x.h d x.ud (P ++ [(s, x.h.top)]) }) ∧ Good g ∧ x.h.top < g.top ∧ (∀ y < x.h.top, norm (g.nd y) = norm (x.h.nd y)) ∧
      norm (g.nd x.h.top) = norm { ty := 11, name := cs "#document-fragment", doc := some d, kids := l } ∧
      (if deep = true then Desc g (IsD d) x.h.top g.top l t.up ∧ Pairs x.h g x.h.top g.top (x.h.nd s).kids l P else l = [] ∧ P = [] ∧ g.top = x.h.top + 1)) ∧
  (s < x.h.top → (x.h.nd s).ty = 2 → (x.h.nd s).doc ≠ none →
    ∃ g, f quiet (n + 1) s deep d x = (.ok x.h.top, { x with h := g, log := x.log ++ treeCalls x.h d x.ud [(s, x.h.top)] }) ∧ AttrCopy x.h g s d) ∧
  ((x.h.nd s).ty = 10 → (x.h.nd s).doc = some d → ∀ q, f q (n + 1) s deep d x = (.error ⟨"AssertionError", []⟩, x)) ∧
  ((x.h.nd s).ty = 10 → (x.h.nd s).doc ≠ none → (x.h.nd s).doc ≠ some d → Low x s →
    ∃ y, f quiet (n + 1) s deep d x = (.ok x.h.top, y) ∧ TypeCopy x y s x.h.top 2 (some d) { ty := 10, name := afterColon (x.h.nd s).name, pub := (x.h.nd s).pub, sys := (x.h.nd s).sys, doc := some d, noName := decide ((x.h.nd s).name = []) } deep)
theorem cloneNodeLaw_proven : CloneNodeLaw cloneX := by
  refine ⟨cloneX_stops, fun x n s deep d => ⟨fun hd q => by unfold cloneX; rw [if_pos hd]; rfl, fun hd ht q => ?_, fun t G D hn => cloneX_tree G D hn, fun t G st ty dc D hn => cloneX_frag G st ty dc D hn, fun st ty dc => ?_, fun ty hd q => ?_, fun ty h1 h2 lo => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    rw [cloneX_plain q hd ht.1 ht.2.2.2.2.2.2.2 ht.2.2.2.2.2.2.1]
    have : cloneNode_ (n + 1) s deep d x.h = (.error ⟨"NotSupportedErr", [.s (cs "Cannot clone node " ++ rep x.h s)]⟩, x.h) := by
      rw [cloneNode_, if_neg hd]
      split <;> first | rfl | (exfalso; simp_all)
    unfold onH; rw [this]; rfl
  · obtain ⟨g, e, C⟩ := cloneNode_attr (n := n) (d := d) (deep := deep) st ty dc
    refine ⟨g, ?_, C⟩
    rw [cloneX_plain quiet dc (by rw [ty]; decide) (by rw [ty]; decide) (by rw [ty]; decide)]
    simp only [onH, e, bndX_ok, hand_quiet]; rw [treeCalls_one]; rfl
  · unfold cloneX; rw [if_neg (by rw [hd]; simp)]; simp only [ty, if_pos hd]
  · obtain ⟨y, e, C⟩ := typeSteps_ok 2 (some d) s deep { ty := 10, name := (nssplit (x.h.nd s).name).2, pub := (x.h.nd s).pub, sys := (x.h.nd s).sys, doc := some d, noName := decide ((x.h.nd s).name = []) } x lo
    refine ⟨y, ?_, C⟩
    unfold cloneX; rw [if_neg h1]; simp only [ty, if_neg h2]; exact e

/-! ### Wrong functions -/
/-- A DocumentFragment 0 of the document 9 with one Text (1), whose handler is 5 -/
def frag1 : X := { h := heap [{ ty := 11, name := cs "#document-fragment", doc := some 9, kids := [1] }, { ty := 3, name := cs "#text", data := cs "x", doc := some 9, parent := some 0 }], ud := fun j => if j = 1 then some [(cs "k", 0, some 5)] else none }
theorem frag1_desc : Desc frag1.h (· ≠ none) 0 frag1.h.top (frag1.h.nd 0).kids (.leaf 3 (cs "#text") (cs "x") .nil) :=
  .leaf (h := frag1.h) 1 [] .nil (by decide) (by decide) (.inl ⟨rfl, rfl⟩) (by decide) .nil
theorem heap_out {l : List Nd} {i : Nat} (h : l.length ≤ i) : (heap l).nd i = {} := by show l[i]?.getD {} = _; rw [List.getElem?_eq_none h]; rfl
theorem frag1_good : Good frag1.h := by
  have o : ∀ i, 2 ≤ i → frag1.h.nd i = {} := fun i hi => heap_out hi
  have c0 : frag1.h.nd 0 = { ty := 11, name := cs "#document-fragment", doc := some 9, kids := [1] } := rfl
  have c1 : frag1.h.nd 1 = { ty := 3, name := cs "#text", data := cs "x", doc := some 9, parent := some 0 } := rfl
  have three : ∀ i, i = 0 ∨ i = 1 ∨ 2 ≤ i := fun i => by omega
  have par : ∀ i, (frag1.h.nd i).parent = if i = 1 then some 0 else none := fun i => by
    rcases three i with rfl | rfl | h; · rfl
    · rfl
    · rw [o i h, if_neg (by omega)]
  have kid : ∀ i, (frag1.h.nd i).kids = if i = 0 then [1] else [] := fun i => by
    rcases three i with rfl | rfl | h; · rfl
    · rfl
    · rw [o i h, if_neg (by omega)]
  have sib : ∀ i, (frag1.h.nd i).prev = none ∧ (frag1.h.nd i).next = none := fun i => by
    rcases three i with rfl | rfl | h; · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · rw [o i h]; exact ⟨rfl, rfl⟩
  have tp : frag1.h.top = 2 := rfl
  refine ⟨⟨fun p c hc => ?_, fun p c hp hc => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨fun p hp => ?_, fun c hc => sib c, fun c p hc => ?_⟩, fun x => ⟨fun k hk => ?_, fun p hp => ?_⟩, fun x hx => ?_⟩
  · rw [par] at hc; split at hc
    · next h => cases hc; subst h; rw [kid, if_pos rfl]; exact .head _
    · cases hc
  · rw [kid] at hc; split at hc
    · next h => rw [List.mem_singleton.1 hc, h, par, if_pos rfl]
    · cases hc
  · rw [kid]; split <;> simp
  · rw [kid]; split
    · next h => subst h; rw [c0] at hp; exact absurd hp (by decide)
    · rfl
  · intro _; rw [kid]; split
    · exact ⟨(sib 1).1, (sib 1).2, trivial⟩
    · trivial
  · rw [par] at hc; split at hc
    · cases hc; rw [c0]; decide
    · cases hc
  · rw [kid] at hk; split at hk
    · rw [List.mem_singleton.1 hk, tp]; decide
    · cases hk
  · rw [par] at hp; split at hp
    · cases hp; rw [tp]; decide
    · cases hp
  · rw [par, kid, if_neg (by omega), if_neg (by omega)]; exact ⟨rfl, rfl⟩
theorem frag_part {f : CloneF} (H : CloneNodeLaw f) : ∃ g l P, f quiet 3 0 true 9 frag1 = (.ok 2, { frag1 with h := g, log := treeCalls frag1.h 9 frag1.ud (P ++ [(0, 2)]) }) ∧ Pairs frag1.h g 2 g.top [1] l P := by
  obtain ⟨g, l, P, e, _, _, _, _, D⟩ := (H.2 frag1 2 0 true 9).2.2.2.1 _ frag1_good (by decide) rfl (by decide) frag1_desc (by decide)
  rw [if_pos rfl] at D
  exact ⟨g, l, P, e, D.2⟩
/-- The calls for this fragment: one, for the Text, with the copy 3 -/
theorem frag_log {f : CloneF} (H : CloneNodeLaw f) : ∃ c, 2 ≤ c ∧ (f quiet 3 0 true 9 frag1).2.log = [⟨5, 1, cs "k", 0, 1, c⟩] := by
  obtain ⟨g, l, P, e, D⟩ := frag_part H
  rw [e]
  cases D with
  | cons _ c _ r' P Q a b d1 d2 =>
    cases d2
    have : skids frag1.h 1 = [] := by decide
    rw [this] at d1; generalize skids g c = z at d1; cases d1
    exact ⟨c, a, rfl⟩
/-- a DocumentFragment is copied without its children -/
theorem cloneNode_wrong1 : ¬ CloneNodeLaw fun q n s deep d x => cloneX q n s (if (x.h.nd s).ty = 11 then false else deep) d x := fun H => by
  obtain ⟨c, _, e⟩ := frag_log H
  have : ([] : List Call) = _ := e
  cases this
/-- no handler is called -/
theorem cloneNode_wrong2 : ¬ CloneNodeLaw fun q n s deep d x => match cloneX q n s deep d { x with ud := fun _ => none } with | (r, y) => (r, { y with ud := x.ud }) := fun H => by
  obtain ⟨c, _, e⟩ := frag_log H
  have : ([] : List Call) = _ := e
  cases this
/-- An Attr 0 of the document 9 with specified = False; its handler is 5. -/
def attr1 : X := { h := heap [{ ty := 2, name := cs "p:a", data := cs "v", doc := some 9 }], ud := fun j => if j = 0 then some [(cs "k", 0, some 5)] else none }
theorem attr_part {f : CloneF} (H : CloneNodeLaw f) : ∃ g, f quiet 1 0 true 8 attr1 = (.ok 1, { attr1 with h := g, log := [⟨5, 2, cs "k", 0, 0, 1⟩] }) ∧ AttrCopy attr1.h g 0 8 :=
  (H.2 attr1 0 0 true 8).2.2.2.2.1 (by decide) rfl (by decide)
/-- the operation is NODE_CLONED always -/
theorem cloneNode_wrong3 : ¬ CloneNodeLaw fun q n s deep d x => match cloneX q n s deep d x with | (r, y) => (r, { y with log := x.log ++ (y.log.drop x.log.length).map fun c => { c with op := 1 } }) := fun H => by
  obtain ⟨g, e, _⟩ := attr_part H; have : _ = [(⟨5, 2, cs "k", 0, 0, 1⟩ : Call)] := congrArg X.log (sndX_of e); revert this; decide
/-- src and dst exchanged -/
theorem cloneNode_wrong4 : ¬ CloneNodeLaw fun q n s deep d x => match cloneX q n s deep d x with | (r, y) => (r, { y with log := x.log ++ (y.log.drop x.log.length).map fun c => { c with src := c.dst, dst := c.src } }) := fun H => by
  obtain ⟨g, e, _⟩ := attr_part H; have : _ = [(⟨5, 2, cs "k", 0, 0, 1⟩ : Call)] := congrArg X.log (sndX_of e); revert this; decide
/-- `specified` is copied from the Attr -/
theorem cloneNode_wrong5 : ¬ CloneNodeLaw fun q n s deep d x => match cloneX q n s deep d x with | (r, y) => (r, { y with h := if (x.h.nd s).ty = 2 then y.h.upd x.h.top fun u => { u with spec := (x.h.nd s).spec } else y.h }) := fun H => by
  obtain ⟨g, e, C⟩ := attr_part H
  have q := congrArg X.h (sndX_of e); simp only at q; rw [← q] at C
  have := congrArg Nd.spec C.attr; revert this; decide
/-- a DocumentType of the same document is copied, as by its own cloneNode -/
theorem cloneNode_wrong6 : ¬ CloneNodeLaw fun q n s deep d x => if (x.h.nd s).ty = 10 then typeSteps q 2 (some d) s deep { ty := 10, name := (x.h.nd s).name, noName := (x.h.nd s).noName } x else cloneX q n s deep d x := fun H => by
  have := congrArg (·.1.toOption) ((H.2 { h := heap [{ ty := 10, doc := some 1 }] } 0 0 false 1).2.2.2.2.2.1 rfl rfl quiet); revert this; decide
/-- the entities and notations of the copy have no ownerDocument -/
theorem cloneNode_wrong7 : ¬ CloneNodeLaw fun q n s deep d x => if (x.h.nd s).ty = 10 ∧ (x.h.nd s).doc ≠ some d ∧ (x.h.nd s).doc ≠ none then typeSteps q 2 none s deep { ty := 10, name := afterColon (x.h.nd s).name, pub := (x.h.nd s).pub, sys := (x.h.nd s).sys, doc := some d, noName := decide ((x.h.nd s).name = []) } x else cloneX q n s deep d x := fun H => by
  let x : X := { withSubs with h := withSubs.h.upd 0 fun u => { u with doc := some 7 } }
  have lo : Low x 0 := withSubs_low
  obtain ⟨y, e, C⟩ := (H.2 x 0 0 true 1).2.2.2.2.2.2 rfl (by decide) (by decide) lo
  have := sndX_of e; subst this
  have := congrArg Nd.doc (C.entity rfl 0 2 rfl); revert this; decide
end PyLean.TextLibs.Dom.Mend
