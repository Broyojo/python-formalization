import PyLean.TextLibs.Dom.TreeEntry
import PyLean.TextLibs.Dom.AttrText
import PyLean.TextLibs.Dom.Node

/-! The constructors of Document, splitText and wholeText, the ids of attributes, renameNode, and the refusals -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### New nodes -/
theorem withDoc_alloc (d : Nat) (x : Nd) (h : H) : withDoc d (alloc x h) = alloc { x with doc := some d } h := by
  unfold withDoc alloc H.upd; simp only [Prod.mk.injEq, H.mk.injEq, and_true, true_and]; funext j; by_cases e : j = h.top <;> simp [e]
/-- Each `create...` of the document d makes one node, `h.top`, with these attributes and all others at their defaults, and changes nothing else; an attribute has the empty value and one empty Text, the node after it, whose ownerDocument is None. `alloc x h` is h with the node x added. -/
def CreateLaw : Prop := ∀ (h : H) (d : Nat) (q data : T) (ns : Option T), d < h.top →
  createElement d q h = alloc { ty := 1, name := q, doc := some d } h ∧
  createElementNS d ns q h = alloc { ty := 1, name := q, ns := ns, pre := (nssplit q).1, doc := some d } h ∧
  createTextNode d data h = alloc { ty := 3, name := cs "#text", data := data, doc := some d } h ∧ createCDATASection d data h = alloc { ty := 4, name := cs "#cdata-section", data := data, doc := some d } h ∧
  createComment d data h = alloc { ty := 8, name := cs "#comment", data := data, doc := some d } h ∧ createProcessingInstruction d q data h = alloc { ty := 7, name := q, data := data, doc := some d } h ∧
  createDocumentFragment d h = alloc { ty := 11, name := cs "#document-fragment", doc := some d } h ∧
  (∀ p s, createDocumentType q p s h = alloc { ty := 10, name := (nssplit q).2, pub := p, sys := s, noName := decide (q = []) } h) ∧
  createAttribute d q h = (.ok h.top, (alloc { ty := 3, name := cs "#text" } (alloc { ty := 2, name := q, kids := [h.top + 1], doc := some d } h).2).2) ∧
  createAttributeNS d ns q h = (.ok h.top, (alloc { ty := 3, name := cs "#text" } (alloc { ty := 2, name := q, ns := ns, pre := (nssplit q).1, loc := some (some (nssplit q).2), kids := [h.top + 1], doc := some d } h).2).2)
theorem newAttr_ok (d : Nat) (h : H) (q : T) (ns loc pre : Option T) : (match withDoc d (newAttr q ns loc pre h) with | (a, h) => bnd (setValue a [] h) fun _ h => ((.ok a, h) : R Nat)) =
    (.ok h.top, (alloc { ty := 3, name := cs "#text" } (alloc { ty := 2, name := q, ns := ns, pre := pre, loc := loc.map some, kids := [h.top + 1], doc := some d } h).2).2) := by
  have hn : h.top + 1 ≠ h.top := by omega
  unfold newAttr newText alloc withDoc setValue
  simp only [H.sKids, upd_nd, if_true, if_neg hn, if_neg (Ne.symm hn), clearOwner, bnd_ok]
  simp only [H.upd, Prod.mk.injEq, H.mk.injEq, and_true, true_and]
  funext j
  by_cases e1 : j = h.top
  · subst e1; simp
  · by_cases e2 : j = h.top + 1
    · subst e2; simp
    · simp [e1, e2]
theorem createLaw_proven : CreateLaw := by
  intro h d q data ns hd
  have text : ∀ ty, (match newText ty h with | (t, h) => withDoc d (t, h.sData t data)) = alloc { ty := ty, name := if ty = 3 then cs "#text" else cs "#cdata-section", data := data, doc := some d } h := fun ty => by
    unfold newText alloc withDoc H.sData H.upd; simp only [Prod.mk.injEq, H.mk.injEq, and_true, true_and]; funext j; by_cases e : j = h.top <;> simp [e]
  refine ⟨withDoc_alloc _ _ _, withDoc_alloc _ _ _, text 3, text 4, withDoc_alloc _ _ _, withDoc_alloc _ _ _, withDoc_alloc _ _ _, fun _ _ => rfl, ?_, ?_⟩
  · exact newAttr_ok d h q none none none
  · exact newAttr_ok d h q ns (some (nssplit q).2) (nssplit q).1

/-! ### The refusals: classes that take no children, and Entity -/
def RefuseLaw : Prop := ∀ (h : H) (n p : Nat) (c o : Nat) (r : Option Nat),
  (childless (h.nd p).ty = true →
    appendChild (n + 1) p c h = (.error (if (h.nd p).noName = true then err "TypeError" "unsupported operand type(s) for +: 'NoneType' and 'str'" else ⟨"HierarchyRequestErr", [.s ((h.nd p).name ++ cs " nodes cannot have children")]⟩), h) ∧
    insertBefore (n + 1) p c r h = (.error (if (h.nd p).noName = true then err "TypeError" "unsupported operand type(s) for +: 'NoneType' and 'str'" else ⟨"HierarchyRequestErr", [.s ((h.nd p).name ++ cs " nodes do not have children")]⟩), h) ∧
    replaceChild n p c o h = (.error (if (h.nd p).noName = true then err "TypeError" "unsupported operand type(s) for +: 'NoneType' and 'str'" else ⟨"HierarchyRequestErr", [.s ((h.nd p).name ++ cs " nodes do not have children")]⟩), h) ∧
    removeChild p o h = (.error (if (h.nd p).noName = true then err "TypeError" "unsupported operand type(s) for +: 'NoneType' and 'str'" else ⟨"NotFoundErr", [.s ((h.nd p).name ++ cs " nodes do not have children")]⟩), h) ∧ normalize (n + 1) p h = (.ok (), h)) ∧
  ((h.nd p).ty = 6 →
    appendChild (n + 1) p c h = (.error (err "HierarchyRequestErr" "cannot append children to an entity node"), h) ∧ insertBefore (n + 1) p c r h = (.error (err "HierarchyRequestErr" "cannot insert children below an entity node"), h) ∧
    replaceChild n p c o h = (.error (err "HierarchyRequestErr" "cannot replace children of an entity node"), h) ∧ removeChild p o h = (.error (err "HierarchyRequestErr" "cannot remove children from an entity node"), h))
theorem refuseLaw_proven : RefuseLaw := by
  intro h n p c o r
  constructor
  · intro t
    have t9 : (h.nd p).ty ≠ 9 := fun e => by rw [e] at t; revert t; decide
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold appendChild; rw [if_pos t]; rfl
    · unfold insertBefore; rw [if_pos t]; rfl
    · unfold replaceChild; rw [if_pos t]; rfl
    · unfold removeChild; rw [if_neg t9, if_pos t]; rfl
    · unfold normalize; rw [if_pos t]
  · intro t
    have t0 : childless (h.nd p).ty = false := by rw [t]; decide
    have t9 : (h.nd p).ty ≠ 9 := by rw [t]; decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold appendChild; rw [t0, if_neg (by simp), if_pos t]
    · unfold insertBefore; rw [t0, if_neg (by simp), if_pos t]
    · unfold replaceChild; rw [t0, if_neg (by simp), if_pos t]
    · unfold removeChild; rw [if_neg t9, t0, if_neg (by simp), if_pos t]

/-! ### `documentElement`, `_clear_id_cache` -/
/-- The first Element among the children of a Document, or None; `_clear_id_cache(n)` empties the cache and the search of the document that n is or belongs to and changes nothing else. -/
def DocLaw : Prop := ∀ (h : H) (p : Nat), ((∀ c ∈ (h.nd p).kids, (h.nd c).ty ≠ 1) → docElem h p = none) ∧
  (∀ a e b, (h.nd p).kids = a ++ e :: b → (∀ c ∈ a, (h.nd c).ty ≠ 1) → (h.nd e).ty = 1 → docElem h p = some e) ∧
  (clearId p h).top = h.top ∧ ∀ x, (clearId p h).nd x = if docOf h p = some x then { h.nd x with cache := [], stack := none } else h.nd x
theorem docLaw_proven : DocLaw := by
  intro h p
  refine ⟨fun hc => ?_, fun a e b hk ha he => ?_, clearId_top p h, fun x => ?_⟩
  · unfold docElem; rw [List.find?_eq_none]; intro c hm; simpa using hc c hm
  · unfold docElem; rw [hk, List.find?_append]
    have : a.find? (fun c => (h.nd c).ty == 1) = none := by rw [List.find?_eq_none]; intro c hm; simpa using ha c hm
    rw [this]; simp [he]
  · unfold clearId docOf
    by_cases t : (h.nd p).ty = 9
    · rw [if_pos t, if_pos t]; simp only [H.sClear, upd_nd, Option.some.injEq]
      by_cases e : x = p
      · subst e; simp
      · rw [if_neg e, if_neg (Ne.symm e)]
    · rw [if_neg t, if_neg t]
      cases (h.nd p).doc with
      | none => simp
      | some d => simp only [H.sClear, upd_nd, Option.some.injEq]
                  by_cases e : x = d
                  · subst e; simp
                  · rw [if_neg e, if_neg (Ne.symm e)]

/-! ### `wholeText` -/
/-- The Texts and CDATA sections around n without another node between them: all their data in order. A node without a parent has only its own. -/
def WholeLaw : Prop := ∀ (h : H) (n : Nat), Links h →
  ((h.nd n).parent = none → ∀ f, wholeText f n h = (.ok (h.nd n).data, h)) ∧
  (∀ p a u v b, (h.nd p).ty ≠ 2 → (h.nd p).kids = a ++ u ++ n :: v ++ b → (∀ x ∈ u ++ v, isText (h.nd x).ty = true) → (∀ x, a.getLast? = some x → isText (h.nd x).ty = false) → (∀ x, b.head? = some x → isText (h.nd x).ty = false) →
    ∀ f, (h.nd p).kids.length < f → wholeText f n h = (.ok ((u ++ n :: v).flatMap fun x => (h.nd x).data), h))
theorem on_run (h : H) (v b : List Nat) (q : Option Nat) (c : Chain h q (v ++ b) none) (hv : ∀ x ∈ v, isText (h.nd x).ty = true) (hb : ∀ x, b.head? = some x → isText (h.nd x).ty = false) :
    ∀ f l, v.length < f → textOn h f (v ++ b).head? l = some (l ++ v.map fun x => (h.nd x).data) := by
  induction v generalizing q with
  | nil =>
    intro f l hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    cases b with
    | nil => simp [textOn]
    | cons x b => simp [textOn, hb x rfl]
  | cons x v ih =>
    intro f l hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    obtain ⟨c1, c2, c3⟩ := c
    have nx : (h.nd x).next = (v ++ b).head? := by rw [c2]; simp
    simp only [List.cons_append, List.head?_cons, textOn, hv x (.head _), if_true, nx]
    rw [ih _ c3 (fun y hy => hv y (.tail _ hy)) g _ (by simp at hf; omega)]; simp
theorem back_run (h : H) (a u : List Nat) (e : Option Nat) (c : Chain h none (a ++ u) e) (hu : ∀ x ∈ u, isText (h.nd x).ty = true) (ha : ∀ x, a.getLast? = some x → isText (h.nd x).ty = false) :
    ∀ f l, u.length < f → textBack h f (a ++ u).getLast? l = some ((u.map fun x => (h.nd x).data) ++ l) := by
  obtain ⟨k, hk⟩ : ∃ k, u.length = k := ⟨_, rfl⟩
  induction k generalizing u e with
  | zero =>
    have : u = [] := List.length_eq_zero_iff.1 hk
    subst this
    intro f l hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [List.append_nil]
    cases hl : a.getLast? with
    | none => simp [textBack]
    | some x => simp [textBack, ha x hl]
  | succ k ih =>
    obtain ⟨u', x, rfl⟩ : ∃ u' x, u = u' ++ [x] := ⟨u.dropLast, u.getLast (by rintro rfl; cases hk), (List.dropLast_concat_getLast _).symm⟩
    intro f l hf; obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    rw [← List.append_assoc] at c ⊢
    obtain ⟨c1, c2⟩ := (chain_split _ _ _ _ _).1 c
    have pv : (h.nd x).prev = (a ++ u').getLast? := by rw [c2.1]; simp
    simp only [List.getLast?_concat, textBack, hu x (by simp), if_true, pv]
    rw [ih u' _ c1 (fun y hy => hu y (by simp [hy])) (by simpa using hk) g _ (by simp at hf; omega)]; simp
theorem wholeLaw_proven : WholeLaw := by
  intro h n lk
  constructor
  · intro hp f
    have := lk.free n hp
    unfold wholeText; rw [this.1, this.2]; cases f <;> simp [textBack, textOn]
  · intro p a u v b hp hk ht ha hb f hf
    have ch := lk.chain p hp
    rw [hk] at ch hf
    have ch' : Chain h none ((a ++ u) ++ n :: (v ++ b)) none := by simpa using ch
    obtain ⟨c1, c2, c3, c4⟩ := (chain_split _ _ _ _ _).1 ch'
    have pv : (h.nd n).prev = (a ++ u).getLast? := by rw [c2]; simp
    have nx : (h.nd n).next = (v ++ b).head? := by rw [c3]; simp
    unfold wholeText
    rw [pv, back_run h a u _ c1 (fun x hx => ht x (by simp [hx])) ha f _ (by simp at hf; omega)]
    simp only []
    rw [nx, on_run h v b _ c4 (fun x hx => ht x (by simp [hx])) hb f _ (by simp at hf; omega)]
    simp [List.flatMap_def, List.map_append]

/-! ### `splitText` -/
/-- The number `h.top` is no node yet: it stands nowhere. -/
def NewTop (h : H) : Prop := ∀ p, h.top ∉ (h.nd p).kids ∧ (h.nd p).parent ≠ some h.top
/-- An offset beyond the end or below 0 is refused. Else the Text n keeps what is before it, and a new node of its type, with its ownerDocument, has the rest and comes directly behind n if n has a parent; it is the result. -/
def SplitTextLaw : Prop := ∀ (h : H) (n : Nat) (off : Int), Par h → Links h → NewTop h → isText (h.nd n).ty = true → n ≠ h.top →
  (off < 0 ∨ off > (h.nd n).data.length → splitText n off h = (.error (err "IndexSizeErr" "illegal offset value"), h)) ∧
  -- a Text stands nowhere, in an Element or in a DocumentFragment
  ((h.nd n).parent = none ∨ (∃ p, (h.nd n).parent = some p ∧ ((h.nd p).ty = 1 ∨ (h.nd p).ty = 11)) → ∀ a b, (h.nd n).data = a ++ b → off = a.length → ∃ h', splitText n off h = (.ok h.top, h') ∧ Par h' ∧ Links h' ∧ (h'.nd n).data = a ∧ (h'.nd h.top).data = b ∧
    (h'.nd h.top).ty = (h.nd n).ty ∧ (h'.nd h.top).doc = (h.nd n).doc ∧ (h'.nd h.top).parent = (h.nd n).parent ∧
    (∀ p u v, (h.nd n).parent = some p → (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 → (h.nd p).kids = u ++ n :: v → (h'.nd p).kids = u ++ n :: h.top :: v) ∧
    (∀ q, (h.nd n).parent ≠ some q → q ≠ h.top → (h'.nd q).kids = (h.nd q).kids) ∧ ∀ x, x ≠ n → x ≠ h.top → (h'.nd x).data = (h.nd x).data ∧ (h'.nd x).parent = (h.nd x).parent)
/-- `h` with the new Text -/
def withNew (h : H) (x : Nd) : H := (alloc x h).2
theorem withNew_nd (h : H) (x : Nd) (j : Nat) : (withNew h x).nd j = if j = h.top then x else h.nd j := rfl
theorem withNew_par {h : H} (w : Par h) (lk : Links h) (f : NewTop h) (x : Nd) (h1 : x.kids = []) (h2 : x.parent = none) (h3 : x.prev = none) (h4 : x.next = none) : Par (withNew h x) ∧ Links (withNew h x) := by
  have o : ∀ {j}, j ≠ h.top → (withNew h x).nd j = h.nd j := fun e => by rw [withNew_nd, if_neg e]
  have t : (withNew h x).nd h.top = x := by rw [withNew_nd, if_pos rfl]
  refine ⟨⟨fun p c hc => ?_, fun p c hp hc => ?_, fun p hp => ?_, fun p hp => ?_⟩, ⟨fun p hp => ?_, fun c hc => ?_, fun c p hc => ?_⟩⟩
  · by_cases e : c = h.top
    · subst e; rw [t, h2] at hc; cases hc
    · rw [o e] at hc
      by_cases e' : p = h.top
      · subst e'; exact absurd hc (f c).2
      · rw [o e']; exact w.up p c hc
  · by_cases e' : p = h.top
    · subst e'; rw [t, h1] at hc; cases hc
    · rw [o e'] at hc hp
      by_cases e : c = h.top
      · subst e; exact absurd hc (f p).1
      · rw [o e]; exact w.down p c hp hc
  · by_cases e' : p = h.top
    · subst e'; rw [t, h1]; exact .nil
    · rw [o e'] at hp ⊢; exact w.nodup p hp
  · by_cases e' : p = h.top
    · subst e'; rw [t, h1]
    · rw [o e'] at hp ⊢; exact w.leaf p hp
  · by_cases e' : p = h.top
    · subst e'; rw [t, h1]; trivial
    · rw [o e'] at hp ⊢
      refine chain_same h _ _ _ _ (fun y hy => ?_) (lk.chain p hp)
      have : y ≠ h.top := by rintro rfl; exact (f p).1 hy
      rw [o this]; exact ⟨rfl, rfl⟩
  · by_cases e : c = h.top
    · subst e; rw [t]; exact ⟨h3, h4⟩
    · rw [o e] at hc ⊢; exact lk.free c hc
  · by_cases e : c = h.top
    · subst e; rw [t, h2] at hc; cases hc
    · rw [o e] at hc
      have e' : p ≠ h.top := by rintro rfl; exact (f c).2 hc
      rw [o e']; exact lk.noAttr c p hc
theorem sData_all (h : H) (n : Nat) (v : T) (x : Nat) : ((h.sData n v).nd x).ty = (h.nd x).ty ∧ ((h.sData n v).nd x).kids = (h.nd x).kids ∧ ((h.sData n v).nd x).parent = (h.nd x).parent ∧
    ((h.sData n v).nd x).prev = (h.nd x).prev ∧ ((h.sData n v).nd x).next = (h.nd x).next ∧ ((h.sData n v).nd x).doc = (h.nd x).doc ∧ ((h.sData n v).nd x).data = if x = n then v else (h.nd x).data := by
  unfold H.sData; simp only [upd_nd]; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem sData_par {h : H} (w : Par h) (lk : Links h) (n : Nat) (v : T) : Par (h.sData n v) ∧ Links (h.sData n v) := by
  have s := sData_all h n v
  refine ⟨⟨fun p c => by rw [(s c).2.2.1, (s p).2.1]; exact w.up p c, fun p c => by rw [(s c).2.2.1, (s p).2.1, (s p).1]; exact w.down p c, fun p => by rw [(s p).2.1, (s p).1]; exact w.nodup p, fun p => by rw [(s p).2.1, (s p).1]; exact w.leaf p⟩,
    ⟨fun p => by rw [(s p).2.1, (s p).1]; exact fun hp => chain_same h _ _ _ _ (fun y _ => ⟨(s y).2.2.2.1, (s y).2.2.2.2.1⟩) (lk.chain p hp), fun c => by rw [(s c).2.2.1, (s c).2.2.2.1, (s c).2.2.2.2.1]; exact lk.free c, fun c p => by rw [(s c).2.2.1, (s p).1]; exact lk.noAttr c p⟩⟩
theorem splitTextLaw_proven : SplitTextLaw := by
  intro h n off w lk f tn hn
  refine ⟨fun ho => by unfold splitText; rw [if_pos ho]; rfl, ?_⟩
  intro hp a b hd ho
  let X : Nd := { ty := (h.nd n).ty, name := if (h.nd n).ty = 3 then cs "#text" else cs "#cdata-section", data := b, doc := (h.nd n).doc }
  have hb : from_ (h.nd n).data off = b := by unfold from_; rw [hd, ho]; simp
  have ha : upto (h.nd n).data off = a := by unfold upto; rw [hd, ho]; simp
  have nt := Ne.symm hn
  have on : (withNew h X).nd n = h.nd n := by rw [withNew_nd, if_neg hn]
  have tt : (withNew h X).nd h.top = X := by rw [withNew_nd, if_pos rfl]
  obtain ⟨w1, l1⟩ := withNew_par w lk f X rfl rfl rfl rfl
  have E : splitText n off h = bnd (match (h.nd n).parent with
      | none => (.ok (), withNew h X)
      | some p => if n ∈ ((withNew h X).nd p).kids then match (h.nd n).next with
          | none => bnd (appendChild 2 p h.top (withNew h X)) fun _ h => (.ok (), h)
          | some r => bnd (insertBefore 2 p h.top (some r) (withNew h X)) fun _ h => (.ok (), h)
        else (.ok (), withNew h X)) fun _ h1 => (.ok h.top, h1.sData n (upto (h1.nd n).data off)) := by
    have e1 : splitNew n off h = (h.top, withNew h X) := by
      unfold splitNew newText alloc H.sData H.upd withNew alloc
      simp only [Prod.mk.injEq, H.mk.injEq, and_true, true_and]; funext j
      by_cases e : j = h.top
      · subst e; simp [hn, hb, X]
      · simp [e]
    unfold splitText
    rw [if_neg (by rw [hd, ho]; simp; omega)]
    simp only [e1, on]
    cases (h.nd n).parent with
    | none => rfl
    | some p => simp only []; split
                · cases (h.nd n).next <;> rfl
                · rfl
  rw [E]
  -- the end: the data of n
  have fin : ∀ h1 : H, Par h1 → Links h1 → (∀ x, (h1.nd x).data = ((withNew h X).nd x).data ∧ (h1.nd x).ty = ((withNew h X).nd x).ty ∧ (h1.nd x).doc = ((withNew h X).nd x).doc) → (h1.nd h.top).parent = (h.nd n).parent →
      (∀ p u v, (h.nd n).parent = some p → (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 → (h.nd p).kids = u ++ n :: v → (h1.nd p).kids = u ++ n :: h.top :: v) → (∀ q, (h.nd n).parent ≠ some q → q ≠ h.top → (h1.nd q).kids = (h.nd q).kids) →
      (∀ x, x ≠ n → x ≠ h.top → (h1.nd x).parent = (h.nd x).parent) →
      ∃ h', ((.ok h.top, h1.sData n (upto (h1.nd n).data off)) : R Nat) = (.ok h.top, h') ∧ Par h' ∧ Links h' ∧ (h'.nd n).data = a ∧ (h'.nd h.top).data = b ∧ (h'.nd h.top).ty = (h.nd n).ty ∧ (h'.nd h.top).doc = (h.nd n).doc ∧ (h'.nd h.top).parent = (h.nd n).parent ∧
        (∀ p u v, (h.nd n).parent = some p → (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 → (h.nd p).kids = u ++ n :: v → (h'.nd p).kids = u ++ n :: h.top :: v) ∧
        (∀ q, (h.nd n).parent ≠ some q → q ≠ h.top → (h'.nd q).kids = (h.nd q).kids) ∧ ∀ x, x ≠ n → x ≠ h.top → (h'.nd x).data = (h.nd x).data ∧ (h'.nd x).parent = (h.nd x).parent := by
    intro h1 p1 k1 s1 t1 g1 g2 g3
    have s := sData_all h1 n (upto (h1.nd n).data off)
    obtain ⟨p2, k2⟩ := sData_par p1 k1 n (upto (h1.nd n).data off)
    refine ⟨_, rfl, p2, k2, ?_, ?_, ?_, ?_, by rw [(s h.top).2.2.1]; exact t1, fun p u v x y z => by rw [(s p).2.1]; exact g1 p u v x y z, fun q x y => by rw [(s q).2.1]; exact g2 q x y, fun x x1 x2 => ⟨?_, by rw [(s x).2.2.1]; exact g3 x x1 x2⟩⟩
    · rw [(s n).2.2.2.2.2.2, if_pos rfl, (s1 n).1, on]; exact ha
    · rw [(s h.top).2.2.2.2.2.2, if_neg nt, (s1 _).1, tt]
    · rw [(s h.top).1, (s1 _).2.1, tt]
    · rw [(s h.top).2.2.2.2.2.1, (s1 _).2.2, tt]
    · rw [(s x).2.2.2.2.2.2, if_neg x1, (s1 x).1, withNew_nd, if_neg x2]
  rcases hp with hp | ⟨p, hp, tp⟩
  · rw [hp]
    simp only [bnd_ok]
    refine hp ▸ fin (withNew h X) w1 l1 (fun _ => ⟨rfl, rfl, rfl⟩) (by rw [tt, hp]) (fun p u v x => by rw [hp] at x; cases x) (fun q _ e => by rw [withNew_nd, if_neg e]) (fun x _ e => by rw [withNew_nd, if_neg e])
  · have pt : p ≠ h.top := by rintro rfl; exact (f n).2 hp
    have op : (withNew h X).nd p = h.nd p := by rw [withNew_nd, if_neg pt]
    have p2 : (h.nd p).ty ≠ 2 := by rcases tp with e | e <;> rw [e] <;> decide
    have mn := w.up p n hp
    obtain ⟨u, v, hk, hu, _⟩ := erase_split _ _ mn
    have nd := w.nodup p p2
    have nx : (h.nd n).next = v.head? := (chain_mid (hk ▸ lk.chain p p2)).2
    have PP : Parent (withNew h X) p := by unfold Parent; rw [op]; rcases tp with e | e <;> simp [e]
    have c11 : ((withNew h X).nd h.top).ty ≠ 11 := by rw [tt]; intro e; simp only [X] at e; rw [e] at tn; revert tn; decide
    have ct : ((withNew h X).nd h.top).ty ∈ childTypes ((withNew h X).nd p).ty := by
      rw [tt, op]; simp only [X]; have : (h.nd n).ty = 3 ∨ (h.nd n).ty = 4 := by simpa [isText] using tn
      rcases tp with e | e <;> rcases this with e' | e' <;> rw [e, e'] <;> decide
    have wo : ∀ q, without (withNew h X) h.top q = ((withNew h X).nd q).kids := fun q => by unfold without; rw [if_neg (by rw [tt]; simp [X])]
    have ng : ¬ Gap (withNew h X) h.top := by rintro ⟨q, hq, _⟩; rw [tt] at hq; cases hq
    have uniq : ∀ u' v', (h.nd p).kids = u' ++ n :: v' → u' = u ∧ v' = v := by
      intro u' v' e
      rw [hk] at e nd
      have nd' : (u' ++ n :: v').Nodup := e ▸ nd
      have h1 : n ∉ u' := fun hm => (List.nodup_append.1 nd').2.2 n hm n (.head _) rfl
      have i1 : (u ++ n :: v).idxOf n = u.length := by rw [List.idxOf_append, if_neg hu]; simp
      have i2 : (u' ++ n :: v').idxOf n = u'.length := by rw [List.idxOf_append, if_neg h1]; simp
      rw [e, i2] at i1
      have := List.append_inj e i1.symm
      exact ⟨this.1.symm, by simpa using this.2.symm⟩
    have use : ∀ h1 a' b', Placed (withNew h X) h1 p h.top a' b' → a' ++ h.top :: b' = u ++ n :: h.top :: v →
        ∃ h', ((.ok h.top, h1.sData n (upto (h1.nd n).data off)) : R Nat) = (.ok h.top, h') ∧ Par h' ∧ Links h' ∧ (h'.nd n).data = a ∧ (h'.nd h.top).data = b ∧ (h'.nd h.top).ty = (h.nd n).ty ∧ (h'.nd h.top).doc = (h.nd n).doc ∧ (h'.nd h.top).parent = (h.nd n).parent ∧
        (∀ p u v, (h.nd n).parent = some p → (h.nd p).ty = 1 ∨ (h.nd p).ty = 11 → (h.nd p).kids = u ++ n :: v → (h'.nd p).kids = u ++ n :: h.top :: v) ∧
        (∀ q, (h.nd n).parent ≠ some q → q ≠ h.top → (h'.nd q).kids = (h.nd q).kids) ∧ ∀ x, x ≠ n → x ≠ h.top → (h'.nd x).data = (h.nd x).data ∧ (h'.nd x).parent = (h.nd x).parent := by
      intro h1 a' b' P hl
      refine fin h1 P.par (P.links l1 ng (by rw [op]; exact p2)) (fun x => ⟨P.rest.data x, P.rest.ty x, P.rest.doc x⟩) (by rw [P.parent, if_pos rfl, hp]) ?_ ?_ ?_
      · intro p' u' v' e _ e'
        rw [hp] at e; cases e
        obtain ⟨rfl, rfl⟩ := uniq u' v' e'
        rw [P.lists, if_pos rfl, hl]
      · intro q hq e
        have : q ≠ p := by rintro rfl; exact hq hp
        rw [P.lists, if_neg this, wo, withNew_nd, if_neg e]
      · intro x _ e; rw [P.parent, if_neg e, withNew_nd, if_neg e]
    rw [hp]
    simp only [op]
    rw [if_pos mn, nx]
    cases v with
    | nil =>
      obtain ⟨h1, e1, P⟩ := ((appendLaw_proven (withNew h X) 1 p h.top w1 c11).2.1 PP ct).1
      simp only [List.head?_nil, e1, bnd_ok]
      exact hp ▸ use h1 _ _ P (by rw [wo, op, hk]; simp)
    | cons r v =>
      have nr : r ∉ u ++ [n] := by
        intro hm; rw [hk] at nd
        have nd' : ((u ++ [n]) ++ r :: v).Nodup := by simpa using nd
        exact (List.nodup_append.1 nd').2.2 r hm r (.head _) rfl
      obtain ⟨h1, e1, P⟩ := ((insertLaw_proven (withNew h X) 1 p h.top r w1 (.inl PP) c11).2 ct).2 (u ++ [n]) v (by rw [wo, op, hk]; simp) nr
      simp only [List.head?_cons, e1, bnd_ok]
      exact hp ▸ use h1 _ _ P (by simp)
end PyLean.TextLibs.Dom
