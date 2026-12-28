import PyLean.TextLibs.Dom.Tree

/-! What the tree operations do to the tree: the lists of children and the links between the nodes -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Dom

open PyLean PyLean.CoreLibs.Cli

/-! ### When the links of a tree agree -/

/-- The parents agree with the lists: a node that has a parent is in its list, once, and the children of a node have it as their parent. The text of an Attr is no child in this sense: minidom does not set its parentNode. -/
structure Par (h : H) : Prop where
  up : ∀ p c, (h.nd c).parent = some p → c ∈ (h.nd p).kids
  down : ∀ p c, (h.nd p).ty ≠ 2 → c ∈ (h.nd p).kids → (h.nd c).parent = some p
  nodup : ∀ p, (h.nd p).ty ≠ 2 → (h.nd p).kids.Nodup
  /-- The nodes of the classes that take no children have none. -/
  leaf : ∀ p, childTypes (h.nd p).ty = [] → (h.nd p).kids = []

/-- In the list `l`, with `q` before and `e` behind it, each node has the one before it as previousSibling and the one behind it as nextSibling. -/
def Chain (h : H) (q : Option Nat) : List Nat → Option Nat → Prop
  | [], _ => True
  | c :: r, e => (h.nd c).prev = q ∧ (h.nd c).next = r.head?.or e ∧ Chain h (some c) r e

/-- The siblings agree with the lists, and a node without a parent has none. -/
structure Links (h : H) : Prop where
  chain : ∀ p, (h.nd p).ty ≠ 2 → Chain h none (h.nd p).kids none
  free : ∀ c, (h.nd c).parent = none → (h.nd c).prev = none ∧ (h.nd c).next = none
  /-- Nobody has put a node into an Attr. -/
  noAttr : ∀ c p, (h.nd c).parent = some p → (h.nd p).ty ≠ 2

/-- Nothing but parentNode, childNodes, the siblings and the id caches differs; a cache is as before or empty. -/
def Rest (h h' : H) : Prop := h'.top = h.top ∧ ∀ n,
  h'.nd n = { h.nd n with parent := (h'.nd n).parent, prev := (h'.nd n).prev, next := (h'.nd n).next, kids := (h'.nd n).kids, cache := (h'.nd n).cache, stack := (h'.nd n).stack } ∧
  (((h'.nd n).cache = (h.nd n).cache ∧ (h'.nd n).stack = (h.nd n).stack) ∨ ((h'.nd n).cache = [] ∧ (h'.nd n).stack = none))

/-- The document whose id cache belongs to p -/
def docOf (h : H) (p : Nat) : Option Nat := if (h.nd p).ty = 9 then some p else (h.nd p).doc
/-- The id cache of p's document is empty. -/
def Emptied (h : H) (p : Nat) : Prop := ∀ d, docOf h p = some d → (h.nd d).cache = [] ∧ (h.nd d).stack = none

/-- The children of q when c has left its parent -/
def without (h : H) (c q : Nat) : List Nat := if (h.nd c).parent = some q then (h.nd q).kids.erase c else (h.nd q).kids

/-- c is the child of a Document and has a sibling: the case in which removeChild leaves the siblings as they are -/
def Gap (h : H) (c : Nat) : Prop := ∃ q, (h.nd c).parent = some q ∧ (h.nd q).ty = 9 ∧ (h.nd q).kids ≠ [c]

/-! ### Reading after an assignment -/
section reads
variable (h : H) (i j : Nat) (v : Option Nat) (l : List Nat)
@[simp] theorem sParent_parent : ((h.sParent i v).nd j).parent = if j = i then v else (h.nd j).parent := by simp only [H.sParent, upd_nd]; split <;> rfl
@[simp] theorem sParent_prev : ((h.sParent i v).nd j).prev = (h.nd j).prev := by simp only [H.sParent, upd_nd]; split <;> rfl
@[simp] theorem sParent_next : ((h.sParent i v).nd j).next = (h.nd j).next := by simp only [H.sParent, upd_nd]; split <;> rfl
@[simp] theorem sParent_kids : ((h.sParent i v).nd j).kids = (h.nd j).kids := by simp only [H.sParent, upd_nd]; split <;> rfl
@[simp] theorem sPrev_parent : ((h.sPrev i v).nd j).parent = (h.nd j).parent := by simp only [H.sPrev, upd_nd]; split <;> rfl
@[simp] theorem sPrev_prev : ((h.sPrev i v).nd j).prev = if j = i then v else (h.nd j).prev := by simp only [H.sPrev, upd_nd]; split <;> rfl
@[simp] theorem sPrev_next : ((h.sPrev i v).nd j).next = (h.nd j).next := by simp only [H.sPrev, upd_nd]; split <;> rfl
@[simp] theorem sPrev_kids : ((h.sPrev i v).nd j).kids = (h.nd j).kids := by simp only [H.sPrev, upd_nd]; split <;> rfl
@[simp] theorem sNext_parent : ((h.sNext i v).nd j).parent = (h.nd j).parent := by simp only [H.sNext, upd_nd]; split <;> rfl
@[simp] theorem sNext_prev : ((h.sNext i v).nd j).prev = (h.nd j).prev := by simp only [H.sNext, upd_nd]; split <;> rfl
@[simp] theorem sNext_next : ((h.sNext i v).nd j).next = if j = i then v else (h.nd j).next := by simp only [H.sNext, upd_nd]; split <;> rfl
@[simp] theorem sNext_kids : ((h.sNext i v).nd j).kids = (h.nd j).kids := by simp only [H.sNext, upd_nd]; split <;> rfl
@[simp] theorem sKids_parent : ((h.sKids i l).nd j).parent = (h.nd j).parent := by simp only [H.sKids, upd_nd]; split <;> rfl
@[simp] theorem sKids_prev : ((h.sKids i l).nd j).prev = (h.nd j).prev := by simp only [H.sKids, upd_nd]; split <;> rfl
@[simp] theorem sKids_next : ((h.sKids i l).nd j).next = (h.nd j).next := by simp only [H.sKids, upd_nd]; split <;> rfl
@[simp] theorem sKids_kids : ((h.sKids i l).nd j).kids = if j = i then l else (h.nd j).kids := by simp only [H.sKids, upd_nd]; split <;> rfl
@[simp] theorem sClear_parent : ((h.sClear i).nd j).parent = (h.nd j).parent := by simp only [H.sClear, upd_nd]; split <;> rfl
@[simp] theorem sClear_prev : ((h.sClear i).nd j).prev = (h.nd j).prev := by simp only [H.sClear, upd_nd]; split <;> rfl
@[simp] theorem sClear_next : ((h.sClear i).nd j).next = (h.nd j).next := by simp only [H.sClear, upd_nd]; split <;> rfl
@[simp] theorem sClear_kids : ((h.sClear i).nd j).kids = (h.nd j).kids := by simp only [H.sClear, upd_nd]; split <;> rfl
@[simp] theorem clearId_parent : ((clearId i h).nd j).parent = (h.nd j).parent := by
  unfold clearId; split
  · simp
  · split <;> simp
@[simp] theorem clearId_prev : ((clearId i h).nd j).prev = (h.nd j).prev := by
  unfold clearId; split
  · simp
  · split <;> simp
@[simp] theorem clearId_next : ((clearId i h).nd j).next = (h.nd j).next := by
  unfold clearId; split
  · simp
  · split <;> simp
@[simp] theorem clearId_kids : ((clearId i h).nd j).kids = (h.nd j).kids := by
  unfold clearId; split
  · simp
  · split <;> simp
@[simp] theorem oPrev_parent (o : Option Nat) : ((h.oPrev o v).nd j).parent = (h.nd j).parent := by cases o <;> simp [H.oPrev]
@[simp] theorem oPrev_prev (o : Option Nat) : ((h.oPrev o v).nd j).prev = if o = some j then v else (h.nd j).prev := by cases o <;> simp [H.oPrev, eq_comm]
@[simp] theorem oPrev_next (o : Option Nat) : ((h.oPrev o v).nd j).next = (h.nd j).next := by cases o <;> simp [H.oPrev]
@[simp] theorem oPrev_kids (o : Option Nat) : ((h.oPrev o v).nd j).kids = (h.nd j).kids := by cases o <;> simp [H.oPrev]
@[simp] theorem oNext_parent (o : Option Nat) : ((h.oNext o v).nd j).parent = (h.nd j).parent := by cases o <;> simp [H.oNext]
@[simp] theorem oNext_prev (o : Option Nat) : ((h.oNext o v).nd j).prev = (h.nd j).prev := by cases o <;> simp [H.oNext]
@[simp] theorem oNext_next (o : Option Nat) : ((h.oNext o v).nd j).next = if o = some j then v else (h.nd j).next := by cases o <;> simp [H.oNext, eq_comm]
@[simp] theorem oNext_kids (o : Option Nat) : ((h.oNext o v).nd j).kids = (h.nd j).kids := by cases o <;> simp [H.oNext]
@[simp] theorem clearIf_parent (b : Bool) : ((clearIf b i h).nd j).parent = (h.nd j).parent := by unfold clearIf; split <;> simp
@[simp] theorem clearIf_prev (b : Bool) : ((clearIf b i h).nd j).prev = (h.nd j).prev := by unfold clearIf; split <;> simp
@[simp] theorem clearIf_next (b : Bool) : ((clearIf b i h).nd j).next = (h.nd j).next := by unfold clearIf; split <;> simp
@[simp] theorem clearIf_kids (b : Bool) : ((clearIf b i h).nd j).kids = (h.nd j).kids := by unfold clearIf; split <;> simp
end reads

/-! ### `Rest` -/
theorem Rest.refl (h : H) : Rest h h := ⟨rfl, fun n => ⟨rfl, .inl ⟨rfl, rfl⟩⟩⟩
theorem Rest.trans {a b c : H} (h1 : Rest a b) (h2 : Rest b c) : Rest a c := by
  refine ⟨h2.1.trans h1.1, fun n => ?_⟩
  obtain ⟨a1, a2⟩ := h1.2 n
  obtain ⟨b1, b2⟩ := h2.2 n
  refine ⟨?_, ?_⟩
  · conv => lhs; rw [b1, a1]
  · rcases b2 with b2 | b2
    · rcases a2 with a2 | a2
      · exact .inl ⟨b2.1.trans a2.1, b2.2.trans a2.2⟩
      · exact .inr ⟨b2.1.trans a2.1, b2.2.trans a2.2⟩
    · exact .inr b2
theorem rest_upd (h : H) (i : Nat) (f : Nd → Nd)
    (hf : ∀ x, f x = { x with parent := (f x).parent, prev := (f x).prev, next := (f x).next, kids := (f x).kids, cache := (f x).cache, stack := (f x).stack })
    (hc : ∀ x, ((f x).cache = x.cache ∧ (f x).stack = x.stack) ∨ ((f x).cache = [] ∧ (f x).stack = none)) : Rest h (h.upd i f) := by
  refine ⟨rfl, fun n => ?_⟩
  rw [upd_nd]
  split
  · exact ⟨hf _, hc _⟩
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
theorem rest_sParent (h : H) (i : Nat) (v) : Rest h (h.sParent i v) := rest_upd _ _ _ (fun _ => rfl) (fun _ => .inl ⟨rfl, rfl⟩)
theorem rest_sPrev (h : H) (i : Nat) (v) : Rest h (h.sPrev i v) := rest_upd _ _ _ (fun _ => rfl) (fun _ => .inl ⟨rfl, rfl⟩)
theorem rest_sNext (h : H) (i : Nat) (v) : Rest h (h.sNext i v) := rest_upd _ _ _ (fun _ => rfl) (fun _ => .inl ⟨rfl, rfl⟩)
theorem rest_sKids (h : H) (i : Nat) (v) : Rest h (h.sKids i v) := rest_upd _ _ _ (fun _ => rfl) (fun _ => .inl ⟨rfl, rfl⟩)
theorem rest_sClear (h : H) (i : Nat) : Rest h (h.sClear i) := rest_upd _ _ _ (fun _ => rfl) (fun _ => .inr ⟨rfl, rfl⟩)
theorem rest_clearId (h : H) (i : Nat) : Rest h (clearId i h) := by
  unfold clearId; split
  · exact rest_sClear _ _
  · split
    · exact rest_sClear _ _
    · exact .refl _
theorem rest_oPrev (h : H) (o : Option Nat) (v) : Rest h (h.oPrev o v) := by
  cases o
  · exact .refl _
  · exact rest_sPrev _ _ _
theorem rest_oNext (h : H) (o : Option Nat) (v) : Rest h (h.oNext o v) := by
  cases o
  · exact .refl _
  · exact rest_sNext _ _ _
theorem rest_clearIf (h : H) (b : Bool) (p : Nat) : Rest h (clearIf b p h) := by
  unfold clearIf; split
  · exact rest_clearId _ _
  · exact .refl _
theorem Rest.ty {a b : H} (h : Rest a b) (n : Nat) : (b.nd n).ty = (a.nd n).ty := by rw [(h.2 n).1]
theorem Rest.name {a b : H} (h : Rest a b) (n : Nat) : (b.nd n).name = (a.nd n).name := by rw [(h.2 n).1]
theorem Rest.data {a b : H} (h : Rest a b) (n : Nat) : (b.nd n).data = (a.nd n).data := by rw [(h.2 n).1]
theorem Rest.doc {a b : H} (h : Rest a b) (n : Nat) : (b.nd n).doc = (a.nd n).doc := by rw [(h.2 n).1]
theorem Rest.docOf {a b : H} (h : Rest a b) (n : Nat) : docOf b n = docOf a n := by unfold Dom.docOf; rw [h.ty, h.doc]
theorem Rest.emptied {a b : H} (h : Rest a b) {n : Nat} (e : Emptied a n) : Emptied b n := by
  intro d hd
  rw [h.docOf] at hd
  have := e d hd
  rcases (h.2 d).2 with ⟨h1, h2⟩ | h1
  · exact ⟨h1.trans this.1, h2.trans this.2⟩
  · exact h1
theorem emptied_clear (h : H) (p : Nat) : Emptied (clearId p h) p := by
  intro d hd
  rw [(rest_clearId h p).docOf] at hd
  unfold docOf at hd
  unfold clearId
  split at hd
  · next e => cases hd; rw [if_pos e]; simp [H.sClear, upd_nd]
  · next e => rw [if_neg e, hd]; simp [H.sClear, upd_nd]

/-! ### Chains -/
theorem chain_split (h : H) (a b : List Nat) (q e : Option Nat) : Chain h q (a ++ b) e ↔ Chain h q a (b.head?.or e) ∧ Chain h (a.getLast?.or q) b e := by
  induction a generalizing q with
  | nil => simp [Chain]
  | cons x r ih =>
    simp only [List.cons_append, Chain, ih]
    have h1 : (r ++ b).head?.or e = r.head?.or (b.head?.or e) := by cases r <;> simp
    have h2 : (x :: r).getLast?.or q = r.getLast?.or (some x) := by cases r <;> simp [List.getLast?_cons]
    rw [h1, h2]
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨a, b, c⟩, d⟩
    · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, b, c, d⟩
theorem chain_same (h h' : H) (l : List Nat) (q e : Option Nat) (hl : ∀ x ∈ l, (h'.nd x).prev = (h.nd x).prev ∧ (h'.nd x).next = (h.nd x).next) (c : Chain h q l e) : Chain h' q l e := by
  induction l generalizing q with
  | nil => trivial
  | cons x r ih =>
    obtain ⟨c1, c2, c3⟩ := c
    have := hl x (.head _)
    exact ⟨this.1.trans c1, this.2.trans c2, ih _ (fun y hy => hl y (.tail _ hy)) c3⟩
/-- The end behind a list moves: only the last node changes its nextSibling. -/
theorem chain_end (h h' : H) (l : List Nat) (q e e' : Option Nat) (nd : l.Nodup)
    (h1 : ∀ x ∈ l, (h'.nd x).prev = (h.nd x).prev) (h2 : ∀ x ∈ l, (h'.nd x).next = if l.getLast? = some x then e' else (h.nd x).next)
    (c : Chain h q l e) : Chain h' q l e' := by
  induction l generalizing q with
  | nil => trivial
  | cons x r ih =>
    obtain ⟨c1, c2, c3⟩ := c
    rw [List.nodup_cons] at nd
    refine ⟨(h1 x (.head _)).trans c1, ?_, ih _ nd.2 (fun y hy => h1 y (.tail _ hy)) (fun y hy => ?_) c3⟩
    · rw [h2 x (.head _)]
      cases r with
      | nil => simp
      | cons y r =>
        have : (x :: y :: r).getLast? ≠ some x := by
          rw [List.getLast?_cons_cons]; intro e; exact nd.1 (List.mem_of_getLast? e)
        rw [if_neg this, c2]; simp
    · rw [h2 y (.tail _ hy)]
      cases r with
      | nil => cases hy
      | cons z r => rw [List.getLast?_cons_cons]
/-- The end before a list moves: only the first node changes its previousSibling. -/
theorem chain_start (h h' : H) (l : List Nat) (q q' e : Option Nat) (nd : l.Nodup)
    (h1 : ∀ x ∈ l, (h'.nd x).next = (h.nd x).next) (h2 : ∀ x ∈ l, (h'.nd x).prev = if l.head? = some x then q' else (h.nd x).prev)
    (c : Chain h q l e) : Chain h' q' l e := by
  cases l with
  | nil => trivial
  | cons x r =>
    obtain ⟨c1, c2, c3⟩ := c
    rw [List.nodup_cons] at nd
    refine ⟨by rw [h2 x (.head _)]; simp, (h1 x (.head _)).trans c2, chain_same h h' r _ _ (fun y hy => ⟨?_, h1 y (.tail _ hy)⟩) c3⟩
    rw [h2 y (.tail _ hy), if_neg]
    simp only [List.head?_cons, Option.some.injEq]
    rintro rfl; exact nd.1 hy
theorem head_ne (l : List Nat) (x : Nat) (h : x ∉ l) : l.head? ≠ some x := fun e => h (List.mem_of_head? e)
theorem last_ne (l : List Nat) (x : Nat) (h : x ∉ l) : l.getLast? ≠ some x := fun e => h (List.mem_of_getLast? e)
/-- The middle of a list is replaced by nothing or by one node. -/
theorem splice (h h' : H) (a m m' b : List Nat) (nd : (a ++ b).Nodup) (hm : ∀ y, m' = [y] → y ∉ a ++ b) (hl : m' = [] ∨ ∃ y, m' = [y])
    (c : Chain h none (a ++ m ++ b) none)
    (ha1 : ∀ x ∈ a, (h'.nd x).prev = (h.nd x).prev) (ha2 : ∀ x ∈ a, (h'.nd x).next = if a.getLast? = some x then m'.head?.or b.head? else (h.nd x).next)
    (hb1 : ∀ x ∈ b, (h'.nd x).next = (h.nd x).next) (hb2 : ∀ x ∈ b, (h'.nd x).prev = if b.head? = some x then m'.head?.or a.getLast? else (h.nd x).prev)
    (hy : ∀ y, m' = [y] → (h'.nd y).prev = a.getLast? ∧ (h'.nd y).next = b.head?) : Chain h' none (a ++ m' ++ b) none := by
  rw [List.append_assoc, chain_split] at c ⊢
  rw [chain_split] at c ⊢
  have na := (List.nodup_append.1 nd).1
  have nb := (List.nodup_append.1 nd).2.1
  have e1 : (m' ++ b).head? = m'.head?.or b.head? := by cases m' <;> simp
  refine ⟨?_, ?_, ?_⟩
  · refine chain_end h h' a _ _ _ na ha1 (fun x hx => ?_) c.1
    rw [ha2 x hx, e1]; simp
  · rcases hl with rfl | ⟨y, rfl⟩
    · trivial
    · have := hy y rfl
      exact ⟨by rw [this.1]; simp, by rw [this.2]; simp, trivial⟩
  · refine chain_start h h' b _ _ _ nb hb1 (fun x hx => ?_) c.2.2
    rw [hb2 x hx]
    congr 1
    rcases hl with rfl | ⟨y, rfl⟩ <;> simp

/-! ### `Node.removeChild` -/

theorem erase_split (l : List Nat) (c : Nat) (hc : c ∈ l) : ∃ a b, l = a ++ c :: b ∧ c ∉ a ∧ l.erase c = a ++ b := by
  obtain ⟨a, b, h1, h2, h3⟩ := List.exists_erase_eq hc
  exact ⟨a, b, h2, h1, h3⟩

/-- The heap that `Node.removeChild` leaves, when c is a child -/
def cutHeap (p c : Nat) (h : H) : H := (nodeRemove p c h).2
theorem nodeRemove_ok (p c : Nat) (h : H) (hc : c ∈ (h.nd p).kids) : nodeRemove p c h = (.ok c, cutHeap p c h) := by
  unfold cutHeap nodeRemove
  rw [if_neg (by simpa using hc)]
theorem cut_kids (p c : Nat) (h : H) (hc : c ∈ (h.nd p).kids) (q : Nat) : ((cutHeap p c h).nd q).kids = if q = p then (h.nd p).kids.erase c else (h.nd q).kids := by
  unfold cutHeap nodeRemove
  rw [if_neg (by simpa using hc)]
  simp
theorem cut_parent (p c : Nat) (h : H) (hc : c ∈ (h.nd p).kids) (x : Nat) : ((cutHeap p c h).nd x).parent = if x = c then none else (h.nd x).parent := by
  unfold cutHeap nodeRemove
  rw [if_neg (by simpa using hc)]
  simp
theorem cut_rest (p c : Nat) (h : H) (hc : c ∈ (h.nd p).kids) : Rest h (cutHeap p c h) := by
  unfold cutHeap nodeRemove
  rw [if_neg (by simpa using hc)]
  dsimp only
  exact ((((((rest_sKids _ _ _).trans (rest_oPrev _ _ _)).trans (rest_oNext _ _ _)).trans (rest_sNext _ _ _)).trans (rest_sPrev _ _ _)).trans (rest_clearIf _ _ _)).trans (rest_sParent _ _ _)
/-- The siblings after a removal, when c is not its own sibling -/
theorem cut_links (p c : Nat) (h : H) (hc : c ∈ (h.nd p).kids) (h1 : (h.nd c).next ≠ some c) (h2 : (h.nd c).prev ≠ some c) (x : Nat) :
    ((cutHeap p c h).nd x).prev = (if x = c then none else if (h.nd c).next = some x then (h.nd c).prev else (h.nd x).prev) ∧
    ((cutHeap p c h).nd x).next = (if x = c then none else if (h.nd c).prev = some x then (h.nd c).next else (h.nd x).next) := by
  unfold cutHeap nodeRemove
  rw [if_neg (by simpa using hc)]
  by_cases hx : x = c
  · subst hx; simp
  · simp [hx, h1, h2]

/-! ### A node leaves its parent -/

/-- The parents and lists when c has left its parent -/
structure Taken (h h' : H) (c : Nat) : Prop where
  parent : ∀ x, (h'.nd x).parent = if x = c then none else (h.nd x).parent
  kids : ∀ q, (h'.nd q).kids = without h c q
  rest : Rest h h'
theorem Taken.par {h h' : H} {c : Nat} (t : Taken h h' c) (w : Par h) : Par h' := by
  refine ⟨fun p x hx => ?_, fun p x hp hx => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [t.parent] at hx
    by_cases e : x = c
    · simp [e] at hx
    · rw [if_neg e] at hx
      have := w.up p x hx
      rw [t.kids]; unfold without; split
      · exact (List.mem_erase_of_ne e).2 this
      · exact this
  · rw [t.rest.ty] at hp
    rw [t.kids] at hx; unfold without at hx
    rw [t.parent]
    split at hx
    · next hq =>
      have := (w.nodup p hp).mem_erase_iff.1 hx
      rw [if_neg this.1]; exact w.down p x hp this.2
    · next hq =>
      have := w.down p x hp hx
      rw [if_neg (by rintro rfl; exact hq this)]; exact this
  · rw [t.rest.ty] at hp
    rw [t.kids]; unfold without; split
    · exact (w.nodup p hp).erase _
    · exact w.nodup p hp
  · rw [t.rest.ty] at hp
    rw [t.kids]; unfold without; rw [w.leaf p hp]; split <;> rfl
theorem Taken.nokid {h h' : H} {c : Nat} (t : Taken h h' c) (w : Par h) (p : Nat) (hp : (h.nd p).ty ≠ 2) : c ∉ (h'.nd p).kids := by
  intro hx
  have := (t.par w).down p c (by rw [t.rest.ty]; exact hp) hx
  rw [t.parent, if_pos rfl] at this; cases this

theorem chain_mid {h : H} {a b : List Nat} {c : Nat} (hc : Chain h none (a ++ c :: b) none) : (h.nd c).prev = a.getLast? ∧ (h.nd c).next = b.head? := by
  rw [chain_split] at hc
  exact ⟨by rw [hc.2.1]; simp, by rw [hc.2.2.1]; simp⟩
theorem links_cut (p c : Nat) (h : H) (hc : (h.nd c).parent = some p) (w : Par h) (l : Links h) : Links (cutHeap p c h) := by
  have hm := w.up p c hc
  have hp := l.noAttr c p hc
  obtain ⟨a, b, e, ha, he⟩ := erase_split _ _ hm
  have nd := w.nodup p hp
  have ch := l.chain p hp
  rw [e] at nd ch
  obtain ⟨h1, h2⟩ := chain_mid ch
  have nd2 : (a ++ b).Nodup := nd.sublist (List.Sublist.append_left (List.sublist_cons_self _ _) _)
  have ncb : c ∉ b := (List.nodup_cons.1 (List.nodup_append.1 nd).2.1).1
  have L := cut_links p c h hm (by rw [h2]; exact head_ne _ _ ncb) (by rw [h1]; exact last_ne _ _ ha)
  have K := cut_kids p c h hm
  have P := cut_parent p c h hm
  have Rt := cut_rest p c h hm
  refine ⟨fun q hq => ?_, fun x hx => ?_, fun x q hx => ?_⟩
  · rw [Rt.ty] at hq
    rw [K]
    by_cases hqp : q = p
    · rw [if_pos hqp, he]
      have := splice h (cutHeap p c h) a [c] [] b nd2 (by simp) (.inl rfl) (by simpa using ch)
        (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (by simp)
      · simpa using this
      · have hxc : x ≠ c := fun e => ha (e ▸ hx)
        have : x ∉ b := fun hb => (List.nodup_append.1 nd2).2.2 x hx x hb rfl
        rw [(L x).1, if_neg hxc, h2, if_neg (head_ne _ _ this)]
      · have hxc : x ≠ c := fun e => ha (e ▸ hx)
        rw [(L x).2, if_neg hxc, h1, h2]; simp
      · have hxc : x ≠ c := fun e => ncb (e ▸ hx)
        have : x ∉ a := fun hb => (List.nodup_append.1 nd2).2.2 x hb x hx rfl
        rw [(L x).2, if_neg hxc, h1, if_neg (last_ne _ _ this)]
      · have hxc : x ≠ c := fun e => ncb (e ▸ hx)
        rw [(L x).1, if_neg hxc, h1, h2]; simp
    · rw [if_neg hqp]
      refine chain_same h _ _ _ _ (fun x hx => ?_) (l.chain q hq)
      have px := w.down q x hq hx
      have hxc : x ≠ c := by rintro rfl; rw [hc] at px; exact hqp (Option.some.inj px).symm
      have out : ∀ y ∈ a ++ c :: b, x ≠ y := by
        rintro y hy rfl
        have := w.down p x hp (e ▸ hy)
        rw [px] at this; exact hqp (Option.some.inj this)
      have o1 : b.head? ≠ some x := head_ne _ _ fun hb => out x (by simp [hb]) rfl
      have o2 : a.getLast? ≠ some x := last_ne _ _ fun hb => out x (by simp [hb]) rfl
      rw [(L x).1, (L x).2, if_neg hxc, if_neg hxc, h1, h2, if_neg o1, if_neg o2]; exact ⟨rfl, rfl⟩
  · rw [P] at hx
    rw [(L x).1, (L x).2]
    by_cases hxc : x = c
    · simp [hxc]
    · rw [if_neg hxc] at hx
      have o : x ∉ a ++ c :: b := fun hy => by rw [w.down p x hp (e ▸ hy)] at hx; cases hx
      have o1 : b.head? ≠ some x := head_ne _ _ fun hb => o (by simp [hb])
      have o2 : a.getLast? ≠ some x := last_ne _ _ fun hb => o (by simp [hb])
      rw [if_neg hxc, if_neg hxc, h1, h2, if_neg o1, if_neg o2]; exact l.free x hx
  · rw [P] at hx
    rw [Rt.ty]
    by_cases hxc : x = c
    · simp [hxc] at hx
    · rw [if_neg hxc] at hx; exact l.noAttr x q hx

/-- The heap that `Document.removeChild` leaves, when c is a child: the siblings of c still point to it. -/
def docHeap (p c : Nat) (h : H) : H := (((h.sKids p ((h.nd p).kids.erase c)).sNext c none).sPrev c none).sParent c none
theorem docRemove_ok (p c : Nat) (h : H) (hc : c ∈ (h.nd p).kids) (nd : (h.nd p).kids.Nodup) : docRemove p c h = (.ok c, docHeap p c h) := by
  unfold docRemove
  rw [if_neg (by simpa using hc)]
  dsimp only
  rw [if_neg]
  · rfl
  · intro e
    have := List.mem_of_find?_eq_some e
    simp [nd.mem_erase_iff] at this
theorem doc_rest (p c : Nat) (h : H) : Rest h (docHeap p c h) :=
  (((rest_sKids _ _ _).trans (rest_sNext _ _ _)).trans (rest_sPrev _ _ _)).trans (rest_sParent _ _ _)

/-- `leave` never raises, and what it leaves -/
theorem leave_ok (c : Nat) (h : H) (w : Par h) : ∃ h', leave c h = (.ok (), h') ∧ Taken h h' c ∧ (Links h → ¬ Gap h c → Links h') := by
  unfold leave
  cases e : (h.nd c).parent with
  | none =>
    refine ⟨h, rfl, ⟨fun x => ?_, fun q => ?_, .refl _⟩, fun l _ => l⟩
    · by_cases hx : x = c <;> simp [hx, e]
    · unfold without; simp [e]
  | some q =>
    have hm := w.up q c e
    have hl : childTypes (h.nd q).ty ≠ [] := fun hl => by rw [w.leaf q hl] at hm; cases hm
    have n1 : childless (h.nd q).ty = false := by
      cases hh : childless (h.nd q).ty with
      | false => rfl
      | true =>
        exfalso; apply hl
        simp only [childless, Bool.or_eq_true, beq_iff_eq] at hh
        rcases hh with ((((h1 | h1) | h1) | h1) | h1) | h1 <;> rw [h1] <;> rfl
    have n2 : (h.nd q).ty ≠ 6 := fun h1 => hl (by rw [h1]; rfl)
    simp only [removeChild]
    by_cases n3 : (h.nd q).ty = 9
    · have nd := w.nodup q (by rw [n3]; decide)
      rw [if_pos n3, docRemove_ok q c h hm nd]
      refine ⟨_, rfl, ⟨fun x => by simp [docHeap], fun r => ?_, doc_rest q c h⟩, fun l g => ?_⟩
      · unfold without docHeap
        by_cases hr : r = q
        · simp [hr, e]
        · have : ¬ q = r := fun e => hr e.symm
          simp [hr, e, this]
      · have hk : (h.nd q).kids = [c] := Decidable.by_contra fun hk => g ⟨q, e, n3, hk⟩
        have ec : (([c] : List Nat).erase c) = [] := by simp
        refine ⟨fun r hr => ?_, fun x hx => ?_, fun x r hx => ?_⟩
        · rw [(doc_rest q c h).ty] at hr
          have hkr : ((docHeap q c h).nd r).kids = if r = q then [] else (h.nd r).kids := by simp only [docHeap, sParent_kids, sPrev_kids, sNext_kids, sKids_kids, hk, ec]
          rw [hkr]; split
          · trivial
          · next hrq =>
            refine chain_same h _ _ _ _ (fun x hx => ?_) (l.chain r hr)
            have : x ≠ c := by rintro rfl; have := w.down r x hr hx; rw [e] at this; exact hrq (Option.some.inj this).symm
            simp [docHeap, this]
        · by_cases hxc : x = c
          · simp [docHeap, hxc]
          · have : (h.nd x).parent = none := by simpa [docHeap, hxc] using hx
            simpa [docHeap, hxc] using l.free x this
        · rw [(doc_rest q c h).ty]
          by_cases hxc : x = c
          · simp [docHeap, hxc] at hx
          · exact l.noAttr x r (by simpa [docHeap, hxc] using hx)
    · rw [if_neg n3, n1, if_neg (by simp), if_neg n2, nodeRemove_ok q c h hm]
      refine ⟨_, rfl, ⟨cut_parent q c h hm, fun r => ?_, cut_rest q c h hm⟩, fun l _ => links_cut q c h e w l⟩
      rw [cut_kids q c h hm]; unfold without
      by_cases hr : r = q
      · simp [hr, e]
      · have : ¬ q = r := fun e => hr e.symm
        simp [hr, e, this]

/-! ### A node without a parent is put into a list -/
structure Put (h h' : H) (p c : Nat) (a b : List Nat) : Prop where
  parent : ∀ x, (h'.nd x).parent = if x = c then some p else (h.nd x).parent
  kids : ∀ q, (h'.nd q).kids = if q = p then a ++ c :: b else (h.nd q).kids
  ty : ∀ n, (h'.nd n).ty = (h.nd n).ty
theorem Put.par {h h' : H} {p c : Nat} {a b : List Nat} (t : Put h h' p c a b) (w : Par h) (hk : (h.nd p).kids = a ++ b)
    (hc : (h.nd c).parent = none) (hty : childTypes (h.nd p).ty ≠ []) : Par h' := by
  have hcp : (h.nd p).ty ≠ 2 → c ∉ a ++ b := fun hp hx => by have := w.down p c hp (hk ▸ hx); rw [hc] at this; cases this
  refine ⟨fun q x hx => ?_, fun q x hq hx => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [t.parent] at hx
    rw [t.kids]
    by_cases e : x = c
    · rw [if_pos e] at hx; cases hx; simp [e]
    · rw [if_neg e] at hx
      have := w.up q x hx
      split
      · next hqp => subst hqp; rw [hk] at this; simp only [List.mem_append, List.mem_cons] at this ⊢; rcases this with h1 | h1 <;> simp [h1]
      · exact this
  · rw [t.ty] at hq
    rw [t.kids] at hx
    rw [t.parent]
    by_cases e : x = c
    · subst e
      rw [if_pos rfl]
      split at hx
      · next hqp => rw [hqp]
      · have := w.down q x hq hx; rw [hc] at this; cases this
    · rw [if_neg e]
      split at hx
      · next hqp =>
        subst hqp
        refine w.down q x hq (hk ▸ ?_)
        simp only [List.mem_append, List.mem_cons, e, false_or] at hx ⊢; exact hx
      · exact w.down q x hq hx
  · rw [t.ty] at hq
    rw [t.kids]
    split
    · next hqp =>
      subst hqp
      have := w.nodup q hq
      rw [hk] at this
      exact (List.perm_middle.nodup_iff).2 (List.nodup_cons.2 ⟨hcp hq, this⟩)
    · exact w.nodup q hq
  · rw [t.ty] at hq
    rw [t.kids]
    split
    · next hqp => subst hqp; exact absurd hq hty
    · exact w.leaf q hq
theorem Put.links {h h' : H} {p c : Nat} {a b : List Nat} (t : Put h h' p c a b) (w : Par h) (l : Links h) (hk : (h.nd p).kids = a ++ b)
    (hc : (h.nd c).parent = none) (hp : (h.nd p).ty ≠ 2)
    (h1 : ∀ x, (h'.nd x).prev = if x = c then a.getLast? else if b.head? = some x then some c else (h.nd x).prev)
    (h2 : ∀ x, (h'.nd x).next = if x = c then b.head? else if a.getLast? = some x then some c else (h.nd x).next) : Links h' := by
  have nd := w.nodup p hp
  rw [hk] at nd
  have hcp : c ∉ a ++ b := fun hx => by have := w.down p c hp (hk ▸ hx); rw [hc] at this; cases this
  have hca : c ∉ a := fun h => hcp (List.mem_append_left _ h)
  have hcb : c ∉ b := fun h => hcp (List.mem_append_right _ h)
  refine ⟨fun q hq => ?_, fun x hx => ?_, fun x q hx => ?_⟩
  · rw [t.ty] at hq
    rw [t.kids]
    by_cases hqp : q = p
    · rw [if_pos hqp]
      have := splice h h' a [] [c] b nd (by simpa using hcp) (.inr ⟨c, rfl⟩) (by simpa [hk] using l.chain p hp)
        (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (by simp [h1, h2])
      · simpa using this
      · have hxc : x ≠ c := fun e => hca (e ▸ hx)
        have : x ∉ b := fun hb => (List.nodup_append.1 nd).2.2 x hx x hb rfl
        rw [h1, if_neg hxc, if_neg (head_ne _ _ this)]
      · have hxc : x ≠ c := fun e => hca (e ▸ hx)
        rw [h2, if_neg hxc]; simp
      · have hxc : x ≠ c := fun e => hcb (e ▸ hx)
        have : x ∉ a := fun hb => (List.nodup_append.1 nd).2.2 x hb x hx rfl
        rw [h2, if_neg hxc, if_neg (last_ne _ _ this)]
      · have hxc : x ≠ c := fun e => hcb (e ▸ hx)
        rw [h1, if_neg hxc]; simp
    · rw [if_neg hqp]
      refine chain_same h _ _ _ _ (fun x hx => ?_) (l.chain q hq)
      have px := w.down q x hq hx
      have hxc : x ≠ c := by rintro rfl; rw [hc] at px; cases px
      have out : x ∉ a ++ b := fun hy => by
        have := w.down p x hp (hk ▸ hy)
        rw [px] at this; exact hqp (Option.some.inj this)
      rw [h1, h2, if_neg hxc, if_neg hxc, if_neg (head_ne _ _ fun hb => out (by simp [hb])), if_neg (last_ne _ _ fun hb => out (by simp [hb]))]
      exact ⟨rfl, rfl⟩
  · rw [t.parent] at hx
    by_cases hxc : x = c
    · simp [hxc] at hx
    · rw [if_neg hxc] at hx
      have out : x ∉ a ++ b := fun hy => by rw [w.down p x hp (hk ▸ hy)] at hx; cases hx
      rw [h1, h2, if_neg hxc, if_neg hxc, if_neg (head_ne _ _ fun hb => out (by simp [hb])), if_neg (last_ne _ _ fun hb => out (by simp [hb]))]
      exact l.free x hx
  · rw [t.ty]
    rw [t.parent] at hx
    by_cases hxc : x = c
    · rw [if_pos hxc] at hx; cases hx; exact hp
    · rw [if_neg hxc] at hx; exact l.noAttr x q hx
end PyLean.TextLibs.Dom
