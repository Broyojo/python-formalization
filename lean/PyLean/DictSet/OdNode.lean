import PyLean.DictSet.OdObj

/-!
The list of nodes of an `OrderedDict` and its table `od_fast_nodes` (Objects/odictobject.c, CPython 3.15.2): `_odict_resize`
(:561-594), `_odict_get_index` (:598-615), `_odict_add_head` (:653-664), `_odict_add_tail` (:667-678), `_odict_add_new_node`
(:682-716), `_odict_remove_node` (:727-743), `_odict_clear_node` (:762-792), `_odict_clear_nodes` (:795-813), `_odict_keys_equal`
(:819-863).

`OdF` has the fields of the C object and of its nodes: a node is an address, and `next` and `prev` are pointers, which are written
one after the other as in C. The dict, the keys and everything else are in a state of any type, and a lookup, a `==` and a
finalizer are any function of it, as in OdObj.lean.

Limits, which hold for all statements here:
* Whether a node is still allocated when a loop reads its `next` after Python code ran (:577-586, :805-811, :855-860), is no claim.
* A table is a function of the index: that an index is less than `od_fast_nodes_size` is no claim.
* `PyMem_Free` and references to a key that is held elsewhere have no effect here.
-/

namespace PyLean.DictSet.OdObj

open PyLean PyLean.JsonMod PyLean.JsonMod.Any
open PyLean.JsonMod.DecObj (JM Exn Out Then raise lift bind_run pure_run raise_run ite_run)

/-- The fields of a `PyODictObject` and of the nodes. `sentinel` is `od_resize_sentinel`, a pointer to a keys object. -/
structure OdF (O N K : Type) where
  first : Option N
  last : Option N
  next : N → Option N
  prev : N → Option N
  key : N → O
  hash : N → Int
  fast : Nat → Option N
  fastSize : Nat
  sentinel : Option K
  state : Nat

/-- `od->od_state++` of a `size_t`. -/
def bump (n : Nat) : Nat := (n + 1) % 2 ^ 64

/-- `f` with another value at `a`. -/
def upd {α β : Type} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β := fun x => if x = a then b else f x

section
variable {α β : Type} [DecidableEq α]
@[simp] theorem upd_same (f : α → β) (a : α) (b : β) : upd f a b a = b := by simp [upd]
@[simp] theorem upd_ne (f : α → β) {a x : α} (b : β) (h : x ≠ a) : upd f a b x = f x := by simp [upd, h]
end

section
variable {σ O N K : Type} [DecidableEq N]

/-! ### The three functions that change pointers only -/

/-- `_odict_add_head(od, node)`. -/
def addHead (n : N) (od : OdF O N K) : OdF O N K :=
  let od := { od with prev := upd od.prev n none }
  let od := { od with next := upd od.next n od.first }
  let od := match od.first with
    | none => { od with last := some n }
    | some f => { od with prev := upd od.prev f (some n) }
  let od := { od with first := some n }
  { od with state := bump od.state }

/-- `_odict_add_tail(od, node)`. -/
def addTail (n : N) (od : OdF O N K) : OdF O N K :=
  let od := { od with prev := upd od.prev n od.last }
  let od := { od with next := upd od.next n none }
  let od := match od.last with
    | none => { od with first := some n }
    | some l => { od with next := upd od.next l (some n) }
  let od := { od with last := some n }
  { od with state := bump od.state }

/-- `_odict_remove_node(od, node)`. -/
def removeNode (n : N) (od : OdF O N K) : OdF O N K :=
  let od := if od.first = some n then { od with first := od.next n } else match od.prev n with
    | some p => { od with next := upd od.next p (od.next n) }
    | none => od
  let od := if od.last = some n then { od with last := od.prev n } else match od.next n with
    | some q => { od with prev := upd od.prev q (od.prev n) }
    | none => od
  let od := { od with prev := upd od.prev n none }
  let od := { od with next := upd od.next n none }
  { od with state := bump od.state }

/-- The nodes `l` are linked both ways, with `p` before them and `q` after them. -/
def Seg (od : OdF O N K) (p : Option N) : List N → Option N → Prop
  | [], _ => True
  | n :: t, q => od.prev n = p ∧ od.next n = t.head?.or q ∧ Seg od (some n) t q

/-- `l` is the list of the od, from `od_first` to `od_last`: a type invariant between two calls of these functions. -/
structure Lists (od : OdF O N K) (l : List N) : Prop where
  first : od.first = l.head?
  last : od.last = l.getLast?
  seg : Seg od none l none
  nodup : l.Nodup

/-- Nothing but pointers of `touched` nodes, the two ends and `od_state`, which counts one more, is different in `od'`. -/
structure Relinked (touched : List N) (od od' : OdF O N K) : Prop where
  next : ∀ m, m ∉ touched → od'.next m = od.next m
  prev : ∀ m, m ∉ touched → od'.prev m = od.prev m
  key : od'.key = od.key
  hash : od'.hash = od.hash
  fast : od'.fast = od.fast
  fastSize : od'.fastSize = od.fastSize
  sentinel : od'.sentinel = od.sentinel
  state : od'.state = bump od.state

/-- What `f(od, node)` does for a node that is not in the list `l`: the list is `l'` then, and nothing else changes. -/
def Links (place : ∀ {N : Type}, N → List N → List N) (f : ∀ {O N K : Type} [DecidableEq N], N → OdF O N K → OdF O N K) : Prop :=
  ∀ (O N K : Type) [DecidableEq N] (od : OdF O N K) (l : List N) (n : N), Lists od l → n ∉ l →
    Lists (f n od) (place n l) ∧ Relinked (n :: l) od (f n od)

/-- `_odict_add_head` puts a node that is not in the list before the first one, `_odict_add_tail` after the last one. -/
def AddHeadIs := Links fun n l => n :: l
def AddTailIs := Links fun n l => l ++ [n]

/-- `_odict_remove_node` takes a node out of the list, wherever it is, and leaves it with two NULL pointers; the others keep their
order. For a node that is not in the list and has two NULL pointers, as after a first call, only `od_state` changes. -/
def RemoveNodeIs (f : ∀ {O N K : Type} [DecidableEq N], N → OdF O N K → OdF O N K) : Prop :=
  ∀ (O N K : Type) [DecidableEq N] (od : OdF O N K) (n : N),
    (∀ a b, Lists od (a ++ n :: b) → Lists (f n od) (a ++ b) ∧ (f n od).next n = none ∧ (f n od).prev n = none ∧
      Relinked (a ++ n :: b) od (f n od)) ∧
    (∀ l, Lists od l → n ∉ l → od.next n = none → od.prev n = none → f n od = { od with state := bump od.state })

omit [DecidableEq N] in
theorem seg_append (od : OdF O N K) : ∀ (a b : List N) (p q : Option N),
    Seg od p (a ++ b) q ↔ Seg od p a (b.head?.or q) ∧ Seg od (a.getLast?.or p) b q
  | [], b, p, q => by simp [Seg]
  | x :: a, b, p, q => by
    have ih := seg_append od a b (some x) q
    have h1 : ((a ++ b).head?.or q) = a.head?.or (b.head?.or q) := by cases a <;> simp
    have h2 : ((x :: a).getLast?.or p) = a.getLast?.or (some x) := by
      cases a with
      | nil => simp
      | cons y a => simp [List.getLast?_cons]
    simp only [List.cons_append, Seg, ih, h1, h2, and_assoc]

omit [DecidableEq N] in
/-- Only the pointers of its nodes make a segment. -/
theorem seg_congr {od od' : OdF O N K} : ∀ {l : List N} {p q : Option N}, (∀ m ∈ l, od'.next m = od.next m) →
    (∀ m ∈ l, od'.prev m = od.prev m) → Seg od p l q → Seg od' p l q
  | [], _, _, _, _, _ => trivial
  | n :: t, p, q, h1, h2, h => by
    refine ⟨by rw [h2 n (by simp)]; exact h.1, by rw [h1 n (by simp)]; exact h.2.1, ?_⟩
    exact seg_congr (fun m hm => h1 m (by simp [hm])) (fun m hm => h2 m (by simp [hm])) h.2.2

omit [DecidableEq N] in
theorem seg_at {od od' : OdF O N K} : ∀ {l : List N} {p q : Option N}, Seg od p l q → Seg od' p l q →
    ∀ m ∈ l, od'.next m = od.next m ∧ od'.prev m = od.prev m
  | [], _, _, _, _, m, hm => by cases hm
  | n :: t, p, q, h, h', m, hm => by
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨h'.2.1.trans h.2.1.symm, h'.1.trans h.1.symm⟩
    · exact seg_at h.2.2 h'.2.2 m hm

/-- The list and what does not change fix all fields. -/
theorem relinked_eq {od a b : OdF O N K} {l t : List N} (ha : Lists a l) (hb : Lists b l) (ra : Relinked t od a) (rb : Relinked t od b)
    (h : ∀ m ∈ t, m ∉ l → a.next m = b.next m ∧ a.prev m = b.prev m) : a = b := by
  have H (m : N) : a.next m = b.next m ∧ a.prev m = b.prev m := by
    by_cases hl : m ∈ l
    · exact seg_at hb.seg ha.seg m hl
    · by_cases ht : m ∈ t
      · exact h m ht hl
      · exact ⟨(ra.next m ht).trans (rb.next m ht).symm, (ra.prev m ht).trans (rb.prev m ht).symm⟩
  have h1 := ha.first.trans hb.first.symm
  have h2 := ha.last.trans hb.last.symm
  have h3 : a.next = b.next := funext fun m => (H m).1
  have h4 : a.prev = b.prev := funext fun m => (H m).2
  have h5 := ra.key.trans rb.key.symm
  have h6 := ra.hash.trans rb.hash.symm
  have h7 := ra.fast.trans rb.fast.symm
  have h8 := ra.fastSize.trans rb.fastSize.symm
  have h9 := ra.sentinel.trans rb.sentinel.symm
  have h10 := ra.state.trans rb.state.symm
  cases a; cases b; simp_all

theorem addHead_is : AddHeadIs addHead := by
  intro O N K _ od l n h hn
  cases l with
  | nil =>
    have hf : od.first = none := h.first
    refine ⟨⟨by simp [addHead, hf], by simp [addHead, hf], by simp [addHead, hf, Seg], by simp⟩, ?_⟩
    constructor <;> intros <;> simp_all [addHead]
  | cons f t =>
    have hf : od.first = some f := h.first
    have hnf : n ≠ f := fun e => hn (by simp [e])
    have hft : f ∉ t := (List.nodup_cons.1 h.nodup).1
    have hs := h.seg
    refine ⟨⟨by simp [addHead, hf], by simp [addHead, hf, h.last, List.getLast?_cons], ?_, List.nodup_cons.2 ⟨hn, h.nodup⟩⟩, ?_⟩
    · refine ⟨by simp [addHead, hf, hnf], by simp [addHead, hf], by simp [addHead, hf], ?_, ?_⟩
      · simpa [addHead, hf, Ne.symm hnf] using hs.2.1
      · refine seg_congr (fun m hm => ?_) (fun m hm => ?_) hs.2.2
        · have : m ≠ n := fun e => hn (by simp [← e, hm])
          simp [addHead, hf, this]
        · have h1 : m ≠ n := fun e => hn (by simp [← e, hm])
          have h2 : m ≠ f := fun e => hft (by simpa [← e] using hm)
          simp [addHead, hf, h1, h2]
    · constructor <;> intros <;> simp_all [addHead]

theorem addTail_is : AddTailIs addTail := by
  intro O N K _ od l n h hn
  rcases List.eq_nil_or_concat l with rfl | ⟨t, f, rfl⟩
  · have hf : od.last = none := h.last
    refine ⟨⟨by simp [addTail, hf], by simp [addTail, hf], by simp [addTail, hf, Seg], by simp⟩, ?_⟩
    constructor <;> intros <;> simp_all [addTail]
  · simp only [List.concat_eq_append] at h hn ⊢
    have hf : od.last = some f := by rw [h.last]; simp
    have hnf : n ≠ f := fun e => hn (by simp [e])
    have hnd := h.nodup
    have hft : f ∉ t := by
      intro hm
      exact (List.nodup_append.1 hnd).2.2 f hm f (by simp) rfl
    have hs := (seg_append od t [f] none none).1 h.seg
    refine ⟨⟨?_, by simp [addTail, hf], ?_, ?_⟩, ?_⟩
    · have : (addTail n od).first = od.first := by simp [addTail, hf]
      rw [this, h.first]; cases t <;> simp
    · rw [seg_append, seg_append]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · refine seg_congr (fun m hm => ?_) (fun m hm => ?_) (by simpa using hs.1)
        · have h1 : m ≠ n := fun e => hn (by simp [← e, hm])
          have h2 : m ≠ f := fun e => hft (by simpa [← e] using hm)
          simp [addTail, hf, h1, h2]
        · have h1 : m ≠ n := fun e => hn (by simp [← e, hm])
          simp [addTail, hf, h1]
      · have := hs.2.1
        simp only [Seg, List.head?_nil, Option.none_or, and_true]
        exact ⟨by simpa [addTail, hf, Ne.symm hnf] using this, by simp [addTail, hf]⟩
      · simp only [Seg, and_true]
        exact ⟨by simp [addTail, hf], by simp [addTail, hf, hnf]⟩
    · refine List.nodup_append.2 ⟨hnd, by simp, fun a ha b hb e => ?_⟩
      simp only [List.mem_singleton] at hb
      exact hn (by rw [← hb, ← e]; exact ha)
    · constructor <;> intros <;> simp_all [addTail]

theorem removeNode_is : RemoveNodeIs removeNode := by
  intro O N K _ od n
  refine ⟨fun a b h => ?_, fun l h hn h1 h2 => ?_⟩
  · have hnd := h.nodup
    have hna : n ∉ a := fun hm => (List.nodup_append.1 hnd).2.2 n hm n (by simp) rfl
    have hnb : n ∉ b := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
    have hab : ∀ x ∈ a, ∀ y ∈ b, x ≠ y := fun x hx y hy => (List.nodup_append.1 hnd).2.2 x hx y (by simp [hy])
    have hs := (seg_append od a (n :: b) none none).1 h.seg
    have hp : od.prev n = a.getLast? := by simpa using hs.2.1
    have hq : od.next n = b.head? := by simpa using hs.2.2.1
    have hsa : Seg od none a (some n) := by simpa using hs.1
    have hsb : Seg od (some n) b none := hs.2.2.2
    have hnd' : (a ++ b).Nodup := List.nodup_append.2 ⟨(List.nodup_append.1 hnd).1,
      (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2, fun x hx y hy => hab x hx y hy⟩
    have hfst := h.first
    have hlst := h.last
    -- the two neighbours
    rcases List.eq_nil_or_concat a with rfl | ⟨a, x, rfl⟩ <;> cases b with
    | nil => ?_
    | cons y b => ?_
    all_goals simp only [List.concat_eq_append] at *
    · -- the only node
      have hf : od.first = some n := by simpa using hfst
      have hl : od.last = some n := by simpa using hlst
      have hp : od.prev n = none := by simpa using hp
      have hq : od.next n = none := by simpa using hq
      refine ⟨⟨by simp [removeNode, hf, hl, hq], by simp [removeNode, hf, hl, hp], trivial, .nil⟩, by simp [removeNode],
        by simp [removeNode], ?_⟩
      constructor <;> intros <;> simp_all [removeNode]
    · -- the first node
      have hf : od.first = some n := by simpa using hfst
      have hny : y ≠ n := fun e => hnb (by simp [e])
      have hl : od.last = (y :: b).getLast? := by rw [hlst]; simp [List.getLast?_cons]
      have hln : od.last ≠ some n := by
        rw [hl]; intro e; exact hnb (List.mem_of_getLast? e)
      have hp : od.prev n = none := by simpa using hp
      have hq : od.next n = some y := by simpa using hq
      have hl' : (removeNode n od).last = od.last := by simp only [removeNode, hf, hq, hln, ite_true, ite_false]
      refine ⟨⟨by simp [removeNode, hf, hln, hq], by rw [hl', hl]; rfl, ?_, hnd'⟩, by simp [removeNode],
        by simp [removeNode], ?_⟩
      · refine ⟨by simp [removeNode, hf, hln, hq, hny, hp], ?_, ?_⟩
        · have := hsb.2.1
          simpa [removeNode, hf, hln, hq, hny] using this
        · refine seg_congr (fun m hm => ?_) (fun m hm => ?_) hsb.2.2
          · have h1 : m ≠ n := fun e => hnb (by simp [← e, hm])
            simp [removeNode, hf, hln, hq, h1]
          · have h1 : m ≠ n := fun e => hnb (by simp [← e, hm])
            have h2 : m ≠ y := fun e => (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1 (by simpa [← e] using hm)
            simp [removeNode, hf, hln, hq, h1, h2]
      · constructor <;> intros <;> simp_all [removeNode]
    · -- the last node
      have hxn : x ≠ n := fun e => hna (by simp [e])
      have hf : od.first ≠ some n := by
        rw [hfst]; intro e
        cases a with
        | nil => simp at e; exact hxn e
        | cons z a => simp at e; exact hna (by simp [e])
      have hl : od.last = some n := by rw [hlst]; simp
      have hp : od.prev n = some x := by simpa using hp
      have hq : od.next n = none := by simpa using hq
      have hsa' := (seg_append od a [x] none (some n)).1 hsa
      refine ⟨⟨?_, by simp [removeNode, hf, hl, hp], ?_, hnd'⟩, by simp [removeNode], by simp [removeNode], ?_⟩
      · have : (removeNode n od).first = od.first := by simp [removeNode, hf, hl, hp]
        rw [this, hfst]; cases a <;> simp
      · rw [List.append_nil, seg_append]
        refine ⟨?_, ?_⟩
        · refine seg_congr (fun m hm => ?_) (fun m hm => ?_) (by simpa using hsa'.1)
          · have h1 : m ≠ n := fun e => hna (by simp [← e, hm])
            have h2 : m ≠ x := fun e => by
              have := (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 m hm x (by simp)
              exact this e
            simp [removeNode, hf, hl, hp, h1, h2]
          · have h1 : m ≠ n := fun e => hna (by simp [← e, hm])
            simp [removeNode, hf, hl, hp, h1]
        · have := hsa'.2.1
          simp only [Seg, List.head?_nil, Option.none_or, and_true]
          exact ⟨by simpa [removeNode, hf, hl, hp, hxn] using this, by simp [removeNode, hf, hl, hp, hq, hxn]⟩
      · constructor <;> intros <;> simp_all [removeNode]
    · -- a node between two others
      have hxn : x ≠ n := fun e => hna (by simp [e])
      have hny : y ≠ n := fun e => hnb (by simp [e])
      have hxy : x ≠ y := hab x (by simp) y (by simp)
      have hf : od.first ≠ some n := by
        rw [hfst]; intro e
        cases a with
        | nil => simp at e; exact hxn e
        | cons z a => simp at e; exact hna (by simp [e])
      have hl : od.last = (y :: b).getLast? := by rw [hlst]; simp [List.getLast?_append, List.getLast?_cons]
      have hln : od.last ≠ some n := by
        rw [hl]; intro e; exact hnb (List.mem_of_getLast? e)
      have hp : od.prev n = some x := by simpa using hp
      have hq : od.next n = some y := by simpa using hq
      have hsa' := (seg_append od a [x] none (some n)).1 hsa
      refine ⟨⟨?_, ?_, ?_, hnd'⟩, by simp [removeNode], by simp [removeNode], ?_⟩
      · have : (removeNode n od).first = od.first := by simp [removeNode, hf, hln, hp, hq, Ne.symm hxn]
        rw [this, hfst]; cases a <;> simp
      · have : (removeNode n od).last = od.last := by simp [removeNode, hf, hln, hp, hq, Ne.symm hxn]
        rw [this, hl]; simp [List.getLast?_append, List.getLast?_cons]
      · rw [seg_append, seg_append]
        refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
        · refine seg_congr (fun m hm => ?_) (fun m hm => ?_) (by simpa using hsa'.1)
          · have h1 : m ≠ n := fun e => hna (by simp [← e, hm])
            have h2 : m ≠ x := fun e => by
              have := (List.nodup_append.1 (List.nodup_append.1 hnd).1).2.2 m hm x (by simp)
              exact this e
            simp [removeNode, hf, hln, hp, hq, h1, h2, Ne.symm hxn]
          · have h1 : m ≠ n := fun e => hna (by simp [← e, hm])
            have h2 : m ≠ y := hab m (by simp [hm]) y (by simp)
            simp [removeNode, hf, hln, hp, hq, h1, h2, Ne.symm hxn]
        · have := hsa'.2.1
          simp only [Seg, List.head?_nil, List.head?_cons, Option.none_or, Option.some_or, and_true]
          exact ⟨by simpa [removeNode, hf, hln, hp, hq, hxn, hxy, Ne.symm hxn] using this,
            by simp [removeNode, hf, hln, hp, hq, hxn, Ne.symm hxn]⟩
        · simp [removeNode, hf, hln, hp, hq, hny, Ne.symm hxn]
        · have := hsb.2.1
          simpa [removeNode, hf, hln, hp, hq, hny, Ne.symm hxy, Ne.symm hxn] using this
        · refine seg_congr (fun m hm => ?_) (fun m hm => ?_) hsb.2.2
          · have h1 : m ≠ n := fun e => hnb (by simp [← e, hm])
            have h2 : m ≠ x := Ne.symm (hab x (by simp) m (by simp [hm]))
            simp [removeNode, hf, hln, hp, hq, h1, h2, Ne.symm hxn]
          · have h1 : m ≠ n := fun e => hnb (by simp [← e, hm])
            have h2 : m ≠ y := fun e => (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1 (by simpa [← e] using hm)
            simp [removeNode, hf, hln, hp, hq, h1, h2, Ne.symm hxn]
      · have hx := Ne.symm hxn
        refine ⟨fun m hm => ?_, fun m hm => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · have h1 : m ≠ n := fun e => hm (by simp [e])
          have h2 : m ≠ x := fun e => hm (by simp [e])
          simp [removeNode, hf, hln, hp, hq, h1, h2, hx]
        · have h1 : m ≠ n := fun e => hm (by simp [e])
          have h2 : m ≠ y := fun e => hm (by simp [e])
          simp [removeNode, hf, hln, hp, hq, h1, h2, hx]
        all_goals simp [removeNode, hf, hln, hp, hq, hx]
  · have hf : od.first ≠ some n := by
      rw [h.first]; intro e; exact hn (List.mem_of_head? e)
    have hl : od.last ≠ some n := by
      rw [h.last]; intro e; exact hn (List.mem_of_getLast? e)
    have e1 : upd od.prev n none = od.prev := funext fun m => by
      by_cases e : m = n
      · rw [e, upd_same, h2]
      · rw [upd_ne _ _ e]
    have e2 : upd od.next n none = od.next := funext fun m => by
      by_cases e : m = n
      · rw [e, upd_same, h1]
      · rw [upd_ne _ _ e]
    simp only [removeNode, hf, hl, h1, h2, e1, e2, ite_false]

/-- One function each, on what their callers pass. -/
theorem addHead_unique {f : ∀ {O N K : Type} [DecidableEq N], N → OdF O N K → OdF O N K} (h : AddHeadIs f) (od : OdF O N K) (l : List N)
    (n : N) (hl : Lists od l) (hn : n ∉ l) : f n od = addHead n od := by
  have a := h O N K od l n hl hn
  have b := addHead_is O N K od l n hl hn
  exact relinked_eq a.1 b.1 a.2 b.2 fun m hm hm' => absurd hm hm'
theorem addTail_unique {f : ∀ {O N K : Type} [DecidableEq N], N → OdF O N K → OdF O N K} (h : AddTailIs f) (od : OdF O N K) (l : List N)
    (n : N) (hl : Lists od l) (hn : n ∉ l) : f n od = addTail n od := by
  have a := h O N K od l n hl hn
  have b := addTail_is O N K od l n hl hn
  exact relinked_eq a.1 b.1 a.2 b.2 fun m hm hm' => absurd (by simpa [or_comm] using hm) hm'
theorem removeNode_unique {f : ∀ {O N K : Type} [DecidableEq N], N → OdF O N K → OdF O N K} (h : RemoveNodeIs f) (od : OdF O N K)
    (l : List N) (n : N) (hl : Lists od l) (hn : n ∈ l ∨ od.next n = none ∧ od.prev n = none) : f n od = removeNode n od := by
  by_cases hm : n ∈ l
  · obtain ⟨a, b, rfl⟩ := List.append_of_mem hm
    have x := (h O N K od n).1 a b hl
    have y := (removeNode_is O N K od n).1 a b hl
    refine relinked_eq x.1 y.1 x.2.2.2 y.2.2.2 fun m h1 h2 => ?_
    have : m = n := by simp only [List.mem_append, List.mem_cons] at h1 h2; grind
    subst this
    exact ⟨x.2.1.trans y.2.1.symm, x.2.2.1.trans y.2.2.1.symm⟩
  · obtain ⟨h1, h2⟩ := hn.resolve_left hm
    exact ((h O N K od n).2 l hl hm h1 h2).trans ((removeNode_is O N K od n).2 l hl hm h1 h2).symm

end

def AddHeadBody : Prop := AddHeadIs addHead
theorem addHeadBody_proven : AddHeadBody := addHead_is
def AddTailBody : Prop := AddTailIs addTail
theorem addTailBody_proven : AddTailBody := addTail_is
def RemoveNodeBody : Prop := RemoveNodeIs removeNode
theorem removeNodeBody_proven : RemoveNodeBody := removeNode_is

end PyLean.DictSet.OdObj
