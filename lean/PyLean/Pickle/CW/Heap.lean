import PyLean.Pickle.CW.Wrong
import PyLean.Pickle.CW.UMemoWrong

/-!
Modules/_pickle.c, CPython 3.15.2: the memos of picklers and unpicklers behind their pointers.

A cell is what `PyMem_Malloc` gave for one memo, and an object has the address of its cell. With this, a copy and the same memo under two pointers are not the same thing: what is written to a memo later is seen by every object that has its address.
-/

namespace PyLean.Pickle.CW
open PyLean

/-- `T` is what a cell holds, `F` are the other fields of an object. -/
structure Heap (T F : Type) where
  cells : Nat → Option T
  own : Nat → Option Nat × F
  /-- The addresses from here on were never given out. -/
  next : Nat
namespace Heap
variable {T F : Type}
/-- The memo that the object `p` has -/
def view (h : Heap T F) (p : Nat) : Option T := (h.own p).1.bind h.cells
/-- Something is stored at the address `a`. -/
def write (h : Heap T F) (a : Nat) (t : T) : Heap T F := { h with cells := fun b => if b = a then some t else h.cells b }
/-- `PyMem_Malloc`, with what is put there -/
def alloc (h : Heap T F) (t : T) : Nat × Heap T F := (h.next, { cells := fun b => if b = h.next then some t else h.cells b, own := h.own, next := h.next + 1 })
def free (h : Heap T F) (a : Option Nat) : Heap T F := { h with cells := fun b => if some b = a then none else h.cells b }
/-- The old memo of `p` is freed, and the pointer is set to `a`. -/
def swap (h : Heap T F) (p a : Nat) (f : F) : Heap T F := { h.free (h.own p).1 with own := fun q => if q = p then (some a, f) else h.own q }
/-- Every pointer has a cell, no two objects have the same one, and the free addresses are free. -/
def Wf (h : Heap T F) : Prop := (∀ p a, (h.own p).1 = some a → (h.cells a).isSome) ∧ (∀ p q a, (h.own p).1 = some a → (h.own q).1 = some a → p = q) ∧ ∀ a, h.next ≤ a → h.cells a = none
/-- What is written to the memo of one object later is seen by this object and by no other. -/
def Apart (h : Heap T F) : Prop := ∀ p a, (h.own p).1 = some a → ∀ u, (h.write a u).view p = some u ∧ ∀ q, q ≠ p → (h.write a u).view q = h.view q
theorem apart {h : Heap T F} (w : h.Wf) : h.Apart := by
  intro p a e u
  refine ⟨by simp [view, write, e], fun q hq => ?_⟩
  simp only [view, write]
  rcases c : (h.own q).1 with _ | b
  · rfl
  · have : b ≠ a := fun x => hq (w.2.1 q p b c (x ▸ e))
    simp [this]
theorem lt_next {h : Heap T F} (w : h.Wf) {p a} (e : (h.own p).1 = some a) : a < h.next := by
  false_or_by_contra; have := w.2.2 a (by omega); have := w.1 p a e; simp_all
theorem alloc_wf {h : Heap T F} (w : h.Wf) (t : T) : (h.alloc t).2.Wf := by
  refine ⟨fun p a e => ?_, w.2.1, fun a ha => ?_⟩
  · have := w.1 p a e; simp only [alloc]; split
    · rfl
    · exact this
  · simp only [alloc] at ha ⊢; rw [if_neg (by omega)]; exact w.2.2 a (by omega)
theorem alloc_view {h : Heap T F} (w : h.Wf) (t : T) (p : Nat) : (h.alloc t).2.view p = h.view p := by
  simp only [view, alloc]
  rcases c : (h.own p).1 with _ | b
  · rfl
  · have := lt_next w c; simp [show b ≠ h.next by omega]
theorem swap_wf {h : Heap T F} (w : h.Wf) {p a : Nat} (f : F) (ha : ∀ q, (h.own q).1 ≠ some a) (hc : (h.cells a).isSome) : (h.swap p a f).Wf := by
  have old : ∀ q b, q ≠ p → (h.own q).1 = some b → some b ≠ (h.own p).1 := fun q b hq e c => hq (w.2.1 q p b e c.symm)
  refine ⟨fun q b e => ?_, fun q r b e e' => ?_, fun b hb => ?_⟩
  · simp only [swap, free] at e ⊢
    by_cases c : q = p
    · rw [if_pos c] at e; cases e; rw [if_neg (fun x => ha p x.symm)]; exact hc
    · rw [if_neg c] at e; rw [if_neg (old q b c e)]; exact w.1 q b e
  · simp only [swap] at e e'
    by_cases c : q = p <;> by_cases d : r = p <;> simp only [c, d, if_true, if_false] at e e'
    · rw [c, d]
    · cases e; exact absurd e' (ha r)
    · cases e'; exact absurd e (ha q)
    · exact w.2.1 q r b e e'
  · simp only [swap, free]; split
    · rfl
    · exact w.2.2 b hb
theorem swap_view {h : Heap T F} (w : h.Wf) {p a : Nat} (f : F) (ha : ∀ q, (h.own q).1 ≠ some a) (q : Nat) : (h.swap p a f).view q = if q = p then h.cells a else h.view q := by
  simp only [view, swap, free]
  by_cases c : q = p
  · simp [c, Ne.symm (ha p)]
  · simp only [if_neg c]
    rcases e : (h.own q).1 with _ | b
    · rfl
    · have : some b ≠ (h.own p).1 := fun x => c (w.2.1 q p b e x.symm)
      simp [this]
theorem write_wf {h : Heap T F} (w : h.Wf) {a : Nat} (t : T) (ha : a < h.next) : (h.write a t).Wf := by
  refine ⟨fun p b e => ?_, w.2.1, fun b hb => ?_⟩
  · have := w.1 p b e; simp only [write]; split
    · rfl
    · exact this
  · simp only [write] at hb ⊢; rw [if_neg (by omega)]; exact w.2.2 b hb
/-- `write` to a cell that nobody has -/
theorem write_view {h : Heap T F} {a : Nat} (t : T) (ha : ∀ q, (h.own q).1 ≠ some a) (q : Nat) : (h.write a t).view q = h.view q := by
  simp only [view, write]
  rcases e : (h.own q).1 with _ | b
  · rfl
  · have : b ≠ a := fun x => ha q (x ▸ e)
    simp [this]
theorem free_wf {h : Heap T F} (w : h.Wf) {a : Nat} (ha : ∀ q, (h.own q).1 ≠ some a) : (h.free (some a)).Wf := by
  refine ⟨fun p b e => ?_, w.2.1, fun b hb => ?_⟩
  · simp only [free]; rw [if_neg (fun x : some b = some a => ha p (x ▸ e))]; exact w.1 p b e
  · simp only [free]; split
    · rfl
    · exact w.2.2 b hb
theorem free_view {h : Heap T F} {a : Nat} (ha : ∀ q, (h.own q).1 ≠ some a) (q : Nat) : (h.free (some a)).view q = h.view q := by
  simp only [view, free]
  rcases e : (h.own q).1 with _ | b
  · rfl
  · have : b ≠ a := fun x => ha q (x ▸ e)
    simp [this]
theorem fresh {h : Heap T F} (w : h.Wf) (t : T) (q : Nat) : ((h.alloc t).2.own q).1 ≠ some (h.alloc t).1 := fun e => by
  have := lt_next w (p := q) (a := h.next) e; omega
end Heap

/-! ### The pickler -/
abbrev PHeap := Heap Table Unit
/-- `PyMemoTable_Copy`, :780-805: new memory, `mt_used`, `mt_allocated` and the slots one by one. A new table is the answer; the given one is only read. -/
def copyAt (h : PHeap) (a : Nat) : Option (Nat × PHeap) := (h.cells a).map fun t => h.alloc { slots := (List.range t.slots.length).map fun i => (t.slots[i]?).join, used := t.used }
/-- `Pickler_set_memo`, :5354-5416. A pickler without a memo, which has not run `__init__`, is not modelled as the source. -/
def setMemoAt (L : Look) (h : PHeap) (self : Nat) (a : MemoArg) : Except Exc Unit × PHeap := match a with
  | .delete => (.error (.py (.typeError "attribute deletion is not supported")), h)
  | .proxy x => match (h.own x.pickler).1.bind (copyAt h) with
    | none => (.error stuck, h)
    | some (n, h) => (.ok (), h.swap self n ())
  | .dict l =>
    let (n, h) := h.alloc newTable
    match fromDict L l newTable with
    | .error e => (.error e, h.free (some n))
    | .ok t => (.ok (), (h.write n t).swap self n ())
  | .other n => (.error (.py (.typeError ("'memo' attribute must be a PicklerMemoProxy object or dict, not " ++ cutName n))), h)

/-- The copy is a table at a new address, with the same objects, the same indices, the same count and the same number of slots. All that was there stays as it was. What is stored in one of the two tables later is not seen in the other. -/
def CopyTableLaw (f : PHeap → Nat → Option (Nat × PHeap)) : Prop := ∀ h : PHeap, h.Wf → ∀ a t, h.cells a = some t → ∃ (b : Nat) (k : PHeap) (u : Table), f h a = some (b, k) ∧
  h.cells b = none ∧ k.cells b = some u ∧ (∀ i : Nat, u.slots[i]? = t.slots[i]?) ∧ u.used = t.used ∧ (∀ c, c ≠ b → k.cells c = h.cells c) ∧ k.own = h.own ∧
  ∀ v, (k.write a v).cells b = some u ∧ (k.write b v).cells a = some t
/-- From a proxy the pickler gets a memo of its own with the same objects. From a dict, whose keys are not looked at, it gets the objects of the values; if one is there twice, the last index counts. The first bad value raises, and then no memo has changed. The name of a wrong type is cut after 200 bytes. In each case the memos of all other picklers stay, and what is stored in one memo later is not seen in another. -/
def SetMemoAtLaw (f : Look → PHeap → Nat → MemoArg → Except Exc Unit × PHeap) : Prop := ∀ L, Good L → ∀ h : PHeap, h.Wf → ∀ p a, let z := f L h p a
  z.2.Wf ∧ z.2.Apart ∧ (∀ q, q ≠ p → z.2.view q = h.view q) ∧
  (a = .delete → z.1 = .error (.py (.typeError "attribute deletion is not supported")) ∧ z.2.view p = h.view p) ∧
  (∀ x t, a = .proxy x → h.view x.pickler = some t → z.1 = .ok () ∧ ∃ u : Table, z.2.view p = some u ∧ (∀ i : Nat, u.slots[i]? = t.slots[i]?) ∧ u.used = t.used) ∧
  (∀ n, a = .other n → z.1 = .error (.py (.typeError ("'memo' attribute must be a PicklerMemoProxy object or dict, not " ++ cutName n))) ∧ z.2.view p = h.view p) ∧
  (∀ l, a = .dict l → (∀ v ∈ l, ∀ e, ¬BadVal v e) → z.1 = .ok () ∧ ∃ u : Table, z.2.view p = some u ∧ Sound u ∧ ∀ o i, Has u o i ↔ LastIs l o i) ∧
  (∀ b v c e, a = .dict (b ++ v :: c) → (∀ v ∈ b, ∀ e, ¬BadVal v e) → BadVal v e → z.1 = .error e ∧ z.2.view p = h.view p)
theorem slots_copy (s : Slots) : (List.range s.length).map (fun i => (s[i]?).join) = s := by
  apply List.ext_getElem?
  intro i
  by_cases c : i < s.length
  · simp [c]
  · simp [c]
theorem copyAt_eq {h : PHeap} {a t} (e : h.cells a = some t) : copyAt h a = some (h.alloc t) := by simp only [copyAt, e, Option.map, slots_copy]
theorem copyAt_law : CopyTableLaw copyAt := by
  intro h w a t e
  have hn : h.cells h.next = none := w.2.2 _ (Nat.le_refl _)
  have ne : a ≠ h.next := fun c => by rw [c, hn] at e; cases e
  refine ⟨_, _, t, copyAt_eq e, hn, by simp [Heap.alloc], fun _ => rfl, rfl, fun c hc => by simp [Heap.alloc] at hc ⊢; intro x; exact absurd x hc, rfl, fun v => ⟨?_, ?_⟩⟩
  · simp [Heap.write, Heap.alloc, Ne.symm ne]
  · simp [Heap.write, Heap.alloc, ne, e]
theorem setMemoAt_law : SetMemoAtLaw setMemoAt := by
  intro L hL h w p a
  cases a with
  | delete => exact ⟨w, Heap.apart w, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp, by simp⟩
  | other n => exact ⟨w, Heap.apart w, fun _ _ => rfl, by simp, by simp, fun m e => by cases e; exact ⟨rfl, rfl⟩, by simp, by simp⟩
  | proxy x =>
    cases e : (h.own x.pickler).1.bind (copyAt h) with
    | none =>
      have k : setMemoAt L h p (.proxy x) = (.error stuck, h) := by simp only [setMemoAt, e]
      dsimp only; rw [k]
      refine ⟨w, Heap.apart w, fun _ _ => rfl, by simp, fun y t hy ht => ?_, by simp, by simp, by simp⟩
      cases hy
      unfold Heap.view at ht
      cases c : (h.own x.pickler).1 with
      | none => rw [c] at ht; cases ht
      | some b => rw [c] at ht e; exact absurd (copyAt_eq ht) (by rw [show copyAt h b = none from e]; simp)
    | some r =>
      obtain ⟨b, c, d⟩ := Option.bind_eq_some_iff.1 e
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (w.1 _ _ c)
      rw [copyAt_eq ht] at d; cases d
      have k : setMemoAt L h p (.proxy x) = (.ok (), (h.alloc t).2.swap p (h.alloc t).1 ()) := by simp only [setMemoAt, e]
      have w1 := Heap.alloc_wf w t
      have w2 := Heap.swap_wf w1 (p := p) () (Heap.fresh w t) (by simp [Heap.alloc])
      dsimp only; rw [k]
      refine ⟨w2, Heap.apart w2, fun q hq => ?_, by simp, fun y t' hy ht' => ?_, by simp, by simp, by simp⟩
      · rw [Heap.swap_view w1 _ (Heap.fresh w t), if_neg hq, Heap.alloc_view w]
      · cases hy
        have : t' = t := by unfold Heap.view at ht'; rw [c] at ht'; exact Option.some.inj (ht'.symm.trans ht)
        subst this
        refine ⟨rfl, t', ?_, fun _ => rfl, rfl⟩
        rw [Heap.swap_view w1 _ (Heap.fresh w t'), if_pos rfl]; simp [Heap.alloc]
  | dict l =>
    have w1 := Heap.alloc_wf w newTable
    have fr := Heap.fresh w newTable
    cases e : fromDict L l newTable with
    | error x =>
      have k : setMemoAt L h p (.dict l) = (.error x, (h.alloc newTable).2.free (some (h.alloc newTable).1)) := by simp only [setMemoAt, e]
      have w2 := Heap.free_wf w1 fr
      have v : ∀ q, ((h.alloc newTable).2.free (some (h.alloc newTable).1)).view q = h.view q := fun q => (Heap.free_view fr q).trans (Heap.alloc_view w _ q)
      dsimp only; rw [k]
      refine ⟨w2, Heap.apart w2, fun q _ => v q, by simp, by simp, by simp, fun l' hl hg => ?_, fun b v' c e' hl hb hv => ?_⟩
      · cases hl; obtain ⟨u, a, -⟩ := fromDict_good L hL l hg newTable new_sound; rw [a] at e; cases e
      · cases hl; rw [fromDict_bad L b v' c e' hb hv] at e; cases e; exact ⟨rfl, v p⟩
    | ok t =>
      have k : setMemoAt L h p (.dict l) = (.ok (), ((h.alloc newTable).2.write (h.alloc newTable).1 t).swap p (h.alloc newTable).1 ()) := by simp only [setMemoAt, e]
      have w2 := Heap.write_wf w1 (a := (h.alloc newTable).1) t (Nat.lt_succ_self _)
      have w3 := Heap.swap_wf w2 (p := p) () fr (by simp [Heap.write])
      dsimp only; rw [k]
      refine ⟨w3, Heap.apart w3, fun q hq => ?_, by simp, by simp, by simp, fun l' hl hg => ?_, fun b v' c e' hl hb hv => ?_⟩
      · rw [Heap.swap_view w2 _ fr, if_neg hq, Heap.write_view _ fr, Heap.alloc_view w]
      · cases hl
        obtain ⟨u, a, b, c⟩ := fromDict_good L hL l hg newTable new_sound
        rw [a] at e; cases e
        refine ⟨rfl, t, by rw [Heap.swap_view w2 _ fr, if_pos rfl]; simp [Heap.write], b, fun o i => (c o i).trans ⟨?_, .inl⟩⟩
        rintro (h | ⟨-, h⟩)
        · exact h
        · have : (o, i) ∈ entries newTable.slots := h
          simp [newTable, entries] at this
      · cases hl; rw [fromDict_bad L b v' c e' hb hv] at e; cases e

/-! Wrong functions -/
/-- Two picklers with memos of two and three objects at the addresses 0 and 1 -/
def ph : PHeap := { cells := fun a => if a = 0 then some (tab 2) else if a = 1 then some (tab 3) else none, own := fun p => (if p = 1 then some 0 else if p = 2 then some 1 else none, ()), next := 2 }
theorem ph_wf : ph.Wf := by
  refine ⟨fun p a e => ?_, fun p q a e e' => ?_, fun a ha => ?_⟩
  · simp only [ph] at e ⊢; split at e
    · cases e; rfl
    · split at e
      · cases e; rfl
      · cases e
  · simp only [ph] at e e'
    split at e <;> split at e' <;> (try split at e) <;> (try split at e') <;> first | omega | (cases e; cases e') | cases e
  · simp only [ph] at ha ⊢; rw [if_neg (by omega), if_neg (by omega)]
/-- The same table once more, no copy -/
def wCt1 : PHeap → Nat → Option (Nat × PHeap) := fun h a => (h.cells a).map fun _ => (a, h)
/-- The count starts at 0. -/
def wCt2 : PHeap → Nat → Option (Nat × PHeap) := fun h a => (h.cells a).map fun t => h.alloc { t with used := 0 }
/-- The last slot is lost. -/
def wCt3 : PHeap → Nat → Option (Nat × PHeap) := fun h a => (h.cells a).map fun t => h.alloc { t with slots := t.slots.dropLast ++ [none] }
/-- The table moves: the old one is empty after it. -/
def wCt4 : PHeap → Nat → Option (Nat × PHeap) := fun h a => (h.cells a).map fun t => (h.write a newTable).alloc t
theorem wCt1_no : ¬CopyTableLaw wCt1 := fun h => by
  obtain ⟨b, k, u, e, f, -⟩ := h ph ph_wf 0 (tab 2) rfl
  have : (some (0, ph) : Option (Nat × PHeap)) = some (b, k) := e
  cases this; cases f
theorem wCt2_no : ¬CopyTableLaw wCt2 := fun h => by
  obtain ⟨b, k, u, e, -, c, -, d, -⟩ := h ph ph_wf 0 (tab 2) rfl
  have : some (ph.alloc { tab 2 with used := 0 }) = some (b, k) := e
  cases this; cases c; exact absurd d (by decide +kernel)
def oneSlot : Table := ⟨List.replicate 7 none ++ [some (3, 0)], 1⟩
def ph1 : PHeap := { ph with cells := fun a => if a = 0 then some oneSlot else ph.cells a }
theorem ph1_wf : ph1.Wf := by
  refine ⟨fun p a e => ?_, ph_wf.2.1, fun a ha => ?_⟩
  · have := ph_wf.1 p a e; simp only [ph1]; split
    · rfl
    · exact this
  · simp only [ph1]; rw [if_neg (by have : 2 ≤ a := ha; omega)]; exact ph_wf.2.2 a ha
theorem wCt3_no : ¬CopyTableLaw wCt3 := fun h => by
  obtain ⟨b, k, u, e, -, c, d, -⟩ := h ph1 ph1_wf 0 oneSlot rfl
  have : some (ph1.alloc { oneSlot with slots := oneSlot.slots.dropLast ++ [none] }) = some (b, k) := e
  cases this; cases c; exact absurd (d 7) (by decide +kernel)
theorem wCt4_no : ¬CopyTableLaw wCt4 := fun h => by
  obtain ⟨b, k, u, e, -, -, -, -, d, -⟩ := h ph ph_wf 0 (tab 2) rfl
  have : some ((ph.write 0 newTable).alloc (tab 2)) = some (b, k) := e
  cases this; exact absurd (d 0 (by decide)) (by decide +kernel)
abbrev SetAt := Look → PHeap → Nat → MemoArg → Except Exc Unit × PHeap
/-- The pickler gets the address of the other one's memo. -/
def wHm1 : SetAt := fun L h p a => match a with | .proxy x => (.ok (), { h with own := fun q => if q = p then h.own x.pickler else h.own q }) | a => setMemoAt L h p a
/-- The other pickler loses its memo. -/
def wHm2 : SetAt := fun L h p a => match a with | .proxy x => (.ok (), { h with own := fun q => if q = p then h.own x.pickler else if q = x.pickler then (none, ()) else h.own q }) | a => setMemoAt L h p a
/-- The first index of an object counts. -/
def wHm3 : SetAt := fun L h p a => match a with | .dict l => setMemoAt L h p (.dict l.reverse) | a => setMemoAt L h p a
/-- After a bad value the memo is empty. -/
def wHm4 : SetAt := fun L h p a => match a, setMemoAt L h p a with | .dict _, (.error e, _) => (.error e, (setMemoAt L h p (.dict [])).2) | _, r => r
/-- The name is not cut. -/
def wHm5 : SetAt := fun L h p a => match a with | .other n => (.error (.py (.typeError ("'memo' attribute must be a PicklerMemoProxy object or dict, not " ++ n))), h) | a => setMemoAt L h p a
/-- A deletion is allowed. -/
def wHm6 : SetAt := fun L h p a => match a with | .delete => (.ok (), { h with own := fun q => if q = p then (none, ()) else h.own q }) | a => setMemoAt L h p a
theorem wHm1_no : ¬SetMemoAtLaw wHm1 := fun h => absurd ((h first first_good ph ph_wf 1 (.proxy ⟨2⟩)).1.2.1 1 2 1 (by decide +kernel) (by decide +kernel)) (by decide)
theorem wHm2_no : ¬SetMemoAtLaw wHm2 := fun h => absurd ((h first first_good ph ph_wf 1 (.proxy ⟨2⟩)).2.2.1 2 (by decide)) (by decide +kernel)
theorem wHm3_no : ¬SetMemoAtLaw wHm3 := fun h => by
  obtain ⟨-, u, a, -, b⟩ := (h first first_good ph ph_wf 1 (.dict [some (some 3, 9), some (some 4, 9)])).2.2.2.2.2.2.1 _ rfl (by
    intro v hv e; simp at hv
    rcases hv with rfl | rfl <;> · rintro (⟨a, _⟩ | ⟨_, a, _⟩ | ⟨_, _, a, c, _⟩) <;> cases a <;> omega)
  have c := (b 9 4).2 ⟨[some (some 3, 9)], [], rfl, by simp⟩
  have : u = (fromDict first [some (some 4, 9), some (some 3, 9)] newTable).toOption.get (by decide +kernel) := Option.some.inj (a.symm.trans (by decide +kernel))
  subst this; exact absurd c (by decide +kernel)
theorem wHm4_no : ¬SetMemoAtLaw wHm4 := fun h => absurd ((h first first_good ph ph_wf 1 (.dict [none])).2.2.2.2.2.2.2 [] none [] _ rfl (by simp) (.inl ⟨rfl, rfl⟩)).2 (by decide +kernel)
theorem wHm5_no : ¬SetMemoAtLaw wHm5 := fun h => absurd ((h first first_good ph ph_wf 1 (.other (String.ofList (List.replicate 201 'x')))).2.2.2.2.2.1 _ rfl).1 (by decide +kernel)
theorem wHm6_no : ¬SetMemoAtLaw wHm6 := fun h => absurd ((h first first_good ph ph_wf 1 .delete).2.2.2.1 rfl).1 (by decide +kernel)
end PyLean.Pickle.CW

/-! ### The unpickler -/
namespace PyLean.Pickle.CW.UM
open PyLean

/-- A cell holds an array; an unpickler has its pointer, `memo_size`, `memo_len` and `memo_dict`. -/
abbrev UHeap := Heap (List (Option Nat)) (Nat × Nat × Option (List (Nat × Nat)))
/-- The memo that the unpickler `p` has -/
def mem (h : UHeap) (p : Nat) : Memo := ⟨h.view p, (h.own p).2.1, (h.own p).2.2.1, (h.own p).2.2.2⟩
/-- The unpickler `p` changes its memo to `u`, in the place where it is. -/
def store (h : UHeap) (p : Nat) (u : Memo) : UHeap := match (h.own p).1 with
  | some a => { h.write a (u.arr.getD []) with own := fun q => if q = p then (some a, u.size, u.len, u.dict) else h.own q }
  | none => h
/-- `Unpickler_set_memo`, :7879-7955. An unpickler without an array, which has not run `__init__`, is not modelled as the source. -/
def setMemoAt (P : Put) (h : UHeap) (self : Nat) (a : Arg) : Except Exc Unit × UHeap := match a with
  | .delete => (.error (.py (.typeError "attribute deletion is not supported")), h)
  | .proxy x => match h.view x.unpickler with
    | none => (.error stuck, h)
    | some l =>
      let n := (h.own x.unpickler).2.1
      let r := h.alloc (l.take n)
      (.ok (), r.2.swap self r.1 (n, (h.own self).2.2))
  | .dict l =>
    let r := h.alloc (blank l.length)
    match putAll P l (mem r.2 self) with
    | (.error e, u) => (.error e, (store r.2 self u).free (some r.1))
    | (.ok _, u) => (.ok (), (store r.2 self u).swap self r.1 (l.length, u.len, u.dict))
  | .other n => (.error (.py (.typeError ("'memo' attribute must be an UnpicklerMemoProxy object or dict, not " ++ cutName n))), h)
/-- The outcomes of `SetMemoLaw`, and: the memos of all other unpicklers stay, and what is stored in one array later is not seen in another. `P`, which stands for `_Unpickler_MemoPut`, may do anything with a memo that leaves it an array of `memo_size` places. The unpickler, and that of the proxy, have run `__init__`. -/
def SetMemoAtLaw (f : Put → UHeap → Nat → Arg → Except Exc Unit × UHeap) : Prop := ∀ P : Put, (∀ u i v w, Ok u → P u i v = .ok w → Ok w) → ∀ h : UHeap, h.Wf → ∀ p a, Ok (mem h p) → let z := f P h p a
  z.2.Wf ∧ z.2.Apart ∧ (∀ q, q ≠ p → mem z.2 q = mem h q) ∧
  (a = .delete → z.1 = .error (.py (.typeError "attribute deletion is not supported")) ∧ mem z.2 p = mem h p) ∧
  (∀ n, a = .other n → z.1 = .error (.py (.typeError ("'memo' attribute must be an UnpicklerMemoProxy object or dict, not " ++ cutName n))) ∧ mem z.2 p = mem h p) ∧
  (∀ x, a = .proxy x → Ok (mem h x.unpickler) → z.1 = .ok () ∧ Ok (mem z.2 p) ∧ (mem z.2 p).size = (mem h x.unpickler).size ∧ (mem z.2 p).len = (mem h p).len ∧ (mem z.2 p).dict = (mem h p).dict ∧ ∀ k, (mem z.2 p).at k = (mem h x.unpickler).at k) ∧
  (∀ l r u, a = .dict l → Puts P l (mem h p) r u → (∀ e, r = .error e → z.1 = .error e ∧ mem z.2 p = u) ∧
    (r = .ok () → z.1 = .ok () ∧ Ok (mem z.2 p) ∧ (mem z.2 p).size = l.length ∧ (mem z.2 p).len = u.len ∧ (mem z.2 p).dict = u.dict ∧ ∀ k, (mem z.2 p).at k = none))
theorem puts_ok {P : Put} (hP : ∀ u i v w, Ok u → P u i v = .ok w → Ok w) {l u r z} (h : Puts P l u r z) (hu : Ok u) : Ok z := by
  induction h with
  | step _ b _ ih => exact ih (hP _ _ _ _ hu b)
  | _ => exact hu
theorem ok_own {h : UHeap} {p : Nat} (o : Ok (mem h p)) : ∃ a l, (h.own p).1 = some a ∧ h.cells a = some l ∧ l.length = (h.own p).2.1 := by
  obtain ⟨l, e, hl⟩ := ok_arr o
  obtain ⟨a, b, c⟩ := Option.bind_eq_some_iff.1 (show (h.own p).1.bind h.cells = some l from e)
  exact ⟨a, l, b, c, hl⟩
theorem mem_eq {h k : UHeap} {q : Nat} (a : h.view q = k.view q) (b : (h.own q).2 = (k.own q).2) : mem h q = mem k q := by simp only [mem, a, b]
theorem store_facts {h : UHeap} (w : h.Wf) {p : Nat} (o : Ok (mem h p)) {u : Memo} (hu : Ok u) :
    (store h p u).Wf ∧ (∀ q, ((store h p u).own q).1 = (h.own q).1) ∧ mem (store h p u) p = u ∧ (∀ q, q ≠ p → mem (store h p u) q = mem h q) ∧ (store h p u).next = h.next ∧ (∀ a, a ∉ (h.own p).1 → (store h p u).cells a = h.cells a) := by
  obtain ⟨a, l, ha, hc, _⟩ := ok_own o
  obtain ⟨m, hm, _⟩ := ok_arr hu
  have e : store h p u = { h.write a (u.arr.getD []) with own := fun q => if q = p then (some a, u.size, u.len, u.dict) else h.own q } := by simp only [store, ha]
  have own : ∀ q, ((store h p u).own q).1 = (h.own q).1 := by intro q; rw [e]; dsimp only; split; · next c => rw [c, ha]
                                                              · rfl
  have w1 := Heap.write_wf w (u.arr.getD []) (Heap.lt_next w ha)
  have other : ∀ q, q ≠ p → (store h p u).view q = h.view q := by
    intro q hq
    have := (Heap.apart w p a ha (u.arr.getD [])).2 q hq
    rw [← this]; unfold Heap.view; rw [own]; rw [e]; rfl
  refine ⟨⟨fun q b hb => ?_, fun q r b hb hr => ?_, fun b hb => ?_⟩, own, ?_, fun q hq => mem_eq (other q hq) ?_, by rw [e]; rfl, fun b hb => ?_⟩
  · rw [own] at hb; rw [e]; exact w1.1 q b hb
  · rw [own] at hb hr; exact w.2.1 q r b hb hr
  · rw [e] at hb ⊢; exact w1.2.2 b hb
  · have v : (store h p u).view p = some m := by unfold Heap.view; rw [own, ha, e]; simp [Heap.write, hm]
    obtain ⟨x1, x2, x3, x4⟩ := u
    simp only [mem, v]; rw [e]; simp only [if_true]; rw [← hm]
  · rw [e]; dsimp only; rw [if_neg hq]
  · rw [e]; simp only [Heap.write]; rw [if_neg]; rintro rfl; exact hb ha
theorem setMemoAt_law : SetMemoAtLaw setMemoAt := by
  intro P hP h w p a ho
  cases a with
  | delete => exact ⟨w, Heap.apart w, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩, by simp, by simp, by simp⟩
  | other n => exact ⟨w, Heap.apart w, fun _ _ => rfl, by simp, fun m e => by cases e; exact ⟨rfl, rfl⟩, by simp, by simp⟩
  | proxy x =>
    cases v : h.view x.unpickler with
    | none =>
      have k : setMemoAt P h p (.proxy x) = (.error stuck, h) := by simp only [setMemoAt, v]
      dsimp only; rw [k]
      exact ⟨w, Heap.apart w, fun _ _ => rfl, by simp, by simp, fun y hy o => by cases hy; simp [Ok, mem, v] at o, by simp⟩
    | some l0 =>
    let l := l0.take (h.own x.unpickler).2.1
    have k : setMemoAt P h p (.proxy x) = (.ok (), (h.alloc l).2.swap p (h.alloc l).1 ((h.own x.unpickler).2.1, (h.own p).2.2)) := by simp only [setMemoAt, v, l]
    have w1 := Heap.alloc_wf w l
    have fr := Heap.fresh w l
    have w2 := Heap.swap_wf w1 (p := p) ((h.own x.unpickler).2.1, (h.own p).2.2) fr (by simp [Heap.alloc])
    have vp : ((h.alloc l).2.swap p (h.alloc l).1 ((h.own x.unpickler).2.1, (h.own p).2.2)).view p = some l := by rw [Heap.swap_view w1 _ fr, if_pos rfl]; simp [Heap.alloc]
    dsimp only; rw [k]
    refine ⟨w2, Heap.apart w2, fun q hq => mem_eq ?_ ?_, by simp, by simp, fun y hy o => ?_, by simp⟩
    · rw [Heap.swap_view w1 _ fr, if_neg hq, Heap.alloc_view w]
    · simp only [Heap.swap]; rw [if_neg hq]; rfl
    · cases hy
      have hl : l0.length = (h.own x.unpickler).2.1 := by simpa [Ok, mem, v] using o
      have tk : l = l0 := List.take_of_length_le (by omega)
      refine ⟨rfl, ?_, ?_, ?_, ?_, fun i => ?_⟩
      · simp only [Ok, mem, vp]; simp [Heap.swap, tk, hl]
      · simp [mem, Heap.swap]
      · simp [mem, Heap.swap]
      · simp [mem, Heap.swap]
      · simp only [Memo.at, mem, vp, v]; rw [tk]
  | dict l =>
    have w1 := Heap.alloc_wf w (blank l.length)
    have fr := Heap.fresh w (blank l.length)
    have m1 : ∀ q, mem (h.alloc (blank l.length)).2 q = mem h q := fun q => mem_eq (Heap.alloc_view w _ q) rfl
    have key : ∀ r u, Puts P l (mem h p) r u → Ok u ∧ setMemoAt P h p (.dict l) = match r with
        | .error e => (.error e, (store (h.alloc (blank l.length)).2 p u).free (some (h.alloc (blank l.length)).1))
        | .ok _ => (.ok (), (store (h.alloc (blank l.length)).2 p u).swap p (h.alloc (blank l.length)).1 (l.length, u.len, u.dict)) := by
      intro r u hr
      refine ⟨puts_ok hP hr ho, ?_⟩
      have := puts_eq hr
      simp only [setMemoAt, m1, this]
      cases r <;> rfl
    have ex : ∃ r u, Puts P l (mem h p) r u := by
      generalize mem h p = u
      clear key m1 fr w1
      induction l generalizing u with
      | nil => exact ⟨_, _, .nil⟩
      | cons e l ih =>
        rcases e with ⟨_ | k, v⟩
        · exact ⟨_, _, .noInt⟩
        · by_cases c : k < -2 ^ 63 ∨ 2 ^ 63 ≤ k
          · exact ⟨_, _, .large c⟩
          · by_cases d : k < 0
            · exact ⟨_, _, .negative (by omega) d⟩
            · obtain ⟨n, rfl⟩ : ∃ n : Nat, k = n := ⟨k.toNat, by omega⟩
              cases q : P u n v with
              | error e => exact ⟨_, _, .fails (by omega) q⟩
              | ok w => obtain ⟨r, z, a⟩ := ih w; exact ⟨r, z, .step (by omega) q a⟩
    obtain ⟨r, u, hr⟩ := ex
    obtain ⟨hu, k⟩ := key r u hr
    have uniq : ∀ r' u', Puts P l (mem h p) r' u' → r' = r ∧ u' = u := fun r' u' h' => by have := (puts_eq h').symm.trans (puts_eq hr); cases this; exact ⟨rfl, rfl⟩
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := store_facts w1 (p := p) (by rw [m1]; exact ho) hu
    have fr2 : ∀ q, ((store (h.alloc (blank l.length)).2 p u).own q).1 ≠ some (h.alloc (blank l.length)).1 := fun q => by rw [s2]; exact fr q
    dsimp only; rw [k]
    cases r with
    | error e =>
      have w2 := Heap.free_wf s1 fr2
      have v : ∀ q, mem ((store (h.alloc (blank l.length)).2 p u).free (some (h.alloc (blank l.length)).1)) q = mem (store (h.alloc (blank l.length)).2 p u) q := fun q => mem_eq (Heap.free_view fr2 q) rfl
      refine ⟨w2, Heap.apart w2, fun q hq => by rw [v, s4 q hq, m1], by simp, by simp, by simp, fun l' r' u' hl h' => ?_⟩
      cases hl; obtain ⟨rfl, rfl⟩ := uniq r' u' h'
      exact ⟨fun e' he => by cases he; exact ⟨rfl, (v p).trans s3⟩, fun he => by cases he⟩
    | ok _ =>
      have hn : (store (h.alloc (blank l.length)).2 p u).cells (h.alloc (blank l.length)).1 = some (blank l.length) := by rw [s6 _ (fr p)]; simp [Heap.alloc]
      have w2 := Heap.swap_wf s1 (p := p) (l.length, u.len, u.dict) fr2 (by rw [hn]; rfl)
      have vp : ((store (h.alloc (blank l.length)).2 p u).swap p (h.alloc (blank l.length)).1 (l.length, u.len, u.dict)).view p = some (blank l.length) := by rw [Heap.swap_view s1 _ fr2, if_pos rfl, hn]
      refine ⟨w2, Heap.apart w2, fun q hq => ?_, by simp, by simp, by simp, fun l' r' u' hl h' => ?_⟩
      · rw [← m1 q, ← s4 q hq]; refine mem_eq ?_ ?_
        · rw [Heap.swap_view s1 _ fr2, if_neg hq]
        · simp only [Heap.swap]; rw [if_neg hq]
      · cases hl; obtain ⟨rfl, rfl⟩ := uniq r' u' h'
        refine ⟨fun e' he => (by cases he), fun _ => ⟨rfl, ?_, ?_, ?_, ?_, fun i => ?_⟩⟩
        · simp only [Ok, mem, vp]; simp [Heap.swap, blank]
        · simp [mem, Heap.swap]
        · simp [mem, Heap.swap]
        · simp [mem, Heap.swap]
        · simp only [Memo.at, mem, vp]; exact at_blank _ i

/-! Wrong functions -/
theorem put_keeps (u : Memo) (i v : Nat) (w : Memo) (h : Ok u) (e : put u i v = .ok w) : Ok w := by
  by_cases c : u.size = 0 ∧ i = 0
  · obtain ⟨a, rfl⟩ := c
    unfold put at e; rw [if_pos (by omega), if_neg (by omega)] at e
    have : ¬0 < (resize u (0 * 2)).size := by simp [resize]
    dsimp only at e; rw [if_neg this] at e; cases e
  · obtain ⟨p1, p2⟩ := put_law u i v h c
    by_cases d : u.size ≤ i ∧ u.len * 2 < i
    · obtain ⟨x, a, b, c, -⟩ := p1 d.1 d.2
      rw [a] at e; cases e; unfold Ok at h ⊢; rw [b, c]; exact h
    · obtain ⟨x, a, b, -⟩ := p2 (by omega)
      rw [a] at e; cases e; exact b
/-- The unpickler 0 has two places with the object 7 at 1 and a dict, 1 has one place with the object 3. All others are without an array. -/
def uh : UHeap := { cells := fun a => if a = 0 then some [none, some 7] else if a = 1 then some [some 3] else none
                    own := fun p => if p = 0 then (some 0, 2, 1, some [(5, 9)]) else if p = 1 then (some 1, 1, 1, none) else (none, 0, 0, none), next := 2 }
theorem uh_wf : uh.Wf := by
  refine ⟨fun p a e => ?_, fun p q a e e' => ?_, fun a ha => ?_⟩
  · simp only [uh] at e ⊢; split at e
    · cases e; rfl
    · split at e
      · cases e; rfl
      · cases e
  · simp only [uh] at e e'
    split at e <;> split at e' <;> (try split at e) <;> (try split at e') <;> first | omega | (cases e; cases e') | cases e
  · simp only [uh] at ha ⊢; rw [if_neg (by omega), if_neg (by omega)]
theorem uh_ok : Ok (mem uh 0) := by unfold Ok; decide +kernel
abbrev SetAt := Put → UHeap → Nat → Arg → Except Exc Unit × UHeap
/-- The unpickler gets the address of the other one's array. -/
def wHu1 : SetAt := fun P h p a => match a with | .proxy x => (.ok (), { h with own := fun q => if q = p then ((h.own x.unpickler).1, (h.own x.unpickler).2.1, (h.own p).2.2) else h.own q }) | a => setMemoAt P h p a
/-- The other unpickler loses its array. -/
def wHu2 : SetAt := fun P h p a => match a with | .proxy x => (.ok (), { h with own := fun q => if q = p then h.own x.unpickler else if q = x.unpickler then (none, 0, 0, none) else h.own q }) | a => setMemoAt P h p a
/-- Count and dict come too. -/
def wHu3 : SetAt := fun P h p a => match a, setMemoAt P h p a with | .proxy x, (r, k) => (r, { k with own := fun q => if q = p then ((k.own p).1, (h.own x.unpickler).2) else k.own q }) | _, r => r
/-- After an exception the memo is as it was. -/
def wHu4 : SetAt := fun P h p a => match setMemoAt P h p a with | (.error e, _) => (.error e, h) | r => r
/-- The items go into the new array, as one would expect. -/
def wHu5 : SetAt := fun P h p a => match a with | .dict l => (match putAll P l ⟨some (blank l.length), l.length, 0, none⟩ with | (.error e, _) => (.error e, h) | (.ok _, u) => (.ok (), store h p u)) | a => setMemoAt P h p a
/-- The dict beside the array is dropped. -/
def wHu6 : SetAt := fun P h p a => match setMemoAt P h p a with | (.ok _, k) => (.ok (), { k with own := fun q => if q = p then ((k.own p).1, (k.own p).2.1, (k.own p).2.2.1, none) else k.own q }) | r => r
theorem wHu1_no : ¬SetMemoAtLaw wHu1 := fun h => absurd ((h put put_keeps uh uh_wf 0 (.proxy ⟨1⟩) uh_ok).1.2.1 0 1 1 (by decide +kernel) (by decide +kernel)) (by decide)
theorem wHu2_no : ¬SetMemoAtLaw wHu2 := fun h => absurd ((h put put_keeps uh uh_wf 0 (.proxy ⟨1⟩) uh_ok).2.2.1 1 (by decide)) (by decide +kernel)
theorem wHu3_no : ¬SetMemoAtLaw wHu3 := fun h => absurd ((h put put_keeps uh uh_wf 0 (.proxy ⟨1⟩) uh_ok).2.2.2.2.2.1 ⟨1⟩ rfl (by unfold Ok; decide +kernel)).2.2.2.2.1 (by decide +kernel)
def auUse {f : SetAt} (h : SetMemoAtLaw f) (l r u) (k : Puts put l (mem uh 0) r u) := (h put put_keeps uh uh_wf 0 (.dict l) uh_ok).2.2.2.2.2.2 l r u rfl k
theorem wHu4_no : ¬SetMemoAtLaw wHu4 := fun h => absurd ((auUse h [(some (0 : Nat), 4), (none, 1)] _ _ (.step (by decide) rfl .noInt)).1 _ rfl).2 (by decide +kernel)
theorem wHu5_no : ¬SetMemoAtLaw wHu5 := fun h => absurd (((auUse h [(some (0 : Nat), 4)] _ _ (.step (by decide) rfl .nil)).2 rfl).2.2.2.2.2 0) (by decide +kernel)
theorem wHu6_no : ¬SetMemoAtLaw wHu6 := fun h => absurd ((auUse h [(some (0 : Nat), 4)] _ _ (.step (by decide) rfl .nil)).2 rfl).2.2.2.2.1 (by decide +kernel)
end PyLean.Pickle.CW.UM
