import PyLean.CoreLibs.Hamt.Obj

/-!
The arrays of the nodes as C has them (Python/hamt.c, CPython 3.15.2): b_array and c_array with one cell for a key and one for a value, and NULL. The functions that
make a node and copy an array work on these cells; `raw` gives the cells of the slots that the other functions work on.
-/

namespace PyLean.CoreLibs.Hamt

variable {O : Type}

/-- NULL, a key or value, or a node -/
abbrev Cell (O : Type) := Option (O ⊕ Node O)
def slotRaw : Slot O → List (Cell O)
  | .inl (k, v) => [some (.inl k), some (.inl v)]
  | .inr n => [none, some (.inr n)]
def raw (l : List (Slot O)) : List (Cell O) := l.flatMap slotRaw

/-- `for (; i < n; i++) dst[i - off] = src[i];`, the number is n - i -/
def copy (src : List (Option α)) (off : Nat) : Nat → Nat → List (Option α) → List (Option α)
  | 0, _, dst => dst
  | n + 1, i, dst => copy src off n (i + 1) (dst.set (i - off) (src[i]?.join))
/-- hamt_node_bitmap_new() (:491-526): b_bitmap and the cells -/
def bitmapNew_ (size : Nat) : H32 × List (Cell O) := if size = 0 then (0#32, []) else (0#32, List.replicate size none)
/-- hamt_node_bitmap_clone() (:535-553) -/
def bitmapClone_ (n : H32 × List (Cell O)) : H32 × List (Cell O) := (n.1, copy n.2 0 n.2.length 0 (bitmapNew_ n.2.length).2)
/-- hamt_node_bitmap_clone_without() (:556-583) -/
def cloneWithoutRaw_ (n : H32 × List (Cell O)) (bit : H32) : H32 × List (Cell O) :=
  let idx := bitindex_ n.1 bit
  (n.1 &&& ~~~bit, copy n.2 2 (n.2.length - (2 * idx + 2)) (2 * idx + 2) (copy n.2 0 (2 * idx) 0 (bitmapNew_ (n.2.length - 2)).2))
/-- hamt_node_collision_new() (:1216-1242): c_hash and the cells -/
def collisionNew_ (hash : H32) (size : Nat) : H32 × List (Cell O) := (hash, List.replicate size none)
/-- hamt_node_array_new() (:1564-1582), hamt_node_array_clone() (:1585-1605): a_count and a_array -/
def arrayNew_ (count : Int) : Int × List (Option (Node O)) := (count, List.replicate arraySize none)
def arrayClone_ (n : Int × List (Option (Node O))) : Int × List (Option (Node O)) := (n.1, copy n.2 0 arraySize 0 (arrayNew_ (O := O) n.1).2)

theorem copy_len {src : List (Option α)} {off} : ∀ {n i dst}, (copy src off n i dst).length = dst.length
  | 0, _, _ => rfl
  | n + 1, i, dst => by unfold copy; rw [copy_len]; exact List.length_set
theorem copy_get {src : List (Option α)} {off} : ∀ {n i dst j}, off ≤ i → i + n ≤ src.length → j < dst.length →
    (copy src off n i dst)[j]? = if i ≤ j + off ∧ j + off < i + n then src[j + off]? else dst[j]?
  | 0, i, dst, j, _, _, _ => by unfold copy; rw [ite_eq_right (by omega)]
  | n + 1, i, dst, j, h, l, k => by
    unfold copy
    rw [copy_get (by omega) (by omega) (by rw [List.length_set]; exact k)]
    by_cases c : i + 1 ≤ j + off ∧ j + off < i + 1 + n
    · rw [ite_eq_left c, ite_eq_left (by omega)]
    · rw [ite_eq_right c]
      by_cases e : i = j + off
      · subst e
        rw [ite_eq_left (by omega), show j + off - off = j by omega, List.getElem?_set_self k, List.getElem?_eq_getElem (by omega)]; rfl
      · rw [ite_eq_right (by omega), List.getElem?_set_ne (by omega)]
theorem new_len {n : Nat} : (bitmapNew_ (O := O) n).2 = List.replicate n none := by
  unfold bitmapNew_
  by_cases h : n = 0
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h]
theorem clone_ok (n : H32 × List (Cell O)) : bitmapClone_ n = n := by
  unfold bitmapClone_; rw [new_len]
  refine Prod.ext rfl (List.ext_getElem? fun j => ?_)
  by_cases h : j < n.2.length
  · rw [copy_get (Nat.le_refl 0) (by omega) (by rw [List.length_replicate]; exact h), ite_eq_left (by omega)]; rfl
  · rw [List.getElem?_eq_none (by rw [copy_len, List.length_replicate]; omega), List.getElem?_eq_none (by omega)]
theorem arrayClone_ok (n : Int × List (Option (Node O))) (l : n.2.length = 32) : arrayClone_ n = n := by
  unfold arrayClone_ arrayNew_ arraySize
  refine Prod.ext rfl (List.ext_getElem? fun j => ?_)
  by_cases h : j < 32
  · rw [copy_get (Nat.le_refl 0) (by omega) (by rw [List.length_replicate]; exact h), ite_eq_left (by omega)]; rfl
  · rw [List.getElem?_eq_none (by rw [copy_len, List.length_replicate]; omega), List.getElem?_eq_none (by omega)]
/-- Without the two cells of a pair: C and D are what stands before and behind it. -/
theorem cloneWithout_ok {bm bit : H32} {C D : List (Cell O)} {a b} (h : C.length = 2 * bitindex_ bm bit) : cloneWithoutRaw_ (bm, C ++ a :: b :: D) bit = (bm &&& ~~~bit, C ++ D) := by
  unfold cloneWithoutRaw_; dsimp only; rw [new_len, ← h]
  refine Prod.ext rfl (List.ext_getElem? fun j => ?_)
  have ln : (C ++ a :: b :: D).length = C.length + D.length + 2 := by simp; omega
  dsimp only; rw [ln]
  by_cases l : j < C.length + D.length
  · rw [copy_get (by omega) (by rw [ln]; omega) (by rw [copy_len, List.length_replicate]; omega)]
    by_cases c : j < C.length
    · rw [ite_eq_right (by omega), copy_get (by omega) (by rw [ln]; omega) (by rw [List.length_replicate]; omega), ite_eq_left (by omega)]
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left c]; rfl
    · rw [ite_eq_left (by omega), List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), show j + 2 - C.length = (j - C.length) + 1 + 1 by omega]; rfl
  · rw [List.getElem?_eq_none (by rw [copy_len, copy_len, List.length_replicate]; omega), List.getElem?_eq_none (by rw [List.length_append]; omega)]
theorem raw_len {l : List (Slot O)} : (raw l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => unfold raw at ih ⊢; rw [List.flatMap_cons, List.length_append, ih]; rcases x with ⟨k, v⟩ | n <;> simp [slotRaw] <;> omega
/-- The model of clone_without over slots is that over cells. -/
theorem cloneWithout_raw {bm bit : H32} {l : List (Slot O)} (h : bitindex_ bm bit < l.length) : ∃ m, cloneWithout_ bm l bit = .bitmap (bm &&& ~~~bit) m ∧ cloneWithoutRaw_ (bm, raw l) bit = (bm &&& ~~~bit, raw m) := by
  refine ⟨_, rfl, ?_⟩
  have e : l = l.take (bitindex_ bm bit) ++ l[bitindex_ bm bit] :: l.drop (bitindex_ bm bit + 1) := by rw [← List.drop_eq_getElem_cons h, List.take_append_drop]
  have r : ∀ A B : List (Slot O), raw (A ++ B) = raw A ++ raw B := fun _ _ => List.flatMap_append
  have t : (raw (l.take (bitindex_ bm bit))).length = 2 * bitindex_ bm bit := by rw [raw_len, List.length_take]; omega
  rw [r]
  have e2 : raw l = raw (l.take (bitindex_ bm bit)) ++ (slotRaw l[bitindex_ bm bit] ++ raw (l.drop (bitindex_ bm bit + 1))) := by
    have := congrArg raw e; rw [r] at this; exact this
  rw [e2]
  rcases l[bitindex_ bm bit] with ⟨k, v⟩ | n <;> exact cloneWithout_ok t
end PyLean.CoreLibs.Hamt
