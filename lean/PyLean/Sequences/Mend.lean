import PyLean.Sequences.ArrayBytes
import PyLean.Sequences.DequeProps

/-!
`array.byteswap` byte by byte (Modules/arraymodule.c:1602-1697) and `deque.rotate` for every deque and
every `n` (Modules/_collectionsmodule.c:955-1076, :1091-1097), CPython 3.15.2.
-/

namespace PyLean.Sequences.Mend

open PyLean PyLean.Sequences

/-- Where byte `j` of an item comes from: the mirror place in the item, or for the complex typecodes
`Zf` and `Zd` the mirror place in its half. -/
def mirror (tc : TC) (j : Nat) : Nat :=
  let n := tc.itemsize.toNat
  if tc = .Zf ∨ tc = .Zd then (if j < n / 2 then n / 2 - 1 - j else n + n / 2 - 1 - j) else n - 1 - j

/-- `a.byteswap()`: as many items, each byte of each from its mirror place, and nothing else changed. -/
def ByteswapOf (swap : Arr → Arr) : Prop :=
  ∀ a : Arr, a.WF → swap a = { a with items := (swap a).items } ∧ (swap a).items.length = a.items.length ∧
    ∀ (k : Nat) (hk : k < a.items.length), ∃ y, (swap a).items[k]? = some y ∧
      (itemBytes a.tc y).length = a.tc.itemsize.toNat ∧
      ∀ j < a.tc.itemsize.toNat, (itemBytes a.tc y)[j]? = (itemBytes a.tc a.items[k])[mirror a.tc j]?

def Byteswap : Prop := ByteswapOf arrByteswap

theorem reverse_get (l : List Nat) (n j : Nat) (hn : l.length = n) (hj : j < n) :
    l.reverse[j]? = l[n - 1 - j]? := by
  rw [List.getElem?_reverse (by omega), hn]

theorem halves_get (l : List Nat) (m j : Nat) (hn : l.length = 2 * m) (hj : j < 2 * m) :
    ((l.take m).reverse ++ (l.drop m).reverse)[j]? = l[if j < m then m - 1 - j else 2 * m + m - 1 - j]? := by
  have h1 : (l.take m).length = m := by simp; omega
  have h2 : (l.drop m).length = m := by simp; omega
  by_cases h : j < m
  · rw [List.getElem?_append_left (by simp; omega), reverse_get _ m j h1 h, if_pos h, List.getElem?_take_of_lt (by omega)]
  · rw [List.getElem?_append_right (by simp; omega), if_neg h]
    simp only [List.length_reverse, h1]
    rw [reverse_get _ m _ h2 (by omega), List.getElem?_drop]
    congr 1; omega

theorem byteswap_proven : Byteswap := by
  intro a _
  refine ⟨rfl, by simp [arrByteswap], fun k hk => ⟨itemOfBytes a.tc (swapBytes a.tc (itemBytes a.tc a.items[k])), ?_,
    length_itemBytes _ _, fun j hj => ?_⟩⟩
  · simp [arrByteswap, hk]
  · rw [swapped_item]
    have hl := length_itemBytes a.tc a.items[k]
    generalize itemBytes a.tc a.items[k] = bs at hl
    revert hl hj
    cases a.tc <;> intro hj hl <;>
      first
      | exact halves_get bs 4 j hl hj
      | exact halves_get bs 8 j hl hj
      | exact reverse_get bs _ j hl hj

def shorts : Arr := { tc := .h, items := [1], allocated := 1, hasBuf := true, exports := 0, tname := "array.array" }
def complexes : Arr := { tc := .Zf, items := [1], allocated := 1, hasBuf := true, exports := 0, tname := "array.array" }

theorem shorts_wf : shorts.WF := by unfold Arr.WF; decide
theorem complexes_wf : complexes.WF := by unfold Arr.WF; decide

/-- Nothing done (the review's). -/
theorem idle_wrong : ¬ ByteswapOf id := fun h => by
  obtain ⟨y, h1, _, h2⟩ := (h shorts shorts_wf).2.2 0 (by decide)
  have : (1 : Int) = y := by simpa [shorts] using h1
  subst this
  exact absurd (h2 0 (by decide)) (by decide)
/-- The two halves of a complex number exchanged, all its bytes reversed. -/
theorem wholeComplex_wrong : ¬ ByteswapOf (fun a => Arr.mk a.tc
    (a.items.map fun x => itemOfBytes a.tc (itemBytes a.tc x).reverse) a.allocated a.hasBuf a.exports a.tname) := fun h => by
  obtain ⟨y, h1, _, h2⟩ := (h complexes complexes_wf).2.2 0 (by decide)
  have : itemOfBytes .Zf (itemBytes .Zf 1).reverse = y := by simpa [complexes] using h1
  subst this
  exact absurd (h2 3 (by decide)) (by decide)
/-- The items reversed instead of their bytes. -/
theorem reversesItems_wrong : ¬ ByteswapOf arrReverse := fun h => by
  obtain ⟨y, h1, _, h2⟩ := (h shorts shorts_wf).2.2 0 (by decide)
  have e : (arrReverse shorts).items[0]? = some 1 := by decide
  rw [e] at h1; cases h1
  exact absurd (h2 0 (by decide)) (by decide)

/-! ## `deque.rotate` -/

/-- `d.rotate(n)`: the item at place `j` comes from place `j - n`, counted round the deque. The empty
deque and one with one item stay as they are, `state` included. -/
def RotateOf (rot : {α : Type} → [Inhabited α] → Deque α → Int → Py (Deque α)) : Prop :=
  ∀ (α : Type) [Inhabited α] (d : Deque α) (n : Int), d.WF →
    (n < ssizeMin ∨ ssizeMax < n → rot d n = .error (.overflowError "Python int too large to convert to C ssize_t")) ∧
    (ssizeMin ≤ n → n ≤ ssizeMax →
      (d.items.length ≤ 1 → rot d n = .ok d) ∧
      ∃ d', rot d n = .ok d' ∧ d'.WF ∧ d'.maxlen = d.maxlen ∧ d'.items.length = d.items.length ∧
        ∀ j < d.items.length, d'.items[j]? = d.items[(((j : Int) - n) % d.items.length).toNat]?)

def Rotate : Prop := RotateOf fun d n => d.rotate n

theorem rotLi_get {α : Type} (l : List α) (n : Int) (j : Nat) (hj : j < l.length) :
    (rotLi (-n) l)[j]? = l[(((j : Int) - n) % l.length).toNat]? := by
  have hp : (0 : Int) < l.length := by omega
  have k0 := Int.emod_nonneg (-n) (show (l.length : Int) ≠ 0 by omega)
  have k1 := Int.emod_lt_of_pos (-n) hp
  have e : ((j : Int) - n) % l.length = ((-n) % l.length + j) % l.length := by
    rw [Int.emod_add_emod]; congr 1; omega
  rw [e]
  unfold rotLi rotL
  generalize (-n) % (l.length : Int) = k at k0 k1 ⊢
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le k0
  simp only [Int.toNat_natCast]
  by_cases h : k + j < l.length
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_drop, Int.emod_eq_of_lt (by omega) (by omega)]
    congr 1
  · rw [List.getElem?_append_right (by simp; omega), List.length_drop, List.getElem?_take_of_lt (by omega)]
    have : ((k : Int) + j) % l.length = k + j - l.length := by
      rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; congr 1; omega

theorem rotate_proven : Rotate := by
  intro α _ d n h
  refine ⟨fun hn => ?_, fun h0 h1 => ?_⟩
  · simp only [Deque.rotate, asSsize, bind, Except.bind]
    rw [if_neg (by omega)]
  · have hr : d.rotate n = d.rotateC n := by
      simp only [Deque.rotate, asSsize, bind, Except.bind]
      rw [if_pos ⟨h0, h1⟩]
    obtain ⟨d', hc, w, i, m⟩ := Deque.rotateC_wf d n h
    refine ⟨fun hl => ?_, d', hr.trans hc, w, m, by rw [i, length_rotLi], fun j hj => by rw [i]; exact rotLi_get _ _ _ hj⟩
    refine hr.trans ?_
    rw [Deque.rotateC, if_pos (by rw [Deque.size_eq]; omega)]

def d0 : Deque Nat := Deque.new
theorem d0_wf : d0.WF := new_wf "deque" (-1) (.inl rfl)

def d3 : Deque Nat := ⟨0, 2, [1, 2, 3], -1, 0, "deque"⟩
theorem d3_wf : d3.WF := by
  refine ⟨?_, ?_⟩
  · rw [Deque.layout_iff]; decide
  · rw [Deque.maxOk_iff]; decide

/-- `IndexError` for an empty deque (the review's), as `pop` has. -/
theorem emptyRaises_wrong : ¬ RotateOf (fun d n => if d.items.length = 0 then .error (.indexError "pop from an empty deque")
    else d.rotate n) := fun h =>
  absurd (((h Nat d0 1 d0_wf).2 (by decide) (by decide)).1 (by decide)) (by simp [d0, Deque.new])
/-- Rotation to the left (the empty deque right). -/
theorem left_wrong : ¬ RotateOf (fun d n => d.rotate (-n)) := fun h => by
  obtain ⟨d', h1, _, _, _, h2⟩ := ((h Nat d3 1 d3_wf).2 (by decide) (by decide)).2
  have e : d3.rotate (-1) = .ok { d3 with left := d3.left + 1, right := d3.right + 1, items := [2, 3, 1], state := d3.state + 1 } := by
    decide +kernel
  have h1 : d3.rotate (-1) = .ok d' := h1
  rw [e] at h1
  injection h1 with h1
  subst h1
  exact absurd (h2 0 (by decide)) (by decide)
/-- No reduction modulo the length: nothing done for `n` above it. -/
theorem noModulo_wrong : ¬ RotateOf (fun d n => if n > d.items.length ∧ n ≤ ssizeMax then .ok d else d.rotate n) := fun h => by
  obtain ⟨d', h1, _, _, _, h2⟩ := ((h Nat d3 4 d3_wf).2 (by decide) (by decide)).2
  have e : (Except.ok d3 : Py (Deque Nat)) = .ok d' := (if_pos (by decide)).symm.trans h1
  injection e with e
  subst e
  exact absurd (h2 0 (by decide)) (by decide)

end PyLean.Sequences.Mend
