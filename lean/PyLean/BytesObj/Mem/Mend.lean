import PyLean.BytesObj.Mem.State

/-! `init_len`, Objects/memoryobject.c:597-607, CPython 3.15.2. -/

namespace PyLean.BytesObj.Mem.Mend

open PyLean PyLean.BytesObj.Mem

/-- All index tuples of an array of this shape, last index fastest. -/
def indexTuples : List Nat → List (List Nat)
  | [] => [[]]
  | n :: ns => (List.range n).flatMap fun i => (indexTuples ns).map (i :: ·)

/-- `init_len` gives the number of bytes of all the items: `itemsize` for each index tuple of the shape. -/
def InitLenOf (f : List Int → Int → Int) : Prop :=
  ∀ (shape : List Nat) (itemsize : Int), f (shape.map Int.ofNat) itemsize = (indexTuples shape).length * itemsize

def InitLen : Prop := InitLenOf initLen

theorem tuples_cons (n : Nat) (ns : List Nat) : (indexTuples (n :: ns)).length = n * (indexTuples ns).length := by
  simp only [indexTuples]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [Nat.succ_mul]

theorem foldl_shape : ∀ (shape : List Nat) (a : Int),
    (shape.map Int.ofNat).foldl (· * ·) a = a * (indexTuples shape).length := by
  intro shape
  induction shape with
  | nil => intro a; simp [indexTuples]
  | cons n ns ih =>
    intro a
    rw [List.map_cons, List.foldl_cons, ih, tuples_cons, Int.natCast_mul, Int.mul_assoc]
    rfl

theorem initLen_proven : InitLen := by
  intro shape itemsize
  rw [initLen, foldl_shape, Int.one_mul]

/-- The items counted, not their bytes. -/
theorem noItemsize_wrong : ¬ InitLenOf (fun s _ => initLen s 1) := fun h => absurd (h [3] 2) (by decide)
/-- The first dimension only. -/
theorem firstOnly_wrong : ¬ InitLenOf (fun s n => s.headD 1 * n) := fun h => absurd (h [3, 2] 1) (by decide)
/-- The dimensions added. -/
theorem sum_wrong : ¬ InitLenOf (fun s n => s.foldl (· + ·) 0 * n) := fun h => absurd (h [3, 2] 1) (by decide)
/-- Any number (the review's). -/
theorem constant_wrong (k : Int) : ¬ InitLenOf (fun _ _ => k) := fun h => by
  have a := h [1] 1; have b := h [1] 2
  simp [indexTuples] at a b; omega

end PyLean.BytesObj.Mem.Mend
