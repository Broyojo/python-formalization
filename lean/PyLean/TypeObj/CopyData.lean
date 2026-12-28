import PyLean.TypeObj.PropsAbstractBufC

/-!
`PyObject_CopyData(dest, src)`, `Objects/abstract.c:679-747`, over the `Py_buffer` record and the
byte memory of `AbstractBufC.lean`. The state of the slot functions is the memory with anything
else (`Mem × τ`), so a `__buffer__` or `__release_buffer__` may write too.
-/

namespace PyLean.TypeObj.BufC

open PyLean

/-- `PyBUF_FULL`, `Include/pybuffer.h:133`: `INDIRECT | WRITABLE | FORMAT`. -/
def bufFULL : Int := 0x11d
/-- `PyBUF_FULL_RO`, `Include/pybuffer.h:134`. -/
def bufFULLRO : Int := 0x11c

/-- `n` bytes from the address `a`. -/
def readBytes (m : Mem) (a : Int) (n : Nat) : List Nat := (List.range n).map fun (k : Nat) => m (a + (k : Int))

/-- The loop of `:734-740`: the index goes on first, so the element `(0, ..., 0)` comes last. -/
def copyDataLoop (vd vs : View) (shape : List Int) : Nat → List Int → Mem → Mem
  | 0, _, m => m
  | n + 1, idx, m =>
    let idx := addOneC idx shape
    let dptr := getPointerC (readPtr m) vd idx
    let sptr := getPointerC (readPtr m) vs idx
    copyDataLoop vd vs shape n idx (memcpy m dptr (readBytes m sptr vs.itemsize.toNat))

/-- `PyObject_CopyData`, `Objects/abstract.c:679-747`; `-1` is an exception, `0` is `()`. `oom`: the index array cannot
be allocated. -/
def copyData {τ : Type} (oom : Bool) (relOf : Nat → Option (View → Mem × τ → Mem × τ)) (tD tS : BufSlots (Mem × τ)) :
    SPy (Mem × τ) Unit := fun s =>
  if tD.getbuffer.isNone || tS.getbuffer.isNone then
    (.error (.typeError "both destination and source must be bytes-like objects"), s)
  else
    match getBuffer tD bufFULL s with
    | (.error e, s) => (.error e, s)
    | (.ok vd, s) =>
      match getBuffer tS bufFULLRO s with
      | (.error e, s) => (.error e, (bufferRelease relOf vd s).2)
      | (.ok vs, s) =>
        let done (r : Py Unit) (s : Mem × τ) := (r, (bufferRelease relOf vs (bufferRelease relOf vd s).2).2)
        if vd.len < vs.len then done (.error (bufferError "destination is too small to receive data from source")) s
        else if (isContiguous vd.toBufView 'C' && isContiguous vs.toBufView 'C') ||
            (isContiguous vd.toBufView 'F' && isContiguous vs.toBufView 'F') then
          done (.ok ()) (memcpy s.1 vd.buf (readBytes s.1 vs.buf vs.len.toNat), s.2)
        else if oom then done (.error (.named "MemoryError" "")) s
        else
          let shape := ((vs.read vs.shape).getD []).take vs.ndim.toNat
          let elements := shape.foldl (· * ·) 1
          done (.ok ()) (copyDataLoop vd vs shape elements.toNat (List.replicate vs.ndim.toNat 0) s.1, s.2)

/-! ## The specification -/

/-- `strides[0] * index[0] + strides[1] * index[1] + ...`. -/
def dot : List Int → List Int → Int
  | s :: ss, i :: is => s * i + dot ss is
  | _, _ => 0

/-- What a full view without suboffsets has: a shape and strides of `ndim` numbers, no negative length. -/
structure Plain (v : View) (shape strides : List Int) : Prop where
  h_shape : v.shape = .arr shape
  h_strides : v.strides = .arr strides
  h_sub : v.suboffsets = .null
  h_ndim : v.ndim = shape.length
  h_len : strides.length = shape.length
  h_pos : ∀ d ∈ shape, 0 ≤ d
  h_item : 0 ≤ v.itemsize

/-- The memory `m'` after a copy of elements from `m`: the item at each index of the source's shape is at the same index of the
destination, and no other byte changed. -/
def Copied (vd vs : View) (shape std sts : List Int) (m m' : Mem) : Prop :=
  (∀ idx, InRange idx shape → ∀ k : Int, 0 ≤ k → k < vs.itemsize →
    m' (vd.buf + dot std idx + k) = m (vs.buf + dot sts idx + k)) ∧
  (∀ a, (∀ idx, InRange idx shape → ¬ (vd.buf + dot std idx ≤ a ∧ a < vd.buf + dot std idx + vs.itemsize)) → m' a = m a)

/-- No two items of the destination share a byte, and none shares one with an item of the source. -/
def Apart (vd vs : View) (shape std sts : List Int) : Prop :=
  (∀ i j, InRange i shape → InRange j shape → i ≠ j → ∀ k l : Int, 0 ≤ k → k < vs.itemsize → 0 ≤ l → l < vs.itemsize →
    vd.buf + dot std i + k ≠ vd.buf + dot std j + l) ∧
  (∀ i j, InRange i shape → InRange j shape → ∀ k l : Int, 0 ≤ k → k < vs.itemsize → 0 ≤ l → l < vs.itemsize →
    vd.buf + dot std i + k ≠ vs.buf + dot sts j + l)

/-- Both views are contiguous in C order, or both in Fortran order. -/
def SameOrder (vd vs : View) : Prop :=
  (isContiguous vd.toBufView 'C' = true ∧ isContiguous vs.toBufView 'C' = true) ∨
  (isContiguous vd.toBufView 'F' = true ∧ isContiguous vs.toBufView 'F' = true)

/-- What a function has to do to be `PyObject_CopyData`: the order of the calls, each error, and the bytes. -/
def CopyDataOf (F : (τ : Type) → Bool → (Nat → Option (View → Mem × τ → Mem × τ)) → BufSlots (Mem × τ) → BufSlots (Mem × τ) →
    SPy (Mem × τ) Unit) : Prop :=
  ∀ (τ : Type) (oom : Bool) (relOf : Nat → Option (View → Mem × τ → Mem × τ)) (nD nS : String) (s : Mem × τ),
    -- no buffer: nothing is called
    (∀ gD gS, gD = none ∨ gS = none → F τ oom relOf ⟨nD, gD⟩ ⟨nS, gS⟩ s =
      (.error (.typeError "both destination and source must be bytes-like objects"), s)) ∧
    -- the destination is asked first, for a full writable buffer
    (∀ gD gS e s1, gD bufFULL s = (.error e, s1) → F τ oom relOf ⟨nD, some gD⟩ ⟨nS, some gS⟩ s = (.error e, s1)) ∧
    (∀ gD gS vd s1 e s2, gD bufFULL s = (.ok vd, s1) → gS bufFULLRO s1 = (.error e, s2) →
      F τ oom relOf ⟨nD, some gD⟩ ⟨nS, some gS⟩ s = (.error e, (bufferRelease relOf vd s2).2)) ∧
    -- both buffers: one outcome and one new memory, then the destination and after it the source are released
    (∀ gD gS vd s1 vs m t, gD bufFULL s = (.ok vd, s1) → gS bufFULLRO s1 = (.ok vs, (m, t)) →
      ∃ r m', F τ oom relOf ⟨nD, some gD⟩ ⟨nS, some gS⟩ s = (r, (bufferRelease relOf vs (bufferRelease relOf vd (m', t)).2).2) ∧
        (vd.len < vs.len → r = .error (.named "BufferError" "destination is too small to receive data from source") ∧ m' = m) ∧
        (vs.len ≤ vd.len → SameOrder vd vs → r = .ok () ∧
          (∀ k : Int, 0 ≤ k → k < vs.len → m' (vd.buf + k) = m (vs.buf + k)) ∧
          (∀ a, ¬ (vd.buf ≤ a ∧ a < vd.buf + vs.len) → m' a = m a)) ∧
        (vs.len ≤ vd.len → ¬ SameOrder vd vs → oom = true → r = .error (.named "MemoryError" "") ∧ m' = m) ∧
        (vs.len ≤ vd.len → ¬ SameOrder vd vs → oom = false → r = .ok () ∧
          ∀ shape std sts shD, Plain vd shD std → Plain vs shape sts → shD.length = shape.length →
            Apart vd vs shape std sts → Copied vd vs shape std sts m m'))

def CopyDataExact : Prop := CopyDataOf fun _ => copyData

/-! ## Proof -/

theorem getPointerGo_plain (mem : Int → Int) : ∀ (ss is : List Int) (p : Int), getPointerGo mem ss none is p = p + dot ss is
  | [], is, p => by cases is <;> simp [getPointerGo, dot]
  | s :: ss, [], p => by simp [getPointerGo, dot]
  | s :: ss, i :: is, p => by simp only [getPointerGo, dot]; rw [getPointerGo_plain mem ss is]; omega

theorem getPointerC_plain {v : View} {shape strides : List Int} (h : Plain v shape strides) (mem : Int → Int) (idx : List Int) :
    getPointerC mem v idx = v.buf + dot strides idx := by
  have h1 : v.ndim.toNat = strides.length := by rw [h.h_ndim, h.h_len]; simp
  unfold getPointerC
  rw [h.h_strides, h.h_sub, h1]
  simp only [View.read, Option.getD_some, List.take_length, Option.map_none]
  exact getPointerGo_plain _ _ _ _

theorem memcpy_read (m : Mem) (d s : Int) (n : Nat) (a : Int) :
    memcpy m d (readBytes m s n) a = if d ≤ a ∧ a < d + n then m (s + (a - d)) else m a := by
  unfold memcpy readBytes
  simp only [List.length_map, List.length_range]
  split
  · rename_i h
    have h1 : (a - d).toNat < n := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h1, Option.map_some, Option.getD_some]
    congr 1; omega
  · rfl

theorem odoValF_inj : ∀ (i j shape : List Int), InRange i shape → InRange j shape → odoValF i shape = odoValF j shape → i = j
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, [], _, h, _ => by simp [InRange] at h
  | [], _ :: _, _ :: _, h, _, _ => by simp [InRange] at h
  | _ :: _, [], [], h, _, _ => by simp [InRange] at h
  | _ :: _, [], _ :: _, _, h, _ => by simp [InRange] at h
  | _ :: _, _ :: _, [], h, _, _ => by simp [InRange] at h
  | i :: is, j :: js, s :: ss, h1, h2, h => by
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3⟩ := h2
    simp only [odoValF] at h
    have e1 : i = j := by
      have k1 := Int.add_mul_emod_self_left i s (odoValF is ss)
      have k2 := Int.add_mul_emod_self_left j s (odoValF js ss)
      rw [h, k2, Int.emod_eq_of_lt a1 a2, Int.emod_eq_of_lt b1 b2] at k1
      exact k1.symm
    subst e1
    have e2 : odoValF is ss = odoValF js ss := Int.eq_of_mul_eq_mul_left (show s ≠ 0 by omega) (by omega)
    rw [odoValF_inj is js ss a3 b3 e2]

theorem odoValC_inj {i j shape : List Int} (h1 : InRange i shape) (h2 : InRange j shape) (h : odoValC i shape = odoValC j shape) : i = j := by
  have := odoValF_inj _ _ _ (inRange_reverse _ _ h1) (inRange_reverse _ _ h2) h
  exact List.reverse_inj.1 this

theorem foldl_prodL : ∀ (l : List Int) (a : Int), l.foldl (· * ·) a = a * prodL l
  | [], a => by simp [prodL]
  | x :: l, a => by simp only [List.foldl, prodL]; rw [foldl_prodL l, Int.mul_assoc]

/-- After `n` rounds the items at the first `n` indices of the walk have arrived. -/
theorem loop_copies {vd vs : View} {shape shD std sts : List Int} (hd : Plain vd shD std) (hs : Plain vs shape sts)
    (ha : Apart vd vs shape std sts) (m0 : Mem) : ∀ (n : Nat) (idx : List Int) (m : Mem) (S : List Int → Prop),
    InRange idx shape → (∀ i, S i → InRange i shape) →
    (∀ i, S i → ∀ k : Int, 0 ≤ k → k < vs.itemsize → m (vd.buf + dot std i + k) = m0 (vs.buf + dot sts i + k)) →
    (∀ a, (∀ i, InRange i shape → ¬ (vd.buf + dot std i ≤ a ∧ a < vd.buf + dot std i + vs.itemsize)) → m a = m0 a) →
    let m' := copyDataLoop vd vs shape n idx m
    (∀ i, (S i ∨ ∃ k, 1 ≤ k ∧ k ≤ n ∧ i = odoIter addOneC shape k idx) → ∀ k : Int, 0 ≤ k → k < vs.itemsize →
      m' (vd.buf + dot std i + k) = m0 (vs.buf + dot sts i + k)) ∧
    (∀ a, (∀ i, InRange i shape → ¬ (vd.buf + dot std i ≤ a ∧ a < vd.buf + dot std i + vs.itemsize)) → m' a = m0 a)
  | 0, idx, m, S, _, _, h1, h2 => by
    refine ⟨?_, h2⟩
    rintro i (hi | ⟨k, k1, k2, _⟩)
    · exact h1 i hi
    · omega
  | n + 1, idx, m, S, hr, hS, h1, h2 => by
    have hr' := (addOneCExact_proven idx shape hr).1
    generalize hj : addOneC idx shape = j at *
    have hit := hs.h_item
    have hc : (vs.itemsize.toNat : Int) = vs.itemsize := by omega
    have hsrc : ∀ k : Int, 0 ≤ k → k < vs.itemsize → m (vs.buf + dot sts j + k) = m0 (vs.buf + dot sts j + k) := by
      intro k k1 k2
      apply h2
      intro i hi hin
      exact ha.2 i j hi hr' (vs.buf + dot sts j + k - (vd.buf + dot std i)) k (by omega) (by omega) k1 k2 (by omega)
    have step := loop_copies hd hs ha m0 n j
      (memcpy m (vd.buf + dot std j) (readBytes m (vs.buf + dot sts j) vs.itemsize.toNat)) (fun i => S i ∨ i = j) hr'
      (by rintro i (hi | rfl); exact hS i hi; exact hr')
      (by
        intro i hi k k1 k2
        rw [memcpy_read, hc]
        by_cases hij : i = j
        · subst hij
          rw [if_pos (by omega), show vs.buf + dot sts i + (vd.buf + dot std i + k - (vd.buf + dot std i)) = vs.buf + dot sts i + k by omega]
          exact hsrc k k1 k2
        · have hSi : S i := by rcases hi with hi | hi; exact hi; exact absurd hi hij
          rw [if_neg]
          · exact h1 i hSi k k1 k2
          · intro hin
            exact ha.1 i j (hS i hSi) hr' hij k (vd.buf + dot std i + k - (vd.buf + dot std j)) k1 k2 (by omega) (by omega) (by omega))
      (by
        intro a h3
        rw [memcpy_read, hc, if_neg (h3 j hr')]
        exact h2 a h3)
    have e : copyDataLoop vd vs shape (n + 1) idx m =
        copyDataLoop vd vs shape n j (memcpy m (vd.buf + dot std j) (readBytes m (vs.buf + dot sts j) vs.itemsize.toNat)) := by
      simp only [copyDataLoop, hj, getPointerC_plain hd, getPointerC_plain hs]
    simp only at step ⊢
    rw [e]
    refine ⟨?_, step.2⟩
    rintro i (hi | ⟨k, k1, k2, hk⟩)
    · exact step.1 i (Or.inl (Or.inl hi))
    · by_cases h : k = 1
      · subst h
        exact step.1 i (Or.inl (Or.inr (by rw [hk]; simp only [odoIter, hj])))
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        exact step.1 i (Or.inr ⟨k', by omega, by omega, by rw [hk]; simp only [odoIter, hj]⟩)

theorem loop_all {vd vs : View} {shape shD std sts : List Int} (hd : Plain vd shD std) (hs : Plain vs shape sts)
    (ha : Apart vd vs shape std sts) (m : Mem) :
    Copied vd vs shape std sts m (copyDataLoop vd vs shape (prodL shape).toNat (List.replicate shape.length 0) m) := by
  by_cases hp : ∀ d ∈ shape, 0 < d
  · have hz := inRange_zero shape hp
    have h := loop_copies hd hs ha m (prodL shape).toNat _ m (fun _ => False) hz (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ => rfl)
    refine ⟨fun idx hi => h.1 idx (Or.inr ?_), h.2⟩
    obtain ⟨b1, b2, b3⟩ := inRange_bounds _ _ (inRange_reverse idx shape hi)
    rw [prodL_reverse] at b2 b3
    have b1' : 0 ≤ odoValC idx shape := b1
    have b2' : odoValC idx shape < prodL shape := b2
    -- the index of rank r is reached in round r, the first one in the last round
    refine ⟨if odoValC idx shape = 0 then (prodL shape).toNat else (odoValC idx shape).toNat, by split <;> omega, by split <;> omega, ?_⟩
    obtain ⟨_, _, c1, c2⟩ := fromContiguousOrder_proven shape
      (if odoValC idx shape = 0 then (prodL shape).toNat else (odoValC idx shape).toNat) hp
    apply odoValC_inj hi c1
    rw [c2]
    split
    · rename_i h0
      rw [h0, show (((prodL shape).toNat : Nat) : Int) = prodL shape by omega, Int.emod_self]
    · rw [Int.toNat_of_nonneg b1', Int.emod_eq_of_lt b1' b2']
  · obtain ⟨d, hd1, hd2⟩ : ∃ d ∈ shape, ¬ 0 < d := by
      apply Classical.byContradiction; intro h
      exact hp fun d hd => Classical.byContradiction fun h2 => h ⟨d, hd, h2⟩
    have hd0 : d = 0 := by have := hs.h_pos d hd1; omega
    subst hd0
    have hzero : ∀ l : List Int, (0 : Int) ∈ l → prodL l = 0 := by
      intro l; induction l with
      | nil => intro h; cases h
      | cons x l ih =>
        intro h
        rcases List.mem_cons.1 h with h | h
        · simp [prodL, ← h]
        · simp [prodL, ih h]
    have hno : ∀ (l i : List Int), (0 : Int) ∈ l → ¬ InRange i l := by
      intro l; induction l with
      | nil => intro i h; cases h
      | cons x l ih =>
        intro i h hi
        cases i with
        | nil => simp [InRange] at hi
        | cons y i =>
          obtain ⟨g1, g2, g3⟩ := hi
          rcases List.mem_cons.1 h with h | h
          · omega
          · exact ih i h g3
    rw [hzero shape hd1]
    exact ⟨fun idx hi => absurd hi (hno shape idx hd1), fun _ _ => rfl⟩

theorem copyDataExact_proven : CopyDataExact := by
  intro τ oom relOf nD nS s
  have g : ∀ (n : String) (f : Int → SPy (Mem × τ) View) (s : Mem × τ), getBuffer ⟨n, some f⟩ bufFULL s = f bufFULL s := by
    intro n f s; rfl
  have g' : ∀ (n : String) (f : Int → SPy (Mem × τ) View) (s : Mem × τ), getBuffer ⟨n, some f⟩ bufFULLRO s = f bufFULLRO s := by
    intro n f s; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro gD gS (rfl | rfl)
    · rfl
    · simp [copyData]
  · intro gD gS e s1 h
    simp [copyData, g, h]
  · intro gD gS vd s1 e s2 h1 h2
    simp [copyData, g, g', h1, h2]
  · intro gD gS vd s1 vs m t h1 h2
    have hF : copyData oom relOf ⟨nD, some gD⟩ ⟨nS, some gS⟩ s =
        (let done (r : Py Unit) (s : Mem × τ) := (r, (bufferRelease relOf vs (bufferRelease relOf vd s).2).2)
        if vd.len < vs.len then done (.error (bufferError "destination is too small to receive data from source")) (m, t)
        else if (isContiguous vd.toBufView 'C' && isContiguous vs.toBufView 'C') ||
            (isContiguous vd.toBufView 'F' && isContiguous vs.toBufView 'F') then
          done (.ok ()) (memcpy m vd.buf (readBytes m vs.buf vs.len.toNat), t)
        else if oom then done (.error (.named "MemoryError" "")) (m, t)
        else done (.ok ()) (copyDataLoop vd vs (((vs.read vs.shape).getD []).take vs.ndim.toNat)
          ((((vs.read vs.shape).getD []).take vs.ndim.toNat).foldl (· * ·) 1).toNat (List.replicate vs.ndim.toNat 0) m, t)) := by
      simp only [copyData, g, g', h1, h2, Option.isNone_some, Bool.or_false, Bool.false_eq_true, if_false]
    show ∃ r m', copyData oom relOf ⟨nD, some gD⟩ ⟨nS, some gS⟩ s = _ ∧ _
    rw [hF]
    have hso : ((isContiguous vd.toBufView 'C' && isContiguous vs.toBufView 'C') ||
        (isContiguous vd.toBufView 'F' && isContiguous vs.toBufView 'F')) = true ↔ SameOrder vd vs := by simp [SameOrder]
    simp only
    by_cases c1 : vd.len < vs.len
    · rw [if_pos c1]
      exact ⟨_, m, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd c1 (by omega), fun h => absurd c1 (by omega), fun h => absurd c1 (by omega)⟩
    rw [if_neg c1]
    by_cases c2 : SameOrder vd vs
    · rw [if_pos (hso.2 c2)]
      refine ⟨_, _, rfl, fun h => absurd h c1, fun _ _ => ⟨rfl, ?_, ?_⟩, fun _ h => absurd c2 h, fun _ h => absurd c2 h⟩
      · intro k k1 k2
        rw [memcpy_read, if_pos (by omega)]; congr 1; omega
      · intro a h
        rw [memcpy_read, if_neg (by omega)]
    rw [if_neg (fun h => c2 (hso.1 h))]
    cases oom with
    | true => exact ⟨_, m, rfl, fun h => absurd h c1, fun _ h => absurd h c2, fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ h => by cases h⟩
    | false =>
      refine ⟨_, _, rfl, fun h => absurd h c1, fun _ h => absurd h c2, fun _ _ h => (by cases h), fun _ _ _ => ⟨rfl, ?_⟩⟩
      intro shape std sts shD hd hs hl ha
      have hn : vs.ndim.toNat = shape.length := by rw [hs.h_ndim]; simp
      rw [hs.h_shape, hn]
      simp only [View.read, Option.getD_some, List.take_length]
      rw [foldl_prodL, Int.one_mul]
      exact loop_all hd hs ha m

/-! ## Wrong functions -/

namespace CopyWrong

/-- Two bytes `1 2` (source) at 10 and 12, the destination at 20 and 23. -/
def src : View := { buf := 10, len := 2, itemsize := 1, ndim := 1, shape := .arr [2], strides := .arr [2] }
def dst : View := { buf := 20, len := 2, itemsize := 1, ndim := 1, shape := .arr [2], strides := .arr [3] }
def mem0 : Mem := fun a => if a = 10 then 1 else if a = 12 then 2 else 0
def slot (v : View) : Int → SPy (Mem × List Nat) View := fun _ s => (.ok v, s)
/-- A release that notes the length of what it releases. -/
def rel : Nat → Option (View → Mem × List Nat → Mem × List Nat) := fun _ => some fun v s => (s.1, s.2 ++ [v.len.toNat])

theorem plainD : Plain dst [2] [3] := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
theorem plainS : Plain src [2] [2] := ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩

theorem range2 {i : List Int} (h : InRange i [2]) : i = [0] ∨ i = [1] := by
  cases i with
  | nil => simp [InRange] at h
  | cons a l =>
    obtain ⟨h1, h2, h3⟩ := h
    cases l with
    | cons _ _ => simp [InRange] at h3
    | nil => have : a = 0 ∨ a = 1 := by omega
             rcases this with rfl | rfl <;> simp

theorem apart : Apart dst src [2] [3] [2] := by
  constructor
  · intro i j hi hj hij k l k1 k2 l1 l2
    simp only [src, dst] at *
    rcases range2 hi with rfl | rfl <;> rcases range2 hj with rfl | rfl <;> simp [dot] at * <;> omega
  · intro i j hi hj k l k1 k2 l1 l2
    simp only [src, dst] at *
    rcases range2 hi with rfl | rfl <;> rcases range2 hj with rfl | rfl <;> simp [dot] <;> omega

/-- Whatever meets the statement puts `1` at 20 and `2` at 23. -/
theorem must {F} (h : CopyDataOf F) : let m' := (F (List Nat) false (fun _ => none) ⟨"", some (slot dst)⟩ ⟨"", some (slot src)⟩ (mem0, [])).2.1
    m' 20 = 1 ∧ m' 23 = 2 ∧ m' 21 = 0 := by
  obtain ⟨r, m', e, _, _, _, h4⟩ := (h (List Nat) false (fun _ => none) "" "" (mem0, [])).2.2.2 (slot dst) (slot src) dst _ src mem0 [] rfl rfl
  have h5 := (h4 (by decide) (by unfold SameOrder; decide) rfl).2 [2] [3] [2] [2] plainD plainS rfl apart
  simp only [e]
  have e2 : (bufferRelease (σ := Mem × List Nat) (fun _ => none) src (bufferRelease (fun _ => none) dst (m', [])).2).2 = (m', []) := rfl
  rw [e2]
  refine ⟨?_, ?_, ?_⟩
  · have := h5.1 [0] (by simp [InRange]) 0 (by decide) (by decide); simpa [dot, dst, src, mem0] using this
  · have := h5.1 [1] (by simp [InRange]) 0 (by decide) (by decide); simpa [dot, dst, src, mem0] using this
  · refine h5.2 21 fun i hi => ?_
    rcases range2 hi with rfl | rfl <;> simp [dot, dst, src]

/-- `copyData` with another way to copy. -/
def withCopy (cp : View → View → Mem → Mem) (τ : Type) (_ : Bool) (_ : Nat → Option (View → Mem × τ → Mem × τ)) (tD tS : BufSlots (Mem × τ)) :
    SPy (Mem × τ) Unit := fun s =>
  match tD.getbuffer, tS.getbuffer with
  | some gD, some gS =>
    match gD bufFULL s with
    | (.ok vd, s) => match gS bufFULLRO s with
      | (.ok vs, s) => (.ok (), (cp vd vs s.1, s.2))
      | (.error e, s) => (.error e, s)
    | (.error e, s) => (.error e, s)
  | _, _ => (.error (.typeError "both destination and source must be bytes-like objects"), s)

/-- One item, copied behind the destination. -/
theorem behind_wrong : ¬ CopyDataOf (withCopy fun vd vs m => memcpy m (vd.buf + vd.len) (readBytes m vs.buf vs.itemsize.toNat)) :=
  fun h => absurd (must h) (by decide +kernel)

/-- `memcpy` of the whole length, whatever the strides. -/
theorem flat_wrong : ¬ CopyDataOf (withCopy fun vd vs m => memcpy m vd.buf (readBytes m vs.buf vs.len.toNat)) :=
  fun h => absurd (must h) (by decide +kernel)

/-- The last item is left out. -/
theorem short_wrong : ¬ CopyDataOf (withCopy fun vd vs m => copyDataLoop vd vs [2] 1 [0] m) :=
  fun h => absurd (must h) (by decide +kernel)

/-- Nothing is copied. -/
theorem nothing_wrong : ¬ CopyDataOf (withCopy fun _ _ m => m) :=
  fun h => absurd (must h) (by decide +kernel)

/-- The source is released first. -/
theorem release_wrong : ¬ CopyDataOf (fun τ oom relOf tD tS s =>
    let (r, s1) := copyData oom (fun _ => none) tD tS s
    match tD.getbuffer, tS.getbuffer with
    | some gD, some gS =>
      match gD bufFULL s with
      | (.ok vd, s) => match gS bufFULLRO s with
        | (.ok vs, _) => (r, (bufferRelease relOf vd (bufferRelease relOf vs s1).2).2)
        | _ => copyData oom relOf tD tS s
      | _ => copyData oom relOf tD tS s
    | _, _ => (r, s1)) := by
  intro h
  obtain ⟨r, m', e, _⟩ := (h (List Nat) false rel "" "" (mem0, [])).2.2.2 (slot { dst with obj := some 1, len := 3 }) (slot { src with obj := some 2 })
    _ _ _ mem0 [] rfl rfl
  have h1 := congrArg (fun x => x.2.2) e
  have h2 : ([2, 3] : List Nat) = [3, 2] := h1
  exact absurd h2 (by decide)

/-- A destination that is too small is filled as far as it goes. -/
theorem noCheck_wrong : ¬ CopyDataOf (withCopy fun vd vs m => memcpy m vd.buf (readBytes m vs.buf vd.len.toNat)) := by
  intro h
  obtain ⟨r, m', e, h1, _⟩ := (h (List Nat) false (fun _ => none) "" "" (mem0, [])).2.2.2 (slot { dst with len := 1 }) (slot src) _ _ _ mem0 [] rfl rfl
  have h2 := (h1 (by decide)).1
  have := congrArg (fun x => x.1) e
  rw [h2] at this
  cases this

end CopyWrong

end PyLean.TypeObj.BufC
