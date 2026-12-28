import PyLean.BytesObj.Bytes.HeapProps3
import PyLean.BytesObj.Bytes.Specs4

/-!
`_PyBytes_Resize` and four functions of the bytes writer in Objects/bytesobject.c, and `len`, item
assignment and `+=` of Objects/bytearrayobject.c (CPython 3.15.2), each with its successes: what
succeeds, what is stored, and what each failure is.
-/

namespace PyLean.BytesObj.Bytes.Mend

open PyLean PyLean.StrSearch PyLean.BytesObj.Bytes

/-! ## `_PyBytes_Resize` -/

/-- `_PyBytes_Resize(pv, n)` for every object `o` at `*pv` and every `n`: what `*pv` is afterwards
(`none`: NULL) and the exception. The first `n` bytes are kept; bytes past the old end are for the
caller to fill, read as 0 here. `eh` is the cached hash of the one shared empty bytes object, which is what size 0 gives. -/
def ResizeOf (f : BytesSt → Int → Int → Option BytesSt × Option PyExc) : Prop :=
  ∀ (o : BytesSt) (n eh : Int),
    (n = o.data.length → f o n eh = (some o, none)) ∧
    (n = 0 → o.data ≠ [] → f o n eh = (some { data := [], shash := eh }, none)) ∧
    (0 < n → n < o.data.length → n + 33 < 2 ^ 47 →
      f o n eh = (some { data := o.data.take n.toNat, shash := -1 }, none)) ∧
    (o.data.length < n → n + 33 < 2 ^ 47 →
      f o n eh = (some { data := o.data ++ List.replicate (n.toNat - o.data.length) 0, shash := -1 }, none)) ∧
    (n < 0 → f o n eh = (none, some (badInternalCall "Objects/bytesobject.c" 3424))) ∧
    (n ≠ o.data.length → n > baSizeMax → f o n eh = (none, some (.overflowError "byte string is too large"))) ∧
    (n ≠ o.data.length → n ≤ baSizeMax → 2 ^ 47 ≤ n + 33 → f o n eh = (none, some memoryError))

def Resize : Prop := ResizeOf fun o n eh => pyBytesResize o n eh

theorem resize_proven : Resize := by
  intro o n eh
  obtain ⟨_, r2, _, r4, r5, r6⟩ := bytesResizeRules_proven
  have ok : bytesResizeCheck o.data.length n = .ok () → n ≠ o.data.length → n ≠ 0 →
      pyBytesResize o n eh = (some { data := o.data.take n.toNat ++ List.replicate (n.toNat - o.data.length) 0 }, none) := by
    intro h hne h0
    simp [pyBytesResize, bytesResize, h, hne, h0, bind, Except.bind, pure, Except.pure]
  have bad : ∀ e, bytesResizeCheck o.data.length n = .error e → pyBytesResize o n eh = (none, some e) := by
    intro e h
    simp [pyBytesResize, bytesResize, h, bind, Except.bind]
  refine ⟨fun h => ?_, fun h h1 => ?_, fun h0 h1 h2 => ?_, fun h1 h2 => ?_, fun h => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_⟩
  · subst h
    simp [pyBytesResize, bytesResize, r2 _ (Int.natCast_nonneg _), bind, Except.bind, pure, Except.pure]
  · subst h
    have h3 : (0 : Int) ≠ o.data.length := by
      have := List.length_pos_iff.2 h1; omega
    simp [pyBytesResize, bytesResize, r6 _ _ (Int.le_refl 0) (by decide), h3, bind, Except.bind, pure, Except.pure]
  · show pyBytesResize o n eh = _
    rw [ok (r6 _ _ (by omega) h2) (by omega) (by omega), show n.toNat - o.data.length = 0 by omega]
    simp
  · show pyBytesResize o n eh = _
    rw [ok (r6 _ _ (by omega) h2) (by omega) (by omega), List.take_of_length_le (by omega)]
  · exact bad _ (by simp [bytesResizeCheck, h])
  · exact bad _ (r4 _ _ (Ne.symm h1) h2)
  · exact bad _ (r5 _ _ (Ne.symm h1) h2 h3)

def abc : BytesSt := { data := [97, 98, 99], shash := 5 }

/-- The data zeroed (the review's). -/
theorem zeroes_wrong : ¬ ResizeOf (fun o n eh => match pyBytesResize o n eh with
    | (some r, e) => (some { r with data := r.data.map fun _ => 0 }, e) | r => r) :=
  fun h => absurd ((h abc 2 0).2.2.1 (by decide) (by decide) (by decide)) (by decide)
/-- The last bytes kept instead of the first. -/
theorem keepsLast_wrong : ¬ ResizeOf (fun o n eh =>
    if 0 ≤ n ∧ n < o.data.length then (some { data := o.data.drop (o.data.length - n.toNat) }, none)
    else pyBytesResize o n eh) :=
  fun h => absurd ((h abc 2 0).2.2.1 (by decide) (by decide) (by decide)) (by decide)
/-- The cached hash kept. -/
theorem keepsHash_wrong : ¬ ResizeOf (fun o n eh => match pyBytesResize o n eh with
    | (some r, e) => (some { r with shash := o.shash }, e) | r => r) :=
  fun h => absurd ((h abc 2 0).2.2.1 (by decide) (by decide) (by decide)) (by decide)
/-- The object left in `*pv` after a failure. -/
theorem keepsOld_wrong : ¬ ResizeOf (fun o n eh => match pyBytesResize o n eh with
    | (none, e) => (some o, e) | r => r) :=
  fun h => absurd ((h abc (-1) 0).2.2.2.2.1 (by decide)) (by decide)

/-- Size 0 gives an object without a cached hash (the statement until 2026-12-28). -/
theorem emptyFresh_wrong : ¬ ResizeOf (fun o n _ => pyBytesResize o n) :=
  fun h => absurd ((h abc 0 7).2.1 rfl (by decide)) (by decide)

/-! ## The bytes writer -/

/-- `_PyBytesWriter_ResizeToAllocated` (:4092-4099): the writer it leaves and the number it returns. -/
def writerToAllocated (w : Writer) : Writer × Int :=
  let allocated := writerAllocated w
  ({ w with size := allocated }, allocated)

/-- `writerResizeToAllocated`, which `bytes(list)` is modelled with, is the writer of this one. -/
theorem writerToAllocated_fst (w : Writer) : (writerToAllocated w).1 = writerResizeToAllocated w := rfl

/-- `byteswriter_allocated` (:3681-3692) and `_PyBytesWriter_ResizeToAllocated` (:4092-4099): 256
while the writer has no object, the size of its object once it has one; and the writer whose size is
that number, with nothing else changed, and the same number returned. -/
def AllocatedOf (alloc : Writer → Int) (toAlloc : Writer → Writer × Int) : Prop :=
  (∀ w : Writer, w.obj = none → alloc w = 256 ∧ toAlloc w = ({ w with size := 256 }, 256)) ∧
  (∀ (w : Writer) (n a : Int), w.obj = some (n, a) → alloc w = n ∧ toAlloc w = ({ w with size := n }, n))

def Allocated : Prop := AllocatedOf writerAllocated writerToAllocated

theorem allocated_proven : Allocated := by
  refine ⟨fun w h => ?_, fun w n a h => ?_⟩ <;> simp [writerToAllocated, writerAllocated, h, smallBufferSize]

/-- A larger number for the small buffer (the review's). -/
theorem alloc512_wrong (t) : ¬ AllocatedOf (fun w => if w.obj = none then 512 else writerAllocated w) t :=
  fun h => absurd (h.1 {} rfl).1 (by decide)
/-- The storage of a `bytearray` instead of its size. -/
theorem allocStorage_wrong (t) : ¬ AllocatedOf
    (fun w => match w.obj with | none => 256 | some (_, a) => a) t :=
  fun h => absurd (h.2 { obj := some (300, 400) } 300 400 rfl).1 (by decide)
/-- The size left alone. -/
theorem toAllocIdle_wrong : ¬ AllocatedOf writerAllocated (fun w => (w, writerAllocated w)) :=
  fun h => absurd (congrArg (·.1.size) (h.1 {} rfl).2) (by decide)
/-- The old size returned (the review's: the number was not looked at). -/
theorem toAllocOld_wrong : ¬ AllocatedOf writerAllocated (fun w => ((writerToAllocated w).1, w.size)) :=
  fun h => absurd (congrArg (·.2) (h.1 {} rfl).2) (by decide)

/-- `_PyBytesWriter_ResizeAndUpdatePointer(writer, size, data)` (:3982-3990),
`PyBytesWriter_GrowAndUpdatePointer(writer, size, buf)` (:4027-4035) and
`PyBytesWriter_WriteBytes(writer, bytes, size)` (:4039-4060). `pos` is the pointer's distance from the
start of the data and `out` the bytes written so far. Each succeeds exactly when `Resize` or `Grow`
does and otherwise has its exception; and they do succeed for every size from 0 to `2^46`. -/
def WriterStepsOf (resizeAt growAt : Writer → Int → Int → Py (Writer × Int))
    (write : Writer → Seq → Seq → Int → Py (Writer × Seq)) : Prop :=
  (∀ (w : Writer) (n pos : Int),
    (∀ w', writerResize w n = .ok w' → resizeAt w n pos = .ok (w', pos)) ∧
    (∀ e, writerResize w n = .error e → resizeAt w n pos = .error e) ∧
    (0 ≤ n → n ≤ 2 ^ 46 → ∃ w', resizeAt w n pos = .ok (w', pos) ∧ w'.size = n)) ∧
  (∀ (w : Writer) (n pos : Int),
    (∀ w', writerGrow w n = .ok w' → growAt w n pos = .ok (w', pos)) ∧
    (∀ e, writerGrow w n = .error e → growAt w n pos = .error e) ∧
    (0 ≤ w.size → 0 ≤ w.size + n → w.size + n ≤ 2 ^ 46 →
      ∃ w', growAt w n pos = .ok (w', pos) ∧ w'.size = w.size + n)) ∧
  (∀ (w : Writer) (out bytes : Seq) (n : Int) (data : Seq),
    data = (if n < 0 then bytes.takeWhile (· != 0) else bytes.take n.toNat) →
    (∀ w', writerGrow w data.length = .ok w' → write w out bytes n = .ok (w', out ++ data)) ∧
    (∀ e, writerGrow w data.length = .error e → write w out bytes n = .error e) ∧
    (0 ≤ w.size → w.size + data.length ≤ 2 ^ 46 →
      ∃ w', write w out bytes n = .ok (w', out ++ data) ∧ w'.size = w.size + data.length))

def WriterSteps : Prop := WriterStepsOf writerResizeAt writerGrowAt writerWriteBytes

theorem objResize_ok (w : Writer) (n : Int) (h0 : 0 ≤ n) (h : n ≤ 5 * 2 ^ 44) :
    ∃ o, writerObjResize w n = .ok o := by
  have small : ∀ m k : Int, 0 ≤ k → k ≤ 6 * 2 ^ 44 → bytesResizeCheck m k = .ok () := fun m k a b =>
    bytesResizeCheck_small m k a (by omega)
  unfold writerObjResize
  split
  · next m a _ =>
    split
    · split
      · exact ⟨_, rfl⟩
      · next a' ha =>
        have h1 := baNewAlloc_ge _ _ _ _ h0 ha
        have h2 := baNewAlloc_le _ _ _ _ h0 ha
        have h3 : baStorageCheck a a' = .ok () := by
          unfold baStorageCheck
          have : ¬ a' > baSizeMax := by rw [show baSizeMax = 9223372036854775774 by decide]; omega
          rw [if_neg this]
          exact small _ _ (by omega) (by omega)
        rw [h3]
        exact ⟨_, rfl⟩
    · rw [small _ _ h0 (by omega)]
      exact ⟨_, rfl⟩
  · rw [bytesSizeCheck_ok n h0 (by omega)]
    exact ⟨_, rfl⟩

theorem resizeRaw_ok (w : Writer) (n : Int) (h0 : 0 ≤ n) (h : n ≤ 2 ^ 46) :
    ∃ w', writerResizeRaw w n true = .ok w' := by
  unfold writerResizeRaw
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨o, ho⟩ := objResize_ok w
      (if true ∧ w.overallocate ∧ n ≤ ssizeMax - n / overallocateFactor then n + n / overallocateFactor else n)
      (by unfold overallocateFactor; split <;> omega) (by unfold overallocateFactor; split <;> omega)
    dsimp only at ho ⊢
    rw [ho]
    exact ⟨_, rfl⟩

theorem writerResize_ok (w : Writer) (n : Int) (h0 : 0 ≤ n) (h : n ≤ 2 ^ 46) :
    ∃ w', writerResize w n = .ok w' ∧ w'.size = n := by
  unfold writerResize
  rw [if_neg (by omega)]
  split
  · obtain ⟨w', hw⟩ := resizeRaw_ok w n h0 h
    rw [hw]
    exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

theorem writerGrow_ok (w : Writer) (n : Int) (h1 : 0 ≤ w.size) (h2 : 0 ≤ w.size + n) (h : w.size + n ≤ 2 ^ 46) :
    ∃ w', writerGrow w n = .ok w' ∧ w'.size = w.size + n := by
  unfold writerGrow
  by_cases hz : n = 0
  · rw [if_pos hz]; exact ⟨w, rfl, by omega⟩
  · have g1 : ¬ (n ≥ 0 ∧ n > ssizeMax - w.size) := by rw [show ssizeMax = 9223372036854775807 by decide]; omega
    have g2 : ¬ (n < 0 ∧ w.size + n < 0) := by omega
    obtain ⟨w', hw⟩ := resizeRaw_ok w (w.size + n) h2 h
    rw [if_neg hz, if_neg g1, if_neg g2]
    dsimp only
    rw [hw]
    exact ⟨_, rfl, rfl⟩

theorem writerSteps_proven : WriterSteps := by
  refine ⟨fun w n pos => ⟨fun w' h => ?_, fun e h => ?_, fun h0 h1 => ?_⟩,
    fun w n pos => ⟨fun w' h => ?_, fun e h => ?_, fun h0 h1 h2 => ?_⟩,
    fun w out bytes n data hd => ⟨fun w' h => ?_, fun e h => ?_, fun h0 h1 => ?_⟩⟩
  · simp [writerResizeAt, h]
  · simp [writerResizeAt, h]
  · obtain ⟨w', h, hs⟩ := writerResize_ok w n h0 h1
    exact ⟨w', by simp [writerResizeAt, h], hs⟩
  · simp [writerGrowAt, h]
  · simp [writerGrowAt, h]
  · obtain ⟨w', h, hs⟩ := writerGrow_ok w n h0 h1 h2
    exact ⟨w', by simp [writerGrowAt, h], hs⟩
  all_goals unfold writerWriteBytes; dsimp only; rw [← hd]
  · simp [h]
  · simp [h]
  · obtain ⟨w', h, hs⟩ := writerGrow_ok w data.length h0 (by omega) h1
    exact ⟨w', by simp [h], hs⟩

/-- Always failing (the review's), one of the three at a time. -/
theorem resizeFails_wrong (g w) : ¬ WriterStepsOf (fun _ _ _ => .error memoryError) g w := fun h => by
  obtain ⟨_, h, _⟩ := (h.1 {} 1 0).2.2 (by decide) (by decide)
  exact absurd h (by simp)
theorem growFails_wrong (r w) : ¬ WriterStepsOf r (fun _ _ _ => .error memoryError) w := fun h => by
  obtain ⟨_, h, _⟩ := (h.2.1 {} 1 0).2.2 (by decide) (by decide) (by decide)
  exact absurd h (by simp)
theorem writeFails_wrong (r g) : ¬ WriterStepsOf r g (fun _ _ _ _ => .error memoryError) := fun h => by
  obtain ⟨_, h, _⟩ := (h.2.2 {} [] [97] 1 [97] rfl).2.2 (by decide) (by decide)
  exact absurd h (by simp)
/-- The pointer put back to the start of the data. -/
theorem pointerLost_wrong (g w) : ¬ WriterStepsOf (fun w n _ => (writerResize w n).map (·, 0)) g w := fun h => by
  obtain ⟨_, h, _⟩ := (h.1 {} 1 1).2.2 (by decide) (by decide)
  have := congrArg (fun r : Py (Writer × Int) => r.toOption.map Prod.snd) h
  change some (0 : Int) = some 1 at this
  exact absurd this (by decide)
/-- `GrowAndUpdatePointer` that sets the size, as `ResizeAndUpdatePointer` does. -/
theorem growSets_wrong (r w) : ¬ WriterStepsOf r writerResizeAt w := fun h => by
  obtain ⟨w', h, hs⟩ := (h.2.1 { size := 2 } 1 0).2.2 (by decide) (by decide) (by decide)
  have : writerResizeAt { size := 2 } 1 0 = .ok ({ size := 1 }, 0) := by decide
  rw [this] at h
  simp only [Except.ok.injEq, Prod.mk.injEq, and_true] at h
  rw [← h] at hs
  exact absurd hs (by decide)
/-- A negative size that writes nothing instead of `strlen`. -/
theorem noStrlen_wrong (r g) : ¬ WriterStepsOf r g (fun w out bytes n =>
    if n < 0 then .ok (w, out) else writerWriteBytes w out bytes n) := fun h => by
  obtain ⟨_, h, _⟩ := (h.2.2 {} [] [97] (-1) [97] rfl).2.2 (by decide) (by decide)
  have := congrArg (fun r : Py (Writer × Seq) => r.toOption.map Prod.snd) h
  change some ([] : Seq) = some [97] at this
  exact absurd this (by decide)

/-! ## `len`, `b[i] = v` and `del b[i]` of `bytearray` -/

def badIndex : PyExc := .indexError "bytearray index out of range"
def badByte : PyExc := .valueError "byte must be in range(0, 256)"
def pinned : PyExc := bufferError "Existing exports of data: object cannot be re-sized"

/-- The place that index `i` names in `b`, which may be outside it. -/
def place (b : BA) (i : Int) : Int := if i < 0 then i + b.data.length else i

/-- Item assignment and deletion at index `i` of the bytearray in `h`; `run (some v)` assigns the
int `v` and `run none` deletes. -/
def ItemOf (run : Option Int → E Unit) (h : H) (i : Int) : Prop :=
  -- the value is looked at first
  (∀ v, v < 0 ∨ 256 ≤ v → run (some v) h = (.error badByte, h)) ∧
  -- an index outside `-len(b) .. len(b) - 1`
  (place h.ba i < 0 ∨ (h.ba.data.length : Int) ≤ place h.ba i →
    (∀ v, 0 ≤ v → v < 256 → run (some v) h = (.error badIndex, h)) ∧ run none h = (.error badIndex, h)) ∧
  (0 ≤ place h.ba i → place h.ba i < h.ba.data.length →
    (∀ v, 0 ≤ v → v < 256 →
      run (some v) h = (.ok (), h.put { h.ba with data := h.ba.data.set (place h.ba i).toNat v })) ∧
    (0 < h.ba.exports → run none h = (.error pinned, h)) ∧
    (h.ba.exports = 0 → (h.ba.data.length : Int) < 2 ^ 45 →
      ∃ r : BA, run none h = (.ok (), h.put r) ∧ r.data = h.ba.data.eraseIdx (place h.ba i).toNat ∧
        r.exports = 0))

/-- `bytearray_length` (:395-398); `bytearray_setitem_lock_held` (:741-769) and `bytearray_setitem`
(:772-779), which gives its result, for an index in the range of `Py_ssize_t`;
`bytearray_ass_subscript_lock_held` (:782-940) and `bytearray_ass_subscript` (:943-957), which gives its
result, for an int as subscript: the same, with an `IndexError` for an int that does not fit, before
the value is looked at. -/
def ItemsOf (len : E Int) (setitem : Int → Option Arg → E Unit) (sub : Key → Option Arg → E Unit) : Prop :=
  (∀ h : H, len h = (.ok (h.ba.data.length : Int), h)) ∧
  (∀ (h : H) (i : Int), ItemOf (fun v => setitem i (v.map fun v => .obj (.int v))) h i) ∧
  (∀ (h : H) (i : Int), ssizeMin ≤ i → i ≤ ssizeMax →
    ItemOf (fun v => sub (.one (.obj (.int i))) (v.map fun v => .obj (.int v))) h i) ∧
  (∀ (h : H) (i : Int) (v : Option Arg), i < ssizeMin ∨ ssizeMax < i →
    sub (.one (.obj (.int i))) v h = (.error (.indexError "cannot fit 'int' into an index-sized integer"), h))

def Items : Prop := ItemsOf curSize baSetItemE baAssSubE

theorem index_int (n : Int) (h : H) : indexE (.obj (.int n)) h = (.ok n, h) := rfl

theorem byteE_ok (v : Int) (h0 : 0 ≤ v) (h1 : v < 256) (h : H) :
    getByteValueE (.obj (.int v)) h = (.ok v.toNat, h) := by
  have : ¬ (v < 0 ∨ v ≥ 256) := by omega
  simp [getByteValueE, E.bind_app, index_int, this]

theorem byteE_bad (v : Int) (hb : v < 0 ∨ 256 ≤ v) (h : H) :
    getByteValueE (.obj (.int v)) h = (.error badByte, h) := by
  have : v < 0 ∨ v ≥ 256 := hb
  simp [getByteValueE, E.bind_app, index_int, this, badByte]

theorem del_one (b : BA) (p : Int) (h0 : 0 ≤ p) (h1 : p < b.data.length) :
    (0 < b.exports → (b.data.length : Int) < 2 ^ 45 ∨ True → baSetsliceLinear b p (p + 1) [] = .error pinned) ∧
    (b.exports = 0 → (b.data.length : Int) < 2 ^ 45 → ∃ r, baSetsliceLinear b p (p + 1) [] = .ok r ∧
      r.data = b.data.eraseIdx p.toNat ∧ r.exports = 0) := by
  have e1 : p = ((p.toNat : Nat) : Int) := by omega
  have e2 : p + 1 = ((p.toNat + 1 : Nat) : Int) := by omega
  constructor
  · intro hx _
    have : (([] : List Int).length : Int) - (p + 1 - p) < 0 := by simp only [List.length_nil]; omega
    unfold baSetsliceLinear
    simp only [this, if_true]
    simp [canResize, hx, pinned]
  · intro hx hs
    obtain ⟨r, hr, hd, he⟩ := (baSetsliceLinearOk_proven b p.toNat (p.toNat + 1) [] (by omega) (by omega)
      (by simpa using hs)).2.2 hx
    rw [← e1, ← e2] at hr
    exact ⟨r, hr, by rw [hd, List.eraseIdx_eq_take_drop_succ]; simp, he⟩

theorem setslice_one (b : BA) (p : Int) (h0 : 0 ≤ p) (h1 : p < b.data.length) :
    baSetslice b p (p + 1) none = baSetsliceLinear b p (p + 1) [] := by
  have hs : b.size = b.data.length := rfl
  have a1 : ¬ p < 0 := by omega
  have a2 : ¬ p > (b.data.length : Int) := by omega
  have a3 : ¬ p + 1 < p := by omega
  have a4 : ¬ p + 1 > (b.data.length : Int) := by omega
  simp only [baSetslice, bind, Except.bind, pure, Except.pure, hs, if_neg a1, if_neg a2, if_neg a3, if_neg a4]

/-- The value converted, before anything else. -/
def valueE : Option Int → H → Py (Option Nat) × H
  | none, h => (.ok none, h)
  | some v, h => if v < 0 ∨ v ≥ 256 then (.error badByte, h) else (.ok (some v.toNat), h)

/-- What both assignments do once they have the value. -/
def storeAt (h0 : H) (i : Int) : Py (Option Nat) × H → Py Unit × H
  | (.error e, h) => (.error e, h)
  | (.ok ival, h) =>
    if place h0.ba i < 0 ∨ place h0.ba i ≥ h0.ba.data.length then (.error badIndex, h)
    else match ival with
      | none => liftBA (fun b => baSetsliceLinear b (place h0.ba i) (place h0.ba i + 1) []) h
      | some v => liftBA (fun b => .ok { b with data := b.data.set (place h0.ba i).toNat (v : Int) }) h

theorem ite_app {α : Type} (c : Prop) [Decidable c] (x y : E α) (h : H) :
    (if c then x else y : E α) h = if c then x h else y h := by split <;> rfl

theorem item_of (run : Option Int → E Unit) (h : H) (i : Int) (hr : ∀ v, run v h = storeAt h i (valueE v h)) :
    ItemOf run h i := by
  have good : ∀ v : Int, 0 ≤ v → v < 256 → valueE (some v) h = (.ok (some v.toNat), h) := fun v h0 h1 =>
    if_neg (by omega)
  refine ⟨fun v hv => ?_, fun hp => ⟨fun v h0 h1 => ?_, ?_⟩, fun p0 p1 => ⟨fun v h0 h1 => ?_, fun hx => ?_, fun hx hs => ?_⟩⟩
  · rw [hr, show valueE (some v) h = (.error badByte, h) from if_pos hv]; rfl
  · rw [hr, good v h0 h1]; exact if_pos hp
  · rw [hr]; exact if_pos hp
  · rw [hr, good v h0 h1]
    refine (if_neg (by omega)).trans ?_
    simp only [put_ok, Int.toNat_of_nonneg h0]
  · rw [hr]
    refine (if_neg (by omega)).trans ?_
    simp only [put_ok, (del_one h.ba _ p0 p1).1 hx (.inr trivial)]
  · obtain ⟨r, h1, h2, h3⟩ := (del_one h.ba _ p0 p1).2 hx hs
    refine ⟨r, ?_, h2, h3⟩
    rw [hr]
    refine (if_neg (by omega)).trans ?_
    simp only [put_ok, h1]

theorem byteE_eq (v : Int) (h : H) : getByteValueE (.obj (.int v)) h =
    if v < 0 ∨ v ≥ 256 then (.error badByte, h) else (.ok v.toNat, h) := by
  split
  · next hv => exact byteE_bad v hv h
  · next hv => exact byteE_ok v (by omega) (by omega) h

theorem set_eq (h : H) (i : Int) (v : Option Int) :
    baSetItemE i (v.map fun v => .obj (.int v)) h = storeAt h i (valueE v h) := by
  have hs : h.ba.size = h.ba.data.length := rfl
  cases v with
  | none =>
    simp only [Option.map_none, baSetItemE, E.bind_app, E.pure_app, curSize, valueE, storeAt, ite_app, E.throw_app, hs]
    show (if place h.ba i < 0 ∨ place h.ba i ≥ h.ba.data.length then _ else _) = _
    split
    · rfl
    · next hp =>
      show liftBA (fun b => baSetslice b (place h.ba i) (place h.ba i + 1) none) h = _
      simp only [put_ok, setslice_one h.ba (place h.ba i) (by omega) (by omega)]
  | some v =>
    simp only [Option.map_some, baSetItemE, E.bind_app, E.map_app, curSize, valueE, byteE_eq, ite_app, E.throw_app, hs]
    by_cases hv : v < 0 ∨ v ≥ 256
    · simp only [if_pos hv]; rfl
    · simp only [if_neg hv]; rfl

theorem sub_eq (h : H) (i : Int) (h1 : ssizeMin ≤ i) (h2 : i ≤ ssizeMax) (v : Option Int) :
    baAssSubE (.one (.obj (.int i))) (v.map fun v => .obj (.int v)) h = storeAt h i (valueE v h) := by
  have hs : h.ba.size = h.ba.data.length := rfl
  have hx : (Arg.obj (.int i)).indexCheck = true := rfl
  have hi : asSsizeE (some .indexError) (.obj (.int i)) h = (.ok i, h) := by
    simp only [asSsizeE, E.bind_app, index_int]
    exact congrFun (if_pos ⟨h1, h2⟩) h
  cases v with
  | none =>
    simp only [Option.map_none, baAssSubE, hx, Bool.not_true, Bool.false_eq_true, if_false, E.bind_app, E.pure_app,
      hi, curSize, valueE, storeAt, ite_app, E.throw_app, hs]
    rfl
  | some v =>
    simp only [Option.map_some, baAssSubE, hx, Bool.not_true, Bool.false_eq_true, if_false, E.bind_app, E.pure_app,
      E.map_app, hi, curSize, valueE, byteE_eq, ite_app, E.throw_app, hs]
    by_cases hv : v < 0 ∨ v ≥ 256
    · simp only [if_pos hv]; rfl
    · simp only [if_neg hv]; rfl

theorem items_proven : Items := by
  refine ⟨fun h => rfl, fun h i => item_of _ h i (set_eq h i), fun h i h1 h2 => item_of _ h i (sub_eq h i h1 h2),
    fun h i v hi => ?_⟩
  have hx : (Arg.obj (.int i)).indexCheck = true := rfl
  have hi' : ¬ (ssizeMin ≤ i ∧ i ≤ ssizeMax) := by omega
  have hi2 : asSsizeE (some .indexError) (.obj (.int i)) h =
      (.error (.indexError "cannot fit 'int' into an index-sized integer"), h) := by
    simp only [asSsizeE, E.bind_app, index_int]
    exact congrFun (if_neg hi') h
  simp only [baAssSubE, hx, Bool.not_true, Bool.false_eq_true, if_false, E.bind_app, E.pure_app, hi2]

/-- `bytearray(b'ab')`. -/
def hab : H := { ba := { data := [97, 98], alloc := 2 } }

/-- `len` that gives the storage. -/
theorem lenAlloc_wrong (s t) : ¬ ItemsOf (fun h => (.ok h.ba.alloc, h)) s t :=
  fun h => absurd (congrArg (fun r => r.1.toOption) (h.1 { ba := { data := [], alloc := 2 } })) (by decide)
/-- Nothing stored and success for an index past the end (the review's). -/
theorem silent_wrong (l t) : ¬ ItemsOf l
    (fun i v h => match baSetItemE i v h with | (.error _, h) => (.ok (), h) | r => r) t :=
  fun h => absurd (congrArg (fun r => r.1.toOption) (((h.2.1 hab 2).2.1 (.inr (by decide))).1 1 (by decide) (by decide)))
    (by decide +kernel)
/-- No negative index. -/
theorem noNegative_wrong (l s) : ¬ ItemsOf l s
    (fun k v h => match k with
      | .one (.obj (.int i)) => if i < 0 then (.error badIndex, h) else baAssSubE k v h
      | k => baAssSubE k v h) :=
  fun h => absurd (congrArg (fun r => r.1.toOption)
    (((h.2.2.1 hab (-1) (by decide) (by decide)).2.2 (by decide) (by decide)).1 1 (by decide) (by decide)))
    (by decide +kernel)
/-- A negative index that stores one place off (`b[-1]` in the first of two places, the review's). -/
theorem offByOne_wrong (l s) : ¬ ItemsOf l s
    (fun k v h => match k with
      | .one (.obj (.int i)) => baAssSubE (.one (.obj (.int (if i < 0 then i - 1 else i)))) v h
      | k => baAssSubE k v h) :=
  fun h => absurd (congrArg (fun r => r.2.ba.data)
    (((h.2.2.1 hab (-1) (by decide) (by decide)).2.2 (by decide) (by decide)).1 1 (by decide) (by decide)))
    (by decide +kernel)
/-- The index checked before the value. -/
theorem indexFirst_wrong (l t) : ¬ ItemsOf l
    (fun i v h => if place h.ba i < 0 ∨ (h.ba.data.length : Int) ≤ place h.ba i then (.error badIndex, h)
      else baSetItemE i v h) t :=
  fun h => absurd (congrArg (fun r => r.1) ((h.2.1 hab 2).1 256 (by decide))) (by decide +kernel)
/-- `del b[i]` that stores 0. -/
theorem delZero_wrong (l t) : ¬ ItemsOf l
    (fun i v h => match v with | none => baSetItemE i (some (.obj (.int 0))) h | v => baSetItemE i v h) t :=
  fun h => by
    obtain ⟨r, h1, h2, _⟩ := ((h.2.1 hab 0).2.2 (by decide) (by decide)).2.2 rfl (by decide)
    have := congrArg (fun r => r.2.ba.data) h1
    change _ = r.data at this
    rw [h2] at this
    exact absurd this (by decide +kernel)

/-! ## `b += x` -/

/-- `bytearray_iconcat_lock_held` (:401-427) and `bytearray_iconcat` (:430-437), which gives its
result: `b += o` for an object `o` other than `b` itself that runs no Python code, with the bytes `t`
if it is bytes-like. The result is `b`, the same object. -/
def IConcatOf (f : Arg → E Unit) : Prop :=
  ∀ (h : H) (o : Obj),
    (o.buffer? = none → f (.obj o) h = (.error (.typeError s!"can't concat {o.typeName} to bytearray"), h)) ∧
    (∀ t : Seq, o.buffer? = some t →
      ((h.ba.data.length : Int) + t.length > baSizeMax → f (.obj o) h = (.error memoryError, h)) ∧
      ((h.ba.data.length : Int) + t.length < 2 ^ 46 →
        (h.ba.exports = 0 ∨ t = [] →
          ∃ h' : H, f (.obj o) h = (.ok (), h') ∧ h'.ba.data = h.ba.data ++ seqData t ∧
            h'.ba.exports = h.ba.exports) ∧
        (0 < h.ba.exports → t ≠ [] →
          (f (.obj o) h).1 = .error pinned ∧ (f (.obj o) h).2.ba = h.ba)))

def IConcat : Prop := IConcatOf baIConcatE

theorem resize_ok (b : BA) (n : Int) (h0 : 0 ≤ n) (h1 : n < 2 ^ 46) (hx : b.exports = 0 ∨ n = b.size) :
    ∃ r, baResize b n = .ok r := by
  unfold baResize
  simp only [bind, Except.bind, pure, Except.pure]
  rw [if_neg (by omega)]
  by_cases hn : n = b.size
  · simp [hn]
  · have hx : b.exports = 0 := hx.resolve_right hn
    obtain ⟨p, hp⟩ := baResizeAlloc_ok b n h0 h1
    simp [hn, canResize, hx, hp]

theorem resizeWF_data (b r : BA) (k : Int) (h : baResize b (b.size + k) = .ok r) (hk : 0 ≤ k := by omega) :
    r.data.take b.size.toNat = b.data := by
  obtain ⟨h0, hc⟩ := baResize_cases b r _ h
  have hs : b.size.toNat = b.data.length := by simp [BA.size]
  rw [hs]
  rcases hc with ⟨e, _⟩ | ⟨_, _, hd, _⟩
  · rw [e]; simp
  · rw [hd]; exact resizedData_take _ _ (by simp only [BA.size]; omega)

theorem iconcat_proven : IConcat := by
  intro h o
  have hsz : h.ba.size = h.ba.data.length := rfl
  refine ⟨fun hb => ?_, fun t hb => ⟨fun hs => ?_, fun hs => ⟨fun hx => ?_, fun hx ht => ?_⟩⟩⟩
  · simp only [baIConcatE, E.bind_app, E.attempt_app, getBuf_obj_none o hb]
    rfl
  · have g : h.ba.size > baSizeMax - (t.length : Int) := by omega
    simp only [baIConcatE, E.bind_app, E.attempt_app, getBuf_obj o t hb, E.pure_app, curSize, Buf.len]
    exact (ite_app _ _ _ _).trans (if_pos g)
  · have g : ¬ h.ba.size > baSizeMax - (t.length : Int) := by
      rw [show baSizeMax = 9223372036854775774 by decide]; omega
    obtain ⟨r, hr⟩ := resize_ok h.ba (h.ba.size + t.length) (by omega) (by omega)
      (hx.imp id fun e => by simp [e])
    have hd := (resizeWF_data h.ba r _ hr)
    refine ⟨{ h.put r with ba := { r with data := r.data.take h.ba.size.toNat ++ seqData t } }, ?_, ?_,
      baResize_exports h.ba r _ hr⟩
    · simp only [baIConcatE, E.bind_app, E.attempt_app, getBuf_obj o t hb, E.pure_app, curSize, Buf.len]
      refine (ite_app _ _ _ _).trans ((if_neg g).trans ?_)
      simp only [E.bind_app, E.attempt_app, resizeE, hr]
      rfl
    · show r.data.take h.ba.size.toNat ++ _ = _
      rw [hd]
  · have g : ¬ h.ba.size > baSizeMax - (t.length : Int) := by
      rw [show baSizeMax = 9223372036854775774 by decide]; omega
    have hl : 0 < t.length := List.length_pos_iff.2 ht
    have hr : baResize h.ba (h.ba.size + t.length) = .error pinned := by
      unfold baResize
      have a1 : ¬ h.ba.size + (t.length : Int) < 0 := by omega
      have a2 : ¬ h.ba.size + (t.length : Int) = h.ba.size := by omega
      simp only [bind, Except.bind, pure, Except.pure, if_neg a1, if_neg a2]
      simp [canResize, hx, pinned]
    have hl : baResizeLeft h.ba (h.ba.size + t.length) = h.ba := by
      unfold baResizeLeft
      rw [if_pos (.inr (.inr (.inl hx)))]
    have key : ∃ h' : H, baIConcatE (.obj o) h = (.error pinned, h') ∧ h'.ba = h.ba := by
      refine ⟨h.put (baResizeLeft h.ba (h.ba.size + t.length)), ?_, hl⟩
      simp only [baIConcatE, E.bind_app, E.attempt_app, getBuf_obj o t hb, E.pure_app, curSize, Buf.len]
      refine (ite_app _ _ _ _).trans ((if_neg g).trans ?_)
      simp only [E.bind_app, E.attempt_app, resizeE, hr]
      rfl
    obtain ⟨h', h1, h2⟩ := key
    rw [h1]
    exact ⟨rfl, h2⟩

/-- `BufferError` whenever `self` is not empty (the review's). -/
theorem alwaysPinned_wrong : ¬ IConcatOf (fun a h => if h.ba.data = [] then baIConcatE a h else (.error pinned, h)) :=
  fun h => by
    obtain ⟨_, h1, _⟩ := (((h hab (.bytes [99])).2 [99] rfl).2 (by decide)).1 (.inl rfl)
    have := congrArg (fun r => r.1.toOption) h1
    change (none : Option Unit) = some () at this
    exact absurd this (by decide)
/-- `x` put in front. -/
theorem inFront_wrong : ¬ IConcatOf (fun a h => match a with
    | .obj (.bytes t) => (.ok (), { h with ba := { h.ba with data := seqData t ++ h.ba.data } })
    | a => baIConcatE a h) :=
  fun h => by
    obtain ⟨h', h1, h2, _⟩ := (((h hab (.bytes [99])).2 [99] rfl).2 (by decide)).1 (.inl rfl)
    have := congrArg (fun r => r.2.ba.data) h1
    change _ = h'.ba.data at this
    rw [h2] at this
    exact absurd this (by decide)
/-- An empty `x` refused while the bytearray is exported. -/
theorem emptyPinned_wrong : ¬ IConcatOf (fun a h =>
    if 0 < h.ba.exports ∧ a.bufferCheck then (.error pinned, h) else baIConcatE a h) :=
  fun h => by
    obtain ⟨_, h1, _⟩ := (((h { ba := { data := [97], alloc := 1, exports := 1 } } (.bytes [])).2 [] rfl).2
      (by decide)).1 (.inr rfl)
    have := congrArg (fun r => r.1.toOption) h1
    change (none : Option Unit) = some () at this
    exact absurd this (by decide)
/-- An int taken as that many zero bytes, as `bytearray(n)` does. -/
theorem intZeros_wrong : ¬ IConcatOf (fun a h => match a with
    | .obj (.int n) => (.ok (), { h with ba := { h.ba with data := h.ba.data ++ List.replicate n.toNat 0 } })
    | a => baIConcatE a h) :=
  fun h => absurd (congrArg (fun r => r.1.toOption) ((h hab (.int 1)).1 rfl)) (by decide)

end PyLean.BytesObj.Bytes.Mend
