import PyLean.RangeSlice.SliceIdx

/-!
`slice.indices` (`_PySlice_GetLongIndices`, `evaluate_slice_index`) against
`PySlice_GetIndicesEx` (`PySlice_Unpack` + `PySlice_AdjustIndices`, `_PyEval_SliceIndex`) for
slices with arbitrary object parts, and `_PySlice_FromIndices`.
-/

namespace PyLean.RangeSlice

open PyLean

/-! ## Clamping facts -/

theorem clampSsize_cases (v : Int) :
    (v < ssizeMin ∧ clampSsize v = ssizeMin) ∨ (ssizeMax < v ∧ clampSsize v = ssizeMax) ∨
      (ssizeMin ≤ v ∧ v ≤ ssizeMax ∧ clampSsize v = v) := by
  unfold clampSsize
  by_cases h1 : v < ssizeMin
  · exact Or.inl ⟨h1, if_pos h1⟩
  · by_cases h2 : v > ssizeMax
    · exact Or.inr (Or.inl ⟨h2, by rw [if_neg h1, if_pos h2]⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, by rw [if_neg h1, if_neg h2]⟩)

theorem clampSsize_id {v : Int} (h1 : ssizeMin ≤ v) (h2 : v ≤ ssizeMax) : clampSsize v = v := by
  rcases clampSsize_cases v with h | h | h <;> omega

theorem clampSsize_range (v : Int) : ssizeMin ≤ clampSsize v ∧ clampSsize v ≤ ssizeMax := by
  rcases clampSsize_cases v with h | h | h <;> (try unfold ssizeMin at h) <;> (try unfold ssizeMax at h) <;>
    unfold ssizeMin ssizeMax <;> omega

theorem clampSsize_idem (v : Int) : clampSsize (clampSsize v) = clampSsize v :=
  clampSsize_id (clampSsize_range v).1 (clampSsize_range v).2

theorem clampSsize_zero (v : Int) : clampSsize v = 0 ↔ v = 0 := by
  rcases clampSsize_cases v with h | h | h <;> (try unfold ssizeMin at h) <;> (try unfold ssizeMax at h) <;>
    constructor <;> intro <;> omega

/-! ## One part: `evaluate_slice_index` against `_PyEval_SliceIndexNotNone` -/

theorem sliceIndexIdx_eq (o : Obj) :
    sliceIndexIdx o = match evaluateSliceIndex o with
      | .ok v => .ok (clampSsize v)
      | .error e => .error (if o.hasIndex then e else sliceIdxErrShort) := by
  unfold sliceIndexIdx evaluateSliceIndex numberAsSsizeClamp
  by_cases h : o.hasIndex = true
  · simp only [h, if_true]
    cases numberIndex o <;> rfl
  · simp only [h, if_false]
    rfl

/-- The converter of `PySlice_Unpack` is the converter of `slice.indices` clamped to
`Py_ssize_t`, except for the message of the no-`__index__` `TypeError`. -/
theorem sliceIndexNotNone_eq (o : Obj) :
    sliceIndexNotNone o = match evaluateSliceIndex o with
      | .ok v => .ok (clampSsize v)
      | .error e => .error (if o.hasIndex then e else sliceIdxErrShort) := by
  have key := sliceIndexIdx_eq o
  cases o with
  | int v =>
    simp only [sliceIndexNotNone]
    split
    · rename_i hc
      simp only [isCompact, decide_eq_true_eq] at hc
      simp only [evaluateSliceIndex, Obj.hasIndex, numberIndex, if_true]
      rw [clampSsize_id (by unfold ssizeMin; omega) (by unfold ssizeMax; omega)]
    · exact key
  | bool b => exact key
  | intSub v tp => exact key
  | index tp r => exact key
  | slice s => exact key
  | other tp => exact key

theorem evaluateSliceIndex_err {o : Obj} {e : PyExc} (h : evaluateSliceIndex o = .error e)
    (hn : o.hasIndex = false) : e = sliceIdxErrLong := by
  unfold evaluateSliceIndex at h
  rw [hn] at h
  simp at h
  exact h.symm

/-- `evalOpt f p`: convert a part that may be `None` (`none`). -/
def evalOpt (f : Obj → Py Int) : Option Obj → Py (Option Int)
  | none => .ok none
  | some o =>
    match f o with
    | .ok v => .ok (some v)
    | .error e => .error e

/-- The relation between the exceptions of the two converters. -/
def ErrCorr (e e' : PyExc) : Prop := e' = e ∨ (e = sliceIdxErrLong ∧ e' = sliceIdxErrShort)

theorem evalOpt_corr (x : Option Obj) :
    (∀ v, evalOpt evaluateSliceIndex x = .ok v →
      evalOpt sliceIndexNotNone x = .ok (v.map clampSsize)) ∧
    (∀ e, evalOpt evaluateSliceIndex x = .error e →
      ∃ e', evalOpt sliceIndexNotNone x = .error e' ∧ ErrCorr e e') := by
  cases x with
  | none =>
    refine ⟨fun v h => ?_, fun e h => ?_⟩
    · simp only [evalOpt] at h; cases h; rfl
    · simp [evalOpt] at h
  | some o =>
    simp only [evalOpt]
    rw [sliceIndexNotNone_eq o]
    cases h : evaluateSliceIndex o with
    | ok v =>
      refine ⟨fun w hw => ?_, fun e he => ?_⟩
      · cases hw; rfl
      · cases he
    | error e =>
      refine ⟨fun w hw => ?_, fun e' he => ?_⟩
      · cases hw
      · cases he
        by_cases hi : o.hasIndex = true
        · exact ⟨e, by simp [hi], Or.inl rfl⟩
        · have hf : o.hasIndex = false := by simpa using hi
          refine ⟨sliceIdxErrShort, by simp [hf], Or.inr ⟨evaluateSliceIndex_err h hf, rfl⟩⟩

theorem evalOpt_range {x : Option Obj} {v : Option Int}
    (h : evalOpt sliceIndexNotNone x = .ok v) : v.map clampSsize = v := by
  cases x with
  | none => simp [evalOpt] at h; subst h; rfl
  | some o =>
    simp only [evalOpt] at h
    rw [sliceIndexNotNone_eq o] at h
    cases h2 : evaluateSliceIndex o with
    | ok w => rw [h2] at h; cases h; simp [clampSsize_idem]
    | error e => rw [h2] at h; cases h

/-! ## The object-level functions in terms of the int-level ones -/

theorem getLongIndicesObj_eq (a b c : Option Obj) (n : Int) :
    getLongIndicesObj ⟨a, b, c⟩ n =
      match evalOpt evaluateSliceIndex c with
      | .error e => .error e
      | .ok c' =>
        if c' = some 0 then .error stepZeroErr else
        match evalOpt evaluateSliceIndex a with
        | .error e => .error e
        | .ok a' =>
          match evalOpt evaluateSliceIndex b with
          | .error e => .error e
          | .ok b' => getLongIndices ⟨a', b', c'⟩ n := by
  rcases c with _ | oc <;> rcases a with _ | oa <;> rcases b with _ | ob <;>
    (try cases hc : evaluateSliceIndex oc) <;> (try cases ha : evaluateSliceIndex oa) <;>
    (try cases hb : evaluateSliceIndex ob) <;>
    simp [getLongIndicesObj, getLongIndices, evalOpt, bind, Except.bind, pure, Except.pure, throw,
      throwThe, MonadExceptOf.throw, clipLong, stepZeroErr, *] <;>
    (repeat' split) <;> simp_all

end PyLean.RangeSlice
