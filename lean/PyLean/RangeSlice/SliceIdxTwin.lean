import PyLean.RangeSlice.SliceIdxProps

/-!
`PySlice_GetIndicesEx` against `slice.indices` for every slice with object parts,
`evaluate_slice_index`, and `_PySlice_FromIndices`.
-/

namespace PyLean.RangeSlice

open PyLean

theorem notNone_range {o : Obj} {v : Int} (h : sliceIndexNotNone o = .ok v) :
    clampSsize v = v := by
  rw [sliceIndexNotNone_eq o] at h
  cases h2 : evaluateSliceIndex o with
  | ok w => rw [h2] at h; cases h; exact clampSsize_idem w
  | error e => rw [h2] at h; cases h

theorem sliceUnpackObj_eq (a b c : Option Obj) :
    sliceUnpackObj ⟨a, b, c⟩ =
      match evalOpt sliceIndexNotNone c with
      | .error e => .error e
      | .ok c' =>
        if c' = some 0 then .error stepZeroErr else
        match evalOpt sliceIndexNotNone a with
        | .error e => .error e
        | .ok a' =>
          match evalOpt sliceIndexNotNone b with
          | .error e => .error e
          | .ok b' => sliceUnpack ⟨a', b', c'⟩ := by
  rcases c with _ | oc <;> rcases a with _ | oa <;> rcases b with _ | ob <;>
    (try cases hc : sliceIndexNotNone oc) <;> (try cases ha : sliceIndexNotNone oa) <;>
    (try cases hb : sliceIndexNotNone ob) <;>
    (try have rc := notNone_range hc) <;> (try have ra := notNone_range ha) <;>
    (try have rb := notNone_range hb) <;>
    simp [sliceUnpackObj, sliceUnpack, evalOpt, bind, Except.bind, pure, Except.pure, throw,
      throwThe, MonadExceptOf.throw, stepZeroErr, *] <;>
    (repeat' split) <;> simp_all

theorem sliceUnpack_map_clamp (a b c : Option Int) :
    sliceUnpack ⟨a.map clampSsize, b.map clampSsize, c.map clampSsize⟩ = sliceUnpack ⟨a, b, c⟩ := by
  cases a <;> cases b <;> cases c <;> simp [sliceUnpack, clampSsize_idem]

/-- At the int level (RangeSlice/Model.lean): for `0 <= n <= PY_SSIZE_T_MAX` and a non-zero
step, `PySlice_Unpack` + `PySlice_AdjustIndices` give `slice.indices`' start and stop, the step
`clampStep`, and the mathematical length. -/
theorem unpack_adjust (sl : Slice) (n : Int) (hn : 0 ≤ n) (hn' : n ≤ ssizeMax)
    (h0 : sl.step ≠ some 0) :
    ∃ a b c L, getLongIndices sl n = .ok (a, b, c) ∧ IsLen a b c L ∧
      ∃ x y, sliceUnpack sl = .ok (x, y, clampStep c) ∧
        adjustIndices n x y (clampStep c) = (a, b, L) := by
  have hc := step_getD_ne h0
  have ⟨hsgn, hc'0, hlo, hhi, hid⟩ := clampStep_sign _ hc
  generalize hcdef : sl.step.getD 1 = c at hc hsgn hc'0 hlo hhi hid
  have hb := clip_bnds sl.start sl.stop c n hn
  generalize hadef : clipLong sl.start (startDflt c n) (lowerOf c) (upperOf c n) n = a at hb
  generalize hbdef : clipLong sl.stop (stopDflt c n) (lowerOf c) (upperOf c n) n = b at hb
  have hL := slow_isLen a b c hc
  refine ⟨a, b, c, computeRangeLengthSlow a b c, ?_, hL, ?_⟩
  · rw [getLongIndices_eq sl n h0, hcdef, hadef, hbdef]
  generalize hLdef : computeRangeLengthSlow a b c = L at hL
  have hbig : clampStep c = c ∨ (clampStep c = ssizeMax ∨ clampStep c = -ssizeMax) := by
    by_cases h1 : -ssizeMax ≤ c ∧ c ≤ ssizeMax
    · exact Or.inl (hid h1.1 h1.2)
    · right; unfold clampStep clampSsize ssizeMin ssizeMax at *
      split <;> (try split) <;> (try split) <;> omega
  obtain ⟨hL', _⟩ := len_clamped a b c (clampStep c) n L hn' hc hsgn hc'0 hbig hid hb hL
  have hlen' : computeRangeLengthSlow a b (clampStep c) = L :=
    isLen_unique (slow_isLen a b (clampStep c) hc'0) hL'
  refine ⟨_, _, by rw [sliceUnpack_eq sl h0, hcdef], ?_⟩
  unfold adjustIndices
  simp only
  rw [adjust_start sl.start c (clampStep c) n hn hn' hsgn,
    adjust_stop sl.stop c (clampStep c) n hn hn' hsgn, hadef, hbdef, adjust_len a b _ hc'0, hlen']

/-! ## `PySlice_GetIndicesEx` against `slice.indices` -/

/-- For every slice whose parts are any objects (ints of any size, `None`, `bool`, int
subclasses, objects whose `__index__` returns an int, an int subclass (with its
`DeprecationWarning`, raised or not) or a non-int, or raises, and objects with no `__index__`)
and every length `0 <= n <= sys.maxsize` (the length of a sequence), `PySlice_GetIndicesEx`
(list, tuple, str, bytes ... slicing) and `slice.indices(n)` agree: both fail or both succeed;
on success the start and stop are the same, the step is `slice.indices`' step clamped to
`[-sys.maxsize, sys.maxsize]`, and the slice length is the mathematical length of
`range(*s.indices(n))`; on failure the exception is the same, except that a part with no
`__index__` gives `slice.indices`' `TypeError('slice indices must be integers or None or have
an __index__ method')` and `PySlice_GetIndicesEx`'s `TypeError('slice indices must be integers or
have an __index__ method')`. The evaluation order (step, its zero check, start, stop) is the
same, so the first failing part is the same. -/
def GetIndicesExVsIndices : Prop :=
  ∀ (s : SliceOf (Option Obj)) (n : Int), 0 ≤ n → n ≤ ssizeMax →
    match sliceIndicesObj s (.int n), sliceGetIndicesEx s n with
    | .ok (a, b, c), .ok (a', b', c', L) => a' = a ∧ b' = b ∧ c' = clampStep c ∧ IsLen a b c L
    | .error e, .error e' => ErrCorr e e'
    | _, _ => False

theorem getIndicesExVsIndices_proven : GetIndicesExVsIndices := by
  intro s n h0 h1
  obtain ⟨a, b, c⟩ := s
  have hI : sliceIndicesObj ⟨a, b, c⟩ (.int n) = getLongIndicesObj ⟨a, b, c⟩ n := by
    simp [sliceIndicesObj, numberIndex, bind, Except.bind, show ¬ n < 0 by omega]
  rw [hI, getLongIndicesObj_eq]
  unfold sliceGetIndicesEx
  rw [sliceUnpackObj_eq]
  obtain ⟨hcok, hcerr⟩ := evalOpt_corr c
  cases hc : evalOpt evaluateSliceIndex c with
  | error e =>
    obtain ⟨e', he', hco⟩ := hcerr e hc
    simp only [he']
    exact hco
  | ok c' =>
    rw [hcok c' hc]
    by_cases hz : c' = some 0
    · have hz' : c'.map clampSsize = some 0 := by rw [hz]; simp [(clampSsize_zero 0).2 rfl]
      simp only [hz, hz', if_true]
      exact Or.inl rfl
    · have hz' : c'.map clampSsize ≠ some 0 := by
        cases c' with
        | none => simp
        | some v => simpa [clampSsize_zero] using hz
      simp only [hz, hz', if_false]
      obtain ⟨haok, haerr⟩ := evalOpt_corr a
      cases ha : evalOpt evaluateSliceIndex a with
      | error e =>
        obtain ⟨e', he', hco⟩ := haerr e ha
        simp only [he']
        exact hco
      | ok a' =>
        rw [haok a' ha]
        obtain ⟨hbok, hberr⟩ := evalOpt_corr b
        cases hb : evalOpt evaluateSliceIndex b with
        | error e =>
          obtain ⟨e', he', hco⟩ := hberr e hb
          simp only [he']
          exact hco
        | ok b' =>
          rw [hbok b' hb]
          simp only
          rw [sliceUnpack_map_clamp]
          obtain ⟨A, B, C, L, hg, hL, x, y, hu, hadj⟩ := unpack_adjust ⟨a', b', c'⟩ n h0 h1 hz
          rw [hg, hu]
          simp only [hadj]
          simpa using hL

/-- The broad statement: `PySlice_GetIndicesEx` raises exactly the exception `slice.indices`
raises. -/
def GetIndicesExSameError : Prop :=
  ∀ (s : SliceOf (Option Obj)) (n : Int), 0 ≤ n → n ≤ ssizeMax → ∀ e e',
    sliceIndicesObj s (.int n) = .error e → sliceGetIndicesEx s n = .error e' → e' = e

/-- `slice('a').indices(3)` raises `TypeError('slice indices must be integers or None or have an
__index__ method')`, while `[0, 1, 2][slice('a')]` (`PySlice_GetIndicesEx` with length 3)
raises `TypeError('slice indices must be integers or have an __index__ method')`. -/
theorem getIndicesExSameError_refuted : ¬ GetIndicesExSameError := by
  intro h
  have h1 : sliceIndicesObj ⟨some (.other "str"), none, none⟩ (.int 3) = .error sliceIdxErrLong := by
    decide +kernel
  have h2 : sliceGetIndicesEx ⟨some (.other "str"), none, none⟩ 3 = .error sliceIdxErrShort := by
    decide +kernel
  have := h _ 3 (by decide) (by decide) _ _ h1 h2
  revert this
  decide +kernel

/-! ## `evaluate_slice_index` -/

/-- `evaluate_slice_index(v)` is `PyNumber_Index(v)` (`operator.index`, exact and unbounded) for
every object whose type has `__index__` (its exceptions and `DeprecationWarning` propagate), and
`TypeError('slice indices must be integers or None or have an __index__ method')` for every
other object; and the converter `PySlice_Unpack` uses (`_PyEval_SliceIndexNotNone`, with its
compact-int fast path) returns exactly that value clamped to `Py_ssize_t`, or the same
exception, except for the reworded no-`__index__` message. -/
def EvaluateSliceIndexSpec : Prop :=
  ∀ o : Obj,
    (o.hasIndex = true → evaluateSliceIndex o = numberIndex o) ∧
    (o.hasIndex = false → evaluateSliceIndex o = .error sliceIdxErrLong) ∧
    sliceIndexNotNone o = match evaluateSliceIndex o with
      | .ok v => .ok (clampSsize v)
      | .error e => .error (if o.hasIndex then e else sliceIdxErrShort)

theorem evaluateSliceIndexSpec_proven : EvaluateSliceIndexSpec := by
  intro o
  refine ⟨fun h => by simp [evaluateSliceIndex, h], fun h => by simp [evaluateSliceIndex, h],
    sliceIndexNotNone_eq o⟩

/-! ## `_PySlice_FromIndices` -/

/-- Sequence index `x` for a length `n`: from the end when negative, clipped to `[0, n]`. -/
def seqIdx (x n : Int) : Int :=
  if x < 0 then (if x + n < 0 then 0 else x + n) else if x > n then n else x

/-- `PySequence_GetSlice(o, i, j)` (and `SetSlice`, `DelSlice`) hand `o.__getitem__` the key
`_PySlice_FromIndices(i, j)`: for every `Py_ssize_t` pair it is `slice(i, j, None)` with exact
ints, and for every length `0 <= n <= sys.maxsize`, `PySlice_GetIndicesEx` of it selects
`o[i:j]`'s positions: start and stop counted from the end when negative and clipped to
`[0, n]`, step 1, and `max(0, stop - start)` items. -/
def FromIndicesSpec : Prop :=
  ∀ (i j n : Int), ssizeMin ≤ i → i ≤ ssizeMax → ssizeMin ≤ j → j ≤ ssizeMax →
    0 ≤ n → n ≤ ssizeMax →
    sliceFromIndices i j = ⟨some (.int i), some (.int j), none⟩ ∧
    sliceGetIndicesEx (sliceFromIndices i j) n =
      .ok (seqIdx i n, seqIdx j n, 1,
        if seqIdx i n < seqIdx j n then seqIdx j n - seqIdx i n else 0)

theorem fromIndicesSpec_proven : FromIndicesSpec := by
  intro i j n hi1 hi2 hj1 hj2 hn1 hn2
  refine ⟨rfl, ?_⟩
  have hi : sliceIndexNotNone (.int i) = .ok i := by
    rw [sliceIndexNotNone_eq]
    simp [evaluateSliceIndex, Obj.hasIndex, numberIndex, clampSsize_id hi1 hi2]
  have hj : sliceIndexNotNone (.int j) = .ok j := by
    rw [sliceIndexNotNone_eq]
    simp [evaluateSliceIndex, Obj.hasIndex, numberIndex, clampSsize_id hj1 hj2]
  have hu : sliceUnpackObj (sliceFromIndices i j) = .ok (i, j, 1) := by
    simp [sliceFromIndices, pySliceNew, buildSliceConsume2, sliceUnpackObj, hi, hj, bind,
      Except.bind, pure, Except.pure]
  simp only [sliceGetIndicesEx, hu, adjustIndices, adjustOne, seqIdx]
  simp only [show ¬ (1 : Int) < 0 by decide, if_false, Int.tdiv_one]
  congr 1
  split <;> split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
    simp_all <;> omega

end PyLean.RangeSlice
