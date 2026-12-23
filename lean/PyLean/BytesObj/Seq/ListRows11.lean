import PyLean.BytesObj.Seq.ListRows10
import PyLean.BytesObj.Seq.ListAssX
import PyLean.BytesObj.Seq.SliceProps
import PyLean.RangeSlice.SliceIdxProps

/-!
`_PyList_BinarySlice` and `list_ass_subscript` with slice bounds that are objects
(Objects/listobject.c:740-762, :3918-3934, CPython 3.15.2).
-/

namespace PyLean.BytesObj.Seq

open PyLean
open PyLean.RangeSlice (Slice adjustIndices sliceUnpack clampSsize)

variable {α : Type}

/-! ## `_PyList_BinarySlice` -/

theorem sliceIndexArg_range (a : IdxArg α) (o o' : LObj α) (v : Int) (h : sliceIndexArg a o = (.ok v, o')) :
    ssizeMin ≤ v ∧ v ≤ ssizeMax := by
  unfold sliceIndexArg at h
  split at h
  · simp at h
  · simp at h
  · simp only [Prod.mk.injEq, Except.ok.injEq] at h
    rw [← h.1]; exact RangeSlice.clampSsize_range _

theorem evalSliceIndexL_range (a : Option (IdxArg α)) (d : Int) (o o' : LObj α) (v : Int)
    (hd : ssizeMin ≤ d ∧ d ≤ ssizeMax) (h : evalSliceIndexL a d o = (.ok v, o')) :
    ssizeMin ≤ v ∧ v ≤ ssizeMax := by
  cases a with
  | none => simp only [evalSliceIndexL, Prod.mk.injEq, Except.ok.injEq] at h; rw [← h.1]; exact hd
  | some a => exact sliceIndexArg_range a o o' v h

/-- A list whose `__index__` effects are given: `[0, 1, 2, 3]`. -/
def bsList : LObj Int := { items := [0, 1, 2, 3], allocated := 4, hasItems := true }

/-- `l[a:b]` on an exact list under `BINARY_SLICE` (`_PyList_BinarySlice`, listobject.c:740-762, with
`_PyEval_SliceIndex`, Python/ceval.c:2948-2979), for every pair of bounds, each `None`, an `int`, an
object with `__index__` (user code that may raise and may change the list) or an object without one:

* `None` keeps the default (`istart = 0`, `istop = PY_SSIZE_T_MAX`, :744-745); an `int` saturates to
  `Py_ssize_t`; an object without `__index__` is `TypeError("slice indices must be integers or have
  an __index__ method")`;
* `start` is converted first: its exception is the result, with the list as its `__index__` left it,
  and `stop` is never converted (:749-751); then `stop`'s (:752-754), on the list `start` left;
* otherwise the result is what `l[slice(a, b)]` (`list_subscript`, the generic `BINARY_SLICE` path,
  Python/bytecodes.c:1093-1102) gives on the list as both conversions left it, for the converted
  values `a` and `b`: the size is read after them (:757);
* with int/None bounds, no code runs and the result is `listBinarySlice` (`bytesobj-list-binary-slice`);
* the witness of 3.15.2: on `[0, 1, 2, 3]`, a start whose `__index__` extends the list by
  `[7, 8, 9]` and returns 1, and a stop `-1`, give `[1, 2, 3, 7, 8]`, not the `[1, 2]` of a size read
  before the conversions.

No hypothesis. -/
def ListBinarySliceObj : Prop :=
  ∀ (α : Type) (o : LObj α) (start stop : Option (IdxArg α)),
    (∀ (d : Int) (p : LObj α), evalSliceIndexL (none : Option (IdxArg α)) d p = (.ok d, p)) ∧
    (∀ (n : Int) (tp : String) (d : Int) (p : LObj α),
      evalSliceIndexL (some (IdxArg.int n tp)) d p = (.ok (clampSsize n), p)) ∧
    (∀ (tp : String) (d : Int) (p : LObj α), evalSliceIndexL (some (IdxArg.notIndex tp : IdxArg α)) d p =
      (.error (.typeError "slice indices must be integers or have an __index__ method"), p)) ∧
    (∀ (tp : String) (f : LObj α → Py Int × LObj α) (d : Int) (p : LObj α),
      evalSliceIndexL (some (IdxArg.index tp f)) d p =
        ((match (f p).1 with | .ok n => .ok (clampSsize n) | .error e => .error e), (f p).2)) ∧
    (∀ e o1, evalSliceIndexL start 0 o = (.error e, o1) → listBinarySliceObj o start stop = (.error e, o1)) ∧
    (∀ a o1 e o2, evalSliceIndexL start 0 o = (.ok a, o1) → evalSliceIndexL stop ssizeMax o1 = (.error e, o2) →
      listBinarySliceObj o start stop = (.error e, o2)) ∧
    (∀ a o1 b o2, evalSliceIndexL start 0 o = (.ok a, o1) → evalSliceIndexL stop ssizeMax o1 = (.ok b, o2) →
      ∃ r, listBinarySliceObj o start stop = (.ok r, o2) ∧
        listGetSlice o2.items ⟨some a, some b, none⟩ = .ok r ∧
        ssizeMin ≤ a ∧ a ≤ ssizeMax ∧ ssizeMin ≤ b ∧ b ≤ ssizeMax) ∧
    (∀ a b : Option Int, listBinarySliceObj o (a.map (fun n => IdxArg.int n)) (b.map (fun n => IdxArg.int n)) =
      (.ok (listBinarySlice o.items ⟨a, b, none⟩), o)) ∧
    (listBinarySliceObj bsList
        (some (IdxArg.index "Ix" (fun p => (.ok 1, { p with items := p.items ++ [7, 8, 9] }))))
        (some (IdxArg.int (-1))) =
      (.ok (LObj.prealloc [1, 2, 3, 7, 8]),
        { bsList with items := [0, 1, 2, 3, 7, 8, 9] }))

theorem listBinarySliceObj_proven : ListBinarySliceObj := by
  intro α o start stop
  have hM : ssizeMin ≤ ssizeMax := by decide
  have h0 : ssizeMin ≤ (0 : Int) ∧ (0 : Int) ≤ ssizeMax := by decide
  refine ⟨fun d p => rfl, fun n tp d p => rfl, fun tp d p => rfl, fun tp f d p => ?_,
    fun e o1 h => ?_, fun a o1 e o2 h1 h2 => ?_, fun a o1 b o2 h1 h2 => ?_, fun a b => ?_, by decide⟩
  · simp only [evalSliceIndexL, sliceIndexArg, IdxArg.index?]
    cases f p with
    | mk r p' => cases r <;> rfl
  · simp only [listBinarySliceObj, h]
  · simp only [listBinarySliceObj, h1, h2]
  · have ha := evalSliceIndexL_range start 0 o o1 a h0 h1
    have hb := evalSliceIndexL_range stop ssizeMax o1 o2 b ⟨hM, Int.le_refl _⟩ h2
    refine ⟨_, by simp only [listBinarySliceObj, h1, h2]; rfl, ?_, ha.1, ha.2, hb.1, hb.2⟩
    rw [listBinarySlice_proven α o2.items (some a) (some b)]
    simp only [listBinarySlice, unpackIndices, RangeSlice.clampSsize_id ha.1 ha.2,
      RangeSlice.clampSsize_id hb.1 hb.2]
  · cases a <;> cases b <;> rfl

/-! ## `list_ass_subscript` -/

theorem sliceUnpackX_ofSlice (s : Slice) (o : LObj α) :
    sliceUnpackX (SliceX.ofSlice s) o =
      (match sliceUnpack s with | .ok r => .ok r | .error e => .error e, o) := by
  obtain ⟨st, sp, ss⟩ := s
  cases ss with
  | none =>
    cases st <;> cases sp <;>
      simp [sliceUnpackX, unpackStepX, evalSliceIndexL, SliceX.ofSlice, sliceUnpack, sliceIndexArg, IdxArg.index?, bind, Except.bind,
        pure, Except.pure]
  | some c =>
    by_cases hc : clampSsize c = 0
    · simp [sliceUnpackX, unpackStepX, evalSliceIndexL, SliceX.ofSlice, sliceUnpack, sliceIndexArg, IdxArg.index?, bind, Except.bind,
        pure, Except.pure, hc, throw, throwThe, MonadExceptOf.throw]
    · cases st <;> cases sp <;>
        simp [sliceUnpackX, unpackStepX, evalSliceIndexL, SliceX.ofSlice, sliceUnpack, sliceIndexArg, IdxArg.index?, bind, Except.bind,
          pure, Except.pure, hc]

/-- The slice arm of the int/None model, once `PySlice_Unpack` succeeded, is `assSliceArmX`. -/
theorem any_slice_ok (o : LObj α) (s : Slice) (r : Int × Int × Int) (value : Option (α × SeqView α))
    (hu : sliceUnpack s = .ok r) :
    listAssSubscriptAny o (.slice s) value = assSliceArmX o r.1 r.2.1 r.2.2 value := by
  obtain ⟨a, b, c⟩ := r
  rcases value with _ | ⟨x, _ | items | f | _⟩
  · simp only [listAssSubscriptAny, listAssSubscript, hu, bind, Except.bind, assSliceArmX]
    split <;> (try split) <;> rfl
  · simp only [listAssSubscriptAny, listAssSubscript, hu, bind, Except.bind, assSliceArmX, seqFastX,
      listAssSubscript.assSeq]
    split <;> (try split) <;> (try split) <;> rfl
  · simp only [listAssSubscriptAny, listAssSubscript, hu, bind, Except.bind, assSliceArmX, seqFastX,
      listAssSubscript.assSeq]
    split <;> (try split) <;> (try split) <;> rfl
  · simp only [listAssSubscriptAny, hu, assSliceArmX, seqFastX]
    cases f o with
    | mk r o' =>
      cases r with
      | error e => rfl
      | ok items =>
        simp only [listAssSubscript, hu, bind, Except.bind, listAssSubscript.assSeq]
        split <;> (try split) <;> (try split) <;> rfl
  · simp only [listAssSubscriptAny, listAssSubscript, hu, bind, Except.bind, assSliceArmX, seqFastX, liftRes]

theorem any_slice_err (o : LObj α) (s : Slice) (e : PyExc) (value : Option (α × SeqView α))
    (hu : sliceUnpack s = .error e) :
    listAssSubscriptAny o (.slice s) value = (o, some e) := by
  rcases value with _ | ⟨x, _ | items | f | _⟩ <;>
    simp [listAssSubscriptAny, listAssSubscript, hu, bind, Except.bind, liftRes]

theorem unpackStepX_range (x : Option (IdxArg α)) (o o1 : LObj α) (step : Int)
    (h : unpackStepX x o = (.ok step, o1)) : step ≠ 0 ∧ -ssizeMax ≤ step ∧ step ≤ ssizeMax := by
  have hM : ssizeMax = 9223372036854775807 := rfl
  have hm : ssizeMin = -9223372036854775808 := rfl
  cases x with
  | none => simp only [unpackStepX, Prod.mk.injEq, Except.ok.injEq] at h; rw [← h.1]; decide
  | some x =>
    simp only [unpackStepX] at h
    cases hx : sliceIndexArg x o with
    | mk r o2 =>
      rw [hx] at h
      cases r with
      | error e => simp at h
      | ok st =>
        have hr := sliceIndexArg_range x o o2 st hx
        simp only at h
        split at h
        · simp at h
        · simp only [Prod.mk.injEq, Except.ok.injEq] at h
          rw [← h.1]
          rw [hM, hm] at hr
          rw [hM]
          split <;> omega

theorem sliceUnpackX_range (s : SliceX α) (o o' : LObj α) (a b c : Int)
    (h : sliceUnpackX s o = (.ok (a, b, c), o')) :
    ssizeMin ≤ a ∧ a ≤ ssizeMax ∧ ssizeMin ≤ b ∧ b ≤ ssizeMax ∧ c ≠ 0 ∧ -ssizeMax ≤ c ∧ c ≤ ssizeMax := by
  unfold sliceUnpackX at h
  cases h1 : unpackStepX s.step o with
  | mk r1 o1 =>
    rw [h1] at h
    cases r1 with
    | error e => simp at h
    | ok step =>
      have hst := unpackStepX_range s.step o o1 step h1
      simp only at h
      cases h2 : evalSliceIndexL s.start (if step < 0 then ssizeMax else 0) o1 with
      | mk r2 o2 =>
        rw [h2] at h
        cases r2 with
        | error e => simp at h
        | ok start =>
          have hsr := evalSliceIndexL_range s.start _ o1 o2 start (by split <;> decide) h2
          simp only at h
          cases h3 : evalSliceIndexL s.stop (if step < 0 then ssizeMin else ssizeMax) o2 with
          | mk r3 o3 =>
            rw [h3] at h
            cases r3 with
            | error e => simp at h
            | ok stop =>
              have hpr := evalSliceIndexL_range s.stop _ o2 o3 stop (by split <;> decide) h3
              simp only [Prod.mk.injEq, Except.ok.injEq] at h
              obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := h
              exact ⟨hsr.1, hsr.2, hpr.1, hpr.2, hst⟩

/-- `PySlice_Unpack` is the identity on values it produced. -/
theorem sliceUnpack_unpacked (a b c : Int) (ha : ssizeMin ≤ a ∧ a ≤ ssizeMax) (hb : ssizeMin ≤ b ∧ b ≤ ssizeMax)
    (hc : c ≠ 0 ∧ -ssizeMax ≤ c ∧ c ≤ ssizeMax) :
    sliceUnpack ⟨some a, some b, some c⟩ = .ok (a, b, c) := by
  have hm : ssizeMin ≤ c := by
    have : ssizeMin ≤ -ssizeMax := by decide
    omega
  have hcc := RangeSlice.clampSsize_id hm hc.2.2
  simp [sliceUnpack, bind, Except.bind, pure, Except.pure, hcc, hc.1, RangeSlice.clampSsize_id ha.1 ha.2,
    RangeSlice.clampSsize_id hb.1 hb.2, show ¬ c < -ssizeMax by omega]

/-- `[0, 1, 2, 3, 4, 5]`. -/
def asList : LObj Int := { items := [0, 1, 2, 3, 4, 5], allocated := 6, hasItems := true }

/-- `l[item] = value` and `del l[item]` through `list_ass_subscript` (listobject.c:3918-3934, the
`mp_ass_subscript` of `list`; in the default build its body is `list_ass_subscript_lock_held`,
:3752-3916), for every key, including slices whose parts are objects with `__index__` (user code that
may raise and may change the list):

* a key that is neither an index nor a slice is `TypeError("list indices must be integers or slices,
  not <type>")`, the list unchanged (:3910-3914);
* an index (an `int`, or an object whose `__index__` runs first and may change the list) is the index
  arm of `list_ass_subscript_lock_held` (:3758-3765, `bytesobj-list-ass-subscript-arms`: the size read
  after `__index__`, `IndexError("list assignment index out of range")`, the `cannot fit` error);
* a slice converts its step, then its start, then its stop (`PySlice_Unpack`,
  Objects/sliceobject.c:218-262), each on the list as the previous conversion left it: the first
  exception, or `ValueError("slice step cannot be zero")` right after the step (before the start is
  converted), is the result with the list as the conversions left it;
* otherwise the result is exactly that of the same store or deletion with the converted int bounds on
  the list as the conversions left it (`listAssSubscriptAny`, whose slice arm is pinned by
  `bytesobj-list-ass-slice-errors`, `-ass-slice-iter`, `-del-slice` and
  `sequences-list-slice-assign`): so the size is read after every `__index__`, and, for `l[s] = l`,
  the copy is of the list as they left it;
* with int/None slice parts, no code runs and this is `listAssSubscriptAny` itself (the twin);
* witnesses of 3.15.2 on `[0, 1, 2, 3, 4, 5]`: `del l[i:None:j]` with `i.__index__` appending 7 and
  returning 1, and `j.__index__` appending 8 and returning 2, leaves `[0, 2, 4, 8]` (the step is
  converted first; converting the start first would leave `[0, 2, 4, 7]`); `l[i:None:2] = [10, 11, 12]`
  with `i.__index__` appending 9 and returning 0 raises `ValueError("attempt to assign sequence of size
  3 to extended slice of size 4")` with the list `[0, 1, 2, 3, 4, 5, 9]` (the size is read after the
  conversion); and a raising start with a zero step raises the step's `ValueError`.

No hypothesis. -/
def ListAssSubscriptObj : Prop :=
  ∀ (α : Type) (o : LObj α) (value : Option (α × SeqView α)),
    (∀ tp, listAssSubscriptW o (.other tp) value =
      (o, some (.typeError s!"list indices must be integers or slices, not {trunc200 tp}"))) ∧
    (∀ n tp, listAssSubscriptW o (.int n tp) value = listAssSubscriptAny o (.int n tp) value) ∧
    (∀ tp f, listAssSubscriptW o (.index tp f) value = listAssSubscriptAny o (.index tp f) value) ∧
    (∀ (s : SliceX α) (x : IdxArg α) (e : PyExc) (o1 : LObj α), s.step = some x →
      sliceIndexArg x o = (.error e, o1) → listAssSubscriptW o (.slice s) value = (o1, some e)) ∧
    (∀ (s : SliceX α) (x : IdxArg α) (o1 : LObj α), s.step = some x →
      sliceIndexArg x o = (.ok 0, o1) →
      listAssSubscriptW o (.slice s) value = (o1, some (.valueError "slice step cannot be zero"))) ∧
    (∀ (s : SliceX α) (e : PyExc) (o' : LObj α), sliceUnpackX s o = (.error e, o') →
      listAssSubscriptW o (.slice s) value = (o', some e)) ∧
    (∀ (s : SliceX α) (a b c : Int) (o' : LObj α), sliceUnpackX s o = (.ok (a, b, c), o') →
      listAssSubscriptW o (.slice s) value = listAssSubscriptAny o' (.slice ⟨some a, some b, some c⟩) value) ∧
    (∀ s : Slice, listAssSubscriptW o (.slice (SliceX.ofSlice s)) value = listAssSubscriptAny o (.slice s) value) ∧
    ((listAssSubscriptW asList
        (.slice ⟨some (.index "Ix" (fun p => (.ok 1, { p with items := p.items ++ [7] }))), none,
          some (.index "Ix" (fun p => (.ok 2, { p with items := p.items ++ [8] })))⟩) none).1.items =
      [0, 2, 4, 8]) ∧
    (listAssSubscriptW asList
        (.slice ⟨some (.index "Ix" (fun p => (.ok 0, { p with items := p.items ++ [9] }))), none,
          some (.int 2)⟩) (some (0, .seq [10, 11, 12])) =
      ({ asList with items := [0, 1, 2, 3, 4, 5, 9] },
        some (.valueError "attempt to assign sequence of size 3 to extended slice of size 4"))) ∧
    (listAssSubscriptW asList
        (.slice ⟨some (.index "Ix" (fun p => (.error (.valueError "idx"), p))), none, some (.int 0)⟩)
        (some (0, .seq [10])) =
      (asList, some (.valueError "slice step cannot be zero")))

theorem listAssSubscriptObj_proven : ListAssSubscriptObj := by
  intro α o value
  have hArm : ∀ (s : SliceX α) (a b c : Int) (o' : LObj α), sliceUnpackX s o = (.ok (a, b, c), o') →
      listAssSubscriptW o (.slice s) value = assSliceArmX o' a b c value := by
    intro s a b c o' h
    simp only [listAssSubscriptW, listAssSubscriptLHX, h]
  refine ⟨fun tp => rfl, fun n tp => rfl, fun tp f => rfl, fun s x e o1 hs hx => ?_,
    fun s x o1 hs hx => ?_, fun s e o' h => ?_, fun s a b c o' h => ?_, fun s => ?_, by decide, by decide,
    by decide⟩
  · simp only [listAssSubscriptW, listAssSubscriptLHX, sliceUnpackX, unpackStepX, hs, hx]
  · simp only [listAssSubscriptW, listAssSubscriptLHX, sliceUnpackX, unpackStepX, hs, hx, ite_true]
  · simp only [listAssSubscriptW, listAssSubscriptLHX, h]
  · obtain ⟨ha1, ha2, hb1, hb2, hc⟩ := sliceUnpackX_range s o o' a b c h
    rw [hArm s a b c o' h, any_slice_ok o' _ (a, b, c) value (sliceUnpack_unpacked a b c ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ hc)]
  · cases hu : sliceUnpack s with
    | error e =>
      rw [any_slice_err o s e value hu]
      simp only [listAssSubscriptW, listAssSubscriptLHX, sliceUnpackX_ofSlice, hu]
    | ok r =>
      obtain ⟨a, b, c⟩ := r
      rw [any_slice_ok o s (a, b, c) value hu]
      exact hArm _ a b c o (by rw [sliceUnpackX_ofSlice, hu])

end PyLean.BytesObj.Seq
