import PyLean.RangeSlice.Index

/-!
`range_item` (the `sq_item` slot, reached through `PySequence_GetItem`) and `range_repr`,
Objects/rangeobject.c of CPython 3.15.2.
-/

namespace PyLean.RangeSlice

open PyLean

/-! ## `sq_item`: `range_item` -/

/-- `range_item`, rangeobject.c:406-416: `PyLong_FromSsize_t(i)` (:409; its only failure,
:410-412, is a `MemoryError` from allocation, out of scope as everywhere in this module),
then `compute_range_item` on that int (:413), which adds the length to a negative index
itself (:367-378) before the bounds checks. `i` is a C `Py_ssize_t`. -/
def rangeItem (r : Range) (i : Int) : Py Int :=
  computeRangeItem r i

/-- `PySequence_GetItem(r, i)`, Objects/abstract.c:1841-1868, for a range, whose
`range_as_sequence` (rangeobject.c:686-695) has `sq_length = range_length` and
`sq_item = range_item`: a negative `i` first gets `sq_length` added (:1849-1857, a failing
`len` returns its error at :1853-1855), then `sq_item` is called (:1859). -/
def sequenceGetItem (r : Range) (i : Int) : Py Int :=
  if i < 0 then do
    let l ← rangeLength r
    rangeItem r (i + l)
  else rangeItem r i

/-- **`range_item` for every `Py_ssize_t` index.** For every range (`r.WF`, the type
invariant; `L` its mathematical length) and every `i` in the C `Py_ssize_t` range (the
slot's argument type), `range_item(r, i)` is element `i` for `0 <= i < L`, element `i + L`
for `-L <= i < 0`, and `IndexError('range object index out of range')` otherwise; and
`PySequence_GetItem` hands a non-negative index to it unchanged. -/
def RangeItemSq : Prop :=
  ∀ (r : Range) (L i : Int), r.WF → r.Len L → ssizeMin ≤ i → i ≤ ssizeMax →
    rangeItem r i =
      (if 0 ≤ i ∧ i < L then .ok (r.elem i)
       else if -L ≤ i ∧ i < 0 then .ok (r.elem (i + L))
       else .error (.indexError "range object index out of range")) ∧
    (0 ≤ i → sequenceGetItem r i = rangeItem r i)

theorem rangeItemSq_proven : RangeItemSq := by
  intro r L i hw hL _ _
  refine ⟨getItemSeq_proven r L i hw hL, fun h => ?_⟩
  unfold sequenceGetItem
  rw [ite_f (by omega)]

/-- **`PySequence_GetItem(r, i)` is `r[i]`** (Doc/c-api/sequence.rst:55-56: "This is the
equivalent of the Python expression `o[i]`"; Doc/c-api/typeobj.rst:2902-2905: the length is
added to a negative index, which is then passed to `sq_item`). For every range and every
`Py_ssize_t` `i`, `PySequence_GetItem(r, i)` equals `r[i]` for the int `i`
(`range_subscript` → `compute_range_item`, `computeRangeItem`). -/
def SeqGetItemSubscript : Prop :=
  ∀ (r : Range) (L i : Int), r.WF → r.Len L → ssizeMin ≤ i → i ≤ ssizeMax →
    sequenceGetItem r i = computeRangeItem r i

/-- Refuted: `PySequence_GetItem(range(10), -15)` adds the length once (-15 + 10 = -5,
abstract.c:1856) and `range_item` adds it again (compute_range_item, rangeobject.c:367-378),
returning `range(10)[5] == 5`, while `range(10)[-15]` raises `IndexError`. -/
theorem seqGetItemSubscript_refuted : ¬SeqGetItemSubscript := by
  intro h
  have hw : (range1 10).WF := makeRangeObject_wf 0 10 1 (by decide)
  have := h (range1 10) _ (-15) hw hw.len (by decide) (by decide)
  revert this
  decide

/-- The second counterexample, `range(-2**64, 2**64)` and `i = -1`: `sq_length` overflows,
so `PySequence_GetItem` raises `OverflowError` where `r[-1]` is `2**64 - 1`. -/
example : sequenceGetItem (makeRangeObject (-(2 ^ 64)) (2 ^ 64) 1) (-1) = .error ssizeOverflow ∧
    computeRangeItem (makeRangeObject (-(2 ^ 64)) (2 ^ 64) 1) (-1) = .ok (2 ^ 64 - 1) := by
  decide

/-! ## `repr(r)`: `range_repr` -/

/-- `_MAX_STR_DIGITS_ERROR_FMT_TO_STR` (Objects/longobject.c:33) under the default limit. -/
def intStrLimitMsg : String :=
  "Exceeds the limit (4300 digits) for integer string conversion; use sys.set_int_max_str_digits() to increase the limit"

/-- `%R` of an exact int: `PyObject_Repr` (Objects/unicodeobject.c:3017-3031, its failure
returned at :3023-3024) calls `long_to_decimal_string` (`tp_repr`, Objects/longobject.c:6661;
:2321-2327), which raises `ValueError` for more than `sys.get_int_max_str_digits()` digits.
Under the default limit 4300 (`_PY_LONG_DEFAULT_MAX_STR_DIGITS`,
Include/internal/pycore_long.h:29) that is exactly `|a| >= 10**4300`: the exact check at
:2207-2217 counts the digits without the sign, and the pre-check at :2125-2135 fires only from
481 30-bit digits, before the `_pylong` path at :2137-2146 (more than 1000 digits). A limit
changed by `sys.set_int_max_str_digits()` is out of scope. -/
def intRepr (a : Int) : Py String :=
  if 10 ^ 4300 ≤ a.natAbs then .error (.valueError intStrLimitMsg) else .ok (toString a)

/-- `range_repr`, rangeobject.c:699-717. `PyNumber_AsSsize_t(r->step, NULL)` (:706) on the
stored exact int is `_PyNumber_Index` (which returns it, Objects/abstract.c:1472) and
`PyLong_AsSsize_t`, whose overflow is cleared and saturated because `err` is `NULL`
(:1487-1504): `clampSsize`. Its error return (:707-710) is therefore unreachable. Step 1
prints `range(%R, %R)` (:712-713), any other step `range(%R, %R, %R)` (:714-716); `%R`
formats the arguments in order and returns the first failure. -/
def rangeRepr (r : Range) : Py String :=
  let istep := clampSsize r.step
  if istep = 1 then do
    let a ← intRepr r.start
    let b ← intRepr r.stop
    pure ("range(" ++ a ++ ", " ++ b ++ ")")
  else do
    let a ← intRepr r.start
    let b ← intRepr r.stop
    let c ← intRepr r.step
    pure ("range(" ++ a ++ ", " ++ b ++ ", " ++ c ++ ")")

/-- The constructor call `repr` shows: the parts, the step only when it is not 1. -/
def shownParts (r : Range) : List Int :=
  if r.step = 1 then [r.start, r.stop] else [r.start, r.stop, r.step]

/-- The parts joined by `", "`. -/
def commaJoin : List String → String
  | [] => ""
  | [a] => a
  | a :: rest => a ++ ", " ++ commaJoin rest

/-- **`repr(r)` is the constructor call that rebuilds `r`.** For every range (`r.WF`):
when some shown part has more than 4300 digits, `repr` raises the int/str-limit
`ValueError`; otherwise it is `range(` + the decimal parts joined by `, ` + `)`, where the
step is shown exactly when it is not 1 (a step of `2**64 + 1`, which a wrapping conversion
would read as 1, is shown), and calling `range` on the shown parts (step omitted, i.e.
defaulted to 1, when not shown) rebuilds `r` field for field. -/
def RangeReprCall : Prop :=
  ∀ r : Range, r.WF →
    rangeRepr r =
      (if (shownParts r).any (fun a => decide (10 ^ 4300 ≤ a.natAbs))
       then .error (.valueError intStrLimitMsg)
       else .ok ("range(" ++ commaJoin ((shownParts r).map toString) ++ ")")) ∧
    rangeNew r.start r.stop (if r.step = 1 then none else some r.step) = .ok r

theorem clampSsize_eq_one (x : Int) : clampSsize x = 1 ↔ x = 1 := by
  unfold clampSsize ssizeMin ssizeMax
  split
  · constructor <;> intro h <;> omega
  · split
    · constructor <;> intro h <;> omega
    · exact Iff.rfl

theorem rangeReprCall_proven : RangeReprCall := by
  intro r hw
  refine ⟨?_, ?_⟩
  · unfold rangeRepr shownParts
    by_cases h1 : r.step = 1
    · rw [ite_t ((clampSsize_eq_one _).2 h1), ite_t h1]
      simp only [List.any_cons, List.any_nil, Bool.or_false, List.map_cons, List.map_nil]
      unfold intRepr
      by_cases ha : 10 ^ 4300 ≤ r.start.natAbs
      · simp [ha, bind, Except.bind]
      · by_cases hb : 10 ^ 4300 ≤ r.stop.natAbs
        · simp [ha, hb, bind, Except.bind]
        · simp [ha, hb, bind, Except.bind, pure, Except.pure, commaJoin, String.append_assoc]
    · rw [ite_f (fun h => h1 ((clampSsize_eq_one _).1 h)), ite_f h1]
      simp only [List.any_cons, List.any_nil, Bool.or_false, List.map_cons, List.map_nil]
      unfold intRepr
      by_cases ha : 10 ^ 4300 ≤ r.start.natAbs
      · simp [ha, bind, Except.bind]
      · by_cases hb : 10 ^ 4300 ≤ r.stop.natAbs
        · simp [ha, hb, bind, Except.bind]
        · by_cases hc : 10 ^ 4300 ≤ r.step.natAbs
          · simp [ha, hb, hc, bind, Except.bind]
          · simp [ha, hb, hc, bind, Except.bind, pure, Except.pure, commaJoin, String.append_assoc]
  · obtain ⟨hs, hl⟩ := hw
    rcases r with ⟨a, b, st, l⟩
    dsimp only at hs hl ⊢
    subst hl
    unfold rangeNew
    by_cases h1 : st = 1
    · subst h1
      simp [validateStep, bind, Except.bind, pure, Except.pure, makeRangeObject]
    · simp [h1, hs, validateStep, bind, Except.bind, pure, Except.pure, makeRangeObject]

end PyLean.RangeSlice
