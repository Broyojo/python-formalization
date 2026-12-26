import PyLean.RangeSlice.SliceObj

/-!
Slice indices at the object level, CPython 3.15.2: the parts of a slice are arbitrary objects
(`Option Obj`, `none` being `None`), converted through a fallible `__index__`.

* `slice.indices(len)`: `slice_indices` and `_PySlice_GetLongIndices` (Objects/sliceobject.c)
  convert each part with `evaluate_slice_index` (`PyNumber_Index`, unbounded ints).
* `PySlice_GetIndicesEx` (= `PySlice_Unpack` + `PySlice_AdjustIndices`, used by list, tuple,
  str, bytes, bytearray, array, memoryview ... slicing) converts each part with
  `_PyEval_SliceIndex` (Python/ceval.c), which clamps to `Py_ssize_t` (`PyNumber_AsSsize_t(v,
  NULL)`).

The int-level models `getLongIndices`, `sliceUnpack` and `adjustIndices` (RangeSlice/Model.lean)
are reused: the object-level functions here convert the parts in the source's order and hand the
ints to them (`getLongIndicesObj_eq`, `sliceUnpackObj_eq`).
-/

namespace PyLean.RangeSlice

open PyLean

/-- The message of `evaluate_slice_index`, sliceobject.c:385-387. -/
def sliceIdxErrLong : PyExc :=
  .typeError "slice indices must be integers or None or have an __index__ method"

/-- The message of `_PyEval_SliceIndexNotNone`, Python/ceval.c:2972-2974. -/
def sliceIdxErrShort : PyExc :=
  .typeError "slice indices must be integers or have an __index__ method"

def stepZeroErr : PyExc := .valueError "slice step cannot be zero"

/-- `evaluate_slice_index(v)`, sliceobject.c:379-390: `PyNumber_Index(v)` when the type has
`nb_index` (:381-383), else the `TypeError` (:384-388). -/
def evaluateSliceIndex (o : Obj) : Py Int :=
  if o.hasIndex then numberIndex o
  else .error sliceIdxErrLong

/-- `_PyLong_IsCompact(v)` (Include/cpython/longintrepr.h:122-125): at most one 30-bit digit. -/
def isCompact (v : Int) : Bool := decide (-(2 ^ 30) < v ∧ v < 2 ^ 30)

/-- `PyNumber_AsSsize_t(o, NULL)`, Objects/abstract.c:1468-1515: `_PyNumber_Index(o)` (:1472;
the same outcome as `numberIndex`, whose final copy to an exact int, :1460-1461, keeps the
value), then `PyLong_AsSsize_t`; its `OverflowError` is cleared and replaced by
`PY_SSIZE_T_MIN`/`PY_SSIZE_T_MAX` by sign (:1487-1504). -/
def numberAsSsizeClamp (o : Obj) : Py Int :=
  match numberIndex o with
  | .error e => .error e
  | .ok v => .ok (clampSsize v)

/-- The `_PyIndex_Check` part of `_PyEval_SliceIndexNotNone`, Python/ceval.c:2966-2978. -/
def sliceIndexIdx (o : Obj) : Py Int :=
  if o.hasIndex then numberAsSsizeClamp o
  else .error sliceIdxErrShort

/-- `_PyEval_SliceIndexNotNone(v, pi)`, Python/ceval.c:2957-2979: a compact exact int is taken
as is (:2962-2965), anything else goes through `sliceIndexIdx`. `_PyEval_SliceIndex`
(:2948-2955), which `PySlice_Unpack` calls on a part it has already found not to be `None`, is
this function for every non-`None` part. -/
def sliceIndexNotNone (o : Obj) : Py Int :=
  match o with
  | .int v => if isCompact v then .ok v else sliceIndexIdx o
  | o => sliceIndexIdx o

/-- `PySlice_Unpack(r, &start, &stop, &step)`, sliceobject.c:219-262, at the object level: the
step first (:228-245: `None` is 1; zero is the `ValueError`; `PY_SSIZE_T_MIN` becomes
`-PY_SSIZE_T_MAX`), then start (:247-252) and stop (:254-259), whose `None` defaults depend on
the step's sign. -/
def sliceUnpackObj (s : SliceOf (Option Obj)) : Py (Int × Int × Int) := do
  let step ← match s.step with
    | none => pure 1
    | some o => do
      let st ← sliceIndexNotNone o
      if st = 0 then throw stepZeroErr
      pure (if st < -ssizeMax then -ssizeMax else st)
  let start ← match s.start with
    | none => pure (if step < 0 then ssizeMax else 0)
    | some o => sliceIndexNotNone o
  let stop ← match s.stop with
    | none => pure (if step < 0 then ssizeMin else ssizeMax)
    | some o => sliceIndexNotNone o
  pure (start, stop, step)

/-- `PySlice_GetIndicesEx(r, length, &start, &stop, &step, &slicelength)`,
sliceobject.c:309-317: `PySlice_Unpack` (-1 and its exception on failure, :313-314), then
`PySlice_AdjustIndices` (:315). The result is `(start, stop, step, slicelength)`. -/
def sliceGetIndicesEx (s : SliceOf (Option Obj)) (length : Int) : Py (Int × Int × Int × Int) :=
  match sliceUnpackObj s with
  | .error e => .error e
  | .ok (start, stop, step) =>
    let (start, stop, n) := adjustIndices length start stop step
    .ok (start, stop, step, n)

/-- `_PySlice_GetLongIndices(self, length, ...)`, sliceobject.c:397-523, at the object level:
the step is converted and checked for zero first (:405-425), the bounds follow from its sign
(:427-440), then start (:442-473) and stop (:475-506) are converted with `evaluate_slice_index`
and clipped by the block `clipLong` mirrors (:451-472 and :484-505). -/
def getLongIndicesObj (s : SliceOf (Option Obj)) (length : Int) : Py (Int × Int × Int) := do
  let (step, neg) ← match s.step with
    | none => pure ((1 : Int), false)
    | some o => do
      let st ← evaluateSliceIndex o
      if st = 0 then throw stepZeroErr
      pure (st, decide (st < 0))
  let (lower, upper) := if neg then ((-1 : Int), length + -1) else (0, length)
  let start ← match s.start with
    | none => pure (if neg then upper else lower)
    | some o => do
      let x ← evaluateSliceIndex o
      pure (clipLong (some x) 0 lower upper length)
  let stop ← match s.stop with
    | none => pure (if neg then lower else upper)
    | some o => do
      let x ← evaluateSliceIndex o
      pure (clipLong (some x) 0 lower upper length)
  pure (start, stop, step)

/-- `slice.indices(len)`: `slice_indices`, sliceobject.c:528-553: `PyNumber_Index(len)` (:536),
the negative-length `ValueError` (:540-545), then `_PySlice_GetLongIndices` (:547). -/
def sliceIndicesObj (s : SliceOf (Option Obj)) (len : Obj) : Py (Int × Int × Int) := do
  let length ← numberIndex len
  if length < 0 then throw (.valueError "length should not be negative")
  getLongIndicesObj s length

/-- `_PySlice_FromIndices(istart, istop)`, sliceobject.c:168-184: two exact ints from
`PyLong_FromSsize_t` (:171-178; their failure is a `MemoryError`, out of scope) and
`PySlice_New(start, end, NULL)` (:180). `PySequence_GetSlice`, `PySequence_SetSlice` and
`PySequence_DelSlice` build their key with it (Objects/abstract.c:1879, :1968, :1991). -/
def sliceFromIndices (istart istop : Int) : SliceOf (Option Obj) :=
  pySliceNew none (some (some (.int istart))) (some (some (.int istop))) none

end PyLean.RangeSlice
