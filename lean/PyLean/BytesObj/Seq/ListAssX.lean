import PyLean.BytesObj.Seq.ListModel

/-!
`_PyList_BinarySlice` and `list_ass_subscript` (Objects/listobject.c, CPython 3.15.2, default build)
with slice bounds that are arbitrary objects: `None`, an `int`, an object whose `__index__` is user
code that sees the list, may change it and may raise, or an object without `__index__`.

`ListModel.listBinarySlice` and `ListModel.listAssSubscriptAny` take slices with int/None parts only;
the functions here run each bound's conversion in the C order on the list as the previous one left
it, and read the list's size only afterwards, as the C does.
-/

namespace PyLean.BytesObj.Seq

open PyLean
open PyLean.RangeSlice (Slice adjustIndices)

variable {α : Type}

/-! ## `_PyList_BinarySlice` -/

/-- `_PyEval_SliceIndex(v, pi)`, Python/ceval.c:2948-2955: `None` leaves `*pi` (here `dflt`) as it
is; anything else goes through `_PyEval_SliceIndexNotNone` (:2957-2979, `sliceIndexArg`): an exact
compact int is its value, an index object is converted by `PyNumber_AsSsize_t(v, NULL)`, which
saturates and may run `__index__`, and anything else is the `TypeError`. -/
def evalSliceIndexL (a : Option (IdxArg α)) (dflt : Int) (o : LObj α) : Py Int × LObj α :=
  match a with
  | none => (.ok dflt, o)
  | some a => sliceIndexArg a o

/-- `l[start:stop]` on an exact list under `BINARY_SLICE` (Python/bytecodes.c:1084-1085),
`_PyList_BinarySlice(container, start, stop)`, listobject.c:740-762: `istart = 0`,
`istop = PY_SSIZE_T_MAX` (:744-745); `start` is converted first (:749-751), then `stop`
(:752-754), each returning `NULL` on failure; only then is `Py_SIZE(container)` read (:757),
`PySlice_AdjustIndices(len, &istart, &istop, 1)` applied (:758, Objects/sliceobject.c:264-304)
and `list_slice_lock_held` called (:759). The result, and the list afterwards. -/
def listBinarySliceObj (o : LObj α) (start stop : Option (IdxArg α)) : Py (LObj α) × LObj α :=
  match evalSliceIndexL start 0 o with
  | (.error e, o1) => (.error e, o1)
  | (.ok istart, o1) =>
    match evalSliceIndexL stop ssizeMax o1 with
    | (.error e, o2) => (.error e, o2)
    | (.ok istop, o2) =>
      let len : Int := o2.items.length
      let (istart, istop, _) := adjustIndices len istart istop 1
      (.ok (listSliceLH o2.items istart istop), o2)

/-! ## `list_ass_subscript` with slice objects -/

/-- A slice object `slice(start, stop, step)` whose parts are `None` (`none`) or objects. -/
structure SliceX (α : Type) where
  start : Option (IdxArg α)
  stop : Option (IdxArg α)
  step : Option (IdxArg α)

/-- The key of `l[item] = v` / `del l[item]`, as `list_ass_subscript_lock_held` tests it: an index
(`_PyIndex_Check`, :3758) or a slice (`PySlice_Check`, :3766) with object parts, or anything else. -/
inductive SubItemX (α : Type) where
  | int (n : Int) (tpName : String := "int")
  | index (tpName : String) (f : LObj α → Py Int × LObj α)
  | slice (s : SliceX α)
  | other (tpName : String)

/-- The step of `PySlice_Unpack`, Objects/sliceobject.c:228-245: `None` is 1; otherwise
`_PyEval_SliceIndex`, then zero is `ValueError("slice step cannot be zero")`, and a value below
`-PY_SSIZE_T_MAX` is replaced by it. -/
def unpackStepX (a : Option (IdxArg α)) (o : LObj α) : Py Int × LObj α :=
  match a with
  | none => (.ok 1, o)
  | some a =>
    match sliceIndexArg a o with
    | (.error e, o') => (.error e, o')
    | (.ok st, o') =>
      if st = 0 then (.error (.valueError "slice step cannot be zero"), o')
      else (.ok (if st < -ssizeMax then -ssizeMax else st), o')

/-- `PySlice_Unpack(item, &start, &stop, &step)`, Objects/sliceobject.c:218-262: the step first
(`unpackStepX`, :228-245), then the start (:247-252; `None` is `PY_SSIZE_T_MAX` for a negative step,
else 0), then the stop (:254-259; `None` is `PY_SSIZE_T_MIN` for a negative step, else
`PY_SSIZE_T_MAX`), each a `_PyEval_SliceIndex` that may run `__index__` on the list as the previous
conversion left it; the first failure is the result. -/
def sliceUnpackX (s : SliceX α) (o : LObj α) : Py (Int × Int × Int) × LObj α :=
  match unpackStepX s.step o with
  | (.error e, o1) => (.error e, o1)
  | (.ok step, o1) =>
    match evalSliceIndexL s.start (if step < 0 then ssizeMax else 0) o1 with
    | (.error e, o2) => (.error e, o2)
    | (.ok start, o2) =>
      match evalSliceIndexL s.stop (if step < 0 then ssizeMin else ssizeMax) o2 with
      | (.error e, o3) => (.error e, o3)
      | (.ok stop, o3) => (.ok (start, stop, step), o3)

/-- The sequence an assignment takes its items from, listobject.c:3846-3856: the list itself is
copied (`list_slice_lock_held(value, 0, Py_SIZE(value))`, :3846-3849, of the list as it is now);
otherwise `PySequence_Fast(value, "must assign iterable to extended slice")`, which takes an exact
list or tuple as it is, iterates any other iterable (user code), and refuses a non-iterable. -/
def seqFastX (view : SeqView α) (o : LObj α) : Py (List α) × LObj α :=
  match view with
  | .selfCopy => (.ok o.items, o)
  | .seq items => (.ok items, o)
  | .iter f => f o
  | .notIterable => (.error (.typeError "must assign iterable to extended slice"), o)

/-- The slice arm of `list_ass_subscript_lock_held` after `PySlice_Unpack` (listobject.c:3773-3908),
on the list `o` the unpacking left:

* deletion (:3773-3837): `adjust_slice_indexes` (:3780-3781) reads the size; step 1 is
  `list_ass_slice_lock_held(self, start, stop, NULL)` (:3783-3784); an empty slice does nothing
  (:3786-3787); otherwise the compaction (`delExtendedL`, :3789-3836);
* assignment (:3838-3908): the sequence first (:3846-3856, `seqFastX`), then `adjust_slice_indexes`
  on the size the list has after it (:3858-3859); step 1 is `list_ass_slice_lock_held` (:3861-3865);
  a length mismatch is the `ValueError` (:3867-3876); an empty slice does nothing (:3878-3881);
  otherwise the store loop (:3893-3898). The `PyMem_Malloc` of the `garbage` array (:3795-3800,
  :3883-3889) fails only when the allocator does, which is out of scope: the model's `MemoryError`s
  are the size limits of `list_resize`. -/
def assSliceArmX (o : LObj α) (start stop step : Int) (value : Option (α × SeqView α)) : LRes α :=
  match value with
  | none =>
    let (start, stop, len) := adjustSliceIndexes o.items.length start stop step
    if step = 1 then liftRes o (listAssSlice o start stop none)
    else if len ≤ 0 then (o, none)
    else liftRes o (delExtendedL o start stop step len)
  | some (_, view) =>
    match seqFastX view o with
    | (.error e, o') => (o', some e)
    | (.ok seq, o') =>
      let (start, stop, len) := adjustSliceIndexes o'.items.length start stop step
      if step = 1 then liftRes o' (listAssSlice o' start stop (some seq))
      else if (seq.length : Int) ≠ len then
        (o', some (.valueError
          s!"attempt to assign sequence of size {seq.length} to extended slice of size {len}"))
      else if len = 0 then (o', none)
      else ({ o' with items := storeLoopL o'.items step seq start }, none)

/-- `list_ass_subscript_lock_held(_self, item, value)`, listobject.c:3752-3916, for every key: the
index arm (:3758-3765, `listAssSubscriptAny.idxArm`: `__index__` first, then the size); the slice arm
(:3766-3909): `PySlice_Unpack` (:3769-3771, `sliceUnpackX`), whose failure is the result, then
`assSliceArmX`; anything else is the `TypeError` (:3910-3914). -/
def listAssSubscriptLHX (self : LObj α) (item : SubItemX α) (value : Option (α × SeqView α)) : LRes α :=
  match item with
  | .int n tp => listAssSubscriptAny.idxArm value tp (.ok n) self
  | .index tp f => listAssSubscriptAny.idxArm value tp (f self).1 (f self).2
  | .slice s =>
    match sliceUnpackX s self with
    | (.error e, o) => (o, some e)
    | (.ok (start, stop, step), o) => assSliceArmX o start stop step value
  | .other tp => (self, some (listIndicesError tp))

/-- `list_ass_subscript(self, item, value)`, listobject.c:3918-3934, the `mp_ass_subscript` of
`list`: in the default build `Py_BEGIN_CRITICAL_SECTION(self)` is a no-op under the GIL and the body
is `list_ass_subscript_lock_held` (:3930-3933). The `Py_GIL_DISABLED` branch (:3922-3929), which
locks `value` too when it is an exact list, is `platform:` scope: it changes only which locks are
held. -/
def listAssSubscriptW (self : LObj α) (item : SubItemX α) (value : Option (α × SeqView α)) : LRes α :=
  listAssSubscriptLHX self item value

/-- A slice with int/None parts as a slice object. -/
def SliceX.ofSlice (s : Slice) : SliceX α :=
  ⟨s.start.map (fun n => .int n), s.stop.map (fun n => .int n), s.step.map (fun n => .int n)⟩

end PyLean.BytesObj.Seq
