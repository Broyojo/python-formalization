import PyLean.RangeSlice.Objects

/-!
The `slice` and `ellipsis` objects themselves, Objects/sliceobject.c, CPython 3.15.2: building a
slice (`_PyBuildSlice_Consume2`, `PySlice_New`, `_PyBuildSlice_ConsumeRefs`), `slice(...)`
(`slice_new`), `repr(s)` (`slice_repr`), `s.__reduce__()` (`slice_reduce`), and
`type(...)(...)`, `repr(...)`, `(...).__reduce__()`.

Scope and conventions:

* A slice holds three object references. The parts range over an abstract type `α` of object
  references: two parts are the same object exactly when they are equal in `α`, so `=` on `α`
  is identity, never value equality. `noneObj : α` is `Py_None`.
* `Option α` is a `PyObject *` that may be `NULL` (`none` is `NULL`, not `None`).
* Memory errors are out of scope: `_Py_FREELIST_POP` and `PyObject_GC_New` (:124-130) only choose
  the memory the object lives in (a slice reused from the freelist is observable through `id()`
  alone, which is not a language guarantee), and their failure path (:127-128, :138-141) is a
  `MemoryError`.
* `repr` of a part (`PyObject_Repr`, Objects/object.c:759-798: the recursion guard, the
  `tp_repr` call and the str-result check) is a callback that threads a state `σ` and may
  raise, so a part's `__repr__` can re-enter anything, including `repr` of this slice.
-/

namespace PyLean.RangeSlice

open PyLean

variable {α : Type}

/-- A `PySliceObject`'s members `start`, `stop`, `step` (Include/cpython/sliceobject.h). -/
structure SliceOf (α : Type) where
  start : α
  stop : α
  step : α
  deriving Repr, DecidableEq

/-! ## Building a slice -/

/-- `_PyBuildSlice_Consume2(start, stop, step)`, sliceobject.c:121-142: take a slice from the
freelist or allocate one (:124-130), then store the three references as they are (:132-134;
`start` and `stop` are stolen, `step` gets a new reference). -/
def buildSliceConsume2 (start stop step : α) : SliceOf α :=
  { start := start, stop := stop, step := step }

/-- `PySlice_New(start, stop, step)`, sliceobject.c:145-158: a `NULL` step, start or stop is
`Py_None` (:147-155, in that order), then `_PyBuildSlice_Consume2` (:156-157). -/
def pySliceNew (noneObj : α) (start stop step : Option α) : SliceOf α :=
  let step := match step with
    | none => noneObj
    | some x => x
  let start := match start with
    | none => noneObj
    | some x => x
  let stop := match stop with
    | none => noneObj
    | some x => x
  buildSliceConsume2 start stop step

/-- `_PyBuildSlice_ConsumeRefs(start, stop)`, sliceobject.c:161-165: `start` and `stop` are
never `NULL` (the assert at :163), so unlike `PySlice_New` there is no `NULL`-to-`None` step;
it is `_PyBuildSlice_Consume2(start, stop, Py_None)` (:164), the two stolen references stored
as they are with `Py_None` as the step. Its one caller in the 3.15.2 tree is `_STORE_SLICE`
(Python/bytecodes.c:1117-1130, the call at :1118-1119; `storeSlice` below). `_BINARY_SLICE`
(:1079-1106) does not use it: it builds its key with `PySlice_New(start, stop, NULL)` (:1094),
and only for a container that is not an exact list, tuple or str (:1084-1093). -/
def buildSliceConsumeRefs (noneObj : α) (start stop : α) : SliceOf α :=
  buildSliceConsume2 start stop noneObj

/-- `_STORE_SLICE`, Python/bytecodes.c:1117-1130 (the body of `STORE_SLICE`, :1132), which
`container[start:stop] = v` compiles to; the compiler pushes `None` for an omitted bound, so
`start` and `stop` are objects. The key is `_PyBuildSlice_ConsumeRefs(start, stop)`
(:1118-1119); its `NULL` result (:1121-1122) is the allocation failure, out of scope as above;
otherwise `PyObject_SetItem(container, slice, v)` (:1125) is called once and its error is the
result (:1129). `setItem` is that call with `container` and `v` fixed: a callback that takes
the key, threads a state `σ` (any `__setitem__` may re-enter) and may raise. -/
def storeSlice {σ : Type} (noneObj : α) (setItem : SliceOf α → σ → Py Unit × σ)
    (start stop : α) (st : σ) : Py Unit × σ :=
  setItem (buildSliceConsumeRefs noneObj start stop) st

/-- `_BINARY_SLICE`, Python/bytecodes.c:1079-1106, for a container that is not an exact list,
tuple or str (the `else` at :1093-1102): `PySlice_New(start, stop, NULL)` (:1094), whose `NULL`
result (:1095-1096) is the allocation failure, out of scope; then
`PyObject_GetItem(container, slice)` (:1099), a callback as in `storeSlice`. -/
def binarySliceGeneric {σ β : Type} (noneObj : α) (getItem : SliceOf α → σ → Py β × σ)
    (start stop : α) (st : σ) : Py β × σ :=
  getItem (pySliceNew noneObj (some start) (some stop) none) st

/-! ## `slice(...)` -/

/-- `_PyArg_NoKeywords(funcname, kwargs)`: the macro (Include/internal/pycore_modsupport.h:24-25)
passes a `NULL` dict, the function (Python/getargs.c:2942-2958) passes an empty one and
rejects any other. `kw` is `NULL` (`none`) or the dict's size; the dict a call builds is always
an exact dict, so the `PyErr_BadInternalCall` branch (:2948-2951) is unreachable from Python. -/
def noKeywordsNamed (funcname : String) (kw : Option Nat) : Py Unit :=
  match kw with
  | none => .ok ()
  | some k =>
    if k = 0 then .ok ()
    else .error (.typeError (funcname ++ "() takes no keyword arguments"))

/-- `_PyArg_CheckPositional(name, nargs, min, max)` with a non-`NULL` name,
Python/getargs.c:2836-2876, which `PyArg_UnpackTuple` (:2897-2917) reaches through
`unpack_stack` (:2880-2895). -/
def checkPositional (name : String) (nargs min max : Nat) : Py Unit :=
  if nargs < min then
    .error (.typeError (name ++ " expected " ++ (if min = max then "" else "at least ") ++
      toString min ++ " argument" ++ (if min = 1 then "" else "s") ++ ", got " ++ toString nargs))
  else if nargs = 0 then .ok ()
  else if nargs > max then
    .error (.typeError (name ++ " expected " ++ (if min = max then "" else "at most ") ++
      toString max ++ " argument" ++ (if max = 1 then "" else "s") ++ ", got " ++ toString nargs))
  else .ok ()

/-- `slice_new(type, args, kw)`, sliceobject.c:320-339 (`slice.__new__`, and `slice(...)`
through `type_call`; `slice` has no vectorcall and cannot be subclassed, so `type` is always
`slice` and unused). `args` is the positional tuple, `kw` the keyword dict's size or `NULL`.
The keyword check comes first (:326-327), then the count check (:329-330); `unpack_stack`
stores the first `nargs` arguments and leaves the rest `NULL` (getargs.c:2890-2893); a missing
stop means the one argument is the stop (:334-337); then `PySlice_New` (:338). -/
def sliceNew (noneObj : α) (args : List α) (kw : Option Nat) : Py (SliceOf α) := do
  noKeywordsNamed "slice" kw
  checkPositional "slice" args.length 1 3
  let start := args[0]?
  let stop := args[1]?
  let step := args[2]?
  let (start, stop) := match stop with
    | none => (none, start)
    | some s => (start, some s)
  pure (pySliceNew noneObj start stop step)

/-! ## `repr(s)` and `s.__reduce__()` -/

/-- `slice_repr(op)`, sliceobject.c:361-366: `PyUnicode_FromFormat("slice(%R, %R, %R)", start,
stop, step)`, which walks the format left to right and, at each `%R`, calls `PyObject_Repr`
and returns `NULL` at once if it fails (Objects/unicodeobject.c:3017-3031). `reprE` is
`PyObject_Repr` on a part, threading the state `σ` that any `__repr__` may change. -/
def sliceRepr {σ : Type} (reprE : α → σ → Py String × σ) (s : SliceOf α) (st : σ) :
    Py String × σ :=
  match reprE s.start st with
  | (.error e, st) => (.error e, st)
  | (.ok a, st) =>
    match reprE s.stop st with
    | (.error e, st) => (.error e, st)
    | (.ok b, st) =>
      match reprE s.step st with
      | (.error e, st) => (.error e, st)
      | (.ok c, st) => (.ok ("slice(" ++ a ++ ", " ++ b ++ ", " ++ c ++ ")"), st)

/-- The callable `s.__reduce__()` returns: `Py_TYPE(self)`, which is always `slice` (the type
has no `Py_TPFLAGS_BASETYPE`, sliceobject.c:694). -/
inductive ReduceCallable where
  | sliceType
  deriving Repr, DecidableEq

/-- `slice_reduce(op)`, sliceobject.c:564-568: `Py_BuildValue("O(OOO)", Py_TYPE(self), start,
stop, step)`, the type and the 3-tuple of the members themselves. -/
def sliceReduce (s : SliceOf α) : Py (ReduceCallable × List α) :=
  .ok (.sliceType, [s.start, s.stop, s.step])

/-! ## `ellipsis` -/

/-- `ellipsis_new(type, args, kwargs)`, sliceobject.c:29-36: `nargs` is the size of the
positional tuple, `kw` the keyword dict's size or `NULL`. Any positional argument, or a
non-`NULL`, non-empty keyword dict, is the `TypeError` (:31-33); otherwise the result is
`Py_Ellipsis` (:35), the one object of the type, so the result type is `Unit`. -/
def ellipsisNew (nargs : Nat) (kw : Option Nat) : Py Unit :=
  let kwNonEmpty : Bool := match kw with
    | none => false
    | some k => k != 0
  if nargs ≠ 0 ∨ kwNonEmpty = true then
    .error (.typeError "EllipsisType takes no arguments")
  else .ok ()

/-- `ellipsis_repr(op)`, sliceobject.c:49-52: the constant `PyUnicode_FromString("Ellipsis")`
with no branch (its only failure is a `MemoryError`). Kept for the difftest only; the row is a
`trivial:` exclusion, not coverage. -/
def ellipsisRepr (_ : Unit) : Py String := .ok "Ellipsis"

/-- `ellipsis_reduce(op)`, sliceobject.c:55-58: the same branch-free constant
`PyUnicode_FromString("Ellipsis")`, a string, which pickle reads as the name of the global to
save (Doc/library/pickle.rst, `object.__reduce__`). Kept for the difftest only; the row is a
`trivial:` exclusion, not coverage. -/
def ellipsisReduce (_ : Unit) : Py String := .ok "Ellipsis"

end PyLean.RangeSlice
