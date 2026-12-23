import PyLean.TypeObj.AbstractCApi
import PyLean.TypeObj.Buffer
import PyLean.TextLibs.StructModel

/-!
The `Py_buffer` C API of `Objects/abstract.c` (CPython 3.15.2) over a `Py_buffer` record, and
the slice entry points of the sequence protocol: `PyBuffer_FillInfo`, `PyObject_GetBuffer` with
every flag, `PyObject_AsWriteBuffer`, `PyBuffer_Release`, `_PyBuffer_ReleaseInInterpreter` (and
`AndRawFree`), `PyBuffer_GetPointer` with suboffsets, `PyBuffer_FromContiguous`,
`PyBuffer_SizeFromFormat`, `PySequence_GetSlice`, `PySequence_SetSlice`, `PySequence_DelSlice`.

## Conventions

* A `Py_buffer` is `View`, every field of `Include/pybuffer.h:20-33`. `obj` is the object's
  identity (an id, compared as a number, never by value), `none` for `NULL`. A `Py_ssize_t *`
  field is `Ptr`: `NULL`, a pointer at the view's own `len` or `itemsize` field (what
  `PyBuffer_FillInfo` stores), or an array.
* The type of an object enters through its slots, as a fallible function of the flags (or slice)
  and of an abstract interpreter state `σ`: `SPy σ α` returns the state after the call whether
  it raised or not, so a `__buffer__` that logs and then raises is one value. The state is what
  the slot functions touch (an export counter, a call log); these functions never inspect it.
* Memory is `Mem`, a byte at each address. `PyBuffer_GetPointer` reads a `char *` through a
  pointer reader `Int → Int`; `PyBuffer_FromContiguous` passes the little-endian 8-byte word of
  the current memory (`readPtr`), so a copy that overwrites a suboffset table is seen by the next
  `PyBuffer_GetPointer`.
* A failed allocation (`PyMem_Malloc`, the slice and int objects of `_PySlice_FromIndices`) is
  the `oom` argument, which raises `MemoryError`.
* Undefined behaviour is a precondition, never an outcome: reading `strides`, `shape`,
  `suboffsets` or `indices` past `ndim`, a negative `len`, an `itemsize` of 0 in the element
  loop, and a `NULL` view in `PyBuffer_Release`. The theorems state these as hypotheses, as the
  documented invariants that exclude them. `PyBuffer_FromContiguous` reads a `NULL` `strides` on
  documented inputs (`'F'` on a `PyBUF_ND` view), and its `PyBuffer_IsContiguous` reads a `NULL`
  `shape` on inputs the documented invariants admit (`'F'`, `shape` and `strides` `NULL`, `ndim
  >= 2`), so `fromContiguousC` makes every read through `NULL` an outcome (`CRes.ub`) at the
  point C makes it, and the theorems state that outcome.
-/

namespace PyLean.TypeObj.BufC

open PyLean

/-! ## Flags and errors -/

/-- `PyBUF_SIMPLE`, `Include/pybuffer.h:108`. -/
def bufSIMPLE : Int := 0
/-- `PyBUF_WRITABLE`, `Include/pybuffer.h:109`. -/
def bufWRITABLE : Nat := 0x0001
/-- `PyBUF_FORMAT`, `Include/pybuffer.h:116`. -/
def bufFORMAT : Nat := 0x0004
/-- `PyBUF_ND`, `Include/pybuffer.h:117`. -/
def bufND : Nat := 0x0008
/-- `PyBUF_STRIDES = 0x0010 | PyBUF_ND`, `Include/pybuffer.h:118`. -/
def bufSTRIDES : Nat := 0x0018
/-- `PyBUF_READ`, `Include/pybuffer.h:137`. -/
def bufREAD : Int := 0x100
/-- `PyBUF_WRITE`, `Include/pybuffer.h:138`. -/
def bufWRITE : Int := 0x200

/-- `(flags & m) == m` on a C `int` `flags`: its bits are `flags` modulo `2^32`. -/
def hasFlags (flags : Int) (m : Nat) : Bool := ((flags % 2 ^ 32).toNat &&& m) == m

/-- `PyErr_BadInternalCall()` at `Objects/abstract.c:<line>`: `_PyErr_BadInternalCall(__FILE__,
__LINE__)`, `Python/errors.c:1196-1202`, the `SystemError` `"%s:%d: bad argument to internal
function"`. -/
def badInternalCall (line : Nat) : PyExc :=
  .named "SystemError" s!"Objects/abstract.c:{line}: bad argument to internal function"

def bufferError (m : String) : PyExc := .named "BufferError" m

/-- `null_error()`, `Objects/abstract.c:31-39`: the pending exception, or the `SystemError`
`null argument to internal routine`. -/
def nullErrorP (pending : Option PyExc) : PyExc :=
  match pending with
  | some e => e
  | none => .named "SystemError" "null argument to internal routine"

/-! ## The `Py_buffer` record -/

/-- A `Py_ssize_t *` field of a `Py_buffer`. -/
inductive Ptr where
  | null
  /-- `&view->len`. -/
  | lenField
  /-- `&view->itemsize`. -/
  | itemsizeField
  | arr (xs : List Int)
  deriving DecidableEq, Repr, Inhabited

/-- `Py_buffer`, `Include/pybuffer.h:20-33`. `format` is the bytes before the NUL. -/
structure View where
  buf : Int := 0
  obj : Option Nat := none
  len : Int := 0
  itemsize : Int := 0
  readonly : Int := 0
  ndim : Int := 0
  format : Option (List Nat) := none
  shape : Ptr := .null
  strides : Ptr := .null
  suboffsets : Ptr := .null
  internal : Option Int := none
  deriving DecidableEq, Repr, Inhabited

/-- What a `Py_ssize_t *` field points at, `none` for `NULL`. -/
def View.read (v : View) : Ptr → Option (List Int)
  | .null => none
  | .lenField => some [v.len]
  | .itemsizeField => some [v.itemsize]
  | .arr xs => some xs

/-- A computation of the slot functions: the result and the state after it, raised or not. -/
abbrev SPy (σ α : Type) := σ → Py α × σ

/-! ## `PyBuffer_FillInfo`, `Objects/abstract.c:774-814` -/

/-- `PyBuffer_FillInfo(view, obj, buf, len, readonly, flags)`, `Objects/abstract.c:774-814`.
`view` is `none` for `NULL`; its old contents are not read. On an error the view is not
written. -/
def fillInfo (view : Option View) (obj : Option Nat) (buf len readonly flags : Int) : Py View :=
  match view with
  | none => .error (bufferError "PyBuffer_FillInfo: view==NULL argument is obsolete")
  | some _ =>
    let checks : Py Unit :=
      if flags != bufSIMPLE then  -- fast path
        if flags == bufREAD || flags == bufWRITE then .error (badInternalCall 785)
        else if hasFlags flags bufWRITABLE && readonly == 1 then
          .error (bufferError "Object is not writable.")
        else .ok ()
      else .ok ()
    match checks with
    | .error e => .error e
    | .ok () =>
      .ok { obj := obj, buf := buf, len := len, readonly := readonly, itemsize := 1,
            format := if hasFlags flags bufFORMAT then some [66] else none,
            ndim := 1,
            shape := if hasFlags flags bufND then .lenField else .null,
            strides := if hasFlags flags bufSTRIDES then .itemsizeField else .null,
            suboffsets := .null, internal := none }

/-! ## `PyObject_GetBuffer`, `Objects/abstract.c:439-458` -/

/-- A type's buffer slots: `tp_name`, `bf_getbuffer` (a fallible function of the flags; `none`
when `tp_as_buffer` or the slot is `NULL`). -/
structure BufSlots (σ : Type) where
  tpName : String
  getbuffer : Option (Int → SPy σ View)

/-- `PyObject_GetBuffer(obj, view, flags)`, `Objects/abstract.c:439-458`: `PyBUF_READ` and
`PyBUF_WRITE` are not request flags (`PyErr_BadInternalCall`); a type without `bf_getbuffer` is
the `TypeError` with `tp_name` cut at 100 bytes; otherwise the slot's answer. -/
def getBuffer {σ : Type} (t : BufSlots σ) (flags : Int) : SPy σ View := fun s =>
  if flags != bufSIMPLE then  -- fast path
    if flags == bufREAD || flags == bufWRITE then (.error (badInternalCall 443), s)
    else dispatch s
  else dispatch s
where
  dispatch (s : σ) : Py View × σ :=
    match t.getbuffer with
    | none =>
      (.error (.typeError s!"a bytes-like object is required, not '{trunc 100 t.tpName}'"), s)
    | some f => f flags s

/-- `bytes_buffer_getbuffer`, `Objects/bytesobject.c:1793-1798`: `PyBuffer_FillInfo(view, self,
self->ob_sval, Py_SIZE(self), 1, flags)`. Support for the composite properties; credits no
`bytesobject.c` row. -/
def bytesGetbuffer {σ : Type} (id data size : Int) : Int → SPy σ View := fun flags s =>
  (fillInfo (some default) (some id.toNat) data size 1 flags, s)

/-- `bytearray_getbuffer_lock_held`, `Objects/bytearrayobject.c:70-86`, with `ob_exports` as the
state: `PyBuffer_FillInfo(view, obj, ptr, Py_SIZE(obj), 0, flags)`, then one more export.
Support only; credits no `bytearrayobject.c` row. -/
def bytearrayGetbuffer (id data size : Int) : Int → SPy Int View := fun flags exports =>
  match fillInfo (some default) (some id.toNat) data size 0 flags with
  | .error e => (.error e, exports)
  | .ok v => (.ok v, exports + 1)

/-- `bytearray_releasebuffer`, `Objects/bytearrayobject.c:99-106`: one export less. -/
def bytearrayReleasebuffer : View → Int → Int := fun _ exports => exports - 1

/-! ## `PyBuffer_Release`, `Objects/abstract.c:817-829` -/

/-- `PyBuffer_Release(view)`, `Objects/abstract.c:817-829`. `relOf o` is the
`bf_releasebuffer` of `Py_TYPE(o)` (`none` when `tp_as_buffer` or the slot is `NULL`); it returns
`void`, so it cannot fail, and it receives the view with `obj` still set. Then `view->obj` is
cleared. The `Py_DECREF(obj)` that follows can finalize `obj`, which is outside the model (no
finalization, as for `tp_dealloc`). -/
def bufferRelease {σ : Type} (relOf : Nat → Option (View → σ → σ)) (v : View) (s : σ) :
    View × σ :=
  match v.obj with
  | none => (v, s)
  | some o =>
    let s' := match relOf o with
      | some rel => rel v s
      | none => s
    ({ v with obj := none }, s')

/-- `_buffer_release_call(arg)`, `Objects/abstract.c:832-836`: `PyBuffer_Release` and `0`. -/
def bufferReleaseCall {σ : Type} (relOf : Nat → Option (View → σ → σ)) (v : View) (s : σ) :
    Int × View × σ :=
  let (v', s') := bufferRelease relOf v s
  (0, v', s')

/-- What `_Py_CallInInterpreter` did with a release. -/
inductive XRelease (σ : Type) where
  /-- Run now, in the calling interpreter: the released view and the state, and whether the view
  was then `PyMem_RawFree`d. -/
  | ran (v : View) (s : σ) (freed : Bool)
  /-- Handed to `_PyEval_AddPendingCall(interp, ...)` for interpreter `interp`, with
  `_Py_PENDING_RAWFREE` or not. `dropped` is a full pending-call queue: the call is lost and the
  view is never released (the result of `_PyEval_AddPendingCall` is ignored). When the target
  runs a queued call, it is `bufferReleaseCall`. -/
  | queued (interp : Nat) (rawFree : Bool) (dropped : Bool)

/-- `_PyBuffer_ReleaseInInterpreter(interp, view)`, `Objects/abstract.c:839-843`, through
`_Py_CallInInterpreter`, `Python/crossinterp.c:261-270`: the current interpreter runs
`_buffer_release_call` at once and returns its result; another gets a pending call and the
result is `0`. `cur` is `PyInterpreterState_Get()`. -/
def releaseInInterpreter {σ : Type} (cur interp : Nat) (queueFull : Bool)
    (relOf : Nat → Option (View → σ → σ)) (v : View) (s : σ) : Int × XRelease σ :=
  if interp == cur then
    let (r, v', s') := bufferReleaseCall relOf v s
    (r, .ran v' s' false)
  else (0, .queued interp false queueFull)

/-- `_PyBuffer_ReleaseInInterpreterAndRawFree(interp, view)`, `Objects/abstract.c:846-850`,
through `_Py_CallInInterpreterAndRawFree`, `Python/crossinterp.c:273-284`: as
`releaseInInterpreter`, and the view is `PyMem_RawFree`d after the call (or by the pending-call
machinery, `_Py_PENDING_RAWFREE`). -/
def releaseInInterpreterAndRawFree {σ : Type} (cur interp : Nat) (queueFull : Bool)
    (relOf : Nat → Option (View → σ → σ)) (v : View) (s : σ) : Int × XRelease σ :=
  if interp == cur then
    let (r, v', s') := bufferReleaseCall relOf v s
    (r, .ran v' s' true)
  else (0, .queued interp true queueFull)

/-! ## `PyObject_AsWriteBuffer`, `Objects/abstract.c:410-434` -/

/-- `PyObject_AsWriteBuffer(obj, &buffer, &buffer_len)`, `Objects/abstract.c:410-434`. `t` is
`none` for a `NULL` object; `outs` says both out-pointers are non-`NULL`. Any failure of
`bf_getbuffer(obj, &view, PyBUF_WRITABLE)` is replaced by the `TypeError`. On success the result
is `(view.buf, view.len)`, read before the view is released. -/
def asWriteBuffer {σ : Type} (pending : Option PyExc) (t : Option (BufSlots σ)) (outs : Bool)
    (relOf : Nat → Option (View → σ → σ)) : SPy σ (Int × Int) := fun s =>
  match t with
  | none => (.error (nullErrorP pending), s)
  | some t =>
    if !outs then (.error (nullErrorP pending), s) else
    let fail : PyExc := .typeError "expected a writable bytes-like object"
    match t.getbuffer with
    | none => (.error fail, s)
    | some f =>
      match f (bufWRITABLE : Int) s with
      | (.error _, s1) => (.error fail, s1)
      | (.ok view, s1) =>
        let out := (view.buf, view.len)
        let (_, s2) := bufferRelease relOf view s1
        (.ok out, s2)

/-! ## `PyBuffer_GetPointer`, `Objects/abstract.c:544-556` -/

/-- The loop of `PyBuffer_GetPointer`: per dimension, `pointer += strides[i]*indices[i]`, then,
when `suboffsets` is not `NULL` and `suboffsets[i] >= 0`, `pointer = *((char**)pointer) +
suboffsets[i]`. `mem` reads the `char *` stored at an address. -/
def getPointerGo (mem : Int → Int) : List Int → Option (List Int) → List Int → Int → Int
  | s :: ss, subs, i :: is, p =>
    let p := p + s * i
    match subs with
    | some (so :: sos) => getPointerGo mem ss (some sos) is (if so ≥ 0 then mem p + so else p)
    | some [] => getPointerGo mem ss (some []) is p
    | none => getPointerGo mem ss none is p
  | _, _, _, p => p

/-- `PyBuffer_GetPointer(view, indices)`, `Objects/abstract.c:544-556`, over `view->ndim`
dimensions from `view->buf`. -/
def getPointerC (mem : Int → Int) (v : View) (indices : List Int) : Int :=
  getPointerGo mem (((v.read v.strides).getD []).take v.ndim.toNat)
    ((v.read v.suboffsets).map (·.take v.ndim.toNat)) indices v.buf

/-! ## `PyBuffer_FromContiguous`, `Objects/abstract.c:627-677` -/

/-- Memory: the byte at each address. -/
abbrev Mem := Int → Nat

/-- `*((char**)p)` on x86-64: the little-endian 8-byte word at `p`. -/
def readPtr (m : Mem) (p : Int) : Int :=
  ((List.range 8).map fun (k : Nat) => (m (p + (k : Int)) : Int) * 256 ^ k).sum

/-- `memcpy(dst, src, src.length)`. -/
def memcpy (m : Mem) (dst : Int) (src : List Nat) : Mem := fun a =>
  if dst ≤ a ∧ a < dst + src.length then src.getD (a - dst).toNat 0 else m a

/-- The fields of a view that `PyBuffer_IsContiguous` reads (`Buffer.lean`). -/
def View.toBufView (v : View) : BufView :=
  { len := v.len, itemsize := v.itemsize, ndim := v.ndim.toNat,
    shape := ((v.read v.shape).getD []).take v.ndim.toNat,
    strides := (v.read v.strides).map (·.take v.ndim.toNat),
    hasSuboffsets := v.suboffsets != .null }

/-- The element loop of `PyBuffer_FromContiguous`, `Objects/abstract.c:667-673`: `ptr =
PyBuffer_GetPointer(view, indices)` on the current memory, `memcpy(ptr, src, itemsize)`, `src +=
itemsize`, then `addone(ndim, indices, shape)`. -/
def fromContLoop (v : View) (src : List Nat) (addone : List Int → List Int → List Int) :
    Nat → List Int → Nat → Mem → Mem
  | 0, _, _, m => m
  | n + 1, idx, off, m =>
    let ptr := getPointerC (readPtr m) v idx
    let m := memcpy m ptr ((src.drop off).take v.itemsize.toNat)
    fromContLoop v src addone n
      (addone idx (((v.read v.shape).getD []).take v.ndim.toNat)) (off + v.itemsize.toNat) m

/-- `PyBuffer_FromContiguous(view, buf, len, order)`, `Objects/abstract.c:627-677`: `len` is cut
to `view->len`; a view contiguous in `order` is one `memcpy`; otherwise the index array
(`PyMem_Malloc`, `MemoryError` on `oom`) walks the elements in Fortran order for `'F'` and in C
order for anything else, copying `len / itemsize` items. `src` is the source buffer. -/
def fromContiguous (oom : Bool) (v : View) (src : List Nat) (len : Int) (order : Char)
    (m : Mem) : Py Mem :=
  let len := if len > v.len then v.len else len
  if isContiguous v.toBufView order then
    .ok (memcpy m v.buf (src.take len.toNat))
  else if oom then .error (.named "MemoryError" "")
  else
    let addone := if order == 'F' then addOneF else addOneC
    let elements := len.tdiv v.itemsize
    .ok (fromContLoop v src addone elements.toNat (List.replicate v.ndim.toNat 0) 0 m)

/-- What a call of a C function does: return a result, or stop at undefined behaviour (named by
what it reads: a division by zero, a field read through `NULL`). -/
inductive CRes (α : Type) where
  | ret (r : α)
  | ub (what : String)
  deriving DecidableEq, Repr

/-- The reads through `NULL` of `_IsCContiguous(view)`, `Objects/abstract.c:501-525`, at the
point C makes them: `len == 0` returns at `:509` and `strides == NULL` at `:510` before any
read; otherwise the loop from `i = ndim - 1` reads `view->shape[i]` first (`:517-518`; the
asserts of `:513-514` are compiled out), through `NULL` when `shape` is `NULL` and `ndim > 0`.
`strides[i]` is read only after it and is not `NULL` here. -/
def cContigUB (v : View) : Option String :=
  if v.len = 0 then none
  else if v.strides = .null then none
  else if 0 < v.ndim ∧ v.shape = .null then some "view->shape[ndim-1] through NULL"
  else none

/-- The reads through `NULL` of `_IsFortranContiguous(view)`, `Objects/abstract.c:461-498`:
`len == 0` returns at `:469`; with `strides == NULL` (`:470`), `ndim <= 1` returns at `:472`,
and otherwise the loop of `:479-481` reads `view->shape[0]` (the assert at `:475` is compiled
out), through `NULL` when `shape` is `NULL`; with `strides` set, the loop of `:490-491` reads
`view->shape[0]` first when `ndim > 0`. -/
def fContigUB (v : View) : Option String :=
  if v.len = 0 then none
  else if v.strides = .null then
    if v.ndim ≤ 1 then none
    else if v.shape = .null then some "view->shape[0] through NULL"
    else none
  else if 0 < v.ndim ∧ v.shape = .null then some "view->shape[0] through NULL"
  else none

/-- The reads through `NULL` of `PyBuffer_IsContiguous(view, order)`,
`Objects/abstract.c:528-540`: `suboffsets != NULL` returns `0` at `:531` (a pointer test, no
read); `'C'` and `'F'` call one helper; `'A'` is `_IsCContiguous(view) ||
_IsFortranContiguous(view)` (`:537-538`), so `_IsFortranContiguous` runs only when the C test
returned `0`; any other order returns `0` without a read. -/
def isContiguousUB (v : View) (order : Char) : Option String :=
  if v.suboffsets ≠ .null then none
  else if order = 'C' then cContigUB v
  else if order = 'F' then fContigUB v
  else if order = 'A' then
    match cContigUB v with
    | some w => some w
    | none => if isCContiguous v.toBufView then none else fContigUB v
  else none

/-- `PyBuffer_FromContiguous` with its undefined behaviour as an outcome, in program order:
first `PyBuffer_IsContiguous(view, order)` (`Objects/abstract.c:639`) with its reads of `shape`
through `NULL` (`isContiguousUB`); then, on the path `fromContiguous` takes, `len /
view->itemsize` with `itemsize` 0 (`:667`); then, when the loop runs at least once, the first
`PyBuffer_GetPointer` reads `view->strides[0]` (`:669`, `:549-550`), through `NULL` if `strides`
is `NULL` and `ndim > 0` (the `suboffsets[i]` read of `:551` is guarded by `suboffsets !=
NULL`); then the first `addone(view->ndim, indices, view->shape)` (`:672`, `:564-565` and
`:580-581`) reads `shape` through `NULL` likewise. `indices` is the `ndim`-entry array of
`:648-655`. Otherwise the result of `fromContiguous`, whose `View.toBufView` reads a `NULL` `shape`
as no entries only where C does not read it. -/
def fromContiguousC (oom : Bool) (v : View) (src : List Nat) (len : Int) (order : Char)
    (m : Mem) : CRes (Py Mem) :=
  let len' := if len > v.len then v.len else len
  match isContiguousUB v order with
  | some w => .ub w
  | none =>
  if isContiguous v.toBufView order then .ret (fromContiguous oom v src len order m)
  else if oom then .ret (fromContiguous oom v src len order m)
  else if v.itemsize = 0 then .ub "len / view->itemsize with itemsize 0"
  else if 0 < len'.tdiv v.itemsize ∧ 0 < v.ndim ∧ v.strides = .null then
    .ub "view->strides[0] through NULL"
  else if 0 < len'.tdiv v.itemsize ∧ 0 < v.ndim ∧ v.shape = .null then
    .ub "view->shape[k] through NULL"
  else .ret (fromContiguous oom v src len order m)

/-! ## `PyBuffer_SizeFromFormat`, `Objects/abstract.c:592-624` -/

/-- The result of calling `struct.calcsize`: an `int` (or subclass, with its value) or any other
object. -/
inductive CalcRes where
  | int (i : Int)
  | other
  deriving DecidableEq, Repr

/-- `PyLong_AsSsize_t(res)`, `Objects/longobject.c:708-751`: a non-int is the `TypeError`
`an integer is required`; an int outside `Py_ssize_t` the `OverflowError`. -/
def longAsSsize : CalcRes → Py Int
  | .other => .error (.typeError "an integer is required")
  | .int i =>
    if i < -(2 ^ 63) ∨ i > 2 ^ 63 - 1 then
      .error (.overflowError "Python int too large to convert to C ssize_t")
    else .ok i

/-- `PyUnicode_FromString(u)` as a pure function, `Objects/unicodeobject.c:2043-2051`: strict
UTF-8 (`utf8StrictLoop`, `AbstractCApi.lean`), the first malformed sequence raising the
`UnicodeDecodeError` whose `str` is `UnicodeDecodeError_str`, `Objects/exceptions.c:3864-3914` (one byte:
`can't decode byte 0x%02x in position %zd`; more: `bytes in position %zd-%zd`). -/
def decodeUtf8 (u : List Nat) : Py String :=
  if (u.length : Int) > PyLean.ssizeMax then .error (.overflowError "input too long") else
  match utf8StrictLoop u.length (u.length + 1) 0 u [] with
  | none => .error .modelFuel
  | some (.ok cs) => .ok (String.ofList cs)
  | some (.error (s, e, r)) =>
    .error (.named "UnicodeDecodeError"
      (if e = s + 1 then
        s!"'utf-8' codec can't decode byte 0x{hexPad 2 (u.getD s 0)} in position {s}: {r}"
      else s!"'utf-8' codec can't decode bytes in position {s}-{e - 1}: {r}"))

/-- `struct.calcsize(fmt)` on a `str`, `Modules/_struct.c:2689-2693` (`calcsize_impl`): the
`cache_struct_converter` and `s_size` of the `Struct` (`TextLibs/StructModel.lean`). -/
def realCalcsize (fmt : String) : Py CalcRes :=
  match PyLean.TextLibs.Struct.cacheStruct (.str (fmt.toList.map Char.toNat)) with
  | .ok o => .ok (.int o.sSize)
  | .error e => .error e

/-- `PyBuffer_SizeFromFormat(format)`, `Objects/abstract.c:592-624`. `imp` is
`PyImport_ImportModuleAttrString("struct", "calcsize")`: the callable found, or the import or
attribute error. `format` is the bytes before the NUL. The `if (itemsize < 0) goto done;` jumps
to the next line, so a negative `int` from the callable is returned as it is. -/
def sizeFromFormat (imp : Py (String → Py CalcRes)) (format : List Nat) : Py Int :=
  match imp with
  | .error e => .error e
  | .ok calcsize =>
    match decodeUtf8 format with
    | .error e => .error e
    | .ok fmt =>
      match calcsize fmt with
      | .error e => .error e
      | .ok res => longAsSsize res

/-! ## `PySequence_GetSlice`, `SetSlice`, `DelSlice`, `Objects/abstract.c:1871-2002` -/

/-- A slice object: `start`, `stop`, `step`, `none` for `None`. -/
structure SliceObj where
  start : Option Int
  stop : Option Int
  step : Option Int
  deriving DecidableEq, Repr

/-- `_PySlice_FromIndices(i1, i2)`, `Objects/sliceobject.c:168-184`: `PyLong_FromSsize_t` of each
index and `PySlice_New(start, end, NULL)`, whose step is `None` (`:145-158`). Each allocation
can fail (`oom`). -/
def sliceFromIndices (oom : Bool) (i1 i2 : Int) : Py SliceObj :=
  if oom then .error (.named "MemoryError" "") else .ok ⟨some i1, some i2, none⟩

/-- A type's mapping slots: `tp_name`, `mp_subscript` and `mp_ass_subscript` (whose value is
`none` for `NULL`, a deletion), `none` when `tp_as_mapping` or the slot is `NULL`. The object is
the closure's. -/
structure MpSlots (σ α : Type) where
  tpName : String
  subscript : Option (SliceObj → SPy σ α)
  assSubscript : Option (SliceObj → Option α → SPy σ Unit)

/-- `PySequence_GetSlice(s, i1, i2)`, `Objects/abstract.c:1871-1890`. -/
def getSlice {σ α : Type} (pending : Option PyExc) (s : Option (MpSlots σ α)) (oom : Bool)
    (i1 i2 : Int) : SPy σ α := fun st =>
  match s with
  | none => (.error (nullErrorP pending), st)
  | some t =>
    match t.subscript with
    | some f =>
      match sliceFromIndices oom i1 i2 with
      | .error e => (.error e, st)
      | .ok slice => f slice st
    | none => (.error (.typeError s!"'{trunc 200 t.tpName}' object is unsliceable"), st)

/-- The shared body of `PySequence_SetSlice` and `PySequence_DelSlice`: `mp_ass_subscript(s,
slice, o)`, or `type_error(msg)`. -/
def assSlice {σ α : Type} (what : String) (pending : Option PyExc) (s : Option (MpSlots σ α))
    (oom : Bool) (i1 i2 : Int) (o : Option α) : SPy σ Unit := fun st =>
  match s with
  | none => (.error (nullErrorP pending), st)
  | some t =>
    match t.assSubscript with
    | some f =>
      match sliceFromIndices oom i1 i2 with
      | .error e => (.error e, st)
      | .ok slice => f slice o st
    | none => (.error (.typeError s!"'{trunc 200 t.tpName}' object doesn't support {what}"), st)

/-- `PySequence_SetSlice(s, i1, i2, o)`, `Objects/abstract.c:1959-1979`. `o` is passed on as it
is, so a `NULL` `o` deletes. -/
def setSlice {σ α : Type} (pending : Option PyExc) (s : Option (MpSlots σ α)) (oom : Bool)
    (i1 i2 : Int) (o : Option α) : SPy σ Unit :=
  assSlice "slice assignment" pending s oom i1 i2 o

/-- `PySequence_DelSlice(s, i1, i2)`, `Objects/abstract.c:1982-2002`: `mp_ass_subscript(s,
slice, NULL)`. -/
def delSlice {σ α : Type} (pending : Option PyExc) (s : Option (MpSlots σ α)) (oom : Bool)
    (i1 i2 : Int) : SPy σ Unit :=
  assSlice "slice deletion" pending s oom i1 i2 none

end PyLean.TypeObj.BufC
