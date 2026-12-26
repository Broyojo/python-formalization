import PyLean.BytesObj.Bytes.Obj

/-!
The search functions of Objects/bytes_methods.c (CPython 3.15.2, :379-720) on an arbitrary argument.

* `SArg` is what the C code can ask of an argument: `Py_TYPE(o)->tp_name`, `PyBytes_Check` (and then
  its stored bytes), `nb_index` and `bf_getbuffer`. The last two are fallible: a slot that is there
  can raise. Each slot of an argument is asked at most once in a call, so its answer is a value: an
  object whose answers change from call to call, or an item changed by an earlier item's method, is
  the `SArg` with the answers it gives when it is asked.
* `Tr α` is a result with the requests made: `PyNumber_AsSsize_t`, `PyObject_GetBuffer` and
  `PyBuffer_Release` on an argument, in order. For a class written in Python these are the calls of
  `__index__`, `__buffer__` and `__release_buffer__`.
* The functions get `str` and `len` of the object searched. `bytes` passes its contents
  (bytesobject.c:1619, :2032-2086, :2237, :2528, :2553); `bytearray` passes its own under a raised
  `ob_exports` (`_bytearray_with_buffer`, bytearrayobject.c:112-125). Scope limit: the arguments do
  not change the object searched while the function runs.
* An exception is a class name with a message; `isTypeError` knows the subclasses of `TypeError`
  that the table `excBases` lists.
-/

namespace PyLean.BytesObj.Bytes.Search

open PyLean PyLean.StrSearch PyLean.BytesObj.Bytes

/-- An argument, by the slots the C code uses. -/
structure SArg where
  /-- `Py_TYPE(o)->tp_name` -/
  typeName : String
  /-- `PyBytes_Check(o)`, a subclass included: the bytes stored in the object. -/
  bytesVal : Option Seq := none
  /-- `nb_index` (`_PyIndex_Check`) and what `_PyNumber_Index` gives. -/
  index : Option (Py Int) := none
  /-- `bf_getbuffer` (`PyObject_CheckBuffer`) and what it gives for `PyBUF_SIMPLE`. -/
  buffer : Option (Py Seq) := none
  /-- Which object it is, in the list of requests. -/
  id : Nat := 0
  deriving Inhabited

/-! ## Requests -/

inductive Ev where
  | index (id : Nat)
  | getBuffer (id : Nat)
  | release (id : Nat)
  deriving Repr, DecidableEq

/-- A result and the requests made on the way. -/
abbrev Tr (α : Type) : Type := Py α × List Ev

namespace Tr

protected def bind {α β : Type} (x : Tr α) (f : α → Tr β) : Tr β :=
  match x with
  | (.ok a, t) => ((f a).1, t ++ (f a).2)
  | (.error e, t) => (.error e, t)

instance : Monad Tr where
  pure a := (.ok a, [])
  bind := Tr.bind

/-- `return NULL` (or -1) with `e` set. -/
def raise {α : Type} (e : PyExc) : Tr α := (.error e, [])

/-- Run `x` and look at its error, as `if (result == -1)` does. -/
def attempt {α : Type} (x : Tr α) : Tr (Py α) := (.ok x.1, x.2)

@[simp] theorem pure_eq {α : Type} (a : α) : (pure a : Tr α) = (.ok a, []) := rfl
@[simp] theorem bind_ok {α β : Type} (a : α) (t : List Ev) (f : α → Tr β) :
    ((.ok a, t) >>= f : Tr β) = ((f a).1, t ++ (f a).2) := rfl
@[simp] theorem bind_error {α β : Type} (e : PyExc) (t : List Ev) (f : α → Tr β) :
    ((.error e, t) >>= f : Tr β) = (.error e, t) := rfl
@[simp] theorem raise_eq {α : Type} (e : PyExc) : (raise e : Tr α) = (.error e, []) := rfl
@[simp] theorem attempt_eq {α : Type} (x : Tr α) : attempt x = (.ok x.1, x.2) := rfl

end Tr

/-! ## Object protocol -/

/-- `%.Ns` of `PyErr_Format`, `unicode_fromformat_write_utf8`, Objects/unicodeobject.c:2623-2661: at
most `n` bytes of the UTF-8 string, an incomplete sequence at the cut dropped. -/
def cutChars : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: cutChars (n - c.utf8Size) cs else []

def cut (n : Nat) (s : String) : String := String.ofList (cutChars n s.toList)

/-- `PyNumber_AsSsize_t(o, NULL)`, Objects/abstract.c: `_PyNumber_Index`, then saturation. The C
functions tell the result -1 from an error by `PyErr_Occurred()`. -/
def asSsizeNull (o : SArg) : Tr Int :=
  match o.index with
  | some (.ok v) => (.ok (clampSsize v), [.index o.id])
  | some (.error e) => (.error e, [.index o.id])
  | none =>
    (.error (.typeError ("'" ++ cut 200 o.typeName ++ "' object cannot be interpreted as an integer")),
      [.index o.id])

/-- `PyObject_GetBuffer(o, &view, PyBUF_SIMPLE)`, Objects/abstract.c:438-459. -/
def getBuffer (o : SArg) : Tr Seq :=
  match o.buffer with
  | some r => (r, [.getBuffer o.id])
  | none =>
    (.error (.typeError ("a bytes-like object is required, not '" ++ cut 100 o.typeName ++ "'")),
      [.getBuffer o.id])

/-- `PyBuffer_Release(&view)`: an exception in `__release_buffer__` is unraisable, so nothing fails. -/
def release (o : SArg) : Tr Unit := (.ok (), [.release o.id])

/-! ## find, index, count -/

/-- What `parse_args_finds_byte` leaves in `*subobj` and `*byte`: the object, or `NULL` and a byte. -/
inductive Parsed where
  | keep
  | byte (c : Nat)
  deriving Repr, DecidableEq

/-- `parse_args_finds_byte(function_name, &subobj, &byte)`, bytes_methods.c:402-430. The function does
not use `function_name`. -/
def parseArgsFindsByte (_functionName : String) (subobj : SArg) : Tr Parsed := do
  if subobj.buffer.isSome then return .keep
  if !subobj.index.isSome then
    Tr.raise (.typeError
      ("argument should be integer or bytes-like object, not '" ++ cut 200 subobj.typeName ++ "'"))
  else
    let ival ← asSsizeNull subobj
    if ival < 0 ∨ ival > 255 then Tr.raise (.valueError "byte must be in range(0, 256)")
    else return .byte ival.toNat

/-- `sub`, `sub_len` after :468-478 and :577-587: the buffer of the object, or the one byte. -/
def needle (subobj : SArg) : Parsed → Tr Seq
  | .keep => getBuffer subobj
  | .byte c => pure [c]

/-- `if (subobj) PyBuffer_Release(&subbuf)`, :506-507 and :595-596. -/
def releaseIf (subobj : SArg) : Parsed → Tr Unit
  | .keep => release subobj
  | .byte _ => pure ()

/-- `find_internal(str, len, function_name, subobj, start, end, dir)`, bytes_methods.c:451-510. The
C result -2 is the error. -/
def findInternal (s : Seq) (functionName : String) (subobj : SArg) (start «end» : Int) (dir : Int) :
    Tr Int := do
  let p ← parseArgsFindsByte functionName subobj
  let sub ← needle subobj p
  let start' := (adjustIndices start «end» s.length).1
  let end' := (adjustIndices start «end» s.length).2
  let res : Int :=
    if end' - start' < sub.length then -1
    else if sub.length = 1 then
      let r := findChar (window s start' (end' - start')) sub.head! (decide (dir > 0))
      if r ≥ 0 then r + start' else r
    else if dir > 0 then stringlibFind (window s start' (end' - start')) sub start'
    else stringlibRFind (window s start' (end' - start')) sub start'
  releaseIf subobj p
  return res

/-- `_Py_bytes_find`, bytes_methods.c:512-520. -/
def pyBytesFind (s : Seq) (sub : SArg) (start «end» : Int) : Tr Int :=
  findInternal s "find" sub start «end» 1

/-- `_Py_bytes_index`, bytes_methods.c:522-535. -/
def pyBytesIndex (s : Seq) (sub : SArg) (start «end» : Int) : Tr Int := do
  let result ← findInternal s "index" sub start «end» 1
  if result = -1 then Tr.raise (.valueError "subsection not found")
  else return result

/-- `_Py_bytes_rfind`, bytes_methods.c:537-545. -/
def pyBytesRfind (s : Seq) (sub : SArg) (start «end» : Int) : Tr Int :=
  findInternal s "rfind" sub start «end» (-1)

/-- `_Py_bytes_rindex`, bytes_methods.c:547-560. -/
def pyBytesRindex (s : Seq) (sub : SArg) (start «end» : Int) : Tr Int := do
  let result ← findInternal s "rindex" sub start «end» (-1)
  if result = -1 then Tr.raise (.valueError "subsection not found")
  else return result

/-- `_Py_bytes_count`, bytes_methods.c:562-599. -/
def pyBytesCount (s : Seq) (subObj : SArg) (start «end» : Int) : Tr Int := do
  let p ← parseArgsFindsByte "count" subObj
  let sub ← needle subObj p
  let start' := (adjustIndices start «end» s.length).1
  let end' := (adjustIndices start «end» s.length).2
  let count := stringlibCount (window s start' (end' - start')) (end' - start') sub ssizeMax
  releaseIf subObj p
  return count

/-! ## in -/

/-- `_Py_bytes_contains`, bytes_methods.c:601-622: `PyErr_Clear` at :608 loses whatever
`PyNumber_AsSsize_t` raised. -/
def pyBytesContains (s : Seq) (arg : SArg) : Tr Bool := do
  match ← Tr.attempt (asSsizeNull arg) with
  | .error _ =>
    let varg ← getBuffer arg
    let pos := stringlibFind s varg 0
    release arg
    return decide (pos ≥ 0)
  | .ok ival =>
    if ival < 0 ∨ ival ≥ 256 then Tr.raise (.valueError "byte must be in range(0, 256)")
    else return s.contains ival.toNat

/-! ## startswith, endswith -/

/-- `tailmatch(str, len, substr, start, end, direction)`, bytes_methods.c:629-673. A `bytes` (a
subclass too) is read directly and its `sub_view` stays empty, so that `PyBuffer_Release` does
nothing; the comparison is `bytesTailmatch`, both of whose outcomes reach a release. -/
def tailmatch (s : Seq) (substr : SArg) (start «end» : Int) (direction : Int) : Tr Bool := do
  match substr.bytesVal with
  | some sub => return bytesTailmatch s sub start «end» (decide (direction ≥ 0))
  | none =>
    let sub ← getBuffer substr
    let r := bytesTailmatch s sub start «end» (decide (direction ≥ 0))
    release substr
    return r

/-- The first argument of `startswith`/`endswith`: `PyTuple_Check(subobj)` with its items, or any
other object. -/
inductive Affixes where
  | one (o : SArg)
  | tuple (items : List SArg)

/-- The loop :683-692. -/
def tailLoop (s : Seq) (start «end» : Int) (direction : Int) : List SArg → Tr Bool
  | [] => pure false
  | item :: rest => do
    let result ← tailmatch s item start «end» direction
    if result then return true
    else tailLoop s start «end» direction rest

/-- `_Py_bytes_tailmatch(str, len, function_name, subobj, start, end, direction)`,
bytes_methods.c:675-706. -/
def pyBytesTailmatch (s : Seq) (functionName : String) (subobj : Affixes) (start «end» : Int)
    (direction : Int) : Tr Bool :=
  match subobj with
  | .tuple items => tailLoop s start «end» direction items
  | .one o => do
    match ← Tr.attempt (tailmatch s o start «end» direction) with
    | .error e =>
      if isTypeError e then
        Tr.raise (.typeError
          (functionName ++ " first arg must be bytes or a tuple of bytes, not " ++ o.typeName))
      else Tr.raise e
    | .ok result => return result

/-- `_Py_bytes_startswith`, bytes_methods.c:708-713. -/
def pyBytesStartswith (s : Seq) (subobj : Affixes) (start «end» : Int) : Tr Bool :=
  pyBytesTailmatch s "startswith" subobj start «end» (-1)

/-- `_Py_bytes_endswith`, bytes_methods.c:715-720. -/
def pyBytesEndswith (s : Seq) (subobj : Affixes) (start «end» : Int) : Tr Bool :=
  pyBytesTailmatch s "endswith" subobj start «end» 1

end PyLean.BytesObj.Bytes.Search
