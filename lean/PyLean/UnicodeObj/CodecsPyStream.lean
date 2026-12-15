import PyLean.UnicodeObj.CodecsPyModel

/-!
The stream wrappers of `Lib/codecs.py` (CPython 3.15.2): `StreamWriter` (:349-421),
`StreamReader` outside `read`/`readline` (:425-673), `StreamReaderWriter` (:677-763),
`StreamRecoder` (:767-882), `open` (:886-935) and `EncodedFile` (:937-971).

Everything these bodies do happens in other objects: the wrapped stream, the reader and writer
they build, the codec functions. Each of those is a user object whose operations are the fallible,
effectful hooks of `Hooks` and `SX`, called with the exact arguments the source passes, and free to
answer anything, of any type. `self` is an instance whose `__dict__` is part of the state.

Attribute reads on `self` follow `PyObject_GenericGetAttr` and then the class's `__getattr__`:
the instance `__dict__`, then the class attribute (a Python function is bound to `self`; any
other value, such as `charbuffertype = str` or `encode = codecs.utf_8_encode`, is not), and when
neither exists the class's `__getattr__(self, name)`, which is `getattr(self.stream, name)`
(:407-412, :659-664, :747-752, :868-873). When `self.stream` itself is missing, `__getattr__`
calls itself until `RecursionError` (measured on 3.15.2: "maximum recursion depth exceeded").

Scope limits, in addition to those of `CodecsPyBase`: class attributes of `self`'s class are plain
values or Python functions (no properties or other data descriptors, no override of
`__getattr__`/`__getattribute__`/`__setattr__`); `str`, `bytes`, `bytearray`, `int`, `None` and
exact tuples are the builtin values and everything else is a user object.
-/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

variable {σ : Type}

/-! ## The world around a stream wrapper -/

/-- A class attribute of `self`'s class. `val v` is a value that does not bind (a builtin
function, a type, data); `fn b f` is a function defined in Python: read as a value it is the bound
method `b`, called it runs `f` on the arguments after `self`; `strType` is the builtin `str`
(`StreamReader.charbuffertype`, :427). -/
inductive CAttr (σ : Type) where
  | val (v : Val)
  | fn (bound : Val) (f : List Val → PyS (St σ) Val)
  | strType

/-- `self`'s class: its `__name__` and its attributes, base classes included (the MRO lookup). -/
structure SCls (σ : Type) where
  name : String
  attr : String → Option (CAttr σ)

/-- Operations on objects other than `self` that `Hooks` does not have. -/
structure SX (σ : Type) where
  /-- `getattr(obj, name)` with a `str` name (`PyObject_GetAttr`): the value or the exception. -/
  getattr : Val → Str → PyS σ Val
  /-- `obj.name = v` on an object other than `self`. -/
  setattr : Val → String → Val → PyS σ Unit
  /-- `bool(v == 0)` for a user object `v` (`int.__eq__` gives `NotImplemented`, so this is
  `v.__eq__(0)` and the truth of its answer, or an identity comparison). -/
  eqZero : Val → PyS σ Bool
  /-- `obj.name(*args, **kwargs)` with keyword arguments. -/
  methodKw : Val → String → List Val → List (String × Val) → PyS σ Val
  /-- `PyObject_GetBuffer` of a user object (its `__buffer__`): the bytes, or `none` when it
  fails (the caller replaces the exception). -/
  buffer : Val → PyS σ (Option Bytes)
  /-- `'b' in mode` for a `mode` that is not a `str`: `__contains__`, iteration or the
  `TypeError`. -/
  containsB : Val → PyS σ Bool
  /-- `warnings.warn("codecs.open() is deprecated. Use open() instead.", DeprecationWarning,
  stacklevel=2)`: nothing, or the warning raised as an exception under an "error" filter. -/
  warnOpen : PyS σ Unit
  /-- `lookup(encoding)` (`_codecs.lookup`): the `CodecInfo` or the exception. -/
  lookup : Val → PyS σ Val

/-- The `RecursionError` of `__getattr__` looking up a missing `self.stream`. -/
def recErr : PyExc := .named "RecursionError" "maximum recursion depth exceeded"

/-- Whatever `self.name` finds before `__getattr__`: the `__dict__`, then the class. -/
def selfFind (C : SCls σ) (d : Dict) (name : String) : Option (Val ⊕ CAttr σ) :=
  match d.lookup name with
  | some v => some (.inl v)
  | none => (C.attr name).map .inr

/-- A class attribute read as a value. -/
def CAttr.asVal {σ : Type} : CAttr σ → Val
  | .val v => v
  | .fn b _ => b
  | .strType => .obj 0 "type"

/-- `self.stream` inside `__getattr__`: found, or `__getattr__` recursing until
`RecursionError`. -/
def streamOf (C : SCls σ) : PyS (St σ) Val := fun s =>
  match selfFind C s.1 "stream" with
  | some (.inl v) => (s, .ok v)
  | some (.inr a) => (s, .ok a.asVal)
  | none => (s, .error recErr)

/-- `__getattr__(self, name)` of all four wrappers: `getattr(self.stream, name)` (codecs.py:407-412,
:659-664, :747-752, :868-873). `self.stream` is read first; then `getattr` refuses a name that is
not a `str` (`PyObject_GetAttr`, Objects/object.c:1310-1318: "attribute name must be string, not
'%.200s'", the type name cut to 200 UTF-8 bytes). -/
def wGetattr (C : SCls σ) (X : SX (St σ)) (name : Val) : PyS (St σ) Val := do
  let st ← streamOf C
  match name with
  | .str n => X.getattr st n
  | v => PyS.raise' (.typeError
      s!"attribute name must be string, not '{String.ofList (cutUtf8 200 v.tpName.toList)}'")

/-- `self.name` read as a value: `__dict__`, class, then `__getattr__`. -/
def selfGet (C : SCls σ) (X : SX (St σ)) (name : String) : PyS (St σ) Val := fun s =>
  match selfFind C s.1 name with
  | some (.inl v) => (s, .ok v)
  | some (.inr a) => (s, .ok a.asVal)
  | none => wGetattr C X (.str (lit name)) s

/-- What `self.name(...)` calls. -/
inductive Callee (σ : Type) where
  | obj (v : Val)
  | fn (f : List Val → PyS (St σ) Val)
  | strType

/-- `self.name` as `LOAD_ATTR` with the method flag reads it. -/
def selfMeth (C : SCls σ) (X : SX (St σ)) (name : String) : PyS (St σ) (Callee σ) := fun s =>
  match selfFind C s.1 name with
  | some (.inl v) => (s, .ok (.obj v))
  | some (.inr (.val v)) => (s, .ok (.obj v))
  | some (.inr (.fn _ f)) => (s, .ok (.fn f))
  | some (.inr .strType) => (s, .ok .strType)
  | none => (wGetattr C X (.str (lit name)) s).map id (fun r => r.map .obj)

/-- Calling it with positional arguments. `str()` is `''`; `str(x)` is the hook's `str`. -/
def callC (H : Hooks (St σ)) : Callee σ → List Val → PyS (St σ) Val
  | .obj v, args => H.call v args []
  | .fn f, args => f args
  | .strType, [] => pure (.str [])
  | .strType, [x] => do let r ← strV H x; pure (.str r)
  | .strType, args => H.call (.obj 0 "type") args []

/-- `v == 0` as a condition (`COMPARE_OP` then `TO_BOOL`). -/
def eqZero (X : SX (St σ)) (v : Val) : PyS (St σ) Bool :=
  match v with
  | .int n => pure (n == 0)
  | .none | .str _ | .bytes _ | .bytearray _ | .tuple _ _ true => pure false
  | v => X.eqZero v

/-- `next(it)` (`builtin_next`, Python/bltinmodule.c:1761-1793): a builtin value is not an iterator
(`PyIter_Check`); a user iterator's `__next__` answers or ends, and the end is `StopIteration`
(the hook's `none`; a `StopIteration` carrying a value is not distinguished). -/
def nextB (H : Hooks (St σ)) (it : Val) : PyS (St σ) Val :=
  match it with
  | .none | .int _ | .str _ | .bytes _ | .bytearray _ | .tuple _ _ true =>
    PyS.raise' (.typeError s!"'{it.tpName}' object is not an iterator")
  | it => do
    match ← H.next it with
    | some v => pure v
    | none => PyS.raise' (.named "StopIteration" "")

/-- `PySequence_Fast(seq, "can only join an iterable")`, Objects/abstract.c:2104-2129: the items,
any `TypeError` of `iter()` replaced by the message. -/
def seqFast (H : Hooks (St σ)) (fuel : Nat) (seq : Val) : PyS (St σ) (List Val) := fun s =>
  match iterV H seq s with
  | (s1, .error (.typeError _)) => (s1, .error (.typeError "can only join an iterable"))
  | (s1, .error e) => (s1, .error e)
  | (s1, .ok it) => drainI H fuel it s1

/-- `''.join(seq)`, `PyUnicode_Join` and `_PyUnicode_JoinArray`, Objects/unicodeobject.c:10020-10124:
every item must be a `str`. -/
def strJoinItems : Nat → List Val → Py Str
  | _, [] => .ok []
  | i, .str x :: rest => do let r ← strJoinItems (i + 1) rest; pure (x ++ r)
  | i, v :: _ => .error (.typeError
      s!"sequence item {i}: expected str instance, {String.ofList (cutUtf8 80 v.tpName.toList)} found")

def strJoin (H : Hooks (St σ)) (fuel : Nat) (seq : Val) : PyS (St σ) Str := do
  let items ← seqFast H fuel seq
  match strJoinItems 0 items with
  | .ok r => pure r
  | .error e => PyS.raise' e

/-- `b''.join(seq)`, Objects/bytesobject.c `bytes_join` and Objects/stringlib/join.h:5-80: every item
must be bytes-like (exact `bytes` directly, others through `PyObject_GetBuffer`, whose failure
becomes the `TypeError`). -/
def bytesJoinItems (X : SX (St σ)) : Nat → List Val → PyS (St σ) Bytes
  | _, [] => pure []
  | i, v :: rest => do
    let b ← match v with
      | .bytes b | .bytearray b => pure (some b)
      | .obj _ _ | .tuple _ _ false => X.buffer v
      | _ => pure none
    match b with
    | some b => do let r ← bytesJoinItems X (i + 1) rest; pure (b ++ r)
    | none => PyS.raise' (.typeError
        s!"sequence item {i}: expected a bytes-like object, {String.ofList (cutUtf8 80 v.tpName.toList)} found")

def bytesJoin (H : Hooks (St σ)) (X : SX (St σ)) (fuel : Nat) (seq : Val) : PyS (St σ) Bytes := do
  let items ← seqFast H fuel seq
  bytesJoinItems X 0 items

/-- What `x.splitlines(...)` gives: a new list of lines, or whatever a user object answered. -/
inductive Lines where
  | list (items : List Val)
  | other (v : Val)

/-- `data.splitlines(keepends)`: `str.splitlines`/`bytes.splitlines`/`bytearray.splitlines`
(the clinic converter takes `PyObject_IsTrue(keepends)`, Objects/clinic/unicodeobject.c.h:1517) and
`STRINGLIB(splitlines)`; a user object's method otherwise. `kw` passes `keepends` by keyword. -/
def splitlinesV (H : Hooks (St σ)) (X : SX (St σ)) (data keepends : Val) (kw : Bool) :
    PyS (St σ) Lines :=
  match data with
  | .str x => do
    let k ← truthV H keepends
    pure (.list ((StrSearch.strSplitlines x k).map .str))
  | .bytes x => do
    let k ← truthV H keepends
    pure (.list ((StrSearch.bytesSplitlines x k).map .bytes))
  | .bytearray x => do
    let k ← truthV H keepends
    pure (.list ((StrSearch.bytesSplitlines x k).map .bytearray))
  | .none | .int _ | .tuple _ _ true =>
    PyS.raise' (attrMissing data.tpName "splitlines")
  | v => do
    let r ← if kw then X.methodKw v "splitlines" [] [("keepends", keepends)]
            else H.method v "splitlines" [keepends]
    pure (.other r)

/-! ## StreamWriter, codecs.py:349-421 -/

/-- `StreamWriter.__init__(self, stream, errors)`, :351-374. -/
def swInit (stream errors : Val) : PyS (St σ) Val := do
  setA "stream" stream
  setA "errors" errors
  pure .none

/-- `StreamWriter.write(self, object)`, :376-381. -/
def swWrite (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (object : Val) : PyS (St σ) Val := do
  -- :380 data, consumed = self.encode(object, self.errors)
  let enc ← selfMeth C X "encode"
  let errs ← selfGet C X "errors"
  let r ← callC H enc [object, errs]
  let (data, _) ← unpack2 H r
  -- :381 self.stream.write(data)
  let st ← selfGet C X "stream"
  let _ ← H.method st "write" [data]
  pure .none

/-- `StreamWriter.writelines(self, list)`, :383-388: `self.write(''.join(list))`. -/
def swWritelines (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (fuel : Nat) (lst : Val) :
    PyS (St σ) Val := do
  let w ← selfMeth C X "write"
  let j ← strJoin H fuel lst
  let _ ← callC H w [.str j]
  pure .none

/-- `seek(self, offset, whence)` of `StreamWriter`, :402-405. -/
def swSeek (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (offset whence : Val) : PyS (St σ) Val := do
  let st ← selfGet C X "stream"
  let _ ← H.method st "seek" [offset, whence]
  if ← eqZero X whence then
    if ← eqZero X offset then
      let r ← selfMeth C X "reset"
      let _ ← callC H r []
      pure .none
    else pure .none
  else pure .none

/-- `__exit__(self, type, value, tb)` of all four wrappers: `self.stream.close()`, returning `None`
(:417-418, :669-670, :759-760, :878-879). -/
def wExit (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) : PyS (St σ) Val := do
  let st ← selfGet C X "stream"
  let _ ← H.method st "close" []
  pure .none

/-- `__reduce_ex__(self, proto)` of all four wrappers (:420-421, :672-673, :762-763, :881-882):
`TypeError("can't serialize %s" % self.__class__.__name__)`. -/
def wReduceEx (C : SCls σ) : PyS (St σ) Val :=
  PyS.raise' (.typeError s!"can't serialize {C.name}")

/-! ## StreamReader, codecs.py:425-673, outside read and readline -/

/-- `StreamReader.__init__(self, stream, errors)`, :429-452. -/
def srInit (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (stream errors : Val) : PyS (St σ) Val := do
  setA "stream" stream
  setA "errors" errors
  setA "bytebuffer" (.bytes [])
  let cbt ← selfMeth C X "charbuffertype"
  let e ← callC H cbt []
  setA "_empty_charbuffer" e
  let e ← selfGet C X "_empty_charbuffer"
  setA "charbuffer" e
  setA "linebuffer" .none
  pure .none

/-- `StreamReader.readlines(self, sizehint, keepends)`, :612-625: `self.read().splitlines(keepends)`;
`sizehint` is ignored. -/
def srReadlines (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (keepends : Val) : PyS (St σ) Lines := do
  let rd ← selfMeth C X "read"
  let data ← callC H rd []
  splitlinesV H X data keepends false

/-- `StreamReader.reset(self)`, :627-638. -/
def srReset (C : SCls σ) (X : SX (St σ)) : PyS (St σ) Val := do
  setA "bytebuffer" (.bytes [])
  let e ← selfGet C X "_empty_charbuffer"
  setA "charbuffer" e
  setA "linebuffer" .none
  pure .none

/-- `StreamReader.seek(self, offset, whence)`, :640-646. -/
def srSeek (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (offset whence : Val) : PyS (St σ) Val := do
  let st ← selfGet C X "stream"
  let _ ← H.method st "seek" [offset, whence]
  let r ← selfMeth C X "reset"
  let _ ← callC H r []
  pure .none

/-- `StreamReader.__next__(self)`, :648-654. -/
def srNext (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) : PyS (St σ) Val := do
  let rl ← selfMeth C X "readline"
  let line ← callC H rl []
  if ← truthV H line then pure line
  else PyS.raise' (.named "StopIteration" "")

/-! ## StreamReaderWriter, codecs.py:677-763 -/

/-- `StreamReaderWriter.__init__(self, stream, Reader, Writer, errors)`, :690-706. -/
def srwInit (H : Hooks (St σ)) (stream reader writer errors : Val) : PyS (St σ) Val := do
  setA "stream" stream
  let r ← H.call reader [stream, errors] []
  setA "reader" r
  let w ← H.call writer [stream, errors] []
  setA "writer" w
  setA "errors" errors
  pure .none

/-- `StreamReaderWriter.read(self, size)`, :708-710: `return self.reader.read(size)`. -/
def srwRead (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (size : Val) : PyS (St σ) Val := do
  let r ← selfGet C X "reader"
  H.method r "read" [size]

/-- `StreamReaderWriter.readline(self, size, keepends)`, :712-714:
`return self.reader.readline(size, keepends)`. -/
def srwReadline (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (size keepends : Val) :
    PyS (St σ) Val := do
  let r ← selfGet C X "reader"
  H.method r "readline" [size, keepends]

/-- `StreamReaderWriter.readlines(self, sizehint, keepends)`, :716-718:
`return self.reader.readlines(sizehint, keepends)`. -/
def srwReadlines (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (sizehint keepends : Val) :
    PyS (St σ) Val := do
  let r ← selfGet C X "reader"
  H.method r "readlines" [sizehint, keepends]

/-- `StreamReaderWriter.write(self, data)`, :728-730: `return self.writer.write(data)`. -/
def srwWrite (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (data : Val) : PyS (St σ) Val := do
  let w ← selfGet C X "writer"
  H.method w "write" [data]

/-- `StreamReaderWriter.writelines(self, list)`, :732-734: `return self.writer.writelines(list)`. -/
def srwWritelines (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (lst : Val) : PyS (St σ) Val := do
  let w ← selfGet C X "writer"
  H.method w "writelines" [lst]

/-- `StreamReaderWriter.__next__(self)`, :720-723: `next(self.reader)`. -/
def srwNext (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) : PyS (St σ) Val := do
  let r ← selfGet C X "reader"
  nextB H r

/-- `StreamReaderWriter.reset(self)`, :736-739. -/
def srwReset (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) : PyS (St σ) Val := do
  let r ← selfGet C X "reader"
  let _ ← H.method r "reset" []
  let w ← selfGet C X "writer"
  let _ ← H.method w "reset" []
  pure .none

/-- `StreamReaderWriter.seek(self, offset, whence)`, :741-745. -/
def srwSeek (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (offset whence : Val) : PyS (St σ) Val := do
  let st ← selfGet C X "stream"
  let _ ← H.method st "seek" [offset, whence]
  let r ← selfGet C X "reader"
  let _ ← H.method r "reset" []
  if ← eqZero X whence then
    if ← eqZero X offset then
      let w ← selfGet C X "writer"
      let _ ← H.method w "reset" []
      pure .none
    else pure .none
  else pure .none

/-! ## StreamRecoder, codecs.py:767-882 -/

/-- `StreamRecoder.__init__(self, stream, encode, decode, Reader, Writer, errors)`, :787-813. -/
def recInit (H : Hooks (St σ)) (stream encode decode reader writer errors : Val) : PyS (St σ) Val := do
  setA "stream" stream
  setA "encode" encode
  setA "decode" decode
  let r ← H.call reader [stream, errors] []
  setA "reader" r
  let w ← H.call writer [stream, errors] []
  setA "writer" w
  setA "errors" errors
  pure .none

/-- `data, bytesencoded = self.<meth>(data, self.errors)` (:818, :827, :833, :840, :848, :854):
the first item. -/
def recCode (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (meth : String) (data : Val) :
    PyS (St σ) Val := do
  let f ← selfMeth C X meth
  let errs ← selfGet C X "errors"
  let r ← callC H f [data, errs]
  let (d, _) ← unpack2 H r
  pure d

/-- `StreamRecoder.read(self, size)`, :815-819. -/
def recRead (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (size : Val) : PyS (St σ) Val := do
  let rd ← selfGet C X "reader"
  let data ← H.method rd "read" [size]
  recCode C H X "encode" data

/-- `StreamRecoder.readline(self, size)`, :821-828: `size is None` picks the call. -/
def recReadline (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (size : Val) : PyS (St σ) Val := do
  let data ← match size with
    | .none => do let rd ← selfGet C X "reader"; H.method rd "readline" []
    | size => do let rd ← selfGet C X "reader"; H.method rd "readline" [size]
  recCode C H X "encode" data

/-- `StreamRecoder.readlines(self, sizehint)`, :830-834: `sizehint` is ignored. -/
def recReadlines (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) : PyS (St σ) Lines := do
  let rd ← selfGet C X "reader"
  let data ← H.method rd "read" []
  let data ← recCode C H X "encode" data
  splitlinesV H X data vTrue true

/-- `StreamRecoder.__next__(self)`, :836-841. -/
def recNext (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) : PyS (St σ) Val := do
  let rd ← selfGet C X "reader"
  let data ← nextB H rd
  recCode C H X "encode" data

/-- `StreamRecoder.write(self, data)`, :846-849. -/
def recWrite (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (data : Val) : PyS (St σ) Val := do
  let d ← recCode C H X "decode" data
  let w ← selfGet C X "writer"
  H.method w "write" [d]

/-- `StreamRecoder.writelines(self, list)`, :851-855. -/
def recWritelines (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (fuel : Nat) (lst : Val) :
    PyS (St σ) Val := do
  let j ← bytesJoin H X fuel lst
  let d ← recCode C H X "decode" (.bytes j)
  let w ← selfGet C X "writer"
  H.method w "write" [d]

/-- `StreamRecoder.reset(self)`, :857-860: `self.reader.reset()` then `self.writer.reset()`,
returning `None`. -/
def recReset (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) : PyS (St σ) Val := do
  let r ← selfGet C X "reader"
  let _ ← H.method r "reset" []
  let w ← selfGet C X "writer"
  let _ ← H.method w "reset" []
  pure .none

/-- `StreamRecoder.seek(self, offset, whence)`, :862-866. -/
def recSeek (C : SCls σ) (H : Hooks (St σ)) (X : SX (St σ)) (offset whence : Val) : PyS (St σ) Val := do
  let r ← selfGet C X "reader"
  let _ ← H.method r "seek" [offset, whence]
  let w ← selfGet C X "writer"
  let _ ← H.method w "seek" [offset, whence]
  pure .none

/-! ## open and EncodedFile, codecs.py:886-971 -/

/-- `'b' in mode` (`CONTAINS_OP` -> `PySequence_Contains`): for a `str` mode the substring test
(`PyUnicode_Contains`); a `bytes`/`bytearray` mode refuses a `str` operand; `None` and an `int` have
no `__contains__` and are not iterable (messages measured on 3.15.2); an exact tuple of builtin
values compares each item with `'b'` (only the `str` `'b'` is equal); anything else, a tuple
holding a user object included, is the hook. -/
def hasB (H : Hooks σ) (X : SX σ) (mode : Val) : PyS σ Bool :=
  match mode with
  | .str m => pure (m.contains 98)
  | .bytes _ | .bytearray _ => PyS.raise' (.typeError "a bytes-like object is required, not 'str'")
  | .none | .int _ => PyS.raise' (.typeError s!"argument of type '{mode.tpName}' is not a container or iterable")
  | .tuple _ items true =>
    if items.all (fun v => !userV v) then
      pure (items.any fun v => match v with | .str [98] => true | _ => false)
    else X.containsB mode
  | v => X.containsB v

/-- `codecs.open(filename, mode, encoding, errors, buffering)`, :886-935. `bopen` is
`builtins.open` and `srwCls` the global `StreamReaderWriter`, both called through the hooks. -/
def cOpen (H : Hooks σ) (X : SX σ) (bopen srwCls : Val) (filename mode encoding errors buffering : Val) :
    PyS σ Val := do
  -- :915-917
  X.warnOpen
  -- :919-922
  let mode ← match encoding with
    | .none => pure mode
    | _ => do
      if ← hasB H X mode then pure mode
      else addV H mode (.str [98])
  -- :923
  let file ← H.call bopen [filename, mode, buffering] []
  -- :924-925
  match encoding with
  | .none => pure file
  | _ => fun s =>
    -- :927-932, the `try` body
    let body : PyS σ Val := do
      let info ← X.lookup encoding
      let sr ← X.getattr info (lit "streamreader")
      let sw ← X.getattr info (lit "streamwriter")
      let srw ← H.call srwCls [file, sr, sw, errors] []
      X.setattr srw "encoding" encoding
      pure srw
    match body s with
    | (s1, .ok v) => (s1, .ok v)
    -- :933-935, `except:` catches everything: close the file, then re-raise (a `close()` that
    -- raises replaces the exception)
    | (s1, .error e) =>
      match H.method file "close" [] s1 with
      | (s2, .ok _) => (s2, .error e)
      | (s2, .error e2) => (s2, .error e2)

/-- `codecs.EncodedFile(file, data_encoding, file_encoding, errors)`, :937-971. `recCls` is the
global `StreamRecoder`. -/
def encodedFile (H : Hooks σ) (X : SX σ) (recCls : Val) (file dataEnc fileEnc errors : Val) : PyS σ Val := do
  -- :962-963
  let fileEnc := match fileEnc with
    | .none => dataEnc
    | e => e
  -- :964-965
  let dataInfo ← X.lookup dataEnc
  let fileInfo ← X.lookup fileEnc
  -- :966-967
  let e ← X.getattr dataInfo (lit "encode")
  let d ← X.getattr dataInfo (lit "decode")
  let r ← X.getattr fileInfo (lit "streamreader")
  let w ← X.getattr fileInfo (lit "streamwriter")
  let sr ← H.call recCls [file, e, d, r, w, errors] []
  -- :969-970
  X.setattr sr "data_encoding" dataEnc
  X.setattr sr "file_encoding" fileEnc
  pure sr

end PyLean.UnicodeObj.CodecsPy
