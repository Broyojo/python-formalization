import PyLean.UnicodeObj.CodecsPyStream

/-!
`StreamReader.read` and `StreamReader.readline` of `Lib/codecs.py` (CPython 3.15.2, :457-535 and
:537-610).

**State.** These two bodies keep a Python list in `self.linebuffer` and mutate it in place
(`del self.linebuffer[0]`, `lines[-1] += ...`), so the instance is modelled as a record `RB` of the
six attributes `StreamReader.__init__` creates (codecs.py:447-452): `stream`, `errors`,
`bytebuffer`, `_empty_charbuffer` (`empty`), `charbuffer`, and `linebuffer`, which is `None`
(`none`) or a list owned by `self` (`some items`). Every other attribute holds any `Val`:
`charbuffer` is `None` while lines are cached (:585), `bytebuffer` is whatever `data[decodedbytes:]`
gave. The state is `RB × σ`; every hook runs on it, so user code (the stream, the decoder, a user
object's methods) may read and change `self`'s attributes, as in Python.

**Calls.** Python evaluates a call's callee before its arguments (`LOAD_ATTR` with the method
flag, then the arguments left to right, then `CALL`; Python/bytecodes.c, as the 3.15.2 compiler
emits it for :486, :510 and :513-514). So `self.decode(data, self.errors)` is two steps: the load
`RX.decode`, which may run code (a property, a `__getattribute__` override), change the state or
fail, and answers the callable; then, after the arguments, that callable, fallible and effectful
with any answer. A rebinding of `self.decode` by code that runs during the arguments (an `exc.start`
override, an `__index__` hook) does not change the callable already loaded. `X.join` is split the
same way for a user `_empty_charbuffer`, whose `join` load runs before `self.linebuffer` is read. `self.read(...)` in `readline` is a parameter `R` (any override); `srReadCall` is the base
`read` bound to the two call shapes `readline` uses. `stream.read(...)` is `Hooks.method stream
"read" args`.

**Exceptions.** An exception is a `PyExc` (class and message). `RX.ude e` says whether `e` is an
instance of `UnicodeDecodeError` (subclasses included: the `except UnicodeDecodeError` test at :511
is `PyErr_GivenExceptionMatches`, a subtype test on the class). `exc.start` (:514) is the attribute
read `PyObject_GetAttr(exc, "start")`, resolved on the exception's class (`RX.start e`): when no
class in its MRO before `UnicodeDecodeError` defines `start` and `__getattribute__` is not
overridden, it is the `Py_T_PYSSIZET` member that `UnicodeDecodeError`'s own type carries
(`UnicodeError_members`, Objects/exceptions.c:3701-3702, in `_PyExc_UnicodeDecodeError`'s
`tp_members`, :3924; `PyMember_GetOne`
answers `PyLong_FromSsize_t` of the C field, Python/structmember.c:75-77), `StartAttr.member n`, an `int`; a
subclass that defines `start` (a class attribute, a property, any descriptor) or overrides
`__getattribute__` shadows it, `StartAttr.user g`, and the read runs `g`: any code, which may raise,
change `self` or the world, and answer any object (`None`, a `str`, an object with `__index__`).
The answer is then the stop bound of `data[:exc.start]`, converted by `sliceIdx`
(`_PyEval_SliceIndex`, Python/ceval.c:2948-2955, and `_PyEval_SliceIndexNotNone`, :2957-2979):
`None` is no bound (the whole of `data`), an `int` its value, an object with `__index__` the hook's answer or exception, any other builtin the
`TypeError` "slice indices must be integers or have an __index__ method".

**`bytearray` objects.** `bytearray` is mutable and `+=` extends it in place, so its identity is
modelled: the state holds a heap of `bytearray` objects (`RB.heap`, each its bytes and its count of
exported buffers), and a `bytearray` object is the reference `.obj a "bytearray"`. `__init__`'s
`self._empty_charbuffer = self.charbuffertype(); self.charbuffer = self._empty_charbuffer`
(codecs.py:450-451) makes the two attributes one object when `charbuffertype` is `bytearray`, as do
:530 and `line = self._empty_charbuffer` (:561); `self.charbuffer += newchars` (:523), `data += ...`
(:571), `line += data` (:573) and `lines[-1] += self.charbuffer` (:583) then mutate that object
(`iaddR`). Builtin operations that make a `bytearray` (slicing, `+`, `splitlines`, `join`) make a new
object; user code given a `bytearray` object gets the reference and may read or change it through
the state.

**Builtin operations** are computed with CPython's messages for `str`, `bytes`, `bytearray`, `int`,
`bool`, `None` and lists; user objects go to the hooks (`Hooks`, `RX`), with the operands
themselves. An instance of a `str` or
`bytes` subclass is a user object (`Val.obj`): its operators, methods, `len` and slicing dispatch
through its type, so they are hooks (a subclass that overrides nothing behaves as `str`), but two
places test the type itself and read the data without dispatch: `''.join` accepts an item that passes
`PyUnicode_Check` (subclasses included) and copies its characters (`RX.strSub`, no `__str__` call),
and `isinstance(data, str)` / `isinstance(data, bytes)` at :569-570 are true for subclass
instances, whose `endswith` is then a method call. `str`'s `splitlines` is the
reviewed `StrSearch.strSplitlines` (`STRINGLIB(splitlines)`, Objects/stringlib/split.h:335-389, with
the `Py_UNICODE_ISLINEBREAK` set \n \v \f \r \x1c \x1d \x1e \x85 U+2028 U+2029 and \r\n as one
break), `bytes`' is `bytesSplitlines` (\n, \r, \r\n).

Scope limits, besides those of `CodecsPyStream`: `self` has the six attributes above in its
`__dict__` (as `__init__` leaves them; a subclass that skips `__init__` or deletes one is out of
scope) and no property, `__getattr__` override or `__setattr__` for them; the list in
`self.linebuffer` is not shared with user code, which may rebind the attribute but does not change
that list in place (so a join over it never sees it change size, Objects/stringlib/join.h:98-102); a user object's `splitlines` answers a list;
`isinstance` at :569-570 runs no user code (no `__class__` property or `__getattribute__` override on
the object, no metaclass `__instancecheck__`, which `str` and `bytes` do not have); comparisons
involving an exact tuple go to the hook. Every `bytearray` object the reader, the world or a hook
answer holds is a heap reference (`Val.bytearray`, a value with no identity, stands for a fresh
object nothing else refers to). Releasing a buffer a user object gave (`RX.release`, then
`RX.unraisable` on its exception) gives back the `bytearray` export a view holds right after that
code: the `memoryview` a `__buffer__` answered is not kept alive by user code past the release (its
death at `Py_CLEAR(bw->mv)`, Objects/typeobject.c:11397, is where the export goes), and a
`__release_buffer__` does not release or re-export the `memoryview` it is given; a `__buffer__`
answering a `memoryview` of another object with a Python `__release_buffer__` (whose release would
run at that death) is out of scope.
-/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- A `bytearray` object: its bytes and its count of exported buffers (`ob_exports`,
Objects/bytearrayobject.c:69-86, :127-136): a `memoryview` user code holds raises it, and
`bytes.join`/`bytearray.join` raise it while they run. -/
structure BA where
  data : Bytes
  exports : Nat := 0

/-- The attributes of a `StreamReader` instance that `read` and `readline` use, and the
`bytearray` objects that exist (`heap`, by address): `bytearray` is mutable, so its identity is
modelled. A `bytearray` object is the value `.obj a "bytearray"` with `a` an address in `heap`
(`baAt`); every variable, attribute or list item holding it holds that reference, so `+=`, which
`bytearray` performs in place (`sq_inplace_concat`), is seen through every alias. -/
structure RB where
  stream : Val
  errors : Val
  bytebuffer : Val
  empty : Val
  charbuffer : Val
  linebuffer : Option (List Val)
  heap : List BA := []

abbrev RS (σ : Type) := RB × σ

/-- What `PyObject_GetBuffer(item, PyBUF_SIMPLE)` of a user object gives (`RX.buffer`): `bytes b`,
bytes that cannot change while the buffer is held (the storage of an immutable exporter, such as a
`memoryview` of a `bytes`); or `view a off len`, a view of `len` bytes from offset `off` of the
`bytearray` object at heap address `a`, read through its live storage: what a `bytearray` subclass
instance gives (`bytearray_getbuffer_lock_held`, Objects/bytearrayobject.c:69-86, its own object,
`off = 0` and `len` its size), or a `__buffer__` answering a `memoryview` of a `bytearray` (or of a
slice of one; `slot_bf_getbuffer`, Objects/typeobject.c:11418-11461, keeps that `memoryview` alive
in the buffer until the release, `bufferwrapper_releasebuf`, :11374-11399). The view holds one export of `a` from the request to the release;
the model counts it (`baInc` when the hook answers, `baDec` at the release), the hook's own changes
to the heap being its own. -/
inductive BufV where
  | bytes (b : Bytes)
  | view (a off len : Nat)

/-- How `exc.start` resolves on the exception's class: the C member on `UnicodeDecodeError`
(Objects/exceptions.c:3701-3702, :3924) holding `n`, or a user override whose read runs `get`. -/
inductive StartAttr (S : Type) where
  | member (n : Int)
  | user (get : PyS S Val)

/-- What user code does inside `read`/`readline`, beyond `Hooks`. -/
structure RX (S : Type) where
  /-- `self.decode`: the attribute load, run before the call's arguments; it answers the callable
  that the call `(data, errors)` then runs (any answer or exception). -/
  decode : PyS S (Val → Val → PyS S Val)
  /-- `isinstance(e, UnicodeDecodeError)` (subclasses included). -/
  ude : PyExc → Bool
  /-- What `e.start` resolves to on `e`'s class. -/
  start : PyExc → StartAttr S
  /-- `a op b` and the truth of its answer when a user object is involved. -/
  cmp : String → Val → Val → PyS S Bool
  /-- `len(v)` of a user object. -/
  len : Val → PyS S Nat
  /-- `v[:stop]` of a user object. -/
  sliceTo : Val → Val → PyS S Val
  /-- `a += b` when a user object or a tuple is involved. -/
  iadd : Val → Val → PyS S Val
  /-- `a *= b` of a user object. -/
  imul : Val → Val → PyS S Val
  /-- `v.splitlines(keepends=k)` of a user object (a list, by scope). -/
  splitlines : Val → Bool → PyS S (List Val)
  /-- `v.join` of a user object: the attribute load, answering the callable that then runs on the
  argument (a list `some items`, or `None`). -/
  join : Val → PyS S (Option (List Val) → PyS S Val)
  /-- `PyObject_GetBuffer(v, PyBUF_SIMPLE)` of a user object (a `__buffer__` method, or the
  buffer slot a `bytes`/`bytearray` subclass inherits): any code, then the buffer (`BufV`), or
  `none` (or an exception) when `v` exports none. -/
  buffer : Val → PyS S (Option BufV)
  /-- `PyBuffer_Release` of the buffer `r` that `buffer v` answered, as far as it runs Python code:
  `v`'s `__release_buffer__` called with a `memoryview` of `r` (fallible, any code; nothing for a
  class with no Python `__release_buffer__`). For a `__buffer__` answer the chain is
  `bufferwrapper_releasebuf` (Objects/typeobject.c:11374-11399): the `memoryview`'s own release
  (`memory_releasebuf`, `exports--`, no code, :11388), then, when the `memoryview` is not of `v`
  itself and `v`'s class has a Python `__release_buffer__`, `releasebuffer_call_python`
  (:11516-11572) with that same `memoryview` (:11526-11534, :11550-11551); for a `bytearray`-subclass
  instance with a Python `__release_buffer__` (`slot_bf_releasebuffer`, :11586-11590) the method gets
  a restricted `memoryview` of the buffer (:11535-11549), released after it (:11558-11566), and the
  base `bytearray_releasebuffer` runs after (`releasebuffer_maybe_call_super_unlocked`, :11463-11499; `releasebuffer_maybe_call_super`, :11501-11513). -/
  release : Val → BufV → PyS S Unit
  /-- `PyErr_FormatUnraisable` of an exception with its `err_msg` (`format_unraisable_v`,
  Python/errors.c:1672-1779): the `sys.unraisablehook` audit event (`sys.addaudithook` hooks,
  :1735), then `sys.unraisablehook` (:1747) or, when it is unset or `None`, the default hook writing
  to `sys.stderr` (:1769); any code, and an exception from any of them is written by the default
  hook and goes no further. -/
  unraisable : PyExc → String → PyS S Unit
  /-- For a user object: `some t` when it is an instance of a `str` subclass (`PyUnicode_Check`, a
  flag on its type, Include/unicodeobject.h:102-103), `t` its characters, which reading runs no code; `none`
  otherwise. Not consulted for `True`/`False`. -/
  strSub : Val → Option Str
  /-- For a user object: whether it is an instance of a `bytes` subclass. -/
  bytesSub : Val → Bool
  /-- For a user object, in a state: its size when it is an exact `list` (`Py_SIZE`) or an exact
  `dict` (`PyDict_Size`), `none` for any other object (Python/ceval.c:2414-2416; reading it runs no
  code). -/
  seqSize : Val → S → Option Nat

variable {σ : Type}

/-- `self.<attr>`. -/
def rget {α : Type} (f : RB → α) : PyS (RS σ) α := fun s => (s, .ok (f s.1))

/-- `self.<attr> = ...`. -/
def rset (f : RB → RB) : PyS (RS σ) Unit := fun s => ((f s.1, s.2), .ok ())

/-! ## `bytearray` objects -/

/-- The `bytearray` object `v` refers to: its address and its state. -/
def baAt (b : RB) (v : Val) : Option (Nat × BA) :=
  match v with
  | .obj a tp => if tp = "bytearray" then (b.heap[a]?).map fun x => (a, x) else none
  | _ => none

/-- What a builtin operation reads from `v`: a `bytearray` object's current bytes, any other value
as it is. -/
def deref (b : RB) (v : Val) : Val :=
  match baAt b v with
  | some (_, x) => .bytearray x.data
  | none => v

/-- The current bytes of the object at `a`. -/
def baData (b : RB) (a : Nat) : Bytes := ((b.heap[a]?).map (·.data)).getD []

/-- A new `bytearray` object holding `x` (no exports). -/
def newBA (x : Bytes) : PyS (RS σ) Val := fun s =>
  (({ s.1 with heap := s.1.heap ++ [{ data := x }] }, s.2), .ok (.obj s.1.heap.length "bytearray"))

/-- New `bytearray` objects, in order. -/
def newBAs : List Bytes → PyS (RS σ) (List Val)
  | [] => pure []
  | x :: xs => do let v ← newBA x; let vs ← newBAs xs; pure (v :: vs)

/-- A builtin operation's answer: a `bytearray` value is a new object. -/
def newObj (v : Val) : PyS (RS σ) Val :=
  match v with
  | .bytearray x => newBA x
  | v => pure v

/-- The object at `a` changed by `f`. -/
def baMod (a : Nat) (f : BA → BA) (s : RS σ) : RS σ :=
  match s.1.heap[a]? with
  | some x => ({ s.1 with heap := s.1.heap.set a (f x) }, s.2)
  | none => s

/-- `PyObject_GetBuffer` / `PyBuffer_Release` on the object at `a`: `ob_exports` up, down
(Objects/bytearrayobject.c:84, :103). -/
def baInc (a : Nat) (s : RS σ) : RS σ := baMod a (fun x => { x with exports := x.exports + 1 }) s
def baDec (a : Nat) (s : RS σ) : RS σ := baMod a (fun x => { x with exports := x.exports - 1 }) s

/-- The `BufferError` of resizing an exported `bytearray` (`_canresize`,
Objects/bytearrayobject.c:127-136). -/
def bufErr : PyExc := .named "BufferError" "Existing exports of data: object cannot be re-sized"

/-! ## Builtin operations -/

/-- The integer value of an `int` or a `bool` (`True` and `False` are `int`s). -/
def intOf : Val → Option Int
  | .int n => some n
  | .obj 1 "bool" => some 1
  | .obj 0 "bool" => some 0
  | _ => none

/-- A user object other than `True`/`False`. -/
def plainUser (v : Val) : Bool := userV v && (intOf v).isNone

def isTup : Val → Bool
  | .tuple _ _ _ => true
  | _ => false

/-- `x op y` on two ints. -/
def cmpInt (op : String) (x y : Int) : Bool :=
  match op with
  | "<" => decide (x < y)
  | "<=" => decide (x ≤ y)
  | ">" => decide (y < x)
  | ">=" => decide (y ≤ x)
  | _ => false

/-- `a op b` for an ordering `op`, used where one operand is an `int` (`chars < 0`, `chars >= 0`,
`size < 0`, `len(...) >= chars`, `readsize < 8000`): two ints compare (`long_richcompare`); a user
object or a tuple decides through the hook, which gets the operands themselves; any other builtin
(a `bytearray` object included) has no ordering against an `int`, and `PyObject_RichCompare` raises
(`do_richcompare`, Objects/object.c:1049-1094, message :1086-1090). -/
def cmpR (X : RX (RS σ)) (op : String) (a b : Val) : PyS (RS σ) Bool := fun s =>
  let a' := deref s.1 a
  let b' := deref s.1 b
  match intOf a', intOf b' with
  | some x, some y => (s, .ok (cmpInt op x y))
  | _, _ =>
    if plainUser a' || plainUser b' || isTup a' || isTup b' then X.cmp op a b s
    else (s, .error (.typeError
      s!"'{op}' not supported between instances of '{a'.tpCut 100}' and '{b'.tpCut 100}'"))

/-- `a != b` (:594): `str`/`str` and bytes-like pairs (a `bytearray` object's current bytes) by
content, ints by value, a user object or a tuple through the hook (given the operands themselves),
and any other pair by identity (`object.__ne__`), which for these values is "different" except
`None` and `None` and an object and itself. -/
def neR (X : RX (RS σ)) (a b : Val) : PyS (RS σ) Bool := fun s =>
  let a' := deref s.1 a
  let b' := deref s.1 b
  match a', b' with
  | .str x, .str y => (s, .ok (x != y))
  | .bytes x, .bytes y | .bytes x, .bytearray y | .bytearray x, .bytes y
  | .bytearray x, .bytearray y => (s, .ok (x != y))
  | _, _ =>
    match intOf a', intOf b' with
    | some x, some y => (s, .ok (x != y))
    | _, _ =>
      if plainUser a' || plainUser b' || isTup a' || isTup b' then X.cmp "!=" a b s
      else (s, .ok !(a.is b))

/-- `len(v)` (`PyObject_Size`) of a value. -/
def lenV (X : RX (RS σ)) (v : Val) : PyS (RS σ) Nat :=
  match v with
  | .str s | .bytes s | .bytearray s => pure s.length
  | .tuple _ items true => pure items.length
  | .none | .int _ => PyS.raise' (.typeError s!"object of type '{v.tpName}' has no len()")
  | v => if (intOf v).isSome then PyS.raise' (.typeError "object of type 'bool' has no len()")
         else X.len v

/-- `len(v)`: a `bytearray` object's current size (`bytearray_length`,
Objects/bytearrayobject.c:394-398). -/
def lenR (X : RX (RS σ)) (v : Val) : PyS (RS σ) Nat := fun s => lenV X (deref s.1 v) s

/-- `bool(v)`: a `bytearray` object is true when non-empty. -/
def truthR (H : Hooks (RS σ)) (v : Val) : PyS (RS σ) Bool := fun s => truthV H (deref s.1 v) s

/-- `_PyEval_SliceIndex` of a slice bound: a `bytearray` object has no `__index__`. -/
def sliceIdxR (H : Hooks (RS σ)) (v : Val) : PyS (RS σ) (Option Int) := fun s =>
  sliceIdx H (deref s.1 v) s

/-- Where `seq[:stop]` ends in a sequence of length `len` (`PySlice_AdjustIndices`, step 1). -/
def stopOf (stop : Option Int) (len : Nat) : Nat :=
  match stop with
  | none => len
  | some n => if n < 0 then (n + len).toNat else min n.toNat len

/-- The current bytes of the object at `a`, read now. -/
def baRead (a : Nat) : PyS (RS σ) Bytes := fun s => (s, .ok (baData s.1 a))

/-- `v[:stop]`: `BINARY_SLICE` (Python/bytecodes.c:1079-1106): `str` through
`_PyUnicode_BinarySlice`, any other type through `PySlice_New` and `mp_subscript`. The stop bound
goes through `_PyEval_SliceIndex` (`sliceIdxR`) first; a `bytearray` object's bytes are read after
it (`bytearray_subscript_lock_held`, Objects/bytearrayobject.c:550-564: `PySlice_Unpack` at :553, whose
`__index__` may run code, then the size at :556 and the copy at :562-563) into a new `bytearray`. -/
def sliceToR (H : Hooks (RS σ)) (X : RX (RS σ)) (v stop : Val) : PyS (RS σ) Val := fun s =>
  match baAt s.1 v with
  | some (a, _) =>
    (do let i ← sliceIdxR H stop; let x ← baRead a; newBA (x.take (stopOf i x.length))) s
  | none =>
    match v with
    | .str t => (do let i ← sliceIdxR H stop; pure (Val.str (t.take (stopOf i t.length)))) s
    | .bytes t => (do let i ← sliceIdxR H stop; pure (Val.bytes (t.take (stopOf i t.length)))) s
    | .bytearray t => (do let i ← sliceIdxR H stop; newBA (t.take (stopOf i t.length))) s
    | .none | .int _ => (s, .error (.typeError s!"'{v.tpName}' object is not subscriptable"))
    | v => X.sliceTo v stop s

/-- `v[start:]`, as `sliceToR`. -/
def sliceFromR (H : Hooks (RS σ)) (v start : Val) : PyS (RS σ) Val := fun s =>
  match baAt s.1 v with
  | some (a, _) =>
    (do let i ← sliceIdxR H start; let x ← baRead a; newBA (x.drop (startOf i x.length))) s
  | none =>
    match v with
    | .str t => (do let i ← sliceIdxR H start; pure (Val.str (t.drop (startOf i t.length)))) s
    | .bytes t => (do let i ← sliceIdxR H start; pure (Val.bytes (t.drop (startOf i t.length)))) s
    | .bytearray t => (do let i ← sliceIdxR H start; newBA (t.drop (startOf i t.length))) s
    | .none | .int _ => (s, .error (.typeError s!"'{v.tpName}' object is not subscriptable"))
    | v => H.slice v start s

/-- `a + b`: a user object or a tuple goes to the hook with the operands themselves; otherwise
`addV` on what they hold (`bytes + bytearray` is `bytes`; `bytearray + bytes-like` a new
`bytearray`, `PyByteArray_Concat`, Objects/bytearrayobject.c:355-390). -/
def addR (H : Hooks (RS σ)) (a b : Val) : PyS (RS σ) Val := fun s =>
  let a' := deref s.1 a
  let b' := deref s.1 b
  if userV a' || userV b' || isTup a' || isTup b' then H.add a b s
  else (do let r ← addV H a' b'; newObj r) s

/-- `a += b` (`PyNumber_InPlaceAdd`) on values: `str` concatenation (`PyUnicode_Append`), `bytes`
through `sq_concat`, ints; anything else the "+=" `TypeError`. -/
def iaddV (X : RX (RS σ)) (a b : Val) : PyS (RS σ) Val :=
  if userV a || userV b || isTup a || isTup b then X.iadd a b else
  match a, b with
  | .str x, .str y => pure (.str (x ++ y))
  | .str _, _ => PyS.raise' (.typeError s!"can only concatenate str (not \"{b.tpName}\") to str")
  | .bytes x, .bytes y | .bytes x, .bytearray y => pure (.bytes (x ++ y))
  | .bytes _, _ => PyS.raise' (.typeError s!"can't concat {b.tpName} to bytes")
  | .bytearray x, .bytes y | .bytearray x, .bytearray y => pure (.bytearray (x ++ y))
  | .bytearray _, _ => PyS.raise' (.typeError s!"can't concat {b.tpName} to bytearray")
  | .int x, .int y => pure (.int (x + y))
  | _, _ => PyS.raise' (.typeError
      s!"unsupported operand type(s) for +=: '{a.tpName}' and '{b.tpName}'")

/-- `a += b`: a user object or a tuple goes to the hook with the operands themselves (a user
`__iadd__` may mutate and answer `a`, or answer another object). A `bytearray` object `a` is
extended in place and is the answer (`bytearray_iconcat_lock_held`,
Objects/bytearrayobject.c:401-427): `b`'s buffer is requested first (a bytes-like; otherwise
"can't concat T to bytearray"), which exports `a` when `b` is `a`; an empty `b` leaves `a`
unchanged (`bytearray_resize_lock_held` returns at :287-289, before the export check at :290); otherwise
`a` must have no exports (`_canresize`, :127-136, `BufferError`), and its bytes become `x ++ y`, `y`
read before the store (so `a += a` with `a` non-empty raises). Any other pair is `iaddV` on what
the operands hold, a `bytearray` answer a new object. -/
def iaddR (X : RX (RS σ)) (a b : Val) : PyS (RS σ) Val := fun s =>
  let a' := deref s.1 a
  let b' := deref s.1 b
  if userV a' || userV b' || isTup a' || isTup b' then X.iadd a b s else
  match baAt s.1 a with
  | some (p, x) =>
    match b' with
    | .bytes y | .bytearray y =>
      if y.isEmpty then (s, .ok a)
      else if 0 < x.exports + (if a.is b then 1 else 0) then (s, .error bufErr)
      else (baMod p (fun z => { z with data := x.data ++ y }) s, .ok a)
    | _ => (s, .error (.typeError s!"can't concat {b'.tpCut 100} to bytearray"))
  | none => (do let r ← iaddV X a' b'; newObj r) s

/-- `readsize *= 2` (:609) on values. -/
def imulV (X : RX (RS σ)) (v : Val) : PyS (RS σ) Val :=
  match v with
  | .int n => pure (.int (n * 2))
  | .str s => pure (.str (s ++ s))
  | .bytes b => pure (.bytes (b ++ b))
  | .bytearray b => pure (.bytearray (b ++ b))
  | .none => PyS.raise' (.typeError "unsupported operand type(s) for *=: 'NoneType' and 'int'")
  | v => X.imul v (.int 2)

/-- `readsize *= 2`: a `bytearray` object repeats in place (`bytearray_irepeat_lock_held`,
Objects/bytearrayobject.c:472-496: a resize, refused while exported unless the size stays). -/
def imulR (X : RX (RS σ)) (v : Val) : PyS (RS σ) Val := fun s =>
  match baAt s.1 v with
  | some (p, x) =>
    if x.data.isEmpty then (s, .ok v)
    else if 0 < x.exports then (s, .error bufErr)
    else (baMod p (fun z => { z with data := x.data ++ x.data }) s, .ok v)
  | none => (do let r ← imulV X v; newObj r) s

/-- `v.splitlines(keepends=k)`: `str.splitlines` (`unicode_splitlines_impl`,
Objects/unicodeobject.c:13107-13112, → `PyUnicode_Splitlines`, :10299-10332), `bytes.splitlines`
(`stringlib_splitlines`, Objects/bytesobject.c:2594-2602), `bytearray.splitlines`
(Objects/bytearrayobject.c:2675-2682) on the object's current bytes, each line a new `bytearray`;
a user object's answer; `None`, `int` and tuples have no such attribute. -/
def splitR (X : RX (RS σ)) (v : Val) (keep : Bool) : PyS (RS σ) (List Val) := fun s =>
  match baAt s.1 v with
  | some (_, x) => newBAs (StrSearch.bytesSplitlines x.data keep) s
  | none =>
    match v with
    | .str x => (s, .ok ((StrSearch.strSplitlines x keep).map .str))
    | .bytes x => (s, .ok ((StrSearch.bytesSplitlines x keep).map .bytes))
    | .bytearray x => newBAs (StrSearch.bytesSplitlines x keep) s
    | .none | .int _ | .tuple _ _ true => (s, .error (attrMissing v.tpName "splitlines"))
    | v => X.splitlines v keep s

/-- `lst[0]` of a list. -/
def item0L : List Val → PyS (RS σ) Val
  | [] => PyS.raise' (.indexError "list index out of range")
  | x :: _ => pure x

/-- `PyObject_GetBuffer` of a user object, its exception discarded (Objects/stringlib/join.h:65-72
replace it with their own `TypeError`; `PyErr_Format` clears the pending one). -/
def bufTry (X : RX (RS σ)) (v : Val) : PyS (RS σ) (Option BufV) := fun s =>
  match X.buffer v s with
  | (s1, .ok r) => (s1, .ok r)
  | (s1, .error _) => (s1, .ok none)

/-- A buffer `bytes_join` holds (`buffers[i]`, Objects/stringlib/join.h:18-20): `val b`, bytes that
cannot change (an exact `bytes` item's own storage, taken without a buffer request on the fast path
:55-60, whose release runs nothing); `view a off len`, `len` bytes from `off` of the `bytearray`
object at `a` (an exact `bytearray` item's own buffer, released by `bytearray_releasebuffer`, no
code), copied through the live pointer at :120-139; `user v r`, the buffer `r` a user object `v`
answered (`RX.buffer`), whose release runs `RX.release v r`. -/
inductive JB where
  | val (b : Bytes)
  | view (a off len : Nat)
  | user (v : Val) (r : BufV)

/-- `buffers[i].len`, fixed when the buffer is taken (join.h:59, :83). -/
def JB.len : JB → Nat
  | .val b => b.length
  | .view _ _ n => n
  | .user _ (.bytes b) => b.length
  | .user _ (.view _ _ n) => n

/-- `PY_SSIZE_T_MAX`. -/
def ssizeMaxJ : Nat := 2 ^ 63 - 1

/-- The `OverflowError` of join.h:85-86 and :92-93. -/
def joinTooLong : PyExc := .named "OverflowError" "join() result is too long"

/-- The `TypeError` of join.h:67-70 for item `i`. -/
def joinItemErr (i : Nat) (v : Val) : PyExc :=
  .typeError s!"sequence item {i}: expected a bytes-like object, {String.ofList (cutUtf8 80 v.tpName.toList)} found"

/-- One item of the pre-pass (join.h:54-81): an exact `bytes` is taken as is (:55-60, no buffer
request, no code); any other item goes through `PyObject_GetBuffer` (:64-65): a `bytearray` object's
own `bytearray_getbuffer_lock_held` (Objects/bytearrayobject.c:69-86: a view of its whole current
storage, `ob_exports` up at :84), a user object's hook (`bufTry`: a view it answers is counted as
exported, `BufV`), and any other builtin (`str`, `int`, `None`, a tuple, `True`/`False`) has no
buffer; a failure raises the `TypeError` of join.h:66-71 in the state the request left. -/
def bjItem (X : RX (RS σ)) (i : Nat) (v : Val) : PyS (RS σ) JB := fun s =>
  match baAt s.1 v with
  | some (a, x) => (baInc a s, .ok (.view a 0 x.data.length))
  | none =>
    match v with
    | .bytes b => (s, .ok (.val b))
    | .bytearray b => (s, .ok (.val b))
    | .obj _ _ | .tuple _ _ false =>
      if (intOf v).isSome then (s, .error (joinItemErr i v)) else
      match bufTry X v s with
      | (s1, .ok (some (.bytes b))) => (s1, .ok (.user v (.bytes b)))
      | (s1, .ok (some (.view a off len))) => (baInc a s1, .ok (.user v (.view a off len)))
      | (s1, _) => (s1, .error (joinItemErr i v))
    | _ => (s, .error (joinItemErr i v))

/-- The pre-pass loop of `STRINGLIB(bytes_join_lock_held)` (Objects/stringlib/join.h:52-103) from
item `i`, `sz` the size so far, `acc` the buffers taken (items `0 .. i-1`, `nbufs = i`): take item
`i` (`bjItem`; on failure stop with `acc`, :71 before :82); it now counts for the cleanup (`nbufs =
i + 1`, :82); then `itemlen > PY_SSIZE_T_MAX - sz` (:84-88) and, from the second item on,
`seplen > PY_SSIZE_T_MAX - sz` after adding it (:90-97) stop with `OverflowError`. Answers the
buffers taken and the error that stopped it, if any. -/
def bjPre (X : RX (RS σ)) (seplen : Nat) : Nat → Nat → List JB → List Val →
    RS σ → RS σ × (List JB × Option PyExc)
  | _, _, acc, [], s => (s, (acc, none))
  | i, sz, acc, v :: rest, s =>
    match bjItem X i v s with
    | (s1, .error e) => (s1, (acc, some e))
    | (s1, .ok j) =>
      if ssizeMaxJ - sz < j.len then (s1, (acc ++ [j], some joinTooLong)) else
      if i ≠ 0 ∧ ssizeMaxJ - (sz + j.len) < seplen then (s1, (acc ++ [j], some joinTooLong)) else
      bjPre X seplen (i + 1) (if i = 0 then sz + j.len else sz + j.len + seplen) (acc ++ [j]) rest s1

/-- What the copy reads from a buffer (join.h:121-123, :135-137): `memcpy` of `len` bytes from the
pointer taken, so a `bytearray` view gives the object's bytes as they are at the copy, after every
later item's buffer request ran. -/
def jbRead (b : RB) : JB → Bytes
  | .val x => x
  | .view a off len => ((baData b a).drop off).take len
  | .user _ (.bytes x) => x
  | .user _ (.view a off len) => ((baData b a).drop off).take len

/-- The copy (join.h:110-140). -/
def bjCopy (r : List JB) (b : RB) : List Bytes := r.map (jbRead b)

/-- The `err_msg` of `releasebuffer_call_python`'s report (Objects/typeobject.c:11553), with the
class's `tp_name` uncut (`%s`). -/
def relMsg (v : Val) : String := "Exception ignored in __release_buffer__ of " ++ v.tpName

/-- The Python part of `PyBuffer_Release` of a user object's buffer: `__release_buffer__` runs
(`RX.release`); its exception is passed to `sys.unraisablehook` (`PyErr_FormatUnraisable`,
Objects/typeobject.c:11552-11554), whose own exception goes no further, and nothing is raised (the
slot returns `void`; an exception already pending, the join's on the error path, is stashed at
:11522 and restored at :11571). Every state change stays. -/
def relCall (X : RX (RS σ)) (v : Val) (r : BufV) (s : RS σ) : RS σ :=
  match X.release v r s with
  | (s1, .ok _) => s1
  | (s1, .error e) => (X.unraisable e (relMsg v) s1).1

/-- The release loop (join.h:148-150, reached from both `error:` and `done:`), in buffer order:
`PyBuffer_Release` of every buffer taken. An exact `bytes` runs nothing; an exact `bytearray`'s
export is given back (`bytearray_releasebuffer`, Objects/bytearrayobject.c:98-106, `ob_exports--`
at :103); a user object's buffer runs `relCall`, and then, for a view of a `bytearray`, that export
is given back (after the method: the base `bytearray_releasebuffer` at typeobject.c:11589 for a
`bytearray`-subclass instance, the `memoryview`'s death at `Py_CLEAR(bw->mv)`, :11397, for a
`__buffer__` answer). -/
def bjRel (X : RX (RS σ)) (r : List JB) (s : RS σ) : RS σ :=
  r.foldl (fun s j => match j with
    | .view a _ _ => baDec a s
    | .val _ => s
    | .user v (.bytes b) => relCall X v (.bytes b) s
    | .user v (.view a off len) => baDec a (relCall X v (.view a off len) s)) s

/-- `STRINGLIB(bytes_join_lock_held)(sep, seq)` (Objects/stringlib/join.h:7-154) over a list's
items: the pre-pass with `seplen` (read at :11, when the call starts), then on success the copy, the
separator's `seplen` bytes read at the copy by `sepAt` (`memcpy(p, sepstr, seplen)`, :132), and the
release (`bjRel`, after the copy, so a user object's `__release_buffer__` sees the copy done and
its changes are kept); on failure the release and the error, which the release leaves pending. An empty list gives empty bytes (:26-28, the same
bytes); a single exact `bytes` item with a `bytes` separator is returned itself (:30-35, the same
bytes, there being nothing to add); the allocation of the result (:106) cannot fail in the model. -/
def bjoin (X : RX (RS σ)) (seplen : Nat) (sepAt : RB → Bytes) (items : List Val) :
    RS σ → RS σ × Py Bytes := fun s =>
  match bjPre X seplen 0 0 [] items s with
  | (s1, (bufs, some e)) => (bjRel X bufs s1, .error e)
  | (s1, (bufs, none)) => (bjRel X bufs s1, .ok ((sepAt s1.1).intercalate (bjCopy bufs s1.1)))

/-- An item as `_PyUnicode_JoinArray` sees it: `PyUnicode_Check` (Objects/unicodeobject.c:10116),
true for a `str` and for an instance of a `str` subclass, whose characters are then copied
(`PyUnicode_GET_LENGTH`, :10123, and the copy loops of :10157-10199; no method
runs); `none` for anything else. -/
def strItem (X : RX (RS σ)) (v : Val) : Option Str :=
  match v with
  | .str x => some x
  | .obj _ _ => if (intOf v).isSome then none else X.strSub v
  | _ => none

/-- `strItem`, a `bytearray` object being no `str`. -/
def strItemR (X : RX (RS σ)) (b : RB) (v : Val) : Option Str :=
  match baAt b v with
  | some _ => none
  | none => strItem X v

/-- The items of `''.join(list)` (`PyUnicode_Join`, Objects/unicodeobject.c:10020-10042, then
`_PyUnicode_JoinArray`, :10045-10209): each must pass `PyUnicode_Check` (:10116-10121). -/
def strJoinR (X : RX (RS σ)) (b : RB) : Nat → List Val → Py (List Str)
  | _, [] => .ok []
  | i, v :: rest => match strItemR X b v with
    | some x => do let r ← strJoinR X b (i + 1) rest; pure (x :: r)
    | none => .error (.typeError
      s!"sequence item {i}: expected str instance, {String.ofList (cutUtf8 80 v.tpName.toList)} found")

/-- `sep.join(arg)`: the callee `sep.join` is loaded first (for `str`/`bytes`/`bytearray` a builtin
method, no code runs; `None`, `int` and tuples have none, and the `AttributeError` comes before
`arg` is evaluated; a user object's load is the hook), then `arg` is evaluated (a list `some items`,
or `None`), then the call: no iteration protocol runs over a list, and `None` is no iterable
(`PySequence_Fast`'s "can only join an iterable", Objects/unicodeobject.c:10027-10030 and
Objects/stringlib/join.h:161-164). `bytes.join` and `bytearray.join` over a list are `bjoin`
(`STRINGLIB(bytes_join)`, join.h:156-172): every item's buffer is taken first, then the bytes are
copied through the buffers, then released (a user object's `__release_buffer__` running then,
its exception going to `sys.unraisablehook`), so an item's `bytearray` storage changed in place by a
later item's `__buffer__` is copied as changed, and resizing it there raises `BufferError` inside
that request (which becomes the "expected a bytes-like object" `TypeError`). A `bytearray`
separator object is exported while the join runs (`bytearray_join_impl`,
Objects/bytearrayobject.c:2630-2639, :2635-2637), its size read when the join starts and its bytes
at the copy, and the answer is a new `bytearray`. The list is the one `arg` answered, read as it
was then (by scope, no code changes it in place). -/
def joinR (X : RX (RS σ)) (sep : Val) (arg : PyS (RS σ) (Option (List Val))) : PyS (RS σ) Val :=
  fun s =>
  match baAt s.1 sep with
  | some (a, _) =>
    match arg s with
    | (s1, .ok (some items)) =>
      let seplen := (baData s1.1 a).length
      match bjoin X seplen (fun b => (baData b a).take seplen) items (baInc a s1) with
      | (s2, .ok r) => newBA r (baDec a s2)
      | (s2, .error e) => (baDec a s2, .error e)
    | (s1, .ok none) => (s1, .error (.typeError "can only join an iterable"))
    | (s1, .error e) => (s1, .error e)
  | none =>
    match sep with
    | .str t =>
      match arg s with
      | (s1, .ok (some items)) => match strJoinR X s1.1 0 items with
        | .ok xs => (s1, .ok (.str (t.intercalate xs)))
        | .error e => (s1, .error e)
      | (s1, .ok none) => (s1, .error (.typeError "can only join an iterable"))
      | (s1, .error e) => (s1, .error e)
    | .bytes t =>
      match arg s with
      | (s1, .ok (some items)) =>
        match bjoin X t.length (fun _ => t) items s1 with
        | (s2, .ok r) => (s2, .ok (.bytes r))
        | (s2, .error e) => (s2, .error e)
      | (s1, .ok none) => (s1, .error (.typeError "can only join an iterable"))
      | (s1, .error e) => (s1, .error e)
    | .bytearray t =>
      match arg s with
      | (s1, .ok (some items)) =>
        match bjoin X t.length (fun _ => t) items s1 with
        | (s2, .ok r) => newBA r s2
        | (s2, .error e) => (s2, .error e)
      | (s1, .ok none) => (s1, .error (.typeError "can only join an iterable"))
      | (s1, .error e) => (s1, .error e)
    | .none | .int _ | .tuple _ _ true => (s, .error (attrMissing sep.tpName "join"))
    | v => (do let f ← X.join v; let a ← arg; f a) s

/-- `(isinstance(data, str) and data.endswith("\r")) or (isinstance(data, bytes) and
data.endswith(b"\r"))` (:569-570) on a value: for a `str`/`bytes` the builtin `endswith`; for an
instance of a `str` (or `bytes`) subclass the method call `data.endswith("\r")` (`b"\r"`), any answer,
whose truth is tested once (a false answer goes on to `isinstance(data, bytes)`, false for a `str`
subclass and vice versa); anything else (a `bytearray`) is neither. -/
def endsCR (H : Hooks (RS σ)) (X : RX (RS σ)) (data : Val) : PyS (RS σ) Bool :=
  match data with
  | .str s => pure (s.getLast? == some 13)
  | .bytes b => pure (b.getLast? == some 13)
  | .obj _ _ =>
    if (intOf data).isSome then pure false
    else if (X.strSub data).isSome then do
      let r ← H.method data "endswith" [.str [13]]
      truthV H r
    else if X.bytesSub data then do
      let r ← H.method data "endswith" [.bytes [13]]
      truthV H r
    else pure false
  | _ => pure false

/-- The `\r` test on `data`: a `bytearray` object is neither a `str` nor a `bytes`. -/
def endsR (H : Hooks (RS σ)) (X : RX (RS σ)) (data : Val) : PyS (RS σ) Bool := fun s =>
  endsCR H X (deref s.1 data) s

/-- `%.200s` of a type's `tp_name` in `PyErr_Format` (`unicode_fromformat_write_utf8`,
Objects/unicodeobject.c:2623-2661): at most 200 bytes of its UTF-8, an incomplete sequence at the
cut dropped (a `tp_name` is valid UTF-8). -/
def tp200 (v : Val) : String := String.ofList (cutUtf8 200 v.tpName.toList)

/-- `iter(v)` inside unpacking, Python/ceval.c:2368-2378: a `TypeError` from an object whose type
has no `__iter__` and is no sequence becomes "cannot unpack non-iterable %.200s object". -/
def unpackIterR (H : Hooks (RS σ)) (v : Val) : PyS (RS σ) Itr := fun s =>
  match iterV H v s with
  | (s', .error (.typeError m)) =>
    (s', .error (.typeError (if H.noIter v then s!"cannot unpack non-iterable {tp200 v} object" else m)))
  | r => r

/-- The third item exists (Python/ceval.c:2403-2428): for an exact `list`, `tuple` or `dict` whose
size (read then) exceeds 2, "too many values to unpack (expected 2, got N)"; otherwise "(expected
2)". A `bytearray`, `str` or `bytes` is none of these types. -/
def tooMany (X : RX (RS σ)) (v : Val) : PyS (RS σ) (Val × Val) := fun s =>
  let ll : Option Nat := match v with
    | .tuple _ items true => some items.length
    | .obj _ _ | .tuple _ _ false => if (intOf v).isSome then none else X.seqSize v s
    | _ => none
  match ll with
  | some n =>
    if 2 < n then (s, .error (.valueError s!"too many values to unpack (expected 2, got {n})"))
    else (s, .error (.valueError "too many values to unpack (expected 2)"))
  | none => (s, .error (.valueError "too many values to unpack (expected 2)"))

/-- `a, b = v`: `UNPACK_SEQUENCE 2`. An exact tuple's size decides directly (two items, else "not
enough values … got k" / "too many values … got k"); `None` and ints are not iterable; anything
else goes through `_PyEval_UnpackIterableStackRef`, Python/ceval.c:2358-2428: `iter(v)`, two
`next`s, then a third, whose item means too many values (`tooMany`). A `bytearray` object iterates
its current bytes as ints (`bytearrayiter_next`, Objects/bytearrayobject.c:3042-3074; no code runs
between the `next`s). -/
def unpack2R (H : Hooks (RS σ)) (X : RX (RS σ)) (v : Val) : PyS (RS σ) (Val × Val) := fun s =>
  let v' := deref s.1 v
  match v' with
  | .tuple _ [a, b] true => (s, .ok (a, b))
  | .tuple _ items true =>
    if items.length < 2 then
      (s, .error (.valueError s!"not enough values to unpack (expected 2, got {items.length})"))
    else (s, .error (.valueError s!"too many values to unpack (expected 2, got {items.length})"))
  | .none | .int _ => (s, .error (.typeError s!"cannot unpack non-iterable {tp200 v'} object"))
  | _ => (do
    let it ← unpackIterR H v'
    match ← nextI H it with
    | none => PyS.raise' (.valueError "not enough values to unpack (expected 2, got 0)")
    | some (a, it) =>
      match ← nextI H it with
      | none => PyS.raise' (.valueError "not enough values to unpack (expected 2, got 1)")
      | some (b, it) =>
        match ← nextI H it with
        | none => pure (a, b)
        | some _ => tooMany X v') s

/-! ## StreamReader.read, codecs.py:457-535 -/

/-- `exc.start` (:514): the member's `int`, or the override's code and answer. -/
def readStart (X : RX (RS σ)) (exc : PyExc) : PyS (RS σ) Val :=
  match X.start exc with
  | .member n => pure (.int n)
  | .user g => g

/-- `self.decode(data, self.errors)` and the unpacking into `newchars, decodedbytes` (:510): the
load of `self.decode`, then `self.errors`, then the call. -/
def decodeTry (H : Hooks (RS σ)) (X : RX (RS σ)) (data : Val) : PyS (RS σ) (Val × Val) := do
  let dec ← X.decode
  let e ← rget (·.errors)
  let r ← dec data e
  unpack2R H X r

/-- The `try`/`except UnicodeDecodeError` at :509-519. -/
def decodeStep (H : Hooks (RS σ)) (X : RX (RS σ)) (data firstline : Val) :
    PyS (RS σ) (Val × Val) := fun s =>
  match decodeTry H X data s with
  | (s1, .ok p) => (s1, .ok p)
  | (s1, .error exc) =>
    if !X.ude exc then (s1, .error exc) else
      (do
        -- :512
        if ← truthR H firstline then
          -- :513-514: `self.decode(data[:exc.start], self.errors)`: the load of `self.decode`,
          -- then `exc.start`, the slice, `self.errors`, the call, the unpacking
          let dec ← X.decode
          let st ← readStart X exc
          let d ← sliceToR H X data st
          let e ← rget (·.errors)
          let r ← dec d e
          let p ← unpack2R H X r
          -- :515-517
          let lines ← splitR X p.1 true
          if lines.length ≤ 1 then PyS.raise' exc else pure p
        else PyS.raise' exc) s1

/-- `if chars >= 0: if len(self.charbuffer) >= chars: break` (:497-499). -/
def readFull (X : RX (RS σ)) (chars : Val) : PyS (RS σ) Bool := do
  if ← cmpR X ">=" chars (.int 0) then
    let cb ← rget (·.charbuffer)
    let n ← lenR X cb
    cmpR X ">=" (.int n) chars
  else pure false

/-- `if size < 0: newdata = self.stream.read() else: newdata = self.stream.read(size)` (:501-504). -/
def readNew (H : Hooks (RS σ)) (X : RX (RS σ)) (size : Val) : PyS (RS σ) Val := do
  if ← cmpR X "<" size (.int 0) then
    let st ← rget (·.stream)
    H.method st "read" []
  else
    let st ← rget (·.stream)
    H.method st "read" [size]

/-- The `while True:` loop of :495-526; `fuel` bounds the iterations. -/
def readLoop (H : Hooks (RS σ)) (X : RX (RS σ)) (size chars firstline : Val) :
    Nat → PyS (RS σ) Unit
  | 0 => PyS.raise' .modelFuel
  | fuel + 1 => do
    if ← readFull X chars then pure () else
    let newdata ← readNew H X size
    -- :506-508
    let bb ← rget (·.bytebuffer)
    let data ← addR H bb newdata
    if !(← truthR H data) then pure () else
    -- :509-519
    let p ← decodeStep H X data firstline
    -- :521
    let rest ← sliceFromR H data p.2
    rset fun r => { r with bytebuffer := rest }
    -- :523
    let cb ← rget (·.charbuffer)
    let cb' ← iaddR X cb p.1
    rset fun r => { r with charbuffer := cb' }
    -- :525-526
    if !(← truthR H newdata) then pure () else
    readLoop H X size chars firstline fuel

/-- `if self.linebuffer: self.charbuffer = self._empty_charbuffer.join(self.linebuffer);
self.linebuffer = None` (:485-487). -/
def readMerge (X : RX (RS σ)) : PyS (RS σ) Unit := do
  match ← rget (·.linebuffer) with
  | some (_ :: _) =>
    -- `self._empty_charbuffer.join`, then `self.linebuffer` read again as the argument
    let e ← rget (·.empty)
    let j ← joinR X e (rget (·.linebuffer))
    rset fun r => { r with charbuffer := j }
    rset fun r => { r with linebuffer := none }
  | _ => pure ()

/-- The result at :527-534. -/
def readResult (H : Hooks (RS σ)) (X : RX (RS σ)) (chars : Val) : PyS (RS σ) Val := do
  if ← cmpR X "<" chars (.int 0) then
    let r ← rget (·.charbuffer)
    let e ← rget (·.empty)
    rset fun b => { b with charbuffer := e }
    pure r
  else
    let cb ← rget (·.charbuffer)
    let r ← sliceToR H X cb chars
    let cb2 ← rget (·.charbuffer)
    let rest ← sliceFromR H cb2 chars
    rset fun b => { b with charbuffer := rest }
    pure r

/-- `StreamReader.read(self, size, chars, firstline)`, codecs.py:457-535. -/
def srRead (H : Hooks (RS σ)) (X : RX (RS σ)) (fuel : Nat) (size chars firstline : Val) :
    PyS (RS σ) Val := do
  readMerge X
  -- :489-492
  let chars ← if ← cmpR X "<" chars (.int 0) then pure size else pure chars
  readLoop H X size chars firstline fuel
  readResult H X chars

/-- The two calls `readline` makes to `self.read`: `self.read(readsize, firstline=True)` (:564)
and `self.read(size=1, chars=1)` (:571). -/
inductive RCall where
  | line (readsize : Val)
  | one

/-- The base `read` bound to those calls (defaults `size=-1, chars=-1, firstline=False`). -/
def srReadCall (H : Hooks (RS σ)) (X : RX (RS σ)) (fuel : Nat) : RCall → PyS (RS σ) Val
  | .line rs => srRead H X fuel rs (.int (-1)) vTrue
  | .one => srRead H X fuel (.int 1) (.int 1) vFalse

/-! ## StreamReader.readline, codecs.py:537-610 -/

/-- `line.splitlines(keepends=False)[0]` (:557, :590, :593, :606). -/
def firstNoEnd (X : RX (RS σ)) (line : Val) : PyS (RS σ) Val := do
  let ls ← splitR X line false
  item0L ls

/-- `if not keepends: line = line.splitlines(keepends=False)[0]`. -/
def dropEnd (H : Hooks (RS σ)) (X : RX (RS σ)) (keepends line : Val) : PyS (RS σ) Val := do
  if !(← truthR H keepends) then firstNoEnd X line else pure line

/-- `More than one line`: :576-591, with `lines = l0 :: rest` and `rest ≠ []`. -/
def rlMany (H : Hooks (RS σ)) (X : RX (RS σ)) (keepends l0 : Val) (rest : List Val) :
    PyS (RS σ) Val := do
  -- :579-580 `line = lines[0]; del lines[0]`
  match rest with
  | r1 :: r2 :: rs =>
    -- :581-585: `lines[-1] += self.charbuffer; self.linebuffer = lines; self.charbuffer = None`
    let cb ← rget (·.charbuffer)
    let last ← iaddR X ((r2 :: rs).getLastD .none) cb
    rset fun b => { b with linebuffer := some (r1 :: (r2 :: rs).dropLast ++ [last]) }
    rset fun b => { b with charbuffer := .none }
  | r1 :: [] =>
    -- :588: `self.charbuffer = lines[0] + self.charbuffer`
    let cb ← rget (·.charbuffer)
    let x ← addR H r1 cb
    rset fun b => { b with charbuffer := x }
  | [] => pure ()
  -- :589-590
  dropEnd H X keepends l0

/-- :604-607 after the line tests: `some` the line to return (with the `keepends` cut), or `none` to
go on to :608-609. -/
def rlEnd (H : Hooks (RS σ)) (X : RX (RS σ)) (size keepends data line : Val) :
    PyS (RS σ) (Option Val) := do
  -- :604 `if not data or size is not None:`
  let stop ← if !(← truthR H data) then pure true
    else pure (match size with | .none => false | _ => true)
  if stop then
    -- :605-606 `if line and not keepends:`
    if ← truthR H line then
      let l ← dropEnd H X keepends line
      pure (some l)
    else pure (some line)
  else pure none

/-- :565-571: `if data:` and, for a `str`/`bytes` ending in `\r`, `data += self.read(size=1, chars=1)`. -/
def rlCR (H : Hooks (RS σ)) (X : RX (RS σ)) (R : RCall → PyS (RS σ) Val) (data : Val) :
    PyS (RS σ) Val := do
  if ← truthR H data then
    if ← endsR H X data then
      let d1 ← R .one
      iaddR X data d1
    else pure data
  else pure data

/-- :592-602, one line: `some` the line to return when it really has a line end, else `none`. -/
def rlOne (H : Hooks (RS σ)) (X : RX (RS σ)) (keepends l0 : Val) : PyS (RS σ) (Option Val) := do
  -- :592-593
  let l0w ← firstNoEnd X l0
  -- :594
  if ← neR X l0 l0w then
    -- :596-597: `self._empty_charbuffer.join(lines[1:]) + self.charbuffer`, `lines[1:]` empty
    let e ← rget (·.empty)
    let j ← joinR X e (pure (some []))
    let cb ← rget (·.charbuffer)
    let x ← addR H j cb
    rset fun b => { b with charbuffer := x }
    -- :598-601
    if ← truthR H keepends then pure (some l0) else pure (some l0w)
  else pure none

/-- :608-609 `if readsize < 8000: readsize *= 2`. -/
def rlNext (X : RX (RS σ)) (readsize : Val) : PyS (RS σ) Val := do
  if ← cmpR X "<" readsize (.int 8000) then imulR X readsize else pure readsize

/-- The `while True:` loop of :563-609; `fuel` bounds the iterations. -/
def rlLoop (H : Hooks (RS σ)) (X : RX (RS σ)) (R : RCall → PyS (RS σ) Val) (size keepends : Val) :
    Nat → Val → Val → PyS (RS σ) Val
  | 0, _, _ => PyS.raise' .modelFuel
  | fuel + 1, readsize, line => do
    -- :564
    let data ← R (.line readsize)
    -- :565-571
    let data ← rlCR H X R data
    -- :573-574
    let line ← iaddR X line data
    let lines ← splitR X line true
    -- :575-576
    match lines with
    | l0 :: r1 :: rs =>
      -- :576-591
      rlMany H X keepends l0 (r1 :: rs)
    | _ => do
      -- :592-602
      let hit ← match lines with
        | [l0] => rlOne H X keepends l0
        | _ => pure none
      match hit with
      | some l => pure l
      | none => do
        -- :604-607
        match ← rlEnd H X size keepends data line with
        | some l => pure l
        | none => do
          -- :608-609
          let rs ← rlNext X readsize
          rlLoop H X R size keepends fuel rs line

/-- `StreamReader.readline(self, size, keepends)`, codecs.py:537-610, with `self.read` as `R`. -/
def srReadline (H : Hooks (RS σ)) (X : RX (RS σ)) (R : RCall → PyS (RS σ) Val) (fuel : Nat)
    (size keepends : Val) : PyS (RS σ) Val := do
  match ← rget (·.linebuffer) with
  | some (line :: rest) =>
    -- :548-558
    rset fun b => { b with linebuffer := some rest }
    match rest with
    | [x] =>
      rset fun b => { b with charbuffer := x }
      rset fun b => { b with linebuffer := none }
    | _ => pure ()
    dropEnd H X keepends line
  | _ =>
    -- :560-561
    let readsize ← if ← truthR H size then pure size else pure (.int 72)
    let line ← rget (·.empty)
    rlLoop H X R size keepends fuel readsize line

end PyLean.UnicodeObj.CodecsPy
