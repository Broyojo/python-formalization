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

**Builtin operations** are computed with CPython's messages for `str`, `bytes`, `bytearray`, `int`,
`bool`, `None` and lists; user objects go to the hooks (`Hooks`, `RX`). An instance of a `str` or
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
`self.linebuffer` is not shared with user code; a user object's `splitlines` answers a list;
`isinstance` at :569-570 runs no user code (no `__class__` property or `__getattribute__` override on
the object, no metaclass `__instancecheck__`, which `str` and `bytes` do not have); comparisons
involving an exact tuple go to the hook.
-/

namespace PyLean.UnicodeObj.CodecsPy

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Codecs

/-- The attributes of a `StreamReader` instance that `read` and `readline` use. -/
structure RB where
  stream : Val
  errors : Val
  bytebuffer : Val
  empty : Val
  charbuffer : Val
  linebuffer : Option (List Val)

abbrev RS (σ : Type) := RB × σ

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
  /-- `PyObject_GetBuffer` of a user object: the bytes, or `none`. -/
  buffer : Val → PyS S (Option Bytes)
  /-- For a user object: `some t` when it is an instance of a `str` subclass (`PyUnicode_Check`, a
  flag on its type, Include/unicodeobject.h:102-103), `t` its characters, which reading runs no code; `none`
  otherwise. Not consulted for `True`/`False`. -/
  strSub : Val → Option Str
  /-- For a user object: whether it is an instance of a `bytes` subclass. -/
  bytesSub : Val → Bool

variable {σ : Type}

/-- `self.<attr>`. -/
def rget {α : Type} (f : RB → α) : PyS (RS σ) α := fun s => (s, .ok (f s.1))

/-- `self.<attr> = ...`. -/
def rset (f : RB → RB) : PyS (RS σ) Unit := fun s => ((f s.1, s.2), .ok ())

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
object or a tuple decides through the hook; any other builtin pair has no ordering, and
`PyObject_RichCompare` raises (`do_richcompare`, Objects/object.c:1049-1094, message :1086-1090). -/
def cmpV (X : RX (RS σ)) (op : String) (a b : Val) : PyS (RS σ) Bool :=
  match intOf a, intOf b with
  | some x, some y => pure (cmpInt op x y)
  | _, _ =>
    if plainUser a || plainUser b || isTup a || isTup b then X.cmp op a b
    else PyS.raise' (.typeError
      s!"'{op}' not supported between instances of '{a.tpName}' and '{b.tpName}'")

/-- `a != b` (:593): `str`/`str` and bytes-like pairs by content, ints by value, a user object or a
tuple through the hook, and any other pair by identity (`object.__ne__`), which for these fresh
values is "different" except `None` and `None`. -/
def neV (X : RX (RS σ)) (a b : Val) : PyS (RS σ) Bool :=
  match a, b with
  | .str x, .str y => pure (x != y)
  | .bytes x, .bytes y | .bytes x, .bytearray y | .bytearray x, .bytes y
  | .bytearray x, .bytearray y => pure (x != y)
  | _, _ =>
    match intOf a, intOf b with
    | some x, some y => pure (x != y)
    | _, _ =>
      if plainUser a || plainUser b || isTup a || isTup b then X.cmp "!=" a b
      else pure !(a.is b)

/-- `len(v)` (`PyObject_Size`). -/
def lenV (X : RX (RS σ)) (v : Val) : PyS (RS σ) Nat :=
  match v with
  | .str s | .bytes s | .bytearray s => pure s.length
  | .tuple _ items true => pure items.length
  | .none | .int _ => PyS.raise' (.typeError s!"object of type '{v.tpName}' has no len()")
  | v => if (intOf v).isSome then PyS.raise' (.typeError "object of type 'bool' has no len()")
         else X.len v

/-- Where `seq[:stop]` ends in a sequence of length `len` (`PySlice_AdjustIndices`, step 1). -/
def stopOf (stop : Option Int) (len : Nat) : Nat :=
  match stop with
  | none => len
  | some n => if n < 0 then (n + len).toNat else min n.toNat len

/-- `v[:stop]`: `BINARY_SLICE`, then the type's `mp_subscript`; the stop bound goes through
`_PyEval_SliceIndex` (`sliceIdx`). -/
def sliceTo (H : Hooks (RS σ)) (X : RX (RS σ)) (v stop : Val) : PyS (RS σ) Val :=
  match v with
  | .str s => do let i ← sliceIdx H stop; pure (.str (s.take (stopOf i s.length)))
  | .bytes b => do let i ← sliceIdx H stop; pure (.bytes (b.take (stopOf i b.length)))
  | .bytearray b => do let i ← sliceIdx H stop; pure (.bytearray (b.take (stopOf i b.length)))
  | .none | .int _ => PyS.raise' (.typeError s!"'{v.tpName}' object is not subscriptable")
  | v => X.sliceTo v stop

/-- `a += b` (`PyNumber_InPlaceAdd`): `str` concatenation (`PyUnicode_Append`), `bytes` through
`sq_concat`, `bytearray` through `sq_inplace_concat`, ints; a user object or a tuple through the
hook; anything else the "+=" `TypeError`. -/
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

/-- `readsize *= 2` (:609). -/
def imulV (X : RX (RS σ)) (v : Val) : PyS (RS σ) Val :=
  match v with
  | .int n => pure (.int (n * 2))
  | .str s => pure (.str (s ++ s))
  | .bytes b => pure (.bytes (b ++ b))
  | .bytearray b => pure (.bytearray (b ++ b))
  | .none => PyS.raise' (.typeError "unsupported operand type(s) for *=: 'NoneType' and 'int'")
  | v => X.imul v (.int 2)

/-- `v.splitlines(keepends=k)`: `str.splitlines` (`unicode_splitlines_impl`, Objects/unicodeobject.c:13107-13112,
→ `PyUnicode_Splitlines`, :10299-10332), `bytes`/`bytearray.splitlines` (`stringlib_splitlines`,
Objects/bytesobject.c:2594-2602, Objects/bytearrayobject.c:2674-2682), a user object's
answer; `None`, `int` and tuples have no such attribute. -/
def splitL (X : RX (RS σ)) (v : Val) (keep : Bool) : PyS (RS σ) (List Val) :=
  match v with
  | .str x => pure ((StrSearch.strSplitlines x keep).map .str)
  | .bytes x => pure ((StrSearch.bytesSplitlines x keep).map .bytes)
  | .bytearray x => pure ((StrSearch.bytesSplitlines x keep).map .bytearray)
  | .none | .int _ | .tuple _ _ true => PyS.raise' (attrMissing v.tpName "splitlines")
  | v => X.splitlines v keep

/-- `lst[0]` of a list. -/
def item0L : List Val → PyS (RS σ) Val
  | [] => PyS.raise' (.indexError "list index out of range")
  | x :: _ => pure x

/-- `PyObject_GetBuffer` of a user object, its exception discarded (Objects/stringlib/join.h:65-70
replace it). -/
def bufTry (X : RX (RS σ)) (v : Val) : PyS (RS σ) (Option Bytes) := fun s =>
  match X.buffer v s with
  | (s1, .ok r) => (s1, .ok r)
  | (s1, .error _) => (s1, .ok none)

/-- The items of `b''.join(list)` (`STRINGLIB(bytes_join_lock_held)`, Objects/stringlib/join.h:7-154):
an exact `bytes` item is taken as is (:55-60), any other goes through `PyObject_GetBuffer`, whose
failure (the hook's `none` or its exception) is replaced by the `TypeError` of :65-70. -/
def bytesJoinR (X : RX (RS σ)) : Nat → List Val → PyS (RS σ) (List Bytes)
  | _, [] => pure []
  | i, v :: rest => do
    let b ← match v with
      | .bytes b | .bytearray b => pure (some b)
      | .obj _ _ | .tuple _ _ false => bufTry X v
      | _ => pure none
    match b with
    | some b => do let r ← bytesJoinR X (i + 1) rest; pure (b :: r)
    | none => PyS.raise' (.typeError
        s!"sequence item {i}: expected a bytes-like object, {String.ofList (cutUtf8 80 v.tpName.toList)} found")

/-- An item as `_PyUnicode_JoinArray` sees it: `PyUnicode_Check` (Objects/unicodeobject.c:10116),
true for a `str` and for an instance of a `str` subclass, whose characters are then copied
(`PyUnicode_GET_LENGTH`, :10123, and the copy loops of :10157-10199; no method
runs); `none` for anything else. -/
def strItem (X : RX (RS σ)) (v : Val) : Option Str :=
  match v with
  | .str x => some x
  | .obj _ _ => if (intOf v).isSome then none else X.strSub v
  | _ => none

/-- The items of `''.join(list)` (`PyUnicode_Join`, Objects/unicodeobject.c:10020-10042, then
`_PyUnicode_JoinArray`, :10045-10209): each must pass `PyUnicode_Check` (:10116-10121). -/
def strJoinR (X : RX (RS σ)) : Nat → List Val → Py (List Str)
  | _, [] => .ok []
  | i, v :: rest => match strItem X v with
    | some x => do let r ← strJoinR X (i + 1) rest; pure (x :: r)
    | none => .error (.typeError
      s!"sequence item {i}: expected str instance, {String.ofList (cutUtf8 80 v.tpName.toList)} found")

/-- `sep.join(arg)`: the callee `sep.join` is loaded first (for `str`/`bytes`/`bytearray` a builtin
method, no code runs; `None`, `int` and tuples have none, and the `AttributeError` comes before
`arg` is evaluated; a user object's load is the hook), then `arg` is evaluated (a list `some items`,
or `None`), then the call: no iteration protocol runs over a list, and `None` is no iterable
(`PySequence_Fast`'s "can only join an iterable", Objects/unicodeobject.c:10027-10030 and
Objects/stringlib/join.h:161-164). -/
def joinV (X : RX (RS σ)) (sep : Val) (arg : PyS (RS σ) (Option (List Val))) : PyS (RS σ) Val :=
  match sep with
  | .str s => do
    match ← arg with
    | some items => match strJoinR X 0 items with
      | .ok xs => pure (.str (s.intercalate xs))
      | .error e => PyS.raise' e
    | none => PyS.raise' (.typeError "can only join an iterable")
  | .bytes s => do
    match ← arg with
    | some items => do let xs ← bytesJoinR X 0 items; pure (.bytes (s.intercalate xs))
    | none => PyS.raise' (.typeError "can only join an iterable")
  | .bytearray s => do
    match ← arg with
    | some items => do let xs ← bytesJoinR X 0 items; pure (.bytearray (s.intercalate xs))
    | none => PyS.raise' (.typeError "can only join an iterable")
  | .none | .int _ | .tuple _ _ true => PyS.raise' (attrMissing sep.tpName "join")
  | v => do let f ← X.join v; let a ← arg; f a

/-- `(isinstance(data, str) and data.endswith("\r")) or (isinstance(data, bytes) and
data.endswith(b"\r"))` (:569-570): for a `str`/`bytes` the builtin `endswith`; for an instance of a
`str` (or `bytes`) subclass the method call `data.endswith("\r")` (`b"\r"`), any answer, whose truth
is tested once (a false answer goes on to `isinstance(data, bytes)`, false for a `str` subclass and
vice versa); anything else is neither. -/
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
  unpack2 H r

/-- The `try`/`except UnicodeDecodeError` at :509-519. -/
def decodeStep (H : Hooks (RS σ)) (X : RX (RS σ)) (data firstline : Val) :
    PyS (RS σ) (Val × Val) := fun s =>
  match decodeTry H X data s with
  | (s1, .ok p) => (s1, .ok p)
  | (s1, .error exc) =>
    if !X.ude exc then (s1, .error exc) else
      (do
        -- :512
        if ← truthV H firstline then
          -- :513-514: `self.decode(data[:exc.start], self.errors)`: the load of `self.decode`,
          -- then `exc.start`, the slice, `self.errors`, the call, the unpacking
          let dec ← X.decode
          let st ← readStart X exc
          let d ← sliceTo H X data st
          let e ← rget (·.errors)
          let r ← dec d e
          let p ← unpack2 H r
          -- :515-517
          let lines ← splitL X p.1 true
          if lines.length ≤ 1 then PyS.raise' exc else pure p
        else PyS.raise' exc) s1

/-- `if chars >= 0: if len(self.charbuffer) >= chars: break` (:497-499). -/
def readFull (X : RX (RS σ)) (chars : Val) : PyS (RS σ) Bool := do
  if ← cmpV X ">=" chars (.int 0) then
    let cb ← rget (·.charbuffer)
    let n ← lenV X cb
    cmpV X ">=" (.int n) chars
  else pure false

/-- `if size < 0: newdata = self.stream.read() else: newdata = self.stream.read(size)` (:501-504). -/
def readNew (H : Hooks (RS σ)) (X : RX (RS σ)) (size : Val) : PyS (RS σ) Val := do
  if ← cmpV X "<" size (.int 0) then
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
    let data ← addV H bb newdata
    if !(← truthV H data) then pure () else
    -- :509-519
    let p ← decodeStep H X data firstline
    -- :521
    let rest ← sliceFrom H data p.2
    rset fun r => { r with bytebuffer := rest }
    -- :523
    let cb ← rget (·.charbuffer)
    let cb' ← iaddV X cb p.1
    rset fun r => { r with charbuffer := cb' }
    -- :525-526
    if !(← truthV H newdata) then pure () else
    readLoop H X size chars firstline fuel

/-- `if self.linebuffer: self.charbuffer = self._empty_charbuffer.join(self.linebuffer);
self.linebuffer = None` (:485-487). -/
def readMerge (X : RX (RS σ)) : PyS (RS σ) Unit := do
  match ← rget (·.linebuffer) with
  | some (_ :: _) =>
    -- `self._empty_charbuffer.join`, then `self.linebuffer` read again as the argument
    let e ← rget (·.empty)
    let j ← joinV X e (rget (·.linebuffer))
    rset fun r => { r with charbuffer := j }
    rset fun r => { r with linebuffer := none }
  | _ => pure ()

/-- The result at :527-534. -/
def readResult (H : Hooks (RS σ)) (X : RX (RS σ)) (chars : Val) : PyS (RS σ) Val := do
  if ← cmpV X "<" chars (.int 0) then
    let r ← rget (·.charbuffer)
    let e ← rget (·.empty)
    rset fun b => { b with charbuffer := e }
    pure r
  else
    let cb ← rget (·.charbuffer)
    let r ← sliceTo H X cb chars
    let cb2 ← rget (·.charbuffer)
    let rest ← sliceFrom H cb2 chars
    rset fun b => { b with charbuffer := rest }
    pure r

/-- `StreamReader.read(self, size, chars, firstline)`, codecs.py:457-535. -/
def srRead (H : Hooks (RS σ)) (X : RX (RS σ)) (fuel : Nat) (size chars firstline : Val) :
    PyS (RS σ) Val := do
  readMerge X
  -- :489-492
  let chars ← if ← cmpV X "<" chars (.int 0) then pure size else pure chars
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
  let ls ← splitL X line false
  item0L ls

/-- `if not keepends: line = line.splitlines(keepends=False)[0]`. -/
def dropEnd (H : Hooks (RS σ)) (X : RX (RS σ)) (keepends line : Val) : PyS (RS σ) Val := do
  if !(← truthV H keepends) then firstNoEnd X line else pure line

/-- `More than one line`: :576-591, with `lines = l0 :: rest` and `rest ≠ []`. -/
def rlMany (H : Hooks (RS σ)) (X : RX (RS σ)) (keepends l0 : Val) (rest : List Val) :
    PyS (RS σ) Val := do
  -- :579-580 `line = lines[0]; del lines[0]`
  match rest with
  | r1 :: r2 :: rs =>
    -- :581-585: `lines[-1] += self.charbuffer; self.linebuffer = lines; self.charbuffer = None`
    let cb ← rget (·.charbuffer)
    let last ← iaddV X ((r2 :: rs).getLastD .none) cb
    rset fun b => { b with linebuffer := some (r1 :: (r2 :: rs).dropLast ++ [last]) }
    rset fun b => { b with charbuffer := .none }
  | r1 :: [] =>
    -- :588: `self.charbuffer = lines[0] + self.charbuffer`
    let cb ← rget (·.charbuffer)
    let x ← addV H r1 cb
    rset fun b => { b with charbuffer := x }
  | [] => pure ()
  -- :589-590
  dropEnd H X keepends l0

/-- :604-607 after the line tests: `some` the line to return (with the `keepends` cut), or `none` to
go on to :608-609. -/
def rlEnd (H : Hooks (RS σ)) (X : RX (RS σ)) (size keepends data line : Val) :
    PyS (RS σ) (Option Val) := do
  -- :604 `if not data or size is not None:`
  let stop ← if !(← truthV H data) then pure true
    else pure (match size with | .none => false | _ => true)
  if stop then
    -- :605-606 `if line and not keepends:`
    if ← truthV H line then
      let l ← dropEnd H X keepends line
      pure (some l)
    else pure (some line)
  else pure none

/-- :565-571: `if data:` and, for a `str`/`bytes` ending in `\r`, `data += self.read(size=1, chars=1)`. -/
def rlCR (H : Hooks (RS σ)) (X : RX (RS σ)) (R : RCall → PyS (RS σ) Val) (data : Val) :
    PyS (RS σ) Val := do
  if ← truthV H data then
    if ← endsCR H X data then
      let d1 ← R .one
      iaddV X data d1
    else pure data
  else pure data

/-- :592-602, one line: `some` the line to return when it really has a line end, else `none`. -/
def rlOne (H : Hooks (RS σ)) (X : RX (RS σ)) (keepends l0 : Val) : PyS (RS σ) (Option Val) := do
  -- :592-593
  let l0w ← firstNoEnd X l0
  -- :594
  if ← neV X l0 l0w then
    -- :596-597: `self._empty_charbuffer.join(lines[1:]) + self.charbuffer`, `lines[1:]` empty
    let e ← rget (·.empty)
    let j ← joinV X e (pure (some []))
    let cb ← rget (·.charbuffer)
    let x ← addV H j cb
    rset fun b => { b with charbuffer := x }
    -- :598-601
    if ← truthV H keepends then pure (some l0) else pure (some l0w)
  else pure none

/-- :608-609 `if readsize < 8000: readsize *= 2`. -/
def rlNext (X : RX (RS σ)) (readsize : Val) : PyS (RS σ) Val := do
  if ← cmpV X "<" readsize (.int 8000) then imulV X readsize else pure readsize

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
    let line ← iaddV X line data
    let lines ← splitL X line true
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
    let readsize ← if ← truthV H size then pure size else pure (.int 72)
    let line ← rget (·.empty)
    rlLoop H X R size keepends fuel readsize line

end PyLean.UnicodeObj.CodecsPy
