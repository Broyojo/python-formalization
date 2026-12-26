import PyLean.PyIO.IOBaseClose

/-!
The parts of `_io._IOBase` (`Modules/_io/iobase.c`, 3.15.2) and `_pyio.IOBase`
(`Lib/_pyio.py`) that depend on arbitrary Python objects: the private closed flag and the
`closed` getter, the closed check, `__enter__` and `__iter__` (which return `self`), `seek`
with its argument converters, and `readlines` over any iterator.

`UObj` (`PyIO/Base.lean`) scripts fixed answers and encodes `self` as `None`. Here the object is
a `World σ α`: `σ` is the whole interpreter state and every step that can run Python code is an
arbitrary function of it, which may change the state, answer any object or raise any exception.
Nothing is assumed about these functions, so a theorem over every `World` also fixes which calls
are made, how often and in which order: a call more or less is a different final state for some
world (for example one whose state is a log of its calls).

Scope: an attribute lookup is one step (`closed`, `flag`), whatever `__getattribute__`,
`__getattr__` or a descriptor does inside it.
-/

namespace PyLean.PyIO.IOProto

open PyLean

/-- A raised exception: its class name and message, and what
`PyErr_ExceptionMatches(PyExc_AttributeError)` and `(PyExc_StopIteration)` answer, which is
true for subclasses too (`dataclasses.FrozenInstanceError` is an `AttributeError`). -/
structure Exn where
  e : PyExc
  attrErr : Bool := false
  stop : Bool := false
  deriving Repr, DecidableEq, Inhabited

instance {β : Type} [DecidableEq β] : DecidableEq (Except Exn β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- A Python object, seen from the stream: the stream itself, one of the constants the C code
compares by identity, or any other object. -/
inductive PV (α : Type) where
  | self
  | none
  | bool (b : Bool)
  | obj (a : α)
  deriving Repr, DecidableEq, Inhabited

/-- The Python code an `IOBase` object can run. -/
structure World (σ α : Type) where
  /-- looking up `self.closed` -/
  closed : σ → σ × Except Exn (PV α)
  /-- looking up the private flag: `self.__IOBase_closed` in C, `self._IOBase__closed` in
  `_pyio` -/
  flag : σ → σ × Except Exn (PV α)
  /-- the `__bool__` or `__len__` of an object other than `True`, `False` and `None` -/
  truth : σ → PV α → σ × Except Exn Bool
  /-- `type(self).__iter__(self)` (`tp_iter`) -/
  iterSlot : σ → σ × Except Exn (PV α)
  /-- `PyIter_Check`: the object's type has a `__next__` -/
  isIter : PV α → Bool
  /-- `%T`: the fully qualified name of the object's type -/
  typeT : PV α → String
  /-- `PyObject_LengthHint(self, 8)` (Objects/abstract.c:95-152: `__len__`, then
  `__length_hint__`) and the allocation of that many slots, which may raise `MemoryError` -/
  lenHint : σ → σ × Except Exn Nat
  /-- `tp_iternext` of an iterator; an end without an exception is `StopIteration` -/
  next : σ → PV α → σ × Except Exn (PV α)
  /-- `PyObject_Size` -/
  size : σ → PV α → σ × Except Exn Nat

/-- Type invariant of `PyObject_Size`: a length is a `Py_ssize_t`. -/
def World.SizeOk {σ α : Type} (w : World σ α) : Prop :=
  ∀ s v s' n, w.size s v = (s', .ok n) → (n : Int) ≤ ssizeMax

def closedErr : Exn := { e := .valueError "I/O operation on closed file." }

/-- `PyObject_IsTrue`, Objects/object.c:2139-2161 (also `if x:` in Python): the three constants
are compared by identity, any other object is asked. -/
def isTrue {σ α : Type} (w : World σ α) (s : σ) : PV α → σ × Except Exn Bool
  | .bool b => (s, .ok b)
  | .none => (s, .ok false)
  | v => w.truth s v

/-! ## Arguments -/

/-- What `__index__` returned. -/
inductive IdxRet where
  | int (v : Int)
  /-- an instance of a strict subclass of `int`: a `DeprecationWarning`, which raises `warn` under
  an `error` filter -/
  | sub (v : Int) (warn : Option Exn)
  /-- not an int; its type's `%T` name -/
  | other (typeT : String)

/-- An argument given to a converter. `tp`: `tp_name`; `typeT`: the `%T` name. -/
inductive IArg (σ : Type) where
  | none
  /-- an `int`, or an instance of a subclass (`bool` included) -/
  | int (tp : String) (v : Int)
  /-- an object without `__index__` -/
  | noIndex (tp : String)
  | index (tp typeT : String) (f : σ → σ × Except Exn IdxRet)

/-- `%.200s` of a type name. -/
def cut200 (t : String) : String := String.ofList (iterTrunc 200 t.toList)

def IArg.tp {σ : Type} : IArg σ → String
  | .none => "NoneType"
  | .int t _ | .noIndex t | .index t _ _ => t

/-- `_PyNumber_Index`, Objects/abstract.c:1410-1449. -/
def numberIndex {σ : Type} (s : σ) : IArg σ → σ × Except Exn Int
  | .int _ v => (s, .ok v)
  | .none => (s, .error { e := .typeError "'NoneType' object cannot be interpreted as an integer" })
  | .noIndex t => (s, .error { e := .typeError s!"'{cut200 t}' object cannot be interpreted as an integer" })
  | .index _ tt f =>
    match f s with
    | (s, .error x) => (s, .error x)
    | (s, .ok (.int v)) => (s, .ok v)
    | (s, .ok (.other r)) => (s, .error { e := .typeError s!"{tt}.__index__() must return an int, not {r}" })
    | (s, .ok (.sub _ (some x))) => (s, .error x)
    | (s, .ok (.sub v none)) => (s, .ok v)

/-- `PyLong_AsInt`, Objects/longobject.c:690-702. -/
def asInt {σ : Type} (s : σ) (a : IArg σ) : σ × Except Exn Int :=
  match numberIndex s a with
  | (s, .error x) => (s, .error x)
  | (s, .ok v) =>
    if InCInt v then (s, .ok v)
    else (s, .error { e := .overflowError "Python int too large to convert to C int" })

/-- `_Py_convert_optional_to_ssize_t`, Python/modsupport.c:15-35, storing into a variable that
holds `-1`: `None` leaves it; `PyNumber_AsSsize_t(obj, PyExc_OverflowError)`
(Objects/abstract.c:1468-1515). -/
def optSsizeA {σ : Type} (s : σ) (a : IArg σ) : σ × Except Exn Int :=
  let conv := match numberIndex s a with
    | (s, .error x) => (s, .error x)
    | (s, .ok v) =>
      if InSsize v then (s, .ok v)
      else (s, .error { e := .overflowError s!"cannot fit '{cut200 a.tp}' into an index-sized integer" })
  match a with
  | .none => (s, .ok (-1))
  | .noIndex t => (s, .error { e := .typeError s!"argument should be integer or None, not '{cut200 t}'" })
  | .int _ _ => conv
  | .index _ _ _ => conv

/-! ## C -/

namespace C

variable {σ α : Type}

/-- `PyObject_GetOptionalAttr` as a presence test, `PyObject_HasAttrWithError`
(Objects/object.c:1393-1458, :1486-1492): `1` for any value, `0` for an `AttributeError`, `-1`
(the exception) otherwise. -/
def hasAttr (look : σ → σ × Except Exn (PV α)) (s : σ) : σ × Except Exn Bool :=
  match look s with
  | (s, .ok _) => (s, .ok true)
  | (s, .error x) => if x.attrErr then (s, .ok false) else (s, .error x)

/-- `iobase_is_closed`, iobase.c:81-84. -/
def isClosed (w : World σ α) (s : σ) : σ × Except Exn Bool := hasAttr w.flag s

/-- `iobase_closed_get`, iobase.c:188-195: `closed < 0` returns `NULL`, else `PyBool_FromLong`. -/
def closedGet (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match isClosed w s with
  | (s, .error x) => (s, .error x)
  | (s, .ok b) => (s, .ok (.bool b))

/-- `iobase_check_closed`, iobase.c:198-214. `Except.error` is the return value `-1`. -/
def checkClosed (w : World σ α) (s : σ) : σ × Except Exn Unit :=
  -- :204 `PyObject_GetOptionalAttr(self, &_Py_ID(closed), &res)`
  match w.closed s with
  | (s, .error x) => if x.attrErr then (s, .ok ()) else (s, .error x)
  | (s, .ok res) =>
    -- :206 `closed = PyObject_IsTrue(res)`
    match isTrue w s res with
    | (s, .error x) => (s, .error x)
    | (s, .ok true) => (s, .error closedErr)
    | (s, .ok false) => (s, .ok ())

/-- `_PyIOBase_check_closed`, iobase.c:217-226, as the method `_checkClosed()`. -/
def checkClosedM (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match checkClosed w s with
  | (s, .error x) => (s, .error x)
  | (s, .ok ()) => (s, .ok .none)

/-- `iobase_enter`, iobase.c:499-505: `return Py_NewRef(self)`. -/
def enter (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match checkClosed w s with
  | (s, .error x) => (s, .error x)
  | (s, .ok ()) => (s, .ok .self)

/-- `iobase_iter`, iobase.c:680-686: `return Py_NewRef(self)`. -/
def iter (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match checkClosed w s with
  | (s, .error x) => (s, .error x)
  | (s, .ok ()) => (s, .ok .self)

/-- `_io__IOBase_seek`, clinic/iobase.c.h:40-82, and `_io__IOBase_seek_impl`, iobase.c:119-125,
with positional arguments: the count (`_PyArg_UnpackKeywords`, Python/getargs.c:2572-2615), then
`offset`, then `whence` if given, then `UnsupportedOperation("seek")`. -/
def seek (s : σ) (args : List (IArg σ)) : σ × Except Exn (PV α) :=
  match args with
  | [] => (s, .error { e := .typeError "seek() takes at least 1 positional argument (0 given)" })
  | a :: rest =>
    if rest.length + 1 > 2 then
      (s, .error { e := .typeError s!"seek() takes at most 2 arguments ({rest.length + 1} given)" })
    else
    match asInt s a with
    | (s, .error x) => (s, .error x)
    | (s, .ok _) =>
      match rest with
      | [] => (s, .error { e := unsupportedOp "seek" })
      | b :: _ =>
        match asInt s b with
        | (s, .error x) => (s, .error x)
        | (s, .ok _) => (s, .error { e := unsupportedOp "seek" })

/-- `PyObject_GetIter(self)`, Objects/abstract.c:2813-2834 (an `IOBase` type has a `tp_iter`). -/
def getIter (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match w.iterSlot s with
  | (s, .error x) => (s, .error x)
  | (s, .ok r) =>
    if w.isIter r then (s, .ok r)
    else (s, .error { e := .typeError s!"{w.typeT .self}.__iter__() must return an iterator, not {w.typeT r}" })

/-- The loop of `list_extend_iter_lock_held`, Objects/listobject.c:1335-1360, `acc` holding the
items in reverse. `none`: still running after `fuel` calls of `tp_iternext`. -/
def extendLoop (w : World σ α) (it : PV α) : Nat → σ → List (PV α) → Option (σ × Except Exn (List (PV α)))
  | 0, _, _ => none
  | f + 1, s, acc =>
    match w.next s it with
    | (s, .error x) => if x.stop then some (s, .ok acc.reverse) else some (s, .error x)
    | (s, .ok v) => extendLoop w it f s (v :: acc)

/-- `[].extend(self)`, `list_extend_iter_lock_held`, Objects/listobject.c:1301-1373: the
iterator first, then the length hint of `self`, then the loop. -/
def extendSelf (f : Nat) (w : World σ α) (s : σ) : Option (σ × Except Exn (List (PV α))) :=
  match getIter w s with
  | (s, .error x) => some (s, .error x)
  | (s, .ok it) =>
    match w.lenHint s with
    | (s, .error x) => some (s, .error x)
    | (s, .ok _) => extendLoop w it f s []

/-- Two's complement `Py_ssize_t`. -/
def wrapS (x : Int) : Int := (x + 2 ^ 63) % 2 ^ 64 - 2 ^ 63

/-- The loop of `_io__IOBase_readlines_impl`, iobase.c:746-769: `PyIter_Next`, append,
`PyObject_Size`, `line_length > hint - length`, `length += line_length`. -/
def hintLoop (w : World σ α) (it : PV α) (hint : Int) :
    Nat → σ → Int → List (PV α) → Option (σ × Except Exn (List (PV α)))
  | 0, _, _, _ => none
  | f + 1, s, length, acc =>
    match w.next s it with
    | (s, .error x) => if x.stop then some (s, .ok acc.reverse) else some (s, .error x)
    | (s, .ok line) =>
      let acc := line :: acc
      match w.size s line with
      | (s, .error x) => some (s, .error x)
      | (s, .ok n) =>
        if (n : Int) > wrapS (hint - length) then some (s, .ok acc.reverse)
        else hintLoop w it hint f s (wrapS (length + n)) acc

/-- `_io__IOBase_readlines_impl`, iobase.c:718-778. -/
def readlinesImpl (f : Nat) (w : World σ α) (s : σ) (hint : Int) : Option (σ × Except Exn (List (PV α))) :=
  if hint ≤ 0 then extendSelf f w s
  else
    match getIter w s with
    | (s, .error x) => some (s, .error x)
    | (s, .ok it) => hintLoop w it hint f s 0 []

/-- `_io__IOBase_readlines`, clinic/iobase.c.h:355-375: the argument count, the converter of
`hint` (default `-1`), then the body. -/
def readlines (f : Nat) (w : World σ α) (s : σ) (args : List (IArg σ)) : Option (σ × Except Exn (List (PV α))) :=
  match args with
  | [] => readlinesImpl f w s (-1)
  | [a] =>
    match optSsizeA s a with
    | (s, .error x) => some (s, .error x)
    | (s, .ok hint) => readlinesImpl f w s hint
  | _ => some (s, .error { e := .typeError s!"readlines expected at most 1 argument, got {args.length}" })

end C

/-! ## Python -/

namespace P

variable {σ α : Type}

/-- `IOBase._checkClosed(msg)`, _pyio.py:473-478: `if self.closed:`. -/
def checkClosed (w : World σ α) (s : σ) (msg : Option String) : σ × Except Exn Unit :=
  match w.closed s with
  | (s, .error x) => (s, .error x)
  | (s, .ok v) =>
    match isTrue w s v with
    | (s, .error x) => (s, .error x)
    | (s, .ok true) => (s, .error { e := .valueError (msg.getD "I/O operation on closed file.") })
    | (s, .ok false) => (s, .ok ())

/-- `_checkClosed(msg)` as a call. -/
def checkClosedM (w : World σ α) (s : σ) (msg : Option String) : σ × Except Exn (PV α) :=
  match checkClosed w s msg with
  | (s, .error x) => (s, .error x)
  | (s, .ok ()) => (s, .ok .none)

/-- `IOBase.__enter__`, _pyio.py:482-485: `self._checkClosed(); return self`. -/
def enter (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match checkClosed w s none with
  | (s, .error x) => (s, .error x)
  | (s, .ok ()) => (s, .ok .self)

/-- `IOBase.__iter__`, _pyio.py:555-557: `self._checkClosed(); return self`. -/
def iter (w : World σ α) (s : σ) : σ × Except Exn (PV α) :=
  match checkClosed w s none with
  | (s, .error x) => (s, .error x)
  | (s, .ok ()) => (s, .ok .self)

/-- `IOBase.seek(self, pos, whence=0)`, _pyio.py:348-364, with positional arguments: the call
binds one or two of them, then `self._unsupported("seek")` (:341-344); neither is looked at. -/
def seek (cls : String) (s : σ) (args : List (IArg σ)) : σ × Except Exn (PV α) :=
  match args with
  | [] => (s, .error { e := .typeError "IOBase.seek() missing 1 required positional argument: 'pos'" })
  | [_] | [_, _] => (s, .error { e := pyUnsupported cls "seek" })
  | _ => (s, .error { e := .typeError s!"IOBase.seek() takes from 2 to 3 positional arguments but {args.length + 1} were given" })

/-- `for line in self` of `IOBase.readlines`, _pyio.py:576-581: append, `n += len(line)`,
`if n >= hint: break`. -/
def hintLoop (w : World σ α) (it : PV α) (hint : Int) :
    Nat → σ → Int → List (PV α) → Option (σ × Except Exn (List (PV α)))
  | 0, _, _, _ => none
  | f + 1, s, n, lines =>
    match w.next s it with
    | (s, .error x) => if x.stop then some (s, .ok lines.reverse) else some (s, .error x)
    | (s, .ok line) =>
      let lines := line :: lines
      match w.size s line with
      | (s, .error x) => some (s, .error x)
      | (s, .ok k) =>
        let n := n + k
        if n ≥ hint then some (s, .ok lines.reverse) else hintLoop w it hint f s n lines

/-- `IOBase.readlines(hint)`, _pyio.py:565-581, for `None` or an int: `list(self)`
(`list___init___impl`, the same `list_extend` as C) when `hint` is `None` or not positive. -/
def readlines (f : Nat) (w : World σ α) (s : σ) (hint : Option Int) : Option (σ × Except Exn (List (PV α))) :=
  match hint with
  | none => C.extendSelf f w s
  | some h =>
    if h ≤ 0 then C.extendSelf f w s
    else
      match C.getIter w s with
      | (s, .error x) => some (s, .error x)
      | (s, .ok it) => hintLoop w it h f s 0 []

end P

/-! ## The close family's object as a world -/

/-- The attribute error of an object without the flag. -/
def noFlag : Exn := { e := .named "AttributeError" "__IOBase_closed", attrErr := true }

/-- A `KObj` (`PyIO/IOBaseClose.lean`), whose `closed` is the base property: the flag attribute
exists once `close()` set it (`PyObject_SetAttr(self, "__IOBase_closed", Py_True)`,
iobase.c:284). -/
def kWorld : World KObj Unit where
  closed u := (u, .ok (.bool u.flag))
  flag u := (u, if u.flag then .ok (.bool true) else .error noFlag)
  truth u _ := (u, .ok true)
  iterSlot u := (u, .ok .self)
  isIter _ := true
  typeT _ := "IOBase"
  lenHint u := (u, .ok 8)
  next u _ := (u, .error { e := .stopIteration, stop := true })
  size u _ := (u, .ok 0)

end PyLean.PyIO.IOProto
