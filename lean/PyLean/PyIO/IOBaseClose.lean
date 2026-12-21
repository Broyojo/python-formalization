import PyLean.PyIO.BaseStubs

/-!
`flush`, `close`, `__exit__` and finalization of `_io._IOBase` (`Modules/_io/iobase.c`,
3.15.2) and of `_pyio.IOBase` (`Lib/_pyio.py`), over a user subclass (`KObj`) that may
override `flush` (which may call `self.close()` again before answering: re-entrance), `close`
(which may keep a new reference to `self`), the `closed` property, and `__setattr__` (which may
refuse every attribute). `UObj` (`PyIO/Base.lean`) cannot express these, so the close family is
modelled here; its `flush`/`close` there are the non-re-entrant special case.

Every user method answers from a script (`Ret`: bytes, `None`, an int, or an exception) and
every call is logged. Exceptions carry their `__context__` one level deep (`KExc`), which is
what `_PyErr_ChainExceptions1` (C) and a `finally` clause (Python) set.

Scope: the flag lookup `iobase_is_closed` (`PyObject_HasAttrWithError`, iobase.c:81-84) and the
`closed` lookup succeed or fail only as `closedProp` says (no `__getattr__`/`__getattribute__`
override); `PyObject_IsTrue` of `closed` does not raise (`IRet` has no raising `__bool__`);
`repr(self)` in the unraisable message does not raise.
-/

namespace PyLean.PyIO

open PyLean

/-- An exception and its `__context__`. -/
structure KExc where
  e : PyExc
  ctx : Option PyExc := none
  deriving Repr, DecidableEq, Inhabited

abbrev KRes := Except KExc Val

/-- One call of an overriding `flush()`: `self.close()` first when `reclose` (its exception
propagates out of `flush`), then answer `r`. -/
structure FAct where
  reclose : Bool
  r : Ret
  deriving Repr, DecidableEq, Inhabited

/-- A logged event. -/
inductive KCall where
  /-- a call of the overriding `flush()` -/
  | flush
  /-- a call of the overriding `close()` -/
  | close
  /-- `__setattr__(name, ...)` -/
  | setattr (name : String)
  /-- `sys.unraisablehook` received an exception of this class -/
  | unraisable (cls : String)
  /-- `PyObject_ClearWeakRefs(self)`: the weak references die and their callbacks run -/
  | weakrefs
  deriving Repr, DecidableEq, Inhabited

structure KObj where
  /-- the private closed flag (`__IOBase_closed` in C, `_IOBase__closed` in `_pyio`) is set -/
  flag : Bool := false
  /-- `none`: `closed` is the base property, which reports the flag -/
  closedProp : Option IRet := none
  /-- `none`: `flush` is not overridden; an exhausted script answers `None` -/
  flushes : Option (List FAct) := none
  /-- `none`: `close` is not overridden; an exhausted script answers `None` -/
  closes : Option (List Ret) := none
  /-- `__setattr__` raises this for every attribute -/
  setFail : Option (String × String) := none
  /-- `self._finalizing` was set to `True` -/
  finalizing : Bool := false
  /-- the overriding `close()` stores a new reference to `self` -/
  keeps : Bool := false
  /-- a reference stored by `close()` is alive -/
  kept : Bool := false
  log : List KCall := []
  deriving Repr, DecidableEq, Inhabited

/-- The fields the close family reads (all but the log and `_finalizing`). -/
def KObj.core (u : KObj) : Bool × Option IRet × Option (List FAct) × Option (List Ret) ×
    Option (String × String) × Bool × Bool :=
  (u.flag, u.closedProp, u.flushes, u.closes, u.setFail, u.keeps, u.kept)

/-- What a scripted method answered, as a result. -/
def retRes : Ret → KRes
  | .raise c m => .error ⟨excOf c m, none⟩
  | .bytes b => .ok (.bytes b)
  | .none => .ok .none
  | .int n => .ok (.int n)

/-- `self.closed`: the base property reports the flag (`iobase_closed_get`, iobase.c:188-195;
`IOBase.closed`, _pyio.py:466-471), or the class's property answers. -/
def KObj.readClosed (u : KObj) : IRet :=
  match u.closedProp with
  | none => .bool u.flag
  | some r => r

/-- `setattr(self, name, True)` through the class's `__setattr__`: logged; refused with
`setFail`'s exception. -/
def KObj.setAttr (u : KObj) (name : String) : KObj × Option PyExc :=
  let u := { u with log := u.log ++ [KCall.setattr name] }
  match u.setFail with
  | some (c, m) => (u, some (excOf c m))
  | none => (u, none)

/-- The exception of a result, if any. -/
def KRes.exc? : KRes → Option PyExc
  | .error k => some k.e
  | .ok _ => none

/-- After `flush()` gave `r1`, setting the flag raised `e2` or not: `e2` with `r1`'s
exception as its `__context__`, else `r1`'s exception, else `None`.
C: `exc = PyErr_GetRaisedException(); rc2 = PyObject_SetAttr(...);
_PyErr_ChainExceptions1(exc)` (iobase.c:282-288); Python: the `finally` clause
(_pyio.py:395-399). -/
def chain (r1 : KRes) (e2 : Option PyExc) : KRes :=
  match e2 with
  | some e => .error ⟨e, r1.exc?⟩
  | none =>
    match r1 with
    | .error k => .error k
    | .ok _ => .ok .none

def fuelOut (u : KObj) : KObj × KRes := (u, .error ⟨.modelFuel, none⟩)

/-! ## The shared shape of `close`

C and `_pyio` close the same way and differ only in the base `flush` (`base`) and the
flag's attribute name (`attr`), so both are instances of one definition. -/

mutual
/-- `close()` of the base class: `_io__IOBase_close_impl` (iobase.c:270-291) with
`base := KC.flushBase`, `attr := "__IOBase_closed"`; `IOBase.close` (_pyio.py:390-399) with
`base := KP.flushBase`, `attr := "_IOBase__closed"`. -/
def closeG (base : KObj → KRes) (attr : String) : Nat → KObj → KObj × KRes
  | 0, u => fuelOut u
  | f + 1, u =>
    -- iobase.c:273-280 / _pyio.py:395: the private flag
    if u.flag then (u, .ok .none) else
    -- iobase.c:282 `_PyFile_Flush(self)` / _pyio.py:396-397 `try: self.flush()`
    let (u, r1) := flushCallG base attr f u
    -- iobase.c:283-288 / _pyio.py:398-399: set the flag, chaining the exceptions
    let (u, e2) := u.setAttr attr
    let u := if e2.isNone then { u with flag := true } else u
    (u, chain r1 e2)

/-- `self.flush()`: the override's next action, or the base `flush`. -/
def flushCallG (base : KObj → KRes) (attr : String) : Nat → KObj → KObj × KRes
  | 0, u => fuelOut u
  | f + 1, u =>
    match u.flushes with
    | none => (u, base u)
    | some [] => ({ u with log := u.log ++ [KCall.flush] }, .ok .none)
    | some (a :: as) =>
      let u := { u with log := u.log ++ [KCall.flush], flushes := some as }
      if a.reclose then
        match closeCallG base attr f u with
        | (u, .error k) => (u, .error k)
        | (u, .ok _) => (u, retRes a.r)
      else (u, retRes a.r)

/-- `self.close()`: the override's next answer (keeping a reference to `self` if it does), or
the base `close`. -/
def closeCallG (base : KObj → KRes) (attr : String) : Nat → KObj → KObj × KRes
  | 0, u => fuelOut u
  | f + 1, u =>
    match u.closes with
    | none => closeG base attr f u
    | some [] => ({ u with log := u.log ++ [KCall.close], kept := u.kept || u.keeps }, .ok .none)
    | some (r :: rs) =>
      ({ u with log := u.log ++ [KCall.close], closes := some rs, kept := u.kept || u.keeps }, retRes r)
end

/-- Enough fuel for every script: each level of re-entrance uses a flush action. -/
def KObj.fuel (u : KObj) : Nat := 3 * ((u.flushes.getD []).length + (u.closes.getD []).length) + 9

namespace KC

/-- `_io__IOBase_flush_impl`, iobase.c:171-185: `iobase_is_closed` (the private flag,
iobase.c:81-84), `None` when unset, `ValueError` when set. -/
def flushBase (u : KObj) : KRes :=
  if u.flag then .error ⟨.valueError "I/O operation on closed file.", none⟩ else .ok .none

def close : Nat → KObj → KObj × KRes := closeG flushBase "__IOBase_closed"
def flushCall : Nat → KObj → KObj × KRes := flushCallG flushBase "__IOBase_closed"
def closeCall : Nat → KObj → KObj × KRes := closeCallG flushBase "__IOBase_closed"

/-- `iobase_exit`, iobase.c:507-511: `return PyObject_CallMethodNoArgs(self, close)`, the
result of `close()` itself. -/
def exit (f : Nat) (u : KObj) : KObj × KRes := closeCall f u

/-- `iobase_finalize`, iobase.c:295-333. The caller's exception is saved and restored
(:302, :332), so nothing propagates. -/
def finalize (f : Nat) (u : KObj) : KObj :=
  -- :306-317: a missing `closed` or one that raises (any exception, cleared) means `closed = -1`
  match u.readClosed with
  | .raise _ _ => u
  | r =>
    if r.truthy then u else
    -- :319-320: `self._finalizing = True`, a failure cleared
    let (u, e) := u.setAttr "_finalizing"
    let u := if e.isNone then { u with finalizing := true } else u
    -- :321: `self.close()`; its exception goes to `sys.unraisablehook` (:322-325)
    match closeCall f u with
    | (u, .error k) => { u with log := u.log ++ [KCall.unraisable k.e.className] }
    | (u, .ok _) => u

end KC

namespace KP

/-- `IOBase.flush`, _pyio.py:380-385: `self._checkClosed()` (:473-478), which reads the
`closed` property: its exception, `ValueError` for a true value, else `None`. -/
def flushBase (u : KObj) : KRes :=
  match u.readClosed with
  | .raise c m => .error ⟨excOf c m, none⟩
  | r => if r.truthy then .error ⟨.valueError "I/O operation on closed file.", none⟩ else .ok .none

def close : Nat → KObj → KObj × KRes := closeG flushBase "_IOBase__closed"
def closeCall : Nat → KObj → KObj × KRes := closeCallG flushBase "_IOBase__closed"

/-- `IOBase.__exit__`, _pyio.py:487-489: `self.close()`, then `None`. -/
def exit (f : Nat) (u : KObj) : KObj × KRes :=
  match closeCall f u with
  | (u, .error k) => (u, .error k)
  | (u, .ok _) => (u, .ok .none)

/-- `IOBase.__del__`, _pyio.py:401-418, for a class without `_dealloc_warn`: `closed`'s
`AttributeError` returns, its other exceptions propagate, a true value returns, else
`self.close()`, whose exception propagates. -/
def del (f : Nat) (u : KObj) : KObj × KRes :=
  match u.readClosed with
  | .raise "AttributeError" _ => (u, .ok .none)
  | .raise c m => (u, .error ⟨excOf c m, none⟩)
  | r =>
    if r.truthy then (u, .ok .none) else
    match closeCall f u with
    | (u, .error k) => (u, .error k)
    | (u, .ok _) => (u, .ok .none)

end KP

/-! ## Object lifetime: `_PyIOBase_finalize` and `iobase_dealloc` -/

/-- An object and the garbage collector's view of it. -/
structure Life where
  o : KObj
  /-- `_PyGC_FINALIZED(self)`: `tp_finalize` already ran through `PyObject_CallFinalizer` -/
  finalized : Bool := false
  /-- the memory was released -/
  freed : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `PyObject_CallFinalizer`, Objects/object.c:578-593: `tp_finalize` (here
`iobase_finalize`) at most once, then the finalized flag. -/
def callFinalizer (f : Nat) (l : Life) : Life :=
  if l.finalized then l else { l with o := KC.finalize f l.o, finalized := true }

/-- `_PyIOBase_finalize`, iobase.c:335-349. From a destructor (`zombie`, refcount 0) it is
`PyObject_CallFinalizerFromDealloc` (Objects/object.c:595-631): the finalizer under a
temporary reference, and `-1` when it left a new reference (`close()` kept `self`);
otherwise `PyObject_CallFinalizer` and `0`. -/
def pyioFinalize (f : Nat) (zombie : Bool) (l : Life) : Life × Int :=
  if zombie then
    let l := { l with o := { l.o with kept := false } }
    let l := callFinalizer f l
    if l.o.kept then (l, -1) else (l, 0)
  else (callFinalizer f l, 0)

/-- `iobase_dealloc`, iobase.c:370-393: finalize; if that resurrected the object, stop
(the type's reference is kept for a heap type, :381-386); otherwise clear the weak references
(`FT_CLEAR_WEAKREFS`, :389, `PyObject_ClearWeakRefs`: their callbacks run) and free the object
(`tp_free`, :391). GC untracking (:388) and the `__dict__` clear (`Py_CLEAR(self->dict)`, :390)
only drop references (no finalization model, AGENTS.md scope). -/
def dealloc (f : Nat) (l : Life) : Life :=
  match pyioFinalize f true l with
  | (l, rc) =>
    if rc < 0 then l
    else { l with o := { l.o with log := l.o.log ++ [KCall.weakrefs] }, freed := true }

end PyLean.PyIO
