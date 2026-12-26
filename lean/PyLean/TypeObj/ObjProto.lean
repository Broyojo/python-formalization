import PyLean.TypeObj.Attr

/-!
Printing, comparing and testing arbitrary objects: `PyObject_Repr`, `PyObject_Str`,
`do_richcompare`, `PyObject_RichCompare`, `PyObject_RichCompareBool` and `PyObject_IsTrue`
(`Objects/object.c`, 3.15.2), at the level of the C slots.

`TypeObj/Protocol.lean` runs these functions inside an interpreter with its own classes. Here
the objects are arbitrary. A `World σ α` gives, for a whole interpreter state `σ`, what every
type has in its slots, and each slot is any function of the state: it may change the state (the
types of the operands included), answer any object, `NotImplemented` or not, or raise anything.
A type is an object like any other and `Py_TYPE(v)` is read from the current state, again
wherever the C code reads it again. So a theorem over every `World` also fixes which slots are
called, with which arguments, how often and in which order.

Scope: the allocation of a new `str` does not fail, and passing the hard limit of the C stack
while an overflow is being handled (`Py_FatalError`, Python/ceval.c:306-318) is not modelled.
-/

namespace PyLean.TypeObj.ObjProto

open PyLean PyLean.TypeObj

/-- A Python object: one of the constants the C code compares by address, or any other.
Equality of `Ref`s is identity of objects. -/
inductive Ref (α : Type) where
  | none
  | bool (b : Bool)
  | notImpl
  | obj (a : α)
  deriving Repr, DecidableEq, Inhabited

/-- A raised exception. -/
structure Exn (α : Type) where
  /-- the name of its class -/
  cls : String
  msg : String
  /-- `PyErr_ExceptionMatches(PyExc_AttributeError)`: true for subclasses too -/
  attrErr : Bool := false
  /-- the `name` and `obj` fields of a `PyAttributeErrorObject`; `none` is `NULL` -/
  name : Option (Ref α) := .none
  obj : Option (Ref α) := .none
  /-- the class overrides what `PyObject_SetAttr(exc, "name" or "obj", ...)` does; never so for
  the exceptions made by the C code below -/
  hooked : Bool := false
  /-- the exception object, when it was not made by the C code below -/
  self : Option α := .none
  deriving Repr, DecidableEq, Inhabited

instance {ε β : Type} [DecidableEq ε] [DecidableEq β] : DecidableEq (Except ε β)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- The state after a call, and its value or the exception it raised. -/
abbrev Res (σ α β : Type) := σ × Except (Exn α) β

structure World (σ α : Type) where
  /-- `PyErr_CheckSignals()`: runs the handlers of pending signals, which may raise -/
  signals : σ → σ × Option (Exn α)
  /-- `_Py_EnterRecursiveCall`: `some kb` when the C stack is past its soft limit with `kb` kB
  used, `none` when there is room (or an overflow is being handled) -/
  stack : σ → Option Int
  /-- `Py_TYPE` -/
  typeOf : σ → Ref α → Ref α
  /-- `tp_name` of a type -/
  tpName : σ → Ref α → String
  /-- the fully qualified name of a type, which `%T` prints for an object of that type -/
  typeT : σ → Ref α → String
  /-- the address `%p` prints -/
  addr : Ref α → Nat
  /-- `PyUnicode_Check` -/
  isStr : Ref α → Bool
  /-- `PyUnicode_CheckExact` -/
  isStrExact : Ref α → Bool
  /-- `PyType_IsSubtype` -/
  isSubtype : σ → Ref α → Ref α → Bool
  tpRepr : σ → Ref α → Option (σ → Ref α → Res σ α (Ref α))
  tpStr : σ → Ref α → Option (σ → Ref α → Res σ α (Ref α))
  tpRichcompare : σ → Ref α → Option (σ → Ref α → Ref α → CmpOp → Res σ α (Ref α))
  /-- `tp_as_number->nb_bool`; `none` also when `tp_as_number` is `NULL`. The slots return a C
  integer that is not negative, or raise. -/
  nbBool : σ → Ref α → Option (σ → Ref α → Res σ α Nat)
  mpLength : σ → Ref α → Option (σ → Ref α → Res σ α Nat)
  sqLength : σ → Ref α → Option (σ → Ref α → Res σ α Nat)
  /-- `__FILE__` of `Objects/object.c` in this build -/
  file : String

/-- What a function that makes strings returns: an object it was given, or a new exact `str`. -/
inductive Out (α : Type) where
  | ref (r : Ref α)
  | str (s : String)
  deriving Repr, DecidableEq, Inhabited

variable {σ α : Type}

def typeErr (m : String) : Exn α := { cls := "TypeError", msg := m }

/-- The error of `_Py_CheckRecursiveCall`, Python/ceval.c:329-332. -/
def stackErr (kb : Int) (where_ : String) : Exn α :=
  { cls := "RecursionError", msg := s!"Stack overflow (used {kb} kB){where_}" }

/-- `%p` in `PyUnicode_FromFormat`. -/
def hexAddr (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

/-- `PyObject_Repr`, Objects/object.c:760-798. The argument may be `NULL`. -/
def pyObjectRepr (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  match w.signals s with
  | (s, some x) => (s, .error x)
  | (s, .none) =>
    match v with
    | .none => (s, .ok (.str "<NULL>"))
    | some v =>
      match w.tpRepr s (w.typeOf s v) with
      | .none => (s, .ok (.str s!"<{w.tpName s (w.typeOf s v)} object at {hexAddr (w.addr v)}>"))
      | some f =>
        match w.stack s with
        | some kb => (s, .error (stackErr kb " while getting the repr of an object"))
        | .none =>
          match f s v with
          | (s, .error x) => (s, .error x)
          | (s, .ok res) =>
            if !w.isStr res then
              (s, .error (typeErr s!"{w.typeT s (w.typeOf s v)}.__repr__() must return a str, not {w.typeT s (w.typeOf s res)}"))
            else (s, .ok (.ref res))

/-- `PyObject_Str`, Objects/object.c:801-841. -/
def pyObjectStr (w : World σ α) (s : σ) (v : Option (Ref α)) : Res σ α (Out α) :=
  match w.signals s with
  | (s, some x) => (s, .error x)
  | (s, .none) =>
    match v with
    | .none => (s, .ok (.str "<NULL>"))
    | some v =>
      if w.isStrExact v then (s, .ok (.ref v))
      else
        match w.tpStr s (w.typeOf s v) with
        | .none => pyObjectRepr w s (some v)
        | some f =>
          match w.stack s with
          | some kb => (s, .error (stackErr kb " while getting the str of an object"))
          | .none =>
            match f s v with
            | (s, .error x) => (s, .error x)
            | (s, .ok res) =>
              if !w.isStr res then
                (s, .error (typeErr s!"{w.typeT s (w.typeOf s v)}.__str__() must return a str, not {w.typeT s (w.typeOf s res)}"))
              else (s, .ok (.ref res))

/-- `do_richcompare`, Objects/object.c:1049-1094. `none` in `r` is `res == Py_NotImplemented`:
the code goes on. -/
def doRichcompare [DecidableEq α] (w : World σ α) (s : σ) (v u : Ref α) (op : CmpOp) :
    Res σ α (Ref α) :=
  -- :1055-1063
  let first : σ × Bool × Option (Except (Exn α) (Ref α)) :=
    if w.typeOf s v ≠ w.typeOf s u ∧ w.isSubtype s (w.typeOf s u) (w.typeOf s v) then
      match w.tpRichcompare s (w.typeOf s u) with
      | .none => (s, false, .none)
      | some f =>
        match f s u v op.swapped with
        | (s, .ok .notImpl) => (s, true, .none)
        | (s, r) => (s, true, some r)
    else (s, false, .none)
  match first with
  | (s, _, some r) => (s, r)
  | (s, checkedReverseOp, .none) =>
    -- :1064-1069
    let second : σ × Option (Except (Exn α) (Ref α)) :=
      match w.tpRichcompare s (w.typeOf s v) with
      | .none => (s, .none)
      | some f =>
        match f s v u op with
        | (s, .ok .notImpl) => (s, .none)
        | (s, r) => (s, some r)
    match second with
    | (s, some r) => (s, r)
    | (s, .none) =>
      -- :1070-1075
      let third : σ × Option (Except (Exn α) (Ref α)) :=
        if checkedReverseOp then (s, .none)
        else
          match w.tpRichcompare s (w.typeOf s u) with
          | .none => (s, .none)
          | some f =>
            match f s u v op.swapped with
            | (s, .ok .notImpl) => (s, .none)
            | (s, r) => (s, some r)
      match third with
      | (s, some r) => (s, r)
      | (s, .none) =>
        -- :1078-1092
        match op with
        | .eq => (s, .ok (.bool (v = u)))
        | .ne => (s, .ok (.bool (v ≠ u)))
        | op => (s, .error (typeErr s!"'{op.str}' not supported between instances of '{trunc 100 (w.tpName s (w.typeOf s v))}' and '{trunc 100 (w.tpName s (w.typeOf s u))}'"))

/-- `PyObject_RichCompare`, Objects/object.c:1100-1117. `pending` is the exception that is set
when it is called; the operands may be `NULL`. -/
def pyObjectRichCompare [DecidableEq α] (w : World σ α) (s : σ) (pending : Option (Exn α))
    (v u : Option (Ref α)) (op : CmpOp) : Res σ α (Ref α) :=
  match v, u with
  | some v, some u =>
    match w.stack s with
    | some kb => (s, .error (stackErr kb " in comparison"))
    | .none => doRichcompare w s v u op
  | _, _ =>
    match pending with
    | some x => (s, .error x)
    | .none => (s, .error { cls := "SystemError", msg := s!"{w.file}:1107: bad argument to internal function" })

/-- `PyObject_IsTrue`, Objects/object.c:2139-2161; `Except.error` is the return value -1. -/
def pyObjectIsTrue (w : World σ α) (s : σ) (v : Ref α) : Res σ α Bool :=
  let done : Res σ α Nat → Res σ α Bool
    | (s, .error x) => (s, .error x)
    | (s, .ok n) => (s, .ok (decide (n > 0)))
  match v with
  | .bool true => (s, .ok true)
  | .bool false => (s, .ok false)
  | .none => (s, .ok false)
  | v =>
    match w.nbBool s (w.typeOf s v) with
    | some f => done (f s v)
    | .none =>
      match w.mpLength s (w.typeOf s v) with
      | some f => done (f s v)
      | .none =>
        match w.sqLength s (w.typeOf s v) with
        | some f => done (f s v)
        | .none => (s, .ok true)

/-- Objects/object.c:1136-1147, from the result of `PyObject_RichCompare` on: `PyBool_Check(res)`
holds for the two constants only. -/
def truthOfCompare (w : World σ α) : Res σ α (Ref α) → Res σ α Bool
  | (s, .error x) => (s, .error x)
  | (s, .ok (.bool b)) => (s, .ok b)
  | (s, .ok res) => pyObjectIsTrue w s res

/-- `PyObject_RichCompareBool`, Objects/object.c:1122-1148; `Except.error` is the return
value -1. -/
def pyObjectRichCompareBool [DecidableEq α] (w : World σ α) (s : σ) (pending : Option (Exn α))
    (v u : Option (Ref α)) (op : CmpOp) : Res σ α Bool :=
  if v = u then
    match op with
    | .eq => (s, .ok true)
    | .ne => (s, .ok false)
    | op => truthOfCompare w (pyObjectRichCompare w s pending v u op)
  else truthOfCompare w (pyObjectRichCompare w s pending v u op)

end PyLean.TypeObj.ObjProto
