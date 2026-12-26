import PyLean.TypeObj.ObjProto

/-!
Descriptors, method-wrappers and properties over arbitrary objects: `descr_check`, `method_get`,
`wrapperdescr_get`, `descr_reduce`, `wrapper_richcompare`, `wrapper_hash`, `wrapper_reduce`,
`property_descr_get` and `property_copy` (`Objects/descrobject.c`, 3.15.2), at the level of the
C slots.

As in `TypeObj/ObjProto.lean`, every step that can run Python code (a `__repr__`, a getter, a
class called by `property_copy`, the frame's builtins mapping) is an arbitrary function of the
interpreter state: it may change the state, answer anything or raise. What the C code reads again
after such a step is read again here.

Scope: 64-bit pointers. The fields of a descriptor and of a method-wrapper never change once it is
made, so they do not depend on the state; those of a property do.
-/

namespace PyLean.TypeObj.DescrObj

open PyLean PyLean.TypeObj PyLean.TypeObj.ObjProto

/-- `PyMethodDef`: `ml_name`, `ml_flags`, and which C function it is. -/
structure MethodDef where
  name : String
  flags : Nat
  fn : Nat
  deriving Repr, DecidableEq, Inhabited

/-- `PyDescrObject` with the `d_method` of a method descriptor: `d_type`, `d_name` (`none` is
`NULL`) and `*d_method`. -/
structure Descr (α : Type) where
  type : Ref α
  name : Option (Ref α)
  method : MethodDef := default
  deriving Repr, DecidableEq, Inhabited

/-- `wrapperobject`, Objects/descrobject.c:1324-1328. -/
structure Wrapper (α : Type) where
  descr : Ref α
  self : Ref α
  deriving Repr, DecidableEq, Inhabited

/-- `propertyobject`; `none` is `NULL`. -/
structure Prop' (α : Type) where
  get : Option (Ref α) := .none
  set : Option (Ref α) := .none
  del : Option (Ref α) := .none
  doc : Option (Ref α) := .none
  name : Option (Ref α) := .none
  getterDoc : Bool := false
  deriving Repr, DecidableEq, Inhabited

structure DWorld (σ α : Type) extends ObjProto.World σ α where
  /-- the text of a `str` -/
  strText : Ref α → String
  /-- `repr()` of a new exact `str` with this text -/
  strRepr : String → String
  /-- `PyType_Check` -/
  isType : σ → Ref α → Bool
  /-- `&_PyMethodWrapper_Type`, `&PyProperty_Type` -/
  wrapperT : Ref α
  propertyT : Ref α
  /-- the fields of a descriptor, a method-wrapper and a property (or an instance of a subclass) -/
  descr : Ref α → Descr α
  wrapper : Ref α → Wrapper α
  prop : σ → Ref α → Prop' α
  /-- storing `prop_name` -/
  setPropName : σ → Ref α → Option (Ref α) → σ
  /-- `PyObject_CallOneArg`, `PyObject_CallFunctionObjArgs` -/
  call : σ → Ref α → List (Ref α) → Res σ α (Ref α)
  /-- `PyObject_GetOptionalAttr(o, "__name__")` -/
  optName : σ → Ref α → Res σ α (Option (Ref α))
  /-- `PyMapping_GetOptionalItem(PyEval_GetBuiltins(), "getattr")`: `none` when it is not there -/
  lookupGetattr : σ → Res σ α (Option (Ref α))
  /-- `PyType_GetQualName`: the `ht_qualname` of a heap type, a new `str` for a static one -/
  qualName : σ → Ref α → Except (Exn α) (Out α)
  /-- the `MemoryError` when the next object cannot be allocated -/
  oom : σ → Option (Exn α)
  /-- `obj.__class__` and `hash(obj)`: what the functions below never ask -/
  pyClass : σ → Ref α → Ref α
  pyHash : σ → Ref α → Res σ α Int

/-- What `tp_descr_get` returns: an object that was there, or a new one. -/
inductive Got (α : Type) where
  | ref (r : Ref α)
  /-- a new `PyCFunctionObject`, or a new `PyCMethodObject` when `cls` (`mm_class`) is given -/
  | builtin (ml : MethodDef) (self : Ref α) (module cls : Option (Ref α))
  /-- a new `wrapperobject` -/
  | wrapper (descr self : Ref α)
  deriving Repr, DecidableEq, Inhabited

/-- `(f, (obj, name))`, what the two `__reduce__` return. -/
structure GetattrCall (α : Type) where
  f : Ref α
  obj : Ref α
  name : Ref α
  deriving Repr, DecidableEq, Inhabited

variable {σ α : Type}

def sysErr (m : String) : Exn α := { cls := "SystemError", msg := m }
def attrErr (m : String) : Exn α := { cls := "AttributeError", msg := m, attrErr := true }

/-- `descr_name`, Objects/descrobject.c:33-39. -/
def descrName (w : DWorld σ α) (d : Descr α) : Option (Ref α) :=
  match d.name with
  | some n => if w.isStr n then some n else .none
  | .none => .none

/-- `'%V'` with `descr_name(descr)` and `"?"`. -/
def descrNameV (w : DWorld σ α) (d : Descr α) : String :=
  match descrName w d with
  | some n => w.strText n
  | .none => "?"

/-- `PyObject_TypeCheck`, Include/object.h. -/
def typeCheck [DecidableEq α] (w : DWorld σ α) (s : σ) (obj type : Ref α) : Bool :=
  w.typeOf s obj = type || w.isSubtype s (w.typeOf s obj) type

/-- `descr_check`, Objects/descrobject.c:79-92; `Except.error` is the return value -1. -/
def descrCheck [DecidableEq α] (w : DWorld σ α) (s : σ) (self obj : Ref α) : Res σ α Unit :=
  let d := w.descr self
  if !typeCheck w s obj d.type then
    (s, .error (ObjProto.typeErr s!"descriptor '{descrNameV w d}' for '{trunc 100 (w.tpName s d.type)}' objects doesn't apply to a '{trunc 100 (w.tpName s (w.typeOf s obj))}' object"))
  else (s, .ok ())

/-- `METH_METHOD`, Include/cpython/methodobject.h. -/
def METH_METHOD : Nat := 0x200

/-- The `switch` of `PyCMethod_New`, Objects/methodobject.c:51-79: the calling conventions it
knows. The mask is `METH_VARARGS | METH_FASTCALL | METH_NOARGS | METH_O | METH_KEYWORDS |
METH_METHOD`. -/
def knownFlags (flags : Nat) : Bool :=
  [0x1, 0x3, 0x80, 0x82, 0x4, 0x8, 0x282].contains (flags &&& 0x28f)

/-- `PyCMethod_New`, Objects/methodobject.c:46-122 (`PyCFunction_NewEx` is it with no class). -/
def pyCMethodNew (w : DWorld σ α) (s : σ) (ml : MethodDef) (self : Ref α)
    (module cls : Option (Ref α)) : Res σ α (Got α) :=
  if !knownFlags ml.flags then (s, .error (sysErr s!"{ml.name}() method: bad call flags"))
  else if ml.flags &&& METH_METHOD ≠ 0 then
    match cls with
    | .none => (s, .error (sysErr "attempting to create PyCMethod with a METH_METHOD flag but no class"))
    | some c =>
      match w.oom s with
      | some x => (s, .error x)
      | .none => (s, .ok (.builtin ml self module (some c)))
  else
    match cls with
    | some _ => (s, .error (sysErr "attempting to create PyCFunction with class but no METH_METHOD flag"))
    | .none =>
      match w.oom s with
      | some x => (s, .error x)
      | .none => (s, .ok (.builtin ml self module .none))

/-- `method_get`, Objects/descrobject.c:137-160. `obj` and `type` may be `NULL`. -/
def methodGet [DecidableEq α] (w : DWorld σ α) (s : σ) (self : Ref α) (obj type : Option (Ref α)) :
    Res σ α (Got α) :=
  let d := w.descr self
  match obj with
  | .none => (s, .ok (.ref self))
  | some obj =>
    match descrCheck w s self obj with
    | (s, .error x) => (s, .error x)
    | (s, .ok ()) =>
      if d.method.flags &&& METH_METHOD ≠ 0 then
        match type with
        | .none => pyCMethodNew w s d.method obj .none (some d.type)
        | some t =>
          if w.isType s t then pyCMethodNew w s d.method obj .none (some d.type)
          else (s, .error (ObjProto.typeErr s!"descriptor '{descrNameV w d}' needs a type, not '{w.tpName s (w.typeOf s t)}', as arg 2"))
      else pyCMethodNew w s d.method obj .none .none

/-- `PyWrapper_New`, Objects/descrobject.c:1511-1529, for an object the descriptor accepts. -/
def pyWrapperNew (w : DWorld σ α) (s : σ) (d self : Ref α) : Res σ α (Got α) :=
  match w.oom s with
  | some x => (s, .error x)
  | .none => (s, .ok (.wrapper d self))

/-- `wrapperdescr_get`, Objects/descrobject.c:203-214. -/
def wrapperdescrGet [DecidableEq α] (w : DWorld σ α) (s : σ) (self : Ref α)
    (obj _type : Option (Ref α)) : Res σ α (Got α) :=
  match obj with
  | .none => (s, .ok (.ref self))
  | some obj =>
    match descrCheck w s self obj with
    | (s, .error x) => (s, .error x)
    | (s, .ok ()) => pyWrapperNew w s self obj

/-- `_PyEval_GetBuiltin(&_Py_ID(getattr))`, Python/ceval.c:2650-2658. -/
def getBuiltinGetattr (w : DWorld σ α) (s : σ) : Res σ α (Ref α) :=
  match w.lookupGetattr s with
  | (s, .error x) => (s, .error x)
  | (s, .ok .none) => (s, .error (attrErr "getattr"))
  | (s, .ok (some f)) => (s, .ok f)

/-- `Py_BuildValue("N(OO)", f, obj, name)`: a `NULL` for `f` keeps the exception that is set
(Python/modsupport.c, `do_mktuple`), a `NULL` name with none set is a `SystemError`. -/
def buildGetattr (obj : Ref α) (name : Option (Ref α)) : Res σ α (Ref α) → Res σ α (GetattrCall α)
  | (s, .error x) => (s, .error x)
  | (s, .ok f) =>
    match name with
    | .none => (s, .error (sysErr "NULL object passed to Py_BuildValue"))
    | some n => (s, .ok ⟨f, obj, n⟩)

/-- `descr_reduce`, Objects/descrobject.c:629-635. -/
def descrReduce (w : DWorld σ α) (s : σ) (self : Ref α) : Res σ α (GetattrCall α) :=
  buildGetattr (w.descr self).type (w.descr self).name (getBuiltinGetattr w s)

/-- `wrapper_reduce`, Objects/descrobject.c:1392-1398. -/
def wrapperReduce (w : DWorld σ α) (s : σ) (self : Ref α) : Res σ α (GetattrCall α) :=
  let wp := w.wrapper self
  buildGetattr wp.self (w.descr wp.descr).name (getBuiltinGetattr w s)

/-- `wrapper_richcompare`, Objects/descrobject.c:1343-1367. -/
def wrapperRichcompare [DecidableEq α] (w : DWorld σ α) (s : σ) (a b : Ref α) (op : CmpOp) :
    Res σ α (Ref α) :=
  if (op ≠ .eq ∧ op ≠ .ne) ∨ w.typeOf s a ≠ w.wrapperT ∨ w.typeOf s b ≠ w.wrapperT then
    (s, .ok .notImpl)
  else
    let wa := w.wrapper a
    let wb := w.wrapper b
    let eq := wa.descr = wb.descr ∧ wa.self = wb.self
    if eq ↔ op = .eq then (s, .ok (.bool true)) else (s, .ok (.bool false))

/-- `_Py_HashPointerRaw`, Include/internal/pycore_pyhash.h:9-21: the address rotated right by 4. -/
def hashPointerRaw (p : Nat) : BitVec 64 := (BitVec.ofNat 64 p).rotateRight 4

/-- `Py_HashPointer`, Python/pyhash.c:132-140. -/
def hashPointer (p : Nat) : BitVec 64 :=
  let hash := hashPointerRaw p
  if hash = -1 then -2 else hash

/-- `wrapper_hash`, Objects/descrobject.c:1369-1380. `PyObject_GenericHash` is `Py_HashPointer`
(Python/pyhash.c:142-146). -/
def wrapperHash (w : DWorld σ α) (s : σ) (self : Ref α) : Res σ α Int :=
  let wp := w.wrapper self
  let x := hashPointer (w.addr wp.self)
  let y := hashPointer (w.addr wp.descr)
  let x := x ^^^ y
  let x := if x = -1 then -2 else x
  (s, .ok x.toInt)

/-- `property_name`, Objects/descrobject.c:1670-1682. -/
def propertyName (w : DWorld σ α) (s : σ) (self : Ref α) : Res σ α (Option (Ref α)) :=
  match (w.prop s self).name with
  | some n => (s, .ok (some n))
  | .none =>
    match (w.prop s self).get with
    | .none => (s, .ok .none)
    | some g => w.optName s g

/-- `%R` in `PyUnicode_FromFormat`: the text of `PyObject_Repr(o)`. -/
def reprText (w : DWorld σ α) (s : σ) : Out α → Res σ α String
  | .ref r =>
    match pyObjectRepr w.toWorld s (some r) with
    | (s, .error x) => (s, .error x)
    | (s, .ok (.ref t)) => (s, .ok (w.strText t))
    | (s, .ok (.str t)) => (s, .ok t)
  | .str t =>
    match w.signals s with
    | (s, some x) => (s, .error x)
    | (s, .none) =>
      match w.stack s with
      | some kb => (s, .error (stackErr kb " while getting the repr of an object"))
      | .none => (s, .ok (w.strRepr t))

/-- `property_descr_get`, Objects/descrobject.c:1684-1718. An exception while `PyErr_Format`
makes its text replaces the `AttributeError` (Python/errors.c:1219-1234). -/
def propertyDescrGet [DecidableEq α] (w : DWorld σ α) (s : σ) (self : Ref α)
    (obj _type : Option (Ref α)) : Res σ α (Ref α) :=
  match obj with
  | .none => (s, .ok self)
  | some .none => (s, .ok self)
  | some obj =>
    match (w.prop s self).get with
    | .none =>
      match propertyName w s self with
      | (s, .error x) => (s, .error x)
      | (s, .ok propname) =>
        match propname, w.qualName s (w.typeOf s obj) with
        | some propname, .ok qualname =>
          match reprText w s (.ref propname) with
          | (s, .error x) => (s, .error x)
          | (s, .ok a) =>
            match reprText w s qualname with
            | (s, .error x) => (s, .error x)
            | (s, .ok b) => (s, .error (attrErr s!"property {a} of {b} object has no getter"))
        | .none, .ok qualname =>
          match reprText w s qualname with
          | (s, .error x) => (s, .error x)
          | (s, .ok b) => (s, .error (attrErr s!"property of {b} object has no getter"))
        | _, .error _ => (s, .error (attrErr "property has no getter"))
    | some g => w.call s g [obj]

/-- `arg == NULL || arg == Py_None ? (old ? old : Py_None) : arg`. -/
def copyArg [DecidableEq α] (arg old : Option (Ref α)) : Ref α :=
  if arg = .none ∨ arg = some .none then old.getD .none else arg.getD .none

/-- `property_copy`, Objects/descrobject.c:1785-1821. `prop_name` is read after the call. -/
def propertyCopy [DecidableEq α] (w : DWorld σ α) (s : σ) (old : Ref α)
    (get set del : Option (Ref α)) : Res σ α (Ref α) :=
  let type := w.typeOf s old
  let p := w.prop s old
  let get := copyArg get p.get
  let set := copyArg set p.set
  let del := copyArg del p.del
  let doc := if p.getterDoc ∧ get ≠ .none then .none else p.doc.getD .none
  match w.call s type [get, set, del, doc] with
  | (s, .error x) => (s, .error x)
  | (s, .ok new) =>
    if typeCheck w s new w.propertyT then (w.setPropName s new (w.prop s old).name, .ok new)
    else (s, .ok new)

end PyLean.TypeObj.DescrObj
