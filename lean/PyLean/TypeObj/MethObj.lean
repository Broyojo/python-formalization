import PyLean.TypeObj.DescrObj

/-!
Built-in methods and bound methods over arbitrary objects: `meth_richcompare`, `meth_hash`, `meth_reduce`, `meth_dealloc` and
`cfunction_enter_call` (`Objects/methodobject.c`, 3.15.2), `method_richcompare`, `method_hash` and `method_dealloc`
(`Objects/classobject.c`), at the level of the C slots.

As in `TypeObj/ObjProto.lean` an object is an identity (`Ref`), so two pointers are equal when the objects are the same one, and
every step that can run Python code (`__eq__` and `__hash__` of a function, the frame's builtins mapping, a weak reference callback,
the release of an object) is an arbitrary function of the interpreter state.

Scope: 64-bit pointers. The fields of these objects never change once they are made, so they do not depend on the state.
-/

namespace PyLean.TypeObj.MethObj

open PyLean PyLean.TypeObj PyLean.TypeObj.ObjProto PyLean.TypeObj.DescrObj

/-- `PyCFunctionObject` and `PyCMethodObject`, Include/cpython/methodobject.h:14-36; `none` is `NULL`. In `ml`, `fn` is the address
`ml_meth`: two `PyMethodDef`s can share one. -/
structure CFun (α : Type) where
  ml : MethodDef
  self : Option (Ref α)
  module : Option (Ref α) := .none
  cls : Option (Ref α) := .none
  deriving Repr, DecidableEq, Inhabited

/-- `PyMethodObject`: `im_func` and `im_self`. -/
structure Meth (α : Type) where
  func : Ref α
  self : Ref α
  deriving Repr, DecidableEq, Inhabited

/-- `DWorld` gives the types, `==`, `hash()`, the addresses, the lookup of `getattr` in the builtins of the frame and the room on
the C stack. -/
structure MWorld (σ α : Type) extends DWorld σ α where
  /-- `&PyCFunction_Type` and `&PyMethod_Type` -/
  cfunctionT : Ref α
  methodT : Ref α
  cfun : Ref α → CFun α
  meth : Ref α → Meth α
  /-- `PyModule_Check` -/
  isModule : σ → Ref α → Bool

variable {σ α : Type}

/-! ### `Objects/methodobject.c` -/

/-- `PyCFunction_Check`: an instance of a subtype, `builtin_method`, too. -/
def isCFunction [DecidableEq α] (w : MWorld σ α) (s : σ) (o : Ref α) : Bool := DescrObj.typeCheck w.toDWorld s o w.cfunctionT

/-- `meth_richcompare`, Objects/methodobject.c:317-340. -/
def methRichcompare [DecidableEq α] (w : MWorld σ α) (s : σ) (self other : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  if (op ≠ .eq ∧ op ≠ .ne) ∨ isCFunction w s self = false ∨ isCFunction w s other = false then (s, .ok .notImpl)
  else
    let a := w.cfun self
    let b := w.cfun other
    let eq : Bool := if a.self = b.self then decide (a.ml.fn = b.ml.fn) else false
    if op = .eq then (s, .ok (if eq then .bool true else .bool false))
    else (s, .ok (if eq then .bool false else .bool true))

/-- The address in a pointer, 0 for `NULL`. -/
def addrOf (w : MWorld σ α) : Option (Ref α) → Nat
  | .none => 0
  | some o => w.addr o

/-- `meth_hash`, Objects/methodobject.c:342-353. `PyObject_GenericHash` is `Py_HashPointer` (Python/pyhash.c:142-146). -/
def methHash (w : MWorld σ α) (s : σ) (self : Ref α) : Res σ α Int :=
  let a := w.cfun self
  let x := hashPointer (addrOf w a.self)
  let y := hashPointer a.ml.fn
  let x := x ^^^ y
  let x := if x = -1 then -2 else x
  (s, .ok x.toInt)

/-- What `meth_reduce` returns: the name, or `(f, (obj, name))`. -/
inductive Reduced (α : Type) where
  | name (s : String)
  | call (f obj : Ref α) (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- `meth_reduce`, Objects/methodobject.c:191-200. `Py_BuildValue("N(Os)", ...)` with a `NULL` first keeps the exception that is
set (Python/modsupport.c, `do_mktuple`). -/
def methReduceC (w : MWorld σ α) (s : σ) (self : Ref α) : Res σ α (Reduced α) :=
  let m := w.cfun self
  match m.self with
  | .none => (s, .ok (.name m.ml.name))
  | some o =>
    if w.isModule s o then (s, .ok (.name m.ml.name))
    else
      match getBuiltinGetattr w.toDWorld s with
      | (s, .error x) => (s, .error x)
      | (s, .ok f) => (s, .ok (.call f o m.ml.name))

/-- `cfunction_enter_call`, Objects/methodobject.c:425-432: `NULL` with an exception, or the address of the C function to run.
`_Py_EnterRecursiveCallTstate` is Include/internal/pycore_ceval.h:233-236, its error Python/ceval.c:329-332. -/
def cfunctionEnterCall (w : MWorld σ α) (s : σ) (func : Ref α) : Res σ α Nat :=
  match w.stack s with
  | some kb => (s, .error (stackErr kb " while calling a Python object"))
  | .none => (s, .ok (w.cfun func).ml.fn)

/-! ### `Objects/classobject.c` -/

/-- `method_richcompare`, Objects/classobject.c:224-250. `PyMethod_Check` is the exact type. `eq` is the result of
`PyObject_RichCompareBool`: `__eq__` of the functions is not called when they are the same object. -/
def methodRichcompareC [DecidableEq α] (w : MWorld σ α) (s : σ) (self other : Ref α) (op : CmpOp) : Res σ α (Ref α) :=
  if (op ≠ .eq ∧ op ≠ .ne) ∨ w.typeOf s self ≠ w.methodT ∨ w.typeOf s other ≠ w.methodT then (s, .ok .notImpl)
  else
    let a := w.meth self
    let b := w.meth other
    match pyObjectRichCompareBool w.toWorld s .none (some a.func) (some b.func) .eq with
    | (s, .error x) => (s, .error x)
    | (s, .ok eq) =>
      let eq : Bool := if eq then decide (a.self = b.self) else eq
      if op = .eq then (s, .ok (if eq then .bool true else .bool false))
      else (s, .ok (if eq then .bool false else .bool true))

/-- `method_hash`, Objects/classobject.c:280-295. An exception of `PyObject_Hash` is its return value -1, which it has in no other
case. -/
def methodHashC (w : MWorld σ α) (s : σ) (self : Ref α) : Res σ α Int :=
  let a := w.meth self
  let x := hashPointer (w.addr a.self)
  match w.pyHash s a.func with
  | (s, .error x) => (s, .error x)
  | (s, .ok y) =>
    let x := x ^^^ BitVec.ofInt 64 y
    let x := if x = -1 then -2 else x
    (s, .ok x.toInt)

/-! ### The two deallocators -/

/-- A weak reference: without a callback, or with one, a function of the state that may raise. Its argument tells whether calling
the reference still gives the object. -/
inductive WRef (σ α : Type) where
  | basic
  | cb (f : Bool → σ → σ × Option (Exn α))

/-- `PyObject_ClearWeakRefs`, Objects/weakrefobject.c:1035-1117: the references without a callback at the head are cleared
(:1057-1066), then every other one is cleared and collected (:1085-1103), and only then do the callbacks run, in the order of the
list, the newest first (:1105-1111). `handle_callback` (:1016-1027) hands an exception to `sys.unraisablehook` and goes on. The
result has these exceptions in order. Not modelled: a reference that is dying itself (:1091) and the `MemoryError` of :1076. -/
def clearWeakRefs : List (WRef σ α) → σ → σ × List (Exn α)
  | [], s => (s, [])
  | .basic :: l, s => clearWeakRefs l s
  | .cb f :: l, s =>
    let (s, x) := f false s
    let (s, xs) := clearWeakRefs l s
    (s, x.toList ++ xs)

/-- `FT_CLEAR_WEAKREFS`, Include/internal/pycore_weakref.h:46-52. -/
def ftClearWeakrefs (l : List (WRef σ α)) (s : σ) : σ × List (Exn α) := if l.isEmpty then (s, []) else clearWeakRefs l s

/-- `Py_XDECREF(o)`; `drop` is what the release of a reference does, which for a last one can run anything. -/
def xdecref (drop : Ref α → σ → σ) : Option (Ref α) → σ → σ
  | .none, s => s
  | some o, s => drop o s

/-- `PyCFunction_GET_CLASS`, Include/cpython/methodobject.h:59-65. -/
def getClass (m : CFun α) : Option (Ref α) := if m.ml.flags &&& METH_METHOD ≠ 0 then m.cls else .none

/-- `meth_dealloc`, Objects/methodobject.c:166-189: the weak references (:171), then the class (:178), `m_self` (:179) and
`m_module` (:180). The rest (:170, :181-188) gives the memory back. -/
def methDealloc (w : MWorld σ α) (drop : Ref α → σ → σ) (self : Ref α) (weakrefs : List (WRef σ α)) (s : σ) : σ × List (Exn α) :=
  let m := w.cfun self
  let (s, xs) := ftClearWeakrefs weakrefs s
  let s := xdecref drop (getClass m) s
  let s := xdecref drop m.self s
  let s := xdecref drop m.module s
  (s, xs)

/-- `method_dealloc`, Objects/classobject.c:212-222: the weak references (:217), then `im_func` (:218) and `im_self` (:219). -/
def methodDealloc (w : MWorld σ α) (drop : Ref α → σ → σ) (self : Ref α) (weakrefs : List (WRef σ α)) (s : σ) :
    σ × List (Exn α) :=
  let im := w.meth self
  let (s, xs) := ftClearWeakrefs weakrefs s
  let s := drop im.func s
  let s := xdecref drop (some im.self) s
  (s, xs)

end PyLean.TypeObj.MethObj
