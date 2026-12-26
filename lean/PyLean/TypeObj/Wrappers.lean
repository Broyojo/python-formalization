import PyLean.TypeObj.Call

/-!
The thin public entry points of `Objects/object.c`, `Objects/abstract.c` and
`Objects/call.c`: string-keyed attribute and item access, `PySequence_*` and `PyMapping_*`
wrappers, and the `PyObject_Call*` family. C callers may pass NULL, which `null_error`
rejects; Python cannot, so these signatures have no NULL. A C string argument is a
`Name`. `tp_getattr` and `tp_setattr` are NULL in every type here (see `Slots.lean`).
-/

namespace PyLean.TypeObj

/-! ## Attributes by C string, `Objects/object.c:1180-1249` -/

/-- `PyObject_GetAttrString`. -/
def pyGetAttrString (rt : Rt) (v : Val) (n : Name) : M Val := rt.getAttr v n
/-- `PyObject_SetAttrString` and, with `none`, `PyObject_DelAttrString`. -/
def pySetAttrString (rt : Rt) (v : Val) (n : Name) (x : Option Val) : M Unit := rt.setAttr v n x
/-- `PyObject_DelAttr`. -/
def pyDelAttr (rt : Rt) (v : Val) (n : Name) : M Unit := rt.setAttr v n none
/-- `PyObject_GetOptionalAttrString`. -/
def pyGetOptionalAttrString (rt : Rt) (v : Val) (n : Name) : M (Option Val) :=
  rt.getOptionalAttr v n
/-- `PyObject_HasAttrWithError`, `PyObject_HasAttrStringWithError`. -/
def pyHasAttrWithError (rt : Rt) (v : Val) (n : Name) : M Bool := do
  pure (← rt.getOptionalAttr v n).isSome
/-- `PyObject_HasAttr`, `PyObject_HasAttrString`: errors are reported as unraisable and give
`False`. -/
def pyHasAttr (rt : Rt) (v : Val) (n : Name) : M Bool :=
  tryM (pyHasAttrWithError rt v n) (fun _ => pure false)

/-- `PyObject_Not`, `Objects/object.c:2167`. -/
def pyNot (rt : Rt) (v : Val) : M Bool := do
  let b ← rt.isTrue v
  pure (!b)

/-- `PyCallable_Check`, `Objects/object.c:2179`. -/
def pyCallableCheck (w : World) (x : Val) : Bool := (slotOf w (typeOf w x) .tp_call).isSome

/-- `_PyObject_IsAbstract`, `Objects/object.c:1252`, on a non-NULL object. -/
def pyIsAbstract (rt : Rt) (o : Val) : M Bool := do
  match ← rt.getOptionalAttr o "__isabstractmethod__" with
  | some x => rt.isTrue x
  | none => pure false

/-! ## `Py_Is`, `Objects/object.c:3384-3402` -/

/-- `Py_Is`. -/
def pyIs (x y : Val) : Bool := x.is y
def pyIsNone (x : Val) : Bool := x.is .none
def pyIsTrueObj (x : Val) : Bool := x.is (.bool true)
def pyIsFalseObj (x : Val) : Bool := x.is (.bool false)

/-! ## Abstract object layer -/

-- `PyObject_Type`, the `PyMapping_*` functions, `PyObject_DelItemString`, `PySequence_List`,
-- `PySequence_Fast` and `method_output_as_list` are in `AbstractCApi.lean`; `PySequence_Concat`,
-- `PySequence_Repeat` and their in-place forms are in `Protocol.lean`.

/-- `PySequence_Count`, `Objects/abstract.c:2231`. -/
def pySequenceCount (rt : Rt) (s o : Val) : M Int := pySequenceIterSearch rt s o .count
/-- `PySequence_Index`, `Objects/abstract.c:2261`. -/
def pySequenceIndex (rt : Rt) (s o : Val) : M Int := pySequenceIterSearch rt s o .index
/-- `PySequence_In`, `Objects/abstract.c:2255`. -/
def pySequenceIn (rt : Rt) (w' v : Val) : M Bool := pySequenceContains rt w' v

/-! ## Calls, `Objects/call.c` -/

/-- `PyObject_CallNoArgs`, `Objects/call.c:102`. -/
def pyCallNoArgs (rt : Rt) (f : Val) : M Val := rt.call f [] []
/-- `PyObject_CallOneArg`, `Objects/call.c:386`. -/
def pyCallOneArg (rt : Rt) (f a : Val) : M Val := rt.call f [a] []
/-- `PyObject_CallObject`, `Objects/call.c:460`: `args` must be a tuple. -/
def pyCallObject (rt : Rt) (f args : Val) : M Val := do
  let w ← getW
  match args with
  | .none => rt.call f [] []
  | _ =>
    match tupleOf w args with
    | some xs => rt.call f xs []
    | none => typeErr "argument list must be a tuple"
/-- `_PyObject_Call_Prepend`, `Objects/call.c:478`. -/
def pyCallPrepend (rt : Rt) (f obj : Val) (args : List Val) (kw : Kw) : M Val :=
  rt.call f (obj :: args) kw
/-- `PyObject_CallMethod` family: the attribute is looked up with `PyObject_GetAttr`. -/
def pyCallMethodNamed (rt : Rt) (o : Val) (n : Name) (args : List Val) : M Val := do
  let f ← rt.getAttr o n
  rt.call f args []
/-- `PyObject_VectorcallMethod`, `Objects/call.c:887`: unbound methods get `self`. -/
def pyVectorcallMethod (rt : Rt) (o : Val) (n : Name) (args : List Val) (kw : Kw) : M Val := do
  let (m, unbound) ← pyGetMethod rt o n
  if unbound then rt.call m (o :: args) kw else rt.call m args kw

/-- `PyVectorcall_NARGS`, `Objects/call.c:1105-1108` over `Include/cpython/abstract.h:32-36`: the offset flag is bit 63. -/
def vectorcallNargs (nargsf : Nat) : Nat := nargsf % 2 ^ 63

end PyLean.TypeObj
