import PyLean.CoreLibs.Mobj.AttrLaws

/-! Modules as objects: their start, repr(), dir(), annotations, and the functions of the C API for name, file and doc. Objects/moduleobject.c, CPython 3.15.2 -/

namespace PyLean.CoreLibs.Mobj

open PyLean.CoreLibs.Blt

variable {O E S α β : Type}

structure OEnv (O E S : Type) extends MEnv O E S where
  none : O
  one : O
  /-- the C object PyModule_Type -/
  moduleType : O
  isModule : O → Bool
  isDict : O → Bool
  /-- PyUnicode_CheckExact(), PyCallable_Check(), `%T` -/
  exactStr : O → Bool
  callable : O → Bool
  fullName : O → S → String
  /-- PyDict_SetItem(), PyDict_Pop() with the answer whether the key was there, PyDict_Keys(), a new dict -/
  setItem : O → O → O → Op E S Unit
  pop : O → O → Op E S Bool
  keys : O → Op E S O
  mkDict : S → O × S
  /-- PyObject_GetAttr(), PyObject_SetAttr() -/
  getAttr : O → O → Op E S O
  setAttr : O → O → O → Op E S Unit
  /-- new_module_notrack(): a new object of the type with an empty dictionary; and the store of md_name -/
  alloc : O → S → O × S
  setName : O → O → S → S
  /-- _module_repr() of importlib -/
  moduleRepr : O → Op E S O
  /-- PyUnicode_FromString() of the bytes before the null byte, PyUnicode_AsUTF8() up to a null byte -/
  fromC : List Nat → Op E S O
  utf8 : O → Op E S (List Nat)

/-- A step that cannot raise -/
def make (f : S → α × S) : L E S α := op fun s => (.ok (f s).1, (f s).2)

/-- module_init_dict() (:147-169) -/
def initDict_ (N : OEnv O E S) (m d name : O) (doc : Option O) : L E S Unit := do
  let doc := doc.getD N.none
  let _ ← op (N.setItem d (N.id "__name__") name)
  let _ ← op (N.setItem d (N.id "__doc__") doc)
  let _ ← op (N.setItem d (N.id "__package__") N.none)
  let _ ← op (N.setItem d (N.id "__loader__") N.none)
  let _ ← op (N.setItem d (N.id "__spec__") N.none)
  if N.exactStr name = true then make fun s => ((), N.setName m name s) else return ()
/-- module.__init__() (:1133-1137) -/
def modInit_ (N : OEnv O E S) (m name : O) (doc : Option O) : L E S Unit := initDict_ N m (N.dictOf m) name (some (doc.getD N.none))
/-- PyModule_NewObject() (:247-260) -/
def newObject_ (N : OEnv O E S) (name : O) : L E S O := do
  let m ← make (N.alloc N.moduleType)
  let _ ← initDict_ N m (N.dictOf m) name none
  return m
/-- PyModule_New() (:263-272) -/
def new_ (N : OEnv O E S) (name : List Nat) : L E S O := do
  let nameobj ← op (N.fromC name)
  newObject_ N nameobj
/-- PyModule_SetDocString() (:816-827) -/
def setDoc_ (N : OEnv O E S) (m : O) (doc : List Nat) : L E S Unit := do
  let v ← op (N.fromC doc)
  op (N.setAttr m (N.id "__doc__") v)
/-- PyModule_GetDict() (:830-837) -/
def getDict_ (N : OEnv O E S) (m : O) : L E S O :=
  if ¬N.isModule m = true then fail "SystemError" "Objects/moduleobject.c:833: bad argument to internal function" else return N.dictOf m
/-- PyModule_GetNameObject() (:876-902) -/
def nameObject_ (N : OEnv O E S) (m : O) : L E S O :=
  if ¬N.isModule m = true then fail "TypeError" "bad argument type for built-in operation" else
  if ¬N.isDict (N.dictOf m) = true then fail "SystemError" "nameless module" else do
  match ← op (N.getItem (N.dictOf m) (N.id "__name__")) with
  | none => fail "SystemError" "nameless module"
  | some name => if ¬(N.chars name).isSome = true then fail "SystemError" "nameless module" else return name
/-- PyModule_GetName() (:905-914) -/
def getName_ (N : OEnv O E S) (m : O) : L E S (List Nat) := do
  let name ← nameObject_ N m
  op (N.utf8 name)
/-- _PyModule_GetFilenameObject() (:917-948) -/
def fileOrNone_ (N : OEnv O E S) (m : O) : L E S O :=
  if ¬N.isModule m = true then fail "TypeError" "bad argument type for built-in operation" else do
  match ← op (N.getItem (N.dictOf m) (N.id "__file__")) with
  | none => return N.none
  | some f => if ¬(N.chars f).isSome = true then return N.none else return f
/-- PyModule_GetFilenameObject() (:951-962) -/
def fileObject_ (N : OEnv O E S) [DecidableEq O] (m : O) : L E S O := do
  let f ← fileOrNone_ N m
  if f = N.none then fail "SystemError" "module filename missing" else return f
/-- PyModule_GetFilename() (:965-975) -/
def getFile_ (N : OEnv O E S) [DecidableEq O] (m : O) : L E S (List Nat) := do
  let f ← fileObject_ N m
  op (N.utf8 f)
/-- module_repr() (:1168-1173) -/
def repr_ (N : OEnv O E S) (m : O) : L E S O := op (N.moduleRepr m)
/-- module_dir() (:1572-1602) -/
def dir_ (N : OEnv O E S) (m : O) : L E S O := do
  let dict ← (if N.exact m = true then return N.dictOf m else op (N.getAttr m (N.id "__dict__")))
  if ¬N.isDict dict = true then fail "TypeError" "<module>.__dict__ is not a dictionary" else do
  match ← resolvedItem_ N.toMEnv dict (N.id "__dir__") with
  | none => op (N.keys dict)
  | some f => op (N.call f [])

/-! ### Annotations -/
/-- module_load_dict() (:1611-1623) -/
def loadDict_ (N : OEnv O E S) (m : O) : L E S O := do
  let dict ← op (N.getAttr m (N.id "__dict__"))
  if ¬N.isDict dict = true then fail "TypeError" "<module>.__dict__ is not a dictionary" else return dict
/-- module_get_annotate() (:1626-1644) -/
def getAnnotate_ (N : OEnv O E S) (m : O) : L E S O := do
  let dict ← loadDict_ N m
  match ← op (N.getItem dict (N.id "__annotate__")) with
  | none => do
    let _ ← op (N.setItem dict (N.id "__annotate__") N.none)
    return N.none
  | some a => return a
/-- module_set_annotate() (:1647-1678): no value is a deletion -/
def setAnnotate_ (N : OEnv O E S) [DecidableEq O] (m : O) (value : Option O) : L E S Unit := match value with
  | none => fail "TypeError" "cannot delete __annotate__ attribute"
  | some v => do
    let dict ← loadDict_ N m
    if v ≠ N.none ∧ ¬N.callable v = true then fail "TypeError" "__annotate__ must be callable or None" else do
    let _ ← op (N.setItem dict (N.id "__annotate__") v)
    if v ≠ N.none then do
      let _ ← op (N.pop dict (N.id "__annotations__"))
      return ()
    else return ()
/-- :1713-1742: what `__annotate__(1)` gives, or a new dict -/
def compute_ (N : OEnv O E S) (dict : O) : L E S O := do
  let annotate ← op (N.getItem dict (N.id "__annotate__"))
  match annotate.filter N.callable with
  | none => make N.mkDict
  | some f => do
    let r ← op (N.call f [N.one])
    if ¬N.isDict r = true then withS fun s => fail "TypeError" s!"__annotate__() must return a dict, not {N.fullName r s}" else return r
/-- module_get_annotations() (:1681-1750) -/
def getAnnotations_ (N : OEnv O E S) (m : O) : L E S O := do
  let dict ← loadDict_ N m
  match ← op (N.getItem dict (N.id "__annotations__")) with
  | some a => return a
  | none => do
    let spec ← op (N.getItem (N.dictOf m) (N.id "__spec__"))
    let busy ← initializing_ N.toMEnv spec
    let a ← compute_ N dict
    if ¬busy = true then do
      let _ ← op (N.setItem dict (N.id "__annotations__") a)
      return a
    else return a
/-- module_set_annotations() (:1753-1784): no value is a deletion -/
def setAnnotations_ (N : OEnv O E S) (m : O) (value : Option O) : L E S Unit := do
  let dict ← loadDict_ N m
  match value with
  | some v => do
    let _ ← op (N.setItem dict (N.id "__annotations__") v)
    let _ ← op (N.pop dict (N.id "__annotate__"))
    return ()
  | none => do
    let there ← op (N.pop dict (N.id "__annotations__"))
    if ¬there = true then fail "AttributeError" "__annotations__" else do
    let _ ← op (N.pop dict (N.id "__annotate__"))
    return ()
end PyLean.CoreLibs.Mobj
