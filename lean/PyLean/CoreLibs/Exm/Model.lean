import PyLean.CoreLibs.Exs.Deep

/-! Python/errors.c, CPython 3.15.2, as it is written: OSError from errno, ImportError with its attributes, new classes of exceptions -/

namespace PyLean.CoreLibs.Exm

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Osv (u8)

variable {O S α β : Type}

structure World (O S : Type) extends Exs.World O S where
  importError : O
  notFound : O
  exception : O
  /-- errno of the thread -/
  errno : St O S → Int
  setErrno : Int → St O S → St O S
  /-- PyErr_CheckSignals(), _Py_strerror(), an int, PyUnicode_DecodeFSDefault() -/
  signals : Fx O S Unit
  strerror : Int → Fx O S O
  int : Int → St O S → O × St O S
  fsDecode : List Nat → Fx O S O
  /-- PyDict_New(); PyDict_SetItem() and PyDict_Contains() with a str as the key -/
  newDict : St O S → O × St O S
  dictSet : O → String → O → Fx O S Unit
  dictHas : O → String → Fx O S Bool
  /-- PyObject_VectorcallDict() with one argument and a dict of keywords; type(name, bases, dict) -/
  callKw : O → O → O → Fx O S O
  newType : O → O → O → Fx O S O

section
variable [DecidableEq O] (W : World O S)
abbrev set_ (exc v : O) : P O S Unit := setObject_ W.toWorld exc (some v)
/-- PyErr_SetFromErrnoWithFilenameObjects() (:825-921), without the parts for Windows -/
def errnoObjs_ (exc : O) (f1 f2 : Option O) : P O S (Option O) := withS fun s => do
  let i := W.errno s
  let go : P O S (Option O) := do
    match ← (if i ≠ 0 then call_ (W.strerror i) else call_ (W.fromString (u8 "Error"))) with
    | none => return none
    | some m => do
      let n ← make (W.int i)
      let args ← (match f1, f2 with
        | some f, some g => do let z ← make (W.int 0); make (W.newTuple [n, m, f, z, g])
        | some f, none => make (W.newTuple [n, m, f])
        | none, _ => make (W.newTuple [n, m]) : P O S O)
      match ← call_ (W.callTuple exc args) with
      | none => return none
      | some v => withS fun s => do set_ W (W.typeOf v s) v; return none
  if i = 4 then do
    match ← call_ W.signals with
    | none => return none
    | some _ => go
  else go
/-- PyErr_SetFromErrnoWithFilenameObject() (:819-823), PyErr_SetFromErrno() (:940-944) -/
def errnoObj_ (exc : O) (f : Option O) : P O S (Option O) := errnoObjs_ W exc f none
def errno_ (exc : O) : P O S (Option O) := errnoObjs_ W exc none none
/-- PyErr_SetFromErrnoWithFilename() (:923-938) -/
def errnoName_ (exc : O) (f : Option (List Nat)) : P O S (Option O) := match f with
  | none => errnoObjs_ W exc none none
  | some b => withS fun s => do
    let i := W.errno s
    match ← call_ (W.fsDecode b) with
    | none => return none
    | some n => do step (W.setErrno i); errnoObjs_ W exc (some n) none
/-- new_importerror() (:1083-1135) -/
def newImport_ (cls : O) (msg name path from_ : Option O) : P O S (Option O) := do
  match ← call_ (W.isSubclass cls W.importError) with
  | none => return none
  | some false => do setString_ W.toWorld W.typeError (u8 "expected a subclass of ImportError"); return none
  | some true => match msg with
    | none => do setString_ W.toWorld W.typeError (u8 "expected a message argument"); return none
    | some m => do
      let d ← make W.newDict
      match ← call_ (W.dictSet d "name" (name.getD W.none)) with
      | none => return none
      | some _ => match ← call_ (W.dictSet d "path" (path.getD W.none)) with
        | none => return none
        | some _ => match ← call_ (W.dictSet d "name_from" (from_.getD W.none)) with
          | none => return none
          | some _ => call_ (W.callKw cls m d)
/-- _PyErr_SetImportErrorSubclassWithNameFrom() (:1137-1150) -/
def importSubFrom_ (cls : O) (msg name path from_ : Option O) : P O S (Option O) := do
  match ← newImport_ W cls msg name path from_ with
  | none => return none
  | some e => withS fun s => do set_ W (W.typeOf e s) e; return none
/-- PyErr_SetImportErrorSubclass() (:1153-1158), _PyErr_SetImportErrorWithNameFrom() (:1160-1164), PyErr_SetImportError() (:1166-1170) -/
def importSub_ (cls : O) (msg name path : Option O) : P O S (Option O) := importSubFrom_ W cls msg name path none
def importFrom_ (msg name path from_ : Option O) : P O S (Option O) := importSubFrom_ W W.importError msg name path from_
def import_ (msg name path : Option O) : P O S (Option O) := importSub_ W W.importError msg name path
/-- _PyErr_SetModuleNotFoundError() (:1172-1193) -/
def notFound_ (name : Option O) : P O S Int := match name with
  | none => do setString_ W.toWorld W.typeError (u8 "expected a name argument"); return -1
  | some n => do
    match ← call_ (W.fmt [.S n, .t " module not found"]) with
    | none => return -1
    | some m => match ← newImport_ W W.notFound (some m) (some n) none none with
      | none => return -1
      | some e => do set_ W W.notFound e; return 0
end
/-- strrchr(name, '.'): what is before the last dot, and what is behind it -/
def lastDot : List Nat → Option (List Nat × List Nat)
  | [] => none
  | c :: l => match lastDot l with
    | some (a, b) => some (c :: a, b)
    | none => if c = 46 then some ([], l) else none
section
variable [DecidableEq O] (W : World O S)
/-- PyErr_NewException() (:1296-1347) -/
def newExc_ (name : List Nat) (base dict : Option O) : P O S (Option O) := match lastDot name with
  | none => do setString_ W.toWorld W.systemError (u8 "PyErr_NewException: name must be module.class"); return none
  | some (mod, cls) => do
    let base := base.getD W.exception
    let dict ← (match dict with | none => make W.newDict | some d => pure d : P O S O)
    let ready ← (do
      match ← call_ (W.dictHas dict "__module__") with
      | none => return false
      | some true => return true
      | some false => match ← call_ (W.fromString mod) with
        | none => return false
        | some m => return (← call_ (W.dictSet dict "__module__" m)).isSome : P O S Bool)
    if ready = false then return none else withS fun s => do
      let bases ← (if W.isTuple base s = true then pure base else make (W.newTuple [base]) : P O S O)
      match ← call_ (W.fromString cls) with
      | none => return none
      | some n => call_ (W.newType n bases dict)
/-- PyErr_NewExceptionWithDoc() (:1350-1381) -/
def newExcDoc_ (name : List Nat) (doc : Option (List Nat)) (base dict : Option O) : P O S (Option O) := do
  let dict ← (match dict with | none => make W.newDict | some d => pure d : P O S O)
  match doc with
  | none => newExc_ W name base (some dict)
  | some t => match ← call_ (W.fromString t) with
    | none => return none
    | some t => match ← call_ (W.dictSet dict "__doc__" t) with
      | none => return none
      | some _ => newExc_ W name base (some dict)
end
end PyLean.CoreLibs.Exm
