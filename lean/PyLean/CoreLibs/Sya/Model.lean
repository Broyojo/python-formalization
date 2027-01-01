import PyLean.CoreLibs.Cwx.Model

/-! The attributes of the module sys for C code. Python/sysmodule.c:79-227, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Sya
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

/-- interp->sysdict, `none` for NULL; the exception that is set; S is the rest. -/
structure St (O S : Type) where
  dict : Option O
  exc : Option Err
  out : S
  deriving DecidableEq
/-- What is outside. Each call can run Python code (`__hash__` and `__eq__` of a key), so it gives a state. -/
structure World (O S : Type) where
  /-- PyUnicode_Check(); the text of a str; %T: the full name of the type of an object -/
  isStr : O → Bool
  text : O → T
  typeName : O → T
  /-- %s for these bytes: UTF-8, with U+FFFD for what is none -/
  decode : List Nat → T
  /-- PyUnicode_FromString(), PyUnicode_InternFromString() -/
  fromString : List Nat → S → Except Err O × S
  intern : List Nat → S → Except Err O × S
  /-- PyDict_GetItemRef(dict, key): the value, `none` when there is none -/
  get : O → O → S → Except Err (Option O) × S
  /-- PyDict_Pop(dict, key, NULL), PyDict_SetItem(dict, key, value) -/
  pop : O → O → S → Except Err Unit × S
  set : O → O → O → S → Except Err Unit × S
  /-- PyErr_FormatUnraisable(text) for an exception: it goes to sys.unraisablehook. -/
  unraisable : T → Err → S → S
  /-- PySys_WriteStderr("# clear sys.%s\n", name) -/
  cleared : List Nat → S → S
  /-- None -/
  nothing : O

section
variable {O S : Type} (W : World O S)
def St.fail (s : St O S) (e : Err) : St O S := { s with exc := some e }
def noSys : Err := ("RuntimeError", cs "no sys module")
def notStr (name : O) : Err := ("TypeError", cs "attribute name must be string, not '" ++ W.typeName name ++ cs "'")
/-- PyDict_GetItemStringRef() (Objects/dictobject.c:5523-5534): the return value, the value, the state -/
def getString_ (d : O) (name : List Nat) (s : St O S) : Int × Option O × St O S := match W.fromString name s.out with
  | (.error e, x) => (-1, none, { s with out := x }.fail e)
  | (.ok key, x) => match W.get d key x with
    | (.error e, x) => (-1, none, { s with out := x }.fail e)
    | (.ok none, x) => (0, none, { s with out := x })
    | (.ok (some v), x) => (1, some v, { s with out := x })
/-- PyDict_GetItemRef() -/
def getRef_ (d key : O) (s : St O S) : Int × Option O × St O S := match W.get d key s.out with
  | (.error e, x) => (-1, none, { s with out := x }.fail e)
  | (.ok none, x) => (0, none, { s with out := x })
  | (.ok (some v), x) => (1, some v, { s with out := x })
/-- PySys_GetAttr() (:79-99): the value, `none` for NULL -/
def getAttr_ (name : O) (s : St O S) : Option O × St O S :=
  if W.isStr name = false then (none, s.fail (notStr W name)) else match s.dict with
  | none => (none, s.fail noSys)
  | some d => let r := getRef_ W d name s; if r.1 = 0 then (r.2.1, r.2.2.fail ("RuntimeError", cs "lost sys." ++ W.text name)) else r.2
/-- PySys_GetAttrString() (:101-115) -/
def getAttrString_ (name : List Nat) (s : St O S) : Option O × St O S := match s.dict with
  | none => (none, s.fail noSys)
  | some d => let r := getString_ W d name s; if r.1 = 0 then (r.2.1, r.2.2.fail ("RuntimeError", cs "lost sys." ++ W.decode name)) else r.2
/-- PySys_GetOptionalAttr() (:117-134): the return value, *value, the state -/
def getOptional_ (name : O) (s : St O S) : Int × Option O × St O S :=
  if W.isStr name = false then (-1, none, s.fail (notStr W name)) else match s.dict with
  | none => (0, none, s)
  | some d => getRef_ W d name s
/-- PySys_GetOptionalAttrString() (:136-146) -/
def getOptionalString_ (name : List Nat) (s : St O S) : Int × Option O × St O S := match s.dict with
  | none => (0, none, s)
  | some d => getString_ W d name s
/-- PySys_GetObject() (:148-167) -/
def getObject_ (name : List Nat) (s : St O S) : Option O × St O S := match s.dict with
  | none => (none, s)
  | some d =>
    let exc := s.exc
    let r := getString_ W d name { s with exc := none }
    let s := match r.2.2.exc with
      | some e => { r.2.2 with exc := none, out := W.unraisable (cs "Exception ignored in PySys_GetObject()") e r.2.2.out }
      | none => r.2.2
    (r.2.1, { s with exc := exc })
/-- What a call that gives 0 or sets an exception and gives -1 leaves -/
def status (r : Except Err Unit × S) (s : St O S) : Int × St O S := match r with
  | (.error e, x) => (-1, { s with out := x }.fail e)
  | (.ok _, x) => (0, { s with out := x })
/-- sys_set_object() (:169-189); NULL is `none`. -/
def setObject_ (key v : Option O) (s : St O S) : Int × St O S := match key with
  | none => (-1, s)
  | some key => match s.dict with
    | none => (-1, s.fail noSys)
    | some d => match v with
      | none => status (W.pop d key s.out) s
      | some v => status (W.set d key v s.out) s
/-- _PySys_SetAttr() (:191-196) -/
def setAttr_ (key v : Option O) (s : St O S) : Int × St O S := setObject_ W key v s
/-- sys_set_object_str() (:198-206) -/
def setObjectStr_ (name : List Nat) (v : Option O) (s : St O S) : Int × St O S :=
  let r := if v.isSome then W.intern name s.out else W.fromString name s.out
  match r with
  | (.error e, x) => setObject_ W none v ({ s with out := x }.fail e)
  | (.ok key, x) => setObject_ W (some key) v { s with out := x }
/-- PySys_SetObject() (:208-213) -/
def setString_ (name : List Nat) (v : Option O) (s : St O S) : Int × St O S := setObjectStr_ W name v s
/-- _PySys_ClearAttrString() (:215-227), with PyDict_SetItemString() (Objects/dictobject.c:5536-5549); `none`: a dict that is NULL is read. -/
def clear_ (name : List Nat) (verbose : Bool) (s : St O S) : Option (Int × St O S) :=
  let s := if verbose then { s with out := W.cleared name s.out } else s
  match W.intern name s.out with
  | (.error e, x) => some (-1, { s with out := x }.fail e)
  | (.ok key, x) => match s.dict with
    | none => none
    | some d => some (status (W.set d key W.nothing x) s)
end
end PyLean.CoreLibs.Sya
