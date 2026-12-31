import PyLean.CoreLibs.Osv.Proofs

/-! Objects/object.c, CPython 3.15.2, as it is written: attributes by name, by a C string and by an identifier, the default way to set one, and the places of `__dict__` and of the weak references in an object -/

namespace PyLean.CoreLibs.Oat

open PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt
open PyLean.CoreLibs.Cvar (step)
open PyLean.CoreLibs.Cll (attempt_ cut)
open PyLean.CoreLibs.Osv (codes)

variable {O E S α β : Type}

structure World (O E S : Type) where
  /-- Py_TYPE(), tp_name of a class, PyUnicode_Check(), the code points of a str -/
  typeOf : O → S → O
  tpName : O → S → String
  isStr : O → S → Bool
  chars : O → S → List Nat
  /-- PyErr_Format(): a new exception with this text; the exception that is set, and the setting of it; PyException_SetContext() -/
  newExc : String → List Nat → S → E × S
  exc : S → Option E
  setExc : Option E → S → S
  setContext : E → E → S → S
  /-- Whether an exception is an AttributeError or a KeyError, of a subclass too; `name` and `obj` of an AttributeError; PyObject_SetAttr() of an exception, for the attributes name and obj -/
  attrErr : E → S → Bool
  keyErr : E → S → Bool
  errName : E → S → Option O
  errObj : E → S → Option O
  setErr : E → String → O → Op E S Unit
  /-- PyErr_FormatUnraisable() with the exception that is set and this text -/
  unraisable : Exc E → String → S → S
  /-- tp_getattro, tp_getattr, tp_setattro, tp_setattr of a class, or NULL; whether the first one is that of type, and the variant of it that gives a stack reference; whether the third one is PyObject_GenericSetAttr() -/
  getattro : O → S → Option (O → O → Op E S O)
  getattr : O → S → Option (O → List Nat → Op E S O)
  setattro : O → S → Option (O → O → Option O → Op E S Unit)
  setattr : O → S → Option (O → List Nat → Option O → Op E S Unit)
  typeGetattro : O → S → Bool
  typeStackref : O → O → Op E S O
  genericSetattro : O → S → Bool
  /-- PyUnicode_FromString(), PyUnicode_InternFromString(), _PyUnicode_FromId(), _PyUnicode_InternMortal(), PyUnicode_AsUTF8() -/
  fromString : List Nat → Op E S O
  internFrom : List Nat → Op E S O
  fromId : List Nat → Op E S O
  intern : O → S → O × S
  utf8 : O → Op E S (List Nat)
  /-- PyObject_GetAttr(), PyObject_GetOptionalAttr(), _PyObject_GenericGetAttrWithDict() with its dict and its flag -/
  getAttr : O → O → Op E S O
  optAttr : O → O → Op E S (Option O)
  genericGet : O → O → Option O → Int → Op E S O
  /-- _PyType_IsReady(), PyType_Ready(), _PyType_LookupStackRefAndVersion(), tp_descr_set of the class of an object -/
  isReady : O → S → Bool
  ready : O → Op E S Unit
  lookup : O → O → S → Option O × S
  descrSet : O → S → Option (O → O → Option O → Op E S Unit)
  /-- Py_TPFLAGS_INLINE_VALUES, Py_TPFLAGS_MANAGED_DICT; _PyObject_StoreInstanceAttribute(), _PyObject_ManagedDictPointer(), _PyObjectDict_SetItem(), PyDict_DelItem(), PyDict_SetItem(), _PyObject_SetDict() -/
  inlineValues : O → S → Bool
  managedDict : O → S → Bool
  storeInline : O → O → Option O → Op E S Unit
  managedPtr : O → S → Int
  dictPtrSet : O → O → Int → O → Option O → Op E S Unit
  dictDel : O → O → Op E S Unit
  dictSet : O → O → O → Op E S Unit
  setDict : O → O → Op E S Unit
  /-- The address of an object, Py_SIZE(); tp_dictoffset, tp_basicsize, tp_itemsize, tp_weaklistoffset of a class; PyType_Check(), _Py_TPFLAGS_STATIC_BUILTIN of an object that is a class, and the address of the list that the interpreter keeps for it -/
  addr : O → Int
  size : O → S → Int
  dictOffset : O → S → Int
  basicSize : O → S → Int
  itemSize : O → S → Int
  weakOffset : O → S → Int
  isType : O → S → Bool
  staticBuiltin : O → S → Bool
  staticWeak : O → S → Int

/-- PyErr_Format(), which ends the function -/
def raise_ (W : World O E S) (c : String) (m : List Nat) : L E S α := do let e ← make (W.newExc c m); throwX (.out e)

/-- _PyObject_SetAttributeErrorContext() (:1283-1308), with the exception that is set. It gives whether it failed, and the exception that is set behind it. -/
def context_ (W : World O E S) (v name : O) (e : E) : L E S (Bool × E) := withS fun s =>
  if W.attrErr e s = false then return (false, e)
  else if (W.errName e s).isSome = true ∨ (W.errObj e s).isSome = true then return (false, e)
  else do
    match ← try_ (W.setErr e "name" name) with
    | .error e' => return (true, e')
    | .ok _ => do
      match ← try_ (W.setErr e "obj" v) with
      | .error e' => return (true, e')
      | .ok _ => return (false, e)
/-- The end of a function whose exception gets the name and the object -/
def leave_ (W : World O E S) (v name : O) (e : E) : L E S α := do let r ← context_ W v name e; throwX (.out r.2)

/-- An AttributeError "'C' object has no attribute 'NAME'", with more behind it, with the name and the object -/
def missing_ (W : World O E S) (tp v name : O) (tail : List Nat) : L E S α := withS fun s => do
  let e ← make (W.newExc "AttributeError" (codes "'" ++ codes (cut 100 (W.tpName tp s)) ++ codes "' object has no attribute '" ++ W.chars name s ++ tail))
  leave_ W v name e

/-! ### Reading -/
/-- PyObject_GetAttrString() (:1179-1192) -/
def getString_ (W : World O E S) (v : O) (name : List Nat) : L E S O := withS fun s => match W.getattr (W.typeOf v s) s with
  | some f => op (f v name)
  | none => do let w ← op (W.fromString name); op (W.getAttr v w)
/-- _PyObject_GetAttrId() (:1268-1280) -/
def getId_ (W : World O E S) (v : O) (name : List Nat) : L E S O := do let n ← op (W.fromId name); op (W.getAttr v n)
/-- _PyObject_GetAttrStackRef() (:1347-1390) -/
def getStackRef_ (W : World O E S) (v name : O) : L E S O := withS fun s =>
  let tp := W.typeOf v s
  if W.isStr name s = false then raise_ W "TypeError" (codes "attribute name must be string, not '" ++ codes (cut 200 (W.tpName (W.typeOf name s) s)) ++ codes "'")
  else if W.typeGetattro tp s = true then do
    match ← try_ (W.typeStackref v name) with
    | .ok r => return r
    | .error e => leave_ W v name e
  else match W.getattro tp s with
    | some f => do
      match ← try_ (f v name) with
      | .ok r => return r
      | .error e => leave_ W v name e
    | none => match W.getattr tp s with
      | some f => do
        let t ← op (W.utf8 name)
        match ← try_ (f v t) with
        | .ok r => return r
        | .error e => leave_ W v name e
      | none => missing_ W tp v name (codes "'")
/-- PyObject_GetOptionalAttrString() (:1460-1483) -/
def optString_ (W : World O E S) (v : O) (name : List Nat) : L E S (Option O) := withS fun s => match W.getattr (W.typeOf v s) s with
  | none => do let n ← op (W.fromString name); op (W.optAttr v n)
  | some f => do
    match ← try_ (f v name) with
    | .ok r => return some r
    | .error e => withS fun s => if W.attrErr e s = false then throwX (.out e) else return none
/-- PyObject_GenericGetAttr() (:2010-2014) -/
def genericGet_ (W : World O E S) (v name : O) : L E S O := op (W.genericGet v name none 0)

/-! ### Asking -/
/-- PyObject_HasAttrStringWithError() (:1194-1201), PyObject_HasAttrWithError() (:1485-1492) -/
def hasStringE_ (W : World O E S) (v : O) (name : List Nat) : L E S Bool := do let r ← optString_ W v name; return r.isSome
def hasE_ (W : World O E S) (v name : O) : L E S Bool := do let r ← op (W.optAttr v name); return r.isSome
/-- An exception is reported and is False. -/
def quiet_ (W : World O E S) (p : L E S Bool) (m : String) : L E S Bool := do
  match ← attempt_ p with
  | .ok b => return b
  | .error e => do step (W.unraisable e m); return false
/-- PyObject_HasAttrString() (:1204-1216), PyObject_HasAttr() (:1494-1506) -/
def hasString_ (W : World O E S) (v : O) (name : List Nat) : L E S Bool := quiet_ W (hasStringE_ W v name) ("Exception ignored in PyObject_HasAttrString(); consider using PyObject_HasAttrStringWithError(), PyObject_GetOptionalAttrString() or PyObject_GetAttrString()")
def has_ (W : World O E S) (v name : O) : L E S Bool := quiet_ W (hasE_ W v name) ("Exception ignored in PyObject_HasAttr(); consider using PyObject_HasAttrWithError(), PyObject_GetOptionalAttr() or PyObject_GetAttr()")

/-! ### Setting -/
/-- NULL as the value with an exception that is set -/
def misuse_ (W : World O E S) (f : String) (e : E) : L E S Unit := do
  step (W.setExc none)
  let e2 ← make (W.newExc "SystemError" (codes f ++ codes "() must not be called with NULL value and an exception set"))
  step (W.setContext e2 e)
  throwX (.out e2)
/-- PyObject_SetAttr() (:1508-1565) -/
def set_ (W : World O E S) (v name : O) (value : Option O) : L E S Unit := withS fun s => match value, W.exc s with
  | none, some e => misuse_ W "PyObject_SetAttr" e
  | _, _ =>
    let tp := W.typeOf v s
    if W.isStr name s = false then raise_ W "TypeError" (codes "attribute name must be string, not '" ++ codes (cut 200 (W.tpName (W.typeOf name s) s)) ++ codes "'")
    else do
      let name ← make (W.intern name)
      withS fun s => match W.setattro tp s with
        | some f => op (f v name value)
        | none => match W.setattr tp s with
          | some f => do let t ← op (W.utf8 name); op (f v t value)
          | none =>
            let how := match value with | none => "del" | some _ => "assign to"
            if (W.getattr tp s).isNone = true ∧ (W.getattro tp s).isNone = true then raise_ W "TypeError" (codes "'" ++ codes (cut 100 (W.tpName tp s)) ++ codes "' object has no attributes (" ++ codes how ++ codes " ." ++ W.chars name s ++ codes ")")
            else raise_ W "TypeError" (codes "'" ++ codes (cut 100 (W.tpName tp s)) ++ codes "' object has only read-only attributes (" ++ codes how ++ codes " ." ++ W.chars name s ++ codes ")")
/-- PyObject_DelAttr() (:1567-1571) -/
def del_ (W : World O E S) (v name : O) : L E S Unit := set_ W v name none
/-- PyObject_SetAttrString() (:1218-1243), PyObject_DelAttrString() (:1245-1249) -/
def setString_ (W : World O E S) (v : O) (name : List Nat) (value : Option O) : L E S Unit := withS fun s => match value, W.exc s with
  | none, some e => misuse_ W "PyObject_SetAttrString" e
  | _, _ => match W.setattr (W.typeOf v s) s with
    | some f => op (f v name value)
    | none => do let n ← op (W.internFrom name); set_ W v n value
def delString_ (W : World O E S) (v : O) (name : List Nat) : L E S Unit := setString_ W v name none

/-! ### The place of `__dict__`, and the default way to set an attribute -/
/-- A size_t, a pointer or a Py_ssize_t after a cast: 64 bits -/
def wrap (n : Int) : Int := n % 18446744073709551616
/-- _PyObject_VAR_SIZE() (Include/cpython/objimpl.h:23-27) and _Py_SIZE_ROUND_UP() (pymacro.h:224): (n + 7) & ~7 as a size_t -/
def varSize_ (W : World O E S) (tp : O) (n : Int) (s : S) : Int := let m := wrap (W.basicSize tp s + n * W.itemSize tp s + 7); m - m % 8
/-- _PyObject_ComputedDictPointer() (:1573-1599) -/
def dictPtr_ (W : World O E S) (v : O) (s : S) : Option Int :=
  let tp := W.typeOf v s
  let off := W.dictOffset tp s
  if off = 0 then none
  else
    let off := if off < 0 then
        let n := W.size v s
        let n := if n < 0 then -n else n
        off + varSize_ W tp n s
      else off
    some (wrap (W.addr v + off))
/-- PyObject_GET_WEAKREFS_LISTPTR() (:3354-3358), with _PyObject_GET_WEAKREFS_LISTPTR() (pycore_object.h:791-804) -/
def weakPtr_ (W : World O E S) (v : O) (s : S) : Int := if W.isType v s = true ∧ W.staticBuiltin v s = true then W.staticWeak v s else wrap (W.addr v + W.weakOffset (W.typeOf v s) s)
/-- `error_check` (:2100-2106): a KeyError of the dict is an AttributeError with the name and the object. -/
def keyCheck_ (W : World O E S) (tp v name : O) (f : Op E S Unit) : L E S Unit := do
  match ← try_ f with
  | .ok _ => return ()
  | .error e => withS fun s => if W.keyErr e s = true then missing_ W tp v name (codes "'") else throwX (.out e)
/-- _PyObject_GenericSetAttrWithDict() (:2016-2116) -/
def genericSetDict_ (W : World O E S) (v name : O) (value dict : Option O) : L E S Unit := withS fun s =>
  let tp := W.typeOf v s
  if W.isStr name s = false then raise_ W "TypeError" (codes "attribute name must be string, not '" ++ codes (cut 200 (W.tpName (W.typeOf name s) s)) ++ codes "'")
  else do
    (if W.isReady tp s = false then op (W.ready tp) else return () : L E S Unit)
    let descr ← make (W.lookup tp name)
    let store : L E S Unit := match dict with
      | some d => keyCheck_ W tp v name (match value with | none => W.dictDel d name | some x => W.dictSet d name x)
      | none => withS fun s =>
        if W.inlineValues tp s = true then keyCheck_ W tp v name (W.storeInline v name value)
        else match (if W.managedDict tp s = true then some (W.managedPtr v s) else dictPtr_ W v s) with
          | some p => keyCheck_ W tp v name (W.dictPtrSet tp v p name value)
          | none => match descr with
            | some _ => raise_ W "AttributeError" (codes "'" ++ codes (cut 100 (W.tpName tp s)) ++ codes "' object attribute '" ++ W.chars name s ++ codes "' is read-only")
            | none => missing_ W tp v name (if W.genericSetattro tp s = true then codes "' and no __dict__ for setting new attributes" else codes "'")
    match descr with
    | none => store
    | some d => withS fun s => match W.descrSet (W.typeOf d s) s with
      | some f => op (f d v value)
      | none => store
/-- PyObject_GenericSetAttr() (:2118-2122) -/
def genericSet_ (W : World O E S) (v name : O) (value : Option O) : L E S Unit := genericSetDict_ W v name value none
/-- PyObject_GenericSetDict() (:2124-2132) -/
def setDict_ (W : World O E S) (v : O) (value : Option O) (_context : Option O) : L E S Unit := match value with
  | none => raise_ W "TypeError" (codes "cannot delete __dict__")
  | some x => op (W.setDict v x)

end PyLean.CoreLibs.Oat
