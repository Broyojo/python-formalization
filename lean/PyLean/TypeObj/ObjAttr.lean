import PyLean.TypeObj.ObjProto

/-!
Attribute lookup on arbitrary objects: `_PyObject_GenericGetAttrWithDict`, `PyObject_GetAttr`,
`PyObject_GetOptionalAttr`, `_PyObject_GetMethod`, `_PyObject_GetMethodStackRef` and
`_PyObject_GetDictPtr` (`Objects/object.c`, 3.15.2), at the level of the C slots.

As in `TypeObj/ObjProto.lean`, every step that can run Python code is an arbitrary function of
the interpreter state. The lookup in the type (`_PyType_Lookup*`) can: it hashes and compares a
name that is an instance of a `str` subclass. It never raises, because
`_PyType_LookupStackRefAndVersion` clears the errors of the search. A lookup in an instance dict
finds, misses or raises; what is inside a dict is not modelled. A `NULL` returned with no
exception set is `.ok none`.

Scope: the default build (with the GIL), and the three slots named below called by address; the
type and module slots (`_Py_type_getattro`, `_Py_module_getattro`) are single steps.
-/

namespace PyLean.TypeObj.ObjProto

open PyLean PyLean.TypeObj

/-- `tp_getattro`, as `PyObject_GetOptionalAttr` tells its values apart. -/
inductive Getattro (σ α : Type) where
  | null
  /-- `PyObject_GenericGetAttr` -/
  | generic
  /-- `_Py_type_getattro` -/
  | type
  /-- `_Py_module_getattro` -/
  | module
  | other (f : σ → Ref α → Ref α → Res σ α (Ref α))

inductive ExcField where
  | name
  | obj
  deriving Repr, DecidableEq

/-- Where an object keeps the pointer to its `__dict__`. -/
inductive DictSlot where
  /-- `_PyObject_ManagedDictPointer(obj)->dict`, in front of the object -/
  | managed
  /-- `(PyObject **)((char *)obj + offset)` -/
  | at (offset : Int)
  deriving Repr, DecidableEq, Inhabited

structure AWorld (σ α : Type) extends World σ α where
  /-- the text of a `str`, which `%U` prints -/
  strText : Ref α → String
  /-- `PyUnicode_AsUTF8`: raises for a lone surrogate -/
  utf8 : Ref α → Except (Exn α) String
  /-- `PyObject_SetAttr(exc, "name" or "obj", value)` on a `hooked` exception: the exception
  after it, or what it raised -/
  excSetattr : σ → Exn α → ExcField → Ref α → Res σ α (Exn α)
  getattro : σ → Ref α → Getattro σ α
  getattr : σ → Ref α → Option (σ → Ref α → String → Res σ α (Ref α))
  /-- `_Py_type_getattro(type, name)` -/
  typeGetattro : σ → Ref α → Ref α → Res σ α (Ref α)
  /-- `_Py_type_getattro_impl(type, name, &suppress)`: `none` when it returned `NULL` and set the
  flag, with no exception -/
  typeGetSup : σ → Ref α → Ref α → Res σ α (Option (Ref α))
  /-- `_Py_module_getattro(m, name)` -/
  moduleGetattro : σ → Ref α → Ref α → Res σ α (Ref α)
  /-- `_Py_module_getattro_impl(m, name, 1)`: `none` is `NULL` with no exception -/
  moduleGetSup : σ → Ref α → Ref α → Res σ α (Option (Ref α))
  /-- `_PyType_IsReady(tp)`, else `PyType_Ready(tp)`, which may raise -/
  ready : σ → Ref α → σ × Option (Exn α)
  /-- `_PyType_LookupRef`, `_PyType_LookupStackRefAndVersion` -/
  lookup : σ → Ref α → Ref α → σ × Option (Ref α)
  /-- `tp_descr_get` of a type; its arguments are the descriptor, the object and the type -/
  descrGet : σ → Ref α → Option (σ → Ref α → Ref α → Ref α → Res σ α (Ref α))
  /-- `tp_descr_set != NULL`: `PyDescr_IsData` of an object of that type -/
  descrSet : σ → Ref α → Bool
  /-- `Py_TPFLAGS_METHOD_DESCRIPTOR`, `Py_TPFLAGS_INLINE_VALUES`, `Py_TPFLAGS_MANAGED_DICT` -/
  methodDescr : σ → Ref α → Bool
  inlineValues : σ → Ref α → Bool
  managedDict : σ → Ref α → Bool
  /-- `_PyObject_TryGetInstanceAttribute`: `none` when the inline values are not valid (false),
  `some none` when they are and the name is not there -/
  tryInline : σ → Ref α → Ref α → Option (Option (Ref α))
  /-- `_PyObject_MaterializeManagedDict`: the dict, made if there was none, or `MemoryError` -/
  materialize : σ → Ref α → Res σ α (Ref α)
  /-- the dict a slot holds, `none` for `NULL` -/
  slotRead : σ → Ref α → DictSlot → Option (Ref α)
  /-- `PyDict_GetItemRef`, `_PyDict_GetMethodStackRef` -/
  dictGet : σ → Ref α → Ref α → Res σ α (Option (Ref α))
  dictoffset : σ → Ref α → Int
  basicsize : σ → Ref α → Int
  itemsize : σ → Ref α → Int
  /-- `Py_SIZE` -/
  obSize : σ → Ref α → Int
  /-- `&PyClassMethod_Type`, `&PyStaticMethod_Type`, and what such an object wraps (never `NULL`:
  `cm_new` and `sm_new` store it) -/
  classmethodT : Ref α
  staticmethodT : Ref α
  wrapped : σ → Ref α → Ref α

variable {σ α : Type}

/-- The type name in `"... '%.200s'"`. -/
def nameTypeErr (w : AWorld σ α) (s : σ) (name : Ref α) : Exn α :=
  typeErr s!"attribute name must be string, not '{trunc 200 (w.tpName s (w.typeOf s name))}'"

/-- `PyErr_Format(PyExc_AttributeError, "'%.100s' object has no attribute '%U'", ...)`. -/
def noAttrErr (w : AWorld σ α) (s : σ) (tp name : Ref α) : Exn α :=
  { cls := "AttributeError", attrErr := true,
    msg := s!"'{trunc 100 (w.tpName s tp)}' object has no attribute '{w.strText name}'" }

/-- `PyObject_SetAttr` on an exception. -/
def setExcField (w : AWorld σ α) (s : σ) (x : Exn α) (f : ExcField) (v : Ref α) : Res σ α (Exn α) :=
  if x.hooked then w.excSetattr s x f v
  else
    match f with
    | .name => (s, .ok { x with name := some v })
    | .obj => (s, .ok { x with obj := some v })

/-- `_PyObject_SetAttributeErrorContext`, Objects/object.c:1283-1308, with `x` set: the exception
that is set after it. -/
def setContext (w : AWorld σ α) (s : σ) (x : Exn α) (v name : Ref α) : σ × Exn α :=
  if !x.attrErr then (s, x)
  else if x.name.isSome || x.obj.isSome then (s, x)
  else
    match setExcField w s x .name name with
    | (s, .error y) => (s, y)
    | (s, .ok x) =>
      match setExcField w s x .obj v with
      | (s, .error y) => (s, y)
      | (s, .ok x) => (s, x)

/-- `_PyObject_ComputedDictPointer`, Objects/object.c:1574-1599; `_PyObject_VAR_SIZE` rounds up to
a multiple of 8. -/
def computedDictPointer (w : AWorld σ α) (s : σ) (obj : Ref α) : Option DictSlot :=
  let tp := w.typeOf s obj
  let dictoffset := w.dictoffset s tp
  if dictoffset = 0 then none
  else if dictoffset < 0 then
    let tsize := w.obSize s obj
    let tsize := if tsize < 0 then -tsize else tsize
    some (.at (dictoffset + (w.basicsize s tp + tsize * w.itemsize s tp + 7) / 8 * 8))
  else some (.at dictoffset)

/-- `_PyObject_GetDictPtr`, Objects/object.c:1609-1623. -/
def getDictPtr (w : AWorld σ α) (s : σ) (obj : Ref α) : σ × Option DictSlot :=
  if !w.managedDict s (w.typeOf s obj) then (s, computedDictPointer w s obj)
  else
    match w.slotRead s obj .managed with
    | none =>
      if w.inlineValues s (w.typeOf s obj) then
        match w.materialize s obj with
        | (s, .error _) => (s, none)
        | (s, .ok _) => (s, some .managed)
      else (s, some .managed)
    | some _ => (s, some .managed)

/-- `if (res == NULL && suppress && PyErr_ExceptionMatches(PyExc_AttributeError)) PyErr_Clear();`
after a call. -/
def suppressed (suppress : Bool) : Res σ α (Ref α) → Res σ α (Option (Ref α))
  | (s, .ok r) => (s, .ok (some r))
  | (s, .error x) => if suppress && x.attrErr then (s, .ok none) else (s, .error x)

/-- :1935-1964, the dict of the instance: `inl` is `goto done` with that result. -/
def genericFound (w : AWorld σ α) (s : σ) (tp obj name : Ref α) (dict : Option (Ref α)) :
    σ × (Except (Exn α) (Option (Ref α)) ⊕ Option (Ref α)) :=
  match dict with
  | some d => (s, .inr (some d))
  | none =>
    if w.inlineValues s tp then
      match (if w.isStrExact name then w.tryInline s obj name else none) with
      | some (some res) => (s, .inl (.ok (some res)))
      | some none => (s, .inr none)
      | none =>
        match w.materialize s obj with
        | (s, .error x) => (s, .inl (.error x))
        | (s, .ok d) => (s, .inr (some d))
    else if w.managedDict s tp then (s, .inr (w.slotRead s obj .managed))
    else
      match computedDictPointer w s obj with
      | some p => (s, .inr (w.slotRead s obj p))
      | none => (s, .inr none)

/-- :1965-1981, the lookup in that dict: `some` is `goto done` with that result. -/
def genericGot (w : AWorld σ α) (s : σ) (name : Ref α) (dict : Option (Ref α)) (suppress : Bool) :
    σ × Option (Except (Exn α) (Option (Ref α))) :=
  match dict with
  | none => (s, none)
  | some d =>
    match w.dictGet s d name with
    | (s, .ok (some res)) => (s, some (.ok (some res)))
    | (s, .ok none) => (s, none)
    | (s, .error x) => if suppress && x.attrErr then (s, none) else (s, some (.error x))

/-- :1982-2003, after the instance did not have the name. -/
def genericEnd (w : AWorld σ α) (s : σ) (tp obj name : Ref α) (descr : Option (Ref α))
    (f : Option (σ → Ref α → Ref α → Ref α → Res σ α (Ref α))) (suppress : Bool) :
    Res σ α (Option (Ref α)) :=
  match descr, f with
  | some d, some f => suppressed suppress (f s d obj (w.typeOf s obj))
  | some d, none => (s, .ok (some d))
  | none, _ =>
    if !suppress then
      let (s, x) := setContext w s (noAttrErr w s tp name) obj name
      (s, .error x)
    else (s, .ok none)

/-- `_PyObject_GenericGetAttrWithDict`, Objects/object.c:1888-2008. `dict` is the dict the caller
passes, or `NULL`. -/
def genericGetAttrWithDict (w : AWorld σ α) (s : σ) (obj name : Ref α) (dict : Option (Ref α))
    (suppress : Bool) : Res σ α (Option (Ref α)) :=
  let tp := w.typeOf s obj
  if !w.isStr name then (s, .error (nameTypeErr w s name))
  else
  match w.ready s tp with
  | (s, some x) => (s, .error x)
  | (s, none) =>
  let (s, descr) := w.lookup s tp name
  -- :1923-1934
  let f := descr.bind fun d => w.descrGet s (w.typeOf s d)
  let isData := match descr with
    | some d => w.descrSet s (w.typeOf s d)
    | none => false
  match descr, f, isData with
  | some d, some f, true => suppressed suppress (f s d obj (w.typeOf s obj))
  | _, _, _ =>
  match genericFound w s tp obj name dict with
  | (s, .inl r) => (s, r)
  | (s, .inr dict) =>
  match genericGot w s name dict suppress with
  | (s, some r) => (s, r)
  | (s, none) => genericEnd w s tp obj name descr f suppress

/-- `(*tp->tp_getattro)(v, name)` for a slot that is not `NULL`. -/
def callGetattro (w : AWorld σ α) (s : σ) (v name : Ref α) :
    Getattro σ α → Option (Res σ α (Option (Ref α)))
  | .null => none
  | .generic => some (genericGetAttrWithDict w s v name none false)
  | .type => some (suppressed false (w.typeGetattro s v name))
  | .module => some (suppressed false (w.moduleGetattro s v name))
  | .other f => some (suppressed false (f s v name))

/-- `PyObject_GetAttr`, Objects/object.c:1311-1342. -/
def pyObjectGetAttr (w : AWorld σ α) (s : σ) (v name : Ref α) : Res σ α (Option (Ref α)) :=
  let tp := w.typeOf s v
  if !w.isStr name then (s, .error (nameTypeErr w s name))
  else
    -- :1338-1340
    let finish : Res σ α (Option (Ref α)) → Res σ α (Option (Ref α))
      | (s, .ok r) => (s, .ok r)
      | (s, .error x) =>
        let (s, x) := setContext w s x v name
        (s, .error x)
    match callGetattro w s v name (w.getattro s tp) with
    | some r => finish r
    | none =>
      match w.getattr s tp with
      | some g =>
        match w.utf8 name with
        | .error x => (s, .error x)
        | .ok str => finish (suppressed false (g s v str))
      | none => finish (s, .error (noAttrErr w s tp name))

/-- `PyObject_GetOptionalAttr`, Objects/object.c:1393-1458. The return value is 1 with a result
(`.ok (some r)`), 0 (`.ok none`) or -1 (`.error`). -/
def pyObjectGetOptionalAttr (w : AWorld σ α) (s : σ) (v name : Ref α) : Res σ α (Option (Ref α)) :=
  let tp := w.typeOf s v
  if !w.isStr name then (s, .error (nameTypeErr w s name))
  else
    -- :1450-1457
    let finish : Res σ α (Ref α) → Res σ α (Option (Ref α))
      | (s, .ok r) => (s, .ok (some r))
      | (s, .error x) => if !x.attrErr then (s, .error x) else (s, .ok none)
    match w.getattro s tp with
    | .generic => genericGetAttrWithDict w s v name none true
    | .type =>
      match w.typeGetSup s v name with
      | (s, .ok none) => (s, .ok none)
      | (s, .ok (some r)) => finish (s, .ok r)
      | (s, .error x) => finish (s, .error x)
    | .module => w.moduleGetSup s v name
    | .other f => finish (f s v name)
    | .null =>
      match w.getattr s tp with
      | some g =>
        match w.utf8 name with
        | .error x => (s, .error x)
        | .ok str => finish (g s v str)
      | none => (s, .ok none)

/-- What `_PyObject_GetMethod` leaves: the return value, `*method` and the exception set. -/
structure GM (α : Type) where
  code : Int
  method : Option (Ref α)
  exc : Option (Exn α) := none
  deriving Repr, DecidableEq, Inhabited

/-- `*method = <call>; return 0;` -/
def gmCall : Res σ α (Option (Ref α)) → σ × GM α
  | (s, .ok r) => (s, { code := 0, method := r })
  | (s, .error x) => (s, { code := 0, method := none, exc := some x })

/-- The dict of the instance, :1690-1711 and :1804-1825: `inl attr` for an inline value. -/
def methodDict (w : AWorld σ α) (s : σ) (tp obj name : Ref α) : Ref α ⊕ Option (Ref α) :=
  match (if w.inlineValues s tp then w.tryInline s obj name else none) with
  | some (some attr) => .inl attr
  | some none => .inr none
  | none =>
    if w.managedDict s tp then .inr (w.slotRead s obj .managed)
    else
      match computedDictPointer w s obj with
      | some p => .inr (w.slotRead s obj p)
      | none => .inr none

def isGeneric : Getattro σ α → Bool
  | .generic => true
  | _ => false

/-- `_PyObject_GetMethod`, Objects/object.c:1657-1746. -/
def getMethod (w : AWorld σ α) (s : σ) (obj name : Ref α) : σ × GM α :=
  let tp := w.typeOf s obj
  match w.ready s tp with
  | (s, some x) => (s, { code := 0, method := none, exc := some x })
  | (s, none) =>
  if !isGeneric (w.getattro s tp) || !w.isStrExact name then gmCall (pyObjectGetAttr w s obj name)
  else
  let (s, descr) := w.lookup s tp name
  -- :1677-1689
  let methFound := match descr with
    | some d => w.methodDescr s (w.typeOf s d)
    | none => false
  let f := if methFound then none else descr.bind fun d => w.descrGet s (w.typeOf s d)
  let isData := match descr with
    | some d => w.descrSet s (w.typeOf s d)
    | none => false
  match descr, f, isData with
  | some d, some f, true => gmCall (suppressed false (f s d obj (w.typeOf s obj)))
  | _, _, _ =>
  match methodDict w s tp obj name with
  | .inl attr => (s, { code := 0, method := some attr })
  | .inr dict =>
  -- :1712-1722
  let got : σ × Option (GM α) :=
    match dict with
    | none => (s, none)
    | some d =>
      match w.dictGet s d name with
      | (s, .ok (some r)) => (s, some { code := 0, method := some r })
      | (s, .ok none) => (s, none)
      | (s, .error x) => (s, some { code := 0, method := none, exc := some x })
  match got with
  | (s, some r) => (s, r)
  | (s, none) =>
  -- :1724-1745
  if methFound then (s, { code := 1, method := descr })
  else
    match descr, f with
    | some d, some f => gmCall (suppressed false (f s d obj (w.typeOf s obj)))
    | some d, none => (s, { code := 0, method := some d })
    | none, _ =>
      let (s, x) := setContext w s (noAttrErr w s tp name) obj name
      (s, { code := 0, method := none, exc := some x })

/-- What `_PyObject_GetMethodStackRef` leaves: the return value, `*self`, `*method` and the
exception set. -/
structure GMS (α : Type) where
  code : Int
  self : Option (Ref α)
  method : Option (Ref α)
  exc : Option (Exn α) := none
  deriving Repr, DecidableEq, Inhabited

/-- `*self` is cleared; 0 with the value, or -1. -/
def gmsCall : Res σ α (Option (Ref α)) → σ × GMS α
  | (s, .ok (some r)) => (s, { code := 0, self := none, method := some r })
  | (s, .ok none) => (s, { code := -1, self := none, method := none })
  | (s, .error x) => (s, { code := -1, self := none, method := none, exc := some x })

/-- `_PyObject_GetMethodStackRef`, Objects/object.c:1757-1882; `obj` is what `*self` holds. -/
def getMethodStackRef [DecidableEq α] (w : AWorld σ α) (s : σ) (obj name : Ref α) : σ × GMS α :=
  let tp := w.typeOf s obj
  match w.ready s tp with
  | (s, some x) => (s, { code := -1, self := none, method := none, exc := some x })
  | (s, none) =>
  if !isGeneric (w.getattro s tp) || !w.isStrExact name then gmsCall (pyObjectGetAttr w s obj name)
  else
  let (s, descr) := w.lookup s tp name
  let methFound := match descr with
    | some d => w.methodDescr s (w.typeOf s d)
    | none => false
  let f := if methFound then none else descr.bind fun d => w.descrGet s (w.typeOf s d)
  let isData := match descr with
    | some d => w.descrSet s (w.typeOf s d)
    | none => false
  match descr, f, isData with
  | some d, some f, true => gmsCall (suppressed false (f s d obj (w.typeOf s obj)))
  | _, _, _ =>
  match methodDict w s tp obj name with
  | .inl attr => (s, { code := 0, self := none, method := some attr })
  | .inr dict =>
  -- :1826-1838
  let got : σ × Option (GMS α) :=
    match dict with
    | none => (s, none)
    | some d =>
      match w.dictGet s d name with
      | (s, .error x) => (s, some { code := -1, self := none, method := none, exc := some x })
      | (s, .ok (some r)) => (s, some { code := 0, self := none, method := some r })
      | (s, .ok none) => (s, none)
  match got with
  | (s, some r) => (s, r)
  | (s, none) =>
  -- :1840-1881
  if methFound then (s, { code := 1, self := some obj, method := descr })
  else
    match descr, f with
    | some d, some f =>
      if w.typeOf s d = w.classmethodT then
        (s, { code := 1, self := some tp, method := some (w.wrapped s d) })
      else if w.typeOf s d = w.staticmethodT then
        (s, { code := 0, self := none, method := some (w.wrapped s d) })
      else gmsCall (suppressed false (f s d obj tp))
    | some d, none => (s, { code := 0, self := none, method := some d })
    | none, _ =>
      let (s, x) := setContext w s (noAttrErr w s tp name) obj name
      (s, { code := -1, self := none, method := none, exc := some x })

end PyLean.TypeObj.ObjProto
