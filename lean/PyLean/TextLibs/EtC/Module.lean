import PyLean.TextLibs.EtC.Parser
import PyLean.TextLibs.EtC.ParserLaw

/-! Modules/_elementtree.c:82-135, :681-712, :4449-4589, CPython 3.15.2: the module object and its state, and the end of an element, with their laws -/

namespace PyLean.TextLibs.EtC
open PyLean

/-- `struct PyExpat_CAPI`, Include/pyexpat.h:9-15: what the check looks at -/
structure Capi where
  magic : List Nat
  size : Nat
  version : Nat × Nat × Nat
  deriving DecidableEq, Repr
/-- `elementtreestate`, :82-107; `none` is NULL. -/
structure MState where
  parseError : Option Obj
  deepcopy : Option Obj
  elementPath : Option Obj
  commentFactory : Option Obj
  piFactory : Option Obj
  sText : Option Obj
  sTail : Option Obj
  sAppend : Option Obj
  sFind : Option Obj
  sFindtext : Option Obj
  sFindall : Option Obj
  sIterfind : Option Obj
  sDoctype : Option Obj
  element : Option Obj
  elementIter : Option Obj
  treeBuilder : Option Obj
  xmlParser : Option Obj
  capsule : Option Obj
  capi : Option Capi
  deriving DecidableEq, Repr
/-- The memory of a new state is zeros. -/
def newState : MState := ⟨none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none⟩
/-- A module object: `md_token`, the definition that it was made from, and `md_state` -/
structure Mod where
  token : Obj
  state : Option MState
  deriving DecidableEq, Repr
/-- The world with the modules. `index` is `m_base.m_index` of the definitions, 0 for one that was never used, and `nextIndex` the counter of the interpreter. -/
structure MW (ω : Type) where
  mods : Obj → Option Mod
  index : Obj → Nat
  nextIndex : Nat
  w : ω
variable {ω α β : Type}
abbrev SM (ω : Type) := S (MW ω)
/-- The four specifications of types, by their names, :2352, :4384, :4413, :4442 -/
inductive Spec | elementIter | treeBuilder | element | xmlParser
  deriving DecidableEq, Repr
/-- What the functions of the module ask of the outside -/
structure GIO (ω : Type) where
  /-- `&elementtreemodule` -/
  theDef : Obj
  /-- `type->tp_mro`, whose first item is the type itself; `Py_TPFLAGS_HEAPTYPE`; `ht_module` -/
  mro : Obj → List Obj
  isHeap : Obj → Bool
  moduleOf : Obj → Option Obj
  /-- `PyType_FromModuleAndSpec(m, spec, bases)`; the text is `spec->name`, which is the `tp_name` of the new type, and no bases are NULL. -/
  newType : Obj → String → Spec → Option Obj → M (MW ω) Obj
  /-- `PyImport_ImportModuleAttrString(module, name)`, `PyImport_ImportModule(module)` -/
  importAttr : String → String → M (MW ω) Obj
  importModule : String → M (MW ω) Obj
  /-- `PyCapsule_GetPointer(capsule, name)` -/
  pointer : Obj → String → M (MW ω) Capi
  /-- `PyUnicode_InternFromString` -/
  intern : String → M (MW ω) Obj
  /-- `PyExc_SyntaxError` and the other built-in exceptions, by name -/
  exc : String → Obj
  /-- `PyErr_NewException(name, base, dict)`; `none` is NULL. -/
  newException : String → Option Obj → Option Obj → M (MW ω) Obj
  /-- `_PyType_IsReady(type) || PyType_Ready(type)`: nothing is done for a type that is ready. -/
  ready : Obj → M (MW ω) Unit
  /-- `_PyType_Name`: `tp_name` behind its last dot -/
  typeName : Obj → String
  /-- `PyDict_SetItemString` for the dict of a module -/
  setItem : Obj → String → Obj → M (MW ω) Unit
  /-- `sizeof(struct PyExpat_CAPI)`; the version of the header of expat -/
  sizeofCapi : Nat
  version : Nat × Nat × Nat
variable (E : GIO ω)

/-! ### The state of a module -/
/-- `get_elementtree_state`, :114-119. A pointer to the state is the module that holds it; `none` is NULL. `PyModule_GetState` reads `md_state`. -/
def stateOf (module : Obj) (s : SM ω) : Option Obj := if ((s.w.mods module).bind (·.state)).isSome = true then some module else none
/-- `get_elementtree_state_by_cls`, :122-127: `PyType_GetModuleState`, Objects/typeobject.c:5918-5958 -/
def stateByCls (cls : Obj) (s : SM ω) : Option Obj :=
  if E.isHeap cls = false then none
  else match E.moduleOf cls with
    | none => none
    | some m => if ((s.w.mods m).bind (·.state)).isSome = true then some m else none
/-- `_PyModule_GetToken(module) == token` -/
def hasToken (token : Obj) (s : SM ω) (m : Obj) : Bool := (s.w.mods m).any (·.token == token)
/-- `PyType_GetModuleByDef`, Objects/typeobject.c:5964-6032 -/
def moduleByDef (tp token : Obj) (s : SM ω) : Option Obj :=
  if E.isHeap tp = false then none
  else match (E.moduleOf tp).filter (hasToken token s) with
    | some m => some m
    | none => loop (E.mro tp).tail
where loop : List Obj → Option Obj
  | [] => none
  | c :: l => if E.isHeap c = false then loop l else match (E.moduleOf c).filter (hasToken token s) with
    | some m => some m
    | none => loop l
/-- `get_elementtree_state_by_type`, :130-135 -/
def stateByType (tp : Obj) (s : SM ω) : Option Obj := match moduleByDef E tp E.theDef s with
  | none => none
  | some m => stateOf m s

def mst (s : SM ω) (m : Obj) : MState := ((s.w.mods m).bind (·.state)).getD newState
def setM (s : SM ω) (m : Obj) (f : MState → MState) : SM ω := { s with w := { s.w with mods := fun x => if x = m then (s.w.mods x).map fun y => { y with state := some (f (mst s m)) } else s.w.mods x } }

/-! ### `module_exec` -/
/-- `st->field = call;` The field gets what the call gives, also the NULL of a call that fails; then `goto error`. -/
def store (m : Obj) (call : M (MW ω) α) (put : Option α → MState → MState) : M (MW ω) α := fun s => match call s with
  | (.ok x, s') => (.ok x, setM s' m (put (some x)))
  | (.error e, s') => (.error e, setM s' m (put none))
/-- `st->field = call; if (st->field == NULL) goto error;` -/
def fill (m : Obj) (call : M (MW ω) α) (put : Option α → MState → MState) : M (MW ω) Unit := do let _ ← store m call put; return ()
/-- The `.name` of the four specifications, :2352, :4413, :4384, :4442 -/
def Spec.name : Spec → String
  | .elementIter => "_elementtree._element_iterator"
  | .treeBuilder => "xml.etree.ElementTree.TreeBuilder"
  | .element => "xml.etree.ElementTree.Element"
  | .xmlParser => "xml.etree.ElementTree.XMLParser"
/-- `CREATE_TYPE`, :4458-4467 -/
def createType (m : Obj) (field : MState → Option Obj) (put : Option Obj → MState → MState) (spec : Spec) : M (MW ω) Unit := do
  if (← now fun s => field (mst s m)).isSome = true then return ()
  else fill m (E.newType m spec.name spec none) put
/-- `strcmp(magic, PyExpat_CAPI_MAGIC) != 0` and the four other parts of the check, :4495-4499 -/
def usable (c : Capi) : Bool := cstr c.magic == ascii "pyexpat.expat_CAPI 1.1" && !(c.size < E.sizeofCapi) && c.version.1 == E.version.1 && c.version.2.1 == E.version.2.1 && c.version.2.2 == E.version.2.2
/-- `PyModule_AddObjectRef(m, name, value)`; a NULL comes with its exception, which goes on. -/
def addObject (m : Obj) (name : String) (value : Except Exc Obj) : M (MW ω) Unit := match value with
  | .error e => err e
  | .ok x => E.setItem m name x
/-- `PyModule_AddType` -/
def addType (m : Obj) (type : Obj) : M (MW ω) Unit := do
  E.ready type
  E.setItem m (E.typeName type) type
def addTypes (m : Obj) : List Obj → M (MW ω) Unit
  | [] => return ()
  | t :: l => do addType E m t; addTypes m l
/-- `module_exec`, :4470-4564 -/
def moduleExec (m : Obj) : M (MW ω) Unit := do
  createType E m (·.elementIter) (fun x t => { t with elementIter := x }) .elementIter
  createType E m (·.treeBuilder) (fun x t => { t with treeBuilder := x }) .treeBuilder
  createType E m (·.element) (fun x t => { t with element := x }) .element
  createType E m (·.xmlParser) (fun x t => { t with xmlParser := x }) .xmlParser
  fill m (E.importAttr "copy" "deepcopy") fun x t => { t with deepcopy := x }
  fill m (E.importModule "xml.etree.ElementPath") fun x t => { t with elementPath := x }
  fill m (E.importAttr "pyexpat" "expat_CAPI") fun x t => { t with capsule := x }
  let c ← store m (E.pointer ((← now fun s => (mst s m).capsule).getD 0) "pyexpat.expat_CAPI") fun x t => { t with capi := x }
  if usable E c = false then err (.py (.named "ImportError" "pyexpat version is incompatible"))
  else
  fill m (E.intern "append") fun x t => { t with sAppend := x }
  fill m (E.intern "find") fun x t => { t with sFind := x }
  fill m (E.intern "findall") fun x t => { t with sFindall := x }
  fill m (E.intern "findtext") fun x t => { t with sFindtext := x }
  fill m (E.intern "iterfind") fun x t => { t with sIterfind := x }
  fill m (E.intern "tail") fun x t => { t with sTail := x }
  fill m (E.intern "text") fun x t => { t with sText := x }
  fill m (E.intern "doctype") fun x t => { t with sDoctype := x }
  let e ← trying (E.newException "xml.etree.ElementTree.ParseError" (some (E.exc "SyntaxError")) none)
  modify fun s => setM s m fun t => { t with parseError := e.toOption }
  addObject E m "ParseError" e
  let t ← now fun s => mst s m
  addTypes E m [t.element.getD 0, t.treeBuilder.getD 0, t.xmlParser.getD 0]

/-! ### `PyInit__elementtree` -/
/-- `Py_MOD_PER_INTERPRETER_GIL_SUPPORTED` and `Py_MOD_GIL_NOT_USED` as they stand in the slots -/
inductive Slot_ (ω : Type)
  | abi
  | exec (f : Obj → M (MW ω) Unit)
  | perInterpreterGil
  | gilNotUsed
/-- `struct PyModuleDef elementtreemodule`, :4574-4583: the parts that the import looks at -/
structure Def (ω : Type) where
  name : String
  methods : List String
  slots : List (Slot_ ω)
  /-- `m_size > 0` -/
  hasState : Bool
/-- `elementtreemodule`, with `_functions` :4452-4456 and `elementtree_slots` :4566-4572 -/
def theModule : Def ω := ⟨"_elementtree", ["SubElement", "_set_factories"], [.abi, .exec (moduleExec E), .perInterpreterGil, .gilNotUsed], true⟩
/-- `PyInit__elementtree`, :4586-4589, with `PyModuleDef_Init`, Objects/moduleobject.c:81-144: the address of the definition and what is there -/
def pyInit : M (MW ω) (Obj × Def ω) := do
  modify fun s => if s.w.index E.theDef = 0 then { s with w := { s.w with index := fun d => if d = E.theDef then s.w.nextIndex else s.w.index d, nextIndex := s.w.nextIndex + 1 } } else s
  return (E.theDef, theModule E)

/-! ### `element_dealloc` -/
/-- An element at its end. The garbage collector may have cleared it before: `none` is NULL. -/
structure DElem where
  tag : Option Obj
  text : Option Slot
  tail : Option Slot
  extra : Option (Option Obj × List Obj)
  /-- `weakreflist != NULL` -/
  weak : Bool
  deriving DecidableEq, Repr
/-- The heap; `none` is memory that was given back. -/
structure DS (ω : Type) where
  el : Obj → Option DElem
  w : ω
/-- `PyObject_GC_UnTrack`; `PyObject_ClearWeakRefs`: the weak references are dead, and then their callbacks run; `Py_DECREF` of an object or of the type, which can run `__del__`. None of them raises. -/
structure DIO (ω : Type) where
  untrack : Obj → DS ω → DS ω
  clearWeakRefs : Obj → DS ω → DS ω
  decref : Obj → DS ω → DS ω
  typeOf : Obj → Obj
def DS.put (s : DS ω) (a : Obj) (f : DElem → DElem) : DS ω := { s with el := fun x => if x = a then (s.el x).map f else s.el x }
def DS.get (s : DS ω) (a : Obj) : DElem := (s.el a).getD ⟨none, none, none, none, false⟩
/-- `element_dealloc`, :696-712, with `element_gc_clear`, :681-693, `clear_extra`, :308-323, and `dealloc_extra`, :290-307 -/
def elementDealloc (D : DIO ω) (op : Obj) (s : DS ω) : DS ω :=
  let tp := D.typeOf op
  let s := D.untrack op s
  let s := if (s.get op).weak = true then D.clearWeakRefs op s else s
  let s := match (s.get op).tag with | some x => D.decref x (s.put op fun e => { e with tag := none }) | none => s
  let s := match (s.get op).text with | some x => D.decref x.obj (s.put op fun e => { e with text := none }) | none => s
  let s := match (s.get op).tail with | some x => D.decref x.obj (s.put op fun e => { e with tail := none }) | none => s
  let s := match (s.get op).extra with
    | some (attrib, children) =>
      let s := s.put op fun e => { e with extra := none }
      let s := match attrib with | some d => D.decref d s | none => s
      children.foldl (fun s c => D.decref c s) s
    | none => s
  let s := { s with el := fun x => if x = op then none else s.el x }
  D.decref tp s
end PyLean.TextLibs.EtC
