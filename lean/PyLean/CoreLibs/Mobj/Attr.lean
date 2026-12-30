import PyLean.CoreLibs.Blt.EnvLaws

/-! The lookup of an attribute of a module, Objects/moduleobject.c:1175-1528, CPython 3.15.2. Programs, steps and laws are written as in Blt/Base.lean. -/

namespace PyLean.CoreLibs.Mobj

open PyLean.CoreLibs.Blt

variable {O E S α β : Type}

/-- What the functions of moduleobject.c ask the rest of the interpreter for -/
structure MEnv (O E S : Type) where
  /-- a str object of a name in the C code -/
  id : String → O
  /-- the characters of a str (a subclass too); nothing for another object -/
  chars : O → Option (List Nat)
  isAttrErr : E → Bool
  /-- md_dict; PyModule_CheckExact() -/
  dictOf : O → O
  exact : O → Bool
  /-- _PyObject_GenericGetAttrWithDict() with suppress 0 and 1: the second gives nothing for an AttributeError. -/
  generic : O → O → Op E S O
  genericOpt : O → O → Op E S (Option O)
  /-- _PyImport_TryLoadLazySubmodule(): the attribute, and recheck_dict -/
  lazySub : O → O → Bool → Op E S (Option O × Bool)
  /-- _PyType_LookupRef() of the type of the module, and whether the type of what it finds has tp_descr_get -/
  typeLookup : O → O → S → Option O
  hasGet : O → Bool
  /-- PyDict_GetItemRef() -/
  getItem : O → O → Op E S (Option O)
  /-- PyLazyImport_CheckExact(), _PyLazyImport_IsResolving(), _PyLazyImport_Reify(placeholder, name, dict) -/
  isLazy : O → Bool
  resolving : O → S → Bool
  reify : O → O → O → Op E S O
  call : O → List O → Op E S O
  /-- PyObject_GetOptionalAttr(), PyObject_IsTrue(), PySequence_Contains() or PySet_Contains() -/
  optAttr : O → O → Op E S (Option O)
  isTrue : O → Op E S Bool
  contains : O → O → Op E S Bool
  /-- config->safe_path, config->sys_path_0, _Py_wgetcwd() -/
  safePath : Bool
  sysPath0 : Option (List Nat)
  cwd : S → Option (List Nat)
  /-- PySys_GetOptionalAttrString(), PyAnySet_Check() -/
  sysAttr : String → Op E S (Option O)
  isAnySet : O → Bool

/-- `%U` -/
def txt (N : MEnv O E S) (x : O) : String := String.ofList (((N.chars x).getD []).map Char.ofNat)

/-- _PyModuleSpec_IsInitializing() (:1178-1190) -/
def initializing_ (N : MEnv O E S) (spec : Option O) : L E S Bool := match spec with
  | none => return false
  | some spec => do match ← op (N.optAttr spec (N.id "_initializing")) with
    | none => return false
    | some v => op (N.isTrue v)
/-- _PyModuleSpec_IsUninitializedSubmodule() (:1196-1209) -/
def uninitialized_ (N : MEnv O E S) (spec : Option O) (name : O) : L E S Bool := match spec with
  | none => return false
  | some spec => do match ← op (N.optAttr spec (N.id "_uninitialized_submodules")) with
    | none => return false
    | some v => op (N.contains v name)
/-- _PyModuleSpec_GetFileOrigin() (:1212-1240) -/
def fileOrigin_ (N : MEnv O E S) (spec : O) : L E S (Option O) := do
  match ← op (N.optAttr spec (N.id "has_location")) with
  | none => return none
  | some h => do
    let t ← op (N.isTrue h)
    if ¬t = true then return none else do
    match ← op (N.optAttr spec (N.id "origin")) with
    | none => return none
    | some o => if ¬(N.chars o).isSome = true then return none else return some o
/-- wcsrchr(root, '/'): what is before the last one, and what is behind it -/
def rsep : List Nat → Option (List Nat × List Nat)
  | [] => none
  | c :: l => match rsep l with
    | some (a, b) => some (c :: a, b)
    | none => if c = 47 then some ([], l) else none
def initPy : List Nat := "__init__.py".toList.map Char.toNat
/-- _PyModule_IsPossiblyShadowing() (:1243-1314) -/
def rootOf (t : List Nat) : Option (List Nat) := match rsep t with
  | none => none
  | some (root, base) => if base = initPy then (rsep root).map (·.1) else some root
def shadowing_ (N : MEnv O E S) (origin : Option O) : L E S Bool := match origin with
  | none => return false
  | some o =>
    if N.safePath = true then return false else
    let t := (N.chars o).getD []
    if 0 ∈ t then fail "ValueError" "embedded null character" else
    match rootOf t with
    | none => return false
    | some root => match N.sysPath0 with
      | none => return false
      | some p => withS fun s => if p = [] then (match N.cwd s with | none => return false | some d => return d == root) else return p == root
/-- module_get_resolved_dict_item() (:1317-1331) -/
def resolvedItem_ (N : MEnv O E S) (dict name : O) : L E S (Option O) := do
  match ← op (N.getItem dict name) with
  | none => return none
  | some v => if ¬N.isLazy v = true then return some v else withS fun s =>
    if (N.resolving v s) = true then return none else do
      let r ← op (N.reify v name dict)
      return some r

/-- _Py_module_getattro_impl() (:1334-1520): the texts for a name that is not found (:1417-1519) -/
def stdlib_ (N : MEnv O E S) (shadow : Bool) (modName : O) : L E S Bool :=
  if shadow = true then do
    match ← op (N.sysAttr "stdlib_module_names") with
    | none => return false
    | some l => if N.isAnySet l = true then op (N.contains l modName) else return false
  else return false
def missing_ (N : MEnv O E S) (md name : O) : L E S α := do
  let err (t : String) : L E S α := fail "AttributeError" t
  let modName ← op (N.getItem md (N.id "__name__"))
  match modName.filter fun x => (N.chars x).isSome with
  | none => err s!"module has no attribute '{txt N name}'"
  | some mn => do
    match ← op (N.getItem md (N.id "__spec__")) with
    | none => err s!"module '{txt N mn}' has no attribute '{txt N name}'"
    | some spec => do
      let origin ← fileOrigin_ N spec
      let shadow ← shadowing_ N origin
      let known ← stdlib_ N shadow mn
      let from_ := (origin.map (txt N)).getD ""
      if known = true then err s!"module '{txt N mn}' has no attribute '{txt N name}' (consider renaming '{from_}' since it has the same name as the standard library module named '{txt N mn}' and prevents importing that standard library module)" else do
      let i ← initializing_ N (some spec)
      if i = true then
        if shadow = true then err s!"module '{txt N mn}' has no attribute '{txt N name}' (consider renaming '{from_}' if it has the same name as a library you intended to import)"
        else if origin.isSome = true then err s!"partially initialized module '{txt N mn}' from '{from_}' has no attribute '{txt N name}' (most likely due to a circular import)"
        else err s!"partially initialized module '{txt N mn}' has no attribute '{txt N name}' (most likely due to a circular import)"
      else do
      let u ← uninitialized_ N (some spec) name
      if u = true then err s!"cannot access submodule '{txt N name}' of module '{txt N mn}' (most likely due to a circular import)"
      else err s!"module '{txt N mn}' has no attribute '{txt N name}'"
/-- :1392-1408, the attribute is there. `none` is NULL without an exception. -/
def found_ (N : MEnv O E S) (md name : O) (suppress : Bool) (a : O) : L E S (Option O) :=
  if ¬N.isLazy a = true then return some a else withS fun s =>
  if suppress = true ∧ N.resolving a s = true then return none else do let v ← op (N.reify a name md); return some v
/-- :1409-1424 and what follows -/
def fallback_ (N : MEnv O E S) (md name : O) (suppress : Bool) : L E S (Option O) := do
  match ← resolvedItem_ N md (N.id "__getattr__") with
  | none => if suppress = true then return none else missing_ N md name
  | some f => do
    match ← try_ (N.call f [name]) with
    | .ok r => return some r
    | .error e => if suppress = true ∧ N.isAttrErr e = true then return none else throwX (.out e)
/-- :1353-1391, the attribute is not there, or only behind a lazy import. -/
def unfound_ (N : MEnv O E S) (m name : O) (suppress : Bool) : L E S (Option O) := do
  let md := N.dictOf m
  let r ← op (N.lazySub m name suppress)
  match r.1 with
  | none => withS fun s =>
    let recheck := r.2 && (N.exact m || match N.typeLookup m name s with | some d => !N.hasGet d | none => true)
    if recheck = true then do
      match ← op (N.getItem md name) with
      | none => fallback_ N md name suppress
      | some a => found_ N md name suppress a
    else fallback_ N md name suppress
  | some a => return some a
def getattro_ (N : MEnv O E S) (m name : O) (suppress : Bool) : L E S (Option O) :=
  if suppress = true then do
    match ← op (N.genericOpt m name) with
    | none => unfound_ N m name suppress
    | some a => found_ N (N.dictOf m) name suppress a
  else do
    match ← try_ (N.generic m name) with
    | .ok a => found_ N (N.dictOf m) name suppress a
    | .error e => if ¬N.isAttrErr e = true then throwX (.out e) else unfound_ N m name suppress
/-- _Py_module_getattro() (:1524-1528) -/
def getattr_ (N : MEnv O E S) (m name : O) : L E S (Option O) := getattro_ N m name false
end PyLean.CoreLibs.Mobj
