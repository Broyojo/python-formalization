/-!
The setup of the module unicodedata: unicodedata_exec() with what it calls in the same file, and PyInit_unicodedata().

Each outside call is written down with its arguments, and the k-th one that can fail has the answer ans k: none for a failure, else the object (for an int function its value is not looked at). An exception is the number of the call that set it. C functions and static structures are given by their names.
-/

namespace PyLean.CoreLibs.Ums

/-- What is given to PyModuleDef_Init() -/
structure Def where
  name : String
  doc : String
  size : String
  methods : String
  slots : List (String × String)
  traverse : String
  clear : String
  free : String
  deriving Repr, DecidableEq
/-- unicodedata.c:2394-2404 with the slots of 2387-2392 -/
def moduleDef : Def where
  name := "unicodedata"
  doc := "This module provides access to the Unicode Character Database which\ndefines character properties for all Unicode characters. The data in\nthis database is based on the UnicodeData.txt file version\n17.0.0 which is publicly available from ftp://ftp.unicode.org/.\n\nThe module uses the same names and symbols as defined by the\nUnicodeData File Format 17.0.0."
  size := "sizeof(unicodedatastate)"
  methods := "unicodedata_functions"
  slots := [("_Py_ABI_SLOT", ""), ("Py_mod_exec", "unicodedata_exec"), ("Py_mod_multiple_interpreters", "Py_MOD_PER_INTERPRETER_GIL_SUPPORTED"), ("Py_mod_gil", "Py_MOD_GIL_NOT_USED")]
  traverse := "unicodedata_traverse"
  clear := "unicodedata_clear"
  free := "unicodedata_free"
/-- An object of the type PreviousDBVersion -/
structure Old where
  type : Nat
  name : String
  getrecord : String
  normalization : String
  deriving Repr, DecidableEq
inductive Ev
  /-- PyType_FromModuleAndSpec(module, &spec, bases) -/
  | typeOf (module : Nat) (spec : String) (bases : Option Nat)
  /-- PyType_FromSpec(&spec) -/
  | typeAlone (spec : String)
  /-- PyModule_AddStringConstant(module, name, value) -/
  | addString (module : Nat) (name value : String)
  /-- PyModule_AddType(module, type) -/
  | addType (module type : Nat)
  /-- PyObject_GC_New(PreviousDBVersion, type) -/
  | gcNew (type : Nat)
  /-- PyObject_GC_Track(o), with what o has at this moment -/
  | track (o : Nat) (has : Old)
  /-- PyModule_Add(module, name, value) -/
  | add (module : Nat) (name : String) (value : Option Nat)
  /-- PyCapsule_New(&capi, name, destructor), with the static structure at the pointer -/
  | capsule (getname getcode : String) (name : String) (destructor : Option String)
  | decref (o : Nat)
  /-- PyModuleDef_Init(&def) -/
  | defInit (d : Def)
  deriving Repr, DecidableEq
/-- unicodedatastate -/
structure State where
  segment : Option Nat
  iterator : Option Nat
  deriving Repr, DecidableEq
structure World where
  /-- md_state of each module -/
  mdState : Nat → Nat
  /-- what is at such an address -/
  mem : Nat → State
  log : List Ev := []
  asked : Nat := 0
  exc : Option Nat := none
abbrev M := StateM World
def tell (e : Ev) : M Unit := modify fun w => { w with log := w.log ++ [e] }
/-- A call that can fail -/
def call (ans : Nat → Option Nat) (e : Ev) : M (Option Nat) := do
  let k := (← get).asked
  modify fun w => { w with log := w.log ++ [e], asked := k + 1, exc := if (ans k).isNone then some k else w.exc }
  pure (ans k)
/-- PyModule_Add(): for NULL it fails and the exception stays (modsupport.c:602-635). -/
def addObj (ans : Nat → Option Nat) (m : Nat) (name : String) (v : Option Nat) : M Bool := do
  match v with
  | none => tell (.add m name none); pure false
  | some o => pure (← call ans (.add m name (some o))).isSome

/-- unicodedata.c:105-110 with _PyModule_GetState(), pycore_moduleobject.h:63-65 -/
def getState (w : World) (module : Nat) : Nat := w.mdState module
/-- unicodedata.c:138-151 -/
def newOld (ans : Nat → Option Nat) (type : Nat) (name getrecord normalization : String) : M (Option Nat) := do
  match ← call ans (.gcNew type) with
  | none => pure none
  | some self =>
    tell (.track self { type, name, getrecord, normalization })
    pure (some self)
/-- unicodedata.c:1642-1651 -/
def createCapi (ans : Nat → Option Nat) : M (Option Nat) := call ans (.capsule "capi_getucname" "capi_getcode" "unicodedata._ucnhash_CAPI" none)
def store (p : Nat) (f : State → State) : M Unit := modify fun w => { w with mem := fun q => if q = p then f (w.mem q) else w.mem q }
/-- unicodedata.c:2341-2385 -/
def exec (ans : Nat → Option Nat) (module : Nat) : M Int := do
  let state := getState (← get) module
  match ← call ans (.typeOf module "Segment_spec" none) with
  | none => pure (-1)
  | some segment =>
  store state fun s => { s with segment := some segment }
  match ← call ans (.typeOf module "GraphemeBreakIterator_spec" none) with
  | none => pure (-1)
  | some iterator =>
  store state fun s => { s with iterator := some iterator }
  match ← call ans (.addString module "unidata_version" "17.0.0") with
  | none => pure (-1)
  | some _ =>
  match ← call ans (.typeAlone "ucd_type_spec") with
  | none => pure (-1)
  | some ucdType =>
  match ← call ans (.addType module ucdType) with
  | none => do tell (.decref ucdType); pure (-1)
  | some _ =>
  let v ← newOld ans ucdType "3.2.0" "get_change_3_2_0" "normalization_3_2_0"
  tell (.decref ucdType)
  if ← addObj ans module "ucd_3_2_0" v then
    if ← addObj ans module "_ucnhash_CAPI" (← createCapi ans) then pure 0 else pure (-1)
  else pure (-1)
/-- unicodedata.c:2407-2411 -/
def init (ans : Nat → Option Nat) : M (Option Nat) := call ans (.defInit moduleDef)

end PyLean.CoreLibs.Ums
