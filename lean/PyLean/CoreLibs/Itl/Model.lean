import PyLean.CoreLibs.Irx.Model

/-! The import state from the start to the end of the runtime and of an interpreter. Python/import.c:3368-3486, 4713-4893, CPython 3.15.2, as it is written, when NDEBUG is set. Objects, exceptions too, are of a type O; tables of built-in modules, interpreters and thread states are addresses; `none` is NULL. -/

namespace PyLean.CoreLibs.Itl
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Irx (Thread)

/-- The fields of interp->imports that are used here: modules, modules_by_index, importlib, import_func, lazy_import_func, lazy_pending_submodules, lazy_modules, lazy_imports_filter -/
inductive Field | modules | modulesByIndex | importlib | importFunc | lazyImportFunc | lazyPending | lazyModules | lazyFilter
  deriving DecidableEq
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- INITTAB, which is _PyRuntime.imports.inittab; PyImport_Inittab; inittab_copy -/
  inittab : Option Nat
  table : Nat
  copy : Option Nat
  /-- the fields of each interpreter -/
  imports : Nat → Field → Option O
  out : S
/-- PyStatus: no error, or one with the name of a function, if it has one, and a text -/
inductive Status | ok | error (func : Option T) (msg : T)
  deriving DecidableEq

/-- A call that gives an object or NULL: PyUnicode_FromString(t); Py_BuildValue("{sO}", key, o); _PyNamespace_New(o); create_builtin(tstate, name, spec, initfunc); PyImport_AddModuleRef(t); PyObject_CallMethod(o, name, ...) with objects as arguments; PySys_GetAttrString(t); PyImport_ImportModuleAttrString(module, attr) -/
inductive Call (O : Type) where
  | text (t : T) | attrs (key : T) (o : O) | namespace' (o : O) | createBuiltin (t : Thread) (name spec : O) (initfunc : Option Nat) | addModule (t : T) | method (o : Option O) (name : T) (args : List O) | sysAttr (t : T) | importAttr (module attr : T)
/-- A call that gives a number: init_builtin_modules_table(); PyImport_ImportFrozenModule(t); exec_builtin_or_dynamic(mod); _PyImport_SetModuleString(t, mod); PyList_Insert(l, i, o); _PySys_ClearAttrString(interp, t, verbose) -/
inductive Num (O : Type) where
  | initTable | importFrozen (t : T) | exec (mod : O) | setModule (t : T) (mod : O) | insert (l : O) (i : Int) (o : O) | clearAttr (interp : Nat) (t : T) (verbose : Int)
/-- PySys_FormatStderr(t) or PySys_WriteStderr(t); _PyErr_Print(tstate) or PyErr_Print(); PyErr_FormatUnraisable(t); the end of a reference to o; _extensions_cache_clear_all(); fini_builtin_modules_table(); _PyMem_DefaultRawFree(p) -/
inductive Eff (O : Type) where
  | stderr (formatted : Bool) (t : T) | print (t : Option Thread) | unraisable (t : T) | drop (o : O) | cacheClear | finiTable | free (p : Option Nat)

/-- What is outside. Each call gets the whole state, with the exception that is set, and leaves one. -/
structure World (O S : Type) where
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  eff : Eff O → St O S → St O S
  /-- config.verbose of an interpreter -/
  verbose : Nat → S → Int
  /-- &_PyImport_Inittab[0], the table that is compiled in -/
  static' : Nat

section
variable {O S : Type} (W : World O S)
def put (i : Nat) (f : Field) (v : Option O) (s : St O S) : St O S := { s with imports := fun j g => if j = i ∧ g = f then v else s.imports j g }
/-- if (verbose) PySys_FormatStderr(t) or PySys_WriteStderr(t) -/
def say (verbose : Int) (formatted : Bool) (t : T) (s : St O S) : St O S := if verbose ≠ 0 then W.eff (.stderr formatted t) s else s

/-- bootstrap_imp() (:3372-3413) -/
def boot_ (t : Thread) (s : St O S) : Option O × St O S := match W.call (.text (cs "_imp")) s with
  | (none, s) => (none, s)
  | (some name, s) => match W.call (.attrs (cs "name") name) s with
    | (none, s) => (none, s)
    | (some attrs, s) => match W.call (.namespace' attrs) s with
      | (none, s) => (none, s)
      | (some spec, s) => match W.call (.createBuiltin t name spec none) s with
        | (none, s) => (none, s)
        | (some mod, s) => let a := W.num (.exec mod) s; if a.1 < 0 then (none, a.2) else (some mod, a.2)
/-- init_importlib() (:3426-3472) -/
def initLib_ (t : Thread) (sysmod : O) (s : St O S) : Int × St O S :=
  let verbose := W.verbose t.interp s.out
  let a := W.num (.importFrozen (cs "_frozen_importlib")) (say W verbose true (cs "import _frozen_importlib # frozen\n") s)
  if a.1 ≤ 0 then (-1, a.2) else match W.call (.addModule (cs "_frozen_importlib")) a.2 with
    | (none, s) => (-1, s)
    | (some lib, s) => match boot_ W t (say W verbose true (cs "import _imp # builtin\n") (put t.interp .importlib (some lib) s)) with
      | (none, s) => (-1, s)
      | (some imp, s) =>
        let b := W.num (.setModule (cs "_imp") imp) s
        if b.1 < 0 then (-1, b.2) else match W.call (.method (some lib) (cs "_install") [sysmod, imp]) b.2 with
          | (none, s) => (-1, s)
          | (some _, s) => (0, s)
/-- init_importlib_external() (:3475-3486) -/
def initLibExternal_ (interp : Nat) (s : St O S) : Int × St O S := match W.call (.method (s.imports interp .importlib) (cs "_install_external_importers") []) s with
  | (none, s) => (-1, s)
  | (some _, s) => (0, s)
/-- _PyImport_Init() (:4713-4723) -/
def init_ (s : St O S) : Status × St O S :=
  if s.inittab ≠ none then (.error (some (cs "_PyImport_Init")) (cs "global import state already initialized"), s) else
  let a := W.num .initTable s
  if a.1 ≠ 0 then (.error none (cs "memory allocation failed"), a.2) else (.ok, a.2)
/-- _PyImport_Fini() (:4725-4735) -/
def fini_ (s : St O S) : St O S := W.eff .finiTable (W.eff .cacheClear s)
/-- _PyImport_Fini2() (:4737-4746) -/
def fini2_ (s : St O S) : St O S :=
  let s := { s with table := W.static' }
  { W.eff (.free s.copy) s with copy := none }
/-- _PyImport_InitCore() (:4753-4767) -/
def initCore_ (t : Thread) (sysmod : O) (importlib : Int) (s : St O S) : Status × St O S :=
  if importlib ≠ 0 then (let a := initLib_ W t sysmod s; if a.1 < 0 then (.error (some (cs "_PyImport_InitCore")) (cs "failed to initialize importlib"), a.2) else (.ok, a.2)) else (.ok, s)
/-- _PyImport_IsInitialized() (:4773-4779) -/
def isInit_ (interp : Nat) (s : St O S) : Int := if s.imports interp .modules = none then 0 else 1
/-- Py_CLEAR() of each field in turn: the field is NULL before the reference goes -/
def clearAll (interp : Nat) : List Field → St O S → St O S
  | [], s => s
  | f :: l, s => clearAll interp l (match s.imports interp f with | none => s | some o => W.eff (.drop o) (put interp f none s))
/-- _PyImport_ClearCore() (:4781-4795) -/
def clearCore_ (interp : Nat) (s : St O S) : St O S := clearAll W interp [.modules, .modulesByIndex, .importlib, .importFunc, .lazyImportFunc, .lazyPending, .lazyModules, .lazyFilter] s
/-- if (_PySys_ClearAttrString(interp, name, verbose) < 0) PyErr_FormatUnraisable(t) -/
def clearSys (interp : Nat) (verbose : Int) (name t : T) (s : St O S) : St O S :=
  let a := W.num (.clearAttr interp name verbose) s
  if a.1 < 0 then W.eff (.unraisable t) a.2 else a.2
/-- _PyImport_FiniCore() (:4797-4815) -/
def finiCore_ (interp : Nat) (s : St O S) : St O S :=
  let verbose := W.verbose interp s.out
  clearCore_ W interp (clearSys W interp verbose (cs "modules") (cs "Exception ignored while clearing sys.modules") (clearSys W interp verbose (cs "meta_path") (cs "Exception ignored while clearing sys.meta_path") s))
/-- init_zipimport() (:4822-4856) -/
def initZip_ (_t : Thread) (verbose : Int) (s : St O S) : Int × St O S := match W.call (.sysAttr (cs "path_hooks")) s with
  | (none, s) => (-1, s)
  | (some hooks, s) => match W.call (.importAttr (cs "zipimport") (cs "zipimporter")) (say W verbose false (cs "# installing zipimport hook\n") s) with
    | (none, s) => (0, say W verbose false (cs "# can't import zipimport.zipimporter\n") { s with exc := none })
    | (some zipimporter, s) =>
      let a := W.num (.insert hooks 0 zipimporter) s
      if a.1 < 0 then (-1, a.2) else (0, say W verbose false (cs "# installed zipimport hook\n") a.2)
/-- _PyImport_InitExternal() (:4858-4876) -/
def initExternal_ (t : Thread) (s : St O S) : Status × St O S :=
  let verbose := W.verbose t.interp s.out
  let a := initLibExternal_ W t.interp s
  if a.1 ≠ 0 then (.error (some (cs "_PyImport_InitExternal")) (cs "external importer setup failed"), W.eff (.print (some t)) a.2) else
  let b := initZip_ W t verbose a.2
  if b.1 ≠ 0 then (.error (some (cs "_PyImport_InitExternal")) (cs "initializing zipimport failed"), W.eff (.print none) b.2) else (.ok, b.2)
/-- _PyImport_FiniExternal() (:4878-4893) -/
def finiExternal_ (interp : Nat) (s : St O S) : St O S :=
  let verbose := W.verbose interp s.out
  clearSys W interp verbose (cs "path_hooks") (cs "Exception ignored while clearing sys.path_hooks") (clearSys W interp verbose (cs "path_importer_cache") (cs "Exception ignored while clearing sys.path_importer_cache") s)
end
end PyLean.CoreLibs.Itl
