import PyLean.CoreLibs.Flp.Model

/-! Importing from C, sys.path_hooks, lazy imports and the small functions of _imp. Python/import.c, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; `none` is NULL. -/

namespace PyLean.CoreLibs.Imw
open PyLean.CoreLibs.Flp (T cs)

/-- What is there when a function is called -/
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- interp->imports: lazy_imports_filter, lazy_imports_mode, dlopenflags, import_func, lazy_import_func, override_frozen_modules, override_multi_interp_extensions_check -/
  filter : Option O
  mode : Int
  dlopen : Int
  importFunc : Option O
  lazyImportFunc : Option O
  overrideFrozen : Int
  overrideMulti : Int
  /-- interp->imports.lock: whether it is locked, whether the current thread has it -/
  locked : Bool
  mine : Bool
  /-- all the rest -/
  out : S

/-- A call that gives an object, with its arguments. A text that is the name of an attribute or a key is the str that is kept for it. -/
inductive Call (O : Type) where
  /-- PyUnicode_FromString(), PyList_New(0), PyDict_New(), PyLong_FromLong(), PyBytes_FromStringAndSize() -/
  | str (t : T) | newList | newDict | long (n : Int) | bytes (l : List Nat)
  /-- PyEval_GetGlobals(); _PyEval_EnsureBuiltinsWithModule(tstate, globals, &builtins), with NULL for a negative number -/
  | globals | ensureBuiltins (globals : O)
  /-- PyObject_GetItem(), PyObject_GetAttr() with a name of C and with an object -/
  | getItem (o : O) (k : T) | getAttr (o : O) (k : T) | getAttrO (o k : O)
  /-- PyObject_CallFunction(f, "OOOOi", name, globals, locals, fromlist, level, NULL), PyObject_CallOneArg(), PyObject_CallMethodOneArg() -/
  | importCall (f name globals locals fromlist : O) (level : Int) | call (f a : O) | method (o : O) (k : T) (a : O)
  /-- import_get_module(tstate, name) and PyImport_GetModule(&_Py_ID(t)), entry impmod-get; import_add_module(tstate, name), entry impmod-add -/
  | lookup (name : O) | getModule (t : T) | addModule (name : O)
  /-- PyImport_ImportModuleLevelObject() -/
  | importLevel (name : O) (globals locals fromlist : Option O) (level : Int)
  /-- PySys_GetAttrString(), PyList_GetItem() -/
  | sysAttr (k : T) | listItem (l : O) (i : Nat)
/-- A call that gives a number: PyErr_WarnEx(PyExc_DeprecationWarning, text, level), PyDict_SetItem(), PyList_Append(), PyList_Size(), PyImport_ImportFrozenModuleObject() -/
inductive Num (O : Type) where
  | warn (t : T) (level : Int) | setItem (d k v : O) | append (l o : O) | listSize (l : O) | importFrozen (name : O)
/-- A call that gives a number and an object: PyDict_GetItemRef(), PyDict_GetItemStringRef() -/
inductive Opt (O : Type) where
  | getRef (d k : O) | getRefString (d : O) (k : T)
/-- _PyErr_SetObject(tstate, PyExc_KeyError, o) for an object and for the str that is kept for a text; _PyImport_AcquireLock(), _PyImport_ReleaseLock() -/
inductive Eff (O : Type) where
  | keyError (o : O) | keyErrorId (t : T) | lock | unlock
inductive Cls | runtimeError | valueError
  deriving DecidableEq

/-- What is outside. Each call gets the whole state, with the exception that is set, and leaves one. -/
structure World (O S : Type) where
  nothing : O
  true_ : O
  false_ : O
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  opt : Opt O → St O S → Int × Option O × St O S
  eff : Eff O → St O S → St O S
  /-- PyDict_Check(), PyList_Check(), PyCallable_Check() -/
  isDict : O → Bool
  isList : O → Bool
  callable : O → Bool
  /-- _PyErr_ExceptionMatches(tstate, PyExc_ImportError) for this exception -/
  isImportError : O → Bool
  /-- PyErr_SetString(class, text): the new exception -/
  error : Cls → T → O
  /-- interp->builtins; whether the interpreter is the main one; Py_GIL_DISABLED; PY_LITTLE_ENDIAN -/
  builtins : O
  main : Bool
  gilDisabled : Bool
  littleEndian : Bool
  /-- _PyImport_DynLoadFiletab to its NULL -/
  suffixes : List T
  /-- _Py_KeyedHash(key, bytes), a number below 2^64 -/
  keyedHash : Nat → List Nat → Nat

section
variable {O S : Type} (W : World O S)
def fail_ (c : Cls) (t : String) (s : St O S) : St O S := { s with exc := some (W.error c (cs t)) }
/-- PyImport_Import() (:4634-4706): the globals and the builtins -/
def found_ (s : St O S) : Option (O × O) × St O S := match W.call .globals s with
  | (some globals, s) => match W.call (.getItem globals (cs "__builtins__")) s with
    | (none, s) => (none, s)
    | (some builtins, s) => (some (globals, builtins), s)
  | (none, s) => if s.exc.isSome = true then (none, s) else match W.call .newDict s with
    | (none, s) => (none, s)
    | (some globals, s) => match W.call (.ensureBuiltins globals) s with
      | (none, s) => (none, s)
      | (some builtins, s) => (some (globals, builtins), s)
/-- The function `__import__` -/
def function_ (builtins : O) (s : St O S) : Option O × St O S :=
  if W.isDict builtins = true then match W.call (.getItem builtins (cs "__import__")) s with
    | (none, s) => (none, W.eff (.keyErrorId (cs "__import__")) s)
    | (some f, s) => (some f, s)
  else W.call (.getAttr builtins (cs "__import__")) s
/-- From import_get_module() on -/
def result_ (name : O) : Option O × St O S → Option O × St O S
  | (none, s) => if s.exc.isSome = true then (none, s) else (none, W.eff (.keyError name) s)
  | (some r, s) => (some r, s)
def called_ (name : O) : Option O × St O S → Option O × St O S
  | (none, s) => (none, s)
  | (some _, s) => result_ W name (W.call (.lookup name) s)
def withFunction_ (name globals fromlist : O) : Option O × St O S → Option O × St O S
  | (none, s) => (none, s)
  | (some f, s) => called_ W name (W.call (.importCall f name globals globals fromlist 0) s)
def withBuiltins_ (name fromlist : O) : Option (O × O) × St O S → Option O × St O S
  | (none, s) => (none, s)
  | (some (globals, builtins), s) => withFunction_ W name globals fromlist (function_ W builtins s)
def import_ (name : O) (s : St O S) : Option O × St O S := match W.call .newList s with
  | (none, s) => (none, s)
  | (some fromlist, s) => withBuiltins_ W name fromlist (found_ W s)
/-- PyImport_ImportModule() (:3652-3664) -/
def importModule_ (name : T) (s : St O S) : Option O × St O S := match W.call (.str name) s with
  | (none, s) => (none, s)
  | (some pname, s) => import_ W pname s
/-- PyImport_ImportModuleNoBlock() (:3677-3688) -/
def noBlock_ (name : T) (s : St O S) : Option O × St O S :=
  let (r, s) := W.num (.warn (cs "PyImport_ImportModuleNoBlock() is deprecated and scheduled for removal in Python 3.15. Use PyImport_ImportModule() instead.") 1) s
  if r ≠ 0 then (none, s) else importModule_ W name s
/-- PyImport_ImportModuleLevel() (:4585-4597) -/
def importLevel_ (name : T) (globals locals fromlist : Option O) (level : Int) (s : St O S) : Option O × St O S := match W.call (.str name) s with
  | (none, s) => (none, s)
  | (some name, s) => W.call (.importLevel name globals locals fromlist level) s
/-- PyImport_ImportModuleAttr() (:4900-4910), PyImport_ImportModuleAttrString() (:4912-4928) -/
def attr_ (modname attrname : O) (s : St O S) : Option O × St O S := match import_ W modname s with
  | (none, s) => (none, s)
  | (some mod, s) => W.call (.getAttrO mod attrname) s
def attrString_ (modname attrname : T) (s : St O S) : Option O × St O S := match W.call (.str modname) s with
  | (none, s) => (none, s)
  | (some modname, s) => match W.call (.str attrname) s with
  | (none, s) => (none, s)
  | (some attrname, s) => attr_ W modname attrname s
/-- PyImport_ReloadModule() (:4603-4622) -/
def reloaded_ (m : O) : Option O × St O S → Option O × St O S
  | (none, s) => (none, s)
  | (some importlib, s) => W.call (.method importlib (cs "reload") m) s
def reload_ (m : O) (s : St O S) : Option O × St O S := match W.call (.getModule (cs "importlib")) s with
  | (none, s) => if s.exc.isSome = true then (none, s) else reloaded_ W m (importModule_ W (cs "importlib") s)
  | (some importlib, s) => reloaded_ W m (some importlib, s)

/-- How the loop over sys.path_hooks ends: with NULL, with no hook, with what a hook gave -/
inductive End (O : Type) | error | nobody | importer (o : O)
/-- get_path_importer() (:3542-3592), the loop, with `left` hooks from number j on -/
def hooks_ (hooks p : O) : Nat → Nat → St O S → End O × St O S
  | _, 0, s => (.nobody, s)
  | j, left + 1, s => match W.call (.listItem hooks j) s with
    | (none, s) => (.error, s)
    | (some hook, s) => match W.call (.call hook p) s with
      | (some importer, s) => (.importer importer, s)
      | (none, s) => if ¬s.exc.any W.isImportError = true then (.error, s) else hooks_ hooks p (j + 1) left { s with exc := none }
def cached_ (cache p : O) : End O × St O S → Option O × St O S
  | (.error, s) => (none, s)
  | (.nobody, s) => (some W.nothing, s)
  | (.importer o, s) => let (r, s) := W.num (.setItem cache p o) s; if r < 0 then (none, s) else (some o, s)
def pathImporter_ (cache hooks p : O) (s : St O S) : Option O × St O S :=
  if ¬W.isList hooks = true then (none, fail_ W .runtimeError "sys.path_hooks is not a list" s) else
  if ¬W.isDict cache = true then (none, fail_ W .runtimeError "sys.path_importer_cache is not a dict" s) else
  let (n, s) := W.num (.listSize hooks) s
  if n < 0 then (none, s) else
  let (r, importer, s) := W.opt (.getRef cache p) s
  if r ≠ 0 then (importer, s) else
  let (r, s) := W.num (.setItem cache p W.nothing) s
  if r ≠ 0 then (none, s) else cached_ W cache p (hooks_ W hooks p 0 n.toNat s)
/-- PyImport_GetImporter() (:3594-3611) -/
def importer_ (p : O) (s : St O S) : Option O × St O S := match W.call (.sysAttr (cs "path_importer_cache")) s with
  | (none, s) => (none, s)
  | (some cache, s) => match W.call (.sysAttr (cs "path_hooks")) s with
  | (none, s) => (none, s)
  | (some hooks, s) => pathImporter_ W cache hooks p s

/-- PyImport_SetLazyImportsFilter() (:4930-4951) in a build with the GIL, where the lock is nothing -/
def setFilter_ [DecidableEq O] (filter : Option O) (s : St O S) : Int × St O S :=
  let filter := if filter = some W.nothing then none else filter
  if filter.isSome = true ∧ ¬filter.any W.callable = true then (-1, fail_ W .valueError "filter provided but is not callable" s) else (0, { s with filter := filter })
/-- PyImport_GetLazyImportsFilter() (:4956-4964), PyImport_SetLazyImportsMode() (:4966-4972), PyImport_GetLazyImportsMode() (:4976-4981) -/
def getFilter_ (s : St O S) : Option O × St O S := (s.filter, s)
def setMode_ (mode : Int) (s : St O S) : Int × St O S := (0, { s with mode := mode })
def getMode_ (s : St O S) : Int × St O S := (s.mode, s)
/-- _PyImport_GetDLOpenFlags() (:935-939), _PyImport_SetDLOpenFlags() (:941-945) -/
def getDlopen_ (s : St O S) : Int × St O S := (s.dlopen, s)
def setDlopen_ (n : Int) (s : St O S) : St O S := { s with dlopen := n }
/-- _PyImport_InitDefaultImportFunc() (:3618-3635) -/
def initDefault_ (s : St O S) : Int × St O S :=
  let (r, f, s) := W.opt (.getRefString W.builtins (cs "__import__")) s
  if r ≤ 0 then (-1, s) else
  let s := { s with importFunc := f }
  let (r, f, s) := W.opt (.getRefString W.builtins (cs "__lazy_import__")) s
  if r ≤ 0 then (-1, s) else (0, { s with lazyImportFunc := f })
/-- _PyImport_IsDefaultImportFunc() (:3637-3641), _PyImport_IsDefaultLazyImportFunc() (:3643-3647) -/
def isDefault_ [DecidableEq O] (f : Option O) (s : St O S) : Int × St O S := (if f = s.importFunc then 1 else 0, s)
def isDefaultLazy_ [DecidableEq O] (f : Option O) (s : St O S) : Int × St O S := (if f = s.lazyImportFunc then 1 else 0, s)

/-- _imp_lock_held_impl() (:4995-5001), _imp_acquire_lock_impl() (:5013-5020), _imp_release_lock_impl() (:5030-5042) -/
def lockHeld_ (s : St O S) : Option O × St O S := (some (if s.locked = true then W.true_ else W.false_), s)
def acquireLock_ (s : St O S) : Option O × St O S := (some W.nothing, W.eff .lock s)
def releaseLock_ (s : St O S) : Option O × St O S :=
  if ¬s.mine = true then (none, fail_ W .runtimeError "not holding the import lock" s) else (some W.nothing, W.eff .unlock s)
/-- _imp_extension_suffixes_impl() (:5116-5145) with HAVE_DYNAMIC_LOADING -/
def suffixLoop_ (list : O) : List T → St O S → Option O × St O S
  | [], s => (some list, s)
  | t :: l, s => match W.call (.str t) s with
    | (none, s) => (none, s)
    | (some item, s) => let (r, s) := W.num (.append list item) s; if r < 0 then (none, s) else suffixLoop_ list l s
def suffixes_ (s : St O S) : Option O × St O S := match W.call .newList s with
  | (none, s) => (none, s)
  | (some list, s) => suffixLoop_ W list W.suffixes s
/-- _imp_init_frozen_impl() (:5156-5170) -/
def initFrozen_ (name : O) (s : St O S) : Option O × St O S :=
  let (ret, s) := W.num (.importFrozen name) s
  if ret < 0 then (none, s) else if ret = 0 then (some W.nothing, s) else W.call (.addModule name) s
/-- _imp__override_frozen_modules_for_tests_impl() (:5371-5378), _imp__override_multi_interp_extensions_check_impl() (:5391-5414) -/
def overrideFrozen_ (n : Int) (s : St O S) : Option O × St O S := (some W.nothing, { s with overrideFrozen := n })
def overrideMulti_ (n : Int) (s : St O S) : Option O × St O S :=
  if W.main = true then (none, fail_ W .runtimeError "_imp._override_multi_interp_extensions_check() cannot be used in the main interpreter" s) else
  if W.gilDisabled = true then (none, fail_ W .runtimeError "_imp._override_multi_interp_extensions_check() cannot be used in the free-threaded build" s) else
  let old := s.overrideMulti
  W.call (.long old) { s with overrideMulti := n }
/-- The bytes of a uint64_t, the lowest first -/
def low_ (x : Nat) : List Nat := (List.range 8).map fun i => x / 256 ^ i % 256
/-- _imp_source_hash_impl() (:5562-5581): hash.data is what the memory holds. -/
def sourceHash_ (key : Int) (source : List Nat) (s : St O S) : Option O × St O S :=
  let x := W.keyedHash (key % 2 ^ 64).toNat source
  let data := if W.littleEndian = true then low_ x else (low_ x).reverse
  let data := if ¬W.littleEndian = true then data.reverse else data
  W.call (.bytes data) s
end
end PyLean.CoreLibs.Imw
