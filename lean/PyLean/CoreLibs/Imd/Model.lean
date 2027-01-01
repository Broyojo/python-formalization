import PyLean.CoreLibs.Flp.Model

/-! sys.modules as C uses it. Python/import.c:145-526, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; `none` is NULL. -/

namespace PyLean.CoreLibs.Imd
open PyLean.CoreLibs.Flp (T cs)

/-- What is there when a function is called -/
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- interp->imports: modules, lazy_modules, lazy_pending_submodules, importlib, lock.thread, and find_and_load with its fields header and import_level -/
  modules : Option O
  lazyModules : Option O
  lazyPending : Option O
  importlib : O
  lockThread : Int
  header : Int
  importLevel : Int
  /-- config->import_time -/
  importTime : Int
  /-- all the rest -/
  out : S

/-- A call that gives an object: PyDict_New(), PySet_New(0), PyUnicode_FromString(), PyModule_NewObject(), PyWeakref_NewRef(o, NULL), PyUnicode_AsEncodedString(), PyObject_CallMethodOneArg() -/
inductive Call (O : Type) where
  | newDict | newSet | str (t : T) | newModule (name : O) | weakref (o : O) | encode (o : O) (encoding errors : T) | method (o : O) (name : T) (arg : O)
/-- A call that gives a number: PyObject_SetItem(), PyMapping_SetItemString(), PyDict_Pop(m, k, NULL), PyMapping_DelItem(), _PyModuleSpec_IsInitializing() -/
inductive Num (O : Type) where
  | setItem (m k v : O) | setItemString (m : O) (k : T) (v : O) | dictPop (m k : O) | delItem (m k : O) | isInitializing (spec : Option O)
/-- A call that gives a number and an object: PyMapping_GetOptionalItem(), PyObject_GetOptionalAttr() -/
inductive Opt (O : Type) where
  | getItem (m k : O) | getAttr (o : O) (k : T)
/-- A call that gives nothing that is looked at: _PyRecursiveMutex_Lock() and _PyRecursiveMutex_Unlock() for the import lock, fputs(text, stderr), fprintf(stderr, format, width, text), remove_importlib_frames(tstate), Py_DECREF(o), PyException_SetContext(e, context) -/
inductive Eff (O : Type) where
  | lock | unlock | fputs (t : T) | fprintf (format : T) (width : Int) (text : T) | trim | drop (o : O) | setContext (e context : O)
inductive Cls | runtimeError
  deriving DecidableEq

/-- What is outside. Each call gets the whole state, with the exception that is set, and leaves one. -/
structure World (O S : Type) where
  nothing : O
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  opt : Opt O → St O S → Int × Option O × St O S
  eff : Eff O → St O S → St O S
  /-- PyModule_Check(), PyDict_CheckExact() -/
  isModule : O → Bool
  dictExact : O → Bool
  /-- _PyErr_ExceptionMatches(tstate, PyExc_KeyError) for this exception -/
  isKeyError : O → Bool
  /-- _PyWeakref_GET_REF(ref) -/
  target : O → St O S → Option O
  /-- PyBytes_AS_STRING(o), to the first null character -/
  bytes : O → T
  /-- PyThread_get_thread_ident_ex() -/
  ident : Int
  /-- _PyErr_SetString(class, text): the new exception -/
  error : Cls → T → O

/-- What a function gives that can end the process with Py_FatalError() -/
inductive Res (O S R : Type) | val (r : R) (s : St O S) | fatal (func text : T) (s : St O S)

section
variable {O S : Type} [DecidableEq O] (W : World O S)
/-- _PyImport_AcquireLock() (:152-156), _PyImport_ReleaseLock() (:158-162), _PyImport_ReInitLock() (:164-169) -/
def acquire_ (s : St O S) : St O S := W.eff .lock s
def release_ (s : St O S) : St O S := W.eff .unlock s
def reinit_ (s : St O S) : St O S := { s with lockThread := W.ident }
/-- _PyImport_InitModules() (:176-185) -/
def initModules_ (s : St O S) : Option O × St O S :=
  let (d, s) := W.call .newDict s
  let s := { s with modules := d }
  if s.modules.isNone = true then (none, s) else (s.modules, s)
/-- _PyImport_GetModules() (:187-191) -/
def getModules_ (s : St O S) : Option O × St O S := (s.modules, s)
/-- _PyImport_GetModulesRef() (:193-205) -/
def modulesRef_ (s : St O S) : Option O × St O S :=
  let s := acquire_ W s
  let modules := s.modules
  let modules := if modules.isNone = true then some W.nothing else modules
  (modules, release_ W s)
/-- _PyImport_ClearModules() (:207-211) -/
def clearModules_ (s : St O S) : St O S := { s with modules := none }
/-- get_modules_dict() (:213-231) -/
def getDict_ (fatal : Bool) (s : St O S) : Res O S (Option O) := match s.modules with
  | none => if fatal = true then .fatal (cs "get_modules_dict") (cs "interpreter has no modules dictionary") s else .val none { s with exc := some (W.error .runtimeError (cs "unable to get sys.modules")) }
  | some modules => .val (some modules) s
/-- PyImport_GetModuleDict() (:233-238) -/
def moduleDict_ (s : St O S) : Res O S (Option O) := getDict_ W true s
/-- _PyImport_SetModule() (:240-246), _PyImport_SetModuleString() (:248-254). With true, the dict is never NULL. -/
def setModule_ (name m : O) (s : St O S) : Res O S Int := match getDict_ W true s with
  | .fatal f t s => .fatal f t s
  | .val none s => .val (-1) s
  | .val (some modules) s => let (r, s) := W.num (.setItem modules name m) s; .val r s
def setModuleString_ (name : T) (m : O) (s : St O S) : Res O S Int := match getDict_ W true s with
  | .fatal f t s => .fatal f t s
  | .val none s => .val (-1) s
  | .val (some modules) s => let (r, s) := W.num (.setItemString modules name m) s; .val r s
/-- import_get_module() (:256-269) -/
def lookup_ (name : O) (s : St O S) : Res O S (Option O) := match getDict_ W false s with
  | .fatal f t s => .fatal f t s
  | .val none s => .val none s
  | .val (some modules) s => let (_, m, s) := W.opt (.getItem modules name) s; .val m s
/-- _PyImport_InitLazyModules() (:271-280), _PyImport_ClearLazyModules() (:282-287) -/
def initLazy_ (s : St O S) : Option O × St O S :=
  let (d, s) := W.call .newDict s
  let s := { s with lazyPending := d }
  let (d, s) := W.call .newSet s
  let s := { s with lazyModules := d }
  (s.lazyModules, s)
def clearLazy_ (s : St O S) : St O S := { s with lazyModules := none, lazyPending := none }
/-- get_importtime_name() (:298-309) -/
def timeName_ (name : O) (s : St O S) : Option O × St O S :=
  let exc := s.exc
  let (encoded, s) := W.call (.encode name (cs "utf-8") (cs "backslashreplace")) { s with exc := none }
  let s := if encoded.isNone = true then { s with exc := none } else s
  (encoded, { s with exc := exc })
/-- import_ensure_initialized() (:311-358) from the label done on, with _IMPORT_TIME_HEADER() (:131-138) -/
def done_ (rc : Int) (name : O) (s : St O S) : Int × St O S :=
  if s.importTime = 2 then
    let s := if s.header ≠ 0 then { W.eff (.fputs (cs "import time: self [us] | cumulative | imported package\n")) s with header := 0 } else s
    let (encoded, s) := timeName_ W name s
    (rc, W.eff (.fprintf (cs "import time: cached    | cached     | %*s\n") (s.importLevel * 2) (match encoded with | some o => W.bytes o | none => cs "?")) s)
  else (rc, s)
def ensureRc_ (mod : O) (s : St O S) : Int × St O S :=
  let (rc, spec, s) := W.opt (.getAttr mod (cs "__spec__")) s
  if rc > 0 then W.num (.isInitializing spec) s else (rc, s)
def waited_ (rc : Int) (name : O) : Option O × St O S → Int × St O S
  | (none, s) => (-1, s)
  | (some _, s) => done_ W rc name s
def ensure_ (mod name : O) (s : St O S) : Int × St O S :=
  let (rc, s) := ensureRc_ W mod s
  if rc = 0 then done_ W rc name s else
  if rc < 0 then (rc, s) else waited_ W rc name (W.call (.method s.importlib (cs "_lock_unlock_module") name) s)
/-- PyImport_GetModule() (:362-397), with the label error -/
def getModule_ (name : O) (s : St O S) : Res O S (Option O) := match lookup_ W name s with
  | .fatal f t s => .fatal f t s
  | .val none s => .val none s
  | .val (some mod) s =>
    if mod = W.nothing then .val (some mod) s else
    let (r, s) := ensure_ W mod name s
    if r < 0 then .val none (W.eff .trim s) else match lookup_ W name s with
    | .fatal f t s => .fatal f t s
    | .val check s =>
      if check ≠ some mod then (if s.exc.isSome = true then .val none (W.eff .trim s) else .val none s) else .val (some mod) s
/-- import_add_module_lock_held() (:403-423) from PyModule_NewObject() on -/
def added_ (modules name : O) : Option O × St O S → Option O × St O S
  | (none, s) => (none, s)
  | (some m, s) => let (r, s) := W.num (.setItem modules name m) s; if r ≠ 0 then (none, s) else (some m, s)
def addHeld_ (modules name : O) (s : St O S) : Option O × St O S :=
  let (r, m, s) := W.opt (.getItem modules name) s
  if r < 0 then (none, s) else
  if m.any W.isModule = true then (m, s) else added_ W modules name (W.call (.newModule name) s)
/-- import_add_module() (:425-438) -/
def addModule_ (name : O) (s : St O S) : Res O S (Option O) := match getDict_ W false s with
  | .fatal f t s => .fatal f t s
  | .val none s => .val none s
  | .val (some modules) s => let (m, s) := addHeld_ W modules name s; .val m s
/-- PyImport_AddModuleRef() (:440-451) -/
def addRef_ (name : T) (s : St O S) : Res O S (Option O) := match W.call (.str name) s with
  | (none, s) => .val none s
  | (some name, s) => addModule_ W name s
/-- PyImport_AddModuleObject() (:454-488) behind import_add_module() -/
def borrowed_ (mod : O) (s : St O S) : Res O S (Option O) :=
  let (ref, s) := W.call (.weakref mod) s
  let s := W.eff (.drop mod) s
  match ref with
  | none => .val none s
  | some ref =>
    let mod := W.target ref s
    if mod.isNone = true ∧ ¬s.exc.isSome = true then .val none { s with exc := some (W.error .runtimeError (cs "sys.modules does not hold a strong reference to the module")) } else .val mod s
def addObject_ (name : O) (s : St O S) : Res O S (Option O) := match addModule_ W name s with
  | .fatal f t s => .fatal f t s
  | .val none s => .val none s
  | .val (some mod) s => borrowed_ W mod s
/-- PyImport_AddModule() (:491-501) -/
def addString_ (name : T) (s : St O S) : Res O S (Option O) := match W.call (.str name) s with
  | (none, s) => .val none s
  | (some name, s) => addObject_ W name s
/-- _PyErr_ChainExceptions1() (Python/errors.c:716-737) -/
def chain_ (exc : Option O) (s : St O S) : St O S := match exc with
  | none => s
  | some exc => match s.exc with
    | some exc2 => { W.eff (.setContext exc2 exc) { s with exc := none } with exc := some exc2 }
    | none => { s with exc := some exc }
/-- remove_module() (:504-526) -/
def removed_ (modules name : O) (s : St O S) : St O S :=
  if W.dictExact modules = true then (W.num (.dictPop modules name) s).2 else
    let (r, s) := W.num (.delItem modules name) s
    if r < 0 then (if s.exc.any W.isKeyError = true then { s with exc := none } else s) else s
def remove_ (name : O) (s : St O S) : Res O S Unit :=
  let exc := s.exc
  match getDict_ W true { s with exc := none } with
  | .fatal f t s => .fatal f t s
  | .val none s => .val () s
  | .val (some modules) s => .val () (chain_ W exc (removed_ W modules name s))
end
end PyLean.CoreLibs.Imd
