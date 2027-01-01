import PyLean.CoreLibs.Flp.Model

/-! How the module sys is made: its dict, sys.flags, sys.version_info, sys.implementation, sys.abi_info, the names of modules, and what PyConfig gives. Python/sysmodule.c, CPython 3.15.2, as it is written, without the parts under MS_WINDOWS, MS_COREDLL and __EMSCRIPTEN__. Objects, exceptions too, are of a type O; `none` is NULL. -/

namespace PyLean.CoreLibs.Sin
open PyLean.CoreLibs.Flp (T cs)

structure St (O S : Type) where
  /-- the exception that is set; interp->sysdict, interp->sysdict_copy; all the rest -/
  exc : Option O
  sysdict : Option O
  sysdictCopy : Option O
  out : S
/-- The static types of sysmodule.c, each with its description (hash_info_desc and so on) -/
inductive Ty | hashInfo | versionInfo | flags | asyncGenHooks
  deriving DecidableEq

/-- A call that gives an object, with its arguments -/
inductive Call (O : Type) where
  /-- PyUnicode_FromString(), PyUnicode_FromWideChar(text, -1), PyLong_FromLong(), PyLong_FromSsize_t() -/
  | str (t : T) | wide (t : T) | long (n : Int) | ssize (n : Int)
  /-- PyMapping_GetItemString(), Py_BuildValue(format, a, b, c) -/
  | getKey (d : O) (k : T) | build (format a b c : T)
  /-- PyFloat_GetInfo(), PyLong_GetInfo(), PyThread_GetInfo(), PyDict_New(), PyList_New(n), PyTuple_New(n), PyStructSequence_New(&type) -/
  | floatInfo | intInfo | threadInfo | newDict | newList (n : Int) | newTuple (n : Int) | newSeq (ty : Ty)
  /-- _PyImport_GetBuiltinModuleNames(), PyList_AsTuple(), PyObject_CallFunction(f, format, a), _PyNamespace_New() -/
  | builtinNames | asTuple (l : O) | callFunction (f : O) (format : T) (a : O) | namespace_ (d : O)
  /-- _PyWideStringList_AsList(), _PyConfig_CreateXOptionsDict(config), which reads config->xoptions -/
  | asList (l : List T) | xoptions (l : List T)
  /-- PyFile_NewStdPrinter(fd) -/
  | printer (fd : Int)
  /-- _PyImport_InitModules(interp), _PyImport_InitLazyModules(interp), _PyModule_CreateInitialized() for the module of this name, PyModule_GetDict(), PyDict_Copy(), _Py_CreateMonitoringObject() -/
  | modules | lazyModules | module (name : T) (version : Int) | moduleDict (m : O) | copy (d : O) | monitoring
/-- A call that gives a number -/
inductive Num (O : Type) where
  /-- PyDict_SetItemString(d, k, v), and PyDict_SetItem() with the str that is kept for k -/
  | store (d : O) (k : T) (v : O)
  /-- _PyStructSequence_InitBuiltin(interp, &type, &desc), and with the flag Py_TPFLAGS_DISALLOW_INSTANTIATION -/
  | init (ty : Ty) (disallow : Bool)
  /-- PyList_Sort(); fileno(stderr); _PyImport_FixupBuiltin(tstate, m, name, modules); _PySys_SetAttr(name, v), entry sysattr-set -/
  | sort (l : O) | filenoStderr | fixup (m : O) (name : T) (modules : O) | setAttr (k : T) (v : O)

/-- What is outside: the calls, and what the compiler was given. Each call gets the state that the one before it left. -/
structure World (O S : Type) where
  nothing : O
  true_ : O
  false_ : O
  /-- &_Py_ID(t), the str that is kept for this text -/
  id : T → O
  frozenset : O
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  /-- PyStructSequence_SET_ITEM() and PyTuple_SET_ITEM(), also with NULL -/
  setItem : O → Nat → Option O → St O S → St O S
  /-- _PyStructSequence_FiniBuiltin(interp, &type) -/
  fini : Ty → St O S → St O S
  /-- Py_GetVersion(), _Py_gitidentifier(), _Py_gitversion(), _PYTHONFRAMEWORK, Py_GetCopyright(), Py_GetPlatform() -/
  version : T
  gitIdentifier : T
  gitVersion : T
  framework : T
  copyright : T
  platform : T
  /-- ABIFLAGS and MULTIARCH, `none` when they are no macros; _PySys_ImplCacheTag, `none` for NULL -/
  abiflags : Option T
  multiarch : Option T
  cacheTag : Option T
  /-- PY_BIG_ENDIAN; _PY_SHORT_FLOAT_REPR is 1; Py_GIL_DISABLED; Py_DEBUG; __wasi__ -/
  bigEndian : Bool
  shortRepr : Bool
  gilDisabled : Bool
  debug : Bool
  wasi : Bool
  /-- _Py_stdlib_module_names, a table of the build -/
  stdlibNames : List T

/-- What is read of PyConfig, and preconfig->utf8_mode and _Py_GetStdlibDir(); `none` is NULL. -/
structure Config where
  parserDebug : Int
  inspect : Int
  interactive : Int
  optimizationLevel : Int
  writeBytecode : Int
  userSiteDirectory : Int
  siteImport : Int
  useEnvironment : Int
  verbose : Int
  bytesWarning : Int
  quiet : Int
  useHashSeed : Int
  hashSeed : Int
  isolated : Int
  devMode : Int
  utf8Mode : Int
  warnDefaultEncoding : Int
  safePath : Int
  intMaxStrDigits : Int
  enableGil : Int
  threadInheritContext : Int
  contextAwareWarnings : Int
  lazyImports : Int
  moduleSearchPathsSet : Int
  moduleSearchPaths : List T
  executable : Option T
  baseExecutable : Option T
  prefix_ : Option T
  basePrefix : Option T
  execPrefix : Option T
  baseExecPrefix : Option T
  platlibdir : Option T
  pycachePrefix : Option T
  argv : List T
  origArgv : List T
  warnoptions : List T
  xoptions : List T
  stdlibDir : Option T

/-- PyStatus: _PyStatus_OK(), or _PyStatus_ERR(text) with the name of the function that made it -/
inductive Status | ok | err (func text : T)
  deriving DecidableEq

/-- C's !n -/
def not_ (n : Int) : Int := if n = 0 then 1 else 0

section
variable {O S R : Type} (W : World O S)
/-- SetIntItem() and SetStrItem() (:3706-3709): an object that could not be made is stored as NULL. -/
def seqItem_ (o : O) (pos : Nat) (c : Call O) (s : St O S) (next : Nat → St O S → R) : R :=
  let (v, s) := W.call c s
  next (pos + 1) (W.setItem o pos v s)
/-- make_version_info() (:3679-3723) for the macros of Include/patchlevel.h:23-27 -/
def versionInfo_ (s : St O S) : Option O × St O S := match W.call (.newSeq .versionInfo) s with
  | (none, s) => (none, s)
  | (some versionInfo, s) =>
    seqItem_ W versionInfo 0 (.long 3) s fun pos s =>
    seqItem_ W versionInfo pos (.long 15) s fun pos s =>
    seqItem_ W versionInfo pos (.long 2) s fun pos s =>
    seqItem_ W versionInfo pos (.str (cs "final")) s fun pos s =>
    seqItem_ W versionInfo pos (.long 0) s fun _ s =>
    if s.exc.isSome = true then (none, s) else (some versionInfo, s)
/-- SetFlagObj() (:3592-3601) with sys_set_flag() (:3520-3528); SetFlag() is the one below. -/
def flagObj_ (flags : O) (pos : Nat) (value : Option O × St O S) (next : Nat → St O S → Int × St O S) : Int × St O S := match value with
  | (none, s) => (-1, s)
  | (some value, s) => next (pos + 1) (W.setItem flags pos (some value) s)
def flag_ (flags : O) (pos : Nat) (n : Int) (s : St O S) (next : Nat → St O S → Int × St O S) : Int × St O S := flagObj_ W flags pos (W.call (.long n) s) next
def bool_ (n : Int) : O := if n ≠ 0 then W.true_ else W.false_
/-- set_flags_from_config() (:3584-3637) -/
def setFlags_ (c : Config) (flags : O) (s : St O S) : Int × St O S :=
  flag_ W flags 0 c.parserDebug s fun pos s =>
  flag_ W flags pos c.inspect s fun pos s =>
  flag_ W flags pos c.interactive s fun pos s =>
  flag_ W flags pos c.optimizationLevel s fun pos s =>
  flag_ W flags pos (not_ c.writeBytecode) s fun pos s =>
  flag_ W flags pos (not_ c.userSiteDirectory) s fun pos s =>
  flag_ W flags pos (not_ c.siteImport) s fun pos s =>
  flag_ W flags pos (not_ c.useEnvironment) s fun pos s =>
  flag_ W flags pos c.verbose s fun pos s =>
  flag_ W flags pos c.bytesWarning s fun pos s =>
  flag_ W flags pos c.quiet s fun pos s =>
  flag_ W flags pos (if c.useHashSeed = 0 ∨ c.hashSeed ≠ 0 then 1 else 0) s fun pos s =>
  flag_ W flags pos c.isolated s fun pos s =>
  flagObj_ W flags pos (some (bool_ W c.devMode), s) fun pos s =>
  flag_ W flags pos c.utf8Mode s fun pos s =>
  flag_ W flags pos c.warnDefaultEncoding s fun pos s =>
  flagObj_ W flags pos (some (bool_ W c.safePath), s) fun pos s =>
  flag_ W flags pos c.intMaxStrDigits s fun pos s =>
  (fun next => if W.gilDisabled = true then (if c.enableGil = -1 then flagObj_ W flags pos (some W.nothing, s) next else flag_ W flags pos c.enableGil s next) else flagObj_ W flags pos (W.call (.long 1) s) next) fun pos s =>
  flag_ W flags pos c.threadInheritContext s fun pos s =>
  flag_ W flags pos c.contextAwareWarnings s fun pos s =>
  flag_ W flags pos c.lazyImports s fun _ s => (0, s)
/-- make_flags() (:3640-3653) -/
def makeFlags_ (c : Config) (s : St O S) : Option O × St O S := match W.call (.newSeq .flags) s with
  | (none, s) => (none, s)
  | (some flags, s) => let (r, s) := setFlags_ W c flags s
    if r < 0 then (none, s) else (some flags, s)
/-- SET_SYS(key, value) (:4016-4027); the same steps stand in make_impl_info() and make_abi_info(). error is what stands at the label. -/
def set_ (d : O) (key : T) (value : Option O × St O S) (error : St O S → R) (next : St O S → R) : R := match value with
  | (none, s) => error s
  | (some v, s) => let (res, s) := W.num (.store d key v) s
    if res < 0 then error s else next s
/-- The same step for a text that can be missing: COPY_WSTR() (:4179-4182), and an #ifdef -/
def setGiven_ (d : O) (key : T) (value : Option T) (make : T → Call O) (s : St O S) (error : St O S → R) (next : St O S → R) : R := match value with
  | some t => set_ W d key (W.call (make t) s) error next
  | none => next s
/-- The str of a text, or None for NULL -/
def orNone_ (value : Option T) (make : T → Call O) (s : St O S) : Option O × St O S := match value with
  | some t => W.call (make t) s
  | none => (some W.nothing, s)
/-- make_impl_info() (:3743-3817) for PY_VERSION_HEX 0x030F02F0 -/
def implInfo_ (versionInfo : O) (s : St O S) : Option O × St O S :=
  let error (s : St O S) : Option O × St O S := (none, s)
  match W.call .newDict s with
  | (none, s) => (none, s)
  | (some d, s) =>
    set_ W d (cs "name") (W.call (.str (cs "cpython")) s) error fun s =>
    set_ W d (cs "cache_tag") (orNone_ W W.cacheTag .str s) error fun s =>
    set_ W d (cs "version") (some versionInfo, s) error fun s =>
    set_ W d (cs "hexversion") (W.call (.long 0x030F02F0) s) error fun s =>
    setGiven_ W d (cs "_multiarch") W.multiarch .str s error fun s =>
    set_ W d (cs "supports_isolated_interpreters") (some (if W.wasi = true then W.false_ else W.true_), s) error fun s =>
    W.call (.namespace_ d) s
/-- make_abi_info() (:3820-3876) in a build with pointers of 8 bytes -/
def abiInfo_ (s : St O S) : Option O × St O S :=
  let error (s : St O S) : Option O × St O S := (none, s)
  match W.call .newDict s with
  | (none, s) => (none, s)
  | (some d, s) =>
    set_ W d (cs "pointer_bits") (W.call (.long (8 * 8)) s) error fun s =>
    set_ W d (cs "free_threaded") (some (if W.gilDisabled = true then W.true_ else W.false_), s) error fun s =>
    set_ W d (cs "debug") (some (if W.debug = true then W.true_ else W.false_), s) error fun s =>
    set_ W d (cs "byteorder") (some (if W.bigEndian = true then W.id (cs "big") else W.id (cs "little")), s) error fun s =>
    W.call (.namespace_ d) s
/-- list_builtin_module_names() (:2994-3011) -/
def builtinNames_ (s : St O S) : Option O × St O S := match W.call .builtinNames s with
  | (none, s) => (none, s)
  | (some list, s) => let (r, s) := W.num (.sort list) s
    if r ≠ 0 then (none, s) else W.call (.asTuple list) s
/-- The loop of list_stdlib_module_names() (:3023-3030) from i on -/
def namesLoop_ (names : O) : Nat → List T → St O S → Bool × St O S
  | _, [], s => (true, s)
  | i, t :: l, s => match W.call (.str t) s with
    | (none, s) => (false, s)
    | (some name, s) => namesLoop_ names (i + 1) l (W.setItem names i (some name) s)
/-- list_stdlib_module_names() (:3014-3036) -/
def stdlibNames_ (s : St O S) : Option O × St O S := match W.call (.newTuple W.stdlibNames.length) s with
  | (none, s) => (none, s)
  | (some names, s) => match namesLoop_ W names 0 W.stdlibNames s with
    | (false, s) => (none, s)
    | (true, s) => W.call (.callFunction W.frozenset (cs "(O)") names) s
/-- _PySys_SetPreliminaryStderr() (:4258-4277) -/
def stderr_ (d : O) (s : St O S) : Status × St O S :=
  let error (s : St O S) : Status × St O S := (.err (cs "_PySys_SetPreliminaryStderr") (cs "can't set preliminary stderr"), s)
  let (fd, s) := W.num .filenoStderr s
  match W.call (.printer fd) s with
  | (none, s) => error s
  | (some pstderr, s) =>
    set_ W d (cs "stderr") (some pstderr, s) error fun s =>
    set_ W d (cs "__stderr__") (some pstderr, s) error fun s => (.ok, s)
/-- ENSURE_INFO_TYPE() (:4084-4090) and the two calls of _PyStructSequence_InitBuiltin() -/
def init_ (ty : Ty) (disallow : Bool) (s : St O S) (error : St O S → R) (next : St O S → R) : R :=
  let (r, s) := W.num (.init ty disallow) s
  if r < 0 then error s else next s
/-- _PySys_InitCore() (:4032-4158). hashInfo is get_hash_info(), entry sysquick-hash-info. -/
def initCore_ (hashInfo : St O S → Option O × St O S) (c : Config) (d : O) (s : St O S) : Status × St O S :=
  let noType (s : St O S) : Status × St O S := (.err (cs "_PySys_InitCore") (cs "failed to initialize a type"), s)
  let error (s : St O S) : Status × St O S := (.err (cs "_PySys_InitCore") (cs "can't initialize sys module"), s)
  set_ W d (cs "__displayhook__") (W.call (.getKey d (cs "displayhook")) s) error fun s =>
  set_ W d (cs "__excepthook__") (W.call (.getKey d (cs "excepthook")) s) error fun s =>
  set_ W d (cs "__breakpointhook__") (W.call (.getKey d (cs "breakpointhook")) s) error fun s =>
  set_ W d (cs "__unraisablehook__") (W.call (.getKey d (cs "unraisablehook")) s) error fun s =>
  set_ W d (cs "version") (W.call (.str W.version) s) error fun s =>
  set_ W d (cs "hexversion") (W.call (.long 0x030F02F0) s) error fun s =>
  set_ W d (cs "_git") (W.call (.build (cs "(szz)") (cs "CPython") W.gitIdentifier W.gitVersion) s) error fun s =>
  set_ W d (cs "_framework") (W.call (.str W.framework) s) error fun s =>
  set_ W d (cs "api_version") (W.call (.long 1013) s) error fun s =>
  set_ W d (cs "copyright") (W.call (.str W.copyright) s) error fun s =>
  set_ W d (cs "platform") (W.call (.str W.platform) s) error fun s =>
  set_ W d (cs "maxsize") (W.call (.ssize (2 ^ 63 - 1)) s) error fun s =>
  set_ W d (cs "float_info") (W.call .floatInfo s) error fun s =>
  set_ W d (cs "int_info") (W.call .intInfo s) error fun s =>
  init_ W .hashInfo false s noType fun s =>
  set_ W d (cs "hash_info") (hashInfo s) error fun s =>
  set_ W d (cs "maxunicode") (W.call (.long 0x10FFFF) s) error fun s =>
  set_ W d (cs "builtin_module_names") (builtinNames_ W s) error fun s =>
  set_ W d (cs "stdlib_module_names") (stdlibNames_ W s) error fun s =>
  set_ W d (cs "byteorder") (some (if W.bigEndian = true then W.id (cs "big") else W.id (cs "little")), s) error fun s =>
  setGiven_ W d (cs "abiflags") W.abiflags .str s error fun s =>
  init_ W .versionInfo true s noType fun s =>
  match versionInfo_ W s with
  | (none, s) => error s
  | (some versionInfo, s) =>
  set_ W d (cs "version_info") (some versionInfo, s) error fun s =>
  set_ W d (cs "implementation") (implInfo_ W versionInfo s) error fun s =>
  init_ W .flags true s noType fun s =>
  set_ W d (cs "flags") (makeFlags_ W c s) error fun s =>
  set_ W d (cs "float_repr_style") (some (if W.shortRepr = true then W.id (cs "short") else W.id (cs "legacy")), s) error fun s =>
  set_ W d (cs "thread_info") (W.call .threadInfo s) error fun s =>
  set_ W d (cs "abi_info") (abiInfo_ W s) error fun s =>
  init_ W .asyncGenHooks false s noType fun s =>
  set_ W d (cs "meta_path") (W.call (.newList 0) s) error fun s =>
  set_ W d (cs "path_importer_cache") (W.call .newDict s) error fun s =>
  set_ W d (cs "path_hooks") (W.call (.newList 0) s) error fun s =>
  if s.exc.isSome = true then error s else (.ok, s)
/-- _PySys_UpdateConfig() (:4161-4248); d is interp->sysdict. -/
def updateConfig_ (c : Config) (d : O) (s : St O S) : Int × St O S :=
  let error (s : St O S) : Int × St O S := (-1, s)
  (fun next => if c.moduleSearchPathsSet ≠ 0 then set_ W d (cs "path") (W.call (.asList c.moduleSearchPaths) s) error next else next s) fun s =>
  setGiven_ W d (cs "executable") c.executable .wide s error fun s =>
  setGiven_ W d (cs "_base_executable") c.baseExecutable .wide s error fun s =>
  setGiven_ W d (cs "prefix") c.prefix_ .wide s error fun s =>
  setGiven_ W d (cs "base_prefix") c.basePrefix .wide s error fun s =>
  setGiven_ W d (cs "exec_prefix") c.execPrefix .wide s error fun s =>
  setGiven_ W d (cs "base_exec_prefix") c.baseExecPrefix .wide s error fun s =>
  setGiven_ W d (cs "platlibdir") c.platlibdir .wide s error fun s =>
  set_ W d (cs "pycache_prefix") (orNone_ W c.pycachePrefix .wide s) error fun s =>
  set_ W d (cs "argv") (W.call (.asList c.argv) s) error fun s =>
  set_ W d (cs "orig_argv") (W.call (.asList c.origArgv) s) error fun s =>
  set_ W d (cs "warnoptions") (W.call (.asList c.warnoptions) s) error fun s =>
  set_ W d (cs "_xoptions") (W.call (.xoptions c.xoptions) s) error fun s =>
  set_ W d (cs "_stdlib_dir") (orNone_ W c.stdlibDir .wide s) error fun s =>
  match W.call (.newSeq .flags) s with
  | (none, s) => (-1, s)
  | (some newFlags, s) =>
  let (r, s) := setFlags_ W c newFlags s
  if r < 0 then (-1, s) else
  let (res, s) := W.num (.setAttr (cs "flags") newFlags) s
  if res < 0 then (-1, s) else
  set_ W d (cs "dont_write_bytecode") (some (bool_ W (not_ c.writeBytecode)), s) error fun s =>
  if s.exc.isSome = true then error s else (0, s)
/-- _PySys_Create() (:4349-4436) in a build with the GIL: the status, what is written to *sysmod_p, and the state -/
def create_ (hashInfo : St O S → Option O × St O S) (c : Config) (s : St O S) : Status × Option O × St O S :=
  let fails (t : String) (s : St O S) : Status × Option O × St O S := (.err (cs "_PySys_Create") (cs t), none, s)
  let error := fails "can't initialize sys module"
  match W.call .modules s with
  | (none, s) => error s
  | (some modules, s) => match W.call (.module (cs "sys") 1013) s with
  | (none, s) => fails "failed to create a module object" s
  | (some sysmod, s) => match W.call (.moduleDict sysmod) s with
  | (none, s) => error s
  | (some sysdict, s) =>
  let (copy, s) := W.call (.copy sysdict) { s with sysdict := some sysdict }
  let s := { s with sysdictCopy := copy }
  if copy.isNone = true then error s else
  set_ W sysdict (cs "modules") (some modules, s) error fun s =>
  set_ W sysdict (cs "lazy_modules") (W.call .lazyModules s) error fun s =>
  match stderr_ W sysdict s with
  | (.err f t, s) => (.err f t, none, s)
  | (.ok, s) => match initCore_ W hashInfo c sysdict s with
  | (.err f t, s) => (.err f t, none, s)
  | (.ok, s) =>
  let (r, s) := W.num (.fixup sysmod (cs "sys") modules) s
  if r < 0 then error s else
  set_ W sysdict (cs "monitoring") (W.call .monitoring s) error fun s =>
  match W.call (.module (cs "sys._jit") 1013) s with
  | (none, s) => error s
  | (some jit, s) =>
  let (err, s) := W.num (.store sysdict (cs "_jit") jit) s
  if err ≠ 0 then error s else (.ok, some sysmod, s)
/-- _PySys_FiniTypes() (:4438-4454) -/
def finiTypes_ (s : St O S) : St O S := W.fini .asyncGenHooks (W.fini .hashInfo (W.fini .flags (W.fini .versionInfo s)))
end
end PyLean.CoreLibs.Sin
