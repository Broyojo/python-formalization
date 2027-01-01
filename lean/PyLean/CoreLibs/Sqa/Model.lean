import PyLean.CoreLibs.Flp.Model

/-! Short functions of the module sys: counts, caches, the build, the JIT, lazy imports, sys.hash_info. Python/sysmodule.c, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; `none` is NULL. -/

namespace PyLean.CoreLibs.Sqa
open PyLean.CoreLibs.Flp (T cs)

/-- What is there when a function is called -/
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- _PyRuntimeState_GetFinalizing(&_PyRuntime) is not NULL -/
  finalizing : Bool
  /-- config->cpu_count; interp->jit; tstate->current_executor is not NULL -/
  cpuCount : Int
  jit : Bool
  executor : Bool
  /-- all the rest -/
  out : S

/-- The files stdin and stderr of C -/
inductive Stream | stdin | stderr
  deriving DecidableEq
inductive Cls | typeError | valueError | runtimeError
  deriving DecidableEq
/-- An object that C makes of a value: PyLong_FromLong(), PyLong_FromSsize_t(), PyUnicode_FromString() -/
inductive Item | long (n : Int) | ssize (n : Int) | str (t : T)
  deriving DecidableEq

/-- What is outside. Each call gets the whole state, with the exception that is set, and leaves one. File is a FILE *. -/
structure World (O File S : Type) where
  nothing : O
  true_ : O
  false_ : O
  /-- the macros _Py_TIER2, Py_GIL_DISABLED and WITH_PYMALLOC of the build -/
  tier2 : Bool
  gilDisabled : Bool
  pymalloc : Bool
  /-- _Py_GetGlobalAllocatedBlocks(), _PyUnicode_InternedSize_Immortal(), _PyUnicode_InternedSize(), _PyEval_IsGILEnabled(tstate) -/
  allocatedBlocks : St O S → Int × St O S
  internedImmortal : St O S → Int × St O S
  interned : St O S → Int × St O S
  gilEnabled : St O S → Int × St O S
  /-- _PyObject_DebugMallocStats(file), fputc(char, file), _PyObject_DebugTypeStats(file) -/
  mallocStats : Stream → St O S → Int × St O S
  fputc : Char → Stream → St O S → St O S
  typeStats : Stream → St O S → St O S
  /-- PyExc_DeprecationWarning; PyErr_WarnEx(category, text, stack_level) -/
  deprecation : O
  warn : O → T → Int → St O S → Int × St O S
  /-- PyType_ClearCache(), whose number is not looked at; _Py_Executors_InvalidateAll(interp, is_invalidation); _Py_ClearUnusedTLBC(interp) -/
  clearTypes : St O S → St O S
  invalidateAll : Int → St O S → St O S
  clearUnused : St O S → Int × St O S
  /-- PyRun_AnyFileExFlags(file, name, closeit, {cf_flags, cf_feature_version}) -/
  runFile : Stream → T → Int → Int × Int → St O S → Int × St O S
  /-- Py_fopen(path, mode), _PyDumpExecutors(file), fclose(file) -/
  fopen : O → T → St O S → Option File × St O S
  dumpExecutors : File → St O S → Int × St O S
  fclose : File → St O S → St O S
  /-- PyImport_SetLazyImportsFilter(), PyImport_GetLazyImportsFilter(), PyImport_SetLazyImportsMode(), PyImport_GetLazyImportsMode(), with the numbers of the enum (Include/import.h:91-94) -/
  setFilter : O → St O S → Int × St O S
  getFilter : St O S → Option O × St O S
  setMode : Int → St O S → Int × St O S
  getMode : St O S → Int × St O S
  /-- The text of a str, also of a subclass, `none` for another object -/
  text : O → Option T
  /-- PyErr_SetString(class, text): the new exception -/
  error : Cls → T → O
  make : Item → St O S → Option O × St O S
  /-- PyStructSequence_New(&Hash_InfoType); PyStructSequence_SET_ITEM(o, i, v) -/
  newHashInfo : St O S → Option O × St O S
  setItem : O → Nat → O → St O S → St O S
  /-- PyHash_GetFuncDef(): name, hash_bits, seed_bits -/
  hashName : T
  hashBits : Int
  seedBits : Int

/-- PyImport_LAZY_NORMAL, PyImport_LAZY_ALL -/
def lazyNormal : Int := 0
def lazyAll : Int := 1

section
variable {O File S : Type} (W : World O File S)
/-- sys_getallocatedblocks_impl() (:2057-2064) -/
def allocatedBlocks_ (s : St O S) : Int × St O S := W.allocatedBlocks s
/-- sys_getunicodeinternedsize_impl() (:2075-2085) -/
def internedSize_ (onlyImmortal : Int) (s : St O S) : Int × St O S := if onlyImmortal ≠ 0 then W.internedImmortal s else W.interned s
/-- sys__debugmallocstats_impl() (:2196-2208) -/
def debugStats_ (s : St O S) : Option O × St O S :=
  let s := if W.pymalloc = true then
      let (r, s) := W.mallocStats .stderr s
      if r ≠ 0 then W.fputc '\n' .stderr s else s
    else s
  (some W.nothing, W.typeStats .stderr s)
/-- sys__clear_type_cache_impl() (:2222-2236) -/
def clearTypeCache_ (s : St O S) : Option O × St O S :=
  let (r, s) := W.warn W.deprecation (cs "sys._clear_type_cache() is deprecated and scheduled for removal in a future version. Use sys._clear_internal_caches() instead.") 1 s
  if r < 0 then (none, s) else (some W.nothing, W.clearTypes s)
/-- sys__clear_internal_caches_impl() (:2244-2259) -/
def clearCaches_ (s : St O S) : Option O × St O S :=
  let s := if W.tier2 = true then W.invalidateAll 0 s else s
  let (r, s) := if W.gilDisabled = true then W.clearUnused s else (0, s)
  if r < 0 then (none, s) else (some W.nothing, W.clearTypes s)
/-- PyBool_FromLong() (Objects/boolobject.c) -/
def bool_ (n : Int) : O := if n ≠ 0 then W.true_ else W.false_
/-- sys_is_finalizing_impl() (:2270-2275) with Py_IsFinalizing() (Python/pylifecycle.c:152-156) -/
def isFinalizing_ (s : St O S) : Option O × St O S := (some (bool_ W (if s.finalizing = true then 1 else 0)), s)
/-- sys__get_cpu_count_config_impl() (:2637-2643) -/
def cpuCount_ (s : St O S) : Int × St O S := (s.cpuCount, s)
/-- sys__baserepl_impl() (:2651-2658), with _PyCompilerFlags_INIT (Include/cpython/compile.h:32-33) -/
def baserepl_ (s : St O S) : Option O × St O S := (some W.nothing, (W.runFile .stdin (cs "<stdin>") 0 (0, 15) s).2)
/-- sys__is_gil_enabled_impl() (:2667-2676) -/
def gilEnabled_ (s : St O S) : Int × St O S := if W.gilDisabled = true then W.gilEnabled s else (1, s)
/-- sys__dump_tracelets_impl() (:2577-2591) -/
def dumpTracelets_ (outpath : O) (s : St O S) : Option O × St O S := match W.fopen outpath (cs "wb") s with
  | (none, s) => (none, s)
  | (some out, s) =>
    let (err, s) := W.dumpExecutors out s
    let s := W.fclose out s
    if err ≠ 0 then (none, s) else (some W.nothing, s)
/-- _jit_is_available_impl() (:4294-4304), _jit_is_enabled_impl() (:4312-4318), _jit_is_active_impl() (:4326-4332) -/
def jitAvailable_ (s : St O S) : Int × St O S := if W.tier2 = true then (1, s) else (0, s)
def jitEnabled_ (s : St O S) : Int × St O S := (if s.jit = true then 1 else 0, s)
def jitActive_ (s : St O S) : Int × St O S := (if s.executor = true then 1 else 0, s)
/-- sys_set_lazy_imports_filter_impl() (:2811-2820) -/
def setFilter_ (filter : O) (s : St O S) : Option O × St O S :=
  let (r, s) := W.setFilter filter s
  if r < 0 then (none, s) else (some W.nothing, s)
/-- sys_get_lazy_imports_filter_impl() (:2830-2840) -/
def getFilter_ (s : St O S) : Option O × St O S := match W.getFilter s with
  | (none, s) => (some W.nothing, s)
  | (some filter, s) => (some filter, s)
/-- sys_set_lazy_imports_impl() (:2859-2885) -/
def setLazy_ (mode : O) (s : St O S) : Option O × St O S := match W.text mode with
  | none => (none, { s with exc := some (W.error .typeError (cs "mode must be a string: 'normal' or 'all'")) })
  | some t =>
    let set (lazyMode : Int) : Option O × St O S := let (r, s) := W.setMode lazyMode s; if r ≠ 0 then (none, s) else (some W.nothing, s)
    if t = cs "normal" then set lazyNormal else
    if t = cs "all" then set lazyAll else (none, { s with exc := some (W.error .valueError (cs "mode must be 'normal' or 'all'")) })
/-- sys_get_lazy_imports_impl() (:2897-2910) -/
def getLazy_ (s : St O S) : Option O × St O S :=
  let (mode, s) := W.getMode s
  if mode = lazyNormal then W.make (.str (cs "normal")) s else
  if mode = lazyAll then W.make (.str (cs "all")) s else (none, { s with exc := some (W.error .runtimeError (cs "unknown lazy imports mode")) })
/-- SET_HASH_INFO_ITEM() (:1581-1589); what follows it gets the next field. -/
def item_ (hashInfo : O) (field : Nat) (call : Item) (s : St O S) (next : Nat → St O S → Option O × St O S) : Option O × St O S := match W.make call s with
  | (none, s) => (none, s)
  | (some item, s) => next (field + 1) (W.setItem hashInfo field item s)
/-- get_hash_info() (:1568-1603) in a build with 64 bits, where PyHASH_BITS is 61; Include/cpython/pyhash.h:6-20, Include/pyhash.h -/
def hashInfo_ (s : St O S) : Option O × St O S := match W.newHashInfo s with
  | (none, s) => (none, s)
  | (some h, s) =>
    item_ W h 0 (.long (8 * 8)) s fun field s =>
    item_ W h field (.ssize (2 ^ 61 - 1)) s fun field s =>
    item_ W h field (.long 314159) s fun field s =>
    item_ W h field (.long 0) s fun field s =>
    item_ W h field (.long 1000003) s fun field s =>
    item_ W h field (.str W.hashName) s fun field s =>
    item_ W h field (.long W.hashBits) s fun field s =>
    item_ W h field (.long W.seedBits) s fun field s =>
    item_ W h field (.long 0) s fun _ s => (some h, s)
end
end PyLean.CoreLibs.Sqa
