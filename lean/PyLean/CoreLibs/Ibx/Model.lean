import PyLean.CoreLibs.Flp.Model

/-! Built-in and extension modules: how one is made and run, the context for the names of their modules, and the module _imp itself. Python/import.c:48-56, 899-965, 1609-1640, 2504-2626, 5067-5107, 5414-5553, 5606-5674, CPython 3.15.2, as it is written. Objects, exceptions too, are of a type O; `none` is NULL. Py_GIL_DISABLED is not set. -/

namespace PyLean.CoreLibs.Ibx
open PyLean.CoreLibs.Flp (T cs)

/-- What is there when a function is called -/
structure St (O S : Type) where
  /-- the exception that is set -/
  exc : Option O
  /-- PKGCONTEXT of this thread, the address of a text or NULL -/
  context : Option Nat
  /-- all the rest, the texts in memory too -/
  out : S
/-- struct _Py_ext_module_loader_info, the fields that are used here; newcontext is an address -/
structure Info (O : Type) where
  name : O
  path : O
  filename : O
  newcontext : Option Nat
  deriving DecidableEq

/-- The slots of a module definition, in the order that they stand in -/
inductive Slot | abi | exec | interpreters (n : Nat) | gil (n : Nat)
  deriving DecidableEq
/-- struct PyModuleDef -/
structure Def where
  name : T
  doc : T
  size : Int
  methods : List T
  slots : List Slot
  deriving DecidableEq

/-- A call that gives an object, with its arguments; functions in C are addresses -/
inductive Call (O : Type) where
  /-- PyObject_GetAttr(o, &_Py_ID(name)), PyObject_GetAttrString(o, "name") -/
  | getName (o : O) (interned : Bool)
  /-- import_add_module(tstate, name) -/
  | addModule (name : O)
  /-- import_run_extension(tstate, p0, info, spec, modules); import_run_modexport(tstate, ex0, info, spec) -/
  | runExtension (p0 : Nat) (info : Info O) (spec modules : O) | runModexport (ex0 : Nat) (info : Info O) (spec : O)
  /-- PyUnicode_FromWideChar(t, -1); PyModuleDef_Init(d) -/
  | fromWide (t : T) | defInit (d : Def)
/-- A call that gives a number: PySys_Audit("import", "OOOOO", ...); PyModule_Exec(mod); PyModule_Add(mod, name, value), which takes NULL too; PyModule_AddIntConstant(mod, name, n) -/
inductive Num (O : Type) where
  | audit (args : List O) | exec (mod : O) | add (mod : O) (name : T) (value : Option O) | addInt (mod : O) (name : T) (n : Int)
inductive Cls | importError | typeError | valueError
  deriving DecidableEq
/-- PyErr_Format(class, text), with an object for %T, and with a text for %s and %.200s; PyErr_BadInternalCall() of a line; _PyErr_SetModuleNotFoundError(name); _extensions_cache_delete(path, name); fclose(f) -/
inductive Eff (O : Type) where
  | error (c : Cls) (t : T) | format (c : Cls) (t : T) (o : O) | formatText (c : Cls) (t : T) (x : List Nat) | badCall (line : Nat) | notFound (name : O) | cacheDelete (path name : O) | close (f : Nat)
/-- PyUnicode_AsUTF8(o); Py_fopen(o, mode) -/
inductive Addr (O : Type) where
  | utf8 (o : O) | fopen (o : O) (mode : T)

/-- What is outside. Each call gets the whole state, with the exception that is set, and leaves one. -/
structure World (O S : Type) where
  nothing : O
  call : Call O → St O S → Option O × St O S
  num : Num O → St O S → Int × St O S
  eff : Eff O → St O S → St O S
  addr : Addr O → St O S → Option Nat × St O S
  /-- _Py_ext_module_loader_info_init_for_builtin(&info, name), _Py_ext_module_loader_info_init_from_spec(&info, spec): `none` for -1 -/
  infoBuiltin : O → St O S → Option (Info O) × St O S
  infoSpec : O → St O S → Option (Info O) × St O S
  /-- import_find_extension(tstate, info, &cached): the module, and whether cached is not NULL -/
  find : Info O → St O S → (Option O × Bool) × St O S
  /-- _PyImport_GetModuleExportHooks(info, fp, &p0, &ex0) -/
  hooks : Info O → Option Nat → St O S → (Option Nat × Option Nat) × St O S
  /-- lookup_inittab_entry(info), entry inittab-table: the initfunc of the entry, which can be NULL -/
  lookup : Info O → S → Option (Option Nat)
  /-- get_modules_dict(tstate, true) -/
  modules : S → O
  /-- PyUnicode_Check(); PyUnicode_GetLength() == 0; tp_name of the type; PyModule_Check(); PyModule_GetState() is not NULL -/
  isStr : O → Bool
  isEmpty : O → Bool
  typeName : O → List Nat
  isModule : O → S → Bool
  hasState : O → S → Bool
  /-- the bytes from an address to the null byte -/
  text : Nat → S → List Nat
  /-- the interpreter: whether it is the main one, Py_RTFLAGS_USE_MAIN_OBMALLOC and Py_RTFLAGS_MULTI_INTERP_EXTENSIONS of its feature_flags, ceval.own_gil, imports.override_multi_interp_extensions_check, config.check_hash_pycs_mode -/
  isMain : S → Bool
  mainObmalloc : S → Bool
  multiInterp : S → Bool
  ownGil : S → Int
  override : S → Int
  hashMode : S → T

/-- strrchr(t, '.') + 1: what follows the last '.', or `none` for NULL -/
def lastPart : List Nat → Option (List Nat)
  | [] => none
  | c :: l => match lastPart l with
    | some x => some x
    | none => if c = 46 then some l else none
/-- imp_module (:5606-5668) -/
def impModule : Def where
  name := cs "_imp"
  doc := cs "(Extremely) low-level import machinery bits as used by importlib."
  size := 0
  methods := [cs "extension_suffixes", cs "lock_held", cs "acquire_lock", cs "release_lock", cs "find_frozen", cs "get_frozen_object", cs "is_frozen_package", cs "create_builtin", cs "init_frozen", cs "is_builtin", cs "is_frozen", cs "_frozen_module_names",
    cs "_override_frozen_modules_for_tests", cs "_override_multi_interp_extensions_check", cs "create_dynamic", cs "exec_dynamic", cs "exec_builtin", cs "_fix_co_filename", cs "source_hash", cs "_set_lazy_attributes"]
  slots := [.abi, .exec, .interpreters 2, .gil 1]

section
variable {O S : Type} (W : World O S)
/-- is_interpreter_isolated() (:49-55) -/
def isolated_ (s : S) : Bool := !W.isMain s && !W.mainObmalloc s && decide (W.ownGil s ≠ 0)
/-- _PyImport_ResolveNameWithPackageContext() (:913-924) -/
def resolve_ (name : Nat) (s : St O S) : Nat × St O S := match s.context with
  | none => (name, s)
  | some p => match lastPart (W.text p s.out) with
    | none => (name, s)
    | some l => if W.text name s.out = l then (p, { s with context := none }) else (name, s)
/-- _PyImport_SwapPackageContext() (:926-932) -/
def swap_ (new : Option Nat) (s : St O S) : Option Nat × St O S := (s.context, { s with context := new })
/-- exec_builtin_or_dynamic() (:950-965) -/
def exec_ (mod : O) (s : St O S) : Int × St O S :=
  if W.isModule mod s.out = false then (0, s) else if W.hasState mod s.out = true then (0, s) else W.num (.exec mod) s
/-- check_multi_interp_extensions() (:1611-1626) -/
def multi_ (s : S) : Bool := if W.override s < 0 then false else if 0 < W.override s then true else W.multiInterp s
/-- _PyImport_CheckSubinterpIncompatibleExtensionAllowed() (:1628-1640) -/
def allowed_ (name : Nat) (s : St O S) : Int × St O S :=
  if multi_ W s.out = true then (-1, W.eff (.formatText .importError (cs "module %s does not support loading in subinterpreters") (W.text name s.out)) s) else (0, s)

/-- create_builtin() (:2505-2597) -/
def create_ (name spec : O) (initfunc : Option Nat) (s : St O S) : Option O × St O S := match W.infoBuiltin name s with
  | (none, s) => (none, s)
  | (some info, s) =>
    let i : Option (Info O) × St O S := match initfunc with
      | none => (some info, s)
      | some _ => match W.addr (.utf8 info.name) s with
        | (none, s) => (none, s)
        | (some p, s) => (some { info with newcontext := some p }, s)
    match i with
    | (none, s) => (none, s)
    | (some info, s) => match W.find info s with
      | ((some mod, _), s) => (some mod, s)
      | ((none, cached), s) => if s.exc.isSome = true then (none, s) else
        let s := if cached = true then W.eff (.cacheDelete info.path info.name) s else s
        match (match initfunc with | none => W.lookup info s.out | some f => some (some f)) with
        | none => (none, W.eff (.notFound name) s)
        | some none => W.call (.addModule info.name) s
        | some (some p0) => W.call (.runExtension p0 info spec (W.modules s.out)) s
/-- PyImport_CreateModuleFromInitfunc() (:2599-2626) -/
def fromInitfunc_ (spec : O) (initfunc : Option Nat) (s : St O S) : Option O × St O S := match initfunc with
  | none => (none, W.eff (.badCall 2604) s)
  | some f => match W.call (.getName spec true) s with
    | (none, s) => (none, s)
    | (some name, s) => if W.isStr name = false then (none, W.eff (.format .typeError (cs "spec name must be string, not %T") name) s) else create_ W name spec (some f) s
/-- _imp.create_builtin() (:5079-5107) -/
def createBuiltin_ (spec : O) (s : St O S) : Option O × St O S := match W.call (.getName spec false) s with
  | (none, s) => (none, s)
  | (some name, s) => if W.isStr name = false then (none, W.eff (.formatText .typeError (cs "name must be string, not %.200s") (W.typeName name)) s) else
    if W.isEmpty name = true then (none, W.eff (.error .valueError (cs "name must not be empty")) s) else create_ W name spec none s
/-- _imp.create_dynamic() (:5428-5518) -/
def createDynamic_ (spec : O) (file : Option O) (s : St O S) : Option O × St O S := match W.infoSpec spec s with
  | (none, s) => (none, s)
  | (some info, s) => match W.find info s with
    | ((some mod, _), s) => (some mod, s)
    | ((none, cached), s) => if s.exc.isSome = true then (none, s) else
      let s := if cached = true then W.eff (.cacheDelete info.path info.name) s else s
      let a := W.num (.audit [info.name, info.filename, W.nothing, W.nothing, W.nothing]) s
      if a.1 < 0 then (none, a.2) else
      let f : Bool × Option Nat × St O S := match file with
        | none => (true, none, a.2)
        | some _ => match W.addr (.fopen info.filename (cs "r")) a.2 with
          | (none, s) => (false, none, s)
          | (some f, s) => (true, some f, s)
      if f.1 = false then (none, f.2.2) else
      let r : Option O × St O S := match W.hooks info f.2.1 f.2.2 with
        | ((_, some ex0), s) => W.call (.runModexport ex0 info spec) s
        | ((none, none), s) => (none, s)
        | ((some p0, none), s) => W.call (.runExtension p0 info spec (W.modules s.out)) s
      (r.1, match f.2.1 with | some fp => W.eff (.close fp) r.2 | none => r.2)
/-- _imp.exec_dynamic(), _imp.exec_builtin() (:5529-5534, 5548-5553) -/
def execDynamic_ (_module mod : O) (s : St O S) : Int × St O S := exec_ W mod s
def execBuiltin_ (_module mod : O) (s : St O S) : Int × St O S := exec_ W mod s
/-- imp_module_exec() (:5634-5650) -/
def moduleExec_ (module : O) (s : St O S) : Int × St O S :=
  let m := W.call (.fromWide (W.hashMode s.out)) s
  let a := W.num (.add module (cs "check_hash_based_pycs") m.1) m.2
  if a.1 < 0 then (-1, a.2) else
  let b := W.num (.addInt module (cs "pyc_magic_number_token") (3666 + 13 * 2 ^ 16 + 10 * 2 ^ 24)) a.2
  if b.1 < 0 then (-1, b.2) else (0, b.2)
/-- PyInit__imp() (:5670-5674) -/
def init_ (s : St O S) : Option O × St O S := W.call (.defInit impModule) s
end
end PyLean.CoreLibs.Ibx
