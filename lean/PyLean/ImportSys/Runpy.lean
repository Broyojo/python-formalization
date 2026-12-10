import PyLean.ImportSys.ResolveName

/-!
`Lib/runpy.py`, CPython 3.15.2: `_TempModule`, `_ModifiedArgv0`, `_run_code`,
`_run_module_code`, `_get_module_details`, `_run_module_as_main`, `run_module`,
`_get_main_module_details`, `_get_code_from_file`, `run_path`. Scope: `RunBase.lean` and
`Pkgutil.lean`; besides, `init_globals` is a dict given by its items (not reachable from the
code that runs), `mod_name` is a `str` (`run_module`'s documented argument), `run_path`'s
`run_name` is a `str` or `None`, `alter_argv` / `alter_sys` are `bool`s, `sys.executable` is a
`str`, and the classes `error` stands for (`ImportError`, `_Error`) are told apart by name.
-/

namespace PyLean.ImportSys.Run

open PyLean.UnicodeObj

variable {U α : Type}

/-! ### `_TempModule` and `_ModifiedArgv0` -/

/-- A `_TempModule` instance: `mod_name`, `module`, `_saved_module`. -/
structure TempMod where
  modName : String
  module : Obj
  saved : List Obj
  deriving Repr, DecidableEq

/-- The `TypeError` of `ModuleType(name)` for a non-`str` name. -/
def moduleTypeErr (o : Obj) : PExc :=
  mkE "TypeError" s!"module() argument 'name' must be str, not {if o = .none then "None" else o.tpName}"

/-- `_TempModule.__init__(mod_name)`, `Lib/runpy.py:28-31`: `ModuleType(mod_name)` (a new
module, or the `TypeError` for a non-`str` name), `_saved_module = []`. -/
def tempInit : Obj → RM U TempMod
  | .str n => do
    let m ← moduleType (.str n)
    pure { modName := n, module := m, saved := [] }
  | o => raise (moduleTypeErr o)

/-- `_TempModule.__enter__()`, `:33-40`: the current `sys.modules[mod_name]` is appended to
`_saved_module` when present (`KeyError` ignored), then `sys.modules[mod_name] = module`. -/
def tempEnter (t : TempMod) : RM U TempMod := fun s =>
  let saved := match lk t.modName s.modules with
    | some v => t.saved ++ [v]
    | none => t.saved
  ({ s with modules := setK t.modName t.module s.modules }, .ok { t with saved })

/-- `_TempModule.__exit__(*args)`, `:42-47`: restore `_saved_module[0]`, or `del
sys.modules[mod_name]` (its `KeyError` propagates); then `_saved_module = []`. -/
def tempExit (t : TempMod) : RM U TempMod :=
  match t.saved with
  | v :: _ => do
    modSet t.modName v
    pure { t with saved := [] }
  | [] => do
    modDel t.modName
    pure { t with saved := [] }

/-- A `_ModifiedArgv0` instance: `value`, `_saved_value`, `_sentinel`. -/
structure Argv0 where
  value : Obj
  saved : Obj
  sentinel : Obj
  deriving Repr, DecidableEq

/-- `_ModifiedArgv0.__init__(value)`, `:50-52`: `_saved_value = _sentinel = object()`. -/
def argvInit (v : Obj) : RM U Argv0 := do
  let o ← freshObj
  pure { value := v, saved := o, sentinel := o }

def alreadyErr : PExc := mkE "RuntimeError" "Already preserving saved value"

/-- `_ModifiedArgv0.__enter__()`, `:54-58`: `RuntimeError` unless `_saved_value is _sentinel`;
`_saved_value = sys.argv[0]`; `sys.argv[0] = value`. -/
def argvEnter (a : Argv0) : RM U Argv0 :=
  if a.saved ≠ a.sentinel then raise alreadyErr
  else do
    let v ← argv0
    setArgv0 a.value
    pure { a with saved := v }

/-- `_ModifiedArgv0.__exit__(*args)`, `:60-62`: `self.value = self._sentinel` (the attribute
reset is `value`, not `_saved_value`), then `sys.argv[0] = _saved_value`. -/
def argvExit (a : Argv0) : RM U Argv0 := do
  let a := { a with value := a.sentinel }
  setArgv0 a.saved
  pure a

/-- `with _TempModule(mod_name) as temp_module, _ModifiedArgv0(fname): body`: the first manager
is built and entered, then the second; the exits run in reverse order, each also when the
body or the later manager raised, and an exception of an exit replaces the one in flight. -/
def withTempArgv (modName fname : Obj) (body : TempMod → RM U α) : RM U α := do
  let t ← tempInit modName
  let t ← tempEnter t
  finallyE (do
      let a ← argvInit fname
      let a ← argvEnter a
      finallyE (body t) (do let _ ← argvExit a; pure ()))
    (do let _ ← tempExit t; pure ())

/-! ### `_run_code` and `_run_module_code` -/

/-- `_run_code(code, run_globals, init_globals, mod_name, mod_spec, pkg_name, script_name)`,
`Lib/runpy.py:65-88`, with `run_globals` dict `g`. -/
def runCode (O : Ops U) (code : Obj) (g : Nat) (init : Option (List (String × Obj)))
    (modName modSpec pkgName scriptName : Obj) : RM U Nat := do
  match init with
  | some i => dictUpdate g i
  | none => pure ()
  let (loader, fname, pkg) ← if modSpec = .none then pure (Obj.none, scriptName, pkgName) else do
    let loader ← O.getAttr modSpec "loader"
    let fname ← O.getAttr modSpec "origin"
    let _cached ← O.getAttr modSpec "cached"
    let pkg ← if pkgName = .none then O.getAttr modSpec "parent" else pure pkgName
    pure (loader, fname, pkg)
  dictUpdate g [("__name__", modName), ("__file__", fname), ("__doc__", .none),
    ("__loader__", loader), ("__package__", pkg), ("__spec__", modSpec)]
  O.exec code g
  pure g

/-- `_run_module_code(code, init_globals, mod_name, mod_spec, pkg_name, script_name)`,
`Lib/runpy.py:90-101`: the temporary module's dict runs the code; a copy of it, taken after
both exits, is returned. -/
def runModuleCode (O : Ops U) (code : Obj) (init : Option (List (String × Obj)))
    (modName modSpec pkgName scriptName : Obj) : RM U Nat := do
  let fname ← if modSpec = .none then pure scriptName else O.getAttr modSpec "origin"
  let g ← withTempArgv modName fname (fun t => do
    let g ← dictOfM O t.module
    let _ ← runCode O code g init modName modSpec pkgName scriptName
    pure g)
  dictCopy g

/-! ### `_get_module_details` -/

/-- What `_get_module_details` returns: `mod_name, spec, code`. -/
structure Details where
  name : String
  spec : Obj
  code : Obj
  deriving Repr, DecidableEq

/-- `error(msg, **kwargs)` for the class with MRO `error`: `name=mod_name` only when it is an
`ImportError` (`:106`). -/
def errOf (error : List String) (modName msg : String) : PExc :=
  { mro := error, msg, name := if error.contains "ImportError" then some modName else none }

def importErrorMro : List String := ["ImportError", "Exception", "BaseException"]
def runpyErrorMro : List String := ["_Error", "Exception", "BaseException"]

/-- The exception object as `str.format` sees it: `format(e, '')` is `str(e)`
(`object.__format__`; another spec is its `TypeError`); its `repr` and attributes are out of
scope (the `<scope>` marker). -/
def excG (e : PExc) : GObj :=
  .user e.cls
    (fun spec => if spec = [] then .ok (.str (lit e.msg))
      else .error (.typeError s!"unsupported format string passed to {e.cls}.__format__"))
    (.ok (.str (lit e.msg))) (.error (.named "<scope>" "repr of an exception"))
    (fun _ => .error (.named "<scope>" "attribute of an exception")) none

/-- A `str.format` exception as raised. -/
def fromPy : PyExc → PExc
  | .named "<scope>" m => scopeE m
  | e => mkE e.className e.message

/-- The template of `:137-140`: the hint is appended (as an f-string) before `.format` runs. -/
def specErrTemplate (modName : String) : String :=
  "Error while finding module specification for {!r} ({}: {})" ++
    (if endsWith modName ".py" then
      s!". Try using '{dropRight modName 3}' instead of '{modName}' as the module name."
    else "")

/-- `msg.format(mod_name, type(ex).__name__, ex)`, `:141` (`UnicodeObj/FormatStr.lean`). -/
def specErrMsg (modName : String) (e : PExc) : Except PExc String :=
  match doStringFormat (lit (specErrTemplate modName)) [.str (lit modName), .str (lit e.cls), excG e]
      none with
  | .ok r => .ok (toLeanString r)
  | .error pe => .error (fromPy pe)

/-- The `RuntimeWarning` text of `:125-128` (`.format` with keyword arguments: the names are
arguments, not template). -/
def warnMsg (modName pkg : String) : String :=
  s!"{pyRepr modName} found in sys.modules after import of package {pyRepr pkg}, but prior to " ++
    s!"execution of {pyRepr modName}; this may result in unpredictable behaviour"

/-- `:114-120`: an `ImportError` from importing the parent is ignored when its `name` is the
parent or one of its ancestors; otherwise (also `name` `None`) it propagates. -/
def parentImportHandler (pkg : String) (e : PExc) : RM U Unit :=
  if e.isA "ImportError" then
    match e.name with
    | none => raise e
    | some n => if n != pkg && !startsWith pkg (n ++ ".") then raise e else pure ()
  else raise e

/-- `:131-142`: the four classes are wrapped in `error`, other exceptions propagate. -/
def findSpecHandler (error : List String) (modName : String) (e : PExc) : RM U Obj :=
  if e.isA "ImportError" || e.isA "AttributeError" || e.isA "TypeError" || e.isA "ValueError" then
    match specErrMsg modName e with
    | .ok m => raise { errOf error modName m with cause := some e.cls }
    | .error fe => raise fe
  else raise e

/-- `:109-129`: for a dotted name, `__import__(pkg_name)` (`parentImportHandler`), then the
`RuntimeWarning` when `sys.modules.get(mod_name)` is not `None` and has no `__path__`. -/
def gmdParent (O : Ops U) (modName : String) : RM U Unit :=
  let pkg := rpartition0 modName
  if pkg.isEmpty then pure ()
  else do
    tryE (O.import_ pkg) (parentImportHandler pkg)
    let ex ← modGet modName
    match ex with
    | some v =>
      if v = .none then pure ()
      else do
        let h ← hasattrM O v "__path__"
        if !h then O.warn (warnMsg modName pkg) else pure ()
    | none => pure ()

/-- `:151-156`: an exception of class `error` from the recursive call propagates when
`mod_name` is not in `sys.modules`, and is re-raised as `error("%s; %r is a package and cannot
be directly executed" % (e, mod_name))` when it is; other exceptions propagate. -/
def pkgHandler (error : List String) (modName : String) (e : PExc) : RM U Details :=
  if e.isA (error.headD "") then do
    let present ← modGet modName
    if present.isNone then raise e
    else raise (errOf error modName
      s!"{e.msg}; {pyRepr modName} is a package and cannot be directly executed")
  else raise e

/-- `:145-156`, a package: `__main__` names are refused, otherwise `recurse` (the call for
`mod_name + ".__main__"`) under `pkgHandler`. -/
def gmdPkg (error : List String) (modName : String) (recurse : RM U Details) : RM U Details :=
  if modName = "__main__" || endsWith modName ".__main__" then
    raise (errOf error modName "Cannot use package as __main__ module")
  else tryE recurse (pkgHandler error modName)

/-- `:157-168`: `spec.loader` (`None`: a namespace package), `loader.get_code(mod_name)` (its
`ImportError` becomes `error(format(e)) from e`), `None` code refused. -/
def gmdLoader (O : Ops U) (error : List String) (modName : String) (spec : Obj) :
    RM U Details := do
  let loader ← O.getAttr spec "loader"
  if loader = .none then
    raise (errOf error modName s!"{pyRepr modName} is a namespace package and cannot be executed")
  else do
    let code ← tryE (callM O loader "get_code" [.str modName]) (fun e =>
      if e.isA "ImportError" then raise { errOf error modName e.msg with cause := some e.cls }
      else raise e)
    if code = .none then raise (errOf error modName s!"No code object available for {modName}")
    else pure { name := modName, spec, code }

/-- `_get_module_details(mod_name, error)`, `Lib/runpy.py:104-168`, with the recursive call of
`:150` given as `recurse`: relative names refused (`:107-108`), the parent block, `find_spec`
(`:131-142`), `None` (`:143-144`), then a package or a loader. -/
def gmdCore (O : Ops U) (error : List String) (modName : String) (recurse : RM U Details) :
    RM U Details :=
  if startsWith modName "." then raise (errOf error modName "Relative module names not supported")
  else do
    gmdParent O modName
    let spec ← tryE (O.findSpec modName) (findSpecHandler error modName)
    if spec = .none then raise (errOf error modName s!"No module named {modName}")
    else do
      let ssl ← O.getAttr spec "submodule_search_locations"
      if ssl ≠ .none then gmdPkg error modName recurse
      else gmdLoader O error modName spec

/-- `_get_module_details(mod_name, error)`: the recursion is one level deep, because
`mod_name + ".__main__"` ends with `.__main__` and is refused as a package before it could
recurse again (`gmdCore_main_indep`); `<scope>` marks that unreachable call. -/
def gmd (O : Ops U) (error : List String) (modName : String) : RM U Details :=
  gmdCore O error modName
    (gmdCore O error (modName ++ ".__main__") (raise (scopeE "unreachable")))

/-! ### `_get_main_module_details`, `_run_module_as_main`, `run_module` -/

/-- `s` contains `t`. -/
def containsStr (s t : String) : Bool :=
  (List.range (s.length + 1)).any (fun i => startsWith (String.ofList (s.toList.drop i)) t)

/-- The `except ImportError as exc` clause of `Lib/runpy.py:242-250`. -/
def mainHandler (error : List String) (e : PExc) : RM U Details :=
  if e.isA "ImportError" then
    if containsStr e.msg "__main__" then do
      let p ← path0
      raise { errOf error "__main__" s!"can't find '__main__' module in {p.repr}" with
        cause := some e.cls }
    else raise e
  else raise e

/-- `_get_main_module_details(error)`, `Lib/runpy.py:234-252`: `sys.modules['__main__']` is
saved and deleted; `_get_module_details('__main__')` (with `ImportError`); an `ImportError`
whose text contains `__main__` becomes `error("can't find '__main__' module in " +
repr(sys.path[0]))`, others propagate; `finally` puts the saved module back. -/
def getMainModuleDetails (O : Ops U) (error : List String) : RM U Details := do
  let saved ← modItem "__main__"
  modDel "__main__"
  finallyE (tryE (gmd O importErrorMro "__main__") (mainHandler error)) (modSet "__main__" saved)

/-- `_run_module_as_main(mod_name, alter_argv)`, `Lib/runpy.py:177-202`. -/
def runModuleAsMain (O : Ops U) (modName : String) (alterArgv : Bool) : RM U Nat := do
  let d ← tryE (if alterArgv || modName != "__main__" then gmd O runpyErrorMro modName
      else getMainModuleDetails O runpyErrorMro)
    (fun e => if e.isA "_Error" then raise (mkE "SystemExit" s!"{O.executable}: {e.msg}")
      else raise e)
  let m ← modItem "__main__"
  let g ← dictOfM O m
  if alterArgv then do
    let o ← O.getAttr d.spec "origin"
    setArgv0 o
  else pure ()
  runCode O d.code g none (.str "__main__") d.spec .none .none

/-- `run_module(mod_name, init_globals, run_name, alter_sys)`, `Lib/runpy.py:204-232`. -/
def runModule (O : Ops U) (modName : String) (init : Option (List (String × Obj)))
    (runName : Obj) (alterSys : Bool) : RM U Nat := do
  let d ← gmd O importErrorMro modName
  let rn := if runName = .none then Obj.str d.name else runName
  if alterSys then runModuleCode O d.code init rn d.spec .none .none
  else do
    let g ← newDict []
    runCode O d.code g init rn d.spec .none .none

/-! ### `_get_code_from_file` and `run_path` -/

/-- `_get_code_from_file(fname, module)`, `Lib/runpy.py:255-265`: `read_code` of the opened
`abspath`; `None` → the file is opened again and its bytes compiled with `fname` and
`module=module`. Each `with` closes its file, also when the body raised. -/
def getCodeFromFile (O : Ops U) (fname module : String) : RM U Obj := do
  let cp ← O.abspath fname
  let f ← O.openCode cp
  let code ← finallyE (readCode O f) (O.close f)
  if code = .none then do
    let f ← O.openCode cp
    finallyE (do let src ← O.read f none; O.compile src fname module) (O.close f)
  else pure code

/-- `run_path(path_name, init_globals, run_name)`, `Lib/runpy.py:267-315`. -/
def runPath (O : Ops U) (fuel : Nat) (pathName : Obj) (init : Option (List (String × Obj)))
    (runName : Option String) : RM U Nat := do
  let rn := runName.getD "<run_path>"
  let pkg := rpartition0 rn
  let imp ← getImporter O fuel pathName
  let pn ← O.fsdecode pathName
  if imp = .none then do
    let code ← getCodeFromFile O pn rn
    runModuleCode O code init (.str rn) .none (.str pkg) (.str pn)
  else do
    modS (fun s => { s with path := .str pn :: s.path })
    finallyE (do
        let d ← getMainModuleDetails O importErrorMro
        withTempArgv (.str rn) (.str pn) (fun t => do
          let g ← dictOfM O t.module
          let g ← runCode O d.code g init (.str rn) d.spec (.str pkg) .none
          dictCopy g))
      (tryE (pathRemove (.str pn)) (fun e => if e.isA "ValueError" then pure () else raise e))

end PyLean.ImportSys.Run
