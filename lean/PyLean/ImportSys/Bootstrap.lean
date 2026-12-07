import PyLean.ImportSys.Base

/-!
`Lib/importlib/_bootstrap.py`, CPython 3.15.2: name resolution, `_find_spec`, `_load_unlocked`,
`_find_and_load`, `_gcd_import`, `_handle_fromlist` and `__import__`. Every function takes the
import callback `imp` (`import_`) as a parameter; `pyKnot` ties it to `_gcd_import` itself.
-/

namespace PyLean.ImportSys

/-- `ModuleNotFoundError` message prefix, `_ERR_MSG_PREFIX`, `_bootstrap.py:1202`. -/
def errMsgPrefix : String := "No module named "

/-- `_resolve_name`, `_bootstrap.py:1131-1137`. `package.rsplit('.', level - 1)` converts its
count to `Py_ssize_t` (`OverflowError` past `sys.maxsize`). -/
def resolveName (name package : String) (level : Int) : M String := do
  if level - 1 > ssizeMax then
    raise { cls := "OverflowError", msg := "Python int too large to convert to C ssize_t" }
  let bits := rsplitChar '.' package.toList (level - 1).toNat
  if (bits.length : Int) < level then
    raise (.importError "attempted relative import beyond top-level package")
  let base := String.ofList (bits.headD [])
  pure (if name.isEmpty then base else base ++ "." ++ name)

/-- `_sanity_check`, `_bootstrap.py:1187-1200`. -/
def sanityCheck (name package : Val) (level : Int) : M Unit := do
  match name with
  | .str _ => pure ()
  | _ => raise (.typeError s!"module name must be str, not {name.typeRepr}")
  if level < 0 then raise (.valueError "level must be >= 0")
  if level > 0 then
    match package with
    | .str p =>
      if p.isEmpty then
        raise (.importError "attempted relative import with no known parent package")
    | _ => raise (.typeError "__package__ not set to a string")
  if name == .str "" && level == 0 then raise (.valueError "Empty module name")

/-- `_is_initializing`, `_bootstrap.py:1274-1275`, of a `sys.modules` value (`none` is `None`):
`getattr(getattr(module, '__spec__', None), '_initializing', False)`. -/
def isInitializing (h : Heap) : Option Nat → Bool
  | none => false
  | some m =>
    match (h.mod m).spec with
    | .spec s => (h.spec s).initializing
    | _ => false

/-- `_find_spec`'s loop over the copy of `sys.meta_path`, `_bootstrap.py:1157-1184`. -/
def findSpecLoop (env : Env) (name : String) (path : Option Nat) (isReload : Bool) :
    List Nat → M (Option Nat)
  | [] => pure none
  | finder :: rest => do
    -- `finder.find_spec`: a finder without the attribute is skipped (:1160-1163)
    if !env.hasFindSpec finder then findSpecLoop env name path isReload rest else
    let spec ← env.findSpec finder name path
    match spec with
    | none => findSpecLoop env name path isReload rest
    | some s =>
      let h ← getH
      -- the parent import may have imported this module already (:1167-1180)
      if !isReload && h.contains name then
        match h.get? name with
        | some (some m) =>
          match (h.mod m).spec with
          | .absent => pure (some s)
          | .none => pure (some s)
          | .spec s' => pure (some s')
        -- `None.__spec__` raises AttributeError: the found spec is used
        | _ => pure (some s)
      else pure (some s)

/-- `_find_spec`, `_bootstrap.py:1140-1184`. -/
def findSpec (env : Env) (name : String) (path : Option Nat) : M (Option Nat) := do
  match env.metaPath with
  | none => raise (.importError "sys.meta_path is None, Python is likely shutting down")
  | some mp =>
    if mp.isEmpty then warn "ImportWarning" "sys.meta_path is empty"
    let isReload := (← getH).contains name
    findSpecLoop env name path isReload mp

/-- `_init_module_attrs(spec, module)` with `override=False`, `_bootstrap.py:713-776`. Setting an
attribute on a module object never raises, so the `except AttributeError: pass` arms are not
reached (scope: `create_module` returns module objects). -/
def initModuleAttrs (s m : Nat) : M Unit := do
  -- __name__ (:716-720)
  if ((← getH).mod m).name == .none then
    let n := ((← getH).spec s).name
    updMod m fun o => { o with name := .str n }
  -- __loader__ (:722-748)
  if !((← getH).mod m).loaderSet then
    let sp := (← getH).spec s
    let loader ←
      if sp.loader == LoaderRef.none then
        if sp.isPkg then do
          -- `NamespaceLoader`, `spec.loader = loader`, `module.__file__ = None` (:726-742)
          updSpec s fun o => { o with loader := .ns }
          updMod m fun o => { o with file := some .none }
          pure LoaderRef.ns
        else pure LoaderRef.none
      else pure sp.loader
    updMod m fun o => { o with loaderSet := loader != LoaderRef.none }
  -- __package__ (:750-754)
  if ((← getH).mod m).package == .none then
    let p := ((← getH).spec s).parent
    updMod m fun o => { o with package := .str p }
  -- __spec__ (:755-759)
  updMod m fun o => { o with spec := .spec s }
  -- __path__ (:761-767)
  if !((← getH).mod m).path then
    if ((← getH).spec s).isPkg then updMod m fun o => { o with path := true }
  -- __file__ (:768-774): `getattr(module, '__file__', None) is None`
  let sp := (← getH).spec s
  if sp.hasLocation then
    let f := ((← getH).mod m).file
    if f == none || f == some .none then
      updMod m fun o => { o with file := some (match sp.origin with
        | some o => .str o | none => .none) }

/-- `module_from_spec`, `_bootstrap.py:779-793`. `NamespaceLoader.create_module` returns `None`
(`Lib/importlib/_bootstrap_external.py:1163-1164`); `hasattr(None, ...)` is false. -/
def moduleFromSpec (env : Env) (s : Nat) : M Nat := do
  let sp := (← getH).spec s
  let module ← match sp.loader with
    | .user l =>
      if env.hasCreate l then env.create l s
      else if env.hasExec l then
        raise (.importError "loaders that define exec_module() must also define create_module()")
      else pure none
    | .ns => pure none
    | .none => pure none
  -- `_new_module(spec.name)`, `spec.name` read after `create_module` (:791-792)
  let m ← match module with
    | some m => pure m
    | none => do newModule (.str ((← getH).spec s).name)
  initModuleAttrs s m
  pure m

/-- `spec.loader.exec_module(module)` for the loader the spec holds now. -/
def execModule (env : Env) (loader : LoaderRef) (m : Nat) : M Unit :=
  match loader with
  | .user l =>
    if env.hasExec l then env.exec l m
    else raise (.attrError s!"'{env.loaderType l}' object has no attribute 'exec_module'")
  -- `NamespaceLoader.exec_module`: `pass` (`_bootstrap_external.py:1166-1167`)
  | _ => pure ()

/-- `spec.name`, read afresh each time as the source does. -/
def specName (s : Nat) : M String := do pure ((← getH).spec s).name

/-- The inner `try` of `_load_unlocked`, `_bootstrap.py:851-856`. -/
def loadExec (env : Env) (s module : Nat) : M Unit := do
  let sp := (← getH).spec s
  if sp.loader == .none then
    if !sp.isPkg then raise (.importError "missing loader" (some sp.name))
    -- a namespace package: nothing to execute (:855)
  else execModule env sp.loader module

/-- The `try` body of `_load_unlocked`, `_bootstrap.py:850-870`. -/
def loadBody (env : Env) (s module : Nat) : M (Option Nat) := do
  let name ← specName s
  modifyH fun h => { h with modules := setEntry name (some module) h.modules }
  catchM (loadExec env s module)
    (fun e => do
      -- `del sys.modules[spec.name]`, a KeyError ignored (:858-863)
      let name ← specName s
      modifyH fun h => { h with modules := delEntry name h.modules }
      raise e)
  -- move the module to the end of sys.modules (:867-868)
  let name ← specName s
  let v ← sysModulesItem name
  let name ← specName s
  modifyH fun h => { h with modules := setEntry name v (delEntry name h.modules) }
  pure v

/-- `_load_unlocked`, `_bootstrap.py:841-874`. `_verbose_message` prints nothing without `-v`
(scope). -/
def loadUnlocked (env : Env) (s : Nat) : M (Option Nat) := do
  let module ← moduleFromSpec env s
  -- `spec._initializing = True` before `sys.modules[spec.name] = module` (:844-848)
  updSpec s fun o => { o with initializing := true }
  finallyM (loadBody env s module) (updSpec s fun o => { o with initializing := false })

/-- `parent_spec._uninitialized_submodules.pop()` (`IndexError` on an empty list). -/
def popUninit (s : Nat) : M Unit := do
  match ((← getH).spec s).uninit.reverse with
  | [] => raise { cls := "IndexError", msg := "pop from empty list" }
  | _ :: rest => updSpec s fun o => { o with uninit := rest.reverse }

/-- How the parent part of `_find_and_load_unlocked` ends: an early `return` (of a module found
in `sys.modules`, or of `None` for a lazy submodule), or on to `_find_spec` with `path`,
`parent_spec` (a spec id, or `None`) and `child`. -/
inductive Pre where
  | done (v : Option Nat)
  | go (path : Option Nat) (parentSpec : Option Nat) (child : String)

/-- `_find_and_load_unlocked`, parent part, `_bootstrap.py:1209-1237` (`parent` not empty). -/
def unlockedParent (imp : ImportFn) (name parent : String) (lazy : Bool) : M Pre := do
  if !(← getH).contains parent then discard (imp parent)
  -- "Crazy side-effects!" (:1219-1221)
  match (← getH).get? name with
  | some (some m) => pure (.done (some m))
  | _ => do
  let parentModule ← sysModulesItem parent
  -- `path = parent_module.__path__`; `None` has no `__path__` either (:1223-1229)
  let h ← getH
  let pm := match parentModule with
    | some pm => if (h.mod pm).path then some pm else none
    | none => none
  match pm with
  | none =>
    if lazy then pure (.done none) else
    raise (.notFound s!"{errMsgPrefix}{reprStr name}; {reprStr parent} is not a package" name)
  | some pm => do
  let parentSpec ← match ((← getH).mod pm).spec with
    | .absent => raise (.attrError "~module has no attribute '__spec__'")
    | .none => pure none
    | .spec s => pure (some s)
  -- `getattr(parent_spec, '_initializing', False)` (:1231-1232)
  let h ← getH
  let init := match parentSpec with
    | some s => (h.spec s).initializing
    | none => false
  if init then discard (imp parent)
  -- "Crazy side-effects (again)!" (:1234-1236)
  match (← getH).get? name with
  | some (some m) => pure (.done (some m))
  | _ => pure (.go (some pm) parentSpec (rpartition2 name))

/-- `setattr(module, x, v)` for a module or `None` value `v`. -/
def ModObj.setBound (x : String) (v : Option Nat) (o : ModObj) : ModObj :=
  { o with attrs := if o.attrs.contains x then o.attrs else o.attrs ++ [x],
           bound := (x, v) :: o.bound.filter (·.1 != x) }

/-- `_imp._set_lazy_attributes(module, name)`, `Python/import.c:5592-5604`:
`_PyImport_DiscardLazyModule` (`:290-296`: `LAZY_MODULES` is not `NULL` between
`_PyImport_InitLazyModules`, `:272-280`, and finalization, `:283-287`, and `PySet_Discard` of a
str does not fail), then
`_PyImport_ClearLazySubmodule(name, 0)`, which returns 0 at `:4307-4310` with no lazy submodule
pending (scope). -/
def setLazyAttributes (name : String) : M Unit :=
  modifyH fun h => { h with lazy := h.lazy.filter (· != name) }

/-- The end of `_find_and_load_unlocked`, `_bootstrap.py:1253-1267`. -/
def unlockedTail (name parent child : String) (module : Option Nat) : M (Option Nat) := do
  if !parent.isEmpty then
    -- `setattr(parent_module, child, module)`; `None` refuses it (:1253-1260)
    let parentModule ← sysModulesItem parent
    match parentModule with
    | some pm => updMod pm (ModObj.setBound child module)
    | none =>
      warn "ImportWarning"
        s!"Cannot set an attribute on {reprStr parent} for child module {reprStr child}"
  -- `_imp._set_lazy_attributes(module, name)` (:1262-1266)
  catchM (setLazyAttributes name) fun e =>
    warn "ImportWarning" s!"~Cannot set lazy attributes on {reprStr name}: {e.cls}"
  pure module

/-- `_find_and_load_unlocked` from `_find_spec` on, `_bootstrap.py:1238-1267`. -/
def unlockedLoad (env : Env) (name parent : String) (lazy : Bool) (path parentSpec : Option Nat)
    (child : String) : M (Option Nat) := do
  let spec ← findSpec env name path
  match spec with
  | none =>
    if lazy then pure none else
    raise (.notFound s!"{errMsgPrefix}{reprStr name}" name)
  | some s => do
  -- `if parent_spec:` a ModuleSpec is true, None false (:1244-1252)
  match parentSpec with
  | some ps => updSpec ps fun o => { o with uninit := o.uninit ++ [child] }
  | none => pure ()
  let module ← finallyM (loadUnlocked env s)
    (match parentSpec with | some ps => popUninit ps | none => pure ())
  unlockedTail name parent child module

/-- `_find_and_load_unlocked(name, import_, lazy_submodule=lazy)`, `_bootstrap.py:1205-1267`.
`none` is `None`. -/
def findAndLoadUnlocked (env : Env) (imp : ImportFn) (name : String) (lazy : Bool := false) :
    M (Option Nat) := do
  let parent := rpartition0 name
  let pre ← if parent.isEmpty then pure (Pre.go none none "") else unlockedParent imp name parent lazy
  match pre with
  | .done v => pure v
  | .go path parentSpec child => unlockedLoad env name parent lazy path parentSpec child

/-- `_resolve_parents`, `_bootstrap.py:1283-1299`. The loop of :1289-1292 only waits for
initializing ancestors (`_lock_unlock_module`), which has no effect in one thread. -/
def resolveParents (imp : ImportFn) (name : String) : M Unit := do
  let parent := rpartition0 name
  if !parent.isEmpty then
    let h ← getH
    let module := h.get? parent
    if module.isNone || isInitializing h module.join then
      discard (imp parent)

/-- The end of `_find_and_load`, `_bootstrap.py:1366-1370`. -/
def findAndLoadFinish (name : String) : Option (Option Nat) → M (Option Nat)
  | some none => raise (.notFound s!"import of {name} halted; None in sys.modules" name)
  | some (some m) => pure (some m)
  -- `_NEEDS_LOADING` never gets here
  | none => raise .unreachable

/-- `_find_and_load(name, import_, lazy_submodule=lazy)`, `_bootstrap.py:1302-1370`. One
thread: `lock.acquire()` takes a lock that is free or already ours, never raising
`_DeadlockError`, and `sys.audit` has no hook (scope). The retry of :1363-1364 recurses; `fuel`
bounds it. -/
def findAndLoadL (env : Env) (imp : ImportFn) (lazy : Bool) : Nat → String → M (Option Nat)
  | 0, _ => raise .fuel
  | fuel + 1, name => do
    let h ← getH
    let module := h.get? name
    if module.isNone || isInitializing h module.join then
      -- wait for the thread executing the module, then look again under its lock (:1309-1327)
      let module ← if module.isSome then do pure ((← getH).get? name) else pure module
      if module.isNone then
        resolveParents imp name
        -- the lock is acquired (:1339-1356)
        let module := (← getH).get? name
        if module.isNone then findAndLoadUnlocked env imp name lazy
        else findAndLoadFinish name module
      else findAndLoadFinish name module
    else
      -- `sys.modules.get(name) is not module` (:1363-1364)
      if ((← getH).get? name).join != module.join then findAndLoadL env imp lazy fuel name
      else findAndLoadFinish name module

/-- `_find_and_load(name, import_)`. -/
def findAndLoad (env : Env) (imp : ImportFn) (fuel : Nat) (name : String) : M (Option Nat) :=
  findAndLoadL env imp false fuel name

/-- Fuel for the single retry of `_find_and_load`, which one thread never reaches. -/
def retryFuel : Nat := 2

/-- `_find_and_load_lazy_submodule(name, import_)`, `_bootstrap.py:1373-1374`. -/
def findAndLoadLazySubmodule (env : Env) (imp : ImportFn) (name : String) : M (Option Nat) :=
  findAndLoadL env imp true retryFuel name

/-- `_gcd_import(name, package, level)`, `_bootstrap.py:1377-1389`. -/
def gcdImport (env : Env) (imp : ImportFn) (name : Val) (package : Val := .none)
    (level : Int := 0) : M (Option Nat) := do
  sanityCheck name package level
  let .str nm := name | raise .unreachable
  let nm ← if level > 0 then
      match package with
      | .str p => resolveName nm p level
      | _ => raise .unreachable
    else pure nm
  findAndLoad env imp retryFuel nm

/-- The loop of `_handle_fromlist` over `fromlist`, `_bootstrap.py:1402-1425`; `star` is the
`'*'` branch. -/
def fromlistLoop (imp : ImportFn) (m : Nat) (recursive : Bool) (star : M Unit) :
    List Val → M Unit
  | [] => pure ()
  | x :: xs => do
    match x with
    | .str s =>
      if s == "*" then star
      else if !((← getH).mod m).has s then
        let fromName := ((← getH).mod m).name.fmt ++ "." ++ s
        catchM (discard (imp fromName)) fun e => do
          -- a ModuleNotFoundError for this very submodule is ignored unless sys.modules holds
          -- None for it (:1414-1424)
          if e.cls == "ModuleNotFoundError" && e.name == some fromName
              && (← getH).get? fromName != some none then pure ()
          else raise e
      fromlistLoop imp m recursive star xs
    | _ =>
      let modName := ((← getH).mod m).name
      if recursive then
        match modName with
        | .str n =>
          raise (.typeError s!"Item in {n}.__all__ must be str, not {x.typeName}")
        | v => raise (.typeError s!"unsupported operand type(s) for +: '{v.tpName}' and 'str'")
      else
        raise (.typeError s!"Item in ``from list'' must be str, not {x.typeName}")

/-- `_handle_fromlist(module, fromlist, import_, recursive=recursive)`,
`_bootstrap.py:1392-1426`. -/
def handleFromlist (imp : ImportFn) (m : Nat) (fromlist : List Val) (recursive : Bool := false) :
    M Nat := do
  if recursive then
    fromlistLoop imp m true (pure ()) fromlist
  else
    fromlistLoop imp m false (do
      match ((← getH).mod m).all with
      | some all => fromlistLoop imp m true (pure ()) all
      | none => pure ()) fromlist
  pure m

/-- `globals.get(key)` and `key in globals` on the globals of `_calc___package__`. -/
def dictGet (d : List (String × Val)) (k : String) : Val := (d.lookup k).getD .none

/-- `spec.parent`. -/
def getParent : Val → M Val
  | .ns p => pure p
  | v => raise (.attrError s!"'{v.tpName}' object has no attribute 'parent'")

/-- `_calc___package__(globals)`, `_bootstrap.py:1429-1453`; `globals` is a dict or another
object (`__import__` has replaced `None` by `{}`). -/
def calcPackage (globals : Globals) : M Val := do
  let d ← match globals with
    | .dict d => pure d
    | .other v => raise (.attrError s!"'{v.tpName}' object has no attribute 'get'")
    | _ => pure []
  let package := dictGet d "__package__"
  let spec := dictGet d "__spec__"
  if package != .none then
    if spec != .none then
      let parent ← getParent spec
      if !package.pyEq parent then
        let parent' ← getParent spec
        warn "DeprecationWarning"
          s!"__package__ != __spec__.parent ({package.repr} != {parent'.repr})"
    pure package
  else if spec != .none then
    getParent spec
  else
    warn "ImportWarning"
      "can't resolve package from __spec__ or __package__, falling back on __name__ and __path__"
    let package ← match d.lookup "__name__" with
      | some v => pure v
      | none => raise (.keyError "'__name__'")
    if (d.lookup "__path__").isNone then
      match package with
      | .str s => pure (.str (rpartition0 s))
      | v => raise (.attrError s!"'{v.tpName}' object has no attribute 'rpartition'")
    else pure package

/-- `module.__name__` of a `sys.modules` value. -/
def modNameAttr (v : Option Nat) : M Val := do
  match v with
  | some m => pure ((← getH).mod m).name
  | none => raise (.attrError "'NoneType' object has no attribute '__name__'")

/-- `s[:k]` for an int `k` (negative counts from the end). -/
def sliceTo (s : String) (k : Int) : String :=
  let n := s.length
  let stop := if k < 0 then (n + k).toNat else min k.toNat n
  String.ofList (s.toList.take stop)

/-- `importlib.__import__`, the import itself, `_bootstrap.py:1467-1472`. -/
def importPyModule (env : Env) (imp : ImportFn) (name : Val) (globals : Globals) (level : Int) :
    M (Option Nat) :=
  if level == 0 then gcdImport env imp name
  else do
    let globals' := match globals with | .absent | .none => .dict [] | g => g
    let package ← calcPackage globals'
    gcdImport env imp name package level

/-- `importlib.__import__`, what to return, `_bootstrap.py:1473-1490`. -/
def importPyTail (env : Env) (imp : ImportFn) (nm : String) (fromlist : Option (List Val))
    (level : Int) (module : Option Nat) : M (Option Nat) := do
  match fromlist with
  | none | some [] =>
    if level == 0 then gcdImport env imp (.str (partition0 nm))
    else if nm.isEmpty then pure module
    else
      let cutOff := nm.length - (partition0 nm).length
      let modName ← modNameAttr module
      match modName with
      | .str mn => sysModulesItem (sliceTo mn ((mn.length : Int) - cutOff))
      | v => raise (.typeError s!"object of type '{v.tpName}' has no len()")
  | some fl =>
    match module with
    | some m =>
      if ((← getH).mod m).path then
        some <$> handleFromlist imp m fl
      else pure module
    | none => pure module

/-- `importlib.__import__`, `_bootstrap.py:1456-1490`. -/
def importPy (env : Env) (imp : ImportFn) (name : Val) (globals : Globals := .absent)
    (fromlist : Option (List Val) := some []) (level : Int := 0) : M (Option Nat) := do
  let module ← importPyModule env imp name globals level
  let .str nm := name | raise .unreachable
  importPyTail env imp nm fromlist level module

/-- `_gcd_import` as its own `import_`: the callback importlib passes down. -/
def pyKnot (env : Env) : Nat → ImportFn
  | 0 => fun _ => raise .fuel
  | n + 1 => fun s => gcdImport env (pyKnot env n) (.str s)

/-- `importlib.__import__` with importlib's own callback. -/
def importlibImport (env : Env) (fuel : Nat) (name : Val) (globals : Globals)
    (fromlist : Option (List Val)) (level : Int) : M (Option Nat) :=
  importPy env (pyKnot env fuel) name globals fromlist level

end PyLean.ImportSys
