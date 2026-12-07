import PyLean.ImportSys.Bootstrap

/-!
`Python/import.c`, CPython 3.15.2: the C import front end (`builtins.__import__`,
`PyImport_ImportModuleLevelObject`, `resolve_name`, `_PyImport_GetAbsName`), the `sys.modules`
lookups (`import_get_module`, `import_ensure_initialized`, `PyImport_GetModule`). The slow path
calls importlib's `_find_and_load` (`findAndLoad`) and `_handle_fromlist`, passing `import_`
(`IMPORT_FUNC`, which is `builtins.__import__`; `cKnot` ties it).
-/

namespace PyLean.ImportSys

/-- `import_get_module`, `Python/import.c:257-269`: `PyMapping_GetOptionalItem` on the modules
dict. `none` is C `NULL` without an error (a missing key), `some none` the `None` entry. -/
def importGetModule (name : String) : M (Option (Option Nat)) := do
  pure ((← getH).get? name)

/-- `import_ensure_initialized`, `Python/import.c:313-358`, for a module object: whether
`__spec__._initializing` is true (`_PyModuleSpec_IsInitializing`, `Objects/moduleobject.c:
1178-1190`). When it is, `_lock_unlock_module(name)` waits for the module, which in one thread
returns at once. -/
def importEnsureInitialized (m : Nat) : M Bool := do
  let h ← getH
  let rc := match (h.mod m).spec with
    | .spec s => (h.spec s).initializing
    | _ => false
  -- `_lock_unlock_module(name)` when rc > 0 (:336-342): no effect in one thread
  pure rc

/-- `PyImport_GetModule`, `Python/import.c:363-397`: `none` is `NULL` (not found, or the module
was removed or replaced while waiting for it). -/
def pyImportGetModule (name : String) : M (Option (Option Nat)) := do
  let mod ← importGetModule name
  match mod with
  | some (some m) =>
    discard (importEnsureInitialized m)
    let modCheck ← importGetModule name
    if modCheck != mod then pure none else pure mod
  | _ => pure mod

/-- The `for (level_up = 1; level_up < level; level_up += 1)` loop of `resolve_name`: each step
finds the last `.` before `last_dot`, `Python/import.c:3877-3888`. -/
def levelUp (pkg : List Char) : Nat → Nat → M Nat
  | lastDot, 0 => pure lastDot
  | lastDot, k + 1 =>
    match rfindChar '.' (pkg.take lastDot) with
    | none => raise (.importError "attempted relative import beyond top-level package")
    | some d => levelUp pkg d k

/-- `resolve_name` from the package string on, `Python/import.c:3872-3898`. -/
def resolveTail (name package : String) (level : Int) : M String := do
  let lastDot := package.length
  if lastDot == 0 then
    raise (.importError "attempted relative import with no known parent package")
  let lastDot ← levelUp package.toList lastDot ((level - 1).toNat)
  let base := String.ofList (package.toList.take lastDot)
  pure (if name.isEmpty then base else base ++ "." ++ name)

/-- `resolve_name` up to the package string, `Python/import.c:3770-3870`. -/
def resolvePackageC (globals : Globals) : M String := do
  let d ← match globals with
    | .absent => raise (.keyError (reprStr "'__name__' not in globals"))
    | .dict d => pure d
    | _ => raise (.typeError "globals must be a dict or a frozendict")
  -- `__package__`, with None read as NULL (:3779-3785)
  let package := match d.lookup "__package__" with
    | some .none => none
    | p => p
  let spec := d.lookup "__spec__"
  let specSet := match spec with | some .none | none => false | _ => true
  let package ← match package with
    | some p => do
      match p with
      | .str _ =>
        if specSet then
          let parent ← getParent (spec.getD .none)
          if !p.pyEq parent then warn "DeprecationWarning" "__package__ != __spec__.parent"
      | _ => raise (.typeError "package must be a string")
      match p with
      | .str s => pure s
      | _ => raise .unreachable
    | none =>
      if specSet then do
        let parent ← getParent (spec.getD .none)
        match parent with
        | .str s => pure s
        | _ => raise (.typeError "__spec__.parent must be a string")
      else do
        warn "ImportWarning"
          "can't resolve package from __spec__ or __package__, falling back on __name__ and __path__"
        let pkg ← match d.lookup "__name__" with
          | some (.str s) => pure s
          | some _ => raise (.typeError "__name__ must be a string")
          | none => raise (.keyError (reprStr "'__name__' not in globals"))
        if (d.lookup "__path__").isNone then
          match rfindChar '.' pkg.toList with
          | none => raise (.importError "attempted relative import with no known parent package")
          | some dot => pure (String.ofList (pkg.toList.take dot))
        else pure pkg
  pure package

/-- `resolve_name`, `Python/import.c:3761-3910`: the absolute name of a relative import. -/
def resolveNameC (name : String) (globals : Globals) (level : Int) : M String := do
  let package ← resolvePackageC globals
  resolveTail name package level


/-- `_PyImport_GetAbsName`, `Python/import.c:3981-3992`. -/
def getAbsName (name : String) (globals : Globals) (level : Int) : M String := do
  if level > 0 then resolveNameC name globals level
  else if name.isEmpty then raise (.valueError "Empty module name")
  else pure name

/-- `import_find_and_load`, `Python/import.c:3974-3978` (and `import_find_and_load_with_name`,
`:3913-3971`, without `-X importtime` or DTrace): importlib's `_find_and_load(abs_name,
IMPORT_FUNC)`. -/
def importFindAndLoad (env : Env) (imp : ImportFn) (absName : String) : M (Option Nat) :=
  findAndLoad env imp retryFuel absName

/-- `PyImport_ImportModuleLevelObject`, the module for `abs_name`, `Python/import.c:4030-4073`:
the `sys.modules` fast path, else `import_find_and_load`. -/
def importCGetOrLoad (env : Env) (imp : ImportFn) (absName : String) : M (Option Nat) := do
  let mod ← importGetModule absName
  match mod with
  | some (some m) => do
    let _initializing ← importEnsureInitialized m
    -- the module may have been removed meanwhile (:4040-4056)
    let modCheck ← importGetModule absName
    if modCheck != mod then importFindAndLoad env imp absName
    -- lazy submodules: none pending (scope) (:4058-4064)
    else pure (some m)
  | _ => importFindAndLoad env imp absName

/-- `PyImport_ImportModuleLevelObject`, what to return, `Python/import.c:4075-4146`. `front` is the
recursive call `PyImport_ImportModuleLevelObject(front, NULL, NULL, NULL, 0)` of :4103. -/
def importCTail (imp : ImportFn) (front : String → M (Option Nat)) (nm : String)
    (fromlist : Option (List Val)) (level : Int) (absName : String) (mod : Option Nat) :
    M (Option Nat) := do
  -- `has_from`: `fromlist` is not NULL, not None, and true (non-empty) (:4075-4080)
  match fromlist with
  | some (x :: xs) =>
    let h ← getH
    let hasPath := match mod with
      | some m => (h.mod m).path
      | none => false
    if hasPath then
      match mod with
      | some m => some <$> handleFromlist imp m (x :: xs)
      | none => raise .unreachable
    else pure mod
  | _ =>
    if level == 0 || nm.length > 0 then
      match findChar '.' nm.toList with
      | none => pure mod
      | some dot =>
        if level == 0 then
          front (String.ofList (nm.toList.take dot))
        else
          let cutOff := nm.length - dot
          let toReturn := String.ofList (absName.toList.take (absName.length - cutOff))
          match ← importGetModule toReturn with
          | some v => pure v
          | none =>
            raise (.keyError (reprStr s!"{reprStr toReturn} not in sys.modules as expected"))
    else pure mod

/-- `PyImport_ImportModuleLevelObject`, `Python/import.c:3996-4155`, for a C int `level`.
`fromlist = none` is `NULL` or `None`. The recursive call for the first component (:4103) uses
`fuel`. -/
def importC (env : Env) (imp : ImportFn) : Nat → Val → Globals → Option (List Val) → Int →
    M (Option Nat)
  | 0, _, _, _, _ => raise .fuel
  | fuel + 1, name, globals, fromlist, level => do
    let .str nm := name | raise (.typeError "module name must be a string")
    if level < 0 then raise (.valueError "level must be >= 0")
    let absName ← getAbsName nm globals level
    let mod ← importCGetOrLoad env imp absName
    importCTail imp (fun s => importC env imp fuel (.str s) .absent none 0) nm fromlist level
      absName mod

/-- `INT_MIN`, `INT_MAX`. -/
def intMin : Int := -2147483648
def intMax : Int := 2147483647

/-- `builtins.__import__`, `Python/bltinmodule.c:282-288` with its clinic wrapper
(`Python/clinic/bltinmodule.c.h:106-109`): `level` through `PyLong_AsInt`. -/
def builtinImport (env : Env) (imp : ImportFn) (fuel : Nat) (name : Val) (globals : Globals)
    (fromlist : Option (List Val)) (level : Int) : M (Option Nat) :=
  if level < intMin || level > intMax then
    raise { cls := "OverflowError", msg := "Python int too large to convert to C int" }
  else importC env imp fuel name globals fromlist level

/-- `builtins.__import__(name)` as `IMPORT_FUNC`: the callback C passes to importlib. -/
def cKnot (env : Env) : Nat → ImportFn
  | 0 => fun _ => raise .fuel
  | n + 1 => fun s => importC env (cKnot env n) (n + 1) (.str s) .absent none 0

/-- `builtins.__import__` with the interpreter's own callback. -/
def builtinsImport (env : Env) (fuel : Nat) (name : Val) (globals : Globals)
    (fromlist : Option (List Val)) (level : Int) : M (Option Nat) :=
  builtinImport env (cKnot env fuel) fuel name globals fromlist level

end PyLean.ImportSys
