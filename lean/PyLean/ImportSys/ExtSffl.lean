import PyLean.CoreLibs.Operator.NameCut
import PyLean.ImportSys.ExtFinder

/-!
`spec_from_file_location(name, location=None, *, loader=None,
submodule_search_locations=_POPULATE)` (`Lib/importlib/_bootstrap_external.py:546-615`) and
`FileFinder._get_spec(loader_class, fullname, path, smsl, target)` (`:1351-1354`), CPython
3.15.2, POSIX.

Scope:
* `location` is `None` or a path argument (`CachePath.PathArg`: `str`, `bytes`, an object without
  `__fspath__`, or an `os.PathLike` whose `__fspath__` returns or raises); `loader` is `None` or a
  user object (by identity, `Nat`); `submodule_search_locations` is `_POPULATE`, `None` or a
  list of `str` (as the docstring asks). The list is a value: that `.append` mutates the
  caller's list object is not represented.
* `hasattr(loader, ...)` and the calls `loader.get_filename(name)`, `loader.is_package(name)`,
  `bool()` of its result and `loader_class(name, location)` are fallible callbacks; a
  `get_filename` that returns, returns a `str` (scope limit). `_get_supported_file_loaders()` is
  its list (loader classes by identity). `_os.getcwd` comes from `fs`.
* The result is `None` or the spec's fields `name`, `loader`, `origin`,
  `submodule_search_locations`; `_set_fileattr` is `True` on every returned spec (`:582`).
-/

namespace PyLean.ImportSys.Ext

open PyLean.ImportSys PyLean.ImportSys.CachePath

/-- The `submodule_search_locations` argument. -/
inductive SmslArg where
  | populate
  | given (v : Option (List UStr))

/-- The callbacks `spec_from_file_location` runs. -/
structure SfflEnv where
  fs : FS
  hasGetFilename : Nat → PyE Bool
  /-- `loader.get_filename(name)`: the loader, then the argument. -/
  getFilename : Nat → String → PyE UStr
  /-- `_get_supported_file_loaders()`. -/
  loaders : List (Nat × List UStr)
  /-- `loader_class(name, location)`: the class, then both arguments. -/
  mkLoader : Nat → String → UStr → PyE Nat
  hasIsPackage : Nat → PyE Bool
  /-- `loader.is_package(name)`, then `bool()` of what it returned: the loader, then the
  argument. -/
  isPackage : Nat → String → PyE (PyE Bool)

structure SfflSpec where
  name : String
  loader : Option Nat
  origin : UStr
  smsl : Option (List UStr)
  deriving Repr, DecidableEq

/-- `isinstance(e, ImportError)` for the built-in subclasses. -/
def isImpErr (e : Exc) : Bool :=
  e.cls == "ImportError" || e.cls == "ModuleNotFoundError" || e.cls == "ZipImportError"

def startswithTypeErr : Exc :=
  .typeError "startswith first arg must be bytes or a tuple of bytes, not str"

/-- `_os.fspath(location)` for a `str` result; a `bytes` result fails in `_path_abspath`'s
`bytes.startswith('/')` (`:187`) with `TypeError`, outside the `except OSError`. -/
def fspathStr : PathArg → PyE UStr
  | .str s => pure s
  | .bytes => throw startswithTypeErr
  | .other tp => throw (.typeError s!"expected str, bytes or os.PathLike object, not {NameCut.cut200 (NameCut.short tp)}")
  | .pathlike tp r => do
    match ← r with
    | .str s => pure s
    | .bytes => throw startswithTypeErr
    | .other rtp => throw (.typeError s!"expected {NameCut.cut200 (NameCut.short tp)}.__fspath__() to return str or bytes, not {NameCut.cut200 (NameCut.short rtp)}")

/-- The location, `:559-575`: with none given, `'<unknown>'` or `loader.get_filename(name)`
when the loader has it (its `ImportError` ignored); else `_os.fspath(location)` made absolute
(an `OSError` of `_path_abspath`, from `getcwd`, keeps it relative). -/
def sfflLoc (E : SfflEnv) (name : String) (loc : Option PathArg) (loader : Option Nat) :
    PyE UStr :=
  match loc with
  | none =>
    match loader with
    | none => pure (u "<unknown>")
    | some l => do
      if ← E.hasGetFilename l then
        match E.getFilename l name with
        | .ok s => pure s
        | .error e => if isImpErr e then pure (u "<unknown>") else throw e
      else pure (u "<unknown>")
  | some p => do
    let s ← fspathStr p
    match pathAbspathFs E.fs s with
    | .ok a => pure a
    | .error e => if isOSError e then pure s else throw e

/-- The loader search, `:585-592`: the first loader class one of whose suffixes ends the
location. -/
def sfflFind (location : UStr) : List (Nat × List UStr) → Option Nat
  | [] => none
  | (cls, sfx) :: rest =>
    if sfx.any (fun s => s.isSuffixOf location) then some cls else sfflFind location rest

/-- `:580-615` once the location is known. -/
def sfflRest (E : SfflEnv) (name : String) (location : UStr) (loader : Option Nat)
    (smsl : SmslArg) : PyE (Option SfflSpec) := do
  let spec0 : SfflSpec := { name, loader, origin := location, smsl := none }
  let (spec, ldr) ← match loader with
    | some l => pure (spec0, l)
    | none =>
      match sfflFind location E.loaders with
      | none => return none
      | some cls => do
        let l ← E.mkLoader cls name location
        pure ({ spec0 with loader := some l }, l)
  let spec ← match smsl with
    | .populate => do
      if ← E.hasIsPackage ldr then
        match E.isPackage ldr name with
        | .error e => if isImpErr e then pure spec else throw e
        | .ok b => if ← b then pure { spec with smsl := some [] } else pure spec
      else pure spec
    | .given v => pure { spec with smsl := v }
  if spec.smsl = some [] ∧ location ≠ [] then
    return some { spec with smsl := some [(pathSplit location).1] }
  return some spec

/-- `spec_from_file_location(name, location, loader=loader, submodule_search_locations=smsl)`,
`:546-615`. -/
def sffl (E : SfflEnv) (name : String) (loc : Option PathArg) (loader : Option Nat)
    (smsl : SmslArg) : PyE (Option SfflSpec) := do
  let location ← sfflLoc E name loc loader
  sfflRest E name location loader smsl

/-- `FileFinder._get_spec(loader_class, fullname, path, smsl, target)`, `:1351-1354`:
`loader_class(fullname, path)`, then `spec_from_file_location(fullname, path, loader=loader,
submodule_search_locations=smsl)`. -/
def ffGetSpecImpl (E : SfflEnv) (cls : Nat) (fullname : String) (path : UStr)
    (smsl : Option (List UStr)) : PyE (Option SfflSpec) := do
  let l ← E.mkLoader cls fullname path
  sffl E fullname (some (.str path)) (some l) (.given smsl)

end PyLean.ImportSys.Ext
