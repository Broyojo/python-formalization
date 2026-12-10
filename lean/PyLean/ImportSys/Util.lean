import PyLean.ImportSys.MLemmas

/-!
`importlib.util.resolve_name`, `find_spec` and `_find_spec_from_path`
(`Lib/importlib/util.py:23-111`), `importlib.import_module` (`Lib/importlib/__init__.py:71-88`)
and `importlib.machinery.__getattr__` (`Lib/importlib/machinery.py:35-51`), CPython 3.15.2, over
the heap model of `ImportSys/Base.lean` (its scope applies: one thread, finders and loaders are
the `Env` callbacks, a module's `__spec__` is absent, `None` or a `ModuleSpec`).

`name` and `package` are values of `Val` (a `str`, an `int`, `None`, a `SimpleNamespace`), so the
non-`str` paths (`name.startswith`, `package.rsplit` on an object without the method) are part of
the model; a `str` subclass overriding `startswith`, `rsplit` or `__eq__` is out of scope.
`_find_spec_from_path` takes a `str` name (scope: its finders receive the name unchanged).
-/

namespace PyLean.ImportSys

/-- `name.startswith('.')` of a `str`. -/
def startsDot (n : String) : Bool := n.toList.head? == some '.'

/-- The loop `for character in name: if character != '.': break; level += 1`
(`util.py:31-34`, `__init__.py:84-87`): the number of leading dots. -/
def leadingDots : List Char → Nat
  | c :: cs => if c != '.' then 0 else leadingDots cs + 1
  | [] => 0

/-- `name[level:]` of a `str`. -/
def dropChars (n : String) (k : Nat) : String := String.ofList (n.toList.drop k)

/-- `AttributeError` for `v.k` on a non-module object without the attribute. -/
def noAttr (v : Val) (k : String) : Exc := .attrError s!"'{v.tpName}' object has no attribute '{k}'"

/-- `importlib.util.resolve_name(name, package)`, `Lib/importlib/util.py:23-35`: `startswith`
(`:25`) needs a `str`; `not package` (`:27`) is Python truth; `_resolve_name` (`:35`,
`resolveName`, `Lib/importlib/_bootstrap.py:1131-1137`) calls `package.rsplit`, which only a `str`
has among the values modelled. -/
def utilResolveName (name package : Val) : M String :=
  match name with
  | .str n =>
    if !startsDot n then pure n
    else if !package.truthy then
      raise (.importError
        s!"no package specified for {reprStr n} (required for relative module names)")
    else
      let level := leadingDots n.toList
      match package with
      | .str p => resolveName (dropChars n level) p level
      | v => raise (noAttr v "rsplit")
  | v => raise (noAttr v "startswith")

/-- The `else` arm shared by `_find_spec_from_path` (`util.py:55-66`) and `find_spec`
(`:100-111`), on `v = sys.modules[fullname]`: `None` gives `None`; otherwise `module.__spec__`,
whose absence and `None` raise `ValueError` naming `n` (the name as the caller passed it). -/
def specOfEntry (n : String) (v : Option Nat) : M (Option Nat) :=
  match v with
  | none => pure none
  | some m => do
    match ((← getH).mod m).spec with
    | .absent => raise (.valueError s!"{n}.__spec__ is not set")
    | .none => raise (.valueError s!"{n}.__spec__ is None")
    | .spec s => pure (some s)

/-- `importlib.util._find_spec_from_path(name, path=None)`, `Lib/importlib/util.py:38-66`:
`_find_spec(name, path)` (`findSpec`) when `name not in sys.modules`. -/
def findSpecFromPath (env : Env) (name : String) (path : Option Nat) : M (Option Nat) := do
  match (← getH).get? name with
  | none => findSpec env name path
  | some v => specOfEntry name v

/-- `parent.__path__` for the value `__import__` returned (`util.py:91-96`): a module with
`__path__` gives itself (the model's `path` argument names the module whose `__path__` it is);
a missing attribute (also on `None`) is the `ModuleNotFoundError` of `:94-96`. -/
def parentPath (parentName fullname : String) (parent : Option Nat) : M (Option Nat) := do
  let h ← getH
  let has := match parent with
    | some pm => (h.mod pm).path
    | none => false
  if has then pure parent
  else raise (.notFound s!"__path__ attribute not found on {reprStr parentName} while trying to find {reprStr fullname}" fullname)

/-- `importlib.util.find_spec(name, package=None)`, `Lib/importlib/util.py:69-111`. The parent
import is `builtins.__import__(parent_name, fromlist=['__path__'])` (`:90`; `globals` left out,
`level` 0), the C front end `builtinsImport`. -/
def utilFindSpec (env : Env) (fuel : Nat) (name package : Val) : M (Option Nat) := do
  let n ← match name with
    | .str n => pure n
    | v => raise (noAttr v "startswith")
  -- :86
  let fullname ← if startsDot n then utilResolveName name package else pure n
  match (← getH).get? fullname with
  | none =>
    -- :88-99
    let parentName := rpartition0 fullname
    let path ← if parentName.isEmpty then pure none else do
      let parent ← builtinsImport env fuel (.str parentName) .absent (some [.str "__path__"]) 0
      parentPath parentName fullname parent
    findSpec env fullname path
  | some v => specOfEntry n v

/-- `importlib.import_module(name, package=None)`, `Lib/importlib/__init__.py:71-88`, which
calls `_bootstrap._gcd_import(name[level:], package, level)` (`gcdImport`, whose own import
callback is `_gcd_import`: `pyKnot`). -/
def importModule (env : Env) (fuel : Nat) (name package : Val) : M (Option Nat) := do
  let n ← match name with
    | .str n => pure n
    | v => raise (noAttr v "startswith")
  let level ← if startsDot n then
      if !package.truthy then
        raise (.typeError
          s!"the 'package' argument is required to perform a relative import for {reprStr n}")
      else pure (leadingDots n.toList)
    else pure 0
  gcdImport env (pyKnot env fuel) (.str (dropChars n level)) package level

/-- What `importlib.machinery.__getattr__` returns for the two deprecated names: the value of
the module global `_DEBUG_BYTECODE_SUFFIXES` or of `_OPTIMIZED_BYTECODE_SUFFIXES` (`:8-9`), read
at call time. Both are bound at import to the one list `BYTECODE_SUFFIXES`
(`Lib/importlib/_bootstrap_external.py:237`), so unless rebound they are the same object. -/
inductive MachAttr where
  | debug | optimized
  deriving Repr, DecidableEq

def machDebugMsg : String :=
  "importlib.machinery.DEBUG_BYTECODE_SUFFIXES is deprecated; use importlib.machinery.BYTECODE_SUFFIXES instead."
def machOptMsg : String :=
  "importlib.machinery.OPTIMIZED_BYTECODE_SUFFIXES is deprecated; use importlib.machinery.BYTECODE_SUFFIXES instead."

/-- `importlib.machinery.__getattr__(name)`, `Lib/importlib/machinery.py:35-51`. `name == '...'`
for the values modelled is `True` only for that `str` (an `int`, `None` or a `SimpleNamespace`
compares unequal); `import warnings` finds the module loaded. -/
def machineryGetattr (name : Val) : M MachAttr :=
  if name == .str "DEBUG_BYTECODE_SUFFIXES" then do
    warn "DeprecationWarning" machDebugMsg
    pure .debug
  else if name == .str "OPTIMIZED_BYTECODE_SUFFIXES" then do
    warn "DeprecationWarning" machOptMsg
    pure .optimized
  else raise (.attrError s!"module 'importlib.machinery' has no attribute {name.repr}")

end PyLean.ImportSys
