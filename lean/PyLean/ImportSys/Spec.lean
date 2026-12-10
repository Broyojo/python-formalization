import PyLean.ImportSys.Base

/-!
`ModuleSpec`, module reprs and `BuiltinImporter`, `Lib/importlib/_bootstrap.py` (CPython 3.15.2),
over arbitrary Python objects.

The objects these functions touch (a spec's name, loader and origin, a module's attributes, a
`fullname`) can be anything, so the model is generic over an element type `α` with the
operations the code applies to it (`Ops`), each of them fallible: `repr(x)`, `format(x, '')`,
`bool(x)` and `getattr(x, k)` may raise any exception, as user classes may. The assumptions on
`Ops` are stated where used. Scope: `getattr(x, k, default)` and `try/except AttributeError`
catch exactly the exceptions whose class is `AttributeError` (subclasses of it are out of
scope); a `str` subclass that overrides `rpartition` or `__eq__` is out of scope.
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

abbrev PyE := Except Exc

/-- The operations on Python objects the code below uses. -/
structure Ops (α : Type) where
  /-- `repr(x)`. -/
  repr : α → PyE String
  /-- `format(x, '')`, as an f-string inserts `{x}`. -/
  fmt : α → PyE String
  /-- `bool(x)`. -/
  truthy : α → PyE Bool
  /-- `x is None`. -/
  isNone : α → Bool
  /-- `x.k` (a missing attribute raises an `AttributeError`). -/
  getattr : α → String → PyE α
  /-- For an instance of `NamespaceLoader`, the text of `list(x._path)` as an f-string inserts
  it; `none` for any other object. -/
  nsPath : α → Option (PyE String)
  /-- The value of a `str` instance; `none` for any other object. -/
  asStr : α → Option String
  /-- `Py_TYPE(x)->tp_name`, as error messages print it. -/
  tpName : α → String
  /-- `None`, `True`/`False` and a new `str` object. -/
  none : α
  ofBool : Bool → α
  ofStr : String → α

/-- `ModuleSpec.submodule_search_locations`: `None`, a list, or another object (never `None`). -/
inductive Smsl (α : Type) where
  | none
  | list (xs : List α)
  | other (x : α)

/-- A `ModuleSpec` instance (or of a subclass named `cls`): its instance attributes. -/
structure ModuleSpec (α : Type) where
  cls : String
  name : α
  loader : α
  origin : α
  loaderState : α
  smsl : Smsl α
  /-- `_set_fileattr`, which the `has_location` setter stores as `bool(value)`. -/
  setFileattr : Bool
  /-- `_cached`. -/
  cached : α
  /-- `_uninitialized_submodules` (`:592`), the list `_find_and_load_unlocked` appends to. -/
  uninitSub : List α := []

section
variable {α : Type} (O : Ops α)

/-- `ModuleSpec.__init__(name, loader, *, origin, loader_state, is_package)`,
`Lib/importlib/_bootstrap.py:583-594`: the attributes are set in order, and
`[] if is_package else None` calls `bool(is_package)`, which may raise; `_uninitialized_submodules`
is a fresh empty list (:592). -/
def specInit (cls : String) (name loader origin loaderState isPackage : α) :
    PyE (ModuleSpec α) := do
  let pkg ← O.truthy isPackage
  pure { cls, name, loader, origin, loaderState,
         smsl := if pkg then .list [] else .none,
         setFileattr := false, cached := O.none, uninitSub := [] }

/-- `str(xs)` of a list: `'[' + ', '.join(map(repr, xs)) + ']'`, left to right. -/
def listStr (xs : List α) : PyE String := do
  let rs ← xs.mapM O.repr
  pure ("[" ++ ", ".intercalate rs ++ "]")

/-- `ModuleSpec.__repr__`, `:596-602`. -/
def specRepr (s : ModuleSpec α) : PyE String := do
  let n ← O.repr s.name
  let l ← O.repr s.loader
  let args := ["name=" ++ n, "loader=" ++ l]
  let args ← if O.isNone s.origin then pure args
    else do let o ← O.repr s.origin; pure (args ++ ["origin=" ++ o])
  let args ← match s.smsl with
    | .none => pure args
    | .list xs => do let t ← listStr O xs; pure (args ++ ["submodule_search_locations=" ++ t])
    | .other x => do let t ← O.fmt x; pure (args ++ ["submodule_search_locations=" ++ t])
  pure (s.cls ++ "(" ++ ", ".intercalate args ++ ")")

/-- The type an Argument Clinic error message names: `None` for `None`, else `tp_name`
(`_PyArg_BadArgument`, `Python/getargs.c`). -/
def clinicTp (x : α) : String := if O.isNone x then "None" else O.tpName x

/-- `AttributeError` for `x.k` on a non-module object. -/
def attrErr (tp k : String) : Exc := .attrError s!"'{tp}' object has no attribute '{k}'"

/-- `ModuleSpec.parent`, `:630-635`: `self.name.rpartition('.')[0]` unless a package
(`submodule_search_locations is not None`). For a `str` name that is `str.rpartition`; for any
other object, `rpartGen name` is the whole expression `name.rpartition('.')[0]`, a fallible
callback: `AttributeError` without such a method, `bytes.rpartition`'s `TypeError` ("a bytes-like
object is required, not 'str'"), or whatever a user `rpartition` and the `[0]` give. -/
def specParent (rpartGen : α → PyE α) (s : ModuleSpec α) : PyE α :=
  match s.smsl with
  | .none =>
    match O.asStr s.name with
    | some n => pure (O.ofStr (rpartition0 n))
    | none => rpartGen s.name
  | _ => pure s.name

/-- `ModuleSpec.has_location` getter, `:637-639`. -/
def hasLocationGet (s : ModuleSpec α) : α := O.ofBool s.setFileattr

/-- `ModuleSpec.has_location` setter, `:641-643`: `self._set_fileattr = bool(value)`. -/
def hasLocationSet (s : ModuleSpec α) (v : α) : PyE (ModuleSpec α) := do
  let b ← O.truthy v
  pure { s with setFileattr := b }

/-- `getattr(x, k, None)`: an `AttributeError` gives `None`, other exceptions propagate. -/
def getattrD (x : α) (k : String) : PyE α :=
  match O.getattr x k with
  | .error e => if e.cls = "AttributeError" then pure O.none else throw e
  | .ok v => pure v

/-- `_module_repr_from_spec(spec)`, `:796-814`, for any object `spec` (read through
`getattr`; a real `ModuleSpec` answers `has_location` with a bool). -/
def moduleReprFromSpec (spec : α) : PyE String := do
  let n0 ← O.getattr spec "name"
  let name := if O.isNone n0 then O.ofStr "?" else n0
  let origin ← O.getattr spec "origin"
  if O.isNone origin then
    let loader ← O.getattr spec "loader"
    if O.isNone loader then
      let rn ← O.repr name
      pure ("<module " ++ rn ++ ">")
    else
      match O.nsPath loader with
      | some p => do
        let rn ← O.repr name
        let t ← p
        pure ("<module " ++ rn ++ " (namespace) from " ++ t ++ ">")
      | none => do
        let rn ← O.repr name
        let rl ← O.repr loader
        pure ("<module " ++ rn ++ " (" ++ rl ++ ")>")
  else
    let hl ← O.getattr spec "has_location"
    if ← O.truthy hl then
      let rn ← O.repr name
      let o ← O.getattr spec "origin"
      let ro ← O.repr o
      pure ("<module " ++ rn ++ " from " ++ ro ++ ">")
    else
      let n ← O.getattr spec "name"
      let rn ← O.repr n
      let o ← O.getattr spec "origin"
      let fo ← O.fmt o
      pure ("<module " ++ rn ++ " (" ++ fo ++ ")>")

/-- `try: v = x.k except AttributeError: <handler>`: `none` when the attribute is missing. -/
def getattrOpt (x : α) (k : String) : PyE (Option α) :=
  match O.getattr x k with
  | .error e => if e.cls = "AttributeError" then pure none else throw e
  | .ok v => pure (some v)

/-- `_module_repr(module)`, `:526-544`, the implementation of `ModuleType.__repr__`. -/
def moduleRepr (m : α) : PyE String := do
  let loader ← getattrD O m "__loader__"
  let spec ← getattrD O m "__spec__"
  if ← O.truthy spec then
    moduleReprFromSpec O spec
  else
    let name ← match ← getattrOpt O m "__name__" with
      | some n => pure n
      | none => pure (O.ofStr "?")
    match ← getattrOpt O m "__file__" with
    | none =>
      if O.isNone loader then
        let rn ← O.repr name
        pure ("<module " ++ rn ++ ">")
      else
        let rn ← O.repr name
        let rl ← O.repr loader
        pure ("<module " ++ rn ++ " (" ++ rl ++ ")>")
    | some f =>
      let rn ← O.repr name
      let rf ← O.repr f
      pure ("<module " ++ rn ++ " from " ++ rf ++ ">")

/-! ### `BuiltinImporter` -/

/-- An exception leaving the importer methods below: one raised by a callback (`exc`: `repr`, a
reflected `__eq__`, `getattr`, ...), passed on unchanged, or the `ImportError(msg, name=obj)`
these methods raise themselves (`importError`), whose `name` attribute is the object `obj` itself,
of any type: `ImportError_init` stores the `name` keyword as given, with no type check
(`ImportError_init`, `Objects/exceptions.c:1804-1827`). -/
inductive Raised (α : Type) where
  | exc (e : Exc)
  | importError (msg : String) (name : α)

/-- The class name of a raised exception. -/
def Raised.cls {α : Type} : Raised α → String
  | .exc e => e.cls
  | .importError .. => "ImportError"

/-- Code that may raise either kind of exception. -/
abbrev PyR (α β : Type) := Except (Raised α) β

/-- A callback's outcome inside `PyR`: its exception is passed on as is. -/
def liftR {α β : Type} : PyE β → PyR α β
  | .ok v => .ok v
  | .error e => .error (.exc e)

/-- `raise ImportError(f'{fullname!r}' + tail, name=fullname)`: the repr may raise; the
exception's `name` is `fullname` itself, whatever its type. -/
def notModule (tail : String) (fullname : α) : PyR α β := do
  let r ← liftR (O.repr fullname)
  throw (.importError (r ++ tail) fullname)

/-- `x in t` for a tuple `t` of `str` and a non-`str` `x` (`tuplecontains`,
`Objects/tupleobject.c`): each item in order through `PyObject_RichCompareBool(item, x, Py_EQ)`;
an item is never `x` itself, `str.__eq__` answers `NotImplemented`, so the reflected
`x.__eq__(item)` decides, then `bool()` of its result (`reflEq x item`, fallible: it may raise,
and is `False` when it too answers `NotImplemented`). The first true one ends the search; an
exception propagates. -/
def strIn (reflEq : α → String → PyE Bool) (x : α) : List String → PyE Bool
  | [] => pure false
  | b :: bs => do
    if ← reflEq x b then pure true else strIn reflEq x bs

/-- `fullname in sys.builtin_module_names`: a tuple of `str`. A `str` (exact; a subclass
overriding `__eq__` is out of scope) compares by value; any other object goes through `strIn`. -/
def inBuiltins (reflEq : α → String → PyE Bool) (builtins : List String) (fullname : α) :
    PyE Bool :=
  match O.asStr fullname with
  | some s => pure (builtins.contains s)
  | none => strIn reflEq fullname builtins

/-- `_requires_builtin(fxn)`'s wrapper, `:504-508`: `if fullname not in sys.builtin_module_names:
raise ImportError(f'{fullname!r} is not a built-in module', name=fullname)` (the membership
test's exception propagates), else `fxn(self, fullname)`. -/
def requiresBuiltin (reflEq : α → String → PyE Bool) (builtins : List String) (fxn : α → PyR α β)
    (fullname : α) : PyR α β := do
  if !(← liftR (inBuiltins O reflEq builtins fullname)) then
    notModule O " is not a built-in module" fullname
  else fxn fullname

/-- `BuiltinImporter.get_code`, `get_source`, `is_package`, `:923-939`. -/
def builtinGetCode (reflEq : α → String → PyE Bool) (builtins : List String) : α → PyR α α :=
  requiresBuiltin O reflEq builtins fun _ => pure O.none
def builtinGetSource (reflEq : α → String → PyE Bool) (builtins : List String) : α → PyR α α :=
  requiresBuiltin O reflEq builtins fun _ => pure O.none
def builtinIsPackage (reflEq : α → String → PyE Bool) (builtins : List String) : α → PyR α α :=
  requiresBuiltin O reflEq builtins fun _ => pure (O.ofBool false)

/-- `hasattr(x, k)`: `True` when the lookup succeeds, `False` on an `AttributeError`, any other
exception propagates. -/
def hasattrO (x : α) (k : String) : PyE Bool :=
  match O.getattr x k with
  | .error e => if e.cls = "AttributeError" then pure false else throw e
  | .ok _ => pure true

/-- `except ImportError`: the built-in `ImportError` and its built-in subclasses
(`ModuleNotFoundError`, `ImportCycleError`, `Objects/exceptions.c:2025-2032`); a user subclass is
out of scope. -/
def isImportErrorCls (c : String) : Bool :=
  c == "ImportError" || c == "ModuleNotFoundError" || c == "ImportCycleError"

/-- `origin` after `:648-649`: `getattr(loader, '_ORIGIN', None)` when `origin is None`. -/
def sflOrigin (loader origin : α) : PyE α :=
  if O.isNone origin then getattrD O loader "_ORIGIN" else pure origin

/-- What `spec_from_loader` returns: a `ModuleSpec` it built, or whatever
`_bootstrap_external.spec_from_file_location` returned. -/
inductive SpecOut (α : Type) where
  | spec (s : ModuleSpec α)
  | file (v : α)

/-- `spec_from_loader(name, loader, *, origin=None, is_package=None)`, `:646-672`, for any
objects. `bootExt` is `_bootstrap_external is not None`; `sffl name loader kw` is the call
`spec_from_file_location(name, loader=loader[, submodule_search_locations=search])` with `kw`
`none` when the keyword is left out, else `some true` for `search = []` and `some false` for
`None` (fallible); `isPkgCall loader name` is `loader.is_package(name)` (lookup and call,
fallible). Every `None` test is `is None` (`isNone`); `not origin` and `[] if is_package else
None` call `bool()`, which may raise. -/
def specFromLoader (bootExt : Bool) (sffl : α → α → Option Bool → PyE α)
    (isPkgCall : α → α → PyR α α) (name loader origin isPackage : α) : PyR α (SpecOut α) := do
  -- :648-649
  let origin ← liftR (sflOrigin O loader origin)
  -- :651
  let otrue ← liftR (O.truthy origin)
  let getFn ← if !otrue then liftR (hasattrO O loader "get_filename") else pure false
  if !otrue && getFn then
    -- :652-660
    if !bootExt then throw (.exc { cls := "NotImplementedError", msg := "" })
    if O.isNone isPackage then
      return .file (← liftR (sffl name loader none))
    let pkg ← liftR (O.truthy isPackage)
    return .file (← liftR (sffl name loader (some pkg)))
  -- :662-670
  let isPackage ← if O.isNone isPackage then do
      if ← liftR (hasattrO O loader "is_package") then
        match isPkgCall loader name with
        | .ok v => pure v
        | .error r => if isImportErrorCls r.cls then pure O.none else throw r
      else pure (O.ofBool false)
    else pure isPackage
  -- :672
  return .spec (← liftR (specInit O "ModuleSpec" name loader origin O.none isPackage))

/-- `_imp.is_builtin(name)`, `Python/import.c:5319-5322` (clinic `str` converter) and
`is_builtin`, `:2478-2491`: non-`str` is a `TypeError`; the result is truthy iff the name is in
the inittab, which is the list `sys.builtin_module_names` is made from. -/
def impIsBuiltin (builtins : List String) (fullname : α) : PyE Bool :=
  match O.asStr fullname with
  | some s => pure (builtins.contains s)
  | none => throw (.typeError s!"is_builtin() argument must be str, not {clinicTp O fullname}")

/-- `BuiltinImporter.find_spec(fullname)`, `:903-908`: `spec_from_loader(fullname, cls,
origin=cls._ORIGIN)` with `cls._ORIGIN = 'built-in'`; `cls.is_package` is the decorated method
above. -/
def builtinFindSpec (bootExt : Bool) (sffl : α → α → Option Bool → PyE α)
    (reflEq : α → String → PyE Bool) (builtins : List String) (cls fullname : α) :
    PyR α (Option (SpecOut α)) := do
  if ← liftR (impIsBuiltin O builtins fullname) then
    some <$> specFromLoader O bootExt sffl (fun _ n => builtinIsPackage O reflEq builtins n)
      fullname cls (O.ofStr "built-in") O.none
  else pure none

/-- `BuiltinImporter.create_module(spec)`, `:910-916`; `createBuiltin` is
`_imp.create_builtin(spec)` (through `_call_with_frames_removed`). `spec.name` is read twice
when it is not built in, once for the test and once for the message and `name=`. -/
def builtinCreateModule (reflEq : α → String → PyE Bool) (builtins : List String)
    (createBuiltin : α → PyE α) (spec : α) : PyR α α := do
  let n ← liftR (O.getattr spec "name")
  if !(← liftR (inBuiltins O reflEq builtins n)) then
    let n' ← liftR (O.getattr spec "name")
    let r ← liftR (O.repr n')
    let n'' ← liftR (O.getattr spec "name")
    throw (.importError (r ++ " is not a built-in module") n'')
  else liftR (createBuiltin spec)

/-- `_requires_frozen(fxn)`'s wrapper, `:513-521`: `_imp.is_frozen(fullname)` (clinic `str`
converter, so a non-`str` is a `TypeError`); `isFrozen` is its answer. -/
def requiresFrozen (isFrozen : String → Bool) (fxn : α → PyR α β) (fullname : α) : PyR α β :=
  match O.asStr fullname with
  | none => throw (.exc (.typeError s!"is_frozen() argument must be str, not {clinicTp O fullname}"))
  | some s => if !isFrozen s then notModule O " is not a frozen module" fullname else fxn fullname

/-- `FrozenImporter.get_source`, `:1103-1107`. -/
def frozenGetSource (isFrozen : String → Bool) : α → PyR α α :=
  requiresFrozen O isFrozen fun _ => pure O.none

/-! ### `_object_name` and `_verbose_message` -/

/-- `_object_name(obj)`, `Lib/importlib/_bootstrap.py:23-27`: `obj.__qualname__`, or on an
`AttributeError` `type(obj).__qualname__` (`typeQual obj`; reading it from a type does not
raise); any other exception propagates. -/
def objectName (typeQual : α → String) (obj : α) : PyE α :=
  match O.getattr obj "__qualname__" with
  | .ok v => pure v
  | .error e => if e.cls = "AttributeError" then pure (O.ofStr (typeQual obj)) else throw e

/-- `_verbose_message(message, *args, verbosity=1)`, `:494-499`, for a `str` message (every
caller passes a literal): when `sys.flags.verbose >= verbosity`, a message not starting with `'#'`
or `'import '` gets `'# '` in front, then `message.format(*args)` (`fmt`, fallible) is printed to
`sys.stderr`: `print` calls `write(text)` then `write('\n')` (`write`, fallible). Returns the
strings written and the outcome. -/
def verboseMessage (verbose verbosity : Int) (fmt : String → PyE String)
    (write : String → PyE Unit) (message : String) : List String × PyE Unit :=
  if verbose ≥ verbosity then
    let message :=
      if message.startsWith "#" || message.startsWith "import " then message else "# " ++ message
    match fmt message with
    | .error e => ([], .error e)
    | .ok t =>
      match write t with
      | .error e => ([], .error e)
      | .ok () =>
        match write "\n" with
        | .error e => ([t], .error e)
        | .ok () => ([t, "\n"], .ok ())
  else ([], .ok ())

end

end PyLean.ImportSys.Spec
