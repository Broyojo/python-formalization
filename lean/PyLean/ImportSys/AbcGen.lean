import PyLean.ImportSys.Base

/-!
`Lib/importlib/abc.py` (CPython 3.15.2) default methods, `importlib.invalidate_caches`
(`Lib/importlib/__init__.py`) and `importlib.util._incompatible_extension_module_restrictions`
(`Lib/importlib/util.py`), over arbitrary objects: every attribute lookup, call, subscript and
conversion the body makes is a fallible callback, with the arguments the body passes.

Scope: `except ImportError` / `except AttributeError` catch the builtin class and its builtin
subclasses (`ImportError`, `ModuleNotFoundError`, `ImportCycleError`; `AttributeError`); user
subclasses are out of scope, as in `ImportSys/Spec.lean`.
-/

namespace PyLean.ImportSys.AbcGen

open PyLean.ImportSys

abbrev PyE := Except Exc

def isImportErr (e : Exc) : Bool :=
  e.cls == "ImportError" || e.cls == "ModuleNotFoundError" || e.cls == "ImportCycleError"

def osErr : Exc := { cls := "OSError", msg := "" }

/-! ## `InspectLoader.source_to_code`, `InspectLoader.get_code`, `ExecutionLoader.get_code` -/

/-- The arguments of `compile(data, path, 'exec', dont_inherit=True, module=fullname)`. -/
structure CompileArgs (α : Type) where
  data : α
  path : String
  mode : String
  dontInherit : Bool
  module : Option α

/-- `InspectLoader.source_to_code(data, path='<string>', fullname=None)`, `abc.py:141-147`:
`compile` (fallible callback) with the arguments above. -/
def sourceToCode {α C : Type} (compile : CompileArgs α → PyE C) (data : α)
    (path : String := "<string>") (fullname : Option α := none) : PyE C :=
  compile { data, path, mode := "exec", dontInherit := true, module := fullname }

/-- `InspectLoader.get_code(self, fullname)`, `abc.py:119-130`: `self.get_source(fullname)`
(`getSource`, `none` for `None`), then `self.source_to_code(source, '<string>', fullname)`
(`s2c`, the method found on `self`: a subclass may override it). -/
def inspGetCode {α N C : Type} (getSource : N → PyE (Option α))
    (s2c : α → String → N → PyE C) (fullname : N) : PyE (Option C) := do
  match ← getSource fullname with
  | none => pure none
  | some source => some <$> s2c source "<string>" fullname

/-- `ExecutionLoader.get_code(self, fullname)`, `abc.py:172-185`: as above, with
`self.get_filename(fullname)` for the path and `'<string>'` when it raises `ImportError`. -/
def execGetCode {α N C : Type} (getSource : N → PyE (Option α)) (getFilename : N → PyE String)
    (s2c : α → String → N → PyE C) (fullname : N) : PyE (Option C) := do
  match ← getSource fullname with
  | none => pure none
  | some source =>
    let path ← match getFilename fullname with
      | .ok p => pure p
      | .error e => if isImportErr e then pure "<string>" else throw e
    some <$> s2c source path fullname

/-! ## `SourceLoader.path_mtime` / `path_stats`, `abc.py:220-239` -/

/-- One bound-method attribute of `self`: looking it up (fallible, each time), its `__func__`
(fallible: a non-method has none), whether that is the `SourceLoader` default (identity), and
the call with `path`. -/
structure Meth (M F R : Type) where
  get : PyE M
  func : M → PyE F
  isDefault : F → Bool
  call : M → String → PyE R

/-- `SourceLoader.path_mtime(self, path)`: the `DeprecationWarning` (`warn`, fallible: a
warnings filter may raise), then `self.path_stats.__func__ is SourceLoader.path_stats` raises
`OSError()`, else `int(self.path_stats(path)['mtime'])` (`sub` the subscript, `toInt` `int()`). -/
def pathMtime {M F D V : Type} (warn : PyE Unit) (stats : Meth M F D) (sub : D → String → PyE V)
    (toInt : V → PyE Int) (path : String) : PyE Int := do
  warn
  let m ← stats.get
  let f ← stats.func m
  if stats.isDefault f then throw osErr
  let m2 ← stats.get
  let d ← stats.call m2 path
  let v ← sub d "mtime"
  toInt v

/-- `SourceLoader.path_stats(self, path)`: `self.path_mtime.__func__ is SourceLoader.path_mtime`
raises `OSError()`, else `{'mtime': self.path_mtime(path)}`. -/
def pathStats {M F V : Type} (mtime : Meth M F V) (path : String) : PyE (List (String × V)) := do
  let m ← mtime.get
  let f ← mtime.func m
  if mtime.isDefault f then throw osErr
  let m2 ← mtime.get
  let v ← mtime.call m2 path
  pure [("mtime", v)]

/-! ## `_register(abstract_cls, *classes)`, `abc.py:25-33` -/

/-- The callbacks: `abstract_cls.register(c)` (`reg`, stateful), `c.__name__` (`name`), and
`getattr` on `_frozen_importlib` / `_frozen_importlib_external` (`getF`, `getE`);
`frozenNone` is `_frozen_importlib is None`. -/
structure RegOps (S C : Type) where
  reg : C → S → S × PyE Unit
  name : C → S → PyE String
  getF : String → S → PyE C
  getE : String → S → PyE C
  frozenNone : Bool

def register {S C : Type} (R : RegOps S C) : List C → S → S × PyE Unit
  | [], s => (s, .ok ())
  | c :: rest, s =>
    match R.reg c s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok ()) =>
      if R.frozenNone then register R rest s1
      else
        let fc : PyE C := match R.name c s1 with
          | .error e => .error e
          | .ok n => match R.getF n s1 with
            | .ok f => .ok f
            | .error e =>
              if e.cls == "AttributeError" then
                match R.name c s1 with
                | .error e2 => .error e2
                | .ok n2 => R.getE n2 s1
              else .error e
        match fc with
        | .error e => (s1, .error e)
        | .ok f =>
          match R.reg f s1 with
          | (s2, .error e) => (s2, .error e)
          | (s2, .ok ()) => register R rest s2

/-! ## `importlib.invalidate_caches()`, `__init__.py:63-68` -/

/-- `for finder in sys.meta_path: if hasattr(finder, 'invalidate_caches'):
finder.invalidate_caches()`: the iterator's `next` (stateful, fallible, `none` at the end),
`hasattr` (fallible: only `AttributeError` is swallowed by `hasattr` itself, so `has` raising
is any other exception), the method's lookup and call (`inv`), with fuel bounding the loop. -/
structure InvOps (S F : Type) where
  next : S → S × PyE (Option F)
  has : F → S → S × PyE Bool
  inv : F → S → S × PyE Unit

def invalidateCaches {S F : Type} (I : InvOps S F) : Nat → S → S × PyE Unit
  | 0, s => (s, .error Exc.fuel)
  | n + 1, s =>
    match I.next s with
    | (s1, .error e) => (s1, .error e)
    | (s1, .ok none) => (s1, .ok ())
    | (s1, .ok (some f)) =>
      match I.has f s1 with
      | (s2, .error e) => (s2, .error e)
      | (s2, .ok false) => invalidateCaches I n s2
      | (s2, .ok true) =>
        match I.inv f s2 with
        | (s3, .error e) => (s3, .error e)
        | (s3, .ok ()) => invalidateCaches I n s3

/-! ## `_incompatible_extension_module_restrictions`, `util.py:154-164`, and
`_imp._override_multi_interp_extensions_check`, `Python/import.c:5393-5414` -/

def runtimeErr (m : String) : Exc := { cls := "RuntimeError", msg := m }

/-- The interpreter the call runs in: main interpreter, free-threaded build, and the
interpreter's `check_multi_interp_extensions` override. -/
structure Interp where
  isMain : Bool
  freeThreaded : Bool
  ovr : Int
  deriving Repr, DecidableEq

/-- `_imp._override_multi_interp_extensions_check(override)`, `import.c:5398-5414`: refused
in the main interpreter, then in the free-threaded build; otherwise swaps and returns the old
value. -/
def overrideCheck (override : Int) (i : Interp) : Interp × PyE Int :=
  if i.isMain then
    (i, .error (runtimeErr ("_imp._override_multi_interp_extensions_check() " ++
      "cannot be used in the main interpreter")))
  else if i.freeThreaded then
    (i, .error (runtimeErr ("_imp._override_multi_interp_extensions_check() " ++
      "cannot be used in the free-threaded build")))
  else ({ i with ovr := override }, .ok i.ovr)

/-- The context manager's attributes: `disable_check` (a `bool` after `__init__`) and `old`
(`none` when absent). -/
structure Ctx where
  disableCheck : Bool
  old : Option Int
  deriving Repr, DecidableEq

def noOldErr : Exc :=
  .attrError "'_incompatible_extension_module_restrictions' object has no attribute 'old'"

/-- `__init__(self, *, disable_check)`: `bool(disable_check)` (`truth`, fallible). -/
def ctxInit (truth : PyE Bool) : PyE Ctx := do
  let b ← truth
  pure { disableCheck := b, old := none }

/-- `override` property: `-1 if self.disable_check else 1`. -/
def ctxOverride (c : Ctx) : Int := if c.disableCheck then -1 else 1

/-- `__enter__(self)`, `util.py:153-155`: `self.old =
_imp._override_multi_interp_extensions_check(self.override)` (`:154`), then `return self`
(`:155`). `self` is the object by identity, of any type `O` (`c` holds its attributes), so the
value `with ... as x` binds is the object itself, not a copy of its state. -/
def ctxEnter {O : Type} (self : O) (c : Ctx) (i : Interp) : (Ctx × Interp) × PyE O :=
  match overrideCheck (ctxOverride c) i with
  | (i1, .error e) => ((c, i1), .error e)
  | (i1, .ok old) => (({ c with old := some old }, i1), .ok self)

/-- `__exit__(self, *args)`: `old = self.old`, `del self.old`, then the call with `old`; returns
`None`, so an exception in the block is not suppressed. -/
def ctxExit (c : Ctx) (i : Interp) : (Ctx × Interp) × PyE Unit :=
  match c.old with
  | none => ((c, i), .error noOldErr)
  | some old =>
    let c1 := { c with old := none }
    match overrideCheck old i with
    | (i1, .error e) => ((c1, i1), .error e)
    | (i1, .ok _) => ((c1, i1), .ok ())

end PyLean.ImportSys.AbcGen
