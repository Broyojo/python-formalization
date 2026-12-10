import PyLean.ImportSys.Spec

/-!
`spec_from_loader` and smaller helpers of `Lib/importlib/_bootstrap.py` (CPython 3.15.2), over
any object type with fallible operations (`Spec.Ops`).
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

/-- `spec_from_loader(name, loader, *, origin=None, is_package=None)`,
`Lib/importlib/_bootstrap.py:646-672`, for any objects, any `spec_from_file_location` (`sffl`),
any `loader.is_package(name)` (`isPkgCall`) and any `_bootstrap_external` state (`bootExt`).
With `o` the origin after `:648-649` (an exception of the `_ORIGIN` lookup other than
`AttributeError` propagates):
* `bool(o)` raising propagates; a false `o` asks `hasattr(loader, 'get_filename')` (its
  exception propagating); when that holds, `NotImplementedError()` without `_bootstrap_external`,
  else `spec_from_file_location(name, loader=loader)` for `is_package is None` and otherwise
  `spec_from_file_location(name, loader=loader, submodule_search_locations=[] or None)` by
  `bool(is_package)` (its exception propagating), whatever that returns or raises;
* otherwise (a true `o`, or no `get_filename`) the result is `ModuleSpec(name, loader, origin=o,
  is_package=p)` (with `bool(p)`'s exception propagating), where `p` is `is_package` when that is
  not `None`; else `False` without a `loader.is_package` attribute; else what
  `loader.is_package(name)` returns, `None` when it raises `ImportError` (or a built-in subclass),
  and any other exception propagates. -/
def SpecFromLoaderRules : Prop :=
  ∀ (α : Type) (O : Ops α) (bootExt : Bool) (sffl : α → α → Option Bool → PyE α)
    (isPkgCall : α → α → PyR α α) (name loader origin isPackage : α),
    let r := specFromLoader O bootExt sffl isPkgCall name loader origin isPackage
    (∀ e, sflOrigin O loader origin = .error e → r = .error (.exc e)) ∧
    ∀ o, sflOrigin O loader origin = .ok o →
      (∀ e, O.truthy o = .error e → r = .error (.exc e)) ∧
      (O.truthy o = .ok false → ∀ e, hasattrO O loader "get_filename" = .error e →
        r = .error (.exc e)) ∧
      (O.truthy o = .ok false → hasattrO O loader "get_filename" = .ok true →
        (bootExt = false → r = .error (.exc { cls := "NotImplementedError", msg := "" })) ∧
        (bootExt = true → O.isNone isPackage = true →
          r = (fun v => SpecOut.file v) <$> liftR (sffl name loader none)) ∧
        (bootExt = true → O.isNone isPackage = false →
          r = (do let b ← liftR (O.truthy isPackage)
                  (fun v => SpecOut.file v) <$> liftR (sffl name loader (some b))))) ∧
      ((O.truthy o = .ok true ∨
          (O.truthy o = .ok false ∧ hasattrO O loader "get_filename" = .ok false)) →
        let mk (p : α) : PyR α (SpecOut α) :=
          (fun s => SpecOut.spec s) <$> liftR (specInit O "ModuleSpec" name loader o O.none p)
        (O.isNone isPackage = false → r = mk isPackage) ∧
        (O.isNone isPackage = true →
          (∀ e, hasattrO O loader "is_package" = .error e → r = .error (.exc e)) ∧
          (hasattrO O loader "is_package" = .ok false → r = mk (O.ofBool false)) ∧
          (hasattrO O loader "is_package" = .ok true →
            (∀ v, isPkgCall loader name = .ok v → r = mk v) ∧
            (∀ x, isPkgCall loader name = .error x → isImportErrorCls x.cls = true →
              r = mk O.none) ∧
            (∀ x, isPkgCall loader name = .error x → isImportErrorCls x.cls = false →
              r = .error x))))

theorem specFromLoaderRules_proven : SpecFromLoaderRules := by
  intro α O bootExt sffl isPkgCall name loader origin isPackage
  refine ⟨fun e he => ?_, fun o ho => ⟨fun e he' => ?_, fun hf e hg => ?_,
    fun hf hg => ⟨fun hb => ?_, fun hb hn => ?_, fun hb hn => ?_⟩, fun hc => ?_⟩⟩
  · simp [specFromLoader, he, liftR, bind, Except.bind]
  · simp [specFromLoader, ho, he', liftR, bind, Except.bind]
  · simp [specFromLoader, ho, hf, hg, liftR, bind, Except.bind]
  · simp [specFromLoader, ho, hf, hg, hb, liftR, bind, Except.bind, pure, Except.pure]; rfl
  · simp [specFromLoader, ho, hf, hg, hb, hn, liftR, bind, Except.bind, pure, Except.pure]
    cases sffl name loader none <;> rfl
  · simp only [specFromLoader, ho, hf, hg, hb, hn, liftR, bind, Except.bind, pure, Except.pure]
    cases O.truthy isPackage <;> simp <;> cases sffl name loader _ <;> rfl
  · dsimp only
    rcases hc with hc | ⟨hc, hg⟩ <;>
    refine ⟨fun hn => ?_, fun hn => ⟨fun e h => ?_, fun h => ?_,
      fun h => ⟨fun v hv => ?_, fun x hx hi => ?_, fun x hx hi => ?_⟩⟩⟩ <;>
    simp [specFromLoader, liftR, bind, Except.bind, pure, Except.pure, Functor.map, throw, throwThe, MonadExceptOf.throw,
      Except.map, *]


/-! ### `_is_initializing` and its C twin -/

section
variable {α : Type} (O : Ops α)

/-- `_is_initializing(module)`, `Lib/importlib/_bootstrap.py:1272-1273`:
`getattr(getattr(module, '__spec__', None), '_initializing', False)`; the value is returned as
is (any object, not a bool), only an `AttributeError` falls back to the default. -/
def isInitializing (m : α) : PyE α := do
  let spec ← getattrD O m "__spec__"
  match O.getattr spec "_initializing" with
  | .error e => if e.cls = "AttributeError" then pure (O.ofBool false) else throw e
  | .ok v => pure v

/-- `_PyModuleSpec_IsInitializing(spec)`, `Objects/moduleobject.c:1178-1190`, as
`import_ensure_initialized` (`Python/import.c:322-326`) calls it on the module's `__spec__`:
`PyObject_GetOptionalAttr` (an `AttributeError` means absent, `Objects/object.c`), then
`PyObject_IsTrue`; an error is `-1` with the exception set. A missing `__spec__` is `0`. -/
def cIsInitializing (m : α) : PyE Bool :=
  match getattrOpt O m "__spec__" with
  | .error e => throw e
  | .ok none => pure false
  | .ok (some spec) =>
    match getattrOpt O spec "_initializing" with
    | .error e => throw e
    | .ok none => pure false
    | .ok (some v) => O.truthy v

end

/-- `_is_initializing(module)`, `Lib/importlib/_bootstrap.py:1272-1273`, for any module object
and any attribute behaviour:
* reading `module.__spec__` raising other than `AttributeError` propagates;
* with `s` the `__spec__` (or `None` when absent), `s._initializing` is returned as is, whatever
  object it is; an `AttributeError` reading it gives `False`; another exception propagates;
* twin: what the callers do with it, `bool(_is_initializing(m))` (`if` in `_resolve_parents`,
  `:1288-1297`), equals C's `_PyModuleSpec_IsInitializing` on the module's `__spec__`, exceptions
  included, given that `None._initializing` is an `AttributeError` (a fact of `None`) and
  `bool(False)` is `False`. -/
def IsInitializingRules : Prop :=
  ∀ (α : Type) (O : Ops α) (m : α),
    (∀ e, O.getattr m "__spec__" = .error e → e.cls ≠ "AttributeError" →
      isInitializing O m = .error e) ∧
    (∀ s, getattrD O m "__spec__" = .ok s →
      (∀ v, O.getattr s "_initializing" = .ok v → isInitializing O m = .ok v) ∧
      (∀ e, O.getattr s "_initializing" = .error e → e.cls = "AttributeError" →
        isInitializing O m = .ok (O.ofBool false)) ∧
      (∀ e, O.getattr s "_initializing" = .error e → e.cls ≠ "AttributeError" →
        isInitializing O m = .error e)) ∧
    ((∃ e, O.getattr O.none "_initializing" = .error e ∧ e.cls = "AttributeError") →
      O.truthy (O.ofBool false) = .ok false →
      (do let v ← isInitializing O m; O.truthy v) = cIsInitializing O m)

theorem isInitializingRules_proven : IsInitializingRules := by
  intro α O m
  refine ⟨fun e he hc => ?_, fun s hs => ⟨fun v hv => ?_, fun e he hc => ?_, fun e he hc => ?_⟩,
    fun ⟨en, hen, hc⟩ hF => ?_⟩
  · simp [isInitializing, getattrD, he, hc, bind, Except.bind]; rfl
  · simp [isInitializing, hs, hv, bind, Except.bind, pure, Except.pure]
  · simp [isInitializing, hs, he, hc, bind, Except.bind, pure, Except.pure]
  · simp [isInitializing, hs, he, hc, bind, Except.bind]; rfl
  · simp only [isInitializing, cIsInitializing, getattrD, getattrOpt]
    cases h1 : O.getattr m "__spec__" with
    | error e =>
      by_cases hc1 : e.cls = "AttributeError"
      · simp [hc1, hen, hc, hF, bind, Except.bind, pure, Except.pure]
      · simp [hc1, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | ok s =>
      cases h2 : O.getattr s "_initializing" with
      | error e =>
        by_cases hc2 : e.cls = "AttributeError"
        · simp [h2, hc2, hF, bind, Except.bind, pure, Except.pure]
        · simp [h2, hc2, bind, Except.bind, pure, Except.pure, throw, throwThe,
            MonadExceptOf.throw]
      | ok v => simp [h2, bind, Except.bind, pure, Except.pure]

/-! ### `_new_module` and `FrozenImporter.create_module` -/

/-- A module object as `_new_module` makes it: its `__dict__` in insertion order. -/
structure ModRec (α : Type) where
  dict : List (String × α)

section
variable {α : Type} (O : Ops α)

/-- `_new_module(name)`, `Lib/importlib/_bootstrap.py:48-49`: `type(sys)(name)`, i.e.
`module.__init__(name)`. Argument Clinic rejects a non-`str` name
(`Objects/clinic/moduleobject.c.h:46-47`, `_PyArg_BadArgument`), then `module_init_dict`
(`Objects/moduleobject.c:147-169`) stores `__name__`, `__doc__ = None`, `__package__`,
`__loader__` and `__spec__` (all `None`), in that order. -/
def newModuleO (name : α) : PyE (ModRec α) :=
  match O.asStr name with
  | none => throw (.typeError s!"module() argument 'name' must be str, not {clinicTp O name}")
  | some _ => pure ⟨[("__name__", name), ("__doc__", O.none), ("__package__", O.none),
      ("__loader__", O.none), ("__spec__", O.none)]⟩

/-- `module.k = v` on a module object (`PyObject_GenericSetAttr` on its `__dict__`): an existing
key keeps its place, a new key goes last. -/
def ModRec.set (m : ModRec α) (k : String) (v : α) : ModRec α :=
  if m.dict.any (·.1 == k) then ⟨m.dict.map fun p => if p.1 == k then (k, v) else p⟩
  else ⟨m.dict ++ [(k, v)]⟩

/-- `spec.loader_state.filename`, `:1082`. -/
def frozenFilename (spec : α) : PyE α := do
  let ls ← O.getattr spec "loader_state"
  O.getattr ls "filename"

/-- `FrozenImporter.create_module(spec)`, `:1077-1088`: `_new_module(spec.name)`, then
`spec.loader_state.filename` (an `AttributeError` from either lookup skips the rest, another
exception propagates) and, when it is true, `module.__file__ = filename`. -/
def frozenCreateModule (spec : α) : PyE (ModRec α) := do
  let n ← O.getattr spec "name"
  let m ← newModuleO O n
  match frozenFilename O spec with
  | .error e => if e.cls = "AttributeError" then pure m else throw e
  | .ok f => if ← O.truthy f then pure (m.set "__file__" f) else pure m

end

/-- `_new_module` (`Lib/importlib/_bootstrap.py:48-49`) and `FrozenImporter.create_module`
(`:1077-1088`), for any object and attribute behaviour:
* `_new_module(name)` raises `TypeError("module() argument 'name' must be str, not T")` for a
  non-`str` name and otherwise gives a module whose `__dict__` is exactly `__name__`, `__doc__`,
  `__package__`, `__loader__`, `__spec__` in that order, `name` and then `None`s;
* `create_module(spec)`: `spec.name` raising propagates; `_new_module`'s `TypeError` propagates;
  reading `spec.loader_state` or its `filename` raising `AttributeError` gives the bare module,
  another exception propagates; a filename `f` gives the module with `__file__ = f` added last
  when `bool(f)` is true, the bare module when false, and `bool(f)`'s exception propagates. -/
def NewModuleRules : Prop :=
  ∀ (α : Type) (O : Ops α) (name spec : α),
    (O.asStr name = none → newModuleO O name =
      .error (.typeError s!"module() argument 'name' must be str, not {clinicTp O name}")) ∧
    (∀ t, O.asStr name = some t → newModuleO O name = .ok ⟨[("__name__", name),
      ("__doc__", O.none), ("__package__", O.none), ("__loader__", O.none),
      ("__spec__", O.none)]⟩) ∧
    (∀ e, O.getattr spec "name" = .error e → frozenCreateModule O spec = .error e) ∧
    ∀ n, O.getattr spec "name" = .ok n →
      (∀ e, newModuleO O n = .error e → frozenCreateModule O spec = .error e) ∧
      ∀ m, newModuleO O n = .ok m →
        let fn := frozenFilename O spec
        (∀ e, fn = .error e → e.cls = "AttributeError" → frozenCreateModule O spec = .ok m) ∧
        (∀ e, fn = .error e → e.cls ≠ "AttributeError" → frozenCreateModule O spec = .error e) ∧
        ∀ f, fn = .ok f →
          (O.truthy f = .ok true → frozenCreateModule O spec = .ok ⟨m.dict ++ [("__file__", f)]⟩) ∧
          (O.truthy f = .ok false → frozenCreateModule O spec = .ok m) ∧
          (∀ e, O.truthy f = .error e → frozenCreateModule O spec = .error e)

theorem newModuleRules_proven : NewModuleRules := by
  intro α O name spec
  refine ⟨fun h => ?_, fun t h => ?_, fun e h => ?_, fun n hn => ⟨fun e he => ?_, fun m hm => ?_⟩⟩
  · simp [newModuleO, h]; rfl
  · simp [newModuleO, h, pure, Except.pure]
  · simp [frozenCreateModule, h, bind, Except.bind]
  · simp [frozenCreateModule, hn, he, bind, Except.bind]
  · have hfresh : m.dict.any (·.1 == "__file__") = false := by
      unfold newModuleO at hm
      cases hs : O.asStr n with
      | none => simp [hs] at hm
      | some t => simp [hs, pure, Except.pure] at hm; subst hm; rfl
    dsimp only
    refine ⟨fun e he hc => ?_, fun e he hc => ?_, fun f hf => ⟨fun ht => ?_, fun ht => ?_, fun e ht => ?_⟩⟩
    · simp only [frozenCreateModule, hn, hm, bind, Except.bind]; rw [he]; simp [hc, pure, Except.pure]
    · simp only [frozenCreateModule, hn, hm, bind, Except.bind]; rw [he]; simp [hc]; rfl
    · simp only [frozenCreateModule, hn, hm, bind, Except.bind]; rw [hf]
      simp [ht, pure, Except.pure, ModRec.set, hfresh]
    · simp only [frozenCreateModule, hn, hm, bind, Except.bind]; rw [hf]
      simp [ht, pure, Except.pure]
    · simp only [frozenCreateModule, hn, hm, bind, Except.bind]; rw [hf]
      simp [ht]

/-! ### `FrozenImporter._resolve_filename`, `get_code`, `is_package` -/

/-- `s.replace('.', sep)`. -/
def replaceDot (s sep : String) : String :=
  String.join (s.toList.map fun c => if c = '.' then sep else c.toString)

/-- `FrozenImporter._resolve_filename(fullname, alias, ispkg)`, `:1022-1045`, for the arguments
its callers pass (`fullname` the `origname` of `_imp.find_frozen`, a `str` or `None`; `alias` a
`str` or `None`; `ispkg` a bool). `stdlib` is `getattr(sys, '_stdlib_dir', None)` (a `str` or
`None`), `sepCache` the class attribute `_SEP` if set, `win32` is `sys.platform == 'win32'`.
Returns `(filename, pkgdir)` and `_SEP` afterwards. -/
def resolveFilename (stdlib : Option String) (sepCache : Option String) (win32 : Bool)
    (fullname : Option String) (alias : Option String) (ispkg : Bool) :
    (Option String × Option String) × Option String :=
  -- :1024-1025
  match fullname, stdlib with
  | none, _ | _, none => ((none, none), sepCache)
  | some f, some sd =>
    if f.isEmpty || sd.isEmpty then ((none, none), sepCache) else
    -- :1026-1029
    let sep := sepCache.getD (if win32 then "\\" else "/")
    -- :1031-1037
    let (f, ispkg) :=
      if some f != alias then
        if f.startsWith "<" then
          let f := String.ofList (f.toList.drop 1)
          ((if !ispkg then f ++ ".__init__" else f), ispkg)
        else (f, false)
      else (f, ispkg)
    -- :1038-1045
    let relfile := replaceDot f sep
    if ispkg then
      let pkgdir := sd ++ sep ++ relfile
      ((some (pkgdir ++ sep ++ "__init__.py"), some pkgdir), some sep)
    else ((some (sd ++ sep ++ relfile ++ ".py"), none), some sep)

/-- `FrozenImporter._resolve_filename`, `Lib/importlib/_bootstrap.py:1022-1045`, for every
`fullname`, `alias`, `ispkg`, `sys._stdlib_dir`, platform and `_SEP` cache:
* `(None, None)` with `_SEP` untouched when `fullname` or `sys._stdlib_dir` is empty or `None`;
* otherwise `_SEP` is the cached one, else `'\\'` on win32 and `'/'` elsewhere, and is cached;
* the name is `fullname` with `.` replaced by `_SEP`: for `fullname == alias` a package gives
  `pkgdir = stdlib/rel` and `filename = pkgdir/__init__.py`, a module `filename = stdlib/rel.py`
  and no `pkgdir`; for a different alias, a `<`-prefixed name drops the `<` and is always
  resolved to an `__init__.py` file (a non-package gets `.__init__` appended, so no `pkgdir`),
  and any other name is resolved as a module. -/
def ResolveFilenameRules : Prop :=
  ∀ (stdlib sepCache : Option String) (win32 : Bool) (fullname alias : Option String) (ispkg : Bool),
    let r := resolveFilename stdlib sepCache win32 fullname alias ispkg
    ((fullname = none ∨ fullname = some "" ∨ stdlib = none ∨ stdlib = some "") →
      r = ((none, none), sepCache)) ∧
    ∀ f sd, fullname = some f → stdlib = some sd → f ≠ "" → sd ≠ "" →
      let sep := sepCache.getD (if win32 then "\\" else "/")
      r.2 = some sep ∧
      (alias = some f → ispkg = true →
        r.1 = (some (sd ++ sep ++ replaceDot f sep ++ sep ++ "__init__.py"),
               some (sd ++ sep ++ replaceDot f sep))) ∧
      (alias = some f → ispkg = false → r.1 = (some (sd ++ sep ++ replaceDot f sep ++ ".py"), none)) ∧
      (alias ≠ some f → ∀ g, f = "<" ++ g → ispkg = true →
        r.1 = (some (sd ++ sep ++ replaceDot g sep ++ sep ++ "__init__.py"),
               some (sd ++ sep ++ replaceDot g sep))) ∧
      (alias ≠ some f → ∀ g, f = "<" ++ g → ispkg = false →
        r.1 = (some (sd ++ sep ++ replaceDot (g ++ ".__init__") sep ++ ".py"), none)) ∧
      (alias ≠ some f → ¬ f.startsWith "<" →
        r.1 = (some (sd ++ sep ++ replaceDot f sep ++ ".py"), none))

theorem resolveFilenameRules_proven : ResolveFilenameRules := by
  intro stdlib sepCache win32 fullname alias ispkg
  dsimp only
  refine ⟨fun h => ?_, fun f sd hf hsd hf0 hsd0 => ?_⟩
  · rcases h with h | h | h | h <;> subst h
    · rfl
    · cases stdlib <;> rfl
    · cases fullname <;> rfl
    · cases fullname with
      | none => rfl
      | some f => simp [resolveFilename]
  · subst hf; subst hsd
    have hfe : f.isEmpty = false := by simpa [String.isEmpty_iff] using hf0
    have hse : sd.isEmpty = false := by simpa [String.isEmpty_iff] using hsd0
    refine ⟨?_, fun ha hp => ?_, fun ha hp => ?_, fun ha g hg hp => ?_, fun ha g hg hp => ?_,
      fun ha hs => ?_⟩
    · cases ispkg <;> by_cases h1 : (some f != alias) = true <;>
        by_cases h2 : f.startsWith "<" = true <;> simp [resolveFilename, hfe, hse, h1, h2]
    · subst ha; subst hp; simp [resolveFilename, hfe, hse, String.append_assoc]
    · subst ha; subst hp; simp [resolveFilename, hfe, hse, String.append_assoc]
    · have hst : f.startsWith "<" = true := by subst hg; simp
      have hdrop : String.ofList (f.toList.drop 1) = g := by subst hg; simp
      have hne : (some f != alias) = true := by
        cases alias with
        | none => rfl
        | some a => simp only [bne_iff_ne, ne_eq]; intro h; exact ha h.symm
      subst hp
      simp only [resolveFilename, hfe, hse, hst, hdrop, hne]
      simp [String.append_assoc]
    · have hst : f.startsWith "<" = true := by subst hg; simp
      have hdrop : String.ofList (f.toList.drop 1) = g := by subst hg; simp
      have hne : (some f != alias) = true := by
        cases alias with
        | none => rfl
        | some a => simp only [bne_iff_ne, ne_eq]; intro h; exact ha h.symm
      subst hp
      simp only [resolveFilename, hfe, hse, hst, hdrop, hne]
      simp [String.append_assoc]
    · have hne : (some f != alias) = true := by
        cases alias with
        | none => rfl
        | some a => simp only [bne_iff_ne, ne_eq]; intro h; exact ha h.symm
      simp [resolveFilename, hfe, hse, hs, hne, String.append_assoc]

section
variable {α : Type} (O : Ops α)

/-- `FrozenImporter.get_code`, `:1097-1101`: `_requires_frozen`, then
`_imp.get_frozen_object(fullname)` (`getObj`, fallible). -/
def frozenGetCode (isFrozen : String → Bool) (getObj : α → PyE α) : α → PyR α α :=
  requiresFrozen O isFrozen fun x => liftR (getObj x)

/-- `FrozenImporter.is_package`, `:1109-1113`: `_requires_frozen`, then
`_imp.is_frozen_package(fullname)` (`isPkg`, fallible). -/
def frozenIsPackage (isFrozen : String → Bool) (isPkg : α → PyE α) : α → PyR α α :=
  requiresFrozen O isFrozen fun x => liftR (isPkg x)

end

/-- `FrozenImporter.get_code` and `is_package`, `Lib/importlib/_bootstrap.py:1097-1113`, for any
object `x`, any `_imp.is_frozen` answer and any `_imp.get_frozen_object` /
`_imp.is_frozen_package` outcome: a non-`str` is the `TypeError` of `_imp.is_frozen`, and the
`_imp` call is never made; a `str` that is not frozen raises `ImportError(repr(x) + " is not a
frozen module", name=x)` without the call; a frozen name gives the call's outcome on `x`
(value or exception). -/
def FrozenMethodsRules : Prop :=
  ∀ (α : Type) (O : Ops α) (isFrozen : String → Bool) (call : α → PyE α) (x : α),
    (O.asStr x = none →
      frozenGetCode O isFrozen call x =
        .error (.exc (.typeError s!"is_frozen() argument must be str, not {clinicTp O x}")) ∧
      frozenIsPackage O isFrozen call x =
        .error (.exc (.typeError s!"is_frozen() argument must be str, not {clinicTp O x}"))) ∧
    (∀ s, O.asStr x = some s → isFrozen s = false →
      let err : PyR α α := match O.repr x with
        | .error e => .error (.exc e)
        | .ok r => .error (.importError (r ++ " is not a frozen module") x)
      frozenGetCode O isFrozen call x = err ∧ frozenIsPackage O isFrozen call x = err) ∧
    (∀ s, O.asStr x = some s → isFrozen s = true →
      frozenGetCode O isFrozen call x = liftR (call x) ∧
      frozenIsPackage O isFrozen call x = liftR (call x))

theorem frozenMethodsRules_proven : FrozenMethodsRules := by
  intro α O isFrozen call x
  refine ⟨fun h => ⟨?_, ?_⟩, fun s h hs => ?_, fun s h hs => ⟨?_, ?_⟩⟩
  · simp [frozenGetCode, requiresFrozen, h]; rfl
  · simp [frozenIsPackage, requiresFrozen, h]; rfl
  · dsimp only
    simp only [frozenGetCode, frozenIsPackage, requiresFrozen, h, hs, notModule, liftR]
    cases O.repr x <;> simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
  · simp [frozenGetCode, requiresFrozen, h, hs]
  · simp [frozenIsPackage, requiresFrozen, h, hs]

/-! ### Lock reprs -/

/-- `_ModuleLock.__repr__` and `_DummyModuleLock.__repr__`, `:388-389` and `:409-410`:
`f'{cls}({self.name!r}) at {id(self)}'`; `repr(name)` may raise; `id(self)` is `idv`. -/
def lockRepr {α : Type} (O : Ops α) (cls : String) (name : α) (idv : Nat) : PyE String := do
  let r ← O.repr name
  pure (cls ++ "(" ++ r ++ ") at " ++ toString idv)

/-- The two lock reprs, for any name object and any id: `repr(name)`'s exception propagates,
otherwise the text is `_ModuleLock(R) at ID` / `_DummyModuleLock(R) at ID` with `R = repr(name)`
and `ID` the decimal `id(self)`. -/
def LockReprRules : Prop :=
  ∀ (α : Type) (O : Ops α) (name : α) (idv : Nat),
    (∀ e, O.repr name = .error e →
      lockRepr O "_ModuleLock" name idv = .error e ∧ lockRepr O "_DummyModuleLock" name idv = .error e) ∧
    (∀ r, O.repr name = .ok r →
      lockRepr O "_ModuleLock" name idv = .ok ("_ModuleLock(" ++ r ++ ") at " ++ toString idv) ∧
      lockRepr O "_DummyModuleLock" name idv = .ok ("_DummyModuleLock(" ++ r ++ ") at " ++ toString idv))

theorem lockReprRules_proven : LockReprRules := by
  intro α O name idv
  refine ⟨fun e h => ?_, fun r h => ?_⟩ <;> simp [lockRepr, h, bind, Except.bind, pure, Except.pure]

end PyLean.ImportSys.Spec
