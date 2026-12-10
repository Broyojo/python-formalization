import PyLean.ImportSys.Util
import PyLean.ImportSys.Resolve

/-!
Properties of `importlib.util.resolve_name`, `find_spec`, `_find_spec_from_path`,
`importlib.import_module` and `importlib.machinery.__getattr__` (`ImportSys/Util.lean`).
-/

namespace PyLean.ImportSys

theorem leadingDots_zero {l : List Char} (h : l.head? ≠ some '.') : leadingDots l = 0 := by
  cases l with
  | nil => rfl
  | cons c cs =>
    have : c ≠ '.' := fun hc => h (by simp [hc])
    simp [leadingDots, this]

theorem leadingDots_rep (k : Nat) (rest : List Char) (h : rest.head? ≠ some '.') :
    leadingDots (List.replicate k '.' ++ rest) = k := by
  induction k with
  | zero => simpa using leadingDots_zero h
  | succ k ih => simp [List.replicate_succ, leadingDots, ih]

theorem drop_rep (k : Nat) (rest : List Char) :
    (List.replicate k '.' ++ rest).drop k = rest := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

theorem leadingDots_pos {l : List Char} (h : l.head? = some '.') : 1 ≤ leadingDots l := by
  cases l with
  | nil => simp at h
  | cons c cs => simp at h; subst h; simp [leadingDots]

theorem startsDot_iff (n : String) : startsDot n = true ↔ n.toList.head? = some '.' := by
  simp [startsDot]

/-! ### `resolve_name` -/

/-- `importlib.util.resolve_name(name, package)`, `Lib/importlib/util.py:23-35`, for every name
and package value. Branches of the body:
* `name.startswith('.')` (`:25`): a non-`str` name has no `startswith`: `AttributeError`
  (clause 1);
* not relative: `name` returned unchanged, nothing else read (clause 2);
* relative with `not package` (`:27-29`): `ImportError('no package specified for ' + repr(name) +
  ' (required for relative module names)')` without a `name` attribute (clause 3);
* the loop `:30-34` counts the leading dots, and `_resolve_name(name[level:], package, level)`
  (`:35`) needs `package.rsplit`: a true non-`str` package raises `AttributeError` (clause 4);
* for a `str` package: `level` is exactly the number of leading dots, however many (no bound:
  a `str` of more than `2**31` dots is a valid argument), and the rest of the name is passed on,
  so the result is `_resolve_name(rest, package, level)` (`Lib/importlib/_bootstrap.py:1131-1137`,
  `resolveName`): the same heap, warnings, absolute name or exception (clause 5). A count that
  stops or wraps at any bound gives a different `level` for some name, and `resolveName` tells
  levels apart for a package with enough dots, so it fails this clause;
* twin, separately: when `level <= INT_MAX` (C's `level` is an `int`), that is also C's
  `resolve_name` tail (`Python/import.c:3872-3898`, `resolveTail`) for the same rest and level
  (clause 6);
* one leading dot and a non-empty rest: `package + '.' + rest` (clause 7, the docs' example
  `resolve_name('.b', 'a')`). -/
def UtilResolveNameRules : Prop :=
  ∀ (name package : Val) (h : Heap),
    ((∀ n, name ≠ .str n) → utilResolveName name package h = ⟨h, [], .error (noAttr name "startswith")⟩) ∧
    (∀ n, name = .str n → startsDot n = false → utilResolveName name package h = ⟨h, [], .ok n⟩) ∧
    (∀ n, name = .str n → startsDot n = true → package.truthy = false →
      utilResolveName name package h = ⟨h, [], .error (.importError
        s!"no package specified for {reprStr n} (required for relative module names)")⟩) ∧
    (∀ n, name = .str n → startsDot n = true → package.truthy = true → (∀ p, package ≠ .str p) →
      utilResolveName name package h = ⟨h, [], .error (noAttr package "rsplit")⟩) ∧
    (∀ (n rest p : String) (k : Nat), n.toList = List.replicate (k + 1) '.' ++ rest.toList →
      startsDot rest = false → p ≠ "" →
      utilResolveName (.str n) (.str p) h = resolveName rest p (k + 1) h) ∧
    (∀ (n rest p : String) (k : Nat), n.toList = List.replicate (k + 1) '.' ++ rest.toList →
      startsDot rest = false → p ≠ "" → (k + 1 : Int) ≤ intMax →
      utilResolveName (.str n) (.str p) h = resolveTail rest p (k + 1) h) ∧
    (∀ (n rest p : String), n.toList = '.' :: rest.toList → startsDot rest = false → rest ≠ "" →
      p ≠ "" → utilResolveName (.str n) (.str p) h = ⟨h, [], .ok (p ++ "." ++ rest)⟩)

theorem utilResolve_rel (n rest p : String) (k : Nat) (h : Heap)
    (hn : n.toList = List.replicate (k + 1) '.' ++ rest.toList) (hr : startsDot rest = false)
    (hpe : p ≠ "") :
    utilResolveName (.str n) (.str p) h = resolveName rest p (k + 1) h := by
  have hr' : rest.toList.head? ≠ some '.' := by simpa [startsDot] using hr
  have hs : startsDot n = true := by simp [startsDot, hn, List.replicate_succ]
  have hl : leadingDots n.toList = k + 1 := by rw [hn]; exact leadingDots_rep _ _ hr'
  have hd : dropChars n (k + 1) = rest := by
    simp only [dropChars, hn, drop_rep, String.ofList_toList]
  simp [utilResolveName, hs, Val.truthy, hpe, hl, hd]

theorem utilResolveNameRules_proven : UtilResolveNameRules := by
  intro name package h
  refine ⟨fun hn => ?_, fun n hn hs => ?_, fun n hn hs ht => ?_, fun n hn hs ht hp => ?_,
    fun n rest p k hk hr hpe => utilResolve_rel n rest p k h hk hr hpe,
    fun n rest p k hk hr hpe hmax => ?_, fun n rest p hk hr hre hpe => ?_⟩
  · cases name with
    | str n => exact absurd rfl (hn n)
    | _ => rfl
  · subst hn; simp [utilResolveName, hs]
  · subst hn; simp [utilResolveName, hs, ht]
  · subst hn
    cases package with
    | str p => exact absurd rfl (hp p)
    | _ => simp_all [utilResolveName, Val.truthy, noAttr]
  · rw [utilResolve_rel n rest p k h hk hr hpe]
    have := resolveNameTwins_proven rest p (k + 1) (by omega) hmax hpe
    rw [this]
  · have hk' : n.toList = List.replicate (0 + 1) '.' ++ rest.toList := by simpa using hk
    rw [utilResolve_rel n rest p 0 h hk' hr hpe]
    have hre' : rest.isEmpty = false := by simpa [String.isEmpty_iff] using hre
    simp [resolveName, rsplitChar, ssizeMax, hre']

/-! ### `find_spec` and `_find_spec_from_path` -/

/-- `importlib.util._find_spec_from_path(name, path)`, `Lib/importlib/util.py:38-66`, for every
heap and every finder behaviour. Branches:
* `name not in sys.modules` (`:53-54`): exactly `_find_spec(name, path)` (`findSpec`) from the
  same heap (clause 1);
* `sys.modules[name]` is `None` (`:57-58`): `None`, nothing changed (clause 2);
* `module.__spec__` missing (`:59-62`): `ValueError(name + '.__spec__ is not set')` (clause 3);
* `__spec__` is `None` (`:64-65`): `ValueError(name + '.__spec__ is None')` (clause 4);
* otherwise that spec, nothing changed and no finder called (clause 5). -/
def FindSpecFromPathRules : Prop :=
  ∀ (env : Env) (name : String) (path : Option Nat) (h : Heap),
    let r := findSpecFromPath env name path h
    (h.get? name = none → r = findSpec env name path h) ∧
    (h.get? name = some none → r = ⟨h, [], .ok none⟩) ∧
    (∀ m, h.get? name = some (some m) → (h.mod m).spec = .absent →
      r = ⟨h, [], .error (.valueError s!"{name}.__spec__ is not set")⟩) ∧
    (∀ m, h.get? name = some (some m) → (h.mod m).spec = .none →
      r = ⟨h, [], .error (.valueError s!"{name}.__spec__ is None")⟩) ∧
    (∀ m s, h.get? name = some (some m) → (h.mod m).spec = .spec s → r = ⟨h, [], .ok (some s)⟩)

theorem findSpecFromPathRules_proven : FindSpecFromPathRules := by
  intro env name path h
  refine ⟨fun hg => ?_, fun hg => ?_, fun m hg hs => ?_, fun m hg hs => ?_, fun m s hg hs => ?_⟩
  · simp [findSpecFromPath, getH_bind, hg]
  · simp [findSpecFromPath, getH_bind, hg, specOfEntry]
  all_goals simp [findSpecFromPath, getH_bind, hg, specOfEntry, hs]

/-- The parent-import outcome `find_spec` continues from (`util.py:90-96`): `r` is the outcome of
`__import__(parent_name, fromlist=['__path__'])`. -/
def parentStep (env : Env) (fullname parentName : String) (r : Res (Option Nat)) : Res (Option Nat) :=
  match r.val with
  | .error e => ⟨r.heap, r.warns, .error e⟩
  | .ok v =>
    let has := match v with | some pm => (r.heap.mod pm).path | none => false
    if has then
      let r2 := findSpec env fullname v r.heap
      ⟨r2.heap, r.warns ++ r2.warns, r2.val⟩
    else ⟨r.heap, r.warns, .error (.notFound
      s!"__path__ attribute not found on {reprStr parentName} while trying to find {reprStr fullname}"
      fullname)⟩

/-- `importlib.util.find_spec(name, package=None)`, `Lib/importlib/util.py:69-111`, for every
heap, finder and loader behaviour and every name and package value. Branches:
* `name.startswith('.')` (`:86`) on a non-`str` name: `AttributeError` (clause 1);
* a relative name goes through `resolve_name` (`:86`), whose exception propagates unchanged
  (clause 2: e.g. the `ImportError` for a false package); with `fullname` its result (or the
  name itself when not relative):
* `fullname` in `sys.modules` (`:100-111`): `None` for a `None` entry (clause 3), a missing or
  `None` `__spec__` raises `ValueError` naming `name` as given, so a relative name keeps its dots
  in the message (clauses 4-5), otherwise that spec (clause 6), without calling any finder or
  import;
* not in `sys.modules` and no dot (`:88-89, 97-99`): exactly `_find_spec(fullname, None)`
  (clause 7);
* not in `sys.modules`, with a parent (`:89-96`): the parent is imported with
  `builtins.__import__(parent_name, fromlist=['__path__'])` (`builtinsImport`); its exception
  propagates; a result without `__path__` (or `None`) raises `ModuleNotFoundError("__path__
  attribute not found on " + repr(parent) + " while trying to find " + repr(fullname),
  name=fullname)`; otherwise `_find_spec(fullname, parent.__path__)` from the heap the import left
  (clause 8, `parentStep`);
* twin: for an absolute name that has no dot or is already in `sys.modules`, `find_spec(name)` is
  `_find_spec_from_path(name)` (clause 9: they differ only in importing the parent). -/
def UtilFindSpecRules : Prop :=
  ∀ (env : Env) (fuel : Nat) (name package : Val) (h : Heap),
    let r := utilFindSpec env fuel name package h
    ((∀ n, name ≠ .str n) → r = ⟨h, [], .error (noAttr name "startswith")⟩) ∧
    (∀ n h' w e, name = .str n → startsDot n = true →
      utilResolveName name package h = ⟨h', w, .error e⟩ → r = ⟨h', w, .error e⟩) ∧
    (∀ n fullname, name = .str n →
      (if startsDot n then utilResolveName name package h = ⟨h, [], .ok fullname⟩
       else fullname = n) →
      (h.get? fullname = some none → r = ⟨h, [], .ok none⟩) ∧
      (∀ m, h.get? fullname = some (some m) → (h.mod m).spec = .absent →
        r = ⟨h, [], .error (.valueError s!"{n}.__spec__ is not set")⟩) ∧
      (∀ m, h.get? fullname = some (some m) → (h.mod m).spec = .none →
        r = ⟨h, [], .error (.valueError s!"{n}.__spec__ is None")⟩) ∧
      (∀ m s, h.get? fullname = some (some m) → (h.mod m).spec = .spec s →
        r = ⟨h, [], .ok (some s)⟩) ∧
      (h.get? fullname = none → rpartition0 fullname = "" → r = findSpec env fullname none h) ∧
      (h.get? fullname = none → rpartition0 fullname ≠ "" →
        r = parentStep env fullname (rpartition0 fullname)
          (builtinsImport env fuel (.str (rpartition0 fullname)) .absent (some [.str "__path__"]) 0 h))) ∧
    (∀ n, name = .str n → startsDot n = false → (rpartition0 n = "" ∨ h.get? n ≠ none) →
      r = findSpecFromPath env n none h)

/-- The rest of `find_spec` after `fullname` (`:87-111`). -/
def utilFindSpecTail (env : Env) (fuel : Nat) (n fullname : String) : M (Option Nat) := do
  match (← getH).get? fullname with
  | none =>
    let parentName := rpartition0 fullname
    let path ← if parentName.isEmpty then pure none else do
      let parent ← builtinsImport env fuel (.str parentName) .absent (some [.str "__path__"]) 0
      parentPath parentName fullname parent
    findSpec env fullname path
  | some v => specOfEntry n v

theorem utilFindSpec_str (env : Env) (fuel : Nat) (n : String) (package : Val) (h : Heap)
    (fullname : String)
    (hf : (if startsDot n then utilResolveName (.str n) package h = ⟨h, [], .ok fullname⟩
       else fullname = n)) :
    utilFindSpec env fuel (.str n) package h = utilFindSpecTail env fuel n fullname h := by
  by_cases hs : startsDot n
  · rw [if_pos hs] at hf
    simp only [utilFindSpec]
    rw [pure_bind, if_pos hs, bind_apply, hf]
    simp only [List.nil_append]
    rfl
  · rw [if_neg hs] at hf
    subst hf
    simp only [utilFindSpec]
    rw [pure_bind, if_neg hs, pure_bind]
    rfl

theorem utilFindSpecRules_proven : UtilFindSpecRules := by
  intro env fuel name package h
  dsimp only
  refine ⟨fun hn => ?_, fun n h' w e hn hs hr => ?_, fun n fullname hn hf => ?_,
    fun n hn hs hc => ?_⟩
  · cases name with
    | str n => exact absurd rfl (hn n)
    | _ => rfl
  · subst hn
    simp only [utilFindSpec]
    rw [pure_bind, if_pos hs, bind_apply, hr]
  · subst hn
    rw [utilFindSpec_str env fuel n package h fullname hf]
    refine ⟨fun hg => ?_, fun m hg hsp => ?_, fun m hg hsp => ?_, fun m s hg hsp => ?_,
      fun hg hp => ?_, fun hg hp => ?_⟩
    · simp [utilFindSpecTail, getH_bind, hg, specOfEntry]
    · simp [utilFindSpecTail, getH_bind, hg, specOfEntry, hsp]
    · simp [utilFindSpecTail, getH_bind, hg, specOfEntry, hsp]
    · simp [utilFindSpecTail, getH_bind, hg, specOfEntry, hsp]
    · simp [utilFindSpecTail, getH_bind, hg, hp, pure_bind]
    · have hp' : (rpartition0 fullname).isEmpty = false := by simpa [String.isEmpty_iff] using hp
      simp only [utilFindSpecTail]
      rw [getH_bind]
      simp only [hg, hp', Bool.false_eq_true, if_false]
      rw [bind_apply]
      rcases hb : builtinsImport env fuel (.str (rpartition0 fullname)) .absent
        (some [.str "__path__"]) 0 h with ⟨h1, w1, v1⟩
      cases v1 with
      | error e => simp [parentStep]
      | ok v =>
        simp only [parentStep]
        rw [bind_apply]
        simp only [parentPath]
        rw [getH_bind]
        cases v with
        | none => simp
        | some pm =>
          by_cases hpm : (h1.mod pm).path = true
          · simp [hpm]
          · simp [hpm]
  · subst hn
    rw [utilFindSpec_str env fuel n package h n (by simp [hs])]
    simp only [findSpecFromPath, utilFindSpecTail]
    rw [getH_bind, getH_bind]
    rcases hc with hc | hc
    · cases hg : h.get? n with
      | none =>
        have : (rpartition0 n).isEmpty = true := by simp [hc]
        simp [this, pure_bind]
      | some v => rfl
    · cases hg : h.get? n with
      | none => exact absurd hg hc
      | some v => rfl

/-! ### `import_module` -/

/-- `importlib.import_module(name, package=None)`, `Lib/importlib/__init__.py:71-88`, for every
heap, finder and loader behaviour and every name and package value. Branches:
* `name.startswith('.')` (`:80`) on a non-`str` name: `AttributeError` (clause 1);
* relative with `not package` (`:81-83`): `TypeError("the 'package' argument is required to
  perform a relative import for " + repr(name))`, nothing changed (clause 2);
* absolute (`level` 0): `_gcd_import(name, package, 0)`, so `''` raises
  `ValueError('Empty module name')` (clause 3) and any other name is exactly
  `_find_and_load(name, _gcd_import)` from the same heap, whatever `package` is (clause 4);
* relative with a true non-`str` package: `_sanity_check`'s `TypeError('__package__ not set to a
  string')` (clause 5);
* relative with a `str` package: `level` is the number of leading dots (`:84-87`) and the result
  is `_resolve_name(name[level:], package, level)` followed by `_find_and_load` of that name
  (clause 6);
* twin (the docs: the relative name is resolved against `package`): whenever
  `importlib.util.resolve_name(name, package)` gives an absolute name `a` (non-empty, no leading
  dot), `import_module(name, package)` behaves exactly as `import_module(a)`: same heap,
  warnings, value or exception (clause 7). -/
def ImportModuleRules : Prop :=
  ∀ (env : Env) (fuel : Nat) (name package : Val) (h : Heap),
    let r := importModule env fuel name package h
    ((∀ n, name ≠ .str n) → r = ⟨h, [], .error (noAttr name "startswith")⟩) ∧
    (∀ n, name = .str n → startsDot n = true → package.truthy = false →
      r = ⟨h, [], .error (.typeError
        s!"the 'package' argument is required to perform a relative import for {reprStr n}")⟩) ∧
    (name = .str "" → r = ⟨h, [], .error (.valueError "Empty module name")⟩) ∧
    (∀ n, name = .str n → startsDot n = false → n ≠ "" →
      r = findAndLoad env (pyKnot env fuel) retryFuel n h) ∧
    (∀ n, name = .str n → startsDot n = true → package.truthy = true → (∀ p, package ≠ .str p) →
      r = ⟨h, [], .error (.typeError "__package__ not set to a string")⟩) ∧
    (∀ n p, name = .str n → startsDot n = true → package = .str p → p ≠ "" →
      r = (resolveName (dropChars n (leadingDots n.toList)) p (leadingDots n.toList) >>=
            findAndLoad env (pyKnot env fuel) retryFuel) h) ∧
    (∀ n p a, name = .str n → package = .str p → startsDot n = true →
      utilResolveName name package h = ⟨h, [], .ok a⟩ → a ≠ "" → startsDot a = false →
      r = importModule env fuel (.str a) .none h)

theorem importModule_abs (env : Env) (fuel : Nat) (n : String) (package : Val) (h : Heap)
    (hs : startsDot n = false) :
    importModule env fuel (.str n) package h = gcdImport env (pyKnot env fuel) (.str n) package 0 h := by
  have hd : dropChars n 0 = n := by simp [dropChars]
  simp only [importModule]
  rw [pure_bind, if_neg (by simp [hs]), pure_bind, hd]
  rfl

theorem gcdImport_abs (env : Env) (imp : ImportFn) (n : String) (package : Val) (h : Heap)
    (hn : n ≠ "") : gcdImport env imp (.str n) package 0 h = findAndLoad env imp retryFuel n h := by
  have : (Val.str n == Val.str "") = false := by simpa using hn
  simp [gcdImport, sanityCheck, bind_apply, this]

theorem importModule_rel (env : Env) (fuel : Nat) (n p : String) (h : Heap)
    (hs : startsDot n = true) (hp : p ≠ "") :
    importModule env fuel (.str n) (.str p) h =
      (resolveName (dropChars n (leadingDots n.toList)) p (leadingDots n.toList) >>=
        findAndLoad env (pyKnot env fuel) retryFuel) h := by
  have hL := leadingDots_pos ((startsDot_iff n).mp hs)
  have ht : (Val.str p).truthy = true := by simpa [Val.truthy] using hp
  simp only [importModule]
  rw [pure_bind, if_pos hs]
  simp only [ht, Bool.not_true, Bool.false_eq_true, if_false]
  rw [pure_bind]
  have h1 : ¬ ((leadingDots n.toList : Int) < 0) := by omega
  have h2 : ((leadingDots n.toList : Int) > 0) := by omega
  have h3 : ((leadingDots n.toList : Int) == 0) = false := by simp; omega
  have hpe : p.isEmpty = false := by simpa [String.isEmpty_iff] using hp
  have h4 : 0 < leadingDots n.toList := by omega
  simp only [gcdImport, sanityCheck]
  simp [bind_apply, h1, h3, hpe, h4]

theorem importModuleRules_proven : ImportModuleRules := by
  intro env fuel name package h
  dsimp only
  refine ⟨fun hn => ?_, fun n hn hs ht => ?_, fun hn => ?_, fun n hn hs hne => ?_,
    fun n hn hs ht hp => ?_, fun n p hn hs hp hpe => ?_, fun n p a hn hp hs hr ha has => ?_⟩
  · cases name with
    | str n => exact absurd rfl (hn n)
    | _ => rfl
  · subst hn
    simp only [importModule]
    rw [pure_bind, if_pos hs]
    simp only [ht, Bool.not_false, if_true]
    rw [raise_bind]; rfl
  · subst hn
    rw [importModule_abs env fuel "" package h (by simp [startsDot])]
    simp [gcdImport, sanityCheck, bind_apply]
  · subst hn
    rw [importModule_abs env fuel n package h hs, gcdImport_abs _ _ _ _ _ hne]
  · subst hn
    have hL := leadingDots_pos ((startsDot_iff n).mp hs)
    simp only [importModule]
    rw [pure_bind, if_pos hs]
    simp only [ht, Bool.not_true, Bool.false_eq_true, if_false]
    rw [pure_bind]
    have h1 : ¬ ((leadingDots n.toList : Int) < 0) := by omega
    have h2 : ((leadingDots n.toList : Int) > 0) := by omega
    have h4 : 0 < leadingDots n.toList := by omega
    cases package with
    | str p => exact absurd rfl (hp p)
    | none => simp [Val.truthy] at ht
    | _ => simp [gcdImport, sanityCheck, bind_apply, h1, h4]
  · subst hn hp
    exact importModule_rel env fuel n p h hs hpe
  · subst hn hp
    have hpe : p ≠ "" := by
      intro hpe; subst hpe
      simp [utilResolveName, hs, Val.truthy] at hr
    rw [importModule_rel env fuel n p h hs hpe, importModule_abs env fuel a .none h has,
      gcdImport_abs _ _ _ _ _ ha]
    have hr' : resolveName (dropChars n (leadingDots n.toList)) p (leadingDots n.toList) h =
        ⟨h, [], .ok a⟩ := by
      have ht : (Val.str p).truthy = true := by simpa [Val.truthy] using hpe
      simpa [utilResolveName, hs, ht] using hr
    rw [bind_apply, hr']
    simp

/-! ### `importlib.machinery.__getattr__` -/

/-- `importlib.machinery.__getattr__(name)`, `Lib/importlib/machinery.py:35-51`, for every name
value. Branches: `'DEBUG_BYTECODE_SUFFIXES'` (`:38-43`) emits one `DeprecationWarning` with the
message of `:39-41` and returns the object `_bootstrap_external.DEBUG_BYTECODE_SUFFIXES`
(clause 1); `'OPTIMIZED_BYTECODE_SUFFIXES'` (`:44-49`) likewise with its own message and object
(clause 2); any other value raises `AttributeError("module 'importlib.machinery' has no attribute
" + repr(name))` without a warning (clause 3). Nothing else changes. -/
def MachineryGetattrRules : Prop :=
  ∀ (name : Val) (h : Heap),
    (name = .str "DEBUG_BYTECODE_SUFFIXES" →
      machineryGetattr name h = ⟨h, [("DeprecationWarning",
        "importlib.machinery.DEBUG_BYTECODE_SUFFIXES is deprecated; use importlib.machinery.BYTECODE_SUFFIXES instead.")],
        .ok .debug⟩) ∧
    (name = .str "OPTIMIZED_BYTECODE_SUFFIXES" →
      machineryGetattr name h = ⟨h, [("DeprecationWarning",
        "importlib.machinery.OPTIMIZED_BYTECODE_SUFFIXES is deprecated; use importlib.machinery.BYTECODE_SUFFIXES instead.")],
        .ok .optimized⟩) ∧
    (name ≠ .str "DEBUG_BYTECODE_SUFFIXES" → name ≠ .str "OPTIMIZED_BYTECODE_SUFFIXES" →
      machineryGetattr name h =
        ⟨h, [], .error (.attrError s!"module 'importlib.machinery' has no attribute {name.repr}")⟩)

theorem machineryGetattrRules_proven : MachineryGetattrRules := by
  intro name h
  refine ⟨fun hn => ?_, fun hn => ?_, fun h1 h2 => ?_⟩
  · subst hn; simp [machineryGetattr, machDebugMsg, bind_apply]
  · subst hn; simp [machineryGetattr, machOptMsg, bind_apply]
  · simp [machineryGetattr, h1, h2]

end PyLean.ImportSys
