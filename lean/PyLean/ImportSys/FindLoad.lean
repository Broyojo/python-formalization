import PyLean.ImportSys.FindSpec
import PyLean.ImportSys.Load

/-!
`_find_and_load` and `_find_and_load_unlocked` (`Lib/importlib/_bootstrap.py:1205-1374`, CPython
3.15.2, with `lazy_submodule`), `_resolve_parents`, and C's `import_ensure_initialized`.
-/

namespace PyLean.ImportSys

/-- The `ModuleNotFoundError` for a submodule of a non-package, `:1228-1229`. -/
def notAPackage (name parent : String) : Exc :=
  .notFound s!"{errMsgPrefix}{reprStr name}; {reprStr parent} is not a package" name

theorem isInitializing_none (h : Heap) : isInitializing h none = false := rfl

theorem findAndLoadL_none_entry (env : Env) (imp : ImportFn) (lazy : Bool) (fuel : Nat)
    (name : String) (h : Heap) (hn : h.get? name = some none) :
    findAndLoadL env imp lazy (fuel + 1) name h =
      ⟨h, [], .error (.notFound s!"import of {name} halted; None in sys.modules" name)⟩ := by
  simp only [findAndLoadL, getH_bind]
  rw [hn]
  simp [isInitializing, getH_bind, hn, findAndLoadFinish]

theorem findAndLoadL_not_pkg (env : Env) (imp : ImportFn) (lazy : Bool) (fuel : Nat)
    (name : String) (h : Heap) (hp : (rpartition0 name).isEmpty = false)
    (hn : h.get? name = none) (pv : Option Nat) (hpv : h.get? (rpartition0 name) = some pv)
    (hi : isInitializing h pv = false) (hpath : ∀ pm, pv = some pm → (h.mod pm).path = false) :
    findAndLoadL env imp lazy (fuel + 1) name h =
      if lazy then ⟨h, [], .ok none⟩
      else ⟨h, [], .error (notAPackage name (rpartition0 name))⟩ := by
  have hc : h.contains (rpartition0 name) = true := by simp [Heap.contains, hpv]
  simp only [findAndLoadL, resolveParents, findAndLoadUnlocked, unlockedParent, sysModulesItem]
  simp only [bind_assoc', getH_bind, hn, hpv, hp, hc, hi, Option.isNone_none, Option.isNone_some,
    Option.isSome_none, Option.join_some, Bool.true_or, Bool.or_false, Bool.not_false,
    Bool.not_true, Bool.false_eq_true, if_true, if_false, pure_bind]
  cases pv with
  | none => cases lazy <;> simp [notAPackage, getH_bind, raise_bind, pure_bind]
  | some pm =>
    have hpp := hpath pm rfl
    cases lazy <;> simp [notAPackage, getH_bind, hpp, raise_bind, pure_bind]

theorem findAndLoadL_parent_raises (env : Env) (imp : ImportFn) (lazy : Bool) (fuel : Nat)
    (name : String) (h h1 : Heap) (w1 : List Warn) (e : Exc)
    (hp : (rpartition0 name).isEmpty = false) (hn : h.get? name = none)
    (hpv : h.get? (rpartition0 name) = none) (he : imp (rpartition0 name) h = ⟨h1, w1, .error e⟩) :
    findAndLoadL env imp lazy (fuel + 1) name h = ⟨h1, w1, .error e⟩ := by
  simp only [findAndLoadL, getH_bind, hn, Option.isNone_none, Bool.true_or, if_true,
    Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, resolveParents, hp,
    Bool.not_false, bind_assoc']
  simp only [getH_bind, hpv, Option.isNone_none, Bool.true_or, if_true]
  rw [bind_apply, discard_apply, he]

theorem findAndLoadL_top_declined (env : Env) (imp : ImportFn) (lazy : Bool) (fuel : Nat)
    (name : String) (h : Heap) (hp : (rpartition0 name).isEmpty = true) (hn : h.get? name = none)
    (mp : List Nat) (hmp : env.metaPath = some mp) (h1 : Heap) (w1 : List Warn)
    (hd : Declines env name none mp h h1 w1) :
    findAndLoadL env imp lazy (fuel + 1) name h =
      if lazy then ⟨h1, emptyWarn mp ++ w1, .ok none⟩
      else ⟨h1, emptyWarn mp ++ w1, .error (.notFound s!"{errMsgPrefix}{reprStr name}" name)⟩ := by
  have hfs := (findSpecOrder_proven env name none h).2 mp hmp |>.2 h1 w1 hd
  simp only [findAndLoadL, getH_bind, hn, Option.isNone_none, Bool.true_or, if_true,
    Option.isSome_none, Bool.false_eq_true, if_false, pure_bind, resolveParents, hp,
    Bool.not_true, bind_assoc']
  simp only [getH_bind, hn, Option.isNone_none, if_true, findAndLoadUnlocked, hp, pure_bind,
    unlockedLoad]
  rw [bind_apply, hfs]
  cases lazy <;> simp

/-- `_find_and_load(name, import_, lazy_submodule=lazy)`, `Lib/importlib/_bootstrap.py:1302-1370`,
through `_resolve_parents` and `_find_and_load_unlocked` (`:1205-1299`), on the rules the
reference "The import system" states (5.3.1, 5.4.5) and the `lazy_submodule` flag of 3.15
(`_find_and_load_lazy_submodule`, `:1373-1374`), for any fallible `import_` callback and meta
path:
* a `None` entry in `sys.modules` raises `ModuleNotFoundError('import of NAME halted; None in
  sys.modules')`, lazy or not, changing nothing;
* when the parent package is in `sys.modules` and not initializing but is `None` or has no
  `__path__`, nothing is imported or asked: a lazy submodule gives `None`, otherwise
  `ModuleNotFoundError("No module named 'P.C'; 'P' is not a package", name='P.C')`;
* a missing parent is imported first, and its exception propagates;
* a top-level name every finder declines gives `None` when lazy, otherwise
  `ModuleNotFoundError("No module named 'NAME'")`;
* `_find_and_load_lazy_submodule(name, import_)` is the lazy form: `None` for a submodule of a
  non-package. -/
def FindAndLoadRules : Prop :=
  ∀ (env : Env) (imp : ImportFn) (lazy : Bool) (fuel : Nat) (name : String) (h : Heap),
    (h.get? name = some none → findAndLoadL env imp lazy (fuel + 1) name h =
      ⟨h, [], .error (.notFound s!"import of {name} halted; None in sys.modules" name)⟩) ∧
    ((rpartition0 name).isEmpty = false → h.get? name = none →
      (∀ pv, h.get? (rpartition0 name) = some pv → isInitializing h pv = false →
        (∀ pm, pv = some pm → (h.mod pm).path = false) →
        findAndLoadL env imp lazy (fuel + 1) name h =
          if lazy then ⟨h, [], .ok none⟩
          else ⟨h, [], .error (notAPackage name (rpartition0 name))⟩) ∧
      (h.get? (rpartition0 name) = none → ∀ h1 w1 e,
        imp (rpartition0 name) h = ⟨h1, w1, .error e⟩ →
        findAndLoadL env imp lazy (fuel + 1) name h = ⟨h1, w1, .error e⟩)) ∧
    ((rpartition0 name).isEmpty = true → h.get? name = none → ∀ mp h1 w1,
      env.metaPath = some mp → Declines env name none mp h h1 w1 →
      findAndLoadL env imp lazy (fuel + 1) name h =
        if lazy then ⟨h1, emptyWarn mp ++ w1, .ok none⟩
        else ⟨h1, emptyWarn mp ++ w1, .error (.notFound s!"{errMsgPrefix}{reprStr name}" name)⟩) ∧
    ((rpartition0 name).isEmpty = false → h.get? name = none → ∀ pv,
      h.get? (rpartition0 name) = some pv → isInitializing h pv = false →
      (∀ pm, pv = some pm → (h.mod pm).path = false) →
      findAndLoadLazySubmodule env imp name h = ⟨h, [], .ok none⟩)

theorem findAndLoadRules_proven : FindAndLoadRules := by
  intro env imp lazy fuel name h
  refine ⟨findAndLoadL_none_entry env imp lazy fuel name h, fun hp hn => ⟨?_, ?_⟩, ?_,
    fun hp hn pv hpv hi hpath => ?_⟩
  · intro pv hpv hi hpath
    exact findAndLoadL_not_pkg env imp lazy fuel name h hp hn pv hpv hi hpath
  · intro hpv h1 w1 e he
    exact findAndLoadL_parent_raises env imp lazy fuel name h h1 w1 e hp hn hpv he
  · intro hp hn mp h1 w1 hmp hd
    exact findAndLoadL_top_declined env imp lazy fuel name h hp hn mp hmp h1 w1 hd

  · have := findAndLoadL_not_pkg env imp true 1 name h hp hn pv hpv hi hpath
    simpa [findAndLoadLazySubmodule, retryFuel] using this

end PyLean.ImportSys
