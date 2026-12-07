import PyLean.ImportSys.MLemmas

/-!
The module cache: a name already in `sys.modules`. `_find_and_load` and C's fast path
(`importCGetOrLoad`, `PyImport_GetModule`) return the cached module without calling anything and
without changing state; a `None` entry stops `_find_and_load` with `ModuleNotFoundError`, while
`PyImport_GetModule` hands the `None` back.
-/

namespace PyLean.ImportSys

theorem findAndLoad_hit (env : Env) (imp : ImportFn) (fuel : Nat) (name : String) (h : Heap)
    (m : Nat) (hm : h.get? name = some (some m)) :
    findAndLoad env imp (fuel + 1) name h = ⟨h, [], .ok (some m)⟩ := by
  simp only [findAndLoad, findAndLoadL, getH_bind]
  rw [hm]
  by_cases hi : isInitializing h (some m) = true
  · simp [hi, getH_bind, hm, findAndLoadFinish, bind_apply]
  · simp [hi, getH_bind, hm, findAndLoadFinish]

theorem findAndLoad_none (env : Env) (imp : ImportFn) (fuel : Nat) (name : String) (h : Heap)
    (hm : h.get? name = some none) :
    findAndLoad env imp (fuel + 1) name h =
      ⟨h, [], .error (.notFound s!"import of {name} halted; None in sys.modules" name)⟩ := by
  simp only [findAndLoad, findAndLoadL, getH_bind]
  rw [hm]
  simp [isInitializing, getH_bind, hm, findAndLoadFinish]

theorem importCGetOrLoad_hit (env : Env) (imp : ImportFn) (name : String) (h : Heap) (m : Nat)
    (hm : h.get? name = some (some m)) :
    importCGetOrLoad env imp name h = ⟨h, [], .ok (some m)⟩ := by
  simp [importCGetOrLoad, importGetModule, importEnsureInitialized, bind_apply, hm]

/-- C's fast path is `_find_and_load` exactly, for every state: on a hit both return the module,
otherwise C calls `_find_and_load` itself. -/
theorem importCGetOrLoad_eq (env : Env) (imp : ImportFn) (name : String) (h : Heap) :
    importCGetOrLoad env imp name h = findAndLoad env imp retryFuel name h := by
  cases hm : h.get? name with
  | none =>
    simp [importCGetOrLoad, importGetModule, bind_apply, hm, importFindAndLoad]
  | some v =>
    cases v with
    | none => simp [importCGetOrLoad, importGetModule, bind_apply, hm, importFindAndLoad]
    | some m =>
      rw [importCGetOrLoad_hit env imp name h m hm, retryFuel, findAndLoad_hit env imp 1 name h m hm]

theorem pyImportGetModule_eq (name : String) (h : Heap) :
    pyImportGetModule name h = ⟨h, [], .ok (h.get? name)⟩ := by
  cases hm : h.get? name with
  | none => simp [pyImportGetModule, importGetModule, bind_apply, hm]
  | some v =>
    cases v <;> simp [pyImportGetModule, importGetModule, importEnsureInitialized, bind_apply, discard_apply, hm]

/-- The module cache, Python reference "The import system" 5.3.1: "If the named module is found
in sys.modules, then import simply returns it ... If the value is None, then a
ModuleNotFoundError is raised." For every state and name: `_find_and_load` returns a cached
module (initializing or not) without calling a finder or `import_` and without changing state, and
raises `ModuleNotFoundError('import of NAME halted; None in sys.modules', name=NAME)` for a `None`
entry; C's `import_get_module`/`import_ensure_initialized` fast path gives exactly the result of
`_find_and_load` in every state; `PyImport_GetModule` returns the entry (`None` included) or
`NULL` for a missing name, without changing state. -/
def ModuleCache : Prop :=
  ∀ (env : Env) (imp : ImportFn) (fuel : Nat) (name : String) (h : Heap),
    (∀ m, h.get? name = some (some m) →
      findAndLoad env imp (fuel + 1) name h = ⟨h, [], .ok (some m)⟩) ∧
    (h.get? name = some none →
      findAndLoad env imp (fuel + 1) name h =
        ⟨h, [], .error (.notFound s!"import of {name} halted; None in sys.modules" name)⟩) ∧
    importCGetOrLoad env imp name h = findAndLoad env imp retryFuel name h ∧
    pyImportGetModule name h = ⟨h, [], .ok (h.get? name)⟩

theorem moduleCache_proven : ModuleCache := fun env imp fuel name h =>
  ⟨fun m hm => findAndLoad_hit env imp fuel name h m hm,
   fun hm => findAndLoad_none env imp fuel name h hm,
   importCGetOrLoad_eq env imp name h,
   pyImportGetModule_eq name h⟩

end PyLean.ImportSys
