import PyLean.ImportSys.Runpy
import PyLean.ImportSys.RunLemmas

/-!
Properties of the `Lib/runpy.py` model (`ImportSys/Runpy.lean`): `_TempModule`,
`_ModifiedArgv0`, the `with` statement over both, `_run_code`, `_run_module_code`.
-/

namespace PyLean.ImportSys.Run

/-- The dict of `ModuleType(n)`. -/
def modDict (n : String) : List (String × Obj) :=
  [("__name__", .str n), ("__doc__", .none), ("__package__", .none), ("__loader__", .none),
    ("__spec__", .none)]

theorem lk_setK_same_val {β : Type} {k : String} {v : β} {l : List (String × β)}
    (h : lk k l = some v) (k' : String) : lk k' (setK k v l) = lk k' l := by
  by_cases e : k' = k
  · subst e; simp [lk_setK_self, h]
  · simp [lk_setK_ne _ e]

/-! ## `_TempModule` -/

/-- `_TempModule`, `Lib/runpy.py:26-47`, every state. Branches:
* `__init__` (`:28-31`): a `str` name → a new module whose dict is `modDict n`, `_saved_module =
  []` (1); any other object → the `TypeError` of `ModuleType`, nothing changed (2);
* `__enter__` (`:33-40`): `sys.modules[mod_name]` present → appended to `_saved_module` (3);
  absent (`KeyError` caught) → `_saved_module` unchanged (4); both set `sys.modules[mod_name] =
  module` and nothing else;
* `__exit__` (`:42-47`): `_saved_module` non-empty → its first item is put back (5); empty and
  the key present → deleted (6); empty and the key absent → `KeyError(mod_name)`, nothing
  changed (7); `_saved_module = []` afterwards in 5 and 6;
* round trip (8): `__init__`, `__enter__`, `__exit__` with nothing between succeed and leave every
  `sys.modules` key as it was. -/
def TempRules : Prop :=
  ∀ (U : Type) (s : St U),
    (∀ n, tempInit (.str n) s = ({ s with dicts := s.dicts ++ [modDict n] },
      .ok { modName := n, module := .mod s.dicts.length, saved := [] })) ∧
    (∀ o, (∀ n, o ≠ .str n) → tempInit o s = (s, .error (moduleTypeErr o))) ∧
    (∀ t v, lk t.modName s.modules = some v → tempEnter t s =
      ({ s with modules := setK t.modName t.module s.modules }, .ok { t with saved := t.saved ++ [v] })) ∧
    (∀ t, lk t.modName s.modules = none → tempEnter t s =
      ({ s with modules := setK t.modName t.module s.modules }, .ok t)) ∧
    (∀ t v r, t.saved = v :: r → tempExit t s =
      ({ s with modules := setK t.modName v s.modules }, .ok { t with saved := [] })) ∧
    (∀ t v, t.saved = [] → lk t.modName s.modules = some v → tempExit t s =
      ({ s with modules := delK t.modName s.modules }, .ok { t with saved := [] })) ∧
    (∀ t, t.saved = [] → lk t.modName s.modules = none → tempExit t s = (s, .error (keyErr t.modName))) ∧
    (∀ n, ∃ s3 t3, (tempInit (.str n) >>= tempEnter >>= tempExit) s = (s3, .ok t3) ∧
      ∀ k, lk k s3.modules = lk k s.modules)

theorem tempRules_proven : TempRules := by
  intro U s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; simp [tempInit, moduleType, newDict, modDict]
  · intro o ho
    cases o <;> simp_all [tempInit]
  · intro t v h; simp [tempEnter, h]
  · intro t h; simp [tempEnter, h]
  · intro t v r h; simp [tempExit, h, modSet]
  · intro t v h1 h2; simp [tempExit, h1, modDel, h2]
  · intro t h1 h2; simp [tempExit, h1, modDel, h2]
  · intro n
    rcases hr : (tempInit (.str n) >>= tempEnter >>= tempExit) s with ⟨s3, res⟩
    cases hv : lk n s.modules with
    | none =>
      simp [tempInit, moduleType, newDict, tempEnter, tempExit, hv, modDel, lk_setK_self] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨_, _, rfl, ?_⟩
      intro k
      by_cases e : k = n
      · subst e; simp [lk_delK_self, hv]
      · simp [lk_delK_ne e, lk_setK_ne _ e]
    | some v =>
      simp [tempInit, moduleType, newDict, tempEnter, tempExit, hv, modSet] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine ⟨_, _, rfl, ?_⟩
      intro k
      simp [lk_setK_setK, lk_setK_same_val hv]

/-! ## `_ModifiedArgv0` -/

/-- `_ModifiedArgv0`, `Lib/runpy.py:49-62`, every state. Branches:
* `__init__` (`:50-52`): `_saved_value` and `_sentinel` are one new object (1);
* `__enter__` (`:54-58`): `_saved_value is not _sentinel` → `RuntimeError("Already preserving
  saved value")`, nothing changed (2); else `sys.argv[0]` read (`IndexError` on an empty list,
  nothing changed, 3), saved, and replaced by `value` (4);
* `__exit__` (`:60-62`): `value = _sentinel` (not `_saved_value`), then `sys.argv[0] =
  _saved_value` (5; `IndexError` on an empty list, 6);
* round trip (7): when `object()` is new (no `sys.argv` item is it: the freshness of `fresh`),
  `__init__`, `__enter__`, `__exit__` restore `sys.argv`, and a second `__enter__` of the same
  object raises the `RuntimeError` (the reset hits `value`). -/
def ArgvRules : Prop :=
  ∀ (U : Type) (s : St U),
    (∀ v, argvInit v s = ({ s with fresh := s.fresh + 1 },
      .ok { value := v, saved := .ref s.fresh, sentinel := .ref s.fresh })) ∧
    (∀ a, a.saved ≠ a.sentinel → argvEnter a s = (s, .error alreadyErr)) ∧
    (∀ a, a.saved = a.sentinel → s.argv = [] →
      argvEnter a s = (s, .error (mkE "IndexError" "list index out of range"))) ∧
    (∀ a x r, a.saved = a.sentinel → s.argv = x :: r →
      argvEnter a s = ({ s with argv := a.value :: r }, .ok { a with saved := x })) ∧
    (∀ a x r, s.argv = x :: r →
      argvExit a s = ({ s with argv := a.saved :: r }, .ok { a with value := a.sentinel })) ∧
    (∀ a, s.argv = [] →
      argvExit a s = (s, .error (mkE "IndexError" "list assignment index out of range"))) ∧
    (∀ v x r, s.argv = x :: r → x ≠ .ref s.fresh →
      ∃ s3 a3, (argvInit v >>= argvEnter >>= argvExit) s = (s3, .ok a3) ∧ s3.argv = x :: r ∧
        argvEnter a3 s3 = (s3, .error alreadyErr))

theorem argvRules_proven : ArgvRules := by
  intro U s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v; simp [argvInit, freshObj]
  · intro a h; simp [argvEnter, h]
  · intro a h1 h2; simp [argvEnter, h1, argv0, h2]
  · intro a x r h1 h2; simp [argvEnter, h1, argv0, h2, setArgv0]
  · intro a x r h; simp [argvExit, setArgv0, h]
  · intro a h; simp [argvExit, setArgv0, h]
  · intro v x r h hx
    rcases hr : (argvInit v >>= argvEnter >>= argvExit) s with ⟨s3, res⟩
    simp [argvInit, freshObj, argvEnter, argv0, h, setArgv0, argvExit] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨_, _, rfl, by simp, ?_⟩
    simp [argvEnter, alreadyErr, hx]

/-! ## The `with` statement of `_run_module_code` / `run_path` -/

/-- `sys.modules[n]` put back by `_TempModule.__exit__` for the saved value `old`. -/
def restoreMods (n : String) (old : Option Obj) (s : St U) : St U × Except PExc Unit :=
  match old with
  | some v => ({ s with modules := setK n v s.modules }, .ok ())
  | none =>
    match lk n s.modules with
    | some _ => ({ s with modules := delK n s.modules }, .ok ())
    | none => (s, .error (keyErr n))

/-- The state after `_TempModule(n).__enter__()` and `_ModifiedArgv0(fname)`. -/
def enterSt (s : St U) (n : String) : St U :=
  { s with dicts := s.dicts ++ [modDict n], modules := setK n (.mod s.dicts.length) s.modules, fresh := s.fresh + 1 }

/-- `with _TempModule(mod_name) as temp_module, _ModifiedArgv0(fname): body`
(`Lib/runpy.py:95`, `:306-307`), every body (any outcome and state change), every state:
* a non-`str` name: `TypeError` of `ModuleType`, nothing changed, the body does not run (1);
* a `str` name `n` with `sys.argv` empty: `_ModifiedArgv0.__enter__` raises `IndexError` after
  `_TempModule.__enter__` ran; its `__exit__` restores `sys.modules[n]` (the module dict and the
  sentinel remain allocated), the body does not run (2);
* a `str` name `n` with `sys.argv = [x, *r]`: the body runs with `sys.modules[n]` the new module,
  `sys.argv[0] = fname`, and `temp_module` holding the old entry (3); afterwards (body state `s2`)
  `sys.argv[0] = x` is put back (when `s2.argv` is not empty; otherwise the `IndexError` replaces
  the outcome) and then `sys.modules[n]` is put back to its old value, or deleted when there was
  none (`KeyError` when the body removed it, replacing the outcome); the body's outcome stands
  otherwise (4). -/
def WithRules : Prop :=
  ∀ (U α : Type) (body : TempMod → RM U α) (mn fname : Obj) (s : St U),
    ((∀ n, mn ≠ .str n) → withTempArgv mn fname body s = (s, .error (moduleTypeErr mn))) ∧
    (∀ n, mn = .str n → s.argv = [] →
      withTempArgv mn fname body s =
        (match restoreMods n (lk n s.modules) (enterSt s n) with
         | (s2, .ok ()) => (s2, .error (mkE "IndexError" "list index out of range"))
         | (s2, .error e) => (s2, .error e))) ∧
    (∀ n x r, mn = .str n → s.argv = x :: r →
      ∀ s2 res, body { modName := n, module := .mod s.dicts.length, saved := (lk n s.modules).toList }
        { enterSt s n with argv := fname :: r } = (s2, res) →
      withTempArgv mn fname body s =
        (match s2.argv with
         | _ :: r2 =>
           match restoreMods n (lk n s.modules) { s2 with argv := x :: r2 } with
           | (s3, .ok ()) => (s3, res)
           | (s3, .error e) => (s3, .error e)
         | [] =>
           match restoreMods n (lk n s.modules) s2 with
           | (s3, .ok ()) => (s3, .error (mkE "IndexError" "list assignment index out of range"))
           | (s3, .error e) => (s3, .error e)))

theorem withRules_proven : WithRules := by
  intro U α body mn fname s
  simp only [enterSt]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    cases mn <;> simp_all [withTempArgv, tempInit]
  · intro n hn ha
    subst hn
    cases hv : lk n s.modules <;>
      simp [withTempArgv, tempInit, moduleType, newDict, tempEnter, hv, argvInit, freshObj,
        argvEnter, argv0, ha, tempExit, restoreMods, modDel, modSet, lk_setK_self, modDict]
  · intro n x r hn ha s2 res hb
    subst hn
    cases hv : lk n s.modules <;> simp only [hv, Option.toList] at hb <;>
      simp [withTempArgv, tempInit, moduleType, newDict, tempEnter, hv, argvInit, argvEnter, ha,
        finallyE, modDict, enterSt] at hb ⊢ <;> rw [hb] <;>
      cases h2 : s2.argv <;>
      simp [argvExit, h2, tempExit, restoreMods] <;>
      (try cases lk n s2.modules) <;> simp_all

end PyLean.ImportSys.Run
