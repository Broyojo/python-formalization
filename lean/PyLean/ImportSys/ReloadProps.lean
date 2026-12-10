import PyLean.ImportSys.Reload

/-!
Properties of `importlib.reload` (`ImportSys/Reload.lean`).
-/

namespace PyLean.ImportSys.Reload

open PyLean.ImportSys

theorem pyEq_refl : ∀ v : Val, v.pyEq v = true
  | .none => rfl
  | .str s => by simp [Val.pyEq]
  | .int n => by simp [Val.pyEq]
  | .ns p => by simp [Val.pyEq, pyEq_refl p]
  | .ns0 => rfl

theorem lookupK_setK {β : Type} (k : Val) (v : β) :
    ∀ l : List (Val × β), lookupK k (setK k v l) = some v
  | [] => by simp [setK, lookupK, pyEq_refl]
  | (k', w) :: r => by
    by_cases h : k'.pyEq k = true
    · simp [setK, lookupK, h]
    · simp [setK, lookupK, h, lookupK_setK k v r]

theorem lookupK_delK {β : Type} (k : Val) :
    ∀ l : List (Val × β), lookupK k (delK k l) = none
  | [] => rfl
  | (k', w) :: r => by
    have ih := lookupK_delK k r
    by_cases h : k'.pyEq k = true
    · simpa [delK, h] using ih
    · simp only [delK] at ih ⊢
      simp [List.filter, h, lookupK, ih]

/-- `importlib.reload(module)`, `Lib/importlib/__init__.py:94-136`, for every behaviour of the
callbacks (each may raise, change `sys.modules` / `_RELOADING`, or call `reload` again), every
module object and every state. Every branch of the body, in source order:
* name (`:100-106`): `module.__spec__.name` succeeds → that name (clause 1); raises other than
  `AttributeError` → propagates, `__name__` not read (clause 2); raises `AttributeError` → then
  `module.__name__`: succeeds → that name; `AttributeError` → `TypeError("reload() argument must
  be a module")`; other → propagates (clause 3); an exception from the name step is the outcome of
  `reload` (clause 4);
* with the name `v` and the state `s1` after reading it (clause 5):
  - unhashable `v` → the `TypeError` of `sys.modules.get` (5a);
  - `sys.modules.get(v) is not module` (`:108-109`) → `ImportError("module " + format(v) + " not
    in sys.modules", name=v)`, nothing changed (5b);
  - `v in _RELOADING` (`:110-111`, a re-entrant call: `_exec` reloading the same module) → returns
    `_RELOADING[v]`, the module of the outer call, nothing changed and nothing called (5c);
  - otherwise (`:112-136`): the `try` body runs from `s1` with `_RELOADING[v] = module` (so a
    re-entrant `reload(module)` from inside it takes 5c and returns `module`), its value or
    exception is the outcome, the `finally` removes `v` from `_RELOADING` whatever the body left
    there (its `KeyError` ignored), and afterwards `v` is not in `_RELOADING` (5d);
* `try` body (`reloadTry`, `:113-131`), from any state: a non-`str` name → `AttributeError` of
  `rpartition` (clause 6); no parent (`rpartition('.')[0] == ''`) → `pkgpath = None` (clause 7);
  a parent not in `sys.modules` → `ImportError("parent " + repr(parent) + " not in sys.modules",
  name=parent)`, nothing changed (clause 8); a parent present → `parent.__path__` (of its
  `sys.modules` value, even `None`) raising propagates, else it is `pkgpath` (clause 9);
* tail (`reloadTail`, `:125-131`): `_find_spec(name, pkgpath, module)` raising propagates, nothing
  assigned (10a); else `module.__spec__ = spec` (also for `None`) raising propagates (10b); a
  `None` spec → `ModuleNotFoundError("spec not found for the module " + repr(name), name=name)`
  after the assignment (10c); `_exec(spec, module)` raising propagates (10d); then
  `sys.modules[name]` read again: missing → `KeyError(name)` (10e), else that value, which need
  not be `module` (10f). -/
def ReloadRules : Prop :=
  ∀ (U Sp P : Type) (O : Ops U Sp P) (m : Nat) (s : St U),
    (∀ v s1, O.specName m s = (s1, .ok v) → reloadName O m s = (s1, .ok v)) ∧
    (∀ e s1, O.specName m s = (s1, .error e) → isAttrErr e = false →
      reloadName O m s = (s1, .error e)) ∧
    (∀ e s1, O.specName m s = (s1, .error e) → isAttrErr e = true →
      (∀ v s2, O.getName m s1 = (s2, .ok v) → reloadName O m s = (s2, .ok v)) ∧
      (∀ e2 s2, O.getName m s1 = (s2, .error e2) → isAttrErr e2 = true →
        reloadName O m s = (s2, .error typeErrNotModule)) ∧
      (∀ e2 s2, O.getName m s1 = (s2, .error e2) → isAttrErr e2 = false →
        reloadName O m s = (s2, .error e2))) ∧
    (∀ e s1, reloadName O m s = (s1, .error e) → reload O m s = (s1, .error e)) ∧
    (∀ v s1, reloadName O m s = (s1, .ok v) →
      (∀ e, hashErr v = some e → reload O m s = (s1, .error e)) ∧
      (hashErr v = none → lookupK v s1.modules ≠ some (some m) →
        reload O m s = (s1, .error (notInModulesErr v))) ∧
      (∀ m', hashErr v = none → lookupK v s1.modules = some (some m) →
        lookupK v s1.reloading = some m' → reload O m s = (s1, .ok (some m'))) ∧
      (hashErr v = none → lookupK v s1.modules = some (some m) → lookupK v s1.reloading = none →
        lookupK v (setK v m s1.reloading) = some m ∧
        reload O m s =
          ({ (reloadTry O v m { s1 with reloading := setK v m s1.reloading }).1 with
              reloading := delK v
                (reloadTry O v m { s1 with reloading := setK v m s1.reloading }).1.reloading },
            (reloadTry O v m { s1 with reloading := setK v m s1.reloading }).2) ∧
        lookupK v (reload O m s).1.reloading = none)) ∧
    (∀ (t : St U) v, (∀ n, v ≠ .str n) → reloadTry O v m t =
      (t, .error (noRpartition v))) ∧
    (∀ (t : St U) n, rpartition0 n = "" → reloadTry O (.str n) m t = reloadTail O n none m t) ∧
    (∀ (t : St U) n, rpartition0 n ≠ "" → lookupK (.str (rpartition0 n)) t.modules = none →
      reloadTry O (.str n) m t = (t, .error (parentErr (rpartition0 n)))) ∧
    (∀ (t : St U) n parent, rpartition0 n ≠ "" →
      lookupK (.str (rpartition0 n)) t.modules = some parent →
      (∀ e t1, O.getPath parent t = (t1, .error e) → reloadTry O (.str n) m t = (t1, .error e)) ∧
      (∀ p t1, O.getPath parent t = (t1, .ok p) →
        reloadTry O (.str n) m t = reloadTail O n (some p) m t1)) ∧
    (∀ (t : St U) n pkg,
      (∀ e t1, O.findSpec n pkg m t = (t1, .error e) → reloadTail O n pkg m t = (t1, .error e)) ∧
      (∀ sp t1, O.findSpec n pkg m t = (t1, .ok sp) →
        (∀ e t2, O.setSpec m sp t1 = (t2, .error e) → reloadTail O n pkg m t = (t2, .error e)) ∧
        (∀ t2, O.setSpec m sp t1 = (t2, .ok ()) →
          (sp = none → reloadTail O n pkg m t = (t2, .error (notFoundErr n))) ∧
          (∀ x, sp = some x →
            (∀ e t3, O.exec x m t2 = (t3, .error e) → reloadTail O n pkg m t = (t3, .error e)) ∧
            (∀ t3, O.exec x m t2 = (t3, .ok ()) →
              (lookupK (.str n) t3.modules = none →
                reloadTail O n pkg m t = (t3, .error { cls := "KeyError", msg := reprStr n })) ∧
              (∀ val, lookupK (.str n) t3.modules = some val →
                reloadTail O n pkg m t = (t3, .ok val)))))))

theorem reloadRules_proven : ReloadRules := by
  intro U Sp P O m s
  refine ⟨fun v s1 h => ?_, fun e s1 h ha => ?_, fun e s1 h ha => ⟨fun v s2 h2 => ?_,
    fun e2 s2 h2 ha2 => ?_, fun e2 s2 h2 ha2 => ?_⟩, fun e s1 h => ?_, fun v s1 h => ⟨fun e he => ?_,
    fun he hm => ?_, fun m' he hm hr => ?_, fun he hm hr => ⟨lookupK_setK v m _, ?_, ?_⟩⟩,
    fun t v hv => ?_, fun t n hp => ?_, fun t n hp hl => ?_,
    fun t n parent hp hl => ⟨fun e t1 hg => ?_, fun p t1 hg => ?_⟩,
    fun t n pkg => ⟨fun e t1 hf => ?_, fun sp t1 hf => ⟨fun e t2 hs => ?_, fun t2 hs =>
      ⟨fun hn => ?_, fun x hx => ⟨fun e t3 hx3 => ?_, fun t3 hx3 => ⟨fun hk => ?_,
        fun val hk => ?_⟩⟩⟩⟩⟩⟩
  · simp [reloadName, h]
  · simp [reloadName, h, ha]
  · simp [reloadName, h, ha, h2]
  · simp [reloadName, h, ha, h2, ha2]
  · simp [reloadName, h, ha, h2, ha2]
  · simp [reload, h]
  · simp [reload, h, he]
  · simp [reload, h, he, hm]
  · simp [reload, h, he, hm, hr]
  · simp [reload, h, he, hm, hr]
  · simp [reload, h, he, hm, hr, lookupK_delK]
  · cases v with
    | str n => exact absurd rfl (hv n)
    | _ => rfl
  · simp [reloadTry, hp]
  · have hp' : (rpartition0 n).isEmpty = false := by simpa [String.isEmpty_iff] using hp
    simp [reloadTry, hp', hl, parentErr]
  · have hp' : (rpartition0 n).isEmpty = false := by simpa [String.isEmpty_iff] using hp
    simp [reloadTry, hp', hl, hg]
  · have hp' : (rpartition0 n).isEmpty = false := by simpa [String.isEmpty_iff] using hp
    simp [reloadTry, hp', hl, hg]
  · simp [reloadTail, hf]
  · simp [reloadTail, hf, hs]
  · subst hn; simp [reloadTail, hf, hs, notFoundErr]
  · subst hx; simp [reloadTail, hf, hs, hx3]
  · subst hx; simp [reloadTail, hf, hs, hx3, hk]
  · subst hx; simp [reloadTail, hf, hs, hx3, hk]

end PyLean.ImportSys.Reload
