import PyLean.ImportSys.Spec

/-!
`_exec(spec, module)`, `Lib/importlib/_bootstrap.py:817-839` (CPython 3.15.2), the core of
`importlib.reload` (`Lib/importlib/__init__.py:129`), for any spec object, any `sys.modules`
behaviour and any `_init_module_attrs` and `exec_module` callbacks, which may change
`sys.modules` (re-entrantly) and raise.

Scope: one thread. `with _ModuleLockManager(name)` is `_get_module_lock(name)` (a dict lookup of
`name`, which raises for an unhashable name: `lockKey`) then acquire/release of a lock no other
thread holds, which change nothing observable (`ImportSys/Locks*.lean` model them).
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

/-- `sys.modules` operations on a state `S`, for keys and values of type `α`: each may raise
(hashing a key, a key's `__eq__`). -/
structure SysMods (S α : Type) where
  /-- `sys.modules.get(k)`: `none` when absent. -/
  get : S → α → PyE (Option α)
  /-- `sys.modules.pop(k)` (`KeyError` when absent). -/
  pop : S → α → S × PyE α
  /-- `sys.modules[k] = v`. -/
  set : S → α → α → S × PyE Unit

section
variable {S α : Type} (O : Ops α) (SM : SysMods S α)

/-- The `finally` block of `_exec`, `:836-838`: `module = sys.modules.pop(spec.name)`, then
`sys.modules[spec.name] = module` (`spec.name` read twice). -/
def execFinally (spec : α) (st : S) : S × PyE α :=
  match O.getattr spec "name" with
  | .error e => (st, .error e)
  | .ok n1 =>
    match SM.pop st n1 with
    | (st1, .error e) => (st1, .error e)
    | (st1, .ok m) =>
      match O.getattr spec "name" with
      | .error e => (st1, .error e)
      | .ok n2 =>
        match SM.set st1 n2 m with
        | (st2, .error e) => (st2, .error e)
        | (st2, .ok ()) => (st2, .ok m)

/-- The `try` body of `_exec`, `:826-835`: `init spec module` is
`_init_module_attrs(spec, module, override=True)`; `execMod loader module` is
`loader.exec_module(module)` for `loader = spec.loader` read again (`:835`). -/
def execBody (init : α → α → S → S × PyE Unit) (execMod : α → α → S → S × PyE Unit)
    (spec module : α) (st : S) : S × PyR α Unit :=
  match O.getattr spec "loader" with
  | .error e => (st, .error (.exc e))
  | .ok loader =>
    if O.isNone loader then
      match O.getattr spec "submodule_search_locations" with
      | .error e => (st, .error (.exc e))
      | .ok smsl =>
        if O.isNone smsl then
          match O.getattr spec "name" with
          | .error e => (st, .error (.exc e))
          | .ok n => (st, .error (.importError "missing loader" n))
        else
          match init spec module st with
          | (st1, r) => (st1, liftR r)
    else
      match init spec module st with
      | (st1, .error e) => (st1, .error (.exc e))
      | (st1, .ok ()) =>
        match O.getattr spec "loader" with
        | .error e => (st1, .error (.exc e))
        | .ok l2 =>
          match execMod l2 module st1 with
          | (st2, r) => (st2, liftR r)

/-- `_exec(spec, module)`, `:817-839`. `lockKey name` is the lookup of `name` in
`_module_locks` (fallible); `idEq` is `is`. -/
def execG (lockKey : α → PyE Unit) (idEq : α → α → Bool)
    (init : α → α → S → S × PyE Unit) (execMod : α → α → S → S × PyE Unit)
    (spec module : α) (st : S) : S × PyR α α :=
  match O.getattr spec "name" with
  | .error e => (st, .error (.exc e))
  | .ok name =>
    match lockKey name with
    | .error e => (st, .error (.exc e))
    | .ok () =>
      match SM.get st name with
      | .error e => (st, .error (.exc e))
      | .ok cur =>
        if !(match cur with | some m => idEq m module | none => false) then
          match O.repr name with
          | .error e => (st, .error (.exc e))
          | .ok r => (st, .error (.importError ("module " ++ r ++ " not in sys.modules") name))
        else
          match execBody O init execMod spec module st with
          | (st1, rb) =>
            match execFinally O SM spec st1 with
            | (st2, .error e) => (st2, .error (.exc e))
            | (st2, .ok m) =>
              match rb with
              | .error x => (st2, .error x)
              | .ok () => (st2, .ok m)

end

/-- `_exec(spec, module)`, `Lib/importlib/_bootstrap.py:817-839`, for any spec object, any
`sys.modules`, any `_init_module_attrs(spec, module, override=True)` and any `exec_module`, both
of which may change `sys.modules` and raise:
* reading `spec.name`, the module-lock lookup of it, and `sys.modules.get(name)` raising
  propagate with nothing changed;
* `sys.modules.get(name)` not being `module` raises `ImportError(f'module {name!r} not in
  sys.modules', name=name)` (the `name` attribute the object itself) with nothing changed;
* otherwise the body runs and the `finally` always follows: when the `finally` (pop then
  re-insert of `spec.name`) raises, its exception is the outcome, replacing the body's (so an
  `exec_module` that removes the entry turns its success or failure into the pop's `KeyError`);
  when it succeeds, the body's exception propagates, else the result is the object popped from
  `sys.modules`, not necessarily `module`;
* in the body: a spec with `loader` and `submodule_search_locations` both `None` raises
  `ImportError('missing loader', name=spec.name)` without calling anything; a `None` loader with
  locations calls only `_init_module_attrs`; otherwise `_init_module_attrs` and then, if it
  succeeded, `spec.loader.exec_module(module)`. -/
def ExecRules : Prop :=
  ∀ (S α : Type) (O : Ops α) (SM : SysMods S α) (lockKey : α → PyE Unit) (idEq : α → α → Bool)
    (init : α → α → S → S × PyE Unit) (execMod : α → α → S → S × PyE Unit) (spec module : α)
    (st : S),
    let r := execG O SM lockKey idEq init execMod spec module st
    (∀ e, O.getattr spec "name" = .error e → r = (st, .error (.exc e))) ∧
    ∀ name, O.getattr spec "name" = .ok name →
      (∀ e, lockKey name = .error e → r = (st, .error (.exc e))) ∧
      (lockKey name = .ok () → ∀ e, SM.get st name = .error e → r = (st, .error (.exc e))) ∧
      (lockKey name = .ok () → ∀ cur, SM.get st name = .ok cur →
        (∀ m, cur = some m → idEq m module = false) → ∀ rn, O.repr name = .ok rn →
        r = (st, .error (.importError ("module " ++ rn ++ " not in sys.modules") name))) ∧
      (lockKey name = .ok () → ∀ m, SM.get st name = .ok (some m) → idEq m module = true →
        let b := execBody O init execMod spec module st
        let f := execFinally O SM spec b.1
        (∀ e, f.2 = .error e → r = (f.1, .error (.exc e))) ∧
        (∀ p, f.2 = .ok p → ∀ x, b.2 = .error x → r = (f.1, .error x)) ∧
        (∀ p, f.2 = .ok p → b.2 = .ok () → r = (f.1, .ok p))) ∧
    -- the body
    (O.getattr spec "loader" = .ok O.none → O.isNone O.none = true →
      O.getattr spec "submodule_search_locations" = .ok O.none →
      execBody O init execMod spec module st = (st, .error (.importError "missing loader" name))) ∧
    (O.getattr spec "loader" = .ok O.none → O.isNone O.none = true →
      ∀ smsl, O.getattr spec "submodule_search_locations" = .ok smsl → O.isNone smsl = false →
      execBody O init execMod spec module st = ((init spec module st).1, liftR (init spec module st).2)) ∧
    (∀ l, O.getattr spec "loader" = .ok l → O.isNone l = false →
      (∀ e, (init spec module st).2 = .error e →
        execBody O init execMod spec module st = ((init spec module st).1, .error (.exc e))) ∧
      ((init spec module st).2 = .ok () →
        execBody O init execMod spec module st =
          ((execMod l module (init spec module st).1).1,
           liftR (execMod l module (init spec module st).1).2)))

theorem execRules_proven : ExecRules := by
  intro S α O SM lockKey idEq init execMod spec module st
  dsimp only
  refine ⟨fun e he => ?_, fun name hn => ⟨fun e he => ?_, fun hk e he => ?_,
    fun hk cur hc hne rn hr => ?_, fun hk m hm hid => ⟨fun e hf => ?_, fun p hf x hb => ?_,
      fun p hf hb => ?_⟩, fun hl hnn hs => ?_, fun hl hnn smsl hs hsn => ?_,
      fun l hl hln => ⟨fun e hi => ?_, fun hi => ?_⟩⟩⟩
  · simp [execG, he]
  · simp [execG, hn, he]
  · simp [execG, hn, hk, he]
  · cases cur with
    | none => simp [execG, hn, hk, hc, hr]
    | some m => simp [execG, hn, hk, hc, hne m rfl, hr]
  · simp only [execG, hn, hk, hm, hid]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    revert hf
    rcases execFinally O SM spec (execBody O init execMod spec module st).1 with ⟨s2, r2⟩
    intro hf; simp at hf; subst hf; rfl
  · simp only [execG, hn, hk, hm, hid]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    revert hf hb
    rcases execBody O init execMod spec module st with ⟨s1, r1⟩
    intro hf hb
    simp only at hf hb ⊢
    rcases hff : execFinally O SM spec s1 with ⟨s2, r2⟩
    rw [hff] at hf; simp only at hf; subst hf; subst hb; rfl
  · simp only [execG, hn, hk, hm, hid]
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    revert hf hb
    rcases execBody O init execMod spec module st with ⟨s1, r1⟩
    intro hf hb
    simp only at hf hb ⊢
    rcases hff : execFinally O SM spec s1 with ⟨s2, r2⟩
    rw [hff] at hf; simp only at hf; subst hf; subst hb; rfl
  · simp [execBody, hl, hnn, hs, hn]
  · simp only [execBody, hl, hnn, hs, hsn]; rfl
  · simp only [execBody, hl, hln]
    revert hi; rcases init spec module st with ⟨s1, r1⟩; intro hi; simp only at hi; subst hi; rfl
  · simp only [execBody, hl, hln]
    revert hi; rcases init spec module st with ⟨s1, r1⟩; intro hi; simp only at hi; subst hi
    simp only
    rcases execMod l module s1 with ⟨s2, r2⟩; rfl

end PyLean.ImportSys.Spec
