import PyLean.ImportSys.BootRest
import PyLean.ImportSys.LocksExit

/-!
Properties of `FrozenImporter._fix_up_module` and `_load` (`ImportSys/BootRest.lean`).
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

/-! ### `FrozenImporter._fix_up_module` -/

/-- A computation that never changes the state, whatever its outcome. -/
def Keeps {S β : Type} (m : SE S β) : Prop := ∀ s, (m s).1 = s

theorem Keeps.pure' {S β : Type} (a : β) : Keeps (pure a : SE S β) := fun _ => rfl
theorem Keeps.bind' {S β γ : Type} {x : SE S β} {f : β → SE S γ} (hx : Keeps x)
    (hf : ∀ a, Keeps (f a)) : Keeps (x >>= f) := by
  intro s
  have h0 := hx s
  simp only [SE.bind_apply]
  revert h0
  rcases x s with ⟨s1, r⟩
  intro h0; simp only at h0; subst h0
  cases r with
  | error e => rfl
  | ok a => exact hf a _
theorem Keeps.ite' {S β : Type} {c : Prop} [Decidable c] {x y : SE S β} (hx : Keeps x)
    (hy : Keeps y) : Keeps (if c then x else y) := by
  split <;> assumption

section
variable {S α : Type} (O : Ops α) (F : FixOps S α)

/-- The checking branch changes nothing unless `==`, `vars()` or `_resolve_filename` do. -/
theorem fixUpCheck_keeps (hEq : ∀ a b, Keeps (F.eqB a b)) (hV : ∀ a, Keeps (F.varsOk a))
    (hR : ∀ a b c, Keeps (F.resolve a b c)) (spec state : α) :
    Keeps (fixUpCheck O F spec state) := by
  unfold fixUpCheck fAssert fAssertNoAttr
  repeat (first
    | exact Keeps.pure' _
    | exact hEq _ _
    | exact hV _
    | exact hR _ _ _
    | exact fun _ => rfl
    | apply Keeps.bind'
    | apply Keeps.ite'
    | (intro p; try (cases p))
    | dsimp only)

theorem fixUpTail_keeps (spec : α) : Keeps (fixUpTail O F spec) := by
  unfold fixUpTail
  repeat (first
    | exact Keeps.pure' _
    | exact fun _ => rfl
    | apply Keeps.bind'
    | apply Keeps.ite'
    | (intro p; try (cases p)))

end

/-- `FrozenImporter._fix_up_module(module)`, `Lib/importlib/_bootstrap.py:953-1020`, for any
module and spec objects (reads, stores, `vars()`, list methods, `==` all fallible and stateful),
any frozen-module table (`_imp.is_frozen_package`, abstract) and any `cls._resolve_filename`:
* `module.__spec__` or `spec.loader_state` raising propagates with nothing changed;
* a fresh module (`loader_state is None`): `__origname__` is popped from `vars(module)` first
  (its exception propagating); a false one raises
  `AssertionError('see PyImport_ImportFrozenModuleObject()')` after the pop; a table answer for
  `_imp.is_frozen_package(module.__name__)` that differs from `hasattr(module, '__path__')`
  raises `AssertionError(str(ispkg))`;
* a fresh non-package: `spec.loader_state = namespace(filename=f, origname=origname)` for the
  `f` that `cls._resolve_filename(origname, spec.name, False)` gives, then `module.__file__ = f`
  when `f` is true, a store refused with `AttributeError` being passed over; then `None`;
* a fresh package: the same `loader_state`, then (`spec.submodule_search_locations == []`) a true
  `pkgdir` inserted at the front of `spec.submodule_search_locations`, `__file__` stored; then
  when `module.__path__ != __path__` is false (the module's list is the spec's) nothing more, and
  when true (a separate empty list) it is extended by the spec's list;
* a module already fixed up (`loader_state` not `None`) is only checked: if `==`, `vars()` and
  `_resolve_filename` change nothing, no outcome changes the state. -/
def FixUpRules : Prop :=
  ∀ (S α : Type) (O : Ops α) (F : FixOps S α) (s : S),
    (∀ e, F.getM s "__spec__" = .error e → fixUpModule O F s = (s, .error e)) ∧
    ∀ spec, F.getM s "__spec__" = .ok spec →
      (∀ e, F.getA s spec "loader_state" = .error e → fixUpModule O F s = (s, .error e)) ∧
      -- the check branch
      (∀ st0, F.getA s spec "loader_state" = .ok st0 → O.isNone st0 = false →
        (∀ a b, Keeps (F.eqB a b)) → (∀ a, Keeps (F.varsOk a)) →
        (∀ a b c, Keeps (F.resolve a b c)) → (fixUpModule O F s).1 = s) ∧
      ∀ st0, F.getA s spec "loader_state" = .ok st0 → O.isNone st0 = true →
        (∀ s1 e, F.popOrig s = (s1, .error e) → fixUpModule O F s = (s1, .error e)) ∧
        ∀ s1 orn, F.popOrig s = (s1, .ok orn) →
          (O.truthy orn = .ok false → fixUpModule O F s =
            (s1, .error (assertErr "see PyImport_ImportFrozenModuleObject()"))) ∧
          (O.truthy orn = .ok true → ∀ ispkg nm s2, F.getM s1 "__name__" = .ok nm →
            ((∃ v, F.getM s1 "__path__" = .ok v) ∧ ispkg = true ∨
              ∃ e, F.getM s1 "__path__" = .error e ∧ e.cls = "AttributeError" ∧ ispkg = false) →
            F.isFrozenPkg nm s1 = (s2, .ok (!ispkg)) →
            fixUpModule O F s = (s2, .error (assertErr (if ispkg then "True" else "False")))) ∧
          -- a fresh non-package
          (∀ eP nm s2 sn s3 fn pd s4 path eF b s5 hl,
            O.truthy orn = .ok true →
            F.getM s1 "__path__" = .error eP → eP.cls = "AttributeError" →
            F.getM s1 "__name__" = .ok nm → F.isFrozenPkg nm s1 = (s2, .ok false) →
            F.getA s2 spec "name" = .ok sn → F.resolve orn sn false s2 = (s3, .ok (fn, pd)) →
            F.setA spec "loader_state" (F.mkState fn orn) s3 = (s4, .ok ()) →
            F.getA s4 spec "submodule_search_locations" = .ok path → O.isNone path = true →
            F.getM s4 "__file__" = .error eF → eF.cls = "AttributeError" →
            O.truthy fn = .ok b →
            (if b then F.setM "__file__" fn s4 = (s5, .ok ()) ∨
                ∃ e, F.setM "__file__" fn s4 = (s5, .error e) ∧ e.cls = "AttributeError"
              else s5 = s4) →
            F.getA s5 spec "has_location" = .ok hl → O.truthy hl = .ok false →
            fixUpModule O F s = (s5, .ok O.none)) ∧
          -- a fresh package
          (∀ mp0 nm s2 sn s3 fn pd s4 path s5 p2 s6 eF s7 mp s8,
            O.truthy orn = .ok true →
            F.getM s1 "__path__" = .ok mp0 →
            F.getM s1 "__name__" = .ok nm → F.isFrozenPkg nm s1 = (s2, .ok true) →
            F.getA s2 spec "name" = .ok sn → F.resolve orn sn true s2 = (s3, .ok (fn, pd)) →
            F.setA spec "loader_state" (F.mkState fn orn) s3 = (s4, .ok ()) →
            F.getA s4 spec "submodule_search_locations" = .ok path →
            F.eqB path (F.mkList []) s4 = (s5, .ok true) → O.truthy pd = .ok true →
            F.getA s5 spec "submodule_search_locations" = .ok p2 →
            F.insert0 p2 pd s5 = (s6, .ok ()) →
            F.getM s6 "__file__" = .error eF → eF.cls = "AttributeError" →
            O.truthy fn = .ok true → F.setM "__file__" fn s6 = (s7, .ok ()) →
            F.getM s7 "__path__" = .ok mp →
            (∀ hl, F.neB mp path s7 = (s8, .ok false) →
              F.getA s8 spec "has_location" = .ok hl → O.truthy hl = .ok false →
              fixUpModule O F s = (s8, .ok O.none)) ∧
            (∀ mp2 s9 mp3 s10 hl, F.neB mp path s7 = (s8, .ok true) →
              F.getM s8 "__path__" = .ok mp2 → F.eqB mp2 (F.mkList []) s8 = (s9, .ok true) →
              F.getM s9 "__path__" = .ok mp3 → F.extend mp3 path s9 = (s10, .ok ()) →
              F.getA s10 spec "has_location" = .ok hl → O.truthy hl = .ok false →
              fixUpModule O F s = (s10, .ok O.none)))

theorem fixUpRules_proven : FixUpRules := by
  intro S α O F s
  refine ⟨fun e h => ?_, fun spec hsp => ⟨fun e h => ?_, fun st0 hst hn hEq hV hR => ?_,
    fun st0 hst hn => ⟨fun s1 e hp => ?_, fun s1 orn hp => ⟨fun ho => ?_,
    fun ho ispkg nm s2 hnm hpath hfp => ?_, ?_, ?_⟩⟩⟩⟩
  · simp [fixUpModule, fGetM, h]
  · simp [fixUpModule, fGetM, fGetA, hsp, h]
  · have hk := fixUpCheck_keeps O F hEq hV hR spec st0 s
    simp only [fixUpModule, SE.bind_apply, fGetM, fGetA, hsp, hst, hn, Bool.false_eq_true,
      ite_false]
    revert hk
    rcases fixUpCheck O F spec st0 s with ⟨s1, r⟩
    intro hk; simp only at hk; subst hk
    cases r with
    | error e => rfl
    | ok _ => exact fixUpTail_keeps O F spec _
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, hsp, hst, hn, hp]
  · simp [fixUpModule, fixUpFresh, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho]
  · rcases hpath with ⟨⟨v, hpa⟩, rfl⟩ | ⟨e, hpa, hc, rfl⟩ <;>
      simp [fixUpModule, fixUpFresh, fGetM, fGetA, fHasM, fTruthy, hsp, hst, hn, hp, ho, hnm,
        hpa, hfp, *]
  · intro eP nm s2 sn s3 fn pd s4 path eF b s5 hl ho hpa hpc hnm hfp hsn hres hset hpath hpn
      hf hfc hb hs5 hhl hhlf
    cases b
    · simp only [Bool.false_eq_true, ite_false] at hs5; subst hs5
      simp [fixUpModule, fixUpFresh, fixUpTail, fAssertNoAttr, fGetM, fGetA, fHasM, fTruthy,
        hsp, hst, hn, hp, ho, hpa, hpc, hnm, hfp, hsn, hres, hset, hpath, hpn, hf, hfc, hb, hhl,
        hhlf]
    · simp only [ite_true] at hs5
      rcases hs5 with h5 | ⟨e, h5, hc5⟩
      · simp [fixUpModule, fixUpFresh, fixUpTail, fAssertNoAttr, fSetSwallow, fGetM, fGetA, fHasM,
          fTruthy, hsp, hst, hn, hp, ho, hpa, hpc, hnm, hfp, hsn, hres, hset, hpath, hpn, hf, hfc,
          hb, hhl, hhlf, h5]
      · simp [fixUpModule, fixUpFresh, fixUpTail, fAssertNoAttr, fSetSwallow, fGetM, fGetA, fHasM,
          fTruthy, hsp, hst, hn, hp, ho, hpa, hpc, hnm, hfp, hsn, hres, hset, hpath, hpn, hf, hfc,
          hb, hhl, hhlf, h5, hc5]
  · intro mp0 nm s2 sn s3 fn pd s4 path s5 p2 s6 eF s7 mp s8 ho hpa hnm hfp hsn hres hset hpath
      heq hpd hp2 hins hf hfc hfn hsf hmp
    refine ⟨fun hl hne hhl hhlf => ?_, fun mp2 s9 mp3 s10 hl hne hm2 he2 hm3 hext hhl hhlf => ?_⟩
    · simp [fixUpModule, fixUpFresh, fixUpTail, fAssertNoAttr, fSetSwallow, fGetM, fGetA, fHasM,
        fTruthy, hsp, hst, hn, hp, ho, hpa, hnm, hfp, hsn, hres, hset, hpath, heq, hpd, hp2, hins,
        hf, hfc, hfn, hsf, hmp, hne, hhl, hhlf]
    · simp [fixUpModule, fixUpFresh, fixUpTail, fAssertNoAttr, fSetSwallow, fGetM, fGetA, fHasM,
        fTruthy, hsp, hst, hn, hp, ho, hpa, hnm, hfp, hsn, hres, hset, hpath, heq, hpd, hp2, hins,
        hf, hfc, hfn, hsf, hmp, hne, hm2, he2, hm3, hext, hhl, hhlf]

/-! ### `_load` -/

/-- `_load(spec)`, `Lib/importlib/_bootstrap.py:877-887`, for any `spec.name` read, any lookup
of it in `_module_locks`, and any `_load_unlocked(spec)` (a lock-model computation that may
raise, block, or change the state):
* `spec.name` raising, or the lookup raising (`TypeError` for an unhashable name), propagates
  with nothing changed and `_load_unlocked` not called;
* otherwise it is exactly `with _ModuleLockManager(name): _load_unlocked(spec)`: when the module
  lock is free or this thread's, it is acquired by this thread, `_load_unlocked` runs holding it,
  and its outcome, value or exception, is `_load`'s, with the lock as `release()` leaves it (or
  `release()`'s exception); when another thread holds it and waiting would deadlock,
  `_DeadlockError` is raised without running `_load_unlocked`. -/
def LoadRules : Prop :=
  ∀ (α β : Type) (specName : PyE α) (key : α → PyE String) (body : Locks.LM β) (s : Locks.LS),
    (∀ e, specName = .error e → loadG specName key body s = (s, .err e)) ∧
    (∀ n e, specName = .ok n → key n = .error e → loadG specName key body s = (s, .err e)) ∧
    ∀ n k, specName = .ok n → key n = .ok k →
      loadG specName key body s = Locks.withModuleLock k body s ∧
      ∀ s1 L, Locks.WF s → Locks.getModuleLock k s = (s1, .ok L) → L < s1.locks.length →
        (((s1.lock L).count = 0 ∨ (s1.lock L).owner = some s1.me) →
          ∃ sIn, Locks.acquire L s1 = (sIn, .ok true) ∧ (sIn.lock L).owner = some s1.me ∧
            ∀ sb r, body sIn = (sb, r) → r.done →
              (∀ s2, Locks.release L sb = (s2, .ok ()) → ∃ s', loadG specName key body s = (s', r) ∧
                (s'.lock L).owner = (s2.lock L).owner ∧ (s'.lock L).count = (s2.lock L).count) ∧
              (∀ s2 e, Locks.release L sb = (s2, .err e) →
                ∃ s', loadG specName key body s = (s', .err e))) ∧
        ((s1.lock L).count ≠ 0 → (s1.lock L).owner ≠ some s1.me →
          ∀ sc', Locks.hasDeadlock L (Locks.bomEnter s1.me L s1).1 = (sc', .ok true) →
            ∃ s', loadG specName key body s = (s', .err (Locks.deadlockError s1 L)))

theorem loadRules_proven : LoadRules := by
  intro α β specName key body s
  refine ⟨fun e h => by subst h; rfl, fun n e h hk => by subst h; simp [loadG, hk],
    fun n k h hk => ⟨by subst h; simp [loadG, hk], fun s1 L hwf hg hL => ?_⟩⟩
  have hload : loadG specName key body s = Locks.withModuleLock k body s := by
    subst h; simp [loadG, hk]
  obtain ⟨hfree, hbusy⟩ := Locks.moduleLockManagerRules_proven s k s1 L hwf hg hL
  refine ⟨fun hf => ?_, fun hc ho sc' hd => ?_⟩
  · obtain ⟨sIn, ha, hown, -, hbody, -, -⟩ := hfree hf
    refine ⟨sIn, ha, hown, fun sb r hb hr => ⟨fun s2 hrel => ?_, fun s2 e hrel => ?_⟩⟩
    · obtain ⟨s', h1, h2, h3⟩ := (hbody β body sb r hb hr).1 s2 hrel
      exact ⟨s', hload ▸ h1, h2, h3⟩
    · obtain ⟨s', h1⟩ := (hbody β body sb r hb hr).2 s2 e hrel
      exact ⟨s', hload ▸ h1⟩
  · obtain ⟨s', h1, -⟩ := (hbusy hc ho).1 sc' hd
    exact ⟨s', hload ▸ h1 β body⟩

end PyLean.ImportSys.Spec
