import PyLean.ImportSys.InitAttrsGen

/-!
Every statement of `_init_module_attrs(spec, module, *, override=False)`,
`Lib/importlib/_bootstrap.py:713-776` (CPython 3.15.2), pinned one branch at a time, for any
module object (`ModOps`: reads and stores fallible), any spec object, both values of
`override`, and any `NamespaceLoader` construction and `spec.loader` store.

The vocabulary below says what one Python construct of the body does; each is a disjunction of
that construct's branches, and the theorem `InitModuleAttrsSteps` walks the body in source order.
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

section
variable {σ α : Type} (O : Ops α) (MO : ModOps σ α)

/-- `override or getattr(module, k, None) is None` evaluates to `b` (`:717`, `:723`, `:750`,
`:761`, `:770`): `True` with `override` and no lookup; without it, `module.k` raising
`AttributeError` gives `True` (the default `None`), and a value `v` gives `v is None`. -/
def Probe (ov : Bool) (m : σ) (k : String) (b : Bool) : Prop :=
  (ov = true ∧ b = true) ∨
  (ov = false ∧ ((∃ e, MO.get m k = .error e ∧ e.cls = "AttributeError" ∧ b = true) ∨
    (∃ v, MO.get m k = .ok v ∧ O.isNone v = b)))

/-- That probe raises `e`: without `override`, `module.k` raising anything but
`AttributeError`. -/
def ProbeErr (ov : Bool) (m : σ) (k : String) (e : Exc) : Prop :=
  ov = false ∧ MO.get m k = .error e ∧ e.cls ≠ "AttributeError"

/-- `try: module.k = <val> except AttributeError: pass` completes, leaving the module as `m'`:
the value computed and stored (`m'` the store's result), or the store raising
`AttributeError` (`m' = m`), or computing the value raising `AttributeError` (`m' = m`, no
store). -/
def StoreOk (m : σ) (k : String) (val : PyE α) (m' : σ) : Prop :=
  (∃ v, val = .ok v ∧ MO.set m k v = .ok m') ∨
  (∃ v e, val = .ok v ∧ MO.set m k v = .error e ∧ e.cls = "AttributeError" ∧ m' = m) ∨
  (∃ e, val = .error e ∧ e.cls = "AttributeError" ∧ m' = m)

/-- That `try` raises `e`: computing the value, or the store, raising anything but
`AttributeError`. -/
def StoreErr (m : σ) (k : String) (val : PyE α) (e : Exc) : Prop :=
  (val = .error e ∧ e.cls ≠ "AttributeError") ∨
  (∃ v, val = .ok v ∧ MO.set m k v = .error e ∧ e.cls ≠ "AttributeError")

/-- The `__name__` block, `:716-721`, completes with the module as `m1`. -/
def NameOk (spec : α) (ov : Bool) (m m1 : σ) : Prop :=
  (Probe O MO ov m "__name__" false ∧ m1 = m) ∨
  (Probe O MO ov m "__name__" true ∧ StoreOk MO m "__name__" (O.getattr spec "name") m1)

/-- The `__loader__` block, `:722-748`, completes with the module as `m2` and `st` the loader
stored on the spec (`spec.loader = loader`, `:734`), if any: probe false (nothing); a loader
that is not `None` stored; a `None` loader with `spec.submodule_search_locations` `None` stored
as it is; a `None` loader with a list: `_bootstrap_external` present, `NamespaceLoader` built over
the list, stored on the spec, `module.__file__ = None` (no `try`) done, then the new loader
stored on the module. -/
def LoaderOk (bootExt : Bool) (mkNs : α → PyE α) (setSL : α → α → PyE Unit) (spec : α)
    (ov : Bool) (m1 m2 : σ) (st : Option α) : Prop :=
  (Probe O MO ov m1 "__loader__" false ∧ m2 = m1 ∧ st = none) ∨
  (Probe O MO ov m1 "__loader__" true ∧ ∃ l, O.getattr spec "loader" = .ok l ∧
    ((O.isNone l = false ∧ StoreOk MO m1 "__loader__" (.ok l) m2 ∧ st = none) ∨
     (O.isNone l = true ∧ ∃ smsl, O.getattr spec "submodule_search_locations" = .ok smsl ∧
        O.isNone smsl = true ∧ StoreOk MO m1 "__loader__" (.ok l) m2 ∧ st = none) ∨
     (O.isNone l = true ∧ ∃ smsl ld mf, O.getattr spec "submodule_search_locations" = .ok smsl ∧
        O.isNone smsl = false ∧ bootExt = true ∧ mkNs smsl = .ok ld ∧ setSL spec ld = .ok () ∧
        MO.set m1 "__file__" O.none = .ok mf ∧ StoreOk MO mf "__loader__" (.ok ld) m2 ∧
        st = some ld)))

/-- The `__package__` block, `:749-754`, completes with the module as `m3`. -/
def PackageOk (spec : α) (ov : Bool) (m2 m3 : σ) : Prop :=
  (Probe O MO ov m2 "__package__" false ∧ m3 = m2) ∨
  (Probe O MO ov m2 "__package__" true ∧ StoreOk MO m2 "__package__" (O.getattr spec "parent") m3)

/-- The `__path__` block, `:760-767`, completes with the module as `m5`. -/
def PathOk (spec : α) (ov : Bool) (m4 m5 : σ) : Prop :=
  (Probe O MO ov m4 "__path__" false ∧ m5 = m4) ∨
  (Probe O MO ov m4 "__path__" true ∧ ∃ smsl,
    O.getattr spec "submodule_search_locations" = .ok smsl ∧
    ((O.isNone smsl = true ∧ m5 = m4) ∨
     (O.isNone smsl = false ∧ StoreOk MO m4 "__path__" (.ok smsl) m5)))

theorem needSet_probe (hN : O.isNone O.none = true) {ov : Bool} {m : σ} {k : String} {b : Bool}
    (h : Probe O MO ov m k b) : needSet O MO ov m k = .ok b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, ⟨e, he, hc, rfl⟩ | ⟨v, hv, rfl⟩⟩ <;>
    simp [needSet, getattrDM, *, bind, Except.bind, pure, Except.pure]

theorem needSet_err {ov : Bool} {m : σ} {k : String} {e : Exc} (h : ProbeErr MO ov m k e) :
    needSet O MO ov m k = .error e := by
  obtain ⟨rfl, he, hc⟩ := h
  simp [needSet, getattrDM, he, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem trySet_ok {m : σ} {k : String} {val : PyE α} {m' : σ} (h : StoreOk MO m k val m') :
    trySet MO m k val = .ok m' := by
  rcases h with ⟨v, rfl, hs⟩ | ⟨v, e, rfl, hs, hc, rfl⟩ | ⟨e, rfl, hc, rfl⟩
  · simp [trySet, hs, bind, Except.bind, pure, Except.pure]
  · simp [trySet, hs, hc, bind, Except.bind, pure, Except.pure]
  · simp [trySet, hc, bind, Except.bind, pure, Except.pure]

theorem trySet_err {m : σ} {k : String} {val : PyE α} {e : Exc} (h : StoreErr MO m k val e) :
    trySet MO m k val = .error e := by
  rcases h with ⟨rfl, hc⟩ | ⟨v, rfl, hs, hc⟩
  · simp [trySet, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [trySet, hs, hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

end

/-- `_init_module_attrs(spec, module, *, override)`, `:713-776`, statement by statement. Every
statement and branch of the body, and the clause that fixes its outcome (`run` is the call; each
later group assumes the earlier blocks completed, as named):

`__name__`, `:716-721`:
1. probe `getattr(module, '__name__', None)` raising non-`AttributeError` → that exception [N1];
2. probe `AttributeError` → `None` → store attempted; probe value `None` → store attempted;
   probe value not `None` → no store; `override` → store attempted, no probe [`NameOk`, used by
   every later clause, so each of these fixes the module the rest of the body sees];
3. `spec.name` raising `AttributeError` → swallowed, module unchanged; raising anything else →
   propagates [N2]; store raising `AttributeError` → swallowed; anything else → propagates [N2];
   store succeeding → its module [`StoreOk` in `NameOk`].
`__loader__`, `:722-748`:
4. probe raising → propagates [L1]; probe outcomes as in 2 [`LoaderOk`];
5. `spec.loader` raising (any class, outside the `try`) → propagates [L2];
6. loader not `None` → stored in a `try` [L3 for the raising store, `LoaderOk` otherwise];
7. loader `None`: `spec.submodule_search_locations` raising → propagates [L4]; `None` → the
   `None` loader stored [L5, `LoaderOk`];
8. not `None`, `_bootstrap_external is None` → `NotImplementedError` [L6];
9. `NamespaceLoader.__new__` / `_path` store raising → propagates [L7]; `spec.loader = loader`
   raising → propagates [L8]; `module.__file__ = None` raising, `AttributeError` included (no
   `try`) → propagates [L9]; the new loader's store raising non-`AttributeError` → propagates
   [L10]; all succeeding → `st = some ld` [`LoaderOk`].
`__package__`, `:749-754`:
10. probe raising → propagates [P1]; `spec.parent` or the store raising non-`AttributeError` →
    propagates [P2]; outcomes [`PackageOk`].
`__spec__`, `:755-759`:
11. store raising non-`AttributeError` → propagates [S1]; otherwise its module or, refused with
    `AttributeError`, the same module [`StoreOk`].
`__path__`, `:760-767`:
12. probe raising → propagates [Q1]; `spec.submodule_search_locations` raising → propagates
    [Q2]; `None` → no store; not `None` → stored in a `try`, raising non-`AttributeError` →
    propagates [Q3]; outcomes [`PathOk`].
`__file__`, `:768-776`:
13. `spec.has_location` raising (any class) → propagates [F1]; its `bool()` raising →
    propagates [F2]; false → no probe, no store, `module` returned [F3];
14. true: probe raising → propagates [F4]; probe false → `module` returned [F5]; probe true:
    `spec.origin` or the store raising non-`AttributeError` → propagates [F6]; otherwise the
    stored (or, on `AttributeError`, unchanged) module returned [F7].

`O.isNone O.none = true` is the type invariant that `None is None`. -/
def InitModuleAttrsSteps : Prop :=
  ∀ (α : Type) (O : Ops α) (σ : Type) (MO : ModOps σ α) (bootExt : Bool) (mkNs : α → PyE α)
    (setSL : α → α → PyE Unit) (spec : α) (m : σ) (ov : Bool),
    O.isNone O.none = true →
    let run := initModuleAttrsG O MO bootExt mkNs setSL spec m ov
    -- N1
    (∀ e, ProbeErr MO ov m "__name__" e → run = .error e) ∧
    -- N2
    (∀ e, Probe O MO ov m "__name__" true → StoreErr MO m "__name__" (O.getattr spec "name") e →
      run = .error e) ∧
    ∀ m1, NameOk O MO spec ov m m1 →
    -- L1
    (∀ e, ProbeErr MO ov m1 "__loader__" e → run = .error e) ∧
    (Probe O MO ov m1 "__loader__" true →
      -- L2
      (∀ e, O.getattr spec "loader" = .error e → run = .error e) ∧
      ∀ l, O.getattr spec "loader" = .ok l →
        -- L3
        (O.isNone l = false → ∀ e, StoreErr MO m1 "__loader__" (.ok l) e → run = .error e) ∧
        (O.isNone l = true →
          -- L4
          (∀ e, O.getattr spec "submodule_search_locations" = .error e → run = .error e) ∧
          ∀ smsl, O.getattr spec "submodule_search_locations" = .ok smsl →
            -- L5
            (O.isNone smsl = true → ∀ e, StoreErr MO m1 "__loader__" (.ok l) e →
              run = .error e) ∧
            (O.isNone smsl = false →
              -- L6
              (bootExt = false → run = .error { cls := "NotImplementedError", msg := "" }) ∧
              (bootExt = true →
                -- L7
                (∀ e, mkNs smsl = .error e → run = .error e) ∧
                ∀ ld, mkNs smsl = .ok ld →
                  -- L8
                  (∀ e, setSL spec ld = .error e → run = .error e) ∧
                  (setSL spec ld = .ok () →
                    -- L9
                    (∀ e, MO.set m1 "__file__" O.none = .error e → run = .error e) ∧
                    -- L10
                    ∀ mf, MO.set m1 "__file__" O.none = .ok mf →
                      ∀ e, StoreErr MO mf "__loader__" (.ok ld) e → run = .error e))))) ∧
    ∀ m2 st, LoaderOk O MO bootExt mkNs setSL spec ov m1 m2 st →
    -- P1
    (∀ e, ProbeErr MO ov m2 "__package__" e → run = .error e) ∧
    -- P2
    (∀ e, Probe O MO ov m2 "__package__" true →
      StoreErr MO m2 "__package__" (O.getattr spec "parent") e → run = .error e) ∧
    ∀ m3, PackageOk O MO spec ov m2 m3 →
    -- S1
    (∀ e, StoreErr MO m3 "__spec__" (.ok spec) e → run = .error e) ∧
    ∀ m4, StoreOk MO m3 "__spec__" (.ok spec) m4 →
    -- Q1
    (∀ e, ProbeErr MO ov m4 "__path__" e → run = .error e) ∧
    (Probe O MO ov m4 "__path__" true →
      -- Q2
      (∀ e, O.getattr spec "submodule_search_locations" = .error e → run = .error e) ∧
      -- Q3
      ∀ smsl, O.getattr spec "submodule_search_locations" = .ok smsl → O.isNone smsl = false →
        ∀ e, StoreErr MO m4 "__path__" (.ok smsl) e → run = .error e) ∧
    ∀ m5, PathOk O MO spec ov m4 m5 →
    -- F1
    (∀ e, O.getattr spec "has_location" = .error e → run = .error e) ∧
    ∀ hl, O.getattr spec "has_location" = .ok hl →
      -- F2
      (∀ e, O.truthy hl = .error e → run = .error e) ∧
      -- F3
      (O.truthy hl = .ok false → run = .ok (m5, st)) ∧
      (O.truthy hl = .ok true →
        -- F4
        (∀ e, ProbeErr MO ov m5 "__file__" e → run = .error e) ∧
        -- F5
        (Probe O MO ov m5 "__file__" false → run = .ok (m5, st)) ∧
        (Probe O MO ov m5 "__file__" true →
          -- F6
          (∀ e, StoreErr MO m5 "__file__" (O.getattr spec "origin") e → run = .error e) ∧
          -- F7
          ∀ m6, StoreOk MO m5 "__file__" (O.getattr spec "origin") m6 → run = .ok (m6, st)))

section
variable {σ α : Type} (O : Ops α) (MO : ModOps σ α)

theorem iaName_ok (hN : O.isNone O.none = true) {spec : α} {ov : Bool} {m m1 : σ}
    (h : NameOk O MO spec ov m m1) : iaName O MO spec m ov = .ok m1 := by
  rcases h with ⟨hp, rfl⟩ | ⟨hp, hs⟩
  · simp [iaName, needSet_probe O MO hN hp, pure, Except.pure, bind, Except.bind]
  · simp [iaName, needSet_probe O MO hN hp, trySet_ok MO hs, bind, Except.bind]

theorem iaLoader_ok (hN : O.isNone O.none = true) {bootExt : Bool} {mkNs : α → PyE α}
    {setSL : α → α → PyE Unit} {spec : α} {ov : Bool} {m1 m2 : σ} {st : Option α}
    (h : LoaderOk O MO bootExt mkNs setSL spec ov m1 m2 st) :
    iaLoader O MO bootExt mkNs setSL spec m1 ov = .ok (m2, st) := by
  rcases h with ⟨hp, rfl, rfl⟩ | ⟨hp, l, hl, h⟩
  · simp [iaLoader, needSet_probe O MO hN hp, pure, Except.pure, bind, Except.bind]
  · rcases h with ⟨hn, hs, rfl⟩ | ⟨hn, smsl, hsm, hsn, hs, rfl⟩ |
      ⟨hn, smsl, ld, mf, hsm, hsn, hb, hmk, hset, hf, hs, rfl⟩
    · have ht : trySet MO m1 "__loader__" (.ok l) = .ok m2 := trySet_ok MO hs
      simp [iaLoader, needSet_probe O MO hN hp, hl, hn, ht, pure, Except.pure, bind, Except.bind]
    · have ht : trySet MO m1 "__loader__" (.ok l) = .ok m2 := trySet_ok MO hs
      simp [iaLoader, needSet_probe O MO hN hp, hl, hn, hsm, hsn, ht, pure, Except.pure, bind,
        Except.bind]
    · have ht : trySet MO mf "__loader__" (.ok ld) = .ok m2 := trySet_ok MO hs
      simp [iaLoader, needSet_probe O MO hN hp, hl, hn, hsm, hsn, hb, hmk, hset, hf, ht, pure,
        Except.pure, bind, Except.bind]

theorem iaPackage_ok (hN : O.isNone O.none = true) {spec : α} {ov : Bool} {m m1 : σ}
    (h : PackageOk O MO spec ov m m1) : iaPackage O MO spec m ov = .ok m1 := by
  rcases h with ⟨hp, rfl⟩ | ⟨hp, hs⟩
  · simp [iaPackage, needSet_probe O MO hN hp, pure, Except.pure, bind, Except.bind]
  · simp [iaPackage, needSet_probe O MO hN hp, trySet_ok MO hs, bind, Except.bind]

theorem iaPath_ok (hN : O.isNone O.none = true) {spec : α} {ov : Bool} {m m1 : σ}
    (h : PathOk O MO spec ov m m1) : iaPath O MO spec m ov = .ok m1 := by
  rcases h with ⟨hp, rfl⟩ | ⟨hp, smsl, hsm, ⟨hsn, rfl⟩ | ⟨hsn, hs⟩⟩
  · simp [iaPath, needSet_probe O MO hN hp, pure, Except.pure, bind, Except.bind]
  · simp [iaPath, needSet_probe O MO hN hp, hsm, hsn, pure, Except.pure, bind, Except.bind]
  · simp [iaPath, needSet_probe O MO hN hp, hsm, hsn, trySet_ok MO hs, bind, Except.bind]

/-- The body composed of its blocks: an exception of a block is the call's. -/
theorem run_blocks {bootExt : Bool} {mkNs : α → PyE α} {setSL : α → α → PyE Unit} {spec : α}
    {m : σ} {ov : Bool} :
    initModuleAttrsG O MO bootExt mkNs setSL spec m ov =
      (do
        let m ← iaName O MO spec m ov
        let (m, stored) ← iaLoader O MO bootExt mkNs setSL spec m ov
        let m ← iaPackage O MO spec m ov
        let m ← trySet MO m "__spec__" (pure spec)
        let m ← iaPath O MO spec m ov
        let m ← iaFile O MO spec m ov
        pure (m, stored)) := rfl

end

theorem initModuleAttrsSteps_proven : InitModuleAttrsSteps := by
  intro α O σ MO bootExt mkNs setSL spec m ov hN
  simp only [run_blocks]
  refine ⟨fun e h => ?_, fun e hp h => ?_, fun m1 hm1 => ?_⟩
  · simp [iaName, needSet_err O MO h, bind, Except.bind]
  · simp [iaName, needSet_probe O MO hN hp, trySet_err MO h, bind, Except.bind]
  have h1 := iaName_ok O MO hN hm1
  refine ⟨fun e h => ?_, fun hp => ⟨fun e h => ?_, fun l hl => ⟨fun hn e h => ?_, fun hn =>
    ⟨fun e h => ?_, fun smsl hsm => ⟨fun hsn e h => ?_, fun hsn => ⟨fun hb => ?_, fun hb =>
    ⟨fun e h => ?_, fun ld hmk => ⟨fun e h => ?_, fun hset => ⟨fun e h => ?_,
    fun mf hf e h => ?_⟩⟩⟩⟩⟩⟩⟩⟩, fun m2 st hm2 => ?_⟩
  · simp [h1, iaLoader, needSet_err O MO h, bind, Except.bind]
  · simp [h1, iaLoader, needSet_probe O MO hN hp, h, bind, Except.bind]
  · have ht : trySet MO m1 "__loader__" (.ok l) = .error e := trySet_err MO h
    simp [h1, iaLoader, needSet_probe O MO hN hp, hl, hn, ht, pure, Except.pure, bind, Except.bind]
  · simp [h1, iaLoader, needSet_probe O MO hN hp, hl, hn, h, bind, Except.bind]
  · have ht : trySet MO m1 "__loader__" (.ok l) = .error e := trySet_err MO h
    simp [h1, iaLoader, needSet_probe O MO hN hp, hl, hn, hsm, hsn, ht, pure, Except.pure, bind,
      Except.bind]
  · simp [h1, iaLoader, needSet_probe O MO hN hp, hl, hn, hsm, hsn, hb, bind, Except.bind, pure,
      Except.pure, throw, throwThe, MonadExceptOf.throw]
  · simp [h1, iaLoader, needSet_probe O MO hN hp, hl, hn, hsm, hsn, hb, h, bind, Except.bind, pure,
      Except.pure]
  · simp [h1, iaLoader, needSet_probe O MO hN hp, hl, hn, hsm, hsn, hb, hmk, h, bind, Except.bind,
      pure, Except.pure]
  · simp [h1, iaLoader, needSet_probe O MO hN hp, hl, hn, hsm, hsn, hb, hmk, hset, h, bind,
      Except.bind, pure, Except.pure]
  · have ht : trySet MO mf "__loader__" (.ok ld) = .error e := trySet_err MO h
    simp [h1, iaLoader, needSet_probe O MO hN hp, hl, hn, hsm, hsn, hb, hmk, hset, hf, ht, bind,
      Except.bind, pure, Except.pure]
  have h2 := iaLoader_ok O MO hN hm2
  refine ⟨fun e h => ?_, fun e hp h => ?_, fun m3 hm3 => ?_⟩
  · simp [h1, h2, iaPackage, needSet_err O MO h, bind, Except.bind]
  · simp [h1, h2, iaPackage, needSet_probe O MO hN hp, trySet_err MO h, bind, Except.bind]
  have h3 := iaPackage_ok O MO hN hm3
  refine ⟨fun e h => ?_, fun m4 hm4 => ?_⟩
  · have ht : trySet MO m3 "__spec__" (pure spec) = .error e := trySet_err MO h
    simp [h1, h2, h3, ht, bind, Except.bind]
  have h4 : trySet MO m3 "__spec__" (pure spec) = .ok m4 := trySet_ok MO hm4
  have h4a : trySet MO m3 "__spec__" (Except.ok spec) = .ok m4 := trySet_ok MO hm4
  refine ⟨fun e h => ?_, fun hp => ⟨fun e h => ?_, fun smsl hsm hsn e h => ?_⟩,
    fun m5 hm5 => ?_⟩
  · simp [h1, h2, h3, h4, iaPath, needSet_err O MO h, bind, Except.bind]
  · simp [h1, h2, h3, h4, iaPath, needSet_probe O MO hN hp, h, bind, Except.bind]
  · simp [h1, h2, h3, h4, iaPath, needSet_probe O MO hN hp, hsm, hsn, trySet_err MO h, bind,
      Except.bind]
  have h5 := iaPath_ok O MO hN hm5
  refine ⟨fun e h => ?_, fun hl hhl => ⟨fun e h => ?_, fun hf => ?_, fun ht => ⟨fun e h => ?_,
    fun hp => ?_, fun hp => ⟨fun e h => ?_, fun m6 h => ?_⟩⟩⟩⟩
  · simp [h1, h2, h3, h4, h4a, h5, iaFile, h, bind, Except.bind]
  · simp [h1, h2, h3, h4, h4a, h5, iaFile, hhl, h, bind, Except.bind]
  · simp [h1, h2, h3, h4, h4a, h5, iaFile, hhl, hf, bind, Except.bind, pure, Except.pure]
  · simp [h1, h2, h3, h4, h4a, h5, iaFile, hhl, ht, needSet_err O MO h, bind, Except.bind]
  · simp [h1, h2, h3, h4, h4a, h5, iaFile, hhl, ht, needSet_probe O MO hN hp, bind, Except.bind, pure,
      Except.pure]
  · simp [h1, h2, h3, h4, h4a, h5, iaFile, hhl, ht, needSet_probe O MO hN hp, trySet_err MO h, bind,
      Except.bind]
  · simp [h1, h2, h3, h4, h4a, h5, iaFile, hhl, ht, needSet_probe O MO hN hp, trySet_ok MO h, bind,
      Except.bind, pure, Except.pure]

/-- `_init_module_attrs`: the earlier worked rules (`InitModuleAttrsRules`) and every statement of
the body (`InitModuleAttrsSteps`). -/
def InitModuleAttrsAll : Prop := InitModuleAttrsRules ∧ InitModuleAttrsSteps

theorem initModuleAttrsAll_proven : InitModuleAttrsAll :=
  ⟨initModuleAttrsRules_proven, initModuleAttrsSteps_proven⟩

end PyLean.ImportSys.Spec
