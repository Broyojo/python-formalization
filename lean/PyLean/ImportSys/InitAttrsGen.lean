import PyLean.ImportSys.SpecMore

/-!
`_init_module_attrs(spec, module, *, override=False)`, `Lib/importlib/_bootstrap.py:713-776`
(CPython 3.15.2), for any spec object, any module object (whose attribute stores may raise) and
both values of `override`.
-/

namespace PyLean.ImportSys.Spec

open PyLean.ImportSys

/-- A module object's attribute access, with state `σ`: `module.k` and `module.k = v`, both
fallible (a module type may refuse a store with `AttributeError` or anything else). -/
structure ModOps (σ α : Type) where
  get : σ → String → PyE α
  set : σ → String → α → PyE σ

section
variable {σ α : Type} (O : Ops α) (MO : ModOps σ α)

/-- `getattr(module, k, None)`. -/
def getattrDM (m : σ) (k : String) : PyE α :=
  match MO.get m k with
  | .error e => if e.cls = "AttributeError" then pure O.none else throw e
  | .ok v => pure v

/-- `override or getattr(module, k, None) is None` (the lookup only without `override`). -/
def needSet (override : Bool) (m : σ) (k : String) : PyE Bool :=
  if override then pure true else do
    let v ← getattrDM O MO m k
    pure (O.isNone v)

/-- `try: module.k = <val> except AttributeError: pass`: the value expression is inside the
`try`, so an `AttributeError` computing it is swallowed too. -/
def trySet (m : σ) (k : String) (val : PyE α) : PyE σ :=
  match (do let v ← val; MO.set m k v) with
  | .error e => if e.cls = "AttributeError" then pure m else throw e
  | .ok m' => pure m'

/-- The `__name__` block, `:716-721`. -/
def iaName (spec : α) (m : σ) (override : Bool) : PyE σ := do
  if ← needSet O MO override m "__name__" then
    trySet MO m "__name__" (O.getattr spec "name") else pure m

/-- The `__loader__` block, `:722-748`: the module's state and the loader stored on the spec, if
any. -/
def iaLoader (bootExt : Bool) (mkNs : α → PyE α) (setSpecLoader : α → α → PyE Unit)
    (spec : α) (m : σ) (override : Bool) : PyE (σ × Option α) := do
  if ← needSet O MO override m "__loader__" then do
    let loader ← O.getattr spec "loader"
    let (loader, m, stored) ← if O.isNone loader then do
        let smsl ← O.getattr spec "submodule_search_locations"
        if !O.isNone smsl then do
          if !bootExt then throw { cls := "NotImplementedError", msg := "" }
          let path ← O.getattr spec "submodule_search_locations"
          let ld ← mkNs path
          setSpecLoader spec ld
          -- :744, outside any `try`
          let m ← MO.set m "__file__" O.none
          pure (ld, m, some ld)
        else pure (loader, m, none)
      else pure (loader, m, none)
    let m ← trySet MO m "__loader__" (pure loader)
    pure (m, stored)
  else pure (m, none)

/-- The `__package__` block, `:749-754`. -/
def iaPackage (spec : α) (m : σ) (override : Bool) : PyE σ := do
  if ← needSet O MO override m "__package__" then
    trySet MO m "__package__" (O.getattr spec "parent") else pure m

/-- The `__path__` block, `:760-767`. -/
def iaPath (spec : α) (m : σ) (override : Bool) : PyE σ := do
  if ← needSet O MO override m "__path__" then do
    let smsl ← O.getattr spec "submodule_search_locations"
    if !O.isNone smsl then
      trySet MO m "__path__" (O.getattr spec "submodule_search_locations")
    else pure m
  else pure m

/-- The `__file__` block, `:768-776`. -/
def iaFile (spec : α) (m : σ) (override : Bool) : PyE σ := do
  let hl ← O.getattr spec "has_location"
  if ← O.truthy hl then
    if ← needSet O MO override m "__file__" then
      trySet MO m "__file__" (O.getattr spec "origin") else pure m
  else pure m

/-- `_init_module_attrs(spec, module, *, override)`, `:713-776`. `bootExt` is
`_bootstrap_external is not None`; `mkNs path` is `NamespaceLoader.__new__(NamespaceLoader)` with
`_path = path` (`:732-733`); `setSpecLoader spec v` is `spec.loader = v` (`:734`, fallible).
Returns the module's state and the loader stored on the spec, if any. -/
def initModuleAttrsG (bootExt : Bool) (mkNs : α → PyE α) (setSpecLoader : α → α → PyE Unit)
    (spec : α) (m : σ) (override : Bool) : PyE (σ × Option α) := do
  -- __name__, :716-721
  let m ← iaName O MO spec m override
  -- __loader__, :722-748
  let (m, stored) ← iaLoader O MO bootExt mkNs setSpecLoader spec m override
  -- __package__, :749-754
  let m ← iaPackage O MO spec m override
  -- __spec__, :755-759
  let m ← trySet MO m "__spec__" (pure spec)
  -- __path__, :760-767
  let m ← iaPath O MO spec m override
  -- __file__, :768-776
  let m ← iaFile O MO spec m override
  pure (m, stored)

end

/-- A plain module (`types.ModuleType`): its `__dict__`, every store succeeds. -/
def plainMod (α : Type) : ModOps (ModRec α) α where
  get m k := match m.dict.lookup k with
    | some v => pure v
    | none => throw (.attrError s!"~module has no attribute '{k}'")
  set m k v := pure (m.set k v)

/-- `_init_module_attrs`, `Lib/importlib/_bootstrap.py:713-776`, for any spec object (attribute
reads may raise), any `NamespaceLoader` construction and `spec.loader` store:
* `override=True`, a plain module, a spec whose attributes read as `n`, `l` (not `None`), `p`,
  `smsl`, `hl`, `o`: the module gets `__name__ = n`, `__loader__ = l`, `__package__ = p`,
  `__spec__ = spec`, then `__path__ = smsl` unless it is `None`, then `__file__ = o` when
  `bool(hl)`, in that order, whatever it held before;
* namespace package (`override=True`, plain module, `loader is None`, `smsl` not `None`): without
  `_bootstrap_external` `NotImplementedError`; otherwise a `NamespaceLoader` over `smsl` is stored
  on the spec and the module, and `__file__ = None` is set before `__loader__`;
* `override=False`, any module whose five attributes are all present and not `None`: only
  `__spec__` is stored (`spec.has_location` is still read);
* a module that refuses every store with `AttributeError` and a spec with a loader: nothing is
  stored and no exception escapes; but with a namespace spec the unguarded
  `module.__file__ = None` (`:744`) raises that `AttributeError`;
* a store raising anything else propagates (`__name__` first);
* the reads outside any `try` propagate whatever they raise, `AttributeError` included:
  `spec.loader` (`:724`), `spec.has_location` and its `bool()` (`:769`), so neither is
  `getattr(spec, k, default)`;
* `override=False` on a plain module whose `__name__` and `__loader__` are set: `__package__`,
  `__path__` (if `spec.submodule_search_locations` is not `None`) and `__file__` (if
  `bool(spec.has_location)`) are each stored when the module lacks the attribute or holds `None`
  there, and left as they are when it holds anything else (`:750`, `:761`, `:770`), so
  `module_from_spec`'s fresh module (`__package__ = None`) gets `spec.parent`;
* the probe `getattr(module, k, None)` (`:717`) turns only an `AttributeError` into `None` (the
  store is then attempted, so its non-`AttributeError` exception escapes) and propagates any other
  exception. -/
def InitModuleAttrsRules : Prop :=
  ∀ (α : Type) (O : Ops α) (bootExt : Bool) (mkNs : α → PyE α) (setSL : α → α → PyE Unit)
    (spec : α),
    -- override=True on a plain module
    (∀ (m : ModRec α) (n l p smsl hl o : α) (b : Bool),
      O.getattr spec "name" = .ok n → O.getattr spec "loader" = .ok l → O.isNone l = false →
      O.getattr spec "parent" = .ok p → O.getattr spec "submodule_search_locations" = .ok smsl →
      O.getattr spec "has_location" = .ok hl → O.truthy hl = .ok b → O.getattr spec "origin" = .ok o →
      initModuleAttrsG O (plainMod α) bootExt mkNs setSL spec m true =
        let m1 := (((m.set "__name__" n).set "__loader__" l).set "__package__" p).set "__spec__" spec
        let m2 := if O.isNone smsl then m1 else m1.set "__path__" smsl
        .ok (if b then m2.set "__file__" o else m2, none)) ∧
    -- namespace package, override=True on a plain module
    (∀ (m : ModRec α) (n smsl : α),
      O.getattr spec "name" = .ok n → O.getattr spec "loader" = .ok O.none → O.isNone O.none = true →
      O.getattr spec "submodule_search_locations" = .ok smsl → O.isNone smsl = false →
      (bootExt = false → initModuleAttrsG O (plainMod α) bootExt mkNs setSL spec m true =
        .error { cls := "NotImplementedError", msg := "" }) ∧
      (∀ ld p hl, bootExt = true → mkNs smsl = .ok ld → setSL spec ld = .ok () →
        O.getattr spec "parent" = .ok p → O.getattr spec "has_location" = .ok hl →
        O.truthy hl = .ok false →
        initModuleAttrsG O (plainMod α) bootExt mkNs setSL spec m true =
          .ok (((((((m.set "__name__" n).set "__file__" O.none).set "__loader__" ld).set
            "__package__" p).set "__spec__" spec).set "__path__" smsl), some ld))) ∧
    -- override=False keeps present attributes
    (∀ (σ : Type) (MO : ModOps σ α) (m m' : σ) (hl : α) (b : Bool),
      (∀ k, k ∈ ["__name__", "__loader__", "__package__", "__path__", "__file__"] →
        ∃ v, MO.get m k = .ok v ∧ O.isNone v = false) →
      MO.set m "__spec__" spec = .ok m' →
      (∀ k, k ∈ ["__path__", "__file__"] → ∃ v, MO.get m' k = .ok v ∧ O.isNone v = false) →
      O.getattr spec "has_location" = .ok hl → O.truthy hl = .ok b →
      initModuleAttrsG O MO bootExt mkNs setSL spec m false = .ok (m', none)) ∧
    -- a module refusing every store with AttributeError
    (∀ (σ : Type) (MO : ModOps σ α) (m : σ) (ov : Bool) (l hl : α) (b : Bool),
      (∀ k v, ∃ e, MO.set m k v = .error e ∧ e.cls = "AttributeError") →
      (∀ k, MO.get m k = .ok O.none) → O.isNone O.none = true →
      O.getattr spec "loader" = .ok l → O.isNone l = false →
      O.getattr spec "has_location" = .ok hl → O.truthy hl = .ok b →
      (∃ smsl, O.getattr spec "submodule_search_locations" = .ok smsl) →
      (∀ k, k ∈ ["name", "parent", "origin"] → (∃ v, O.getattr spec k = .ok v) ∨
        ∃ e, O.getattr spec k = .error e ∧ e.cls = "AttributeError") →
      initModuleAttrsG O MO bootExt mkNs setSL spec m ov = .ok (m, none)) ∧
    (∀ (σ : Type) (MO : ModOps σ α) (m : σ) (n smsl ld : α) (e e' : Exc),
      MO.get m "__name__" = .ok O.none → MO.get m "__loader__" = .ok O.none →
      O.isNone O.none = true → O.getattr spec "name" = .ok n →
      MO.set m "__name__" n = .error e' → e'.cls = "AttributeError" →
      O.getattr spec "loader" = .ok O.none →
      O.getattr spec "submodule_search_locations" = .ok smsl → O.isNone smsl = false →
      bootExt = true → mkNs smsl = .ok ld → setSL spec ld = .ok () →
      MO.set m "__file__" O.none = .error e →
      initModuleAttrsG O MO bootExt mkNs setSL spec m false = .error e) ∧
    -- another exception from a store propagates
    (∀ (σ : Type) (MO : ModOps σ α) (m : σ) (n : α) (e : Exc),
      O.getattr spec "name" = .ok n → MO.set m "__name__" n = .error e → e.cls ≠ "AttributeError" →
      initModuleAttrsG O MO bootExt mkNs setSL spec m true = .error e) ∧
    -- `spec.loader` raising (any class) propagates
    (∀ (m : ModRec α) (n : α) (e : Exc),
      O.getattr spec "name" = .ok n → O.getattr spec "loader" = .error e →
      initModuleAttrsG O (plainMod α) bootExt mkNs setSL spec m true = .error e) ∧
    -- `spec.has_location` raising (any class), or its `bool()` raising, propagates
    (∀ (m : ModRec α) (n l p smsl : α) (e : Exc),
      O.getattr spec "name" = .ok n → O.getattr spec "loader" = .ok l → O.isNone l = false →
      O.getattr spec "parent" = .ok p → O.getattr spec "submodule_search_locations" = .ok smsl →
      (O.getattr spec "has_location" = .error e ∨
        ∃ hl, O.getattr spec "has_location" = .ok hl ∧ O.truthy hl = .error e) →
      initModuleAttrsG O (plainMod α) bootExt mkNs setSL spec m true = .error e) ∧
    -- `getattr(module, '__name__', None)` raising: only `AttributeError` reads as `None`
    (∀ (σ : Type) (MO : ModOps σ α) (m : σ) (e : Exc),
      MO.get m "__name__" = .error e → e.cls ≠ "AttributeError" →
      initModuleAttrsG O MO bootExt mkNs setSL spec m false = .error e) ∧
    (∀ (σ : Type) (MO : ModOps σ α) (m : σ) (n : α) (e e' : Exc),
      MO.get m "__name__" = .error e → e.cls = "AttributeError" → O.isNone O.none = true →
      O.getattr spec "name" = .ok n →
      MO.set m "__name__" n = .error e' → e'.cls ≠ "AttributeError" →
      initModuleAttrsG O MO bootExt mkNs setSL spec m false = .error e') ∧
    -- override=False on a plain module with `__name__` and `__loader__` set: each of
    -- `__package__`, `__path__` (when `smsl` is not `None`) and `__file__` (when `bool(hl)`) is
    -- stored exactly when the module lacks it or holds `None`, and kept otherwise
    (∀ (m : ModRec α) (vn vl p smsl hl o : α) (b : Bool),
      O.isNone O.none = true →
      m.dict.lookup "__name__" = some vn → O.isNone vn = false →
      m.dict.lookup "__loader__" = some vl → O.isNone vl = false →
      O.getattr spec "parent" = .ok p → O.getattr spec "submodule_search_locations" = .ok smsl →
      O.getattr spec "has_location" = .ok hl → O.truthy hl = .ok b →
      O.getattr spec "origin" = .ok o →
      let need (k : String) : Bool := match m.dict.lookup k with
        | some v => O.isNone v
        | none => true
      let m1 := if need "__package__" then m.set "__package__" p else m
      let m2 := m1.set "__spec__" spec
      let m3 := if need "__path__" && !O.isNone smsl then m2.set "__path__" smsl else m2
      initModuleAttrsG O (plainMod α) bootExt mkNs setSL spec m false =
        .ok (if b && need "__file__" then m3.set "__file__" o else m3, none))

theorem trySet_refuse {σ α : Type} (MO : ModOps σ α) (m : σ) (k : String)
    (val : PyE α) (hs : ∀ v, ∃ e, MO.set m k v = .error e ∧ e.cls = "AttributeError")
    (hv : (∃ v, val = .ok v) ∨ ∃ e, val = .error e ∧ e.cls = "AttributeError") :
    trySet MO m k val = .ok m := by
  rcases hv with ⟨v, hv⟩ | ⟨e, hv, hc⟩
  · obtain ⟨e, he, hc⟩ := hs v
    simp [trySet, hv, he, hc, bind, Except.bind, pure, Except.pure]
  · simp [trySet, hv, hc, bind, Except.bind, pure, Except.pure]

theorem beq_false_of_ne {k k' : String} (h : k ≠ k') : (k' == k) = false := by
  cases hh : (k' == k)
  · rfl
  · exact absurd (beq_iff_eq.mp hh).symm h

theorem lookup_map_set_ne {α : Type} (k k' : String) (v : α) (h : k ≠ k') :
    ∀ l : List (String × α),
      (l.map fun p => if p.1 == k then (k, v) else p).lookup k' = l.lookup k'
  | [] => rfl
  | (a, b) :: t => by
    have ih := lookup_map_set_ne k k' v h t
    simp only [List.map_cons]
    by_cases ha : (a == k) = true
    · have hak : a = k := beq_iff_eq.mp ha
      subst hak
      simp only [ha, ite_true, List.lookup, beq_false_of_ne h, ih]
    · simp only [ha, Bool.false_eq_true, ite_false, List.lookup, ih]

theorem lookup_append_ne {α : Type} (k k' : String) (v : α) (h : k ≠ k') :
    ∀ l : List (String × α), (l ++ [(k, v)]).lookup k' = l.lookup k'
  | [] => by simp only [List.nil_append, List.lookup, beq_false_of_ne h]
  | (a, b) :: t => by
    have ih := lookup_append_ne k k' v h t
    simp only [List.cons_append, List.lookup, ih]

theorem ModRec.lookup_set_ne {α : Type} (m : ModRec α) (k k' : String) (v : α) (h : k ≠ k') :
    (m.set k v).dict.lookup k' = m.dict.lookup k' := by
  unfold ModRec.set
  split
  · exact lookup_map_set_ne k k' v h m.dict
  · exact lookup_append_ne k k' v h m.dict

theorem initModuleAttrsRules_proven : InitModuleAttrsRules := by
  intro α O bootExt mkNs setSL spec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n l p smsl hl o b hn hl0 hln hp hs hh hb ho
    by_cases hsn : O.isNone smsl <;> cases b <;>
      simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, trySet, plainMod, hn, hl0, hln, hp, hs, hh, hb, ho, hsn,
        bind, Except.bind, pure, Except.pure]
  · intro m n smsl hn hl0 hnn hs hsn
    refine ⟨fun hb => ?_, fun ld p hl hb hmk hset hp hh hhf => ?_⟩
    · simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, trySet, plainMod, hn, hl0, hnn, hs, hsn, hb,
        bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    · simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, trySet, plainMod, hn, hl0, hnn, hs, hsn, hb, hmk, hset, hp,
        hh, hhf, bind, Except.bind, pure, Except.pure]
  · intro σ MO m m' hl b hpres hset hpres' hh hb
    obtain ⟨v1, h1, n1⟩ := hpres "__name__" (by simp)
    obtain ⟨v2, h2, n2⟩ := hpres "__loader__" (by simp)
    obtain ⟨v3, h3, n3⟩ := hpres "__package__" (by simp)
    obtain ⟨v4, h4, n4⟩ := hpres' "__path__" (by simp)
    obtain ⟨v5, h5, n5⟩ := hpres' "__file__" (by simp)
    cases b <;>
      simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, getattrDM, trySet, h1, n1, h2, n2, h3, n3, h4, n4, h5, n5,
        hset, hh, hb, bind, Except.bind, pure, Except.pure]
  · intro σ MO m ov l hl b hs hg hnn hl0 hln hh hb ⟨smsl, hsm⟩ hattrs
    have t1 := trySet_refuse MO m "__name__" (O.getattr spec "name") (hs "__name__")
      (hattrs "name" (by simp))
    have t2 := trySet_refuse MO m "__loader__" (Except.ok l) (hs "__loader__") (.inl ⟨l, rfl⟩)
    have t3 := trySet_refuse MO m "__package__" (O.getattr spec "parent") (hs "__package__")
      (hattrs "parent" (by simp))
    have t4 := trySet_refuse MO m "__spec__" (Except.ok spec) (hs "__spec__") (.inl ⟨spec, rfl⟩)
    have t5 := trySet_refuse MO m "__path__" (Except.ok smsl)
      (hs "__path__") (.inl ⟨smsl, rfl⟩)
    have t6 := trySet_refuse MO m "__file__" (O.getattr spec "origin") (hs "__file__")
      (hattrs "origin" (by simp))
    cases ov <;> cases b <;> by_cases hsn : O.isNone smsl <;>
      simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, getattrDM, hg, hnn, hl0, hln, hh, hb, hsm, hsn,
        t1, t2, t3, t4, t5, t6, bind, Except.bind, pure, Except.pure]
  · intro σ MO m n smsl ld e e' hg1 hg2 hnn hn hs hc hl0 hsm hsn hb hmk hset hf
    simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, getattrDM, trySet, hg1, hg2, hnn, hn, hs, hc, hl0, hsm, hsn,
      hb, hmk, hset, hf, bind, Except.bind, pure, Except.pure]
  · intro σ MO m n e hn hs hc
    simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, trySet, hn, hs, hc, bind, Except.bind, pure, Except.pure,
      throw, throwThe, MonadExceptOf.throw]
  · intro m n e hn hl
    simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, trySet, plainMod, hn, hl, bind, Except.bind, pure, Except.pure]
  · intro m n l p smsl e hn hl hln hp hs hh
    rcases hh with hh | ⟨hl', hh, hb⟩
    · by_cases hsn : O.isNone smsl <;>
        simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, trySet, plainMod, hn, hl, hln, hp, hs, hh, hsn,
          bind, Except.bind, pure, Except.pure]
    · by_cases hsn : O.isNone smsl <;>
        simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, trySet, plainMod, hn, hl, hln, hp, hs, hh, hb, hsn,
          bind, Except.bind, pure, Except.pure]
  · intro σ MO m e hg hc
    simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, getattrDM, hg, hc, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]
  · intro σ MO m n e e' hg hc hnn hn hs hc'
    simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, getattrDM, trySet, hg, hc, hnn, hn, hs, hc', bind, Except.bind,
      pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  · intro m vn vl p smsl hl o b hnn hgn hvn hgl hvl hp hs hh hb ho
    dsimp only
    have ne1 : ("__package__" : String) ≠ "__path__" := by decide
    have ne2 : ("__package__" : String) ≠ "__file__" := by decide
    have ne3 : ("__spec__" : String) ≠ "__path__" := by decide
    have ne4 : ("__spec__" : String) ≠ "__file__" := by decide
    have ne5 : ("__path__" : String) ≠ "__file__" := by decide
    have sp : ∀ k, m.dict.lookup k = none ∨ ∃ v, m.dict.lookup k = some v := by
      intro k; cases m.dict.lookup k <;> simp
    rcases sp "__package__" with hP | ⟨vp, hP⟩ <;>
    rcases sp "__path__" with hQ | ⟨vq, hQ⟩ <;>
    rcases sp "__file__" with hF | ⟨vf, hF⟩ <;>
    cases b <;> by_cases hsn : O.isNone smsl <;>
    (try by_cases hvp : O.isNone vp) <;> (try by_cases hvq : O.isNone vq) <;>
    (try by_cases hvf : O.isNone vf) <;>
      simp [initModuleAttrsG, iaName, iaLoader, iaPackage, iaPath, iaFile, needSet, getattrDM, trySet, plainMod, hgn, hvn, hgl, hvl, hp, hs, hh,
        hb, ho, hnn, hsn, hP, hQ, hF, ModRec.lookup_set_ne, ne1, ne2, ne3, ne4, ne5,
        Exc.attrError, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, *]

end PyLean.ImportSys.Spec
