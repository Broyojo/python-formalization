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
  unfold fixUpCheck ckState ckFile ckPath fAssert fAssertNoAttr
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
* a fresh package: the same `loader_state`, then (`spec.submodule_search_locations == []`) a
  `pkgdir` inserted at the front of `spec.submodule_search_locations` only when it is true, and
  `__file__` stored only when the filename is true; then when `module.__path__ != __path__` is
  false (the module's list is the spec's) nothing more, when true and `module.__path__ == []` it
  is extended by the spec's list, and otherwise `AssertionError`;
* fresh-branch assertions: a package's spec list not `[]`, a module's not `None`, or a module
  already having `__file__`, raise `AssertionError` (`:971`, `:975`, `:979`);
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
          -- a fresh non-package whose spec list is not None
          (∀ eP nm s2 sn s3 fn pd s4 path,
            O.truthy orn = .ok true →
            F.getM s1 "__path__" = .error eP → eP.cls = "AttributeError" →
            F.getM s1 "__name__" = .ok nm → F.isFrozenPkg nm s1 = (s2, .ok false) →
            F.getA s2 spec "name" = .ok sn → F.resolve orn sn false s2 = (s3, .ok (fn, pd)) →
            F.setA spec "loader_state" (F.mkState fn orn) s3 = (s4, .ok ()) →
            F.getA s4 spec "submodule_search_locations" = .ok path → O.isNone path = false →
            fixUpModule O F s = (s4, .error (assertErr "~__path__"))) ∧
          -- a fresh non-package that already has __file__
          (∀ eP nm s2 sn s3 fn pd s4 path v,
            O.truthy orn = .ok true →
            F.getM s1 "__path__" = .error eP → eP.cls = "AttributeError" →
            F.getM s1 "__name__" = .ok nm → F.isFrozenPkg nm s1 = (s2, .ok false) →
            F.getA s2 spec "name" = .ok sn → F.resolve orn sn false s2 = (s3, .ok (fn, pd)) →
            F.setA spec "loader_state" (F.mkState fn orn) s3 = (s4, .ok ()) →
            F.getA s4 spec "submodule_search_locations" = .ok path → O.isNone path = true →
            F.getM s4 "__file__" = .ok v →
            fixUpModule O F s = (s4, .error (assertErr "~module attribute"))) ∧
          -- a fresh package whose spec list is not []
          (∀ mp0 nm s2 sn s3 fn pd s4 path s5,
            O.truthy orn = .ok true →
            F.getM s1 "__path__" = .ok mp0 →
            F.getM s1 "__name__" = .ok nm → F.isFrozenPkg nm s1 = (s2, .ok true) →
            F.getA s2 spec "name" = .ok sn → F.resolve orn sn true s2 = (s3, .ok (fn, pd)) →
            F.setA spec "loader_state" (F.mkState fn orn) s3 = (s4, .ok ()) →
            F.getA s4 spec "submodule_search_locations" = .ok path →
            F.eqB path (F.mkList []) s4 = (s5, .ok false) →
            fixUpModule O F s = (s5, .error (assertErr "~__path__"))) ∧
          -- a fresh package: pkgdir inserted only when true, __file__ stored only when true
          (∀ mp0 nm s2 sn s3 fn pd s4 path s5 bp s6 eF bf s7 mp s8,
            O.truthy orn = .ok true →
            F.getM s1 "__path__" = .ok mp0 →
            F.getM s1 "__name__" = .ok nm → F.isFrozenPkg nm s1 = (s2, .ok true) →
            F.getA s2 spec "name" = .ok sn → F.resolve orn sn true s2 = (s3, .ok (fn, pd)) →
            F.setA spec "loader_state" (F.mkState fn orn) s3 = (s4, .ok ()) →
            F.getA s4 spec "submodule_search_locations" = .ok path →
            F.eqB path (F.mkList []) s4 = (s5, .ok true) → O.truthy pd = .ok bp →
            (if bp then ∃ p2, F.getA s5 spec "submodule_search_locations" = .ok p2 ∧
                F.insert0 p2 pd s5 = (s6, .ok ())
              else s6 = s5) →
            F.getM s6 "__file__" = .error eF → eF.cls = "AttributeError" →
            O.truthy fn = .ok bf →
            (if bf then F.setM "__file__" fn s6 = (s7, .ok ()) ∨
                ∃ e, F.setM "__file__" fn s6 = (s7, .error e) ∧ e.cls = "AttributeError"
              else s7 = s6) →
            F.getM s7 "__path__" = .ok mp →
            (∀ hl, F.neB mp path s7 = (s8, .ok false) →
              F.getA s8 spec "has_location" = .ok hl → O.truthy hl = .ok false →
              fixUpModule O F s = (s8, .ok O.none)) ∧
            (∀ mp2 s9 mp3 s10 hl, F.neB mp path s7 = (s8, .ok true) →
              F.getM s8 "__path__" = .ok mp2 → F.eqB mp2 (F.mkList []) s8 = (s9, .ok true) →
              F.getM s9 "__path__" = .ok mp3 → F.extend mp3 path s9 = (s10, .ok ()) →
              F.getA s10 spec "has_location" = .ok hl → O.truthy hl = .ok false →
              fixUpModule O F s = (s10, .ok O.none)) ∧
            (∀ mp2 s9 v, F.neB mp path s7 = (s8, .ok true) →
              F.getM s8 "__path__" = .ok mp2 → F.eqB mp2 (F.mkList []) s8 = (s9, .ok false) →
              F.getM s9 "__path__" = .ok v →
              fixUpModule O F s = (s9, .error (assertErr "~module.__path__"))))

/-- The already-fixed-up branch of `FrozenImporter._fix_up_module`, `:989-1020`, for ops that
change nothing and answer as given (`a == b` is `eqf a b`, `sorted(vars(state)) == [...]` is
`vb`; the spec's and state's attribute reads succeed; the module's raise or not): it only
asserts, and each assertion that fails raises `AssertionError` with nothing changed:
* `sorted(vars(state)) == ['filename', 'origname']`;
* a false `state.origname`: `state.filename is None`, then `__path__ == ([] if ispkg else None)`
  (`ispkg` is `spec.submodule_search_locations is not None`), and `__file__` is `None`;
* a true one: `state.filename == __file__` for the `__file__, pkgdir` that
  `cls._resolve_filename(state.origname, spec.name, ispkg)` gives, then `__path__ == [pkgdir]`
  when `pkgdir` is true, else `__path__ == ([] if ispkg else None)`;
* a true `__file__`: `module.__file__` exists (a bare assert) and equals it; a false one:
  `module` has no `__file__`;
* a package: `module.__path__` exists and equals `__path__`; a module: it has no `__path__`;
* `not spec.has_location`; with every assertion true the result is `None`. -/
def FixUpCheckRules : Prop :=
  ∀ (S α : Type) (O : Ops α) (F : FixOps S α) (s : S) (spec st path orn fl : α)
    (eqf : α → α → Bool) (vb bo : Bool),
    O.isNone O.none = true → O.truthy O.none = .ok false →
    F.getM s "__spec__" = .ok spec → F.getA s spec "loader_state" = .ok st → O.isNone st = false →
    F.getA s spec "submodule_search_locations" = .ok path →
    (∀ a b, F.eqB a b s = (s, .ok (eqf a b))) → F.varsOk st s = (s, .ok vb) →
    F.getA s st "origname" = .ok orn → O.truthy orn = .ok bo → F.getA s st "filename" = .ok fl →
    let ispkg := !O.isNone path
    let dflt := if ispkg then F.mkList [] else O.none
    let r := fixUpModule O F s
    (vb = false → r = (s, .error (assertErr "~"))) ∧
    (vb = true →
      (bo = false → O.isNone fl = false → r = (s, .error (assertErr "~"))) ∧
      (bo = false → O.isNone fl = true → eqf path dflt = false →
        r = (s, .error (assertErr "~"))) ∧
      (∀ sn file pd bp, bo = true → F.getA s spec "name" = .ok sn →
        F.resolve orn sn ispkg s = (s, .ok (file, pd)) → O.truthy pd = .ok bp →
        (eqf fl file = false → r = (s, .error (assertErr "~"))) ∧
        (eqf fl file = true → bp = true → eqf path (F.mkList [pd]) = false →
          r = (s, .error (assertErr "~"))) ∧
        (eqf fl file = true → bp = false → eqf path dflt = false →
          r = (s, .error (assertErr "~")))) ∧
      -- the state checks passed, with `__file__` the expected file
      ∀ file bfile,
        ((bo = false ∧ O.isNone fl = true ∧ eqf path dflt = true ∧ file = O.none) ∨
          (bo = true ∧ ∃ sn pd bp, F.getA s spec "name" = .ok sn ∧
            F.resolve orn sn ispkg s = (s, .ok (file, pd)) ∧ O.truthy pd = .ok bp ∧
            eqf fl file = true ∧ eqf path (if bp then F.mkList [pd] else dflt) = true)) →
        O.truthy file = .ok bfile →
        (bfile = true → ∀ e, F.getM s "__file__" = .error e → e.cls = "AttributeError" →
          r = (s, .error (assertErr ""))) ∧
        (bfile = true → ∀ v, F.getM s "__file__" = .ok v → eqf v file = false →
          r = (s, .error (assertErr "~"))) ∧
        (bfile = false → ∀ v, F.getM s "__file__" = .ok v →
          r = (s, .error (assertErr "~module attribute"))) ∧
        (((bfile = true ∧ ∃ v, F.getM s "__file__" = .ok v ∧ eqf v file = true) ∨
            (bfile = false ∧ ∃ e, F.getM s "__file__" = .error e ∧ e.cls = "AttributeError")) →
          (ispkg = true → ∀ e, F.getM s "__path__" = .error e → e.cls = "AttributeError" →
            r = (s, .error (assertErr ""))) ∧
          (ispkg = true → ∀ v, F.getM s "__path__" = .ok v → eqf v path = false →
            r = (s, .error (assertErr "~"))) ∧
          (ispkg = false → ∀ v, F.getM s "__path__" = .ok v →
            r = (s, .error (assertErr "~module attribute"))) ∧
          (((ispkg = true ∧ ∃ v, F.getM s "__path__" = .ok v ∧ eqf v path = true) ∨
              (ispkg = false ∧ ∃ e, F.getM s "__path__" = .error e ∧ e.cls = "AttributeError")) →
            ∀ hl bh, F.getA s spec "has_location" = .ok hl → O.truthy hl = .ok bh →
            r = (s, if bh then .error (assertErr "") else .ok O.none))))

theorem fixUpRules_proven : FixUpRules := by
  intro S α O F s
  refine ⟨fun e h => ?_, fun spec hsp => ⟨fun e h => ?_, fun st0 hst hn hEq hV hR => ?_,
    fun st0 hst hn => ⟨fun s1 e hp => ?_, fun s1 orn hp => ⟨fun ho => ?_,
    fun ho ispkg nm s2 hnm hpath hfp => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩⟩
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
  · simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fGetM, fGetA, hsp, hst, hn, hp]
  · simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fGetM, fGetA, fTruthy, hsp, hst, hn, hp, ho]
  · rcases hpath with ⟨⟨v, hpa⟩, rfl⟩ | ⟨e, hpa, hc, rfl⟩ <;>
      simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fGetM, fGetA, fHasM, fTruthy, hsp, hst, hn, hp, ho, hnm,
        hpa, hfp, *]
  · intro eP nm s2 sn s3 fn pd s4 path eF b s5 hl ho hpa hpc hnm hfp hsn hres hset hpath hpn
      hf hfc hb hs5 hhl hhlf
    cases b
    · simp only [Bool.false_eq_true, ite_false] at hs5; subst hs5
      simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fixUpTail, fAssertNoAttr, fGetM, fGetA, fHasM, fTruthy,
        hsp, hst, hn, hp, ho, hpa, hpc, hnm, hfp, hsn, hres, hset, hpath, hpn, hf, hfc, hb, hhl,
        hhlf]
    · simp only [ite_true] at hs5
      rcases hs5 with h5 | ⟨e, h5, hc5⟩
      · simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fixUpTail, fAssertNoAttr, fSetSwallow, fGetM, fGetA, fHasM,
          fTruthy, hsp, hst, hn, hp, ho, hpa, hpc, hnm, hfp, hsn, hres, hset, hpath, hpn, hf, hfc,
          hb, hhl, hhlf, h5]
      · simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fixUpTail, fAssertNoAttr, fSetSwallow, fGetM, fGetA, fHasM,
          fTruthy, hsp, hst, hn, hp, ho, hpa, hpc, hnm, hfp, hsn, hres, hset, hpath, hpn, hf, hfc,
          hb, hhl, hhlf, h5, hc5]
  · intro eP nm s2 sn s3 fn pd s4 path ho hpa hpc hnm hfp hsn hres hset hpath hpn
    simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fGetM, fGetA, fHasM, fTruthy, hsp, hst, hn, hp, ho, hpa, hpc,
      hnm, hfp, hsn, hres, hset, hpath, hpn]
  · intro eP nm s2 sn s3 fn pd s4 path v ho hpa hpc hnm hfp hsn hres hset hpath hpn hf
    simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fAssertNoAttr, fGetM, fGetA, fHasM, fTruthy, hsp, hst, hn, hp,
      ho, hpa, hpc, hnm, hfp, hsn, hres, hset, hpath, hpn, hf]
  · intro mp0 nm s2 sn s3 fn pd s4 path s5 ho hpa hnm hfp hsn hres hset hpath heq
    simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fGetM, fGetA, fHasM, fTruthy, hsp, hst, hn, hp, ho, hpa, hnm,
      hfp, hsn, hres, hset, hpath, heq]
  · intro mp0 nm s2 sn s3 fn pd s4 path s5 bp s6 eF bf s7 mp s8 ho hpa hnm hfp hsn hres hset
      hpath heq hpd hins hf hfc hfn hsf hmp
    cases bp <;> cases bf <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hins hsf
    all_goals first
      | (subst hins; subst hsf)
      | (obtain ⟨p2, hp2, hi⟩ := hins; subst hsf)
      | (subst hins; rcases hsf with hsf | ⟨e7, hsf, hc7⟩)
      | (obtain ⟨p2, hp2, hi⟩ := hins; rcases hsf with hsf | ⟨e7, hsf, hc7⟩)
    all_goals
      refine ⟨fun hl hne hhl hhlf => ?_, fun mp2 s9 mp3 s10 hl hne hm2 he2 hm3 hext hhl hhlf => ?_,
        fun mp2 s9 v hne hm2 he2 hv => ?_⟩
    all_goals simp [fixUpModule, fixUpFresh, fxSpecPath, fxFile, fxModPath, fixUpTail, fAssertNoAttr, fSetSwallow, fGetM, fGetA,
      fHasM, fTruthy, hsp, hst, hn, hp, ho, hpa, hnm, hfp, hsn, hres, hset, hpath, heq, hpd, hf,
      hfc, hfn, hmp, *]

theorem fixUpCheckRules_proven : FixUpCheckRules := by
  intro S α O F s spec st path orn fl eqf vb bo hnn hnt hsp hst hsn hpath hE hV horn hbo hfl
  dsimp only
  have base : fixUpModule O F s = (fixUpCheck O F spec st >>= fun _ => fixUpTail O F spec) s := by
    simp [fixUpModule, fGetM, fGetA, hsp, hst, hsn]
  rw [base]; clear base
  refine ⟨fun hv => ?_, fun hv => ⟨fun h1 h2 => ?_, fun h1 h2 h3 => ?_,
    fun sn file pd bp h1 hsn' hr hb => ⟨fun h4 => ?_, fun h4 h5 h6 => ?_, fun h4 h5 h6 => ?_⟩,
    fun file bfile hpre hbf => ?last⟩⟩
  case last =>
    rcases hpre with ⟨h0, hfn, hpd, rfl⟩ | ⟨h0, sn, pd, bp, hsn', hr, hb, he1, he2⟩ <;> cases h0
    all_goals (try (rw [hnt] at hbf; cases hbf))
    all_goals refine ⟨fun h1 e he hc => ?_, fun h1 v hv h2 => ?_, fun h1 v hv => ?_,
      fun hfile => ⟨fun h3 e' he' hc' => ?_, fun h3 v' hv' h4 => ?_, fun h3 v' hv' => ?_,
        fun hpth hl bh hh hhb => ?_⟩⟩
    all_goals (try cases h1)
    all_goals (try rcases hfile with ⟨hb1, vf, hvf, hef⟩ | ⟨hb1, ef, hef, hcf⟩)
    all_goals (try cases hb1)
    all_goals (try rcases hpth with ⟨hp1, vp, hvp, hep⟩ | ⟨hp1, ep, hep, hcp⟩)
    all_goals (try cases bp)
    all_goals (try cases bh)
    all_goals by_cases hpn : O.isNone path
    all_goals (try simp only [hpn, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq_false] at hp1)
    all_goals (try simp only [hpn, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq_false] at h3)
    all_goals (try simp only [hpn, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false] at hpd)
    all_goals (try simp only [hpn, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.true_eq_false, ite_true, ite_false] at he2)
    all_goals (try simp only [hpn, Bool.not_true, Bool.not_false] at hr)
    all_goals simp [fixUpCheck, ckState, ckFile, ckPath, fixUpTail, fAssert, fAssertNoAttr, fHasM, fGetM, fGetA, fTruthy,
      hpath, hV, hv, hE, horn, hbo, hfl, hnn, hnt, hpn, *]
  · subst hv
    simp [fixUpCheck, ckState, ckFile, ckPath, fAssert, fGetA, hpath, hV]
  · subst hv h1
    simp [fixUpCheck, ckState, ckFile, ckPath, fAssert, fGetA, fTruthy, hpath, hV, horn, hbo, hfl, h2]
  · subst hv h1
    by_cases hpn : O.isNone path <;> simp only [hpn, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at h3 <;>
      simp [fixUpCheck, ckState, ckFile, ckPath, fAssert, fGetA, fTruthy, hpath, hV, horn, hbo, hfl, h2, hE, h3, hpn]
  all_goals subst hv h1
  all_goals by_cases hpn : O.isNone path
  all_goals (try simp only [hpn, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at hr)
  all_goals (try simp only [hpn, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at h6)
  all_goals (try subst h5)
  all_goals simp [fixUpCheck, ckState, ckFile, ckPath, fAssert, fGetA, fTruthy, hpath, hV, horn, hbo, hfl, hE, hpn, hsn',
    hr, hb, *]

/-- `FrozenImporter._fix_up_module`: the fresh branch and propagation (`FixUpRules`) and the
checking branch (`FixUpCheckRules`). -/
def FixUpModuleRules : Prop := FixUpRules ∧ FixUpCheckRules

theorem fixUpModuleRules_proven : FixUpModuleRules := ⟨fixUpRules_proven, fixUpCheckRules_proven⟩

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
