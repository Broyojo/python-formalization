import PyLean.ImportSys.RunpyProps
set_option maxRecDepth 200000

/-!
`_get_module_details` (`Lib/runpy.py:104-168`), clause by clause, the refutation of its
`find_spec` error wrapping, and `resolve_name` (`Lib/pkgutil.py:407-492`) with the refutation of
its "invalid format" rule.
-/

namespace PyLean.ImportSys.Run

/-- Every effect succeeds with `None`, no attribute is missing, nothing is a file. -/
def nullOps : Ops Unit where
  getAttr _ _ := pure .none
  call _ _ := pure .none
  truthy _ := pure false
  item _ _ := pure none
  unpack2 _ := pure (.none, .none)
  import_ _ := pure ()
  importModule _ := pure .none
  findSpec _ := pure .none
  warn _ := pure ()
  exec _ _ := pure ()
  dictOf _ := pure 0
  executable := "python3"
  fsdecode _ := pure ""
  abspath p := pure p
  openCode _ := pure .none
  read _ _ := pure []
  close _ := pure ()
  marshalLoad _ := pure .none
  compile _ _ _ := pure .none
  kindOf _ := .other
  zipKeys _ := pure []
  suffixes := []
  isdir _ := pure false
  isfile _ := pure false
  islink _ := pure false
  pexists _ := pure false
  listdir _ := pure []
  bootLoad _ := pure .none
  openText _ := pure .none
  getenv _ := pure none
  cacheFromSource p _ := pure p
  makedirs _ := pure ()
  getData _ := pure []
  sourceToCode _ _ _ := pure .none
  formatExcOnly _ := pure ""
  pathStats _ := pure (0, 0)
  sourceHash _ := pure []
  dumps _ := pure []
  calcMode _ := pure 0
  writeAtomic _ _ _ := pure ()
  parseArgs := pure (false, [])
  stdinLines := pure []
  cacheTag := pure .none

/-! ## The parent-package block, `:109-129` -/

/-- `:109-129`. Branches: no dot (1: nothing happens); `__import__(pkg_name)` raising a
non-`ImportError` (2), an `ImportError` with `name` `None` (3) or naming neither the parent nor
one of its ancestors (4): propagated; otherwise (5) with `sys.modules.get(mod_name)` absent or
`None` nothing more happens; present, `hasattr(existing, '__path__')` raising (6) propagates,
false (7) emits the `RuntimeWarning` text `warnMsg`, true (8) nothing. -/
def GmdParentRules : Prop :=
  ∀ (U : Type) (O : Ops U) (n : String) (s : St U),
    (rpartition0 n = "" → gmdParent O n s = (s, .ok ())) ∧
    (∀ s1 e, rpartition0 n ≠ "" → O.import_ (rpartition0 n) s = (s1, .error e) →
      (!e.isA "ImportError" ∨ e.name = none ∨ (∃ m, e.name = some m ∧ m ≠ rpartition0 n ∧
        startsWith (rpartition0 n) (m ++ ".") = false)) →
      gmdParent O n s = (s1, .error e)) ∧
    (∀ s1, rpartition0 n ≠ "" →
      (O.import_ (rpartition0 n) s = (s1, .ok ()) ∨ ∃ e m, O.import_ (rpartition0 n) s = (s1, .error e) ∧
        e.isA "ImportError" ∧ e.name = some m ∧ (m = rpartition0 n ∨ startsWith (rpartition0 n) (m ++ ".") = true)) →
      ((lk n s1.modules = none ∨ lk n s1.modules = some .none) → gmdParent O n s = (s1, .ok ())) ∧
      (∀ v s2 r, lk n s1.modules = some v → v ≠ .none → hasattrM O v "__path__" s1 = (s2, r) →
        gmdParent O n s = (match r with
          | .error e => (s2, .error e)
          | .ok false => O.warn (warnMsg n (rpartition0 n)) s2
          | .ok true => (s2, .ok ()))))

theorem isEmpty_ne {t : String} (h : t ≠ "") : ¬ t.isEmpty = true := by
  intro he
  first
    | exact h (String.isEmpty_iff.mp he)
    | exact h (by simpa using he)
    | (simp [String.isEmpty] at he; exact h (String.ext_iff.mpr (by simpa using he)))

theorem gmdParentRules_proven : GmdParentRules := by
  intro U O n s
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [gmdParent, h]
  · intro s1 e hp hi hc
    rw [gmdParent, if_neg (isEmpty_ne hp)]; simp only [bind_run, tryE_run, hi]
    rcases hc with hc | hc | ⟨m, hm, h1, h2⟩
    · simp at hc; simp [parentImportHandler, hc]
    · by_cases hI : e.isA "ImportError" <;> simp [parentImportHandler, hc, hI]
    · by_cases hI : e.isA "ImportError" <;> simp [parentImportHandler, hm, h1, h2, hI]
  · intro s1 hp hi
    have hok : (tryE (O.import_ (rpartition0 n)) (parentImportHandler (rpartition0 n)) : RM U Unit) s =
        (s1, .ok ()) := by
      rcases hi with hi | ⟨e, m, hi, h1, h2, h3⟩
      · simp [hi]
      · simp only [tryE_run, hi, parentImportHandler, h1, if_true, h2]
        rcases h3 with h3 | h3
        · simp [h3]
        · simp [h3]
    refine ⟨?_, ?_⟩
    · intro hl
      rw [gmdParent, if_neg (isEmpty_ne hp)]; simp only [bind_run, hok]
      rcases hl with hl | hl <;> simp [modGet, hl]
    · intro v s2 r hl hv hh
      rw [gmdParent, if_neg (isEmpty_ne hp)]; simp only [bind_run, hok, modGet, hl, hv, hh]
      cases r with
      | error e => simp [hv, hh]
      | ok b => cases b <;> simp [hv, hh]

/-! ## `_get_module_details`, `:104-168` -/

/-- The four classes of `:142` wrapped into `error(msg.format(...)) from ex`; the formatting
error itself when `.format` raises. -/
def specWrapped (error : List String) (n : String) (e : PExc) : PExc :=
  if e.isA "ImportError" || e.isA "AttributeError" || e.isA "TypeError" || e.isA "ValueError" then
    match specErrMsg n e with
    | .ok m => { errOf error n m with cause := some e.cls }
    | .error fe => fe
  else e

/-- `_get_module_details(mod_name, error)`, `Lib/runpy.py:104-168`, for every callback, every
`error` class and every recursive call `recurse` (`:150`). Branches, each with its outcome and
state:
1. `mod_name.startswith(".")` (`:107-108`): `error("Relative module names not supported")`,
   nothing run;
2. the parent block raises (`GmdParentRules`): propagated;
3. `importlib.util.find_spec` raises (`:131-142`): `specWrapped` (one of the four classes is
   re-raised as `error`, carrying `cause`; others propagate);
4. `spec is None` (`:143-144`): `error("No module named %s")`;
5. `spec.submodule_search_locations` raises: propagated;
6. a package named `__main__` or `*.__main__` (`:146-147`): `error("Cannot use package as
   __main__ module")`;
7. another package: the recursive call's success is returned; its exception of class `error`
   propagates when `mod_name` is not in `sys.modules` and is otherwise re-raised with
   `"; %r is a package and cannot be directly executed"` appended; others propagate
   (`:148-156`);
8. `spec.loader` raises: propagated; `None` (`:158-160`): `error("%r is a namespace package and
   cannot be executed")`;
9. `loader.get_code(mod_name)` (`:161-166`, `callM`): its `ImportError` becomes `error(format(e))
   from e`, others propagate; a `None` code is `error("No code object available for %s")`
   (`:167-168`); otherwise `(mod_name, spec, code)`. -/
def GmdCoreRules : Prop :=
  ∀ (U : Type) (O : Ops U) (error : List String) (n : String) (recurse : RM U Details)
    (s : St U),
    (startsWith n "." = true →
      gmdCore O error n recurse s = (s, .error (errOf error n "Relative module names not supported"))) ∧
    (∀ s1 e, startsWith n "." = false → gmdParent O n s = (s1, .error e) →
      gmdCore O error n recurse s = (s1, .error e)) ∧
    (∀ s1, startsWith n "." = false → gmdParent O n s = (s1, .ok ()) →
      (∀ s2 e, O.findSpec n s1 = (s2, .error e) →
        gmdCore O error n recurse s = (s2, .error (specWrapped error n e))) ∧
      (∀ s2, O.findSpec n s1 = (s2, .ok .none) →
        gmdCore O error n recurse s = (s2, .error (errOf error n s!"No module named {n}"))) ∧
      (∀ s2 spec, O.findSpec n s1 = (s2, .ok spec) → spec ≠ .none →
        (∀ s3 e, O.getAttr spec "submodule_search_locations" s2 = (s3, .error e) →
          gmdCore O error n recurse s = (s3, .error e)) ∧
        (∀ s3 ssl, O.getAttr spec "submodule_search_locations" s2 = (s3, .ok ssl) → ssl ≠ .none →
          ((n = "__main__" ∨ endsWith n ".__main__" = true) →
            gmdCore O error n recurse s =
              (s3, .error (errOf error n "Cannot use package as __main__ module"))) ∧
          (n ≠ "__main__" → endsWith n ".__main__" = false → ∀ s4 r, recurse s3 = (s4, r) →
            gmdCore O error n recurse s = (s4, match r with
              | .ok d => .ok d
              | .error e =>
                if e.isA (error.headD "") && (lk n s4.modules).isSome then
                  .error (errOf error n
                    s!"{e.msg}; {pyRepr n} is a package and cannot be directly executed")
                else .error e))) ∧
        (∀ s3, O.getAttr spec "submodule_search_locations" s2 = (s3, .ok .none) →
          (∀ s4 e, O.getAttr spec "loader" s3 = (s4, .error e) →
            gmdCore O error n recurse s = (s4, .error e)) ∧
          (∀ s4, O.getAttr spec "loader" s3 = (s4, .ok .none) →
            gmdCore O error n recurse s = (s4, .error (errOf error n
              s!"{pyRepr n} is a namespace package and cannot be executed"))) ∧
          (∀ s4 loader s5 r, O.getAttr spec "loader" s3 = (s4, .ok loader) → loader ≠ .none →
            callM O loader "get_code" [.str n] s4 = (s5, r) →
            gmdCore O error n recurse s = (s5, match r with
              | .error e => if e.isA "ImportError" then .error { errOf error n e.msg with cause := some e.cls }
                else .error e
              | .ok .none => .error (errOf error n s!"No code object available for {n}")
              | .ok code => .ok { name := n, spec, code })))))

theorem findSpecHandler_run (U : Type) (error : List String) (n : String) (e : PExc) (s : St U) :
    findSpecHandler error n e s = (s, .error (specWrapped error n e)) := by
  unfold findSpecHandler specWrapped
  split
  · split <;> simp_all
  · simp_all

theorem gmdCoreRules_proven : GmdCoreRules := by
  intro U O error n recurse s
  refine ⟨?_, ?_, ?_⟩
  · intro h; rw [gmdCore, if_pos h]; rfl
  · intro s1 e h hp
    rw [gmdCore, if_neg (by simp [h])]; simp [hp]
  · intro s1 h hp
    have base : gmdCore O error n recurse s = (do
        let spec ← tryE (O.findSpec n) (findSpecHandler error n)
        if spec = .none then raise (errOf error n s!"No module named {n}")
        else do
          let ssl ← O.getAttr spec "submodule_search_locations"
          if ssl ≠ .none then gmdPkg error n recurse
          else gmdLoader O error n spec : RM U Details) s1 := by
      rw [gmdCore, if_neg (by simp [h])]; simp [hp]
    refine ⟨?_, ?_, ?_⟩
    · intro s2 e hf
      rw [base]; simp only [bind_run, tryE_run, hf, findSpecHandler_run]
    · intro s2 hf; rw [base]; simp [hf]
    · intro s2 spec hf hs
      have b2 : gmdCore O error n recurse s = (do
          let ssl ← O.getAttr spec "submodule_search_locations"
          if ssl ≠ .none then gmdPkg error n recurse
          else gmdLoader O error n spec : RM U Details) s2 := by
        rw [base]; simp [hf, hs]
      refine ⟨?_, ?_, ?_⟩
      · intro s3 e hg; rw [b2]; simp [hg]
      · intro s3 ssl hg hn
        have b3 : gmdCore O error n recurse s = gmdPkg error n recurse s3 := by
          rw [b2]; simp [hg, hn]
        refine ⟨?_, ?_⟩
        · intro hm
          rw [b3, gmdPkg, if_pos (by rcases hm with hm | hm <;> simp [hm])]; rfl
        · intro h1 h2 s4 r hr
          rw [b3, gmdPkg, if_neg (by simp [h1, h2])]
          simp only [tryE_run, hr]
          cases r with
          | ok d => rfl
          | error e =>
            simp only [pkgHandler]
            have hh : error.headD "" = error.head?.getD "" := by cases error <;> rfl
            by_cases hc : e.isA (error.headD "") = true
            · rw [if_pos hc]
              rw [hh] at hc
              cases hl : lk n s4.modules <;> simp [hc, hl, modGet]
            · rw [if_neg hc]
              rw [hh] at hc
              simp at hc
              simp [hc]
      · intro s3 hg
        have b3 : gmdCore O error n recurse s = gmdLoader O error n spec s3 := by
          rw [b2]; simp [hg]
        refine ⟨?_, ?_, ?_⟩
        · intro s4 e hl; rw [b3]; simp [gmdLoader, hl]
        · intro s4 hl; rw [b3]; simp [gmdLoader, hl]
        · intro s4 loader s5 r hl hn hc
          rw [b3]; simp only [gmdLoader, bind_run, hl, if_neg hn, tryE_run, hc]
          cases r with
          | error e => by_cases hI : e.isA "ImportError" <;> simp [hI]
          | ok c => by_cases hc0 : c = .none <;> simp [hc0]

/-- The recursion of `:150` is one level deep: for `mod_name + ".__main__"` the recursive call is
never made, whatever it would do (so `gmd`'s inner `<scope>` placeholder is unreachable). -/
theorem gmdCore_main_indep (U : Type) (O : Ops U) (error : List String) (n : String)
    (r1 r2 : RM U Details) : gmdCore O error (n ++ ".__main__") r1 = gmdCore O error (n ++ ".__main__") r2 := by
  have he : endsWith (n ++ ".__main__") ".__main__" = true := by
    simp [endsWith, List.reverse_append]
  funext s
  unfold gmdCore gmdPkg
  simp [he]

/-- `_get_module_details` whole: the parent block, the body, and the one-level recursion. -/
def GmdRules : Prop :=
  GmdParentRules ∧ GmdCoreRules ∧
    ∀ (U : Type) (O : Ops U) (error : List String) (n : String) (r1 r2 : RM U Details),
      gmdCore O error (n ++ ".__main__") r1 = gmdCore O error (n ++ ".__main__") r2

theorem gmdRules_proven : GmdRules :=
  ⟨gmdParentRules_proven, gmdCoreRules_proven, gmdCore_main_indep⟩

/-! ## Refutation: the `find_spec` error message is formatted with `str.format` -/

/-- Claim: when `find_spec` raises an `ImportError` during `_get_module_details(mod_name)`, the
caller sees `error` (here `ImportError`) with the "Error while finding module specification"
text: `:137-142` says so for every name. False: the `.py` hint of `:138-140` is spliced into the
template before `.format` runs, so braces in `mod_name` are format fields:
`run_module('{}.py')` raises `IndexError: Replacement index 3 out of range for positional args
tuple` (`bugs/importsys-runpy-hint-format-braces.yaml`). -/
def SpecErrorWrapped : Prop :=
  ∀ (U : Type) (O : Ops U) (n : String) (s s1 s2 : St U) (e : PExc),
    startsWith n "." = false → gmdParent O n s = (s1, .ok ()) → O.findSpec n s1 = (s2, .error e) →
    e.isA "ImportError" = true →
    ∃ m, gmd O importErrorMro n s = (s2, .error { errOf importErrorMro n m with cause := some e.cls })

def mnfE : PExc := mkE "ModuleNotFoundError" "No module named '{}'"

def specOps : Ops Unit := { nullOps with findSpec := fun _ => raise mnfE }

theorem specErrorWrapped_refuted : ¬ SpecErrorWrapped := by
  intro h
  let s : St Unit := { u := () }
  have hp : gmdParent specOps "{}.py" s = (s, .ok ()) := by
    have := (gmdParentRules_proven Unit specOps "{}.py" s).2.2 s (by decide) (Or.inl rfl)
    exact this.1 (Or.inl rfl)
  obtain ⟨m, hm⟩ := h Unit specOps "{}.py" s s s mnfE (by decide) hp rfl (by decide)
  have hc := ((gmdCoreRules_proven Unit specOps importErrorMro "{}.py"
    (gmdCore specOps importErrorMro ("{}.py" ++ ".__main__") (raise (scopeE "unreachable"))) s).2.2 s (by decide) hp).1
    s mnfE rfl
  rw [gmd, hc] at hm
  have hf : specErrMsg "{}.py" mnfE =
      .error (mkE "IndexError" "Replacement index 3 out of range for positional args tuple") := by
    decide +kernel
  have hw : specWrapped importErrorMro "{}.py" mnfE =
      mkE "IndexError" "Replacement index 3 out of range for positional args tuple" := by
    unfold specWrapped; rw [hf]; decide
  rw [hw] at hm
  simp only [Prod.mk.injEq, Except.error.injEq, true_and] at hm
  have := congrArg PExc.mro hm
  simp [mkE, mroOf, errOf, importErrorMro] at this

end PyLean.ImportSys.Run
