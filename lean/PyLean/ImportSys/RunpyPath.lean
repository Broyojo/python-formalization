import PyLean.ImportSys.RunpyMore

/-!
`_run_module_code`, `_get_code_from_file` and `run_path` (`Lib/runpy.py:90-101`, `:255-315`),
and `pkgutil.read_code` (`Lib/pkgutil.py:27-37`), clause by clause, for every callback and
state.
-/

namespace PyLean.ImportSys.Run

/-- `d.copy()` as a state change and result. -/
def copySt {U : Type} (d : Nat) (s : St U) : St U × Except PExc Nat :=
  ({ s with dicts := s.dicts ++ [dictGet d s] }, .ok s.dicts.length)

/-- The `with` statement runs its body on the temporary module, whose dict is the next one of
the heap: a body that only looks at that dict can be given it directly. -/
theorem withTempArgv_congr {U α : Type} (n : String) (fname : Obj) (body body' : TempMod → RM U α)
    (s : St U) (h : ∀ t : TempMod, t.module = .mod s.dicts.length → body t = body' t) :
    withTempArgv (.str n) fname body s = withTempArgv (.str n) fname body' s := by
  have e : ∀ sv : List Obj, body { modName := n, module := .mod s.dicts.length, saved := sv } =
      body' { modName := n, module := .mod s.dicts.length, saved := sv } := fun sv => h _ rfl
  simp only [withTempArgv, tempInit, moduleType, newDict, bind_run, pure_run, tempEnter, finallyE]
  simp only [e]

/-- `read_code(stream)`, `Lib/pkgutil.py:27-37`. Branches: `stream.read(4)` raising propagates
(clause 1); a value other than `importlib.util.MAGIC_NUMBER` gives `None` with nothing more read
(clause 2); otherwise `stream.read(12)` (its exception propagating, its value discarded;
clause 3) and then `marshal.load(stream)` with its outcome and state (clause 4). -/
def ReadCodeRules : Prop :=
  ∀ (U : Type) (O : Ops U) (f : Obj) (s : St U),
    (∀ s1 e, O.read f (some 4) s = (s1, .error e) → readCode O f s = (s1, .error e)) ∧
    (∀ s1 m, O.read f (some 4) s = (s1, .ok m) → m ≠ Pyc.MAGIC → readCode O f s = (s1, .ok .none)) ∧
    (∀ s1 s2 e, O.read f (some 4) s = (s1, .ok Pyc.MAGIC) → O.read f (some 12) s1 = (s2, .error e) →
      readCode O f s = (s2, .error e)) ∧
    (∀ s1 s2 h, O.read f (some 4) s = (s1, .ok Pyc.MAGIC) → O.read f (some 12) s1 = (s2, .ok h) →
      readCode O f s = O.marshalLoad f s2)

theorem readCodeRules_proven : ReadCodeRules := by
  intro U O f s
  refine ⟨fun s1 e h => ?_, fun s1 m h hm => ?_, fun s1 s2 e h h2 => ?_, fun s1 s2 hd h h2 => ?_⟩
  · simp [readCode, h]
  · simp [readCode, h, hm]
  · simp [readCode, h, h2]
  · simp [readCode, h, h2]

/-- `_run_module_code(code, init_globals, mod_name, mod_spec, pkg_name, script_name)`,
`Lib/runpy.py:90-101`. Branches:
* `mod_spec` not `None` and `mod_spec.origin` raising: propagates, nothing else runs (clause 1);
* `fname` is `script_name` when `mod_spec` is `None` (clause 2), else `mod_spec.origin`
  (clause 3); then `with _TempModule(mod_name) as temp_module, _ModifiedArgv0(fname)` (pinned
  by `WithRules`) runs `_run_code(code, temp_module.module.__dict__, init_globals, mod_name,
  mod_spec, pkg_name, script_name)` on the new module's dict, which is the next dict of the heap
  (`D` below); the `with` statement's exception propagates; after both exits a copy of `D` is
  made and returned (a new dict, appended to the heap). -/
def RunModuleCodeRules : Prop :=
  ∀ (U : Type) (O : Ops U) (code : Obj) (init : Option (List (String × Obj))) (n : String)
    (spec pkg script : Obj) (s : St U),
    let run := fun (fname : Obj) (s1 : St U) =>
      match withTempArgv (.str n) fname (fun _ => do
          let _ ← runCode O code s1.dicts.length init (.str n) spec pkg script
          pure s1.dicts.length) s1 with
      | (s2, .ok d) => copySt d s2
      | (s2, .error e) => (s2, .error e)
    (∀ s1 e, spec ≠ .none → O.getAttr spec "origin" s = (s1, .error e) →
      runModuleCode O code init (.str n) spec pkg script s = (s1, .error e)) ∧
    (spec = .none → runModuleCode O code init (.str n) spec pkg script s = run script s) ∧
    (∀ s1 o, spec ≠ .none → O.getAttr spec "origin" s = (s1, .ok o) →
      runModuleCode O code init (.str n) spec pkg script s = run o s1)

theorem runModuleCodeRules_proven : RunModuleCodeRules := by
  intro U O code init n spec pkg script s run
  have core : ∀ (fname : Obj) (s1 : St U),
      (withTempArgv (.str n) fname (fun t => do
        let g ← dictOfM O t.module
        let _ ← runCode O code g init (.str n) spec pkg script
        pure g) s1) =
      withTempArgv (.str n) fname (fun _ => do
          let _ ← runCode O code s1.dicts.length init (.str n) spec pkg script
          pure s1.dicts.length) s1 := by
    intro fname s1
    apply withTempArgv_congr
    intro t ht
    simp only [ht, dictOfM]
    rfl
  refine ⟨fun s1 e hs h => ?_, fun hs => ?_, fun s1 o hs h => ?_⟩
  · simp [runModuleCode, hs, h]
  · simp only [runModuleCode, if_pos hs, bind_run, pure_run, run]
    rw [core]
    rcases withTempArgv (.str n) script _ s with ⟨s2, _ | d⟩ <;> rfl
  · simp only [runModuleCode, if_neg hs, bind_run, h, run]
    rw [core]
    rcases withTempArgv (.str n) o _ s1 with ⟨s2, _ | d⟩ <;> rfl

/-- `_get_code_from_file(fname, module)`, `Lib/runpy.py:255-265`. Branches:
* `os.path.abspath(fname)` raising propagates (clause 1);
* `io.open_code(code_path)` raising propagates (clause 2);
* the first `with`: `read_code(f)` (pinned by `ReadCodeRules`), then `f.close()`; a close
  exception replaces the outcome (clause 3); `read_code`'s exception propagates after the close
  (clause 4); a code object other than `None` is returned (clause 5);
* `None`: `io.open_code(code_path)` again (its exception propagating, clause 6), then in the
  second `with` `f.read()` and `compile(source, fname, 'exec', module=module)` (with `fname`,
  not the absolute path), the file closed afterwards, a close exception replacing the outcome
  (clause 7). -/
def GetCodeFromFileRules : Prop :=
  ∀ (U : Type) (O : Ops U) (fname module : String) (s : St U),
    (∀ s1 e, O.abspath fname s = (s1, .error e) → getCodeFromFile O fname module s = (s1, .error e)) ∧
    (∀ s1 cp, O.abspath fname s = (s1, .ok cp) →
      (∀ s2 e, O.openCode cp s1 = (s2, .error e) → getCodeFromFile O fname module s = (s2, .error e)) ∧
      (∀ s2 f s3 r, O.openCode cp s1 = (s2, .ok f) → readCode O f s2 = (s3, r) →
        (∀ s4 e, O.close f s3 = (s4, .error e) → getCodeFromFile O fname module s = (s4, .error e)) ∧
        (∀ s4, O.close f s3 = (s4, .ok ()) →
          (∀ e, r = .error e → getCodeFromFile O fname module s = (s4, .error e)) ∧
          (∀ c, r = .ok c → c ≠ .none → getCodeFromFile O fname module s = (s4, .ok c)) ∧
          (r = .ok .none →
            (∀ s5 e, O.openCode cp s4 = (s5, .error e) → getCodeFromFile O fname module s = (s5, .error e)) ∧
            (∀ s5 f2 s6 r2, O.openCode cp s4 = (s5, .ok f2) →
              (do let src ← O.read f2 none; O.compile src fname module) s5 = (s6, r2) →
              getCodeFromFile O fname module s = match O.close f2 s6 with
                | (s7, .ok ()) => (s7, r2)
                | (s7, .error e) => (s7, .error e))))))

theorem getCodeFromFileRules_proven : GetCodeFromFileRules := by
  intro U O fname module s
  refine ⟨fun s1 e h => ?_, fun s1 cp h => ⟨fun s2 e ho => ?_, fun s2 f s3 r ho hr => ⟨fun s4 e hc => ?_,
    fun s4 hc => ⟨fun e he => ?_, fun c he hn => ?_, fun he => ⟨fun s5 e ho2 => ?_,
      fun s5 f2 s6 r2 ho2 hr2 => ?_⟩⟩⟩⟩⟩
  · simp [getCodeFromFile, h]
  · simp [getCodeFromFile, h, ho]
  · simp [getCodeFromFile, h, ho, hr, hc]
  · subst he; simp [getCodeFromFile, h, ho, hr, hc]
  · subst he; simp [getCodeFromFile, h, ho, hr, hc, hn]
  · subst he; simp [getCodeFromFile, h, ho, hr, hc, ho2]
  · subst he
    simp only [bind_run] at hr2
    simp only [getCodeFromFile, bind_run, h, ho, finallyE_run, hr, hc, if_true, ho2, hr2]
    rfl

/-- `run_path(path_name, init_globals, run_name)`, `Lib/runpy.py:267-315`, for a `str` or
`None` `run_name` (`rn` below is `run_name`, or `'<run_path>'` for `None`, and `pkg` is
`rn.rpartition('.')[0]`). Branches:
* `get_importer(path_name)` (`pkgutil`, pinned by `GetImporterRules`) raising propagates
  (clause 1); `os.fsdecode(path_name)` raising propagates (clause 2);
* the importer is `None`: `_get_code_from_file(path_name, rn)` (its exception propagating,
  clause 3), then `_run_module_code(code, init_globals, rn, pkg_name=pkg,
  script_name=path_name)` (clause 4);
* otherwise (clause 5): `sys.path.insert(0, path_name)`; then `_get_main_module_details()` with
  `ImportError` (its exception propagating), and `with _TempModule(rn), _ModifiedArgv0(path_name)`
  runs `_run_code(code, D, init_globals, rn, mod_spec, pkg)` on the new module's dict `D` (no
  `script_name`), copying the dict `_run_code` returns (which is `D`, `RunCodeRules`) inside the
  `with`; in the `finally`, the first `path_name` of
  `sys.path` is removed (a `ValueError` when it is gone is ignored), whatever the body did. -/
def RunPathRules : Prop :=
  ∀ (U : Type) (O : Ops U) (fuel : Nat) (pathName : Obj) (init : Option (List (String × Obj)))
    (runName : Option String) (s : St U),
    let rn := runName.getD "<run_path>"
    let pkg := rpartition0 rn
    (∀ s1 e, getImporter O fuel pathName s = (s1, .error e) →
      runPath O fuel pathName init runName s = (s1, .error e)) ∧
    (∀ s1 imp, getImporter O fuel pathName s = (s1, .ok imp) →
      (∀ s2 e, O.fsdecode pathName s1 = (s2, .error e) →
        runPath O fuel pathName init runName s = (s2, .error e)) ∧
      (∀ s2 pn, O.fsdecode pathName s1 = (s2, .ok pn) →
        (imp = .none → ∀ s3 e, getCodeFromFile O pn rn s2 = (s3, .error e) →
          runPath O fuel pathName init runName s = (s3, .error e)) ∧
        (imp = .none → ∀ s3 code, getCodeFromFile O pn rn s2 = (s3, .ok code) →
          runPath O fuel pathName init runName s =
            runModuleCode O code init (.str rn) .none (.str pkg) (.str pn) s3) ∧
        (imp ≠ .none → ∀ s4 r,
          (match getMainModuleDetails O importErrorMro { s2 with path := .str pn :: s2.path } with
            | (s3, .error e) => (s3, .error e)
            | (s3, .ok d) => withTempArgv (.str rn) (.str pn) (fun _ => do
              let g ← runCode O d.code s3.dicts.length init (.str rn) d.spec (.str pkg) .none
              dictCopy g) s3) = (s4, r) →
          runPath O fuel pathName init runName s =
            ({ s4 with path := (removeFirst (.str pn) s4.path).getD s4.path }, r))))

theorem runPathRules_proven : RunPathRules := by
  intro U O fuel pathName init runName s
  dsimp only
  refine ⟨fun s1 e h => ?_, fun s1 imp h => ⟨fun s2 e hf => ?_, fun s2 pn hf =>
    ⟨fun hi s3 e hc => ?_, fun hi s3 code hc => ?_, fun hi s4 r hb => ?_⟩⟩⟩
  · simp [runPath, h]
  · simp [runPath, h, hf]
  · subst hi; simp [runPath, h, hf, hc]
  · subst hi; simp only [runPath, bind_run, h, hf, if_true, hc]
  · have hb' : (do
        let d ← getMainModuleDetails O importErrorMro
        withTempArgv (.str (runName.getD "<run_path>")) (.str pn) (fun t => do
          let g ← dictOfM O t.module
          let g ← runCode O d.code g init (.str (runName.getD "<run_path>")) d.spec (.str (rpartition0 (runName.getD "<run_path>"))) .none
          dictCopy g)) { s2 with path := .str pn :: s2.path } = (s4, r) := by
      rw [← hb]
      simp only [bind_run]
      rcases getMainModuleDetails O importErrorMro { s2 with path := .str pn :: s2.path } with
        ⟨s3, _ | d⟩
      · rfl
      · apply withTempArgv_congr
        intro t ht
        simp only [ht, dictOfM]
        rfl
    simp only [runPath, bind_run, h, hf, if_neg hi, modS_run]
    unfold finallyE
    rw [hb']
    simp only [tryE_run, pathRemove]
    cases removeFirst (.str pn) s4.path with
    | none => simp [mkE, PExc.isA, mroOf]
    | some p => simp

end PyLean.ImportSys.Run
