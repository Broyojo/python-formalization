import PyLean.ImportSys.PyCompile
import PyLean.ImportSys.RunLemmas

/-!
Properties of the `Lib/py_compile.py` model (`ImportSys/PyCompile.lean`).
-/

namespace PyLean.ImportSys.Run

/-- `PyCompileError.__init__(exc_type, exc_value, file, msg='')`, `Lib/py_compile.py:46-60`,
and `_get_default_invalidation_mode()`, `:72-76`. Branches:
1. `exc_type is SyntaxError`: `traceback.format_exception_only` (its exception propagates) with
   every `File "<string>"` replaced by `File "<file>"`;
2. otherwise `"Sorry: %s: %s" % (exc_type.__name__, exc_value)`;
3. a non-empty `msg` replaces the computed text (which is still computed first);
4. `SOURCE_DATE_EPOCH` unset or empty: `TIMESTAMP`; non-empty: `CHECKED_HASH`; `getenv` raising
   propagates. -/
def PceModeRules : Prop :=
  ∀ (U : Type) (O : Ops U) (e : PExc) (file msg : String) (s : St U),
    (∀ s1 r, O.formatExcOnly e s = (s1, r) →
      pceInit O syntaxErrorMro e file msg s = (s1, match r with
        | .error x => .error x
        | .ok tb => .ok (PCE.mk "SyntaxError" e file
            (if msg.isEmpty then replaceStr tb "File \"<string>\"" s!"File \"{file}\"" else msg)))) ∧
    (∀ t, t ≠ syntaxErrorMro →
      pceInit O t e file msg s = (s, .ok (PCE.mk (t.headD "") e file
        (if msg.isEmpty then s!"Sorry: {t.headD ""}: {e.msg}" else msg)))) ∧
    (∀ s1 r, O.getenv "SOURCE_DATE_EPOCH" s = (s1, r) →
      defaultMode O s = (s1, match r with
        | .error x => .error x
        | .ok none => .ok .ts
        | .ok (some v) => .ok (if v.isEmpty then .ts else .checked)))

theorem pceModeRules_proven : PceModeRules := by
  intro U O e file msg s
  refine ⟨?_, ?_, ?_⟩
  · intro s1 r h
    rw [pceInit]; simp only [bind_run]; rw [if_pos trivial]; simp only [bind_run, h]
    cases r <;> simp [syntaxErrorMro]
  · intro t ht
    simp [pceInit, ht]
  · intro s1 r h
    simp only [defaultMode, bind_run, h]
    cases r with
    | error x => rfl
    | ok v => cases v <;> simp

/-- `compile(...)`, `Lib/py_compile.py:124-173`, for every callback and state. Branches:
1. `pcTarget` (`:124-132`). Its branches: `invalidation_mode is None` (a) or not (b), times
   `cfile is None` (c) or not (d); under (c), `optimize >= 1` (c1: `optimization=optimize`),
   `optimize == 0` (c0: `optimization=''`), `optimize < 0` (c-: `cache_from_source(file)`, no
   `optimization` argument). (b,d): clause 1, nothing called; (a,d): clause 2,
   `SOURCE_DATE_EPOCH` read (`TIMESTAMP` when unset or empty, `CHECKED_HASH` otherwise; its
   exception propagates); (b,c1/c0/c-): clause 3, `cache_from_source` with that argument, its
   exception propagating; (a,c1/c0/c-): clause 14, for every `optimize`: `SOURCE_DATE_EPOCH` read
   first (its exception propagates, nothing else called), then `cache_from_source` with that
   argument (its exception propagates), the pair returned;
2. `os.path.islink(cfile)`: `FileExistsError(symlinkMsg)`; else `os.path.exists(cfile) and not
   os.path.isfile(cfile)`: `FileExistsError(nonRegularMsg)` (`:133-140`); each call's exception
   propagates;
3. `get_data(file)` raising propagates; `source_to_code(src, dfile or file)` raising a
   non-`Exception` propagates; raising an `Exception`: `PyCompileError(err.__class__, err,
   dfile or file)`, then with `quiet < 2` raised when `doraise`, or its message and `\n` written
   to `sys.stderr` and `None` returned; with `quiet >= 2` (`doraise` too) `None`, no output
   (`:141-152`);
4. success (`:153-173`): `os.makedirs(dirname)` when the dirname is not empty, its
   `FileExistsError` ignored and others propagated; the header of `_code_to_timestamp_pyc`
   (TIMESTAMP, from `path_stats`) or `_code_to_hash_pyc` (otherwise, from `source_hash`, checked
   exactly for CHECKED_HASH) followed by `marshal.dumps(code)`; written with `_calc_mode(file)`;
   `cfile` returned; an exception of `makedirs` (other than `FileExistsError`), `path_stats`,
   `source_hash`, a header writer, `marshal.dumps`, `_calc_mode` or `_write_atomic` propagates
   and stops the steps after it;
5. `compile` itself is `pcTarget` then `pcAfter` on its result, `pcTarget`'s exception
   propagating; the default call `compile(file)` (`cfile`, `dfile`, `invalidation_mode` `None`,
   `optimize=-1`, `doraise=False`, `quiet=0`) reads `SOURCE_DATE_EPOCH` first (`TIMESTAMP` when
   unset or empty, `CHECKED_HASH` otherwise; `getenv`'s exception propagates, nothing else
   called), then `cache_from_source(file)` with no `optimization` argument (its exception
   propagates), then `pcAfter` with that mode and path (clause 13). -/
def CompileRules : Prop :=
  ∀ (U : Type) (O : Ops U) (file : String) (s : St U),
    (∀ cf opt m, m ≠ .none → pcTarget O file (some cf) opt m s = (s, .ok (m, cf))) ∧
    (∀ cf opt s1 r, O.getenv "SOURCE_DATE_EPOCH" s = (s1, r) →
      pcTarget O file (some cf) opt .none s = (s1, match r with
        | .error x => .error x
        | .ok none => .ok (.ts, cf)
        | .ok (some v) => .ok (if v.isEmpty then .ts else .checked, cf))) ∧
    (∀ opt m s1 r, m ≠ .none →
      O.cacheFromSource file (if opt ≥ 0 then (if opt ≥ 1 then .int opt else .empty) else .absent) s =
        (s1, r) →
      pcTarget O file none opt m s = (s1, match r with
        | .ok c => .ok (m, c)
        | .error x => .error x)) ∧
    (∀ cfile s1 r, O.islink cfile s = (s1, r) →
      pcCheck O cfile s = match r with
        | .error x => (s1, .error x)
        | .ok true => (s1, .error (mkE "FileExistsError" (symlinkMsg cfile)))
        | .ok false =>
          match O.pexists cfile s1 with
          | (s2, .error x) => (s2, .error x)
          | (s2, .ok false) => (s2, .ok ())
          | (s2, .ok true) =>
            match O.isfile cfile s2 with
            | (s3, .error x) => (s3, .error x)
            | (s3, .ok true) => (s3, .ok ())
            | (s3, .ok false) => (s3, .error (mkE "FileExistsError" (nonRegularMsg cfile)))) ∧
    (∀ cfile dfile doraise opt mode quiet s1 x,
      pcCheck O cfile s = (s1, .error x) →
      pcAfter O file cfile dfile doraise opt mode quiet s = (s1, .error x)) ∧
    (∀ cfile dfile doraise opt mode quiet s1,
      pcCheck O cfile s = (s1, .ok ()) →
      (∀ s2 x, O.getData file s1 = (s2, .error x) →
        pcAfter O file cfile dfile doraise opt mode quiet s = (s2, .error x)) ∧
      (∀ s2 src, O.getData file s1 = (s2, .ok src) →
        (∀ s3 code, O.sourceToCode src (dfOr file dfile) opt s2 = (s3, .ok code) →
          pcAfter O file cfile dfile doraise opt mode quiet s = pcFinish O file cfile mode src code s3) ∧
        (∀ s3 err, O.sourceToCode src (dfOr file dfile) opt s2 = (s3, .error err) →
          (err.isA "Exception" = false →
            pcAfter O file cfile dfile doraise opt mode quiet s = (s3, .error err)) ∧
          (err.isA "Exception" = true → ∀ s4 r, pceInit O err.mro err (dfOr file dfile) "" s3 = (s4, r) →
            pcAfter O file cfile dfile doraise opt mode quiet s = (match r with
              | .error x => (s4, .error x)
              | .ok p =>
                if quiet < 2 then
                  if doraise then (s4, .error p.exc)
                  else ({ s4 with stderr := s4.stderr ++ (p.msg ++ "\n") }, .ok none)
                else (s4, .ok none)))))) ∧
    (∀ cfile, (dirname cfile).isEmpty = true → makeParent O cfile s = (s, .ok ())) ∧
    (∀ cfile s1 r, (dirname cfile).isEmpty = false → O.makedirs (dirname cfile) s = (s1, r) →
      makeParent O cfile s = (s1, match r with
        | .ok () => .ok ()
        | .error x => if x.isA "FileExistsError" then .ok () else .error x)) ∧
    (∀ code src, pycBytes O .ts file src code s = match O.pathStats file s with
      | (s1, .error x) => (s1, .error x)
      | (s1, .ok (mt, sz)) =>
        match Pyc.codeToTimestampPyc (.ok mt) (.ok sz) (.ok []) with
        | .error x => (s1, .error (mkE x.cls x.msg))
        | .ok hdr =>
          match O.dumps code s1 with
          | (s2, .ok body) => (s2, .ok (hdr ++ body))
          | (s2, .error x) => (s2, .error x)) ∧
    (∀ mode code src, mode ≠ .ts → pycBytes O mode file src code s = match O.sourceHash src s with
      | (s1, .error x) => (s1, .error x)
      | (s1, .ok h) =>
        match Pyc.codeToHashPyc (.int (if mode = .checked then 1 else 0)) h (.ok []) with
        | .error x => (s1, .error (mkE x.cls x.msg))
        | .ok hdr =>
          match O.dumps code s1 with
          | (s2, .ok body) => (s2, .ok (hdr ++ body))
          | (s2, .error x) => (s2, .error x)) ∧
    (∀ cfile mode src code, pcFinish O file cfile mode src code s = match makeParent O cfile s with
      | (s1, .error x) => (s1, .error x)
      | (s1, .ok ()) =>
        match pycBytes O mode file src code s1 with
        | (s2, .error x) => (s2, .error x)
        | (s2, .ok bc) =>
          match O.calcMode file s2 with
          | (s3, .error x) => (s3, .error x)
          | (s3, .ok m) =>
            match O.writeAtomic cfile bc m s3 with
            | (s4, .ok ()) => (s4, .ok (some cfile))
            | (s4, .error x) => (s4, .error x)) ∧
    (∀ cfile dfile doraise opt mode quiet, pyCompile O file cfile dfile doraise opt mode quiet s =
      match pcTarget O file cfile opt mode s with
      | (s1, .error x) => (s1, .error x)
      | (s1, .ok (m, c)) => pcAfter O file c dfile doraise opt m quiet s1) ∧
    (∀ s1 r, O.getenv "SOURCE_DATE_EPOCH" s = (s1, r) →
      pyCompile O file none none false (-1) .none 0 s = match r with
        | .error x => (s1, .error x)
        | .ok v =>
          match O.cacheFromSource file .absent s1 with
          | (s2, .error x) => (s2, .error x)
          | (s2, .ok c) => pcAfter O file c none false (-1)
              (match v with | some x => if x.isEmpty then .ts else .checked | none => .ts) 0 s2) ∧
    (∀ opt s1 r, O.getenv "SOURCE_DATE_EPOCH" s = (s1, r) →
      pcTarget O file none opt .none s = match r with
        | .error x => (s1, .error x)
        | .ok v =>
          match O.cacheFromSource file
              (if opt ≥ 0 then (if opt ≥ 1 then .int opt else .empty) else .absent) s1 with
          | (s2, .error x) => (s2, .error x)
          | (s2, .ok c) =>
            (s2, .ok (match v with | some x => if x.isEmpty then .ts else .checked | none => .ts, c)))

theorem compileRules_proven : CompileRules := by
  intro U O file s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cf opt m hm; simp [pcTarget, hm]
  · intro cf opt s1 r h
    rw [pcTarget, if_pos rfl]; simp only [bind_run, defaultMode, h]
    cases r with
    | error x => rfl
    | ok v => cases v <;> simp
  · intro opt m s1 r hm h
    rw [pcTarget, if_neg hm]; simp only [bind_run, pure_run]
    by_cases h0 : opt ≥ 0
    · by_cases h1 : opt ≥ 1
      · rw [if_pos h0, if_pos h1]; rw [if_pos h0, if_pos h1] at h; rw [bind_run, h]; cases r <;> rfl
      · rw [if_pos h0, if_neg h1]; rw [if_pos h0, if_neg h1] at h; rw [bind_run, h]; cases r <;> rfl
    · rw [if_neg h0]; rw [if_neg h0] at h; rw [bind_run, h]; cases r <;> rfl
  · intro cfile s1 r h
    simp only [pcCheck, bind_run, h]
    cases r with
    | error x => rfl
    | ok b =>
      cases b
      · simp only [Bool.false_eq_true, if_false, bind_run]
        rcases h2 : O.pexists cfile s1 with ⟨s2, _ | _ | _⟩
        · rfl
        · simp
        · simp only [if_true, bind_run]
          rcases h3 : O.isfile cfile s2 with ⟨s3, _ | _ | _⟩ <;> simp
      · rfl
  · intro cfile dfile doraise opt mode quiet s1 x h
    simp [pcAfter, h]
  · intro cfile dfile doraise opt mode quiet s1 h
    refine ⟨?_, ?_⟩
    · intro s2 x hg; simp [pcAfter, h, hg]
    · intro s2 src hg
      refine ⟨?_, ?_⟩
      · intro s3 code hc; simp [pcAfter, h, hg, hc]
      · intro s3 err hc
        refine ⟨?_, ?_⟩
        · intro he; simp [pcAfter, h, hg, hc, he]
        · intro he s4 r hp
          simp only [pcAfter, bind_run, h, hg, tryE_run, hc, he, if_true, pure_run, hp]
          cases r with
          | error x => rfl
          | ok p =>
            by_cases hq : quiet < 2
            · by_cases hd : doraise
              · simp [hq, hd]
              · simp [hq, hd, writeErr]
            · simp [hq]
  · intro cfile h; simp [makeParent, h]
  · intro cfile s1 r h hm
    simp only [makeParent, tryE_run, h, Bool.false_eq_true, if_false, hm]
    cases r with
    | ok u => rfl
    | error x => by_cases hx : x.isA "FileExistsError" <;> simp [hx]
  · intro code src
    rcases h1 : O.pathStats file s with ⟨s1, _ | ⟨mt, sz⟩⟩
    · simp [pycBytes, h1]
    · rcases h2 : Pyc.codeToTimestampPyc (.ok mt) (.ok sz) (.ok []) with _ | hdr
      · simp [pycBytes, h1, h2, liftPyc]
      · rcases h3 : O.dumps code s1 with ⟨s2, _ | _⟩ <;> simp [pycBytes, h1, h2, h3, liftPyc]
  · intro mode code src hm
    rcases h1 : O.sourceHash src s with ⟨s1, _ | h⟩
    · simp [pycBytes, hm, h1]
    · rcases h2 : Pyc.codeToHashPyc (.int (if mode = .checked then 1 else 0)) h (.ok []) with _ | hdr
      · simp [pycBytes, hm, h1, h2, liftPyc]
      · rcases h3 : O.dumps code s1 with ⟨s2, _ | _⟩ <;> simp [pycBytes, hm, h1, h2, h3, liftPyc]
  · intro cfile mode src code
    simp only [pcFinish, bind_run]
    rcases makeParent O cfile s with ⟨s1, _ | ⟨⟩⟩
    · rfl
    · simp only
      rcases pycBytes O mode file src code s1 with ⟨s2, _ | bc⟩
      · rfl
      · simp only
        rcases O.calcMode file s2 with ⟨s3, _ | m⟩
        · rfl
        · simp only
          rcases O.writeAtomic cfile bc m s3 with ⟨s4, _ | ⟨⟩⟩ <;> rfl
  · intro cfile dfile doraise opt mode quiet
    simp only [pyCompile, bind_run]
    rcases pcTarget O file cfile opt mode s with ⟨s1, _ | ⟨m, c⟩⟩ <;> rfl
  · intro s1 r h
    cases r with
    | error x => simp [pyCompile, pcTarget, defaultMode, h]
    | ok v =>
      rcases h2 : O.cacheFromSource file .absent s1 with ⟨s2, _ | c⟩ <;>
      cases v <;> simp [pyCompile, pcTarget, defaultMode, h, h2]
  · intro opt s1 r h
    cases r with
    | error x => simp [pcTarget, defaultMode, h]
    | ok v =>
      rw [pcTarget, if_pos rfl]; simp only [bind_run, defaultMode, h]
      by_cases h0 : opt ≥ 0
      · by_cases h1 : opt ≥ 1
        · simp only [if_pos h0, if_pos h1]
          rcases h3 : O.cacheFromSource file (.int opt) s1 with ⟨s2, _ | c⟩ <;> cases v <;> simp [h3]
        · simp only [if_pos h0, if_neg h1]
          rcases h3 : O.cacheFromSource file .empty s1 with ⟨s2, _ | c⟩ <;> cases v <;> simp [h3]
      · simp only [if_neg h0]
        rcases h3 : O.cacheFromSource file .absent s1 with ⟨s2, _ | c⟩ <;> cases v <;> simp [h3]

/-- `main()`, `Lib/py_compile.py:176-210`, for every callback and state. Branches:
1. `filenames == ['-']`: the names are `sys.stdin.readlines()` with `rstrip('\n')`; otherwise
   the arguments; `parse_args()` raising (clause 1) or `readlines()` raising (clause 4)
   propagates, nothing compiled;
2. the loop over the names: none left → done; `sys.implementation.cache_tag` (its truth test
   included) decides `cfile` (`None` when true, `rpartition('.')[0] + '.pyc'` when false);
   `compile(filename, cfile, doraise=True)` succeeding goes on with the next name; its
   `PyCompileError` or `OSError` ends the run with `parser.exit(1)` (quiet) or `parser.exit(1,
   msg)`: the message written to `sys.stderr` when not empty, then `SystemExit(1)`; any other
   exception propagates. -/
def MainRules : Prop :=
  ∀ (U : Type) (O : Ops U) (s : St U),
    (∀ s1 x, O.parseArgs s = (s1, .error x) → pyCompileMain O s = (s1, .error x)) ∧
    (∀ s1 q names, O.parseArgs s = (s1, .ok (q, names)) → names ≠ ["-"] →
      pyCompileMain O s = mainLoop O q names s1) ∧
    (∀ s1 q s2 ls, O.parseArgs s = (s1, .ok (q, ["-"])) → O.stdinLines s1 = (s2, .ok ls) →
      pyCompileMain O s = mainLoop O q (ls.map (rstripC '\n')) s2) ∧
    (∀ s1 q s2 x, O.parseArgs s = (s1, .ok (q, ["-"])) → O.stdinLines s1 = (s2, .error x) →
      pyCompileMain O s = (s2, .error x)) ∧
    (∀ q, mainLoop O q [] s = (s, .ok ())) ∧
    (∀ q f rest s1 x, O.cacheTag s = (s1, .error x) → mainLoop O q (f :: rest) s = (s1, .error x)) ∧
    (∀ q f rest s1 tag s2 x, O.cacheTag s = (s1, .ok tag) → truthyM O tag s1 = (s2, .error x) →
      mainLoop O q (f :: rest) s = (s2, .error x)) ∧
    (∀ q f rest s1 tag s2 t s3 r, O.cacheTag s = (s1, .ok tag) → truthyM O tag s1 = (s2, .ok t) →
      pyCompile O f (if t then none else some (rpartition0 f ++ ".pyc")) none true (-1) .none 0 s2 = (s3, r) →
      mainLoop O q (f :: rest) s = match r with
        | .ok _ => mainLoop O q rest s3
        | .error e =>
          if e.isA "PyCompileError" || e.isA "OSError" then
            (if q || e.msg.isEmpty then s3 else { s3 with stderr := s3.stderr ++ e.msg },
              .error (mkE "SystemExit" "1"))
          else (s3, .error e))

theorem mainRules_proven : MainRules := by
  intro U O s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s1 x h; simp [pyCompileMain, h]
  · intro s1 q names h hn
    simp only [pyCompileMain, bind_run, h]
    rw [if_neg hn]; rfl
  · intro s1 q s2 ls h hl
    simp only [pyCompileMain, bind_run, h]
    rw [if_pos trivial]; simp only [bind_run, hl]; rfl
  · intro s1 q s2 x h hl
    simp only [pyCompileMain, bind_run, h]
    rw [if_pos trivial]; simp only [bind_run, hl]
  · intro q; rfl
  · intro q f rest s1 x h; simp [mainLoop, h]
  · intro q f rest s1 tag s2 x h1 h2; simp [mainLoop, h1, h2]
  · intro q f rest s1 tag s2 t s3 r h1 h2 h3
    simp only [mainLoop, bind_run, h1, h2, tryE_run, h3]
    cases r with
    | ok v => rfl
    | error e =>
      by_cases hc : (e.isA "PyCompileError" || e.isA "OSError") = true
      · simp only [hc, if_true]
        cases q <;> by_cases hm : e.msg.isEmpty = true <;> simp [parserExit, hm, writeErr]
      · simp only [hc]; simp

end PyLean.ImportSys.Run
