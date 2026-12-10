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
1. mode `None` → `_get_default_invalidation_mode()`; `cfile` `None` →
   `cache_from_source(file, optimization=o)`, `o` the integer for `optimize >= 1`, `''` for `0`,
   no argument for `optimize < 0` (`:124-132`);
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
   `cfile` returned. -/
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
    (∀ code src s1 mt sz hdr s2 body, O.pathStats file s = (s1, .ok (mt, sz)) →
      Pyc.codeToTimestampPyc (.ok mt) (.ok sz) (.ok []) = .ok hdr → O.dumps code s1 = (s2, .ok body) →
      pycBytes O .ts file src code s = (s2, .ok (hdr ++ body))) ∧
    (∀ mode code src s1 h hdr s2 body, mode ≠ .ts → O.sourceHash src s = (s1, .ok h) →
      Pyc.codeToHashPyc (.int (if mode = .checked then 1 else 0)) h (.ok []) = .ok hdr →
      O.dumps code s1 = (s2, .ok body) →
      pycBytes O mode file src code s = (s2, .ok (hdr ++ body))) ∧
    (∀ cfile mode src code s1 bc s2 m s3 s4 r, makeParent O cfile s = (s1, .ok ()) →
      pycBytes O mode file src code s1 = (s2, .ok bc) → O.calcMode file s2 = (s3, .ok m) →
      O.writeAtomic cfile bc m s3 = (s4, r) →
      pcFinish O file cfile mode src code s = (s4, match r with
        | .ok () => .ok (some cfile)
        | .error x => .error x))

theorem compileRules_proven : CompileRules := by
  intro U O file s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro code src s1 mt sz hdr s2 body hs hh hd
    simp [pycBytes, hs, hh, liftPyc, hd]
  · intro mode code src s1 h hdr s2 body hm hs hh hd
    simp [pycBytes, hm, hs, hh, liftPyc, hd]
  · intro cfile mode src code s1 bc s2 m s3 s4 r h1 h2 h3 h4
    simp only [pcFinish, bind_run, h1, h2, h3, h4]
    cases r <;> rfl

/-- `main()`, `Lib/py_compile.py:176-210`, for every callback and state. Branches:
1. `filenames == ['-']`: the names are `sys.stdin.readlines()` with `rstrip('\n')`; otherwise
   the arguments (an exception of either propagates);
2. the loop over the names: none left → done; `sys.implementation.cache_tag` (its truth test
   included) decides `cfile` (`None` when true, `rpartition('.')[0] + '.pyc'` when false);
   `compile(filename, cfile, doraise=True)` succeeding goes on with the next name; its
   `PyCompileError` or `OSError` ends the run with `parser.exit(1)` (quiet) or `parser.exit(1,
   msg)`: the message written to `sys.stderr` when not empty, then `SystemExit(1)`; any other
   exception propagates. -/
def MainRules : Prop :=
  ∀ (U : Type) (O : Ops U) (s : St U),
    (∀ s1 q names, O.parseArgs s = (s1, .ok (q, names)) → names ≠ ["-"] →
      pyCompileMain O s = mainLoop O q names s1) ∧
    (∀ s1 q s2 ls, O.parseArgs s = (s1, .ok (q, ["-"])) → O.stdinLines s1 = (s2, .ok ls) →
      pyCompileMain O s = mainLoop O q (ls.map (rstripC '\n')) s2) ∧
    (∀ q, mainLoop O q [] s = (s, .ok ())) ∧
    (∀ q f rest s1 x, O.cacheTag s = (s1, .error x) → mainLoop O q (f :: rest) s = (s1, .error x)) ∧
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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s1 q names h hn
    simp only [pyCompileMain, bind_run, h]
    rw [if_neg hn]; rfl
  · intro s1 q s2 ls h hl
    simp only [pyCompileMain, bind_run, h]
    rw [if_pos trivial]; simp only [bind_run, hl]; rfl
  · intro q; rfl
  · intro q f rest s1 x h; simp [mainLoop, h]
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
