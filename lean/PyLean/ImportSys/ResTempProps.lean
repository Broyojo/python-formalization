import PyLean.ImportSys.ResReaders

/-!
Properties of the context managers of `Lib/importlib/resources/_common.py` (`_tempfile`,
`_temp_file`, `_is_present_dir`, `as_file` with its `pathlib.Path` registration, `_temp_path`,
`_temp_dir`, `_write_contents`) and `_functional.path`, CPython 3.15.2, for every dispatcher
`d`, external `X` (the file system lives in the state) and with-protocol `C`. Each is stated on
the run `with f(...) as p: return body(p)` for every with-block `body`.
-/

namespace PyLean.ImportSys.Rsrc

open PyLean.ImportSys.CachePath

variable {S O : Type}

/-- The `finally` of `_tempfile` (`_common.py:121-125`) after an outcome `prior` of the `try`
block, as the `with` statement sees it: `_os_remove(raw_path)` is called; returning or raising
`FileNotFoundError` keeps `prior`, any other exception replaces it. -/
def afterRemove (d : D S O) (osrm raw : V O) (s : S) (prior : Except (PE O) (V O)) :
    S × Except (PE O) (V O) :=
  match d.call osrm [raw] [] s with
  | (s', .ok _) => (s', prior)
  | (s', .error e) => if e.isA "FileNotFoundError" then (s', prior) else (s', .error (pep479 (false, e)))

/-- `_temp_file`'s call `_tempfile(path.read_bytes, suffix=path.name)` binds `reader`, `suffix`
and the default `_os_remove`. -/
theorem tempfileCall_suffix (d : D S O) (X : Ext S O) (rb nm : V O) (body : V O → R S O (V O)) :
    tempfileCall d X [rb] [("suffix", nm)] body = tempfileRun d X rb nm X.osRemove body := by
  funext s
  simp [tempfileCall, callBound, bindArgs, sigTempfile, kwLoop, posOf]

/-- `_tempfile(reader, suffix)` (`_common.py:101-125`) and `_temp_file(path)` (`:128-129`).
Body: `fd, raw_path = tempfile.mkstemp(suffix=suffix)`, then `try:` { `try: os.write(fd,
reader()) finally: os.close(fd)`; `yield pathlib.Path(raw_path)` } `finally:` { `try:
_os_remove(raw_path) except FileNotFoundError: pass` }. Clauses (exceptions arising in the
generator pass through PEP 479; the with-block's own exception is re-raised as it is):
1. `mkstemp` raising: that exception, nothing else called (no file, nothing removed);
2. `reader()` raising: `os.close(fd)` runs (its exception replacing), then the file is removed;
3. `os.write` raising: likewise, close then remove;
4. `os.close` raising after a successful write: the file is removed, the close's exception;
5. `pathlib.Path(raw_path)` raising: the file is removed, that exception;
6. the with-block raising `e` (a `StopIteration` included): the file is removed (`os.remove`
   called with `raw_path` on the state the block left), then `e` unless the removal raised
   something other than `FileNotFoundError`;
7. the with-block returning `r`: the file is removed, then `r` (same proviso);
8. `_temp_file(path)`: `path.read_bytes` then `path.name` are read (each raising propagates, no
   file made), then `_tempfile` with the bound method as `reader` and the name as `suffix`. -/
def TempfileRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (reader suffix osrm : V O) (body : V O → R S O (V O)) (s : S),
  (∀ s1 e, X.mkstemp suffix s = (s1, .error e) →
    tempfileRun d X reader suffix osrm body s = (s1, .error (pep479 (false, e)))) ∧
  (∀ s1 fd raw, X.mkstemp suffix s = (s1, .ok (fd, raw)) →
    (∀ s2 e, d.call reader [] [] s1 = (s2, .error e) →
      (∀ s3, X.osClose fd s2 = (s3, .ok ()) →
        tempfileRun d X reader suffix osrm body s = afterRemove d osrm raw s3 (.error (pep479 (false, e)))) ∧
      (∀ s3 e', X.osClose fd s2 = (s3, .error e') →
        tempfileRun d X reader suffix osrm body s = afterRemove d osrm raw s3 (.error (pep479 (false, e'))))) ∧
    (∀ s2 data s3 e, d.call reader [] [] s1 = (s2, .ok data) → X.osWrite fd data s2 = (s3, .error e) →
      (∀ s4, X.osClose fd s3 = (s4, .ok ()) →
        tempfileRun d X reader suffix osrm body s = afterRemove d osrm raw s4 (.error (pep479 (false, e)))) ∧
      (∀ s4 e', X.osClose fd s3 = (s4, .error e') →
        tempfileRun d X reader suffix osrm body s = afterRemove d osrm raw s4 (.error (pep479 (false, e'))))) ∧
    (∀ s2 data s3, d.call reader [] [] s1 = (s2, .ok data) → X.osWrite fd data s2 = (s3, .ok ()) →
      (∀ s4 e, X.osClose fd s3 = (s4, .error e) →
        tempfileRun d X reader suffix osrm body s = afterRemove d osrm raw s4 (.error (pep479 (false, e)))) ∧
      (∀ s4, X.osClose fd s3 = (s4, .ok ()) →
        (∀ s5 e, X.pathOf raw s4 = (s5, .error e) →
          tempfileRun d X reader suffix osrm body s = afterRemove d osrm raw s5 (.error (pep479 (false, e)))) ∧
        (∀ s5 p, X.pathOf raw s4 = (s5, .ok p) →
          (∀ s6 e, body p s5 = (s6, .error e) →
            tempfileRun d X reader suffix osrm body s = afterRemove d osrm raw s6 (.error e)) ∧
          (∀ s6 r, body p s5 = (s6, .ok r) →
            tempfileRun d X reader suffix osrm body s = afterRemove d osrm raw s6 (.ok r)))))) ∧
  (∀ path s1 e, d.getattr path "read_bytes" s = (s1, .error e) → tempFileRun d X path body s = (s1, .error e)) ∧
  (∀ path s1 rb s2 e, d.getattr path "read_bytes" s = (s1, .ok rb) → d.getattr path "name" s1 = (s2, .error e) →
    tempFileRun d X path body s = (s2, .error e)) ∧
  (∀ path s1 rb s2 nm, d.getattr path "read_bytes" s = (s1, .ok rb) → d.getattr path "name" s1 = (s2, .ok nm) →
    tempFileRun d X path body s = tempfileRun d X rb nm X.osRemove body s2)

theorem tempfileRules_proven : TempfileRules (S := S) (O := O) := by
  intro d X reader suffix osrm body s
  refine ⟨fun s1 e h => ?_, fun s1 fd raw h => ⟨fun s2 e h2 => ⟨fun s3 h3 => ?_, fun s3 e' h3 => ?_⟩,
    fun s2 data s3 e h2 h3 => ⟨fun s4 h4 => ?_, fun s4 e' h4 => ?_⟩,
    fun s2 data s3 h2 h3 => ⟨fun s4 e h4 => ?_, fun s4 h4 => ⟨fun s5 e h5 => ?_,
      fun s5 p h5 => ⟨fun s6 e h6 => ?_, fun s6 r h6 => ?_⟩⟩⟩⟩,
    fun path s1 e h => ?_, fun path s1 rb s2 e h h2 => ?_, fun path s1 rb s2 nm h h2 => ?_⟩
  all_goals
    simp only [tempFileRun, tempfileCall_suffix, tempfileRun, runGen, tempfileFrame, RG.tryFinally, RG.lift, RG.yieldB,
      removeFrame, RG.catchPass, RG.bind_apply, RG.pure_apply, RE.bind_apply, RE.pure_apply,
      afterRemove, *]
  all_goals (repeat' split)
  all_goals (try simp_all [pep479])
  all_goals (repeat (obtain ⟨_, _⟩ := ‹_ ∧ _›); subst_vars; simp_all [pep479])

/-- `_is_present_dir(path)` (`_common.py:132-142`), `as_file(path)` with its two registrations
(`:145-160`) and `_functional.path(anchor, *path_names)` (`_functional.py:35-37`).
`_is_present_dir`: `path.is_dir()` inside `suppress(FileNotFoundError)`: its object returned
as it is; a `FileNotFoundError` gives `False`; an exception group goes to `split`; anything else
propagates. `as_file`: `singledispatch` reads `path.__class__` (raising propagates) and
dispatches over the registry `object`/`pathlib.Path` (raising propagates); the `Path`
registration's generator is `yield path`: the block runs on `path` itself and its outcome is
the statement's; the default evaluates `_is_present_dir(path)` and its truth (each raising
propagates), true: `_temp_dir(path)`, false: `_temp_file(path)`. `path`: `_get_resource`
(raising propagates), then `as_file` of it. Clauses as listed. -/
def AsFileRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (C : CM S O) (fuel : Nat) (body : V O → R S O (V O)) (s : S),
  (∀ path s1 r, callm d path "is_dir" [] [] s = (s1, .ok r) → isPresentDir d path s = (s1, .ok r)) ∧
  (∀ path s1 e, callm d path "is_dir" [] [] s = (s1, .error e) →
    isPresentDir d path s = (match suppressExit d ["FileNotFoundError"] e s1 with
      | (s2, .ok _) => (s2, .ok (.bool false))
      | (s2, .error e') => (s2, .error e'))) ∧
  (∀ path s1 e, callm d path "is_dir" [] [] s = (s1, .error e) → e.isA "FileNotFoundError" = true →
    isPresentDir d path s = (s1, .ok (.bool false))) ∧
  (∀ path s1 e, callm d path "is_dir" [] [] s = (s1, .error e) → e.isA "FileNotFoundError" = false →
    e.isA "BaseExceptionGroup" = false → isPresentDir d path s = (s1, .error e)) ∧
  asFileRegistry = [("object", .dflt), ("Path", .path)] ∧
  (∀ path s1 e, d.getattr path "__class__" s = (s1, .error e) →
    asFileRun d X C fuel path body s = (s1, .error e)) ∧
  (∀ path s1 c s2 e, d.getattr path "__class__" s = (s1, .ok c) →
    X.dispatch c asFileRegistry s1 = (s2, .error e) → asFileRun d X C fuel path body s = (s2, .error e)) ∧
  (∀ path s1 c s2, d.getattr path "__class__" s = (s1, .ok c) →
    X.dispatch c asFileRegistry s1 = (s2, .ok .path) →
    asFileRun d X C fuel path body s = body path s2) ∧
  (∀ path s1 c s2 k, d.getattr path "__class__" s = (s1, .ok c) →
    X.dispatch c asFileRegistry s1 = (s2, .ok k) → k ≠ .path →
    (∀ s3 e, isPresentDir d path s2 = (s3, .error e) → asFileRun d X C fuel path body s = (s3, .error e)) ∧
    (∀ s3 b s4 e, isPresentDir d path s2 = (s3, .ok b) → d.truth b s3 = (s4, .error e) →
      asFileRun d X C fuel path body s = (s4, .error e)) ∧
    (∀ s3 b s4, isPresentDir d path s2 = (s3, .ok b) → d.truth b s3 = (s4, .ok true) →
      asFileRun d X C fuel path body s = tempDirRun d X C fuel path body s4) ∧
    (∀ s3 b s4, isPresentDir d path s2 = (s3, .ok b) → d.truth b s3 = (s4, .ok false) →
      asFileRun d X C fuel path body s = tempFileRun d X path body s4)) ∧
  (∀ anchor names s1 e, getResource d X fuel anchor names s = (s1, .error e) →
    pathRun d X C fuel anchor names body s = (s1, .error e)) ∧
  (∀ anchor names s1 r, getResource d X fuel anchor names s = (s1, .ok r) →
    pathRun d X C fuel anchor names body s = asFileRun d X C fuel r body s1)

theorem asFileRules_proven : AsFileRules (S := S) (O := O) := by
  intro d X C fuel body s
  refine ⟨fun path s1 r h => ?_, fun path s1 e h => ?_, fun path s1 e h hf => ?_,
    fun path s1 e h hf hg => ?_, rfl, fun path s1 e h => ?_, fun path s1 c s2 e h h2 => ?_,
    fun path s1 c s2 h h2 => ?_, fun path s1 c s2 k h h2 hk => ⟨fun s3 e h3 => ?_,
      fun s3 b s4 e h3 h4 => ?_, fun s3 b s4 h3 h4 => ?_, fun s3 b s4 h3 h4 => ?_⟩,
    fun a n s1 e h => ?_, fun a n s1 r h => ?_⟩
  · simp [isPresentDir, h]
  · simp only [isPresentDir, RE.catchIf_apply, RE.bind_apply, h]
    rcases suppressExit d ["FileNotFoundError"] e s1 with ⟨s2, _ | _⟩ <;> rfl
  · simp [isPresentDir, suppressExit, h, hf]
  · simp [isPresentDir, suppressExit, h, hf, hg]
  · simp [asFileRun, h]
  · simp [asFileRun, h, h2]
  · simp only [asFileRun, runGen, RG.yieldB, RG.bind_apply, RG.pure_apply, RE.bind_apply, h, h2]
    rcases body path s2 with ⟨s3, _ | _⟩ <;> simp [pep479]
  · cases k <;> simp_all [asFileRun]
  · cases k <;> simp_all [asFileRun]
  · cases k <;> simp_all [asFileRun]
  · cases k <;> simp_all [asFileRun]
  · simp [pathRun, h]
  · simp [pathRun, h]

/-- `_temp_path(dir)` (`_common.py:163-169`: `with dir as result: yield pathlib.Path(result)`),
`_write_contents(target, source)` (`:183-191`) and `_temp_dir(path)` (`:172-180`: `assert
path.is_dir()`, then `with _temp_path(tempfile.TemporaryDirectory()) as temp_dir: yield
_write_contents(temp_dir, path)`). Clauses:
1. `_temp_path`: `dir.__enter__` raising propagates (PEP 479); `pathlib.Path(result)` raising
   `e` goes to `dir.__exit__(e)`: its exception, or its truth test's, propagates; true:
   `RuntimeError("generator didn't yield")`; false: `e`; the with-block raising `e` goes to
   `dir.__exit__(e)`: its (or its truth test's) exception propagates, true suppresses (`None`),
   false re-raises `e` as it is; the block returning `r`: `dir.__exit__(None)` (its exception
   propagating, its result ignored), then `r`;
2. `_write_contents`: `target.joinpath` looked up, `source.name` read, the call; `is_dir()` and
   its truth; a directory: `child.mkdir()`, `source.iterdir()`, `iter()`, each item written
   under `child` in order; a file: `child.write_bytes` looked up before `source.read_bytes()`
   is called, then the call; each step's exception propagates; the result is `child`;
3. `_temp_dir`: `path.is_dir()` and its truth (each raising propagates); false:
   `AssertionError()`; `TemporaryDirectory()` raising propagates; then the `_temp_path` steps
   with `_write_contents(temp_dir, path)` raising `e` handed to `dir.__exit__(e)` (suppressed:
   `RuntimeError("generator didn't yield")`, else `e`; `__exit__` or its truth raising
   propagates), `pathlib.Path(result)` raising handled the same way, and the with-block as in 1. -/
def TempDirRules : Prop :=
  ∀ (d : D S O) (X : Ext S O) (C : CM S O) (body : V O → R S O (V O)) (s : S),
  (∀ dir s1 e, C.enter dir s = (s1, .error e) → tempPathRun d X C dir body s = (s1, .error (pep479 (false, e)))) ∧
  (∀ dir s1 res, C.enter dir s = (s1, .ok res) →
    (∀ s2 e, X.pathOf res s1 = (s2, .error e) →
      (∀ s3 e', C.exit dir (some e) s2 = (s3, .error e') →
        tempPathRun d X C dir body s = (s3, .error (pep479 (false, e')))) ∧
      (∀ s3 r s4 e', C.exit dir (some e) s2 = (s3, .ok r) → d.truth r s3 = (s4, .error e') →
        tempPathRun d X C dir body s = (s4, .error (pep479 (false, e')))) ∧
      (∀ s3 r s4, C.exit dir (some e) s2 = (s3, .ok r) → d.truth r s3 = (s4, .ok true) →
        tempPathRun d X C dir body s = (s4, .error (mkE "RuntimeError" "generator didn't yield"))) ∧
      (∀ s3 r s4, C.exit dir (some e) s2 = (s3, .ok r) → d.truth r s3 = (s4, .ok false) →
        tempPathRun d X C dir body s = (s4, .error (pep479 (false, e))))) ∧
    (∀ s2 p, X.pathOf res s1 = (s2, .ok p) →
      (∀ s3 e, body p s2 = (s3, .error e) →
        (∀ s4 e', C.exit dir (some e) s3 = (s4, .error e') →
          tempPathRun d X C dir body s = (s4, .error (pep479 (false, e')))) ∧
        (∀ s4 r s5 e', C.exit dir (some e) s3 = (s4, .ok r) → d.truth r s4 = (s5, .error e') →
          tempPathRun d X C dir body s = (s5, .error (pep479 (false, e')))) ∧
        (∀ s4 r s5, C.exit dir (some e) s3 = (s4, .ok r) → d.truth r s4 = (s5, .ok true) →
          tempPathRun d X C dir body s = (s5, .ok .none)) ∧
        (∀ s4 r s5, C.exit dir (some e) s3 = (s4, .ok r) → d.truth r s4 = (s5, .ok false) →
          tempPathRun d X C dir body s = (s5, .error e))) ∧
      (∀ s3 r, body p s2 = (s3, .ok r) →
        (∀ s4 v, C.exit dir none s3 = (s4, .ok v) → tempPathRun d X C dir body s = (s4, .ok r)) ∧
        (∀ s4 e', C.exit dir none s3 = (s4, .error e') →
          tempPathRun d X C dir body s = (s4, .error (pep479 (false, e'))))))) ∧
  (∀ n target source, let W := writeContents d (n + 1) target source s
    (∀ s1 e, d.getattr target "joinpath" s = (s1, .error e) → W = (s1, .error e)) ∧
    (∀ s1 jp, d.getattr target "joinpath" s = (s1, .ok jp) →
     (∀ s2 e, d.getattr source "name" s1 = (s2, .error e) → W = (s2, .error e)) ∧
     (∀ s2 nm, d.getattr source "name" s1 = (s2, .ok nm) →
      (∀ s3 e, d.call jp [nm] [] s2 = (s3, .error e) → W = (s3, .error e)) ∧
      (∀ s3 child, d.call jp [nm] [] s2 = (s3, .ok child) →
       (∀ s4 e, callm d source "is_dir" [] [] s3 = (s4, .error e) → W = (s4, .error e)) ∧
       (∀ s4 isd, callm d source "is_dir" [] [] s3 = (s4, .ok isd) →
        (∀ s5 e, d.truth isd s4 = (s5, .error e) → W = (s5, .error e)) ∧
        (∀ s5, d.truth isd s4 = (s5, .ok false) →
         (∀ s6 e, d.getattr child "write_bytes" s5 = (s6, .error e) → W = (s6, .error e)) ∧
         (∀ s6 wb, d.getattr child "write_bytes" s5 = (s6, .ok wb) →
          (∀ s7 e, callm d source "read_bytes" [] [] s6 = (s7, .error e) → W = (s7, .error e)) ∧
          (∀ s7 data, callm d source "read_bytes" [] [] s6 = (s7, .ok data) →
           (∀ s8 e, d.call wb [data] [] s7 = (s8, .error e) → W = (s8, .error e)) ∧
           (∀ s8 v, d.call wb [data] [] s7 = (s8, .ok v) → W = (s8, .ok child))))) ∧
        (∀ s5, d.truth isd s4 = (s5, .ok true) →
         (∀ s6 e, callm d child "mkdir" [] [] s5 = (s6, .error e) → W = (s6, .error e)) ∧
         (∀ s6 v, callm d child "mkdir" [] [] s5 = (s6, .ok v) →
          (∀ s7 e, callm d source "iterdir" [] [] s6 = (s7, .error e) → W = (s7, .error e)) ∧
          (∀ s7 c, callm d source "iterdir" [] [] s6 = (s7, .ok c) →
           (∀ s8 e, d.iter c s7 = (s8, .error e) → W = (s8, .error e)) ∧
           (∀ s8 it, d.iter c s7 = (s8, .ok it) →
            (∀ s9 e, writeLoop d n child it s8 = (s9, .error e) → W = (s9, .error e)) ∧
            (∀ s9, writeLoop d n child it s8 = (s9, .ok ()) → W = (s9, .ok child))))))))))) ∧
  (∀ n child it,
    (∀ s1, d.next it s = (s1, .ok none) → writeLoop d (n + 1) child it s = (s1, .ok ())) ∧
    (∀ s1 e, d.next it s = (s1, .error e) → writeLoop d (n + 1) child it s = (s1, .error e)) ∧
    (∀ s1 item s2 w, d.next it s = (s1, .ok (some item)) → writeContents d n child item s1 = (s2, .ok w) →
      writeLoop d (n + 1) child it s = writeLoop d n child it s2) ∧
    (∀ s1 item s2 e, d.next it s = (s1, .ok (some item)) → writeContents d n child item s1 = (s2, .error e) →
      writeLoop d (n + 1) child it s = (s2, .error e))) ∧
  (∀ fuel path s1 e, callm d path "is_dir" [] [] s = (s1, .error e) →
    tempDirRun d X C fuel path body s = (s1, .error (pep479 (false, e)))) ∧
  (∀ fuel path s1 a s2, callm d path "is_dir" [] [] s = (s1, .ok a) → d.truth a s1 = (s2, .ok false) →
    tempDirRun d X C fuel path body s = (s2, .error (mkE0 "AssertionError"))) ∧
  (∀ fuel path s1 a s2, callm d path "is_dir" [] [] s = (s1, .ok a) → d.truth a s1 = (s2, .ok true) →
    (∀ s3 e, X.tempDir s2 = (s3, .error e) → tempDirRun d X C fuel path body s = (s3, .error (pep479 (false, e)))) ∧
    (∀ s3 td s4 e, X.tempDir s2 = (s3, .ok td) → C.enter td s3 = (s4, .error e) →
      tempDirRun d X C fuel path body s = (s4, .error (pep479 (false, e)))) ∧
    (∀ s3 td s4 res s5 e, X.tempDir s2 = (s3, .ok td) → C.enter td s3 = (s4, .ok res) →
      X.pathOf res s4 = (s5, .error e) →
      (∀ s6 e', C.exit td (some e) s5 = (s6, .error e') →
        tempDirRun d X C fuel path body s = (s6, .error (pep479 (false, e')))) ∧
      (∀ s6 r s7 e', C.exit td (some e) s5 = (s6, .ok r) → d.truth r s6 = (s7, .error e') →
        tempDirRun d X C fuel path body s = (s7, .error (pep479 (false, e')))) ∧
      (∀ s6 r s7, C.exit td (some e) s5 = (s6, .ok r) → d.truth r s6 = (s7, .ok true) →
        tempDirRun d X C fuel path body s = (s7, .error (mkE "RuntimeError" "generator didn't yield"))) ∧
      (∀ s6 r s7, C.exit td (some e) s5 = (s6, .ok r) → d.truth r s6 = (s7, .ok false) →
        tempDirRun d X C fuel path body s = (s7, .error (pep479 (false, e))))) ∧
    (∀ s3 td s4 res s5 tp, X.tempDir s2 = (s3, .ok td) → C.enter td s3 = (s4, .ok res) →
      X.pathOf res s4 = (s5, .ok tp) →
      (∀ s6 e, writeContents d fuel tp path s5 = (s6, .error e) →
        (∀ s7 e', C.exit td (some e) s6 = (s7, .error e') →
          tempDirRun d X C fuel path body s = (s7, .error (pep479 (false, e')))) ∧
        (∀ s7 r s8 e', C.exit td (some e) s6 = (s7, .ok r) → d.truth r s7 = (s8, .error e') →
          tempDirRun d X C fuel path body s = (s8, .error (pep479 (false, e')))) ∧
        (∀ s7 r s8, C.exit td (some e) s6 = (s7, .ok r) → d.truth r s7 = (s8, .ok true) →
          tempDirRun d X C fuel path body s = (s8, .error (mkE "RuntimeError" "generator didn't yield"))) ∧
        (∀ s7 r s8, C.exit td (some e) s6 = (s7, .ok r) → d.truth r s7 = (s8, .ok false) →
          tempDirRun d X C fuel path body s = (s8, .error (pep479 (false, e))))) ∧
      (∀ s6 w, writeContents d fuel tp path s5 = (s6, .ok w) →
        (∀ s7 e, body w s6 = (s7, .error e) →
          (∀ s8 r s9, C.exit td (some e) s7 = (s8, .ok r) → d.truth r s8 = (s9, .ok true) →
            tempDirRun d X C fuel path body s = (s9, .ok .none)) ∧
          (∀ s8 r s9, C.exit td (some e) s7 = (s8, .ok r) → d.truth r s8 = (s9, .ok false) →
            tempDirRun d X C fuel path body s = (s9, .error e)) ∧
          (∀ s8 r s9 e', C.exit td (some e) s7 = (s8, .ok r) → d.truth r s8 = (s9, .error e') →
            tempDirRun d X C fuel path body s = (s9, .error (pep479 (false, e')))) ∧
          (∀ s8 e', C.exit td (some e) s7 = (s8, .error e') →
            tempDirRun d X C fuel path body s = (s8, .error (pep479 (false, e'))))) ∧
        (∀ s7 r, body w s6 = (s7, .ok r) →
          (∀ s8 v, C.exit td none s7 = (s8, .ok v) → tempDirRun d X C fuel path body s = (s8, .ok r)) ∧
          (∀ s8 e', C.exit td none s7 = (s8, .error e') →
            tempDirRun d X C fuel path body s = (s8, .error (pep479 (false, e'))))))))

theorem mkE0_assert_notStop : (mkE0 (O := O) "AssertionError").isA "StopIteration" = false := by
  simp [mkE0, PE.isA, mroOf]

theorem mkE_runtime_notStop (m : String) : (mkE (O := O) "RuntimeError" m).isA "StopIteration" = false := by
  simp [mkE, PE.isA, mroOf]

theorem pep479_notStop (e : PE O) :
    (if e.isA "StopIteration" = true then mkE "RuntimeError" "generator raised StopIteration"
      else e).isA "StopIteration" = false := by
  by_cases h : e.isA "StopIteration" = true <;> simp [h, mkE_runtime_notStop]

theorem tempDirRules_proven : TempDirRules (S := S) (O := O) := by
  intro d X C body s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dir s1 e h
    simp [tempPathRun, tempPathFrame, runGen, RG.withCM, h]
  · intro dir s1 res h
    refine ⟨fun s2 e h2 => ⟨fun s3 e' h3 => ?_, fun s3 r s4 e' h3 h4 => ?_, fun s3 r s4 h3 h4 => ?_,
        fun s3 r s4 h3 h4 => ?_⟩,
      fun s2 p h2 => ⟨fun s3 e h3 => ⟨fun s4 e' h4 => ?_, fun s4 r s5 e' h4 h5 => ?_,
        fun s4 r s5 h4 h5 => ?_, fun s4 r s5 h4 h5 => ?_⟩, fun s3 r h3 => ⟨fun s4 v h4 => ?_,
        fun s4 e' h4 => ?_⟩⟩⟩ <;>
    simp_all [tempPathRun, tempPathFrame, runGen, RG.withCM, RG.lift, RG.yieldB, endWith, pep479]
  · intro n target source
    simp only
    repeat' (first | apply And.intro | intro _)
    all_goals simp_all [writeContents]
  · intro n child it
    refine ⟨fun s1 h => ?_, fun s1 e h => ?_, fun s1 item s2 w h h2 => ?_,
      fun s1 item s2 e h h2 => ?_⟩ <;> simp_all [writeLoop]
  · intro fuel path s1 e h
    simp [tempDirRun, tempDirFrame, runGen, RG.lift, h]
  · intro fuel path s1 a s2 h h2
    simp [tempDirRun, tempDirFrame, runGen, RG.lift, pep479, mkE0_assert_notStop, h, h2]
  · intro fuel path s1 a s2 h h2
    refine ⟨fun s3 e h3 => ?_, fun s3 td s4 e h3 h4 => ?_,
      fun s3 td s4 res s5 e h3 h4 h5 => ⟨fun s6 e' h6 => ?_, fun s6 r s7 e' h6 h7 => ?_,
        fun s6 r s7 h6 h7 => ?_, fun s6 r s7 h6 h7 => ?_⟩,
      fun s3 td s4 res s5 tp h3 h4 h5 =>
      ⟨fun s6 e h6 => ⟨fun s7 e' h7 => ?_, fun s7 r s8 e' h7 h8 => ?_, fun s7 r s8 h7 h8 => ?_,
        fun s7 r s8 h7 h8 => ?_⟩,
       fun s6 w h6 => ⟨fun s7 e h7 => ⟨fun s8 r s9 h8 h9 => ?_, fun s8 r s9 h8 h9 => ?_,
         fun s8 r s9 e' h8 h9 => ?_, fun s8 e' h8 => ?_⟩,
         fun s7 r h7 => ⟨fun s8 v h8 => ?_, fun s8 e' h8 => ?_⟩⟩⟩⟩
    all_goals
      simp only [tempDirRun, tempDirFrame, tempDirAfter, runGen, RG.bind_apply, RG.pure_apply, RG.lift,
        RG.yieldB, endWith, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, *]
    all_goals (repeat' split)
    all_goals simp_all [pep479, mkE_runtime_notStop, pep479_notStop]

end PyLean.ImportSys.Rsrc
