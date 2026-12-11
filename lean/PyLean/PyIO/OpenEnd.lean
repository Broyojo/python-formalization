import PyLean.PyIO.OpenSpec

/-!
`_pyio.open` (`Lib/_pyio.py:74-272`) and `_open_code_with_warning` (:276-290), end to
end: for every argument and every scripted callback (`os.fspath`, `warnings.warn`,
`FileIO`, `_isatty_open_only()`, the buffered constructor, `text_encoding`'s warning,
`TextIOWrapper`, `text.mode = mode`, `result.close()`), the exact calls made and the
exact answer or exception, on every path.

The statement is not the body: the argument checks are the rule list `openRules` (the
first failing rule raises), the raw mode is `rawModeOf`, and the `try:` body is a list
of callback stages (`openStages`), each with the object `result` holds when it runs; the
first stage that raises stops the body, `result.close()` is called on that object, and
its exception replaces the first.
-/

namespace PyLean.PyIO

open PyLean

set_option linter.unusedSimpArgs false

/-- The buffer size of :242-247: the heuristic for `buffering` 1 or negative. -/
def openSize (env : OpenEnv) (buf : Int) : Int :=
  if buf = 1 ∨ buf < 0 then max (min env.blksize (8192 * 1024)) ioDefaultBufferSize else buf

/-- The buffered class of :254-259 (one of `x/r/w/a` is set). -/
def openCls (creating writing appending updating : Bool) : String :=
  if updating then "BufferedRandom"
  else if creating || writing || appending then "BufferedWriter" else "BufferedReader"

/-- The encoding `TextIOWrapper` receives (:265). -/
def openEnc (env : OpenEnv) (a : OpenArgs) : String :=
  match a.encoding with
  | .str s => s
  | _ => if env.utf8 then "utf-8" else "locale"

/-- Line buffering (:242-245): `buffering == 1`, or negative and `_isatty_open_only()`
answered true. -/
def openLB (env : OpenEnv) (buf : Int) : Bool :=
  buf == 1 || (decide (buf < 0) && (match env.isatty with | .ok true => true | _ => false))

/-- The callbacks of the `try:` body (:241-269) in call order, each with its outcome and
the object `result` holds while it runs (what the `except:` closes if it raises). -/
def openStages (env : OpenEnv) (a : OpenArgs) (binary creating writing appending updating : Bool)
    (buf : Int) : List (OEv × Py Unit × String) :=
  let cls := openCls creating writing appending updating
  (if buf ≠ 1 ∧ buf < 0 then [(.isatty, env.isatty.map (fun _ => ()), "FileIO")] else []) ++
  (if buf = 0 then [] else
    (.buffer cls (openSize env buf), env.bufInit, "FileIO") ::
    (if binary then [] else
      (if a.encoding = .none ∧ env.warnFlag = true then
        [(.warn "'encoding' argument not specified." "EncodingWarning" 3,
          env.warn "'encoding' argument not specified." "EncodingWarning" 3, cls)]
       else []) ++
      [(.text (openEnc env a) a.errors a.newline (openLB env buf), env.textInit, cls),
       (.setMode, env.setMode, "TextIOWrapper")]))

/-- Run stages until one raises: the calls made, and the first exception with the object
`result` held. -/
def runStages : List (OEv × Py Unit × String) → List OEv × Option (PyExc × String)
  | [] => ([], none)
  | (ev, r, m) :: t =>
    match r with
    | .error e => ([ev], some (e, m))
    | .ok () => let p := runStages t; (ev :: p.1, p.2)

/-- The `try:` body: its calls and either the answer or the exception with the object to
close. `buffering == 0` answers the `FileIO` in binary mode and raises
`ValueError("can't have unbuffered text I/O")` in text mode. -/
def openTry (env : OpenEnv) (a : OpenArgs) (binary creating writing appending updating : Bool)
    (buf : Int) : List OEv × Except (PyExc × String) OResult :=
  let cls := openCls creating writing appending updating
  match runStages (openStages env a binary creating writing appending updating buf) with
  | (calls, some em) => (calls, .error em)
  | (calls, none) =>
    if buf = 0 then
      (calls, if binary then .ok .raw else .error (.valueError "can't have unbuffered text I/O", "FileIO"))
    else if binary then (calls, .ok (.buffered cls (openSize env buf)))
    else (calls, .ok (.text cls (openSize env buf) (openLB env buf) (openEnc env a)))

/-- `_pyio.open(file, mode, buffering, encoding, errors, newline, closefd, opener)`, end to
end, for every argument and every scripted callback:
* `os.fspath(file)` (non-`int` file) first; its exception propagates, nothing else called;
* the first failing rule of `openRules` (source order) raises its exception, with no
  `FileIO` made (so no check failure answers a file);
* a binary mode with `buffering == 1` calls `warnings.warn("line buffering
  (buffering=1) isn't supported in binary mode, the default buffer size will be used",
  RuntimeWarning, 2)` (blaming `open`'s caller); its exception propagates with no file
  opened;
* `FileIO(file, rawModeOf mode, closefd, opener=opener)` is called; its exception (say
  `FileNotFoundError`) propagates unchanged, with no `close()` (it is outside the `try`);
* then the stages of `openStages` run in order (`_isatty_open_only()` for a negative
  `buffering`; the buffered class of the mode with the size; for a text mode the
  warning of `text_encoding(encoding)` (called with its default `stacklevel=2`) when the
  encoding is `None` and `warn_default_encoding` is set: `warnings.warn("'encoding'
  argument not specified.", EncodingWarning, 3)`, again blaming `open`'s caller,
  `TextIOWrapper(buffer, encoding, errors, newline, line_buffering)`, `text.mode = mode`).
  The first one that raises stops the body; `result.close()` is called once, last, on the
  object `result` holds then (the `FileIO` until the buffered constructor returned, the
  buffer until `TextIOWrapper` returned, then the wrapper), and the exception propagates
  unchanged, unless `close()` raises, whose exception replaces it. `buffering == 0` in text
  mode raises `ValueError("can't have unbuffered text I/O")` the same way (closing the
  `FileIO`);
* otherwise the answer is the `FileIO` (binary, `buffering == 0`), the buffered object,
  or the `TextIOWrapper`, with no `close()`. -/
def OpenEndSpec : Prop := ∀ (env : OpenEnv) (a : OpenArgs),
  pyOpen env a =
    match openFile a with
    | (log, .error e) => (log.map VEv.toO, .error e)
    | (log, .ok f) =>
    match firstFail (openRules a) with
    | some e => (log.map VEv.toO, .error e)
    | none =>
    let cs := (a.mode.getD "").toList
    let buf := a.buffering.getD 0
    let w := decide ('b' ∈ cs ∧ buf = 1)
    let msg := "line buffering (buffering=1) isn't supported in binary mode, the default buffer size will be used"
    let pre0 := log.map VEv.toO ++ (if w then [OEv.warn msg "RuntimeWarning" 2] else [])
    match (if w then env.warn msg "RuntimeWarning" 2 else .ok ()) with
    | .error e => (pre0, .error e)
    | .ok () =>
    let pre := pre0 ++ [.fileio f (rawModeOf cs) a.closefd a.opener]
    match env.rawInit with
    | .error e => (pre, .error e)
    | .ok () =>
    match openTry env a (decide ('b' ∈ cs)) (decide ('x' ∈ cs)) (decide ('w' ∈ cs))
        (decide ('a' ∈ cs)) (decide ('+' ∈ cs)) buf with
    | (calls, .ok v) => (pre ++ calls, .ok v)
    | (calls, .error (e, made)) =>
      (pre ++ calls ++ [.close made],
        match env.close with
        | .error e' => .error e'
        | .ok () => .error e)

theorem strRT (x : String) :
    String.ofList (List.map Char.ofNat (List.map Char.toNat x.toList)) = x := by
  simp [List.map_map, Function.comp_def]

attribute [local simp] strRT str_roundtrip'

/-- The `try:` body of `pyOpen` (`openBody`) is `openTry`, for every callback outcome. -/
theorem openBody_try (env : OpenEnv) (a : OpenArgs) (mode : String) (buf : Int)
    (binary creating writing appending updating reading : Bool)
    (he : a.encoding ≠ .other) (hone : (creating || reading || writing || appending) = true) :
    ((openBody env a mode buf binary creating writing appending updating reading).1.map BEv.toO,
      match (openBody env a mode buf binary creating writing appending updating reading).2.2 with
      | .ok v => Except.ok v
      | .error e => .error (e, (openBody env a mode buf binary creating writing appending updating reading).2.1)) =
    openTry env a binary creating writing appending updating buf := by
  have hcls : (if updating then some "BufferedRandom"
      else if creating || writing || appending then some "BufferedWriter"
      else if reading then some "BufferedReader" else none) =
      some (openCls creating writing appending updating) := by
    unfold openCls
    cases updating <;> cases creating <;> cases writing <;> cases appending <;> cases reading <;>
      simp_all
  have hp := heur_pos env.blksize
  rcases a with ⟨file, mode', buf', enc0, err, nl, cf, op⟩
  simp only [] at he
  unfold openBody openTry openStages openSize openLB openEnc
  simp only [hcls]
  generalize openCls creating writing appending updating = cls
  generalize max (min env.blksize (8192 * 1024)) ioDefaultBufferSize = H at hp ⊢
  have hp1 : ¬ H < 0 := by omega
  have hp2 : ¬ H = 0 := by omega
  have hcase : buf = 1 ∨ buf < 0 ∨ buf = 0 ∨ 1 < buf := by omega
  rcases hcase with h | h | h | h
  · subst h
    rcases hbi : env.bufInit with e | ⟨⟩
    · cases binary <;> simp [hbi, hp1, hp2, runStages, BEv.toO]
    cases binary
    · cases enc0 with
      | other => exact absurd rfl he
      | str s =>
        rcases hti : env.textInit with e | ⟨⟩ <;> rcases hsm : env.setMode with e' | ⟨⟩ <;>
          simp [hbi, hti, hsm, hp1, hp2, runStages, BEv.toO, textEncoding, strRT, str_roundtrip']
      | none =>
        rcases hwf : env.warnFlag with _ | _
        · rcases hti : env.textInit with e | ⟨⟩ <;> rcases hsm : env.setMode with e' | ⟨⟩ <;>
            simp [hbi, hti, hsm, hwf, hp1, hp2, runStages, BEv.toO, textEncoding, encodingMsg, defaultEnc, strRT, str_roundtrip']
        · rcases hw : env.warn "'encoding' argument not specified." "EncodingWarning" 3 with e | ⟨⟩
          · simp [hbi, hw, hwf, hp1, hp2, runStages, BEv.toO, textEncoding, encodingMsg, defaultEnc, Except.map]
          rcases hti : env.textInit with e | ⟨⟩ <;> rcases hsm : env.setMode with e' | ⟨⟩ <;>
            simp [hbi, hti, hsm, hwf, hw, hp1, hp2, runStages, BEv.toO, textEncoding, encodingMsg, defaultEnc,
              strRT, Except.map]
    · simp [hbi, hp1, hp2, runStages, BEv.toO]
  · have h1 : buf ≠ 1 := by omega
    have h3 : buf ≠ 0 := by omega
    rcases hty : env.isatty with e | tty
    · simp [h, h1, h3, hty, runStages, BEv.toO, Except.map]
    rcases hbi : env.bufInit with e | ⟨⟩
    · cases binary <;> cases tty <;> simp [h, h1, h3, hty, hbi, hp1, hp2, runStages, BEv.toO, Except.map]
    cases binary
    · cases enc0 with
      | other => exact absurd rfl he
      | str s =>
        rcases hti : env.textInit with e | ⟨⟩ <;> rcases hsm : env.setMode with e' | ⟨⟩ <;>
          cases tty <;>
          simp [h, h1, h3, hty, hbi, hti, hsm, hp1, hp2, runStages, BEv.toO, textEncoding, strRT, str_roundtrip',
            Except.map]
      | none =>
        rcases hwf : env.warnFlag with _ | _
        · rcases hti : env.textInit with e | ⟨⟩ <;> rcases hsm : env.setMode with e' | ⟨⟩ <;>
            cases tty <;>
            simp [h, h1, h3, hty, hbi, hti, hsm, hwf, hp1, hp2, runStages, BEv.toO, textEncoding,
              defaultEnc, strRT, Except.map]
        · rcases hw : env.warn "'encoding' argument not specified." "EncodingWarning" 3 with e | ⟨⟩
          · cases tty <;> simp [h, h1, h3, hty, hbi, hw, hwf, hp1, hp2, runStages, BEv.toO,
              textEncoding, encodingMsg, defaultEnc, Except.map]
          rcases hti : env.textInit with e | ⟨⟩ <;> rcases hsm : env.setMode with e' | ⟨⟩ <;>
            cases tty <;>
            simp [h, h1, h3, hty, hbi, hti, hsm, hwf, hw, hp1, hp2, runStages, BEv.toO, textEncoding, encodingMsg,
              defaultEnc, strRT, Except.map]
    · cases tty <;> simp [h, h1, h3, hty, hbi, hp1, hp2, runStages, BEv.toO, Except.map]
  · subst h
    cases binary <;> simp [runStages]
  · have h1 : buf ≠ 1 := by omega
    have h2 : ¬ buf < 0 := by omega
    have h3 : buf ≠ 0 := by omega
    rcases hbi : env.bufInit with e | ⟨⟩
    · cases binary <;> simp [h1, h2, h3, hbi, runStages, BEv.toO]
    cases binary
    · cases enc0 with
      | other => exact absurd rfl he
      | str s =>
        rcases hti : env.textInit with e | ⟨⟩ <;> rcases hsm : env.setMode with e' | ⟨⟩ <;>
          simp [h1, h2, h3, hbi, hti, hsm, runStages, BEv.toO, textEncoding, strRT, str_roundtrip']
      | none =>
        rcases hwf : env.warnFlag with _ | _
        · rcases hti : env.textInit with e | ⟨⟩ <;> rcases hsm : env.setMode with e' | ⟨⟩ <;>
            simp [h1, h2, h3, hbi, hti, hsm, hwf, runStages, BEv.toO, textEncoding, encodingMsg, defaultEnc, strRT, str_roundtrip']
        · rcases hw : env.warn "'encoding' argument not specified." "EncodingWarning" 3 with e | ⟨⟩
          · simp [h1, h2, h3, hbi, hw, hwf, runStages, BEv.toO, textEncoding, encodingMsg, defaultEnc, Except.map]
          rcases hti : env.textInit with e | ⟨⟩ <;> rcases hsm : env.setMode with e' | ⟨⟩ <;>
            simp [h1, h2, h3, hbi, hti, hsm, hwf, hw, runStages, BEv.toO, textEncoding, encodingMsg, defaultEnc,
              strRT, Except.map]
    · simp [h1, h2, h3, hbi, runStages, BEv.toO]

theorem openEndSpec_proven : OpenEndSpec := by
  intro env a
  unfold pyOpen
  rw [openCheckSpec_proven env a]
  rcases hof : openFile a with ⟨log, e | f⟩
  · rfl
  rcases hff : firstFail (openRules a) with _ | e
  rotate_left
  · rfl
  simp only []
  have hff0 := hff
  rw [firstFail_none] at hff
  have hm : ∃ m, a.mode = some m := by
    have := hff (a.mode.isNone, .typeError "~invalid mode") (by simp [openRules])
    cases h : a.mode <;> simp_all
  have hb : ∃ n, a.buffering = some n := by
    have := hff (a.buffering.isNone, .typeError "~invalid buffering") (by simp [openRules])
    cases h : a.buffering <;> simp_all
  obtain ⟨mode, hm⟩ := hm
  obtain ⟨buf, hb⟩ := hb
  have he : a.encoding ≠ .other := by
    intro h
    have := hff (decide (a.encoding = .other), .typeError "~invalid encoding") (by simp [openRules])
    simp [h] at this
  have hc : rwaCount mode.toList = 1 := by
    have h7 := hff (decide (1 < rwaCount (a.mode.getD "").toList),
      .valueError "can't have read/write/append mode at once") (by simp [openRules])
    have h8 := hff (decide (rwaCount (a.mode.getD "").toList = 0),
      .valueError "must have exactly one of read/write/append mode") (by simp [openRules])
    simp only [hm, Option.getD_some, decide_eq_false_iff_not] at h7 h8
    omega
  have hone := rwa_one _ hc
  simp only [hm, hb, Option.getD_some]
  have hbt := openBody_try env a mode buf (decide ('b' ∈ mode.toList)) (decide ('x' ∈ mode.toList))
    (decide ('w' ∈ mode.toList)) (decide ('a' ∈ mode.toList)) (decide ('+' ∈ mode.toList))
    (decide ('r' ∈ mode.toList)) he (by
      revert hone
      cases decide ('x' ∈ mode.toList) <;> cases decide ('r' ∈ mode.toList) <;>
        cases decide ('w' ∈ mode.toList) <;> cases decide ('a' ∈ mode.toList) <;> simp)
  rcases hob : openBody env a mode buf (decide ('b' ∈ mode.toList)) (decide ('x' ∈ mode.toList))
    (decide ('w' ∈ mode.toList)) (decide ('a' ∈ mode.toList)) (decide ('+' ∈ mode.toList))
    (decide ('r' ∈ mode.toList)) with ⟨l2, made, r2⟩
  rw [hob] at hbt
  by_cases hbw : 'b' ∈ mode.toList ∧ buf = 1
  · have h1 : (decide ('b' ∈ mode.toList) && some buf == some 1) = true := by simp [hbw.1, hbw.2]
    simp only [h1, ite_true, decide_eq_true hbw]
    rcases env.warn "line buffering (buffering=1) isn't supported in binary mode, the default buffer size will be used" "RuntimeWarning" 2 with e | ⟨⟩
    · simp [VEv.toO]
    rcases env.rawInit with e | ⟨⟩
    · simp [VEv.toO]
    dsimp only
    rw [hob, ← hbt]
    rcases r2 with e | v
    · rcases env.close with e' | ⟨⟩ <;> simp [VEv.toO]
    · simp [VEv.toO]
  · have h1 : (decide ('b' ∈ mode.toList) && some buf == some 1) = false := by
      by_cases hbm : 'b' ∈ mode.toList
      · have : buf ≠ 1 := fun h => hbw ⟨hbm, h⟩
        simp [hbm, this]
      · simp [hbm]
    simp only [h1, Bool.false_eq_true, ite_false, decide_eq_false hbw]
    rcases env.rawInit with e | ⟨⟩
    · simp
    dsimp only
    rw [hob, ← hbt]
    rcases r2 with e | v
    · rcases env.close with e' | ⟨⟩ <;> simp
    · simp

/-- `_open_code_with_warning(path)`, end to end, for every path and every scripted
callback: `warnings.warn("_pyio.open_code() may not be using hooks", RuntimeWarning, 2)`
first (that message, that category, and stacklevel 2, blaming the caller), whose
exception propagates with nothing else called; then `os.fspath(path)` (its
exception propagates); then `FileIO(f, 'r', closefd=True, opener=None)`, whose exception
(a missing file's `FileNotFoundError`) propagates unchanged with no `close()`; then
`_isatty_open_only()` (the default buffering is -1) and `BufferedReader(raw, size)` with
`size = max(min(blksize, 8 MiB), DEFAULT_BUFFER_SIZE)`; an exception of either closes the
`FileIO` once and propagates, unless `close()` raises, whose exception replaces it;
otherwise the answer is that `BufferedReader` (no text layer, whatever `isatty`
answered). -/
def OpenCodeEndSpec : Prop := ∀ (env : OpenEnv) (path : FileArg),
  let w : OEv := .warn "_pyio.open_code() may not be using hooks" "RuntimeWarning" 2
  let size := max (min env.blksize (8192 * 1024)) ioDefaultBufferSize
  let closeOr (e : PyExc) : Py OResult := match env.close with
    | .error e' => .error e'
    | .ok () => .error e
  openCode env path =
    match env.warn "_pyio.open_code() may not be using hooks" "RuntimeWarning" 2 with
    | .error e => ([w], .error e)
    | .ok () =>
    match fspath path with
    | (log, .error e) => (w :: log.map VEv.toO, .error e)
    | (log, .ok f) =>
    let pre : List OEv := w :: (log.map VEv.toO ++ [.fileio f "r" "True" "None"])
    match env.rawInit with
    | .error e => (pre, .error e)
    | .ok () =>
    match env.isatty with
    | .error e => (pre ++ [.isatty, .close "FileIO"], closeOr e)
    | .ok _ =>
    match env.bufInit with
    | .error e => (pre ++ [.isatty, .buffer "BufferedReader" size, .close "FileIO"], closeOr e)
    | .ok () => (pre ++ [.isatty, .buffer "BufferedReader" size], .ok (.buffered "BufferedReader" size))

theorem openFile_code (path : FileArg) : openFile (codeOpenArgs path) = fspath path := by
  cases path <;> rfl

theorem openCodeEndSpec_proven : OpenCodeEndSpec := by
  intro env path
  simp only [openCode, openCodeMsg]
  rcases env.warn "_pyio.open_code() may not be using hooks" "RuntimeWarning" 2 with e | ⟨⟩
  · rfl
  simp only []
  rw [openEndSpec_proven env (codeOpenArgs path), openFile_code]
  rcases fspath path with ⟨log, e | f⟩
  · rfl
  have hr := codeArgs_rules path
  simp only [codeArgs] at hr
  simp only [hr]
  have hcs : (codeOpenArgs path).mode.getD "" = "rb" := rfl
  have hbf : (codeOpenArgs path).buffering.getD 0 = -1 := rfl
  have hl : "rb".toList = ['r', 'b'] := rfl
  have hraw : rawModeOf ['r', 'b'] = "r" := by decide
  simp only [hcs, hbf, hl, hraw]
  simp only [List.mem_cons, List.not_mem_nil, or_false, show ('b' : Char) ≠ 'r' by decide,
    show ('x' : Char) ≠ 'r' by decide, show ('x' : Char) ≠ 'b' by decide,
    show ('w' : Char) ≠ 'r' by decide, show ('w' : Char) ≠ 'b' by decide,
    show ('a' : Char) ≠ 'r' by decide, show ('a' : Char) ≠ 'b' by decide,
    show ('+' : Char) ≠ 'r' by decide, show ('+' : Char) ≠ 'b' by decide,
    or_true, true_and, false_or, decide_true, decide_false,
    show ¬ ((-1 : Int) = 1) by decide, and_false, ite_false, Bool.false_eq_true, List.append_nil]
  rcases env.rawInit with e | ⟨⟩
  · simp [codeOpenArgs]
  simp only [openTry, openStages, openCls, openSize, runStages, codeOpenArgs]
  rcases hty : env.isatty with e | t
  · rcases env.close with e' | ⟨⟩ <;> simp [Except.map, runStages]
  rcases hbi : env.bufInit with e | ⟨⟩
  · rcases env.close with e' | ⟨⟩ <;> simp [Except.map, runStages]
  · simp [Except.map, runStages]

end PyLean.PyIO
