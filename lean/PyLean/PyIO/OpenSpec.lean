import PyLean.PyIO.OpenProps

/-!
`_pyio.open` (`PyIO/Open.lean`, `Lib/_pyio.py:74-272`) characterised: which argument check
fails first and with which message, the raw mode and file `FileIO` receives (with
`closefd` and `opener` as given), and, when every callback returns, the exact calls and
answer (class per mode, buffer size, line buffering, the text layer and its arguments).
The rules are stated in the docstring's terms (membership, counts), not the body's
`set` arithmetic.
-/

namespace PyLean.PyIO

open PyLean

/-- The characters of the mode table (docstring, :96-104). -/
def modeChars : List Char := ['a', 'x', 'r', 'w', 'b', '+', 't']

/-- How many of `x`, `r`, `w`, `a` the mode holds. -/
def rwaCount (cs : List Char) : Nat := (['x', 'r', 'w', 'a'].filter (· ∈ cs)).length

/-- The raw mode: the letters of `xrwa+` the mode holds, in that order. -/
def rawModeOf (cs : List Char) : String :=
  String.ofList (['x', 'r', 'w', 'a', '+'].filter (· ∈ cs))

/-- The exception of the first rule that fails. -/
def firstFail : List (Bool × PyExc) → Option PyExc
  | [] => none
  | (c, e) :: t => if c then some e else firstFail t

/-- The argument rules of :198-227, in source order, each with its exception. -/
def openRules (a : OpenArgs) : List (Bool × PyExc) :=
  let mode := a.mode.getD ""
  let cs := mode.toList
  let b := decide ('b' ∈ cs)
  [(a.mode.isNone, .typeError "~invalid mode"),
   (a.buffering.isNone, .typeError "~invalid buffering"),
   (decide (a.encoding = .other), .typeError "~invalid encoding"),
   (decide (a.errors = .other), .typeError "~invalid errors"),
   (decide (¬ (∀ c ∈ cs, c ∈ modeChars) ∨ ¬ cs.Nodup), invalidMode mode),
   (decide ('t' ∈ cs ∧ 'b' ∈ cs), .valueError "can't have text and binary mode at once"),
   (decide (1 < rwaCount cs), .valueError "can't have read/write/append mode at once"),
   (decide (rwaCount cs = 0), .valueError "must have exactly one of read/write/append mode"),
   (b && decide (a.encoding ≠ .none), .valueError "binary mode doesn't take an encoding argument"),
   (b && decide (a.errors ≠ .none), .valueError "binary mode doesn't take an errors argument"),
   (b && a.newline.isSome, .valueError "binary mode doesn't take a newline argument")]

/-- `open`'s argument checks (:194-232), for every argument and `warnings.warn`: the file
goes through `os.fspath` first (its exception propagates); then the first rule of
`openRules` that fails raises its exception (`TypeError` for a mode, buffering,
encoding or errors of the wrong type; `ValueError('invalid mode: ...')` for a character
outside the table or a repeated one; then text-and-binary, several of `x/r/w/a`, none of
them, and a binary mode with an encoding, errors or newline); otherwise a binary mode
with `buffering == 1` calls `warnings.warn` once (an exception from it propagates), and
the answer is the file as `fspath` gave it, the raw mode `rawModeOf` (the letters of
`xrwa+` present, in that order) and the flags `(binary, creating, reading, writing,
appending, updating)`, each "the letter is in the mode". -/
def OpenCheckSpec : Prop := ∀ (env : OpenEnv) (a : OpenArgs),
  openValidate env a =
    match openFile a with
    | (log, .error e) => (log, .error e)
    | (log, .ok f) =>
      match firstFail (openRules a) with
      | some e => (log, .error e)
      | none =>
        let cs := (a.mode.getD "").toList
        let ans := (f, rawModeOf cs, decide ('b' ∈ cs), decide ('x' ∈ cs), decide ('r' ∈ cs),
          decide ('w' ∈ cs), decide ('a' ∈ cs), decide ('+' ∈ cs))
        if decide ('b' ∈ cs) && a.buffering == some 1 then
          match env.warn with
          | .error e => (log ++ [.warn], .error e)
          | .ok () => (log ++ [.warn], .ok ans)
        else (log, .ok ans)

theorem contains_dec (cs : List Char) (c : Char) : cs.contains c = decide (c ∈ cs) := by
  simp

theorem rwaCount_eq (cs : List Char) :
    rwaCount cs = (decide ('x' ∈ cs)).toNat + (decide ('r' ∈ cs)).toNat +
      (decide ('w' ∈ cs)).toNat + (decide ('a' ∈ cs)).toNat := by
  unfold rwaCount
  by_cases hx : 'x' ∈ cs <;> by_cases hr : 'r' ∈ cs <;> by_cases hw : 'w' ∈ cs <;>
    by_cases ha : 'a' ∈ cs <;> simp [List.filter, hx, hr, hw, ha]

theorem rawModeOf_eq (cs : List Char) :
    (if 'x' ∈ cs then "x" else "") ++ (if 'r' ∈ cs then "r" else "") ++
      (if 'w' ∈ cs then "w" else "") ++ (if 'a' ∈ cs then "a" else "") ++
      (if '+' ∈ cs then "+" else "") = rawModeOf cs := by
  unfold rawModeOf
  apply String.toList_inj.mp
  simp only [String.toList_append, String.toList_ofList]
  by_cases hx : 'x' ∈ cs <;> by_cases hr : 'r' ∈ cs <;> by_cases hw : 'w' ∈ cs <;>
    by_cases ha : 'a' ∈ cs <;> by_cases hp : '+' ∈ cs <;> simp [List.filter, hx, hr, hw, ha, hp]

theorem modeBad_iff (cs : List Char) :
    ((cs.any fun c => !decide (c ∈ ['a', 'x', 'r', 'w', 'b', '+', 't'])) || !decide cs.Nodup) = true ↔
      (¬ (∀ c ∈ cs, c ∈ modeChars) ∨ ¬ cs.Nodup) := by
  simp [modeChars, List.any_eq_true]

theorem count_gt_iff (cs : List Char) :
    (decide ('x' ∈ cs)).toNat + (decide ('r' ∈ cs)).toNat + (decide ('w' ∈ cs)).toNat +
      (decide ('a' ∈ cs)).toNat > 1 ↔ 1 < rwaCount cs := by
  rw [rwaCount_eq]

theorem count_zero_iff (cs : List Char) :
    (!(decide ('x' ∈ cs) || decide ('r' ∈ cs) || decide ('w' ∈ cs) || decide ('a' ∈ cs))) = true ↔
      rwaCount cs = 0 := by
  rw [rwaCount_eq]
  by_cases hx : 'x' ∈ cs <;> by_cases hr : 'r' ∈ cs <;> by_cases hw : 'w' ∈ cs <;>
    by_cases ha : 'a' ∈ cs <;> simp [hx, hr, hw, ha]

theorem fspath_shape (x : FileArg) (l : List VEv) (f : FileArg) (h : fspath x = (l, .ok f)) :
    (∃ s, f = .str s) ∨ (∃ b, f = .bytes b) ∨ (∃ v, f = .int v) := by
  cases x with
  | int v => simp [fspath] at h; exact Or.inr (Or.inr ⟨v, h.2.symm⟩)
  | str s => simp [fspath] at h; exact Or.inl ⟨s, h.2.symm⟩
  | bytes b => simp [fspath] at h; exact Or.inr (Or.inl ⟨b, h.2.symm⟩)
  | path r =>
    cases r <;> simp [fspath] at h
    · exact Or.inl ⟨_, h.2.symm⟩
    · exact Or.inr (Or.inl ⟨_, h.2.symm⟩)
  | other c => simp [fspath] at h

theorem openFile_shape (a : OpenArgs) (l : List VEv) (f : FileArg) (h : openFile a = (l, .ok f)) :
    (∃ s, f = .str s) ∨ (∃ b, f = .bytes b) ∨ (∃ v, f = .int v) := by
  unfold openFile at h
  cases hf : a.file <;> rw [hf] at h
  · simp at h; exact Or.inr (Or.inr ⟨_, h.2.symm⟩)
  all_goals exact fspath_shape _ l f h

/-- The mode part of the checks, for a `str` mode and an `int` buffering. -/
theorem openCheck_mode (env : OpenEnv) (log : List VEv) (f : FileArg) (m : String) (n : Int)
    (enc err : OStr) (nl : Option String) (cf op : String) (file : FileArg)
    (he : ¬ enc = OStr.other) (hr : ¬ err = OStr.other)
    (hf : (∃ s, f = .str s) ∨ (∃ b, f = .bytes b) ∨ (∃ v, f = .int v))
    (hof : openFile ⟨file, some m, some n, enc, err, nl, cf, op⟩ = (log, .ok f)) :
    openValidate env ⟨file, some m, some n, enc, err, nl, cf, op⟩ =
    match firstFail (openRules ⟨file, some m, some n, enc, err, nl, cf, op⟩) with
      | some e => (log, .error e)
      | none =>
        let cs := m.toList
        let ans := (f, rawModeOf cs, decide ('b' ∈ cs), decide ('x' ∈ cs), decide ('r' ∈ cs),
          decide ('w' ∈ cs), decide ('a' ∈ cs), decide ('+' ∈ cs))
        if decide ('b' ∈ cs) && (some n == some 1) then
          match env.warn with
          | .error e => (log ++ [.warn], .error e)
          | .ok () => (log ++ [.warn], .ok ans)
        else (log, .ok ans) := by
  unfold openValidate
  rw [hof]
  clear hof
  rcases hf with ⟨s, rfl⟩ | ⟨b, rfl⟩ | ⟨v, rfl⟩ <;>
  · simp only [contains_dec, he, hr, ite_false, openRules, firstFail, Option.isNone_some,
      Option.getD_some, Bool.false_eq_true, decide_false, decide_eq_true_eq, Bool.and_eq_true,
      modeBad_iff, count_gt_iff, count_zero_iff, rawModeOf_eq, beq_iff_eq, Option.some.injEq, ne_eq]
    by_cases h1 : ¬ (∀ c ∈ m.toList, c ∈ modeChars) ∨ ¬ m.toList.Nodup
    · simp only [h1, and_self, true_and, and_true, not_false_eq_true, ne_eq, ite_true]
    simp only [h1, ite_false]
    by_cases h2 : 't' ∈ m.toList ∧ 'b' ∈ m.toList
    · simp only [h2, and_self, true_and, and_true, not_false_eq_true, ne_eq, ite_true]
    simp only [h2, ite_false]
    by_cases h3 : 1 < rwaCount m.toList
    · simp only [h3, and_self, true_and, and_true, not_false_eq_true, ne_eq, ite_true]
    simp only [h3, ite_false]
    by_cases h4 : rwaCount m.toList = 0
    · simp only [h4, and_self, true_and, and_true, not_false_eq_true, ne_eq, ite_true]
    simp only [h4, ite_false]
    by_cases h5 : 'b' ∈ m.toList ∧ ¬ enc = OStr.none
    · simp only [h5, and_self, true_and, and_true, not_false_eq_true, ne_eq, ite_true]
    simp only [h5, ite_false]
    by_cases h6 : 'b' ∈ m.toList ∧ ¬ err = OStr.none
    · simp only [h6, and_self, true_and, and_true, not_false_eq_true, ne_eq, ite_true]
    simp only [h6, ite_false]
    by_cases h7 : 'b' ∈ m.toList ∧ nl.isSome = true
    · simp only [h7, and_self, true_and, and_true, not_false_eq_true, ne_eq, ite_true]
    simp only [h7, ite_false]
    by_cases h8 : 'b' ∈ m.toList ∧ n = 1
    · simp only [h8, and_self, true_and, and_true, not_false_eq_true, ne_eq, ite_true]
      cases env.warn <;> rfl
    · simp only [h8, ite_false]

theorem openCheckSpec_proven : OpenCheckSpec := by
  intro env a
  rcases hof : openFile a with ⟨log, e | f⟩
  · unfold openValidate
    rw [hof]
  · have hs := openFile_shape a log f hof
    rcases a with ⟨file, mode, buf, enc, err, nl, cf, op⟩
    cases mode with
    | none =>
      unfold openValidate
      rw [hof]
      rcases hs with ⟨s, rfl⟩ | ⟨b, rfl⟩ | ⟨v, rfl⟩ <;> rfl
    | some m =>
      cases buf with
      | none =>
        unfold openValidate
        rw [hof]
        rcases hs with ⟨s, rfl⟩ | ⟨b, rfl⟩ | ⟨v, rfl⟩ <;> rfl
      | some n =>
        by_cases he : enc = OStr.other
        · subst he
          unfold openValidate
          rw [hof]
          rcases hs with ⟨s, rfl⟩ | ⟨b, rfl⟩ | ⟨v, rfl⟩ <;> rfl
        by_cases hr : err = OStr.other
        · subst hr
          unfold openValidate
          rw [hof]
          rcases hs with ⟨s, rfl⟩ | ⟨b, rfl⟩ | ⟨v, rfl⟩ <;> simp [he, openRules, firstFail]
        rw [openCheck_mode env log f m n enc err nl cf op file he hr hs hof]
        simp only [hof]
        rfl

theorem firstFail_none (l : List (Bool × PyExc)) : firstFail l = none ↔ ∀ p ∈ l, p.1 = false := by
  induction l with
  | nil => simp [firstFail]
  | cons x t ih =>
    rcases x with ⟨c, e⟩
    cases c <;> simp [firstFail, ih]

/-- `open`'s mode rules (the docstring, _pyio.py:94-112 and :122-124, and `io.rst`: the
characters of the mode table, each at most once, exactly one of `x`/`r`/`w`/`a`, `t`
and `b` not both, and a binary mode takes no `encoding`, `errors` or `newline`): for
arguments of the right types (`os.fspath` succeeds, a `str` mode, an `int` buffering,
`encoding`/`errors` `None` or a `str`) and a `warnings.warn` that returns, the checks of
:194-232 pass exactly when these hold. -/
def OpenModeSpec : Prop := ∀ (env : OpenEnv) (a : OpenArgs) (log : List VEv) (f : FileArg)
    (mode : String) (buf : Int),
  env.warn = .ok () → openFile a = (log, .ok f) → a.mode = some mode → a.buffering = some buf →
  a.encoding ≠ .other → a.errors ≠ .other →
  ((openValidate env a).2.toBool = true ↔
    (∀ c ∈ mode.toList, c ∈ modeChars) ∧ mode.toList.Nodup ∧
    ¬ ('t' ∈ mode.toList ∧ 'b' ∈ mode.toList) ∧ rwaCount mode.toList = 1 ∧
    ('b' ∈ mode.toList → a.encoding = .none ∧ a.errors = .none ∧ a.newline = none))

theorem openModeSpec_proven : OpenModeSpec := by
  intro env a log f mode buf hw hof hm hb he hr
  rw [openCheckSpec_proven env a, hof]
  simp only []
  have key : firstFail (openRules a) = none ↔
      ((∀ c ∈ mode.toList, c ∈ modeChars) ∧ mode.toList.Nodup ∧
      ¬ ('t' ∈ mode.toList ∧ 'b' ∈ mode.toList) ∧ rwaCount mode.toList = 1 ∧
      ('b' ∈ mode.toList → a.encoding = .none ∧ a.errors = .none ∧ a.newline = none)) := by
    rw [firstFail_none]
    simp only [openRules, hm, hb, Option.isNone_some, Option.getD_some, List.mem_cons,
      List.not_mem_nil, forall_eq_or_imp, decide_eq_false_iff_not, he, hr, not_false_eq_true,
      Bool.and_eq_false_iff, true_and, or_false, implies_true, and_true]
    rcases a with ⟨file, mode', buf', enc, err, nl, cf, op⟩
    simp only [] at hm hb he hr ⊢
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      have h7' := h7 _ rfl
      refine ⟨?_, ?_, h2, by omega, ?_⟩
      · exact Classical.byContradiction fun hc => h1 (Or.inl hc)
      · exact Classical.byContradiction fun hc => h1 (Or.inr hc)
      · intro hbm
        refine ⟨?_, ?_, ?_⟩
        · rcases h5 with h5 | h5
          · exact absurd hbm h5
          · simpa using h5
        · rcases h6 with h6 | h6
          · exact absurd hbm h6
          · simpa using h6
        · cases nl <;> simp_all
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨?_, h3, by omega, by omega, ?_, ?_, ?_⟩
      · rintro (hc | hc)
        · exact hc h1
        · exact hc h2
      · by_cases hbm : 'b' ∈ mode.toList
        · exact Or.inr (by simp [(h5 hbm).1])
        · exact Or.inl hbm
      · by_cases hbm : 'b' ∈ mode.toList
        · exact Or.inr (by simp [(h5 hbm).2.1])
        · exact Or.inl hbm
      · rintro p rfl
        by_cases hbm : 'b' ∈ mode.toList
        · simp [hbm, (h5 hbm).2.2]
        · simp [hbm]
  rcases hff : firstFail (openRules a) with _ | e
  · simp only [hff, true_iff] at key ⊢
    refine ⟨fun _ => key, fun _ => ?_⟩
    split
    · rw [hw]; rfl
    · rfl
  · simp only [hff, reduceCtorEq, false_iff] at key ⊢
    simp only [Except.toBool, Bool.false_eq_true, false_iff]; exact key

/-- The calls `open` makes and what it answers when every callback returns (the
docstring, _pyio.py:114-131 and :180-187: "in text mode ... a TextIOWrapper. When used
to open a file in a binary mode, ... in read binary mode, it returns a BufferedReader; in
write binary and append binary modes, it returns a BufferedWriter, and in read/write
mode, it returns a BufferedRandom"; "0 to switch buffering off (only allowed in binary
mode), 1 to select line buffering (only usable in text mode)"; a negative `buffering`
takes the size `max(min(blocksize, 8 MiB), DEFAULT_BUFFER_SIZE)` and line buffering for
an interactive file). For every argument that passes the checks (`firstFail` none), every
`blksize` and `_isatty_open_only()` answer: the calls are `__fspath__` (if any), the
`RuntimeWarning` for a binary mode with `buffering == 1`, `FileIO(file, rawmode,
closefd, opener=opener)` with the file `fspath` gave, the raw mode `rawModeOf` and the
`closefd`/`opener` objects as given, then `_isatty_open_only()` exactly when `buffering`
is negative; with `buffering == 0` a binary mode answers the `FileIO` and a text mode
closes it and raises `ValueError("can't have unbuffered text I/O")`; otherwise the
buffered class follows the mode (`+`: `BufferedRandom`; else `x`/`w`/`a`:
`BufferedWriter`; else `BufferedReader`) with the size `buffering`, or the heuristic for 1
or a negative value; a binary mode answers it; a text mode calls `text_encoding` (an
`EncodingWarning` when the encoding is `None` and `warn_default_encoding` is set), then
`TextIOWrapper(buffer, encoding, errors, newline, line_buffering)` with the encoding
given (or `utf-8`/`locale` by UTF-8 mode), `errors` and `newline` as given, line buffering
exactly when `buffering` is 1, or negative and `_isatty_open_only()` answered true, and
sets `text.mode`. -/
def OpenResultSpec : Prop := ∀ (env : OpenEnv) (a : OpenArgs) (log0 : List VEv) (f : FileArg)
    (mode : String) (buf : Int) (tty : Bool),
  env.warn = .ok () → env.rawInit = .ok () → env.bufInit = .ok () → env.textInit = .ok () →
  env.setMode = .ok () → env.close = .ok () → env.isatty = .ok tty →
  openFile a = (log0, .ok f) → a.mode = some mode → a.buffering = some buf →
  firstFail (openRules a) = none →
  let cs := mode.toList
  let lb : Bool := buf == 1 || (decide (buf < 0) && tty)
  let size := if buf = 1 ∨ buf < 0 then max (min env.blksize (8192 * 1024)) ioDefaultBufferSize else buf
  let cls := if '+' ∈ cs then "BufferedRandom"
    else if 'x' ∈ cs ∨ 'w' ∈ cs ∨ 'a' ∈ cs then "BufferedWriter" else "BufferedReader"
  let enc := match a.encoding with
    | .str s => s
    | _ => if env.utf8 then "utf-8" else "locale"
  let pre : List OEv := log0.map VEv.toO ++
    (if 'b' ∈ cs ∧ buf = 1 then [.warn "RuntimeWarning"] else []) ++
    [.fileio f (rawModeOf cs) a.closefd a.opener] ++ (if buf ≠ 1 ∧ buf < 0 then [.isatty] else [])
  pyOpen env a =
    if buf = 0 then
      (if 'b' ∈ cs then (pre, .ok .raw)
       else (pre ++ [.close "FileIO"], .error (.valueError "can't have unbuffered text I/O")))
    else if 'b' ∈ cs then (pre ++ [.buffer cls size], .ok (.buffered cls size))
    else (pre ++ [.buffer cls size] ++
        (if a.encoding = .none ∧ env.warnFlag = true then [.warn "EncodingWarning"] else []) ++
        [.text enc a.errors a.newline lb, .setMode], .ok (.text cls size lb enc))

theorem heur_pos (k : Int) : 0 < max (min k (8192 * 1024)) ioDefaultBufferSize := by
  unfold ioDefaultBufferSize; omega

theorem str_roundtrip (s : String) :
    String.ofList ((s.toList.map Char.toNat).map Char.ofNat) = s := by
  simp [List.map_map, Function.comp_def]

theorem str_roundtrip' (s : String) :
    String.ofList (List.map (Char.ofNat ∘ Char.toNat) s.toList) = s := by
  have h : (Char.ofNat ∘ Char.toNat) = id := funext fun c => by simp
  simp [h]

/-- The `try:` body (:241-272) when every callback returns, for an open mode with one of
`x/r/w/a` set: the calls, the object `result` holds, and the answer. -/
theorem openBody_char (env : OpenEnv) (a : OpenArgs) (mode : String) (buf : Int)
    (binary creating writing appending updating reading : Bool) (tty : Bool)
    (hw : env.warn = .ok ()) (hbi : env.bufInit = .ok ()) (hti : env.textInit = .ok ())
    (hsm : env.setMode = .ok ()) (hty : env.isatty = .ok tty) (he : a.encoding ≠ .other)
    (hone : (creating || reading || writing || appending) = true) :
    let lb : Bool := buf == 1 || (decide (buf < 0) && tty)
    let size := if buf = 1 ∨ buf < 0 then max (min env.blksize (8192 * 1024)) ioDefaultBufferSize
      else buf
    let cls := if updating then "BufferedRandom"
      else if creating || writing || appending then "BufferedWriter" else "BufferedReader"
    let enc := match a.encoding with
      | .str s => s
      | _ => if env.utf8 then "utf-8" else "locale"
    let isa : List BEv := if buf ≠ 1 ∧ buf < 0 then [.isatty] else []
    openBody env a mode buf binary creating writing appending updating reading =
      if buf = 0 then
        (if binary then (isa, "FileIO", .ok .raw)
         else (isa, "FileIO", .error (.valueError "can't have unbuffered text I/O")))
      else if binary then (isa ++ [.buffer cls size], cls, .ok (.buffered cls size))
      else (isa ++ [.buffer cls size] ++
          (if a.encoding = .none ∧ env.warnFlag = true then [BEv.warn] else []) ++
          [.text enc a.errors a.newline lb, .setMode], "TextIOWrapper", .ok (.text cls size lb enc)) := by
  have hcls : (if updating then some "BufferedRandom"
      else if creating || writing || appending then some "BufferedWriter"
      else if reading then some "BufferedReader" else none) =
      some (if updating then "BufferedRandom"
        else if creating || writing || appending then "BufferedWriter" else "BufferedReader") := by
    cases updating <;> cases creating <;> cases writing <;> cases appending <;> cases reading <;>
      simp_all
  have hp := heur_pos env.blksize
  rcases a with ⟨file, mode', buf', enc0, err, nl, cf, op⟩
  simp only [] at he ⊢
  unfold openBody
  simp only [hcls]
  generalize max (min env.blksize (8192 * 1024)) ioDefaultBufferSize = H at hp ⊢
  generalize (if updating = true then "BufferedRandom"
    else if (creating || writing || appending) = true then "BufferedWriter"
    else "BufferedReader") = cls
  have hp1 : ¬ H < 0 := by omega
  have hp2 : ¬ H = 0 := by omega
  have hcase : buf = 1 ∨ buf < 0 ∨ buf = 0 ∨ 1 < buf := by omega
  cases enc0 with
  | other => exact absurd rfl he
  | none =>
    rcases hcase with h | h | h | h
    · subst h
      cases binary <;> cases hwf : env.warnFlag <;> cases hu : env.utf8 <;>
        simp [hp1, hp2, hw, hbi, hti, hsm, hwf, hu, textEncoding, defaultEnc, str_roundtrip, Except.map]
    · have h1 : buf ≠ 1 := by omega
      have h3 : buf ≠ 0 := by omega
      cases binary <;> cases tty <;> cases hwf : env.warnFlag <;> cases hu : env.utf8 <;>
        simp [h, h1, h3, hp1, hp2, hw, hbi, hti, hsm, hty, hwf, hu, textEncoding, defaultEnc, Except.map,
          str_roundtrip]
    · subst h
      cases binary <;> simp
    · have h1 : buf ≠ 1 := by omega
      have h2 : ¬ buf < 0 := by omega
      have h3 : buf ≠ 0 := by omega
      cases binary <;> cases hwf : env.warnFlag <;> cases hu : env.utf8 <;>
        simp [h1, h2, h3, hw, hbi, hti, hsm, hwf, hu, textEncoding, defaultEnc, str_roundtrip, Except.map]
  | str s =>
    rcases hcase with h | h | h | h
    · subst h
      cases binary <;> simp [hp1, hp2, hw, hbi, hti, hsm, textEncoding, str_roundtrip, str_roundtrip']
    · have h1 : buf ≠ 1 := by omega
      have h3 : buf ≠ 0 := by omega
      cases binary <;> cases tty <;>
        simp [h, h1, h3, hp1, hp2, hw, hbi, hti, hsm, hty, textEncoding, str_roundtrip, str_roundtrip']
    · subst h
      cases binary <;> simp
    · have h1 : buf ≠ 1 := by omega
      have h2 : ¬ buf < 0 := by omega
      have h3 : buf ≠ 0 := by omega
      cases binary <;> simp [h1, h2, h3, hw, hbi, hti, hsm, textEncoding, str_roundtrip, str_roundtrip']

theorem rwa_one (cs : List Char) (h : rwaCount cs = 1) :
    (decide ('x' ∈ cs) || decide ('r' ∈ cs) || decide ('w' ∈ cs) || decide ('a' ∈ cs)) = true := by
  rw [rwaCount_eq] at h
  by_cases hx : 'x' ∈ cs <;> by_cases hr : 'r' ∈ cs <;> by_cases hw : 'w' ∈ cs <;>
    by_cases ha : 'a' ∈ cs <;> simp_all

theorem openResultSpec_proven : OpenResultSpec := by
  intro env a log0 f mode buf tty hw hraw hbi hti hsm hcl hty hof hm hb hff
  have hff0 := hff
  rw [firstFail_none] at hff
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
  have hob := openBody_char env a mode buf (decide ('b' ∈ mode.toList)) (decide ('x' ∈ mode.toList))
    (decide ('w' ∈ mode.toList)) (decide ('a' ∈ mode.toList)) (decide ('+' ∈ mode.toList))
    (decide ('r' ∈ mode.toList)) tty hw hbi hti hsm hty he (by
      revert hone
      cases decide ('x' ∈ mode.toList) <;> cases decide ('r' ∈ mode.toList) <;>
        cases decide ('w' ∈ mode.toList) <;> cases decide ('a' ∈ mode.toList) <;> simp)
  simp only [] at hob
  unfold pyOpen
  rw [openCheckSpec_proven env a, hof]
  simp only [hff0, hm, hb, Option.getD_some]
  by_cases hbw : 'b' ∈ mode.toList ∧ buf = 1
  · obtain ⟨hbm, rfl⟩ := hbw
    have hif : (decide ('b' ∈ mode.toList) && some (1 : Int) == some 1) = true := by simp [hbm]
    simp only [hif, ite_true, hw, hraw]
    rw [hob]
    simp only [hbm, decide_true, ite_true, show ¬ ((1 : Int) = 0) by omega, ite_false,
      Bool.false_eq_true]
    simp [hbm, VEv.toO, BEv.toO, or_assoc]
  · have hif : (decide ('b' ∈ mode.toList) && some buf == some 1) = false := by
      by_cases hbm : 'b' ∈ mode.toList
      · have : buf ≠ 1 := fun h => hbw ⟨hbm, h⟩
        simp [hbm, this]
      · simp [hbm]
    simp only [hif, Bool.false_eq_true, ite_false, hraw]
    rw [hob]
    have hw1 : ¬ ('b' ∈ mode.toList ∧ buf = 1) := hbw
    have hisa : List.map BEv.toO (if buf ≠ 1 ∧ buf < 0 then [BEv.isatty] else []) =
        (if buf ≠ 1 ∧ buf < 0 then [OEv.isatty] else []) := by
      by_cases h : buf ≠ 1 ∧ buf < 0 <;> simp [h, BEv.toO]
    have hwarn : List.map BEv.toO (if a.encoding = .none ∧ env.warnFlag = true then [BEv.warn] else []) =
        (if a.encoding = .none ∧ env.warnFlag = true then [OEv.warn "EncodingWarning"] else []) := by
      by_cases h : a.encoding = .none ∧ env.warnFlag = true <;> simp [h, BEv.toO]
    by_cases h0 : buf = 0
    · by_cases hbm : 'b' ∈ mode.toList
      · simp only [h0, hbm, decide_true, ite_true]
        simp
      · simp only [h0, hbm, decide_false, Bool.false_eq_true, ite_true, ite_false, hcl, hw1,
          List.map_append, hisa, List.append_assoc, and_false]
        simp [h0]
    · by_cases hbm : 'b' ∈ mode.toList
      · simp only [h0, hbm, decide_true, ite_true, ite_false, hw1, List.map_append, hisa,
          List.append_assoc, List.map_cons, List.map_nil, BEv.toO]
        have hb1 : buf ≠ 1 := fun h => hw1 ⟨hbm, h⟩
        simp [hbm, hb1, or_assoc]
      · simp only [h0, hbm, decide_false, Bool.false_eq_true, ite_true, ite_false, hw1,
          List.map_append, hisa, hwarn, List.append_assoc, List.map_cons, List.map_nil, BEv.toO,
          and_false]
        simp [hbm, or_assoc]

/-- The arguments `open(path, "rb")` passes. -/
abbrev codeArgs (path : FileArg) : OpenArgs := codeOpenArgs path

theorem codeArgs_rules (path : FileArg) : firstFail (openRules (codeArgs path)) = none := by
  simp [openRules, firstFail, codeOpenArgs, modeChars, rwaCount]

/-- `_open_code_with_warning(path)` (_pyio.py:276-290, "Opens the provided file with mode
'rb'"), for every path and every scripted callback: exactly one
`warnings.warn(..., RuntimeWarning, 2)` first, whose exception propagates with no file
opened; when it and every callback of `open` return and `os.fspath` gives `f`, the calls
are that warning, `__fspath__` (if any), `FileIO(f, 'r', closefd=True, opener=None)`,
`_isatty_open_only()` (the default buffering is -1) and `BufferedReader(raw, size)` with
the heuristic size `max(min(blksize, 8 MiB), DEFAULT_BUFFER_SIZE)`, and the answer is that
`BufferedReader`, with no line buffering and no text layer, whatever `isatty` answered. -/
def OpenCodeSpec : Prop := ∀ (env : OpenEnv) (w : Py Unit) (path : FileArg),
  (∀ e, w = .error e → openCode env w path = ([.warn "RuntimeWarning"], .error e)) ∧
  (∀ (log0 : List VEv) (f : FileArg) (tty : Bool), w = .ok () →
    env.warn = .ok () → env.rawInit = .ok () → env.bufInit = .ok () → env.textInit = .ok () →
    env.setMode = .ok () → env.close = .ok () → env.isatty = .ok tty →
    openFile (codeArgs path) = (log0, .ok f) →
    let size := max (min env.blksize (8192 * 1024)) ioDefaultBufferSize
    openCode env w path =
      (.warn "RuntimeWarning" :: (log0.map VEv.toO ++
        [.fileio f "r" "True" "None", .isatty, .buffer "BufferedReader" size]),
       .ok (.buffered "BufferedReader" size)))

theorem openCodeSpec_proven : OpenCodeSpec := by
  intro env w path
  refine ⟨fun e he => by subst he; rfl, ?_⟩
  intro log0 f tty hw hwarn hraw hbi hti hsm hcl hty hof
  subst hw
  have h := openResultSpec_proven env (codeArgs path) log0 f "rb" (-1) tty hwarn hraw hbi hti hsm hcl
    hty hof rfl rfl (codeArgs_rules path)
  have hr : rawModeOf ['r', 'b'] = "r" := by decide
  have hcs : "rb".toList = ['r', 'b'] := rfl
  simp only [openCode]
  simp only [] at h
  rw [h]
  simp [hr, hcs, codeOpenArgs]
