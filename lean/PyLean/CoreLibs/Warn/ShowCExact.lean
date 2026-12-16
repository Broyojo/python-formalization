import PyLean.CoreLibs.Warn.ShowC

/-!
C `show_warning` (Python/_warnings.c:669-736, CPython 3.15.2) over all inputs: for every path of
the body, the exact texts written to `sys.stderr`, in order, and whether `lost sys.stderr` went to
the C `stderr`. The expected outputs are written out per case, not computed by the model.

Every error ends at the `error:` label (:732-735), which clears it, so the outcome is only the
`COut`. The cases:
* `category.__name__` raises (:678-681): nothing, no `lost` line (the `goto error` is before the
  `sys.stderr` lookup).
* `sys.stderr` deleted (`PySys_GetOptionalAttr` gives 0, :683-686): only the `lost` line.
* `sys.stderr` None, a str or an int: found (`PySys_GetOptionalAttr` gives 1), so no `lost` line;
  the first `PyFile_WriteObject` fails at `PyObject_GetAttr(f, "write")`
  (Objects/fileobject.c:115-117) before `str(filename)`, so nothing is written.
* A file object (`O.obj k`): the six header writes (:689-700), each `goto error` on failure,
  where a `PyFile_WriteObject` fails either at `str(v)` (fileobject.c:118-125) before the call, or
  at the call (:127-131); the first is `str(filename)`, which for a str subclass is its
  `__str__` (another text, or raising: then nothing at all is written); then the module_globals
  line written raw and `"\n"` (:724-726), or `display_source_line` (:729; traceback.c:506-627),
  which reads the file name's data, not its `str()`: nothing for a `<...>` name or an unread line,
  else `"  "`, the line with its leading `' '`/`'\t'`/`'\f'` removed, `"\n"`, stopping at the first
  refused write.

Scope (as in `ShowC.lean`): `f.write(t)` is the callback `E.write k t`, a function of the text, so a
file that refuses a text refuses it every time (a stateful file is out of scope).
-/

namespace PyLean.CoreLibs.Warn.ShowC

open PyLean PyLean.CoreLibs.Warn PyLean.CoreLibs.Warn.Fmt

/-- The shape of `show_warning`: environment, `sys.stderr` (`none` when deleted), the file reader of
`display_source_line` (of the file name's data), `filename`, `lineno`, `text`, `category`,
`sourceline`. -/
abbrev SW := Fmt.OEnv → Option O → (String → Int → Option String) → StrArg → Int → O → O →
  Option String → COut

/-- `":%d: "` of :676. -/
def lnTxt (lineno : Int) : String := ":" ++ toString lineno ++ ": "

/-- The six header writes returned (:689-700): `fs = str(filename)` (the str itself, or a
subclass's `__str__`), `":lineno: "`, `s = str(category.__name__)`, `": "`, `x = str(text)`,
`"\n"`. -/
def HdrOk (E : Fmt.OEnv) (k : Nat) (fn : StrArg) (lineno : Int) (name text : O)
    (fs s x : String) : Prop :=
  fn.str = .ok fs ∧ E.write k fs = .ok () ∧ E.write k (lnTxt lineno) = .ok () ∧
  strO E name = .ok s ∧ E.write k s = .ok () ∧ E.write k ": " = .ok () ∧ strO E text = .ok x ∧
  E.write k x = .ok () ∧ E.write k "\n" = .ok ()

/-- The name `display_source_line` does not open (traceback.c:506-513), read from its data. -/
def Bracketed (filename : String) : Prop := filename.front = '<' ∧ filename.back = '>'

/-- The line `display_source_line` writes after `"  "`: leading `' '`, `'\t'`, `'\f'` removed
(traceback.c:593-609). -/
def lstripC (l : String) : String := String.ofList (l.toList.dropWhile cIndent)

/-- What `show_warning` writes on every path, each case with its exact output. -/
structure ExactSpec (sw : SW) : Prop where
  /-- :678-681, `category.__name__` raises: nothing at all. -/
  nameRaises : ∀ E st rl (fn : StrArg) ln t c sl e, nameO E c = .error e →
    sw E st rl fn ln t c sl = ⟨false, []⟩
  /-- :683-686, `sys.stderr` deleted: only `lost sys.stderr`. -/
  stderrMissing : ∀ E rl (fn : StrArg) ln t c sl n, nameO E c = .ok n →
    sw E none rl fn ln t c sl = ⟨true, []⟩
  /-- `sys.stderr` None, a str or an int: found, no `write` attribute, nothing written. -/
  stderrNoWrite : ∀ E f rl (fn : StrArg) ln t c sl n, nameO E c = .ok n → (∀ k, f ≠ .obj k) →
    sw E (some f) rl fn ln t c sl = ⟨false, []⟩
  /-- :689-690, `str(filename)` raises (a str subclass's `__str__`, or its non-str result,
  Objects/object.c:832-837): nothing written, nothing after. -/
  filenameStrRaises : ∀ E k rl (fn : StrArg) ln t c sl n e, nameO E c = .ok n → fn.str = .error e →
    sw E (some (.obj k)) rl fn ln t c sl = ⟨false, []⟩
  /-- :689-690, the file name's `str()` refused. -/
  failFilename : ∀ E k rl (fn : StrArg) ln t c sl n fs e, nameO E c = .ok n → fn.str = .ok fs →
    E.write k fs = .error e →
    sw E (some (.obj k)) rl fn ln t c sl = ⟨false, []⟩
  /-- :691-692, `":lineno: "` refused. -/
  failLineno : ∀ E k rl (fn : StrArg) ln t c sl n fs e, nameO E c = .ok n → fn.str = .ok fs →
    E.write k fs = .ok () → E.write k (lnTxt ln) = .error e →
    sw E (some (.obj k)) rl fn ln t c sl = ⟨false, [fs]⟩
  /-- :693-694, `str(category.__name__)` raises: not written, nothing after. -/
  nameStrRaises : ∀ E k rl (fn : StrArg) ln t c sl n fs e, nameO E c = .ok n → fn.str = .ok fs →
    E.write k fs = .ok () → E.write k (lnTxt ln) = .ok () → strO E n = .error e →
    sw E (some (.obj k)) rl fn ln t c sl = ⟨false, [fs, lnTxt ln]⟩
  /-- :693-694, the name refused. -/
  failName : ∀ E k rl (fn : StrArg) ln t c sl n fs s e, nameO E c = .ok n → fn.str = .ok fs →
    E.write k fs = .ok () → E.write k (lnTxt ln) = .ok () → strO E n = .ok s →
    E.write k s = .error e →
    sw E (some (.obj k)) rl fn ln t c sl = ⟨false, [fs, lnTxt ln]⟩
  /-- :695-696, `": "` refused. -/
  failColon : ∀ E k rl (fn : StrArg) ln t c sl n fs s e, nameO E c = .ok n → fn.str = .ok fs →
    E.write k fs = .ok () → E.write k (lnTxt ln) = .ok () → strO E n = .ok s →
    E.write k s = .ok () → E.write k ": " = .error e →
    sw E (some (.obj k)) rl fn ln t c sl = ⟨false, [fs, lnTxt ln, s]⟩
  /-- :697-698, `str(text)` raises: not written, nothing after. -/
  textStrRaises : ∀ E k rl (fn : StrArg) ln t c sl n fs s e, nameO E c = .ok n → fn.str = .ok fs →
    E.write k fs = .ok () → E.write k (lnTxt ln) = .ok () → strO E n = .ok s →
    E.write k s = .ok () → E.write k ": " = .ok () → strO E t = .error e →
    sw E (some (.obj k)) rl fn ln t c sl = ⟨false, [fs, lnTxt ln, s, ": "]⟩
  /-- :697-698, the text refused. -/
  failText : ∀ E k rl (fn : StrArg) ln t c sl n fs s x e, nameO E c = .ok n → fn.str = .ok fs →
    E.write k fs = .ok () → E.write k (lnTxt ln) = .ok () → strO E n = .ok s →
    E.write k s = .ok () → E.write k ": " = .ok () → strO E t = .ok x → E.write k x = .error e →
    sw E (some (.obj k)) rl fn ln t c sl = ⟨false, [fs, lnTxt ln, s, ": "]⟩
  /-- :699-700, the newline refused. -/
  failNl : ∀ E k rl (fn : StrArg) ln t c sl n fs s x e, nameO E c = .ok n → fn.str = .ok fs →
    E.write k fs = .ok () → E.write k (lnTxt ln) = .ok () → strO E n = .ok s →
    E.write k s = .ok () → E.write k ": " = .ok () → strO E t = .ok x → E.write k x = .ok () →
    E.write k "\n" = .error e →
    sw E (some (.obj k)) rl fn ln t c sl = ⟨false, [fs, lnTxt ln, s, ": ", x]⟩
  /-- :724-726, the module_globals line refused: `"\n"` is not written either (the pending
  error, fileobject.c:146-156). -/
  srcFail : ∀ E k rl (fn : StrArg) ln t c sl n fs s x e, nameO E c = .ok n → HdrOk E k fn ln n t fs s x →
    E.write k sl = .error e →
    sw E (some (.obj k)) rl fn ln t c (some sl) = ⟨false, [fs, lnTxt ln, s, ": ", x, "\n"]⟩
  /-- :724-726, the module_globals line written as given (not stripped), then `"\n"`. -/
  srcOk : ∀ E k rl (fn : StrArg) ln t c sl n fs s x, nameO E c = .ok n → HdrOk E k fn ln n t fs s x →
    E.write k sl = .ok () →
    sw E (some (.obj k)) rl fn ln t c (some sl) =
      ⟨false, [fs, lnTxt ln, s, ": ", x, "\n", sl, "\n"]⟩
  /-- :729, traceback.c:506-513: a `<...>` name (its data) is not read. -/
  dispBracket : ∀ E k rl (fn : StrArg) ln t c n fs s x, nameO E c = .ok n → HdrOk E k fn ln n t fs s x →
    Bracketed fn.data →
    sw E (some (.obj k)) rl fn ln t c none = ⟨false, [fs, lnTxt ln, s, ": ", x, "\n"]⟩
  /-- :729, traceback.c:515-592: no line read. -/
  dispNoLine : ∀ E k rl (fn : StrArg) ln t c n fs s x, nameO E c = .ok n → HdrOk E k fn ln n t fs s x →
    ¬ Bracketed fn.data → rl fn.data ln = none →
    sw E (some (.obj k)) rl fn ln t c none = ⟨false, [fs, lnTxt ln, s, ": ", x, "\n"]⟩
  /-- traceback.c:615-616, the indent refused. -/
  dispFailIndent : ∀ E k rl (fn : StrArg) ln t c n fs s x l e, nameO E c = .ok n →
    HdrOk E k fn ln n t fs s x → ¬ Bracketed fn.data → rl fn.data ln = some l →
    E.write k "  " = .error e →
    sw E (some (.obj k)) rl fn ln t c none = ⟨false, [fs, lnTxt ln, s, ": ", x, "\n"]⟩
  /-- traceback.c:617-622, the stripped line refused. -/
  dispFailLine : ∀ E k rl (fn : StrArg) ln t c n fs s x l e, nameO E c = .ok n →
    HdrOk E k fn ln n t fs s x → ¬ Bracketed fn.data → rl fn.data ln = some l →
    E.write k "  " = .ok () → E.write k (lstripC l) = .error e →
    sw E (some (.obj k)) rl fn ln t c none = ⟨false, [fs, lnTxt ln, s, ": ", x, "\n", "  "]⟩
  /-- traceback.c:615-627, all written: `"  "`, the stripped line, `"\n"`. -/
  dispOk : ∀ E k rl (fn : StrArg) ln t c n fs s x l, nameO E c = .ok n → HdrOk E k fn ln n t fs s x →
    ¬ Bracketed fn.data → rl fn.data ln = some l → E.write k "  " = .ok () →
    E.write k (lstripC l) = .ok () →
    sw E (some (.obj k)) rl fn ln t c none =
      ⟨false, [fs, lnTxt ln, s, ": ", x, "\n", "  ", lstripC l, "\n"]⟩

/-- C `show_warning`'s output on every path. -/
def ShowWarningExact : Prop := ExactSpec showWarning

/-! ## Proof -/

theorem strO_s (E : Fmt.OEnv) (s : String) : strO E (.str s) = .ok s := rfl

theorem writeVal_objk (E : Fmt.OEnv) (k : Nat) (sv : Py String) :
    writeVal E (.obj k) sv = match sv with
      | .ok s => (match E.write k s with | .ok _ => .ok s | .error e => .error e)
      | .error e => .error e := by
  unfold writeVal
  cases sv with
  | error e => simp [writeAttr, bind, Except.bind]
  | ok s =>
    cases hw : E.write k s <;> simp [writeAttr, writeO, hw, bind, Except.bind, pure, Except.pure]

theorem writeObj_objk (E : Fmt.OEnv) (k : Nat) (v : O) :
    writeObj E (.obj k) v = match strO E v with
      | .ok s => (match E.write k s with | .ok _ => .ok s | .error e => .error e)
      | .error e => .error e := by
  rw [writeObj_eq, writeVal_objk]

theorem writeStr_objk (E : Fmt.OEnv) (k : Nat) (s : String) :
    writeStr E (.obj k) s = match E.write k s with | .ok _ => .ok s | .error e => .error e := by
  simp [writeStr, writeObj_objk, strO]

theorem writeVal_nonobj (f : O) (hf : ∀ k, f ≠ .obj k) (E : Fmt.OEnv) (sv : Py String) :
    ∃ e, writeVal E f sv = .error e := by
  cases f with
  | obj k => exact absurd rfl (hf k)
  | _ => exact ⟨_, rfl⟩

/-- The common unfolding for a file object whose name lookup returned. -/
theorem sw_obj (E : Fmt.OEnv) (k : Nat) (rl : String → Int → Option String) (fn : StrArg) (ln : Int)
    (t c n : O) (sl : Option String) (hn : nameO E c = .ok n) :
    showWarning E (some (.obj k)) rl fn ln t c sl =
      let (hdr, ok) := writes [writeVal E (.obj k) fn.str, writeStr E (.obj k) (lnTxt ln),
        writeObj E (.obj k) n, writeStr E (.obj k) ": ", writeObj E (.obj k) t, writeStr E (.obj k) "\n"]
      if !ok then ⟨false, hdr⟩ else
      match sl with
      | some sl => match writeObj E (.obj k) (.str sl) with
        | .ok s => ⟨false, hdr ++ s :: (writes [writeStr E (.obj k) "\n"]).1⟩
        | .error _ => ⟨false, hdr⟩
      | none => ⟨false, hdr ++ displaySourceLine E rl (.obj k) fn.data ln⟩ := by
  unfold showWarning
  rw [hn]
  rfl

theorem disp_br (E : Fmt.OEnv) (rl : String → Int → Option String) (f : O) (fn : String)
    (ln : Int) (hb : Bracketed fn) : displaySourceLine E rl f fn ln = [] := by
  unfold displaySourceLine
  unfold Bracketed at hb
  simp only [hb, and_self, ↓reduceIte]

theorem disp_none (E : Fmt.OEnv) (rl : String → Int → Option String) (f : O) (fn : String)
    (ln : Int) (hb : ¬ Bracketed fn) (hr : rl fn ln = none) : displaySourceLine E rl f fn ln = [] := by
  unfold displaySourceLine
  unfold Bracketed at hb
  simp only [hb, ↓reduceIte, hr]

theorem disp_line (E : Fmt.OEnv) (rl : String → Int → Option String) (f : O) (fn : String)
    (ln : Int) (l : String) (hb : ¬ Bracketed fn) (hr : rl fn ln = some l) :
    displaySourceLine E rl f fn ln =
      (writes [writeStr E f "  ", writeObj E f (.str (lstripC l)), writeStr E f "\n"]).1 := by
  unfold displaySourceLine
  unfold Bracketed at hb
  simp only [hb, ↓reduceIte, hr]
  rfl

theorem showWarningExact_proven : ShowWarningExact := by
  constructor
  · intro E st rl fn ln t c sl e hn
    simp [showWarning, hn]
  · intro E rl fn ln t c sl n hn
    simp [showWarning, hn]
  · intro E f rl fn ln t c sl n hn hf
    unfold showWarning
    rw [hn]
    obtain ⟨e, he⟩ := writeVal_nonobj f hf E fn.str
    simp only [he, writes]
    rfl
  · intro E k rl fn ln t c sl n e hn h0
    rw [sw_obj E k rl fn ln t c n sl hn]
    simp [writeVal_objk, h0, writes]
  · intro E k rl fn ln t c sl n fs e hn h0 h1
    rw [sw_obj E k rl fn ln t c n sl hn]
    simp [writeVal_objk, h0, h1, writes]
  · intro E k rl fn ln t c sl n fs e hn h0 h1 h2
    rw [sw_obj E k rl fn ln t c n sl hn]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, h0, h1, h2, writes]
  · intro E k rl fn ln t c sl n fs e hn h0 h1 h2 h3
    rw [sw_obj E k rl fn ln t c n sl hn]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, h0, h1, h2, h3, writes]
  · intro E k rl fn ln t c sl n fs s e hn h0 h1 h2 h3 h4
    rw [sw_obj E k rl fn ln t c n sl hn]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, h0, h1, h2, h3, h4, writes]
  · intro E k rl fn ln t c sl n fs s e hn h0 h1 h2 h3 h4 h5
    rw [sw_obj E k rl fn ln t c n sl hn]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, h0, h1, h2, h3, h4, h5, writes]
  · intro E k rl fn ln t c sl n fs s e hn h0 h1 h2 h3 h4 h5 h6
    rw [sw_obj E k rl fn ln t c n sl hn]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, h0, h1, h2, h3, h4, h5, h6, writes]
  · intro E k rl fn ln t c sl n fs s x e hn h0 h1 h2 h3 h4 h5 h6 h7
    rw [sw_obj E k rl fn ln t c n sl hn]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, h0, h1, h2, h3, h4, h5, h6, h7, writes]
  · intro E k rl fn ln t c sl n fs s x e hn h0 h1 h2 h3 h4 h5 h6 h7 h8
    rw [sw_obj E k rl fn ln t c n sl hn]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, h0, h1, h2, h3, h4, h5, h6, h7, h8, writes]
  · intro E k rl fn ln t c sl n fs s x e hn ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    rw [sw_obj E k rl fn ln t c n (some sl) hn]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, strO_s, h0, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, writes]
  · intro E k rl fn ln t c sl n fs s x hn ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    rw [sw_obj E k rl fn ln t c n (some sl) hn]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, strO_s, h0, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, writes]
  · intro E k rl fn ln t c n fs s x hn ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ hb
    rw [sw_obj E k rl fn ln t c n none hn, disp_br E rl _ fn.data ln hb]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, h0, h1, h2, h3, h4, h5, h6, h7, h8, writes]
  · intro E k rl fn ln t c n fs s x hn ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ hb hr
    rw [sw_obj E k rl fn ln t c n none hn, disp_none E rl _ fn.data ln hb hr]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, h0, h1, h2, h3, h4, h5, h6, h7, h8, writes]
  · intro E k rl fn ln t c n fs s x l e hn ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ hb hr h9
    rw [sw_obj E k rl fn ln t c n none hn, disp_line E rl _ fn.data ln l hb hr]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, strO_s, h0, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, writes]
  · intro E k rl fn ln t c n fs s x l e hn ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ hb hr h9 h10
    rw [sw_obj E k rl fn ln t c n none hn, disp_line E rl _ fn.data ln l hb hr]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, strO_s, h0, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, h10, writes]
  · intro E k rl fn ln t c n fs s x l hn ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ hb hr h9 h10
    rw [sw_obj E k rl fn ln t c n none hn, disp_line E rl _ fn.data ln l hb hr]
    simp [writeVal_objk, writeObj_objk, writeStr_objk, strO_s, h0, h1, h2, h3, h4, h5, h6, h7, h8,
      h9, h10, writes]


/-! ## Wrong functions the statement rejects -/

/-- The witness world: object 20's `str` raises, 30 is `UserWarning`, 31's `__name__` raises,
33's `__name__` is object 20; file 40 refuses the text `"fail"`. -/
def xE : Fmt.OEnv where
  fmt _ := .ok "?"
  str k := match k with
    | 20 => .error (.valueError "t20") | _ => .ok "?"
  repr _ := .ok "?"
  truth _ := .ok true
  name k := match k with
    | 30 => .ok (.str "UserWarning") | 31 => .error (.named "RuntimeError" "cn")
    | 33 => .ok (.obj 20) | _ => .ok (.str "?")
  strip _ := .ok .none
  write _ t := if t = "fail" then .error (.named "OSError" "w") else .ok ()

/-- (1) Carries on after `str(text)` or `str(name)` raises, writing `''` in its place. -/
def laxE (E : Fmt.OEnv) : Fmt.OEnv :=
  { E with str := fun j => match E.str j with | .ok s => .ok s | .error _ => .ok "" }

def wrongStrGoesOn : SW := fun E st rl fn ln t c sl => showWarning (laxE E) st rl fn ln t c sl

/-- (2) Writes a header when `category.__name__` raises (with the name `'Warning'`). -/
def wrongNameWrites : SW := fun E st rl fn ln t c sl =>
  match nameO E c with
  | .error _ => showWarning { E with name := fun _ => .ok (.str "Warning") } st rl fn ln t (.obj 0) sl
  | .ok _ => showWarning E st rl fn ln t c sl

/-- (3) Writes something (the file name) when `sys.stderr` is deleted. -/
def wrongStderrMissing : SW := fun E st rl fn ln t c sl =>
  match st with
  | none => match nameO E c with
    | .ok _ => ⟨true, [fn.data]⟩
    | .error _ => ⟨false, []⟩
  | some f => showWarning E (some f) rl fn ln t c sl

/-- (4) Writes something (the file name) when `sys.stderr` is None. -/
def wrongStderrNone : SW := fun E st rl fn ln t c sl =>
  match st with
  | some .none => match nameO E c with
    | .ok _ => ⟨false, [fn.data]⟩
    | .error _ => ⟨false, []⟩
  | _ => showWarning E st rl fn ln t c sl

/-- (5) Treats a None `sys.stderr` as deleted (prints `lost sys.stderr`). -/
def wrongNoneLost : SW := fun E st rl fn ln t c sl =>
  match st with
  | some .none => showWarning E none rl fn ln t c sl
  | _ => showWarning E st rl fn ln t c sl

/-- (6) Ignores refused writes (records every text). -/
def wrongIgnoresFail : SW := fun E st rl fn ln t c sl =>
  showWarning { E with write := fun _ _ => .ok () } st rl fn ln t c sl

/-- (7) Writes the module_globals line as Python's `_formatwarnmsg_impl` does: indented by two
spaces and stripped (the fix of corelibs-warnings-c-show-warning-sourceline). -/
def wrongSrcIndented : SW := fun E st rl fn ln t c sl =>
  showWarning E st rl fn ln t c (sl.map fun s => "  " ++ stripS s)

/-- (8) Writes the file name's data, not `str(filename)` (as if `filename` were always an exact
str, the model before this one). -/
def wrongFnData : SW := fun E st rl fn ln t c sl =>
  showWarning E st rl (StrArg.exact fn.data) ln t c sl

/-- (9) When `str(filename)` raises, writes the file name's data instead and goes on. -/
def wrongFnRaiseGoesOn : SW := fun E st rl fn ln t c sl =>
  match fn.str with
  | .error _ => showWarning E st rl (StrArg.exact fn.data) ln t c sl
  | .ok _ => showWarning E st rl fn ln t c sl

/-- (10) `display_source_line` given `str(filename)` (the text written) in place of the object's
data. -/
def wrongDispByStr : SW := fun E st rl fn ln t c sl =>
  showWarning E st rl ⟨(match fn.str with | .ok s => s | .error _ => fn.data), fn.str⟩ ln t c sl

def m0 : StrArg := StrArg.exact "m.py"

/-- A str subclass `'m.py'` whose `__str__` returns `'OTHER'`. -/
def mOther : StrArg := ⟨"m.py", .ok "OTHER"⟩

/-- A str subclass `'m.py'` whose `__str__` raises `ValueError`. -/
def mRaise : StrArg := ⟨"m.py", .error (.valueError "fs")⟩

/-- A str subclass `'<x>'` whose `__str__` returns `'m.py'`. -/
def bOther : StrArg := ⟨"<x>", .ok "m.py"⟩

theorem hdr40 : HdrOk xE 40 m0 2 (.str "UserWarning") (.str "hi") "m.py" "UserWarning" "hi" := by
  unfold HdrOk; decide +kernel

def rl0 : String → Int → Option String := fun _ _ => none

def rlx : String → Int → Option String := fun _ _ => some "x"

theorem wrongStrGoesOn_rejected : ¬ ExactSpec wrongStrGoesOn := fun h => by
  have e := h.textStrRaises xE 40 rl0 m0 2 (.obj 20) (.obj 30) none
    (.str "UserWarning") "m.py" "UserWarning" (.valueError "t20") (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert e
  decide +kernel

theorem wrongStrGoesOn_rejected_name : ¬ ExactSpec wrongStrGoesOn := fun h => by
  have e := h.nameStrRaises xE 40 rl0 m0 2 (.str "hi") (.obj 33) none
    (.obj 20) "m.py" (.valueError "t20") (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  revert e
  decide +kernel

theorem wrongNameWrites_rejected : ¬ ExactSpec wrongNameWrites := fun h => by
  have e := h.nameRaises xE (some (.obj 40)) rl0 m0 2 (.str "hi") (.obj 31) none
    (.named "RuntimeError" "cn") (by decide +kernel)
  revert e
  decide +kernel

theorem wrongStderrMissing_rejected : ¬ ExactSpec wrongStderrMissing := fun h => by
  have e := h.stderrMissing xE rl0 m0 2 (.str "hi") (.obj 30) none
    (.str "UserWarning") (by decide +kernel)
  revert e
  decide +kernel

theorem wrongStderrNone_rejected : ¬ ExactSpec wrongStderrNone := fun h => by
  have e := h.stderrNoWrite xE .none rl0 m0 2 (.str "hi") (.obj 30) none
    (.str "UserWarning") (by decide +kernel) (fun _ h => nomatch h)
  revert e
  decide +kernel

theorem wrongNoneLost_rejected : ¬ ExactSpec wrongNoneLost := fun h => by
  have e := h.stderrNoWrite xE .none rl0 m0 2 (.str "hi") (.obj 30) none
    (.str "UserWarning") (by decide +kernel) (fun _ h => nomatch h)
  revert e
  decide +kernel

theorem wrongIgnoresFail_rejected : ¬ ExactSpec wrongIgnoresFail := fun h => by
  have e := h.failText xE 40 rl0 m0 2 (.str "fail") (.obj 30) none
    (.str "UserWarning") "m.py" "UserWarning" "fail" (.named "OSError" "w") (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  revert e
  decide +kernel

theorem wrongSrcIndented_rejected : ¬ ExactSpec wrongSrcIndented := fun h => by
  have e := h.srcOk xE 40 rl0 m0 2 (.str "hi") (.obj 30) "    x = 1"
    (.str "UserWarning") "m.py" "UserWarning" "hi" (by decide +kernel) hdr40 (by decide +kernel)
  revert e
  decide +kernel

/-- `'m.py'` with `__str__` giving `'OTHER'`: the header starts with `'OTHER'`, not `'m.py'`. -/
theorem wrongFnData_rejected : ¬ ExactSpec wrongFnData := fun h => by
  have e := h.dispNoLine xE 40 rl0 mOther 2 (.str "hi") (.obj 30) (.str "UserWarning") "OTHER"
    "UserWarning" "hi" (by decide +kernel) (by unfold HdrOk; decide +kernel)
    (by unfold Bracketed; decide +kernel) (by decide +kernel)
  revert e
  decide +kernel

/-- `__str__` raising: nothing is written, not the data and the rest of the header. -/
theorem wrongFnRaiseGoesOn_rejected : ¬ ExactSpec wrongFnRaiseGoesOn := fun h => by
  have e := h.filenameStrRaises xE 40 rl0 mRaise 2 (.str "hi") (.obj 30) none (.str "UserWarning")
    (.valueError "fs") (by decide +kernel) (by decide +kernel)
  revert e
  decide +kernel

/-- `wrongFnData` also fails there. -/
theorem wrongFnData_rejected_raise : ¬ ExactSpec wrongFnData := fun h => by
  have e := h.filenameStrRaises xE 40 rl0 mRaise 2 (.str "hi") (.obj 30) none (.str "UserWarning")
    (.valueError "fs") (by decide +kernel) (by decide +kernel)
  revert e
  decide +kernel

/-- Data `'<x>'` with `__str__` giving `'m.py'`: no source line is read (the bracket test reads
the data), though a reader has line `'x'` for every name. -/
theorem wrongDispByStr_rejected : ¬ ExactSpec wrongDispByStr := fun h => by
  have e := h.dispBracket xE 40 rlx bOther 2 (.str "hi") (.obj 30) (.str "UserWarning") "m.py"
    "UserWarning" "hi" (by decide +kernel) (by unfold HdrOk; decide +kernel)
    (by unfold Bracketed; decide +kernel)
  revert e
  decide +kernel

end PyLean.CoreLibs.Warn.ShowC
