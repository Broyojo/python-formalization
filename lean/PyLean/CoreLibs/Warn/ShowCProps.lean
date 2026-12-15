import PyLean.CoreLibs.Warn.ShowC
import PyLean.CoreLibs.Warn.FmtProps

/-!
Properties of C `show_warning` (Python/_warnings.c:669-736): against its Python twin, what
`_showwarnmsg_impl` writes (`formatwarning`'s text, `Fmt.lean`), and its error handling.
-/

namespace PyLean.CoreLibs.Warn.ShowC

open PyLean PyLean.CoreLibs.Warn PyLean.CoreLibs.Warn.Fmt

/-! ## The twin claim -/

/-- The line `display_source_line` would read: none for a `<...>` name, else `readLine`. -/
def srcRead (readLine : String → Int → Option String) (filename : String) (lineno : Int) :
    Option String :=
  if filename.front = '<' ∧ filename.back = '>' then none else readLine filename lineno

/-- `linecache.getline(filename, lineno)` reading the same line: with its `'\n'`, or `''`. -/
def lcLine (readLine : String → Int → Option String) (filename : String) (lineno : Int) : O :=
  match srcRead readLine filename lineno with
  | some l => .str (l ++ "\n")
  | none => .str ""

/-- `call_show_warning` hands Python's `WarningMessage` `sourceline ? sourceline : Py_None` as its
line (:772-776). -/
def lineArg : Option String → O
  | some sl => .str sl
  | none => .none

/-- The two printers see the same world: `format(o, '')` is `str(o)` (`object.__format__`, the
documented convention for an empty format spec), the file's `write` returns, `linecache` imports
and reads the line `display_source_line` reads. -/
def SameWorld (F : Fmt.FEnv) (k : Nat) (readLine : String → Int → Option String) (filename : String)
    (lineno : Int) : Prop :=
  (∀ j, F.E.fmt j = F.E.str j) ∧ (∀ t, F.E.write k t = .ok ()) ∧ F.lcImport = .ok () ∧
  F.getline (.str filename) (.int lineno) = .ok (lcLine readLine filename lineno)

/-- C's fallback printer writes what Python's `_showwarnmsg_impl` writes, the text of
`formatwarning(message, category, filename, lineno, line)`, `line` being the source line C got
from `module_globals` (:1337, passed on as `WarningMessage`'s line, :774): for every message,
category, file name, line number and source line, in the same world (`SameWorld`). Refuted. -/
def ShowWarningTwin : Prop :=
  ∀ (F : Fmt.FEnv) (k : Nat) (readLine : String → Int → Option String) (filename : String)
    (lineno : Int) (text category : O) (sourceline : Option String) (s : String),
    HierOk F.H → SameWorld F k readLine filename lineno →
    formatwarning F text category (.str filename) (.int lineno) (lineArg sourceline) = .ok s →
    String.join (showWarning F.E (some (.obj k)) readLine filename lineno text category sourceline).written = s

/-- The counterexample's world: `UserWarning` is object 0, every write returns, no file. -/
def wE : Fmt.OEnv where
  fmt _ := .ok "?"
  str _ := .ok "?"
  repr _ := .ok "?"
  truth _ := .ok true
  name _ := .ok (.str "UserWarning")
  strip _ := .ok .none
  write _ _ := .ok ()

def wF : Fmt.FEnv where
  E := wE
  H := builtinHier
  lcImport := .ok ()
  getline _ _ := .ok (.str "")
  tmImport := .ok ()
  isTracing := .ok false
  getTb _ := .ok none

/-- `warn_explicit('hello', UserWarning, 'm.py', 2, module_globals=...)` whose loader gives
`'    x = 1'` as line 2: Python writes `'  x = 1'` (stripped, two spaces), C writes the line as the
loader gave it, with its four spaces (measured on 3.15.2, bug
corelibs-warnings-c-show-warning-sourceline). -/
theorem showWarningTwin_refuted : ¬ ShowWarningTwin := fun h => by
  have e := h wF 0 (fun _ _ => none) "m.py" 2 (.str "hello") (.obj 0) (some "    x = 1")
    "m.py:2: UserWarning: hello\n  x = 1\n" builtinHier_ok
    ⟨fun _ => rfl, fun _ => rfl, rfl, by decide +kernel⟩ (by decide +kernel)
  revert e
  decide +kernel

/-- The C output in that counterexample, exactly. -/
theorem showWarningTwin_witness :
    showWarning wE (some (.obj 0)) (fun _ _ => none) "m.py" 2 (.str "hello") (.obj 0) (some "    x = 1") =
      ⟨false, ["m.py", ":2: ", "UserWarning", ": ", "hello", "\n", "    x = 1", "\n"]⟩ := by
  decide +kernel

/-- A blank source line: Python shows nothing (`''` is false), C writes an empty line. -/
theorem showWarningTwin_refuted_blank : ¬ ShowWarningTwin := fun h => by
  have e := h wF 0 (fun _ _ => none) "m.py" 2 (.str "hello") (.obj 0) (some "")
    "m.py:2: UserWarning: hello\n" builtinHier_ok
    ⟨fun _ => rfl, fun _ => rfl, rfl, by decide +kernel⟩ (by decide +kernel)
  revert e
  decide +kernel

/-- Narrowed: no source line from `module_globals` (C reads the file itself), and the line read
has no surrounding whitespace beyond the leading spaces, tabs and form feeds both strip (Python's
`strip()` also removes trailing whitespace and other leading whitespace, C's loop only those
three). Then the C fallback writes exactly `formatwarning`'s text, and does not report a lost
`sys.stderr`. -/
def ShowWarningTwinNarrow : Prop :=
  ∀ (F : Fmt.FEnv) (k : Nat) (readLine : String → Int → Option String) (filename : String)
    (lineno : Int) (text category : O) (s : String),
    HierOk F.H → SameWorld F k readLine filename lineno →
    (∀ l, srcRead readLine filename lineno = some l → pyStrip l.toList = l.toList.dropWhile cIndent) →
    formatwarning F text category (.str filename) (.int lineno) .none = .ok s →
    String.join (showWarning F.E (some (.obj k)) readLine filename lineno text category none).written = s ∧
    (showWarning F.E (some (.obj k)) readLine filename lineno text category none).lost = false

/-- Without the whitespace condition: refuted, a line `'x = 1 '` read from the file keeps its
trailing space in C's output and loses it in Python's. -/
def ShowWarningTwinAnyLine : Prop :=
  ∀ (F : Fmt.FEnv) (k : Nat) (readLine : String → Int → Option String) (filename : String)
    (lineno : Int) (text category : O) (s : String),
    HierOk F.H → SameWorld F k readLine filename lineno →
    formatwarning F text category (.str filename) (.int lineno) .none = .ok s →
    String.join (showWarning F.E (some (.obj k)) readLine filename lineno text category none).written = s

def wF2 : Fmt.FEnv := { wF with getline := fun _ _ => .ok (.str "x = 1 \n") }

theorem showWarningTwinAnyLine_refuted : ¬ ShowWarningTwinAnyLine := fun h => by
  have e := h wF2 0 (fun _ _ => some "x = 1 ") "m.py" 2 (.str "hello") (.obj 0)
    "m.py:2: UserWarning: hello\n  x = 1\n" builtinHier_ok
    ⟨fun _ => rfl, fun _ => rfl, rfl, by decide +kernel⟩ (by decide +kernel)
  revert e
  decide +kernel

theorem fmtO_eq_strO (E : Fmt.OEnv) (h : ∀ j, E.fmt j = E.str j) (o : O) : fmtO E o = strO E o := by
  cases o <;> simp [fmtO, strO, h]

theorem dropWhile_snoc (p : Char → Bool) (c : Char) (hc : p c = true) (xs : List Char) :
    (xs ++ [c]).dropWhile p = if xs.dropWhile p = [] then [] else xs.dropWhile p ++ [c] := by
  induction xs with
  | nil => simp [List.dropWhile, hc]
  | cons x xs ih =>
    by_cases hx : p x
    · simp [List.dropWhile, hx, ih]
    · simp [List.dropWhile, hx]

theorem pyStrip_snoc_nl (xs : List Char) : pyStrip (xs ++ ['\n']) = pyStrip xs := by
  unfold pyStrip
  rw [dropWhile_snoc pySpace '\n' (by decide) xs]
  by_cases h : xs.dropWhile pySpace = []
  · simp [h]
  · simp [h, List.dropWhile, show pySpace '\n' = true by decide]

theorem strO_str (E : Fmt.OEnv) (s : String) : strO E (.str s) = .ok s := rfl

theorem strO_int (E : Fmt.OEnv) (i : Int) : strO E (.int i) = intStr i := rfl

theorem writeObj_obj (E : Fmt.OEnv) (k : Nat) (hw : ∀ t, E.write k t = .ok ()) (v : O) :
    writeObj E (.obj k) v = strO E v := by
  unfold writeObj
  cases h : strO E v <;> simp [writeAttr, writeO, hw, bind, Except.bind, pure, Except.pure]

/-- The header writes, :689-700. -/
def hdrW (E : Fmt.OEnv) (f : O) (filename : String) (lineno : Int) (name text : O) : List (Py String) :=
  [writeObj E f (.str filename), writeStr E f (":" ++ toString lineno ++ ": "), writeObj E f name,
    writeStr E f ": ", writeObj E f text, writeStr E f "\n"]

theorem showWarning_some (E : Fmt.OEnv) (f : O) (readLine : String → Int → Option String)
    (filename : String) (lineno : Int) (text category n : O) (sl : Option String)
    (hn : nameO E category = .ok n) :
    showWarning E (some f) readLine filename lineno text category sl =
      if !(writes (hdrW E f filename lineno n text)).2 then ⟨false, (writes (hdrW E f filename lineno n text)).1⟩
      else match sl with
        | some sl => match writeObj E f (.str sl) with
          | .ok s => ⟨false, (writes (hdrW E f filename lineno n text)).1 ++ s :: (writes [writeStr E f "\n"]).1⟩
          | .error _ => ⟨false, (writes (hdrW E f filename lineno n text)).1⟩
        | none => ⟨false, (writes (hdrW E f filename lineno n text)).1 ++ displaySourceLine E readLine f filename lineno⟩ := by
  unfold showWarning
  rw [hn]
  rfl

theorem display_obj (E : Fmt.OEnv) (k : Nat) (hw : ∀ t, E.write k t = .ok ())
    (readLine : String → Int → Option String) (filename : String) (lineno : Int) :
    displaySourceLine E readLine (.obj k) filename lineno =
      match srcRead readLine filename lineno with
      | none => []
      | some l => ["  ", String.ofList (l.toList.dropWhile cIndent), "\n"] := by
  unfold displaySourceLine srcRead
  split
  · simp
  · cases readLine filename lineno <;> simp [writeStr, writeObj_obj E k hw, strO_str, writes]

theorem showWarningTwinNarrow_proven : ShowWarningTwinNarrow := by
  intro F k readLine filename lineno text category s hH ⟨hfs, hw, hli, hgl⟩ hstrip hs
  rw [(formatwarning_proven F text category _ _ _ hH).1] at hs
  have hfo := fmtO_eq_strO F.E hfs
  obtain ⟨_, _, h1⟩ := bind_ok_inv hs
  obtain ⟨n, hn, h2⟩ := bind_ok_inv h1
  obtain ⟨parts, hp, h3⟩ := bind_ok_inv h2
  obtain ⟨t, ht, h4⟩ := map_ok_inv h3
  rw [hfo, hfo, hfo, hfo] at hp
  cases hl : intStr lineno with
  | error e => simp [strO_str, strO_int, hl, List.mapM_cons, bind, Except.bind] at hp
  | ok ls =>
  have hls : ls = toString lineno := by
    unfold intStr at hl; split at hl <;> simp_all
  subst hls
  cases hnm : strO F.E n with
  | error e => simp [strO_str, strO_int, hl, hnm, List.mapM_cons, bind, Except.bind] at hp
  | ok nm =>
  cases htx : strO F.E text with
  | error e => simp [strO_str, strO_int, hl, hnm, htx, List.mapM_cons, bind, Except.bind] at hp
  | ok tx =>
  simp [strO_str, strO_int, hl, hnm, htx, List.mapM_cons, bind, Except.bind, pure, Except.pure] at hp
  subst hp
  rw [showWarning_some F.E (.obj k) readLine filename lineno text category n none hn]
  simp only [hdrW, writeStr, writeObj_obj F.E k hw, strO_str, hnm, htx, writes, Bool.not_true,
    ite_false, Bool.false_eq_true]
  rw [display_obj F.E k hw]
  have hsrc : srcLine F ⟨text, category, .str filename, .int lineno, .none, .none, .none, .none, .none⟩ =
      .ok (lcLine readLine filename lineno) := by
    simp [srcLine, hli, hgl]
  rw [hsrc] at ht
  subst h4
  refine ⟨?_, by simp⟩
  unfold lcLine at ht
  cases hr : srcRead readLine filename lineno with
  | none =>
    have h0 : (!("" : String).isEmpty) = false := by decide
    simp [hr, lineTxt, truthO, h0, Except.bind] at ht
    subst ht
    simp [String.join, String.append_assoc]
  | some l =>
    have hst := hstrip l hr
    have hne : (l ++ "\n").isEmpty = false := by simp
    have hs' : stripS (l ++ "\n") = String.ofList (l.toList.dropWhile cIndent) := by
      simp [stripS, String.toList_append, pyStrip_snoc_nl, hst]
    simp [hr, lineTxt, truthO, hne, stripO, hs', strO_str, Except.bind, Except.map] at ht
    subst ht
    simp [String.join, String.append_assoc]
    simp only [← String.append_assoc, show ("\n" : String) ++ "  " = "\n  " by decide]

/-! ## Error handling -/

/-- The same environment with every `write` returning. -/
def okE (E : Fmt.OEnv) : Fmt.OEnv := { E with write := fun _ _ => .ok () }

/-- `show_warning` never raises (its type: every error is cleared, :735) and stops at the first
write that fails: what it wrote is always a prefix of what it writes when every `write` returns.
It prints `lost sys.stderr` exactly when `category.__name__` was read and `sys.stderr` is deleted
(not when it is `None`, whose missing `write` ends it silently). With a source line from
`module_globals` and every write returning, it writes the header and then that line exactly as the
loader gave it, indentation and all, and a newline. -/
def ShowWarningStops : Prop :=
  ∀ (E : Fmt.OEnv) (stderr : Option O) (readLine : String → Int → Option String) (filename : String)
    (lineno : Int) (text category : O) (sourceline : Option String),
    (showWarning E stderr readLine filename lineno text category sourceline).written <+:
      (showWarning (okE E) stderr readLine filename lineno text category sourceline).written ∧
    ((showWarning E stderr readLine filename lineno text category sourceline).lost = true ↔
      ((∃ n, nameO E category = .ok n) ∧ stderr = none)) ∧
    (∀ k sl n nm tx, (∀ t, E.write k t = .ok ()) → nameO E category = .ok n → strO E n = .ok nm →
      strO E text = .ok tx →
      (showWarning E (some (.obj k)) readLine filename lineno text category (some sl)).written =
        [filename, ":" ++ toString lineno ++ ": ", nm, ": ", tx, "\n", sl, "\n"])

/-- One write against the same write with `write` returning: the same, or an error. -/
def Weaker (a b : Py String) : Prop := a = b ∨ ∃ e, a = .error e

def WeakerL : List (Py String) → List (Py String) → Prop
  | [], [] => True
  | a :: as, b :: bs => Weaker a b ∧ WeakerL as bs
  | _, _ => False

theorem strO_okE (E : Fmt.OEnv) (v : O) : strO (okE E) v = strO E v := by cases v <;> rfl

theorem nameO_okE (E : Fmt.OEnv) (v : O) : nameO (okE E) v = nameO E v := by cases v <;> rfl

theorem writeObj_weaker (E : Fmt.OEnv) (f v : O) : Weaker (writeObj E f v) (writeObj (okE E) f v) := by
  unfold Weaker writeObj
  cases f with
  | obj k =>
    simp only [writeAttr, strO_okE]
    cases h : strO E v with
    | error e => left; simp [bind, Except.bind]
    | ok s =>
      cases hw : E.write k s with
      | ok u => left; simp [bind, Except.bind, writeO, hw, okE]
      | error e => right; exact ⟨e, by simp [bind, Except.bind, writeO, hw]⟩
  | _ => left; simp [writeAttr, bind, Except.bind]

theorem writes_prefix : ∀ (ws ws' : List (Py String)), WeakerL ws ws' →
    (writes ws).1 <+: (writes ws').1 ∧ ((writes ws).2 = true → writes ws = writes ws')
  | [], [], _ => ⟨List.prefix_refl _, fun _ => rfl⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | w :: ws, w' :: ws', ⟨hw, hr⟩ => by
    have ih := writes_prefix ws ws' hr
    rcases hw with rfl | ⟨e, rfl⟩
    · cases w with
      | error e => simp [writes]
      | ok s =>
        refine ⟨?_, fun h => ?_⟩
        · simpa [writes] using ih.1
        · simp only [writes] at h ⊢
          rw [ih.2 h]
    · exact ⟨by simp [writes], fun h => by simp [writes] at h⟩

theorem hdr_weaker (E : Fmt.OEnv) (f : O) (filename : String) (lineno : Int) (n text : O) :
    WeakerL (hdrW E f filename lineno n text) (hdrW (okE E) f filename lineno n text) := by
  simp only [hdrW, writeStr, WeakerL, writeObj_weaker, and_self]

/-- Every outcome after the header starts with the header. -/
theorem out_from_hdr (E : Fmt.OEnv) (f : O) (readLine : String → Int → Option String)
    (filename : String) (lineno : Int) (text category n : O) (sl : Option String)
    (hn : nameO E category = .ok n) :
    (writes (hdrW E f filename lineno n text)).1 <+:
      (showWarning E (some f) readLine filename lineno text category sl).written := by
  rw [showWarning_some E f readLine filename lineno text category n sl hn]
  split
  · exact List.prefix_refl _
  · cases sl with
    | some sl =>
      simp only
      split
      · exact List.prefix_append _ _
      · exact List.prefix_refl _
    | none => exact List.prefix_append _ _

theorem showWarningStops_proven : ShowWarningStops := by
  intro E stderr readLine filename lineno text category sourceline
  refine ⟨?_, ?_, ?_⟩
  · cases hn : nameO E category with
    | error e =>
      have hn' : nameO (okE E) category = .error e := by rw [nameO_okE]; exact hn
      simp [showWarning, hn, hn']
    | ok n =>
    have hn' : nameO (okE E) category = .ok n := by rw [nameO_okE]; exact hn
    cases stderr with
    | none => simp [showWarning, hn, hn']
    | some f =>
    have hh := writes_prefix _ _ (hdr_weaker E f filename lineno n text)
    cases hok : (writes (hdrW E f filename lineno n text)).2 with
    | false =>
      rw [showWarning_some E f readLine filename lineno text category n sourceline hn]
      simp only [hok, Bool.not_false, ite_true]
      exact hh.1.trans (out_from_hdr (okE E) f readLine filename lineno text category n sourceline hn')
    | true =>
      have heq := hh.2 hok
      rw [showWarning_some E f readLine filename lineno text category n sourceline hn,
        showWarning_some (okE E) f readLine filename lineno text category n sourceline hn', ← heq]
      simp only [hok, Bool.not_true, ite_false, Bool.false_eq_true]
      cases sourceline with
      | some sl =>
        simp only
        rcases writeObj_weaker E f (.str sl) with h1 | ⟨e, h1⟩
        · rw [h1]
          cases writeObj (okE E) f (.str sl) with
          | error e => exact List.prefix_refl _
          | ok s =>
            simp only
            have h2 := writes_prefix [writeStr E f "\n"] [writeStr (okE E) f "\n"]
              (by simp only [WeakerL, writeStr, writeObj_weaker, and_self])
            rw [List.prefix_append_right_inj]
            exact List.cons_prefix_cons.mpr ⟨rfl, h2.1⟩
        · rw [h1]
          cases writeObj (okE E) f (.str sl) with
          | error e => exact List.prefix_refl _
          | ok s => exact List.prefix_append _ _
      | none =>
        simp only
        rw [List.prefix_append_right_inj]
        unfold displaySourceLine
        split
        · exact List.prefix_refl _
        · cases readLine filename lineno with
          | none => exact List.prefix_refl _
          | some l =>
            simp only
            exact (writes_prefix _ _ (by simp only [WeakerL, writeStr, writeObj_weaker, and_self])).1
  · cases hn : nameO E category with
    | error e => simp [showWarning, hn]
    | ok n =>
      cases stderr with
      | none => simp [showWarning, hn]
      | some f =>
        rw [showWarning_some E f readLine filename lineno text category n sourceline hn]
        simp only [reduceCtorEq, and_false, iff_false]
        split
        · simp
        · cases sourceline with
          | some sl => simp only; split <;> simp
          | none => simp
  · intro k sl n nm tx hw hn hnm htx
    rw [showWarning_some E (.obj k) readLine filename lineno text category n (some sl) hn]
    simp [hdrW, writeStr, writeObj_obj E k hw, strO_str, htx, hnm, writes]

end PyLean.CoreLibs.Warn.ShowC
