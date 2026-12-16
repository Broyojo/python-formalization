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

/-- The same `filename` object as the two printers see it: an exact str is `O.str` to Python and
`StrArg.exact` to C; a str subclass is another object `O.obj j` to Python, whose `str()` is the
`__str__` C's first write calls (`StrArg.str`). -/
def FnView (E : Fmt.OEnv) (fn : StrArg) (pf : O) : Prop :=
  (pf = .str fn.data ∧ fn.str = .ok fn.data) ∨ (∃ j, pf = .obj j ∧ E.str j = fn.str)

/-- The two printers see the same world: `format(o, '')` is `str(o)` (`object.__format__`, the
documented convention for an empty format spec; for a str subclass `str.__format__` with an empty
spec is `str(o)` too, Objects/unicode_formatter.c:1801-1807 and :1778-1789), the file's `write`
returns, `linecache` imports and reads, for the object Python has, the line `display_source_line`
reads for the file name's data. -/
def SameWorld (F : Fmt.FEnv) (k : Nat) (readLine : String → Int → Option String) (fn : StrArg)
    (pf : O) (lineno : Int) : Prop :=
  (∀ j, F.E.fmt j = F.E.str j) ∧ (∀ t, F.E.write k t = .ok ()) ∧ F.lcImport = .ok () ∧
  F.getline pf (.int lineno) = .ok (lcLine readLine fn.data lineno)

/-- C's fallback printer writes what Python's `_showwarnmsg_impl` writes, the text of
`formatwarning(message, category, filename, lineno, line)`, `line` being the source line C got
from `module_globals` (:1337, passed on as `WarningMessage`'s line, :774): for every message,
category, file name (a str or a str subclass, `FnView`), line number and source line, in the same
world (`SameWorld`). Refuted. -/
def ShowWarningTwin : Prop :=
  ∀ (F : Fmt.FEnv) (k : Nat) (readLine : String → Int → Option String) (fn : StrArg) (pf : O)
    (lineno : Int) (text category : O) (sourceline : Option String) (s : String),
    HierOk F.H → FnView F.E fn pf → SameWorld F k readLine fn pf lineno →
    formatwarning F text category pf (.int lineno) (lineArg sourceline) = .ok s →
    String.join (showWarning F.E (some (.obj k)) readLine fn lineno text category sourceline).written = s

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
  have e := h wF 0 (fun _ _ => none) (StrArg.exact "m.py") (.str "m.py") 2 (.str "hello") (.obj 0) (some "    x = 1")
    "m.py:2: UserWarning: hello\n  x = 1\n" builtinHier_ok (Or.inl ⟨rfl, rfl⟩)
    ⟨fun _ => rfl, fun _ => rfl, rfl, by decide +kernel⟩ (by decide +kernel)
  revert e
  decide +kernel

/-- The C output in that counterexample, exactly. -/
theorem showWarningTwin_witness :
    showWarning wE (some (.obj 0)) (fun _ _ => none) (StrArg.exact "m.py") 2 (.str "hello") (.obj 0) (some "    x = 1") =
      ⟨false, ["m.py", ":2: ", "UserWarning", ": ", "hello", "\n", "    x = 1", "\n"]⟩ := by
  decide +kernel

/-- A blank source line: Python shows nothing (`''` is false), C writes an empty line. -/
theorem showWarningTwin_refuted_blank : ¬ ShowWarningTwin := fun h => by
  have e := h wF 0 (fun _ _ => none) (StrArg.exact "m.py") (.str "m.py") 2 (.str "hello") (.obj 0) (some "")
    "m.py:2: UserWarning: hello\n" builtinHier_ok (Or.inl ⟨rfl, rfl⟩)
    ⟨fun _ => rfl, fun _ => rfl, rfl, by decide +kernel⟩ (by decide +kernel)
  revert e
  decide +kernel

/-- Narrowed: no source line from `module_globals` (C reads the file itself), and the line read
has no surrounding whitespace beyond the leading spaces, tabs and form feeds both strip (Python's
`strip()` also removes trailing whitespace and other leading whitespace, C's loop only those
three). Then the C fallback writes exactly `formatwarning`'s text, and does not report a lost
`sys.stderr`. -/
def ShowWarningTwinNarrow : Prop :=
  ∀ (F : Fmt.FEnv) (k : Nat) (readLine : String → Int → Option String) (fn : StrArg) (pf : O)
    (lineno : Int) (text category : O) (s : String),
    HierOk F.H → FnView F.E fn pf → SameWorld F k readLine fn pf lineno →
    (∀ l, srcRead readLine fn.data lineno = some l → pyStrip l.toList = l.toList.dropWhile cIndent) →
    formatwarning F text category pf (.int lineno) .none = .ok s →
    String.join (showWarning F.E (some (.obj k)) readLine fn lineno text category none).written = s ∧
    (showWarning F.E (some (.obj k)) readLine fn lineno text category none).lost = false

/-- Without the whitespace condition: refuted, a line `'x = 1 '` read from the file keeps its
trailing space in C's output and loses it in Python's. -/
def ShowWarningTwinAnyLine : Prop :=
  ∀ (F : Fmt.FEnv) (k : Nat) (readLine : String → Int → Option String) (fn : StrArg) (pf : O)
    (lineno : Int) (text category : O) (s : String),
    HierOk F.H → FnView F.E fn pf → SameWorld F k readLine fn pf lineno →
    formatwarning F text category pf (.int lineno) .none = .ok s →
    String.join (showWarning F.E (some (.obj k)) readLine fn lineno text category none).written = s

def wF2 : Fmt.FEnv := { wF with getline := fun _ _ => .ok (.str "x = 1 \n") }

theorem showWarningTwinAnyLine_refuted : ¬ ShowWarningTwinAnyLine := fun h => by
  have e := h wF2 0 (fun _ _ => some "x = 1 ") (StrArg.exact "m.py") (.str "m.py") 2 (.str "hello") (.obj 0)
    "m.py:2: UserWarning: hello\n  x = 1\n" builtinHier_ok (Or.inl ⟨rfl, rfl⟩)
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

theorem writeVal_obj (E : Fmt.OEnv) (k : Nat) (hw : ∀ t, E.write k t = .ok ()) (sv : Py String) :
    writeVal E (.obj k) sv = sv := by
  unfold writeVal
  cases sv <;> simp [writeAttr, writeO, hw, bind, Except.bind, pure, Except.pure]

/-- `str()` of the file name is the same on both sides. -/
theorem fnView_str (E : Fmt.OEnv) (fn : StrArg) (pf : O) (h : FnView E fn pf) :
    strO E pf = fn.str := by
  rcases h with ⟨rfl, h⟩ | ⟨j, rfl, h⟩
  · exact h.symm
  · exact h

/-- The header writes, :689-700. -/
def hdrW (E : Fmt.OEnv) (f : O) (filename : StrArg) (lineno : Int) (name text : O) : List (Py String) :=
  [writeVal E f filename.str, writeStr E f (":" ++ toString lineno ++ ": "), writeObj E f name,
    writeStr E f ": ", writeObj E f text, writeStr E f "\n"]

theorem showWarning_some (E : Fmt.OEnv) (f : O) (readLine : String → Int → Option String)
    (filename : StrArg) (lineno : Int) (text category n : O) (sl : Option String)
    (hn : nameO E category = .ok n) :
    showWarning E (some f) readLine filename lineno text category sl =
      if !(writes (hdrW E f filename lineno n text)).2 then ⟨false, (writes (hdrW E f filename lineno n text)).1⟩
      else match sl with
        | some sl => match writeObj E f (.str sl) with
          | .ok s => ⟨false, (writes (hdrW E f filename lineno n text)).1 ++ s :: (writes [writeStr E f "\n"]).1⟩
          | .error _ => ⟨false, (writes (hdrW E f filename lineno n text)).1⟩
        | none => ⟨false, (writes (hdrW E f filename lineno n text)).1 ++
            displaySourceLine E readLine f filename.data lineno⟩ := by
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
  intro F k readLine fn pf lineno text category s hH hv ⟨hfs, hw, hli, hgl⟩ hstrip hs
  rw [(formatwarning_proven F text category _ _ _ hH).1] at hs
  have hfo := fmtO_eq_strO F.E hfs
  obtain ⟨_, _, h1⟩ := bind_ok_inv hs
  obtain ⟨n, hn, h2⟩ := bind_ok_inv h1
  obtain ⟨parts, hp, h3⟩ := bind_ok_inv h2
  obtain ⟨t, ht, h4⟩ := map_ok_inv h3
  rw [hfo, hfo, hfo, hfo, fnView_str F.E fn pf hv] at hp
  cases hf : fn.str with
  | error e => simp [hf, List.mapM_cons, bind, Except.bind] at hp
  | ok fs =>
  cases hl : intStr lineno with
  | error e => simp [hf, strO_int, hl, List.mapM_cons, bind, Except.bind] at hp
  | ok ls =>
  have hls : ls = toString lineno := by
    unfold intStr at hl; split at hl <;> simp_all
  subst hls
  cases hnm : strO F.E n with
  | error e => simp [hf, strO_int, hl, hnm, List.mapM_cons, bind, Except.bind] at hp
  | ok nm =>
  cases htx : strO F.E text with
  | error e => simp [hf, strO_int, hl, hnm, htx, List.mapM_cons, bind, Except.bind] at hp
  | ok tx =>
  simp [hf, strO_int, hl, hnm, htx, List.mapM_cons, bind, Except.bind, pure, Except.pure] at hp
  subst hp
  rw [showWarning_some F.E (.obj k) readLine fn lineno text category n none hn]
  simp only [hdrW, writeStr, writeObj_obj F.E k hw, writeVal_obj F.E k hw, hf, strO_str, hnm, htx,
    writes, Bool.not_true, ite_false, Bool.false_eq_true]
  rw [display_obj F.E k hw]
  have hsrc : srcLine F ⟨text, category, pf, .int lineno, .none, .none, .none, .none, .none⟩ =
      .ok (lcLine readLine fn.data lineno) := by
    simp [srcLine, hli, hgl]
  rw [hsrc] at ht
  subst h4
  refine ⟨?_, by simp⟩
  unfold lcLine at ht
  cases hr : srcRead readLine fn.data lineno with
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
def StopsCore : Prop :=
  ∀ (E : Fmt.OEnv) (stderr : Option O) (readLine : String → Int → Option String) (filename : StrArg)
    (lineno : Int) (text category : O) (sourceline : Option String),
    (showWarning E stderr readLine filename lineno text category sourceline).written <+:
      (showWarning (okE E) stderr readLine filename lineno text category sourceline).written ∧
    ((showWarning E stderr readLine filename lineno text category sourceline).lost = true ↔
      ((∃ n, nameO E category = .ok n) ∧ stderr = none)) ∧
    (∀ k sl n fs nm tx, (∀ t, E.write k t = .ok ()) → filename.str = .ok fs →
      nameO E category = .ok n → strO E n = .ok nm → strO E text = .ok tx →
      (showWarning E (some (.obj k)) readLine filename lineno text category (some sl)).written =
        [fs, ":" ++ toString lineno ++ ": ", nm, ": ", tx, "\n", sl, "\n"])

/-- One write against the same write with `write` returning: the same, or an error. -/
def Weaker (a b : Py String) : Prop := a = b ∨ ∃ e, a = .error e

def WeakerL : List (Py String) → List (Py String) → Prop
  | [], [] => True
  | a :: as, b :: bs => Weaker a b ∧ WeakerL as bs
  | _, _ => False

theorem strO_okE (E : Fmt.OEnv) (v : O) : strO (okE E) v = strO E v := by cases v <;> rfl

theorem nameO_okE (E : Fmt.OEnv) (v : O) : nameO (okE E) v = nameO E v := by cases v <;> rfl

theorem writeVal_weaker (E : Fmt.OEnv) (f : O) (sv : Py String) :
    Weaker (writeVal E f sv) (writeVal (okE E) f sv) := by
  unfold Weaker writeVal
  cases f with
  | obj k =>
    simp only [writeAttr]
    cases h : sv with
    | error e => left; simp [bind, Except.bind]
    | ok s =>
      cases hw : E.write k s with
      | ok u => left; simp [bind, Except.bind, writeO, hw, okE]
      | error e => right; exact ⟨e, by simp [bind, Except.bind, writeO, hw]⟩
  | _ => left; simp [writeAttr, bind, Except.bind]

theorem writeObj_weaker (E : Fmt.OEnv) (f v : O) : Weaker (writeObj E f v) (writeObj (okE E) f v) := by
  rw [writeObj_eq, writeObj_eq, strO_okE]
  exact writeVal_weaker E f (strO E v)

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

theorem hdr_weaker (E : Fmt.OEnv) (f : O) (filename : StrArg) (lineno : Int) (n text : O) :
    WeakerL (hdrW E f filename lineno n text) (hdrW (okE E) f filename lineno n text) := by
  simp only [hdrW, writeStr, WeakerL, writeVal_weaker, writeObj_weaker, and_self]

/-- Every outcome after the header starts with the header. -/
theorem out_from_hdr (E : Fmt.OEnv) (f : O) (readLine : String → Int → Option String)
    (filename : StrArg) (lineno : Int) (text category n : O) (sl : Option String)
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

theorem stopsCore_proven : StopsCore := by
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
        · cases readLine filename.data lineno with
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
  · intro k sl n fs nm tx hw hfs hn hnm htx
    rw [showWarning_some E (.obj k) readLine filename lineno text category n (some sl) hn]
    simp [hdrW, writeStr, writeObj_obj E k hw, writeVal_obj E k hw, hfs, strO_str, htx, hnm, writes]

/-- Whether `f.write(t)` returns, for the file object `k`. -/
def pk (E : Fmt.OEnv) (k : Nat) (t : String) : Bool :=
  match E.write k t with
  | .ok _ => true
  | .error _ => false

/-- Which writes happen when some fail: exactly those of the run where every `write` returns, up
to the first whose text the file refuses (a write that raises ends the output, :689-700 and
traceback.c:616-627, and a failed source-line write also stops the newline after it, :724-726). -/
def PartialWrites : Prop :=
  ∀ (E : Fmt.OEnv) (k : Nat) (readLine : String → Int → Option String) (filename : StrArg)
    (lineno : Int) (text category : O) (sourceline : Option String),
    (showWarning E (some (.obj k)) readLine filename lineno text category sourceline).written =
      (showWarning (okE E) (some (.obj k)) readLine filename lineno text category sourceline).written.takeWhile
        (pk E k)

theorem writes_map (E : Fmt.OEnv) (k : Nat) : ∀ vs : List O,
    writes (vs.map (writeObj E (.obj k))) =
      ((writes (vs.map (strO E))).1.takeWhile (pk E k),
       (writes (vs.map (strO E))).2 && (writes (vs.map (strO E))).1.all (pk E k))
  | [] => rfl
  | v :: vs => by
    have ih := writes_map E k vs
    simp only [List.map_cons]
    cases hs : strO E v with
    | error e =>
      have : writeObj E (.obj k) v = .error e := by
        simp [writeObj, writeAttr, hs, bind, Except.bind]
      simp [writes, this]
    | ok s =>
      cases hp : E.write k s with
      | error e =>
        have : writeObj E (.obj k) v = .error e := by
          simp [writeObj, writeAttr, writeO, hs, hp, bind, Except.bind]
        have hpk : pk E k s = false := by simp [pk, hp]
        simp [writes, this, hpk]
      | ok u =>
        have : writeObj E (.obj k) v = .ok s := by
          simp [writeObj, writeAttr, writeO, hs, hp, bind, Except.bind, pure, Except.pure]
        have hpk : pk E k s = true := by simp [pk, hp]
        simp only [writes, this, ih, List.takeWhile_cons, hpk, ite_true, List.all_cons, Bool.true_and]

theorem writes_mapV (E : Fmt.OEnv) (k : Nat) : ∀ vs : List (Py String),
    writes (vs.map (writeVal E (.obj k))) =
      ((writes vs).1.takeWhile (pk E k), (writes vs).2 && (writes vs).1.all (pk E k))
  | [] => rfl
  | v :: vs => by
    have ih := writes_mapV E k vs
    simp only [List.map_cons]
    cases v with
    | error e =>
      have : writeVal E (.obj k) (.error e) = .error e := by
        simp [writeVal, writeAttr, bind, Except.bind]
      simp [writes, this]
    | ok s =>
      cases hp : E.write k s with
      | error e =>
        have : writeVal E (.obj k) (.ok s) = .error e := by
          simp [writeVal, writeAttr, writeO, hp, bind, Except.bind]
        have hpk : pk E k s = false := by simp [pk, hp]
        simp [writes, this, hpk]
      | ok u =>
        have : writeVal E (.obj k) (.ok s) = .ok s := by
          simp [writeVal, writeAttr, writeO, hp, bind, Except.bind, pure, Except.pure]
        have hpk : pk E k s = true := by simp [pk, hp]
        simp only [writes, this, ih, List.takeWhile_cons, hpk, ite_true, List.all_cons, Bool.true_and]

theorem writes_mapV_okE (E : Fmt.OEnv) (k : Nat) (vs : List (Py String)) :
    writes (vs.map (writeVal (okE E) (.obj k))) = writes vs := by
  have : (vs.map (writeVal (okE E) (.obj k))) = vs := by
    have h : writeVal (okE E) (.obj k) = id := funext (writeVal_obj (okE E) k (fun _ => rfl))
    rw [h, List.map_id]
  rw [this]

theorem writes_map_okE (E : Fmt.OEnv) (k : Nat) (vs : List O) :
    writes (vs.map (writeObj (okE E) (.obj k))) = writes (vs.map (strO E)) := by
  have : (vs.map (writeObj (okE E) (.obj k))) = vs.map (strO E) := by
    apply List.map_congr_left
    intro v _
    rw [writeObj_obj (okE E) k (fun _ => rfl), strO_okE]
  rw [this]

theorem takeWhile_append_all {p : String → Bool} {xs : List String} (h : xs.all p = true)
    (ys : List String) : (xs ++ ys).takeWhile p = xs ++ ys.takeWhile p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [List.takeWhile_cons, h.1, ih h.2]

theorem takeWhile_append_not_all {p : String → Bool} {xs : List String} (h : xs.all p = false)
    (ys : List String) : (xs ++ ys).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_false_iff] at h
    by_cases hx : p x
    · have h2 : xs.all p = false := by
        rcases h with h | h
        · simp [hx] at h
        · exact h
      simp [List.takeWhile_cons, hx, ih h2]
    · simp [List.takeWhile_cons, hx]

theorem takeWhile_all {p : String → Bool} {xs : List String} (h : xs.all p = true) :
    xs.takeWhile p = xs := by
  simpa using takeWhile_append_all h []

/-- `showWarning` after `category.__name__` gave `n`, the header as the six values written. -/
theorem showWarning_hdr (E : Fmt.OEnv) (k : Nat) (readLine : String → Int → Option String)
    (filename : StrArg) (lineno : Int) (text category n : O) (sl : Option String)
    (hn : nameO E category = .ok n) :
    hdrW E (.obj k) filename lineno n text =
      [filename.str, .ok (":" ++ toString lineno ++ ": "), strO E n, .ok ": ", strO E text, .ok "\n"].map
        (writeVal E (.obj k)) := rfl

theorem partialWrites_proven : PartialWrites := by
  intro E k readLine filename lineno text category sourceline
  cases hn : nameO E category with
  | error e =>
    have hn' : nameO (okE E) category = .error e := by rw [nameO_okE]; exact hn
    simp [showWarning, hn, hn']
  | ok n =>
  have hn' : nameO (okE E) category = .ok n := by rw [nameO_okE]; exact hn
  rw [showWarning_some E (.obj k) readLine filename lineno text category n sourceline hn,
    showWarning_some (okE E) (.obj k) readLine filename lineno text category n sourceline hn',
    showWarning_hdr E k readLine filename lineno text category n sourceline hn,
    showWarning_hdr (okE E) k readLine filename lineno text category n sourceline hn',
    writes_mapV, writes_mapV_okE, strO_okE, strO_okE]
  generalize writes [filename.str, .ok (":" ++ toString lineno ++ ": "), strO E n, .ok ": ",
    strO E text, .ok "\n"] = R
  obtain ⟨hdr, ok⟩ := R
  cases ok with
  | false => simp
  | true =>
  cases ha : hdr.all (pk E k) with
  | false =>
    simp only [Bool.true_and, ha, Bool.not_false, Bool.not_true, ite_true, ite_false,
      Bool.false_eq_true]
    cases sourceline with
    | some sl =>
      simp only
      cases writeObj (okE E) (.obj k) (.str sl) with
      | error e => rfl
      | ok s => exact (takeWhile_append_not_all ha _).symm
    | none => exact (takeWhile_append_not_all ha _).symm
  | true =>
    simp only [Bool.true_and, ha, Bool.not_true, ite_false, Bool.false_eq_true, takeWhile_all ha]
    cases sourceline with
    | some sl =>
      simp only
      rw [writeObj_obj (okE E) k (fun _ => rfl), strO_okE, strO_str]
      simp only [writeStr, writeObj_obj (okE E) k (fun _ => rfl), strO_okE, strO_str, writes]
      rw [takeWhile_append_all ha]
      congr 1
      cases hp : pk E k sl with
      | false =>
        have : writeObj E (.obj k) (.str sl) = .error (match E.write k sl with | .error e => e | .ok _ => .named "" "") := by
          unfold pk at hp
          cases hw : E.write k sl <;> simp_all [writeObj, writeAttr, writeO, strO_str, bind, Except.bind]
        rw [this]
        simp [List.takeWhile_cons, hp]
      | true =>
        have : writeObj E (.obj k) (.str sl) = .ok sl := by
          unfold pk at hp
          cases hw : E.write k sl <;> simp_all [writeObj, writeAttr, writeO, strO_str, bind, Except.bind,
            pure, Except.pure]
        rw [this]
        cases hq : pk E k "\n" with
        | true =>
          have h3 : writeObj E (.obj k) (.str "\n") = .ok "\n" := by
            unfold pk at hq
            cases hw : E.write k "\n" <;> simp_all [writeObj, writeAttr, writeO, strO_str, bind, Except.bind,
              pure, Except.pure]
          simp [writeStr, h3, writes, List.takeWhile_cons, hp, hq]
        | false =>
          obtain ⟨e, h3⟩ : ∃ e, writeObj E (.obj k) (.str "\n") = .error e := by
            unfold pk at hq
            cases hw : E.write k "\n" with
            | ok u => simp [hw] at hq
            | error e => exact ⟨e, by simp [writeObj, writeAttr, writeO, strO_str, hw, bind, Except.bind]⟩
          simp [writeStr, h3, writes, List.takeWhile_cons, hp, hq]
    | none =>
      simp only
      rw [takeWhile_append_all ha]
      congr 1
      unfold displaySourceLine
      split
      · rfl
      · cases readLine filename.data lineno with
        | none => rfl
        | some l =>
          simp only [writeStr]
          have h1 := writes_map E k [O.str "  ", O.str (String.ofList (l.toList.dropWhile cIndent)), O.str "\n"]
          have h2 := writes_map_okE E k [O.str "  ", O.str (String.ofList (l.toList.dropWhile cIndent)), O.str "\n"]
          simp only [List.map_cons, List.map_nil] at h1 h2
          rw [h1, h2]

/-- `show_warning` never raises and stops at the first failed write (`StopsCore`), and which writes
happen is exactly the run with every `write` returning, cut at the first refused text
(`PartialWrites`). -/
def ShowWarningStops : Prop := StopsCore ∧ PartialWrites

theorem showWarningStops_proven : ShowWarningStops := ⟨stopsCore_proven, partialWrites_proven⟩

end PyLean.CoreLibs.Warn.ShowC
