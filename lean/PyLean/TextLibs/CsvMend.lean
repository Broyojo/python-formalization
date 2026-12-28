import PyLean.TextLibs.CsvRoundTrip

/-!
`Modules/_csv.c`, CPython 3.15.2: what the parser does with a character in each state, what the reader
does with a quoted field that spans several lines, and the text the writer makes of a field and of a
row, with the errors of each.
-/

namespace PyLean.TextLibs.Csv.Mend

open PyLean PyLean.TextLibs PyLean.TextLibs.Csv

/-- The settings of a dialect that `dialect_new` accepted, with characters that are code points. -/
def Accepted (d : Dialect) : Prop :=
  (∃ a : DArgs, dialectBuild a = .ok d) ∧ d.delimiter < 0x110000 ∧
    (d.quotechar < 0x110000 ∨ d.quotechar = NOT_SET) ∧ (d.escapechar < 0x110000 ∨ d.escapechar = NOT_SET)

/-- What the proofs use of it. -/
structure Chars (d : Dialect) : Prop where
  dnl : isNl d.delimiter = false
  qnl : isNl d.quotechar = false
  enl : isNl d.escapechar = false
  deol : d.delimiter ≠ EOL
  qeol : d.quotechar ≠ EOL
  eeol : d.escapechar ≠ EOL
  dq : d.delimiter ≠ d.quotechar
  de : d.delimiter ≠ d.escapechar
  qe : d.quotechar < 0x110000 → d.quotechar ≠ d.escapechar
  set : d.quoting ≠ QUOTE_NONE → d.quotechar < 0x110000

theorem chars_of {d : Dialect} (h : Accepted d) : Chars d := by
  obtain ⟨⟨a, ha⟩, h4, h5, h6⟩ := h
  obtain ⟨_, hs, ⟨d13, d10, _⟩, ⟨e13, e10, _⟩, ⟨q13, q10, _⟩, _, c1, c2, c3⟩ := dialectValid_proven a d ha
  have eN : NOT_SET = 4294967295 := rfl
  have eE : EOL = 4294967294 := rfl
  have hnl : ∀ x : Nat, x ≠ 13 → x ≠ 10 → isNl x = false := by intro x a b; simp [isNl, a, b]
  refine ⟨hnl _ d13 d10, hnl _ q13 q10, hnl _ e13 e10, by omega, by omega, by omega, fun e => ?_, fun e => ?_,
    fun hq e => ?_, fun hq => ?_⟩
  · have := c2 e; omega
  · have := c1 e; omega
  · have := c3 e.symm; omega
  · have := hs hq; omega

/-! ## The parser -/

/-- `c` put at the end of the field and the state `st`; the error at the limit. -/
def Adds (r : Py RSt) (lim : Int) (s : RSt) (c : Nat) (st : PState) : Prop :=
  ((s.field.length : Int) < lim → r = .ok { s with field := s.field ++ [c], state := st }) ∧
  (lim ≤ s.field.length → r = .error (csvErr s!"field larger than field limit ({lim})"))

/-- The field saved (`parse_save_field`) and the state `st`; its error. -/
def Saves (r : Py RSt) (d : Dialect) (s : RSt) (st : PState) : Prop :=
  (∀ s', parseSaveField d s = .ok s' → r = .ok { s' with state := st }) ∧
  (∀ e, parseSaveField d s = .error e → r = .error e)

/-- A character that means nothing outside quotes. -/
def Plain (d : Dialect) (c : Nat) : Prop :=
  c ≠ d.delimiter ∧ c ≠ d.escapechar ∧ isNl c = false ∧ c ≠ EOL

/-- What `step` does with the next character `c`, or `EOL` at the end of an item, in each state. -/
def StepsOf (step : Dialect → Int → RSt → Nat → Py RSt) : Prop :=
  ∀ (d : Dialect) (lim : Int) (s : RSt) (c : Nat), Accepted d →
    -- after an escape character outside quotes: any character is text, the end of an item is "\n"
    (s.state = .ESCAPED_CHAR →
      (isNl c = true → Adds (step d lim s c) lim s c .AFTER_ESCAPED_CRNL) ∧
      (c = EOL → Adds (step d lim s c) lim s 10 .IN_FIELD) ∧
      (isNl c = false → c ≠ EOL → Adds (step d lim s c) lim s c .IN_FIELD)) ∧
    -- after an escape character inside quotes
    (s.state = .ESCAPE_IN_QUOTED_FIELD →
      Adds (step d lim s c) lim s (if c = EOL then 10 else c) .IN_QUOTED_FIELD) ∧
    -- inside quotes: only the escape and the quote character are special
    (s.state = .IN_QUOTED_FIELD → d.quoting ≠ QUOTE_NONE →
      (c = EOL → step d lim s c = .ok s) ∧
      (c = d.escapechar → step d lim s c = .ok { s with state := .ESCAPE_IN_QUOTED_FIELD }) ∧
      (c = d.quotechar → step d lim s c =
        .ok { s with state := if d.doublequote then .QUOTE_IN_QUOTED_FIELD else .IN_FIELD }) ∧
      (c ≠ EOL → c ≠ d.escapechar → c ≠ d.quotechar → Adds (step d lim s c) lim s c .IN_QUOTED_FIELD)) ∧
    -- after a quote inside quotes: a second one is one quote; strict refuses anything but an end
    (s.state = .QUOTE_IN_QUOTED_FIELD → d.quoting ≠ QUOTE_NONE →
      (c = d.quotechar → Adds (step d lim s c) lim s c .IN_QUOTED_FIELD) ∧
      (c = d.delimiter → Saves (step d lim s c) d s .START_FIELD) ∧
      (isNl c = true → Saves (step d lim s c) d s .EAT_CRNL) ∧
      (c = EOL → Saves (step d lim s c) d s .START_RECORD) ∧
      (c ≠ d.quotechar → c ≠ d.delimiter → isNl c = false → c ≠ EOL →
        (d.strict = false → Adds (step d lim s c) lim s c .IN_FIELD) ∧
        (d.strict = true → step d lim s c = .error (csvErr (expectedMsg d))))) ∧
    -- the start of a field, which the first character of a record is too
    (s.state = .START_FIELD ∨ (s.state = .START_RECORD ∧ isNl c = false ∧ c ≠ EOL) →
      (isNl c = true → Saves (step d lim s c) d { s with unquoted := true } .EAT_CRNL) ∧
      (c = EOL → Saves (step d lim s c) d { s with unquoted := true } .START_RECORD) ∧
      (c = d.quotechar → d.quoting ≠ QUOTE_NONE →
        step d lim s c = .ok { s with unquoted := false, state := .IN_QUOTED_FIELD }) ∧
      (c = d.escapechar → step d lim s c = .ok { s with unquoted := true, state := .ESCAPED_CHAR }) ∧
      (c = 32 → d.skipinitialspace = true →
        step d lim s c = .ok { s with unquoted := true, state := .START_FIELD }) ∧
      (c = d.delimiter → ¬ (c = 32 ∧ d.skipinitialspace = true) →
        Saves (step d lim s c) d { s with unquoted := true } .START_FIELD) ∧
      (Plain d c → (c = d.quotechar → d.quoting = QUOTE_NONE) → ¬ (c = 32 ∧ d.skipinitialspace = true) →
        Adds (step d lim s c) lim { s with unquoted := true } c .IN_FIELD)) ∧
    (s.state = .START_RECORD →
      (c = EOL → step d lim s c = .ok s) ∧ (isNl c = true → step d lim s c = .ok { s with state := .EAT_CRNL })) ∧
    -- inside a field without quotes: a quote or a space is text
    (s.state = .IN_FIELD ∨ (s.state = .AFTER_ESCAPED_CRNL ∧ c ≠ EOL) →
      (isNl c = true → Saves (step d lim s c) d s .EAT_CRNL) ∧
      (c = EOL → Saves (step d lim s c) d s .START_RECORD) ∧
      (c = d.escapechar → step d lim s c = .ok { s with state := .ESCAPED_CHAR }) ∧
      (c = d.delimiter → Saves (step d lim s c) d s .START_FIELD) ∧
      (Plain d c → Adds (step d lim s c) lim s c s.state)) ∧
    (s.state = .AFTER_ESCAPED_CRNL → c = EOL → step d lim s c = .ok s) ∧
    -- after the newline that ended the record
    (s.state = .EAT_CRNL →
      (isNl c = true → step d lim s c = .ok s) ∧
      (c = EOL → step d lim s c = .ok { s with state := .START_RECORD }) ∧
      (isNl c = false → c ≠ EOL → step d lim s c = .error (csvErr
        "new-line character seen in unquoted field - do you need to open the file with newline=''?")))

def Steps : Prop := StepsOf parseProcessChar

theorem adds_of {r : Py RSt} {lim : Int} {s : RSt} {c : Nat} {st : PState}
    (h : r = (parseAddChar lim s c).bind fun s' => .ok { s' with state := st }) : Adds r lim s c st := by
  constructor <;> intro hl
  · rw [h]; simp [parseAddChar, Int.not_le.mpr hl, Except.bind]
  · rw [h]; simp [parseAddChar, hl, Except.bind]

theorem adds_same {r : Py RSt} {lim : Int} {s : RSt} {c : Nat} {st : PState} (hs : s.state = st)
    (h : r = parseAddChar lim s c) : Adds r lim s c st := by
  constructor <;> intro hl
  · rw [h]; simp [parseAddChar, Int.not_le.mpr hl, ← hs]
  · rw [h]; simp [parseAddChar, hl]

theorem saves_of {r : Py RSt} {d : Dialect} {s : RSt} {st : PState}
    (h : r = (parseSaveField d s).bind fun s' => .ok { s' with state := st }) : Saves r d s st := by
  constructor <;> intro x hx <;> rw [h, hx] <;> rfl

theorem save_state {d : Dialect} {s s' : RSt} {st : PState} (h : parseSaveField d { s with state := st } = .ok s') :
    s'.state = st := by
  unfold parseSaveField appendField at h
  dsimp only at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals rfl

theorem save_with (d : Dialect) (s : RSt) (st : PState) :
    parseSaveField d { s with state := st } = (parseSaveField d s).bind fun s' => .ok { s' with state := st } := by
  unfold parseSaveField appendField
  dsimp only
  repeat' split
  all_goals first | rfl | simp_all [Except.bind]

theorem nl_ne' {c x : Nat} (h : isNl x = false) (hc : isNl c = true) : c ≠ x := by
  rintro rfl; rw [h] at hc; cases hc

theorem eol_nl : isNl EOL = false := by decide

theorem startStep (d : Dialect) (lim : Int) (s : RSt) (c : Nat) (g : Chars d) (r : Py RSt)
    (hr : r = startFieldStep d lim { s with state := .START_FIELD } c) :
      (isNl c = true → Saves r d { s with unquoted := true } .EAT_CRNL) ∧
      (c = EOL → Saves r d { s with unquoted := true } .START_RECORD) ∧
      (c = d.quotechar → d.quoting ≠ QUOTE_NONE →
        r = .ok { s with unquoted := false, state := .IN_QUOTED_FIELD }) ∧
      (c = d.escapechar → r = .ok { s with unquoted := true, state := .ESCAPED_CHAR }) ∧
      (c = 32 → d.skipinitialspace = true → d.quotechar ≠ 32 → d.escapechar ≠ 32 →
        r = .ok { s with unquoted := true, state := .START_FIELD }) ∧
      (c = d.delimiter → ¬ (c = 32 ∧ d.skipinitialspace = true) →
        Saves r d { s with unquoted := true } .START_FIELD) ∧
      (Plain d c → (c = d.quotechar → d.quoting = QUOTE_NONE) → ¬ (c = 32 ∧ d.skipinitialspace = true) →
        Adds r lim { s with unquoted := true } c .IN_FIELD) := by
  have sv : ∀ st, (parseSaveField d { s with state := .START_FIELD, unquoted := true }).bind
      (fun s' => (.ok { s' with state := st } : Py RSt)) =
      (parseSaveField d { s with unquoted := true }).bind fun s' => .ok { s' with state := st } := by
    intro st
    have := save_with d { s with unquoted := true } .START_FIELD
    dsimp only at this
    rw [this]
    cases parseSaveField d { s with unquoted := true } <;> rfl
  subst hr
  refine ⟨fun h => ?_, fun h => ?_, fun h h2 => ?_, fun h => ?_, fun h h2 h3 h4 => ?_, fun h h2 => ?_, fun h h2 h3 => ?_⟩
  · refine saves_of ?_
    have : c ≠ EOL := nl_ne' eol_nl h
    rw [← sv]
    simp only [startFieldStep, h, this, Bool.true_or, if_true, if_false]
    rfl
  · refine saves_of ?_
    rw [← sv]
    simp only [startFieldStep, h, beq_self_eq_true, Bool.or_true, if_true]
    rfl
  · subst h
    simp [startFieldStep, g.qnl, g.qeol, h2, pure, Except.pure]
  · subst h
    have : ¬ (d.escapechar = d.quotechar ∧ d.quoting ≠ QUOTE_NONE) := fun ⟨e, hq⟩ => g.qe (g.set hq) e.symm
    simp only [startFieldStep, g.enl, beq_eq_false_iff_ne.2 g.eeol, Bool.or_false, Bool.false_eq_true, if_false, this,
      if_true]
    rfl
  · subst h
    have e1 : isNl 32 = false := by decide
    have e2 : (32 : Nat) ≠ EOL := by decide
    simp [startFieldStep, e1, e2, Ne.symm h3, Ne.symm h4, h2, pure, Except.pure]
  · subst h
    refine saves_of ?_
    have e0 : ¬ (d.delimiter = d.quotechar ∧ d.quoting ≠ QUOTE_NONE) := fun ⟨e, _⟩ => g.dq e
    simp only [startFieldStep, g.dnl, beq_eq_false_iff_ne.2 g.deol, Bool.or_false, Bool.false_eq_true, if_false, e0,
      g.de, h2, if_true]
    have := save_with d { s with unquoted := true } .START_FIELD
    exact this
  · obtain ⟨p1, p2, p3, p4⟩ := h
    have e0 : ¬ (c = d.quotechar ∧ d.quoting ≠ QUOTE_NONE) := fun ⟨e, hq⟩ => hq (h2 e)
    have e : startFieldStep d lim { s with state := .START_FIELD } c =
        (parseAddChar lim { s with state := .START_FIELD, unquoted := true } c).bind
          fun s' => .ok { s' with state := .IN_FIELD } := by
      simp only [startFieldStep, p3, beq_eq_false_iff_ne.2 p4, Bool.or_false, Bool.false_eq_true, if_false, e0, p2, h3, p1]
      rfl
    rw [e]
    constructor <;> intro hl
    · simp [parseAddChar, Int.not_le.mpr hl, Except.bind]
    · have hl : lim ≤ s.field.length := hl
      simp [parseAddChar, hl, Except.bind]

theorem inStep (d : Dialect) (lim : Int) (s : RSt) (c : Nat) (g : Chars d) (r : Py RSt)
    (hr : r = inFieldStep d lim s c) :
      (isNl c = true → Saves r d s .EAT_CRNL) ∧
      (c = EOL → Saves r d s .START_RECORD) ∧
      (c = d.escapechar → r = .ok { s with state := .ESCAPED_CHAR }) ∧
      (c = d.delimiter → Saves r d s .START_FIELD) ∧
      (Plain d c → Adds r lim s c s.state) := by
  subst hr
  refine ⟨fun h => saves_of ?_, fun h => saves_of ?_, fun h => ?_, fun h => saves_of ?_, fun h => adds_same rfl ?_⟩
  · have : c ≠ EOL := nl_ne' eol_nl h
    simp only [inFieldStep, h, this, Bool.true_or, if_true, if_false]; rfl
  · simp only [inFieldStep, h, beq_self_eq_true, Bool.or_true, if_true]; rfl
  · subst h
    simp [inFieldStep, g.enl, g.eeol, pure, Except.pure]
  · subst h
    simp only [inFieldStep, g.dnl, beq_eq_false_iff_ne.2 g.deol, Bool.or_false, Bool.false_eq_true, if_false, g.de,
      if_true]
    rfl
  · obtain ⟨p1, p2, p3, p4⟩ := h
    simp only [inFieldStep, p3, beq_eq_false_iff_ne.2 p4, Bool.or_false, Bool.false_eq_true, if_false, p1, p2]

theorem steps_proven : Steps := by
  intro d lim s c hd
  have g := chars_of hd
  have hsp : d.skipinitialspace = true → d.escapechar ≠ 32 ∧ d.quotechar ≠ 32 := by
    obtain ⟨⟨a, ha⟩, _⟩ := hd
    exact (dialectValid_proven a d ha).2.2.2.2.2.1
  refine ⟨fun hs => ⟨fun h => adds_of ?_, fun h => adds_of ?_, fun h h2 => adds_of ?_⟩, fun hs => adds_of ?_,
    fun hs hq => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h h2 h3 => adds_same hs ?_⟩,
    fun hs hq => ⟨fun h => adds_of ?_, fun h => saves_of ?_, fun h => saves_of ?_, fun h => saves_of ?_,
      fun h h2 h3 h4 => ⟨fun h5 => adds_of ?_, fun h5 => ?_⟩⟩,
    fun hs => ?_, fun hs => ⟨fun h => ?_, fun h => ?_⟩, fun hs => ?_, fun hs h => ?_,
    fun hs => ⟨fun h => ?_, fun h => ?_, fun h h2 => ?_⟩⟩
  · simp only [parseProcessChar, hs, h, if_true]; rfl
  · subst h; simp only [parseProcessChar, hs, eol_nl, Bool.false_eq_true, if_false, if_true]; rfl
  · simp only [parseProcessChar, hs, h, h2, Bool.false_eq_true, if_false]; rfl
  · simp only [parseProcessChar, hs]; rfl
  · simp only [parseProcessChar, hs, h, if_true]
  · subst h; simp only [parseProcessChar, hs, g.eeol, if_true, if_false]
  · subst h
    have := g.qe (g.set hq)
    simp only [parseProcessChar, hs, g.qeol, this, hq, if_false, ne_eq, not_false_eq_true, and_self, if_true]
    split <;> rfl
  · simp only [parseProcessChar, hs, h, h2, h3, if_false, false_and]
  · subst h; simp only [parseProcessChar, hs, hq, ne_eq, not_false_eq_true, and_self, if_true]; rfl
  · subst h
    simp only [parseProcessChar, hs, g.dq, and_false, if_false, if_true]; rfl
  · have h1 := nl_ne' g.qnl h
    have h2 := nl_ne' g.dnl h
    have h3 : c ≠ EOL := nl_ne' eol_nl h
    simp only [parseProcessChar, hs, h1, h2, h3, h, and_false, if_false, Bool.true_or, if_true]; rfl
  · subst h
    simp only [parseProcessChar, hs, Ne.symm g.qeol, Ne.symm g.deol, and_false, if_false, beq_self_eq_true,
      Bool.or_true, if_true]; rfl
  · simp only [parseProcessChar, hs, h, h2, h3, beq_eq_false_iff_ne.2 h4, h5, and_false, if_false, Bool.or_false,
      Bool.false_eq_true, Bool.not_false, if_true]; rfl
  · simp only [parseProcessChar, hs, h, h2, h3, beq_eq_false_iff_ne.2 h4, h5, and_false, if_false, Bool.or_false,
      Bool.false_eq_true, Bool.not_true]
  · have hr : parseProcessChar d lim s c = startFieldStep d lim { s with state := .START_FIELD } c := by
      rcases hs with hs | ⟨hs, h1, h2⟩
      · simp only [parseProcessChar, hs]
        rw [← hs]
      · simp only [parseProcessChar, hs, h1, h2, if_false, Bool.false_eq_true]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := startStep d lim s c g _ hr
    exact ⟨a1, a2, a3, a4, fun h h2 => a5 h h2 (hsp h2).2 (hsp h2).1, a6, a7⟩
  · simp only [parseProcessChar, hs, h, if_true]
  · have : c ≠ EOL := nl_ne' eol_nl h
    simp only [parseProcessChar, hs, h, this, if_true, if_false]
  · refine inStep d lim s c g _ ?_
    rcases hs with hs | ⟨hs, h⟩
    · simp only [parseProcessChar, hs]
    · simp only [parseProcessChar, hs, h, if_false]
  · simp only [parseProcessChar, hs, h, if_true]
  · simp only [parseProcessChar, hs, h, if_true]
  · subst h; simp only [parseProcessChar, hs, eol_nl, Bool.false_eq_true, if_false, if_true]
  · simp only [parseProcessChar, hs, h, h2, Bool.false_eq_true, if_false]

/-! ## The reader: a quoted field over several items -/

/-- Text that is itself inside quotes: no quote and no escape character. Newlines and delimiters are
allowed. -/
def Inner (d : Dialect) (t : List Nat) : Prop := ∀ c ∈ t, c < 0x110000 ∧ c ≠ d.quotechar ∧ c ≠ d.escapechar

/-- A reader with this state, line count, field size limit and remaining input. -/
def reader (s : RSt) (n : Nat) (lim : Int) (acts : List Step) : RCtx :=
  { s := s, lineNum := n, acts := acts, limit := lim }

/-- The item `"x` and the items `mids` after it. -/
def opening (d : Dialect) (x : List Nat) (mids : List (List Nat)) : List Step :=
  .ret (.str (d.quotechar :: x)) :: mids.map fun m => .ret (.str m)

/-- `next(reader)` when the iterator's next items are `"x`, some items `mids`, and `y"` with or without a
newline; and when the input ends before the closing quote. -/
def SpansOf (next : Dialect → Nat → RCtx → RCtx × Py (Option (List Field))) : Prop :=
  ∀ (d : Dialect) (x : List Nat) (mids : List (List Nat)) (y nl : List Nat) (rest : List Step) (s0 : RSt) (n : Nat)
    (lim : Int) (fuel : Nat), Accepted d → d.quoting ≠ QUOTE_NONE →
    Inner d x → (∀ m ∈ mids, Inner d m) → Inner d y → nl ∈ [[], [10], [13], [13, 10]] →
    ((x ++ mids.flatten ++ y).length : Int) ≤ lim → mids.length + 5 ≤ fuel →
    (∃ c', next d fuel (reader s0 n lim (opening d x mids ++ .ret (.str (y ++ d.quotechar :: nl)) :: rest)) =
        (c', .ok (some [.str (x ++ mids.flatten ++ y)])) ∧
      c'.acts = rest ∧ c'.lineNum = (n + mids.length + 2) % 2 ^ 64) ∧
    (d.strict = false → (next d fuel (reader s0 n lim (opening d x mids))).2 =
      .ok (some [.str (x ++ mids.flatten)])) ∧
    (d.strict = true → (next d fuel (reader s0 n lim (opening d x mids))).2 =
      .error (csvErr "unexpected end of data"))

def Spans : Prop := SpansOf readerNext

/-- The parser inside a quoted field, first in its record. -/
def inq (t : List Nat) : RSt := { fields := [], state := .IN_QUOTED_FIELD, field := t, unquoted := false }

theorem inner_chars {d : Dialect} {lim : Int} : ∀ (t p : List Nat), Inner d t → ((p ++ t).length : Int) ≤ lim →
    parseChars d lim (inq p) t = (inq (p ++ t), Option.none) := by
  intro t
  induction t with
  | nil => intro p _ _; simp [parseChars]
  | cons c cs ih =>
    intro p hp hl
    obtain ⟨h1, h2, h3⟩ := hp c (by simp)
    have he : c ≠ EOL := by have : EOL = 4294967294 := rfl; omega
    simp only [List.length_append, List.length_cons] at hl
    refine reach_cons (s1 := inq (p ++ [c])) ?_ ?_
    · exact step_q_plain (s := inq p) rfl he h2 h3 (by show (p.length : Int) < lim; omega)
    · have := ih (p ++ [c]) (fun x hx => hp x (by simp [hx])) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      simpa using this

theorem inner_line {d : Dialect} {lim : Int} (t p : List Nat) (h : Inner d t) (hl : ((p ++ t).length : Int) ≤ lim) :
    parseLine d lim (inq p) t = (inq (p ++ t), Option.none) := by
  unfold parseLine
  rw [inner_chars t p h hl]
  simp [parseProcessCharP, parseProcessChar, inq]

theorem save_quoted (d : Dialect) (t : List Nat) (st : PState) :
    parseSaveField d { inq t with state := st } = .ok { fields := [.str t], state := st, field := [], unquoted := false } := by
  simp [parseSaveField, inq, appendField]

theorem steps_open {d : Dialect} (g : Chars d) (hq : d.quoting ≠ QUOTE_NONE) (t : List Nat) {lim : Int} :
    ∃ st1, parseProcessChar d lim (inq t) d.quotechar = .ok { inq t with state := st1 } ∧
      (st1 = .QUOTE_IN_QUOTED_FIELD ∨ st1 = .IN_FIELD) := by
  have h2 := g.qe (g.set hq)
  cases hd : d.doublequote
  · exact ⟨.IN_FIELD, by simp [parseProcessChar, inq, g.qeol, h2, hq, hd], .inr rfl⟩
  · exact ⟨.QUOTE_IN_QUOTED_FIELD, by simp [parseProcessChar, inq, g.qeol, h2, hq, hd], .inl rfl⟩

/-- The closing quote, the newline, and the end of the item. -/
theorem close_line {d : Dialect} (g : Chars d) (hq : d.quoting ≠ QUOTE_NONE) {lim : Int} (t nl : List Nat)
    (hn : nl ∈ [[], [10], [13], [13, 10]]) :
    parseLine d lim (inq t) (d.quotechar :: nl) =
      ({ fields := [.str t], state := .START_RECORD, field := [], unquoted := false }, Option.none) := by
  have st := steps_open g hq t (lim := lim)
  obtain ⟨st1, h1, h2⟩ := st
  have nl1 : ∀ c, isNl c = true → parseProcessChar d lim { inq t with state := st1 } c =
      .ok { fields := [.str t], state := .EAT_CRNL, field := [], unquoted := false } := by
    intro c hc
    have a1 := nl_ne' g.qnl hc
    have a2 := nl_ne' g.dnl hc
    have a3 : c ≠ EOL := nl_ne' eol_nl hc
    have sv := save_quoted d t st1
    rcases h2 with h2 | h2 <;> subst h2
    · simp [parseProcessChar, a1, a2, a3, hc, sv, bind, Except.bind, pure, Except.pure]
    · simp [parseProcessChar, inFieldStep, a3, hc, sv, bind, Except.bind, pure, Except.pure]
  have e1 : parseProcessChar d lim { inq t with state := st1 } EOL =
      .ok { fields := [.str t], state := .START_RECORD, field := [], unquoted := false } := by
    have sv := save_quoted d t st1
    rcases h2 with h2 | h2 <;> subst h2
    · simp [parseProcessChar, Ne.symm g.qeol, Ne.symm g.deol, sv, bind, Except.bind, pure, Except.pure]
    · simp [parseProcessChar, inFieldStep, sv, bind, Except.bind, pure, Except.pure]
  have n10 : isNl 10 = true := by decide
  have n13 : isNl 13 = true := by decide
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · simp [parseLine, parseChars, parseProcessCharP, h1, e1]
  · simp [parseLine, parseChars, parseProcessCharP, h1, nl1 10 n10]
    simp [parseProcessChar, eol_nl]
  · simp [parseLine, parseChars, parseProcessCharP, h1, nl1 13 n13]
    simp [parseProcessChar, eol_nl]
  · simp [parseLine, parseChars, parseProcessCharP, h1, nl1 13 n13]
    simp [parseProcessChar, eol_nl, n10]

theorem loop_mid {d : Dialect} (g : Chars d) (hq : d.quoting ≠ QUOTE_NONE) {lim : Int} (y nl : List Nat)
    (hy : Inner d y) (hn : nl ∈ [[], [10], [13], [13, 10]]) (rest : List Step) :
    ∀ (mids : List (List Nat)) (p : List Nat) (n fuel : Nat), (∀ m ∈ mids, Inner d m) →
      ((p ++ mids.flatten ++ y).length : Int) ≤ lim → mids.length + 3 ≤ fuel → 
      (∃ c', readerLoop d fuel (reader (inq p) n lim
          ((mids.map fun m => .ret (.str m)) ++ .ret (.str (y ++ d.quotechar :: nl)) :: rest)) =
          (c', .ok (some [.str (p ++ mids.flatten ++ y)])) ∧ c'.acts = rest ∧
            c'.lineNum = (n + mids.length + 1) % 2 ^ 64) ∧
      (readerLoop d fuel (reader (inq p) n lim (mids.map fun m => .ret (.str m)))).2 =
        if d.strict then .error (csvErr "unexpected end of data") else .ok (some [.str (p ++ mids.flatten)]) := by
  intro mids
  induction mids with
  | nil =>
    intro p n fuel _ hl hf
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by omega⟩
    simp only [List.flatten_nil, List.append_nil] at hl
    constructor
    · have hline : parseLine d lim (inq p) (y ++ d.quotechar :: nl) =
          ({ fields := [.str (p ++ y)], state := .START_RECORD, field := [], unquoted := false }, Option.none) := by
        have h1 := inner_chars y p hy hl
        have h2 := close_line g hq (lim := lim) (p ++ y) nl hn
        unfold parseLine at h2 ⊢
        rw [reach_append h1 rfl]
        exact h2
      refine ⟨reader { fields := [], nullFields := true, state := .START_RECORD, field := [], unquoted := false }
        ((n + 1) % 2 ^ 64) lim rest, ?_, rfl, by simp [reader]⟩
      simp only [reader, readerLoop, iterNext, List.map_nil, List.nil_append, Obj.asStr]
      simp only [show (inq p).nullFields = false from rfl, Bool.false_eq_true, if_false, hline, if_true]
      simp
    · simp only [reader, readerLoop, iterNext, List.map_nil]
      have sv := save_quoted d p .IN_QUOTED_FIELD
      have sv : parseSaveField d (inq p) = _ := sv
      cases hs : d.strict <;> simp [inq] at sv ⊢ <;> simp [sv]
  | cons m ms ih =>
    intro p n fuel hm hl hf
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 2 := ⟨fuel - 2, by simp only [List.length_cons] at hf; omega⟩
    simp only [List.flatten_cons, List.length_append, List.length_cons] at hl hf
    have hline := inner_line (lim := lim) m p (hm m (by simp)) (by simp only [List.length_append]; omega)
    have key : ∀ acts, readerLoop d (k + 2) (reader (inq p) n lim (.ret (.str m) :: acts)) =
        readerLoop d (k + 1) (reader (inq (p ++ m)) ((n + 1) % 2 ^ 64) lim acts) := by
      intro acts
      unfold reader
      conv => lhs; unfold readerLoop
      simp only [iterNext, Obj.asStr]
      simp only [show (inq p).nullFields = false from rfl, Bool.false_eq_true, if_false, hline]
      simp [inq]
    obtain ⟨⟨c', r1, r2, r3⟩, r4⟩ := ih (p ++ m) ((n + 1) % 2 ^ 64) (k + 1) (fun x hx => hm x (by simp [hx]))
      (by simp only [List.length_append]; omega) (by omega)
    constructor
    · refine ⟨c', ?_, r2, ?_⟩
      · simp only [List.map_cons, List.cons_append, key]
        rw [r1]; simp
      · rw [r3]; simp only [List.length_cons]; omega
    · simp only [List.map_cons, key]
      rw [r4]; simp

theorem spans_proven : Spans := by
  intro d x mids y nl rest s0 n lim fuel hd hq hx hm hy hn hl hf
  have g := chars_of hd
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  have hopen : parseProcessChar d lim (parseReset s0) d.quotechar = .ok (inq []) := by
    have := (steps_proven d lim (parseReset s0) d.quotechar hd).2.2.2.2.1 (.inr ⟨rfl, g.qnl, g.qeol⟩)
    exact this.2.2.1 rfl hq
  have hl' : (x.length : Int) ≤ lim := by simp only [List.length_append] at hl; omega
  have hline : parseLine d lim (parseReset s0) (d.quotechar :: x) = (inq x, Option.none) := by
    have := inner_line (lim := lim) x [] hx (by simpa using hl')
    unfold parseLine at this ⊢
    simp only [parseChars, parseProcessCharP, hopen]
    exact this
  have key : ∀ acts, readerNext d (k + 3) (reader s0 n lim (.ret (.str (d.quotechar :: x)) :: acts)) =
      readerLoop d (k + 1) (reader (inq x) ((n + 1) % 2 ^ 64) lim acts) := by
    intro acts
    unfold reader
    unfold readerNext
    conv => lhs; unfold readerLoop
    simp only [iterNext, Obj.asStr]
    simp only [show (parseReset s0).nullFields = false from rfl, Bool.false_eq_true, if_false, hline]
    simp [inq]
  obtain ⟨⟨c', r1, r2, r3⟩, r4⟩ := loop_mid g hq y nl hy hn rest mids x ((n + 1) % 2 ^ 64) (k + 1) hm hl (by omega)
  refine ⟨⟨c', ?_, r2, ?_⟩, fun hs => ?_, fun hs => ?_⟩
  · rw [opening, List.cons_append, key]; exact r1
  · rw [r3]; omega
  · rw [opening, key, r4, hs]; rfl
  · rw [opening, key, r4, hs]; rfl

/-! ## The writer -/

/-- A character that `join_append_data` looks at: the delimiter, the escape and quote characters, the two
newlines and every character of the line terminator. -/
def special (d : Dialect) (c : Nat) : Bool :=
  c == d.delimiter || c == d.escapechar || c == d.quotechar || c == 10 || c == 13 || d.lineterminator.contains c

/-- One that needs the escape character before it: every special one without quoting; with quoting the
escape character, and the quote character if `doublequote` is off. -/
def mustEscape (d : Dialect) (c : Nat) : Bool :=
  special d c && (d.quoting == QUOTE_NONE || (if c == d.quotechar then !d.doublequote else c == d.escapechar))

/-- The text of a field between its quotes, if it has any. -/
def escaped (d : Dialect) (f : List Nat) : List Nat :=
  f.flatMap fun c => if mustEscape d c then [d.escapechar, c]
    else if c = d.quotechar ∧ d.quoting ≠ QUOTE_NONE then [c, c] else [c]

/-- Whether a character asks for quotes round the field. -/
def asks (d : Dialect) (c : Nat) : Bool := special d c && !mustEscape d c

/-- The text of a field; `q` if it is quoted whatever is in it. -/
def fieldText (d : Dialect) (q : Bool) (f : List Nat) : List Nat :=
  if q || f.any (asks d) then d.quotechar :: escaped d f ++ [d.quotechar] else escaped d f

/-- A field that cannot be written. -/
def blocked (d : Dialect) (f : List Nat) : Prop := d.escapechar = NOT_SET ∧ f.any (mustEscape d) = true

/-- `join_append_data` in both phases, and `join_append` (`none`: the NULL field). -/
def JoinOf (join : Dialect → List Nat → Int → Option (List Nat) → Bool → Py (List Nat × Int)) : Prop :=
  ∀ (d : Dialect) (buf : List Nat) (n : Int) (field : Option (List Nat)) (q : Bool), 0 ≤ n → n + 1 < 2 ^ 31 →
    (¬ (field.getD [] = [] ∧ d.delimiter = 32 ∧ d.skipinitialspace = true) →
      (blocked d (field.getD []) →
        join d buf n field q = .error (csvErr "need to escape, but no escapechar set")) ∧
      (¬ blocked d (field.getD []) → join d buf n field q =
        .ok (buf ++ (if 0 < n then [d.delimiter] else []) ++ fieldText d q (field.getD []), n + 1)) ∧
      -- the usual field: nothing special in it, no quotes asked for
      (∀ f, field = some f → q = false → (∀ c ∈ f, special d c = false) →
        join d buf n field q = .ok (buf ++ (if 0 < n then [d.delimiter] else []) ++ f, n + 1))) ∧
    (field.getD [] = [] → d.delimiter = 32 → d.skipinitialspace = true →
      (d.quoting = QUOTE_NONE ∨ field = Option.none ∧ (d.quoting = QUOTE_STRINGS ∨ d.quoting = QUOTE_NOTNULL) →
        join d buf n field q = .error (csvErr
          "empty field must be quoted if delimiter is a space and skipinitialspace is true")) ∧
      (¬ (d.quoting = QUOTE_NONE ∨ field = Option.none ∧ (d.quoting = QUOTE_STRINGS ∨ d.quoting = QUOTE_NOTNULL)) →
        join d buf n field q =
          .ok (buf ++ (if 0 < n then [d.delimiter] else []) ++ [d.quotechar, d.quotechar], n + 1)))

def Join : Prop := JoinOf joinAppend

theorem joinChar_eq (d : Dialect) (c : Nat) : joinChar d c =
    if mustEscape d c then
      (if d.escapechar = NOT_SET then .error (csvErr "need to escape, but no escapechar set") else .ok ([d.escapechar], false))
    else .ok (if c = d.quotechar ∧ d.quoting ≠ QUOTE_NONE then [c] else [], asks d c && d.quoting != QUOTE_NONE) := by
  have hs : (c = d.delimiter ∨ c = d.escapechar ∨ c = d.quotechar ∨ c = 10 ∨ c = 13 ∨
      d.lineterminator.contains c = true) ↔ special d c = true := by simp [special, or_assoc]
  unfold joinChar
  by_cases h : special d c = true
  · rw [if_pos (hs.2 h)]
    by_cases hq : d.quoting = QUOTE_NONE
    · simp [mustEscape, h, hq]
    · by_cases h1 : c = d.quotechar
      · subst h1
        cases hd : d.doublequote <;> simp [mustEscape, asks, h, hq, hd]
      · by_cases h2 : c = d.escapechar
        · simp only [if_neg hq, if_neg h1, if_pos h2]
          have : mustEscape d c = true := by simp [mustEscape, h, h1]; exact .inr h2
          simp [this]
        · have : mustEscape d c = false := by simp [mustEscape, h1, hq, h2]
          simp [this, asks, h, hq, h1, h2]
  · rw [if_neg (fun e => h (hs.1 e))]
    have h0 : special d c = false := by simpa using h
    have h1 : c ≠ d.quotechar := fun e => by simp [special, e] at h0
    simp [mustEscape, asks, h0, h1]

theorem asks_none (d : Dialect) (c : Nat) : (asks d c && d.quoting != QUOTE_NONE) = asks d c := by
  by_cases h : d.quoting = QUOTE_NONE
  · cases hs : special d c <;> simp [asks, mustEscape, h, hs]
  · simp [h]

theorem joinField_eq (d : Dialect) : ∀ (f : List Nat) (q : Bool),
    (blocked d f → joinField d f q = .error (csvErr "need to escape, but no escapechar set")) ∧
    (¬ blocked d f → joinField d f q = .ok (escaped d f, q || f.any (asks d))) := by
  intro f
  induction f with
  | nil => intro q; simp [blocked, joinField, escaped]
  | cons c cs ih =>
    intro q
    have hj := joinChar_eq d c
    rw [asks_none] at hj
    by_cases hm : mustEscape d c = true
    · have ha : asks d c = false := by simp [asks, hm]
      by_cases he : d.escapechar = NOT_SET
      · have hb : blocked d (c :: cs) := ⟨he, by simp [hm]⟩
        refine ⟨fun _ => ?_, fun h => absurd hb h⟩
        rw [if_pos hm, if_pos he] at hj
        simp [joinField, hj, bind, Except.bind]
      · have hb : ∀ l, ¬ blocked d l := fun l h => he h.1
        refine ⟨fun h => absurd h (hb _), fun _ => ?_⟩
        rw [if_pos hm, if_neg he] at hj
        simp [joinField, hj, (ih q).2 (hb _), bind, Except.bind, pure, Except.pure, escaped, hm, ha]
    · have hb : blocked d (c :: cs) ↔ blocked d cs := by simp [blocked, hm]
      rw [if_neg hm] at hj
      constructor
      · intro h
        simp [joinField, hj, (ih (q || asks d c)).1 (hb.1 h), bind, Except.bind]
      · intro h
        simp only [joinField, hj, (ih (q || asks d c)).2 (fun e => h (hb.2 e)), bind, Except.bind, pure, Except.pure]
        by_cases h1 : c = d.quotechar ∧ d.quoting ≠ QUOTE_NONE
        · obtain ⟨rfl, h2⟩ := h1
          have hm' : mustEscape d d.quotechar = false := by simpa using hm
          simp [escaped, hm', h2, Bool.or_assoc]
        · simp [escaped, hm, h1, Bool.or_assoc]

theorem wrap_small {n : Int} (h0 : 0 ≤ n) (h : n + 1 < 2 ^ 31) : cIntWrap (n + 1) = n + 1 := by
  unfold cIntWrap; omega

theorem join_proven : Join := by
  intro d buf n field q h0 h1
  have hw := wrap_small h0 h1
  have main : ¬ (field.getD [] = [] ∧ d.delimiter = 32 ∧ d.skipinitialspace = true) →
      (blocked d (field.getD []) →
        joinAppend d buf n field q = .error (csvErr "need to escape, but no escapechar set")) ∧
      (¬ blocked d (field.getD []) → joinAppend d buf n field q =
        .ok (buf ++ (if 0 < n then [d.delimiter] else []) ++ fieldText d q (field.getD []), n + 1)) := by
    intro hs
    have hs' : ¬ ((field.getD []).isEmpty = true ∧ d.delimiter = 32 ∧ d.skipinitialspace = true) := by
      simpa using hs
    constructor
    · intro hb
      unfold joinAppend
      simp only [if_neg hs', bind, Except.bind, pure, Except.pure, (joinField_eq d _ q).1 hb]
    · intro hb
      unfold joinAppend
      simp only [if_neg hs', bind, Except.bind, pure, Except.pure, (joinField_eq d _ q).2 hb, hw, fieldText, gt_iff_lt]
      cases q || (field.getD []).any (asks d) <;> simp
  refine ⟨fun hs => ⟨(main hs).1, (main hs).2, fun f hf hq hc => ?_⟩, fun e1 e2 e3 => ⟨fun h => ?_, fun h => ?_⟩⟩
  · subst hf hq
    have m0 : ∀ c ∈ f, mustEscape d c = false := fun c h => by simp [mustEscape, hc c h]
    have a0 : ∀ c ∈ f, asks d c = false := fun c h => by simp [asks, hc c h]
    have q0 : ∀ c ∈ f, c ≠ d.quotechar := fun c h e => by have := hc c h; simp [special, e] at this
    have hb : ¬ blocked d f := by
      rintro ⟨_, h⟩
      obtain ⟨c, h1, h2⟩ := List.any_eq_true.1 h
      rw [m0 c h1] at h2; cases h2
    have ht : fieldText d false f = f := by
      have : f.any (asks d) = false := List.any_eq_false.2 fun c h => by simp [a0 c h]
      simp only [fieldText, this, Bool.or_self, Bool.false_eq_true, if_false, escaped]
      clear hs main hb this a0 hc
      induction f with
      | nil => rfl
      | cons c cs ih =>
        rw [List.flatMap_cons, ih (fun x h => m0 x (by simp [h])) (fun x h => q0 x (by simp [h]))]
        simp [m0 c (by simp), q0 c (by simp)]
    have := (main hs).2 hb
    simpa [ht] using this
  · unfold joinAppend
    simp [e1, e2, e3, h, bind, Except.bind]
  · unfold joinAppend
    simp only [e1, e2, e3, List.isEmpty_nil, and_self, if_true, if_neg h, bind, Except.bind, pure, Except.pure,
      joinField, hw, gt_iff_lt]
    simp

/-- The text of the fields with a delimiter between them. -/
def rowText (d : Dialect) (q : Bool) : List (List Nat) → List Nat
  | [] => []
  | f :: fs => fieldText d q f ++ fs.flatMap fun g => d.delimiter :: fieldText d q g

/-- Whether the quoting style quotes every `str`. -/
def quotesStr (d : Dialect) : Bool := d.quoting != QUOTE_MINIMAL && d.quoting != QUOTE_NONE

/-- `writerow(row)` for a row of strings on a writer whose `write` returns. -/
def WriterowOf (w : Dialect → Nat → WCtx → Obj → WCtx × Py Obj) : Prop :=
  ∀ (d : Dialect) (row : List (List Nat)) (c : WCtx) (fuel : Nat), Accepted d → c.calls = [] →
    ¬ (d.delimiter = 32 ∧ d.skipinitialspace = true) → row.length + 1 < 2 ^ 31 → row.length + 4 ≤ fuel →
    ((∃ f ∈ row, blocked d f) → ∃ c', w d fuel c (rowObj row) =
      (c', .error (csvErr "need to escape, but no escapechar set")) ∧ c'.written = c.written) ∧
    ((∀ f ∈ row, ¬ blocked d f) →
      (row ≠ [[]] ∨ quotesStr d = true → ∃ c', w d fuel c (rowObj row) = (c', .ok .none) ∧
        c'.written = c.written ++ [rowText d (quotesStr d) row ++ d.lineterminator]) ∧
      (row = [[]] → d.quoting = QUOTE_MINIMAL → ∃ c', w d fuel c (rowObj row) = (c', .ok .none) ∧
        c'.written = c.written ++ [[d.quotechar, d.quotechar] ++ d.lineterminator]) ∧
      (row = [[]] → d.quoting = QUOTE_NONE → ∃ c', w d fuel c (rowObj row) =
        (c', .error (csvErr "single empty field record must be quoted")) ∧ c'.written = c.written))

def Writerow : Prop := WriterowOf writerowM

theorem quoted_eq {d : Dialect} (h : 0 ≤ d.quoting ∧ d.quoting ≤ 5) (f : List Nat) :
    initialQuoted d (.str f) = quotesStr d := by
  have : d.quoting = 0 ∨ d.quoting = 1 ∨ d.quoting = 2 ∨ d.quoting = 3 ∨ d.quoting = 4 ∨ d.quoting = 5 := by omega
  rcases this with h | h | h | h | h | h <;>
    simp [initialQuoted, quotesStr, h, QUOTE_MINIMAL, QUOTE_ALL, QUOTE_NONNUMERIC, QUOTE_NONE, QUOTE_STRINGS,
      QUOTE_NOTNULL, Obj.isNumber, Obj.asStr]

/-- The text that `row` adds to a record of `n` fields. -/
def added (d : Dialect) (n : Int) (row : List (List Nat)) : List Nat :=
  if 0 < n then row.flatMap fun g => d.delimiter :: fieldText d (quotesStr d) g else rowText d (quotesStr d) row

/-- The fields after the first `n > 0`, or from the first. -/
theorem fields_text {d : Dialect} (hv : 0 ≤ d.quoting ∧ d.quoting ≤ 5)
    (hs : ¬ (d.delimiter = 32 ∧ d.skipinitialspace = true)) : ∀ (row : List (List Nat)) (c : WCtx) (fuel : Nat) (nf : Bool),
    0 ≤ c.numFields → c.numFields + row.length + 1 < 2 ^ 31 → row.length + 1 ≤ fuel →
    ((∃ f ∈ row, blocked d f) → ∃ c', fieldLoop d fuel c (row.map fun f => .ret (.str f)) nf =
      (c', .error (csvErr "need to escape, but no escapechar set")) ∧ c'.written = c.written) ∧
    ((∀ f ∈ row, ¬ blocked d f) → fieldLoop d fuel c (row.map fun f => .ret (.str f)) nf =
      ({ c with buf := c.buf ++ added d c.numFields row, numFields := c.numFields + row.length },
        .ok (if row = [] then nf else false))) := by
  intro row
  induction row with
  | nil =>
    intro c fuel nf h0 h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    refine ⟨fun ⟨f, hf, _⟩ => absurd hf (by simp), fun _ => ?_⟩
    simp [fieldLoop, rowText, added]
  | cons f fs ih =>
    intro c fuel nf h0 h1 h2
    simp only [List.length_cons] at h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨j1, j2, _⟩ := (join_proven d c.buf c.numFields (some f) (quotesStr d) h0 (by omega)).1
      (fun h => hs h.2)
    simp only [Option.getD_some] at j1 j2
    by_cases hb : blocked d f
    · refine ⟨fun _ => ⟨c, ?_, rfl⟩, fun h => absurd hb (h f (by simp))⟩
      simp only [List.map_cons, fieldLoop, Obj.asStr, quoted_eq hv, j1 hb]
    · have j := j2 hb
      obtain ⟨i1, i2⟩ := ih (WCtx.mk
        (c.buf ++ (if 0 < c.numFields then [d.delimiter] else []) ++ fieldText d (quotesStr d) f)
        (c.numFields + 1) c.written c.calls) k false (by dsimp only; omega) (by dsimp only; omega) (by omega)
      have hn : (Obj.str f).isNone = false := rfl
      constructor
      · rintro ⟨x, hx, hxb⟩
        have hx' : x ∈ fs := by
          rcases List.mem_cons.1 hx with rfl | h
          · exact absurd hxb hb
          · exact h
        obtain ⟨c', r1, r2⟩ := i1 ⟨x, hx', hxb⟩
        refine ⟨c', ?_, r2⟩
        simp only [List.map_cons, fieldLoop, Obj.asStr, quoted_eq hv, j, hn]
        exact r1
      · intro h
        have r := i2 fun x hx => h x (by simp [hx])
        simp only [List.map_cons, fieldLoop, Obj.asStr, quoted_eq hv, j, hn]
        rw [r]
        have hpos : 0 < c.numFields + 1 := by omega
        simp only [added, hpos, if_true, List.length_cons, Prod.mk.injEq, WCtx.mk.injEq, and_true, true_and]
        refine ⟨⟨?_, by omega⟩, by simp⟩
        by_cases hp : 0 < c.numFields <;> simp [hp, rowText, added]

theorem escaped_nil {d : Dialect} {f : List Nat} (h : escaped d f = []) : f = [] := by
  cases f with
  | nil => rfl
  | cons c cs =>
    simp only [escaped, List.flatMap_cons, List.append_eq_nil_iff] at h
    have := h.1
    split at this
    · cases this
    · split at this <;> cases this

theorem rowText_nil {d : Dialect} {q : Bool} {row : List (List Nat)} (h : rowText d q row = []) (hr : row ≠ []) :
    row = [[]] ∧ q = false := by
  cases row with
  | nil => exact absurd rfl hr
  | cons f fs =>
    simp only [rowText, List.append_eq_nil_iff] at h
    obtain ⟨h1, h2⟩ := h
    have hf : fs = [] := by
      cases fs with
      | nil => rfl
      | cons g gs => simp at h2
    unfold fieldText at h1
    split at h1
    · simp at h1
    · next hq =>
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hq
      exact ⟨by rw [hf, escaped_nil h1], hq.1⟩

theorem writerow_proven : Writerow := by
  intro d row c fuel hd hc hs hl hf
  have hv : 0 ≤ d.quoting ∧ d.quoting ≤ 5 := by
    obtain ⟨⟨a, ha⟩, _⟩ := hd
    exact (dialectValid_proven a d ha).1
  obtain ⟨k, rfl⟩ : ∃ k, fuel = k + 3 := ⟨fuel - 3, by omega⟩
  obtain ⟨r1, r2⟩ := fields_text hv hs row { c with buf := [], numFields := 0 } (k + 2) false (Int.le_refl 0)
    (by dsimp only; omega) (by omega)
  have hi : (rowObj row).getIter = .ok (row.map fun f => .ret (.str f)) := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨c', a1, a2⟩ := r1 h
    exact ⟨c', by simp only [writerowM, hi, a1], a2⟩
  · have a := r2 h
    simp only [added, Int.lt_irrefl, if_false, List.nil_append, Int.zero_add] at a
    have hw : writerowM d (k + 3) c (rowObj row) = finishRow d (k + 2)
        { c with buf := rowText d (quotesStr d) row, numFields := (row.length : Int) } (if row = [] then false else false) := by
      simp only [writerowM, hi, a]
    simp only [ite_self] at hw
    refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
    · have hne : ¬ ((row.length : Int) > 0 ∧ (rowText d (quotesStr d) row).isEmpty = true) := by
        rintro ⟨b1, b2⟩
        have hr : row ≠ [] := by rintro rfl; simp at b1
        obtain ⟨b3, b4⟩ := rowText_nil (List.isEmpty_iff.1 b2) hr
        rcases h1 with h1 | h1
        · exact h1 b3
        · rw [b4] at h1; cases h1
      refine ⟨{ c with buf := rowText d (quotesStr d) row ++ d.lineterminator, numFields := (row.length : Int), written := c.written ++ [rowText d (quotesStr d) row ++ d.lineterminator] }, ?_, rfl⟩
      rw [hw]
      simp only [finishRow, if_neg hne, callWrite, hc]
    · subst h1
      have e0 : rowText d (quotesStr d) [[]] = [] := by
        simp [rowText, fieldText, escaped, quotesStr, h2]
      have hj := ((join_proven d [] 0 Option.none true (by decide) (by decide)).1 (fun h => hs h.2)).2.1
        (by simp [blocked])
      have hj : joinAppend d [] 0 Option.none true = .ok ([d.quotechar, d.quotechar], 1) := by
        rw [hj]; simp [fieldText, escaped]
      refine ⟨{ c with buf := [d.quotechar, d.quotechar] ++ d.lineterminator, numFields := 1, written := c.written ++ [[d.quotechar, d.quotechar] ++ d.lineterminator] }, ?_, rfl⟩
      rw [hw, e0]
      simp only [finishRow, List.length_cons, List.length_nil, h2]
      simp [hj, callWrite, hc, QUOTE_MINIMAL, QUOTE_NONE]
    · subst h1
      have e0 : rowText d (quotesStr d) [[]] = [] := by
        simp [rowText, fieldText, escaped, quotesStr, h2]
      refine ⟨{ c with buf := [], numFields := 1 }, ?_, rfl⟩
      rw [hw, e0]
      simp [finishRow, h2]

/-! ## Wrong functions -/

/-- `excel`, and variants of it. -/
def noQuotes : Dialect := ⟨true, false, false, QUOTE_NONE, 44, 34, 92, [13, 10]⟩
def noQuotesNoEsc : Dialect := ⟨true, false, false, QUOTE_NONE, 44, 34, NOT_SET, [13, 10]⟩
def strictD : Dialect := { excel with strict := true }
def skipD : Dialect := { excel with skipinitialspace := true }

instance (d : Dialect) (t : List Nat) : Decidable (Inner d t) := by unfold Inner; infer_instance
instance (d : Dialect) (t : List Nat) : Decidable (blocked d t) := by unfold blocked; infer_instance

theorem ok_excel : Accepted excel := ⟨⟨{}, rfl⟩, by decide, by decide, by decide⟩
theorem ok_noQuotes : Accepted noQuotes :=
  ⟨⟨{ quoting := some (.int 3), escapechar := some (.str [92]) }, rfl⟩, by decide, by decide, by decide⟩
theorem ok_noQuotesNoEsc : Accepted noQuotesNoEsc := ⟨⟨{ quoting := some (.int 3) }, rfl⟩, by decide, by decide, by decide⟩
theorem ok_strict : Accepted strictD := ⟨⟨{ strict := some (.bool true) }, rfl⟩, by decide, by decide, by decide⟩
theorem ok_skip : Accepted skipD := ⟨⟨{ skipinitialspace := some (.bool true) }, rfl⟩, by decide, by decide, by decide⟩

/-- The escape character kept in the field (the review's ESCAPED_CHAR). -/
theorem keepsEscape_wrong : ¬ StepsOf (fun d lim s c => if s.state = .ESCAPED_CHAR ∧ isNl c = false ∧ c ≠ EOL then
    .ok { s with field := s.field ++ [d.escapechar, c], state := .IN_FIELD } else parseProcessChar d lim s c) :=
  fun h => absurd (((h noQuotes 10 { state := .ESCAPED_CHAR } 44 ok_noQuotes).1 rfl).2.2 (by decide) (by decide)).1
    (by decide +kernel)
/-- `strict` ignored. -/
theorem lax_wrong : ¬ StepsOf (fun d => parseProcessChar { d with strict := false }) :=
  fun h => absurd ((((h strictD 10 { state := .QUOTE_IN_QUOTED_FIELD } 97 ok_strict).2.2.2.1 rfl (by decide)).2.2.2.2
    (by decide) (by decide) (by decide) (by decide)).2 rfl) (by decide +kernel)
/-- `strict` for everyone. -/
theorem alwaysStrict_wrong : ¬ StepsOf (fun d => parseProcessChar { d with strict := true }) :=
  fun h => absurd ((((h excel 10 { state := .QUOTE_IN_QUOTED_FIELD } 97 ok_excel).2.2.2.1 rfl (by decide)).2.2.2.2
    (by decide) (by decide) (by decide) (by decide)).1 rfl).1 (by decide +kernel)
/-- `skipinitialspace` ignored. -/
theorem noSkip_wrong : ¬ StepsOf (fun d => parseProcessChar { d with skipinitialspace := false }) :=
  fun h => absurd (((h skipD 10 { state := .START_FIELD } 32 ok_skip).2.2.2.2.1 (.inl rfl)).2.2.2.2.1 rfl rfl)
    (by decide +kernel)
/-- `skipinitialspace` that also drops spaces inside a field. -/
theorem skipsAll_wrong : ¬ StepsOf (fun d lim s c => if c = 32 ∧ d.skipinitialspace = true ∧ s.state = .IN_FIELD then .ok s
    else parseProcessChar d lim s c) :=
  fun h => absurd (((h skipD 10 { state := .IN_FIELD } 32 ok_skip).2.2.2.2.2.2.1 (.inl rfl)).2.2.2.2
    ⟨by decide, by decide, by decide, by decide⟩).1 (by decide +kernel)
/-- A quote character that opens quotes under `QUOTE_NONE` too. -/
theorem quoteNone_wrong : ¬ StepsOf (fun d lim s c => if c = d.quotechar ∧ s.state = .START_FIELD then
    .ok { s with unquoted := false, state := .IN_QUOTED_FIELD } else parseProcessChar d lim s c) :=
  fun h => absurd ((((h noQuotes 10 { state := .START_FIELD } 34 ok_noQuotes).2.2.2.2.1 (.inl rfl)).2.2.2.2.2.2
    ⟨by decide, by decide, by decide, by decide⟩ (fun _ => rfl) (by decide)).1 (by decide)) (by decide +kernel)

/-- A reader that gives the row after one item (the review's). -/
theorem oneLine_wrong : ¬ SpansOf (fun d fuel c => match c.acts with
    | .ret (.str l) :: r => ({ c with acts := r },
        .ok (some ((parseSaveField d (parseLine d c.limit (parseReset c.s) l).1).toOption.map (·.fields) |>.getD [])))
    | _ => readerNext d fuel c) := fun h => by
  obtain ⟨c', h1, _⟩ := (h excel [97] [] [98] [] [] {} 0 10 5 ok_excel (by decide) (by decide +kernel)
    (by simp) (by decide +kernel) (by decide) (by decide) (by decide)).1
  have := congrArg (fun r => r.2) h1
  revert this
  change ¬ _ = (Except.ok (some [Field.str [97, 98]]) : Py (Option (List Field)))
  decide +kernel
/-- A newline put between the items. -/
theorem addsNewline_wrong : ¬ SpansOf (fun d fuel c => readerNext d fuel { c with acts := c.acts.flatMap fun a =>
    match a with | .ret (.str l) => if l.head? = some d.quotechar then [.ret (.str (l ++ [10]))] else [a] | a => [a] }) :=
  fun h => by
    have := (h excel [97] [[98]] [] [] [] {} 0 10 6 ok_excel (by decide) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide)).2.1 rfl
    exact absurd this (by decide +kernel)
/-- The unfinished field dropped at the end of the input. -/
theorem dropsRest_wrong : ¬ SpansOf (fun d fuel c => match c.acts.getLast? with
    | some (.ret (.str l)) => if l.contains d.quotechar ∧ c.acts.length = 1 ∧ d.strict = false then (c, .ok Option.none)
        else readerNext d fuel c
    | _ => readerNext d fuel c) :=
  fun h => by
    have := (h excel [97] [] [] [] [] {} 0 10 5 ok_excel (by decide) (by decide +kernel)
      (by simp) (by decide +kernel) (by decide) (by decide) (by decide)).2.1 rfl
    exact absurd this (by decide +kernel)

/-- Quotes round every field (the review's). -/
theorem quotesAll_wrong : ¬ JoinOf (fun d b n f _ => joinAppend d b n f true) :=
  fun h => absurd (((h excel [] 0 (some [97]) false (by decide) (by decide)).1 (by decide)).2.2 [97] rfl rfl
    (by decide)) (by decide +kernel)
/-- No escape error: the character written as it is. -/
theorem noEscapeError_wrong : ¬ JoinOf (fun d b n f q => match joinAppend d b n f q with
    | .error _ => .ok (b ++ f.getD [], n + 1) | r => r) :=
  fun h => absurd (((h noQuotesNoEsc [] 0 (some [44]) false (by decide) (by decide)).1 (by decide)).1
    ⟨rfl, by decide⟩) (by decide +kernel)
/-- A quote escaped although `doublequote` is on. -/
theorem escapesQuote_wrong : ¬ JoinOf (fun d => joinAppend { d with doublequote := false }) :=
  fun h => absurd (((h excel [] 0 (some [34]) false (by decide) (by decide)).1 (by decide)).2.1
    (by decide +kernel)) (by decide +kernel)
/-- No delimiter. -/
theorem noDelimiter_wrong : ¬ JoinOf (fun d b n f q => (joinAppend d b 0 f q).map fun r => (r.1, n + 1)) :=
  fun h => absurd (((h excel [97] 1 (some [98]) false (by decide) (by decide)).1 (by decide)).2.2 [98] rfl rfl
    (by decide)) (by decide +kernel)

/-- A writer that always raises (the review's). -/
theorem raises_wrong : ¬ WriterowOf (fun _ _ c _ => (c, .error (csvErr "need to escape, but no escapechar set"))) := fun h => by
  obtain ⟨_, h1, _⟩ := ((h excel [[97]] {} 5 ok_excel rfl (by decide) (by decide) (by decide)).2 (by decide +kernel)).1
    (.inl (by decide))
  exact absurd (congrArg Prod.snd h1) (by simp)
/-- An empty line for a row of one empty field. -/
theorem emptyLine_wrong : ¬ WriterowOf (fun d fuel c o => match writerowM d fuel c o with
    | (c', .ok r) => ({ c' with written := c'.written.map fun t => if t = [34, 34, 13, 10] then [13, 10] else t }, .ok r)
    | r => r) := fun h => by
  obtain ⟨c', h1, h2⟩ := ((h excel [[]] {} 5 ok_excel rfl (by decide) (by decide) (by decide)).2 (by decide +kernel)).2.1
    rfl rfl
  have := congrArg (fun r => r.1.written) h1
  change _ = c'.written at this
  rw [h2] at this
  exact absurd this (by decide +kernel)
/-- No line terminator. -/
theorem noTerminator_wrong : ¬ WriterowOf (fun d => writerowM { d with lineterminator := [] }) := fun h => by
  obtain ⟨c', h1, h2⟩ := ((h excel [[97]] {} 5 ok_excel rfl (by decide) (by decide) (by decide)).2 (by decide +kernel)).1
    (.inl (by decide))
  have := congrArg (fun r => r.1.written) h1
  change _ = c'.written at this
  rw [h2] at this
  exact absurd this (by decide +kernel)

end PyLean.TextLibs.Csv.Mend
