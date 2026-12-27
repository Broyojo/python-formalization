import PyLean.PyGrammar.Support.Cookie

/-! `Parser/lexer/state.c`: `_PyTokenizer_tok_new`, `_PyToken_Init` and the two functions that fill a token. -/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK)

/-! ### `_PyTokenizer_tok_new` -/

/-- `tokenizer_mode`, `Parser/lexer/state.h:48-72`; pointers are numbers, 0 for `NULL`. -/
structure RawMode where
  kind : Int
  curlyDepth : Int
  curlyExprStart : Int
  quote : Int
  quoteSize : Int
  raw : Int
  start : Int
  multiLineStart : Int
  firstLine : Int
  startOffset : Int
  multiLineStartOffset : Int
  lastExprStart : Int
  lastExprStartOffset : Int
  inDebug : Int
  inFormatSpec : Int
  stringKind : Int
  deriving DecidableEq

/-- All of `struct tok_state`, `Parser/lexer/state.h:75-142`, of a release build, as memory: pointers are numbers, 0 for `NULL`. -/
structure Raw where
  buf : Int
  cur : Int
  inp : Int
  fpInteractive : Int
  interactiveSrcStart : Int
  interactiveSrcEnd : Int
  stop : Int
  start : Int
  done : Int
  fp : Int
  tabsize : Int
  indent : Int
  indstack : Nat → Int
  atbol : Int
  pendin : Int
  prompt : Int
  nextprompt : Int
  lineno : Int
  firstLineno : Int
  startingCol : Int
  col : Int
  level : Int
  parenstack : Nat → Int
  parenlinenostack : Nat → Int
  parencolstack : Nat → Int
  filename : Int
  module : Int
  altindstack : Nat → Int
  decodingState : Int
  decodingErred : Int
  encoding : Int
  contLine : Int
  lineStart : Int
  multiLineStart : Int
  decodingReadline : Int
  decodingBuffer : Int
  readline : Int
  enc : Int
  str : Int
  input : Int
  typeComments : Int
  interactiveUnderflow : Int
  underflow : Int
  reportWarnings : Int
  modeStack : Nat → RawMode
  modeIndex : Int
  extraTokens : Int
  commentNewline : Int
  implicitNewline : Int
  barryAsBdfl : Int

/-- `PyMem_Malloc` or `PyMem_Calloc`: `none` is `NULL`. -/
abbrev Alloc := Option Raw

def set0 {α : Type} (f : Nat → α) (v : α) : Nat → α := fun i => if i = 0 then v else f i

/-- The assignments of `Parser/lexer/state.c:23-62`, in order, on memory with any contents. -/
def fill (t : Raw) : Raw :=
  let t := { t with inp := 0, cur := 0, buf := 0 }
  let t := { t with fpInteractive := 0 }
  let t := { t with interactiveSrcStart := 0 }
  let t := { t with interactiveSrcEnd := 0 }
  let t := { t with start := 0 }
  let t := { t with stop := 0 }
  let t := { t with done := E_OK }
  let t := { t with fp := 0 }
  let t := { t with input := 0 }
  let t := { t with tabsize := 8 }
  let t := { t with indent := 0 }
  let t := { t with indstack := set0 t.indstack 0 }
  let t := { t with atbol := 1 }
  let t := { t with pendin := 0 }
  let t := { t with nextprompt := 0, prompt := 0 }
  let t := { t with lineno := 0 }
  let t := { t with startingCol := -1 }
  let t := { t with col := -1 }
  let t := { t with level := 0 }
  let t := { t with altindstack := set0 t.altindstack 0 }
  let t := { t with decodingState := 0 }
  let t := { t with decodingErred := 0 }
  let t := { t with enc := 0 }
  let t := { t with encoding := 0 }
  let t := { t with contLine := 0 }
  let t := { t with filename := 0 }
  let t := { t with module := 0 }
  let t := { t with decodingReadline := 0 }
  let t := { t with decodingBuffer := 0 }
  let t := { t with readline := 0 }
  let t := { t with typeComments := 0 }
  let t := { t with interactiveUnderflow := 0 }
  let t := { t with underflow := 0 }
  let t := { t with str := 0 }
  let t := { t with reportWarnings := 1 }
  let t := { t with extraTokens := 0 }
  let t := { t with commentNewline := 0 }
  let t := { t with implicitNewline := 0 }
  let t := { t with modeStack := set0 t.modeStack ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ }
  { t with modeIndex := 0 }

def zeroMode : RawMode := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- What `calloc` gives: every byte 0. -/
def zeroRaw : Raw :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0, 0, 0, fun _ => 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, fun _ => zeroMode, 0, 0, 0, 0, 0⟩

def noMemory : Exn := ⟨["MemoryError", "Exception", "BaseException", "object"], "", none⟩

/-- `_PyTokenizer_tok_new`, `Parser/lexer/state.c:12-67`; `calloc` is a function of whether there is memory. -/
def tokNew (room : Bool) (err : Option Exn) : Option Raw × Option Exn :=
  let tok : Alloc := if room then some zeroRaw else none
  match tok with
  | none => (none, some noMemory)
  | some t => (some (fill t), err)

/-- What the lexer relies on when it reads its first token (`Parser/lexer/state.h:76, :90-93`): the pointers are equal (`NULL`), so the first
`tok_nextc` calls `underflow`; the bottom of both indentation stacks is column 0; no bracket and no f-string is open; the lexer is at the
beginning of a line in its regular mode; no file, no prompt, no encoding, no name; no error so far. -/
def Fresh (t : Raw) : Prop :=
  (t.buf = 0 ∧ t.cur = 0 ∧ t.inp = 0 ∧ t.stop = 0 ∧ t.start = 0 ∧ t.lineStart = 0 ∧ t.multiLineStart = 0 ∧ t.str = 0 ∧ t.input = 0) ∧
  (t.done = 10 ∧ t.decodingErred = 0 ∧ t.decodingState = 0 ∧ t.encoding = 0 ∧ t.enc = 0 ∧ t.contLine = 0) ∧
  (t.tabsize = 8 ∧ t.indent = 0 ∧ t.indstack 0 = 0 ∧ t.altindstack 0 = 0 ∧ t.atbol = 1 ∧ t.pendin = 0) ∧
  (t.lineno = 0 ∧ t.firstLineno = 0 ∧ t.startingCol = -1 ∧ t.col = -1 ∧ t.level = 0) ∧
  (t.fp = 0 ∧ t.fpInteractive = 0 ∧ t.interactiveSrcStart = 0 ∧ t.interactiveSrcEnd = 0 ∧ t.prompt = 0 ∧ t.nextprompt = 0 ∧
    t.interactiveUnderflow = 0 ∧ t.underflow = 0 ∧ t.readline = 0 ∧ t.decodingReadline = 0 ∧ t.decodingBuffer = 0) ∧
  (t.filename = 0 ∧ t.module = 0 ∧ t.typeComments = 0 ∧ t.reportWarnings = 1 ∧ t.barryAsBdfl = 0) ∧
  (t.modeIndex = 0 ∧ t.modeStack 0 = zeroMode ∧ t.extraTokens = 0 ∧ t.commentNewline = 0 ∧ t.implicitNewline = 0) ∧
  ∀ i, t.indstack i = 0 ∧ t.altindstack i = 0 ∧ t.parenstack i = 0 ∧ t.parenlinenostack i = 0 ∧ t.parencolstack i = 0 ∧
    t.modeStack i = zeroMode

abbrev NewFn := Bool → Option Exn → Option Raw × Option Exn

/-- Without memory: `NULL` and `MemoryError`. Else a fresh state, and the exception that is set, if any, stays. -/
def NewIs (f : NewFn) : Prop := ∀ e, f false e = (none, some noMemory) ∧ (f true e).2 = e ∧ ∃ t, (f true e).1 = some t ∧ Fresh t

theorem fresh_unique {a b : Raw} (ha : Fresh a) (hb : Fresh b) : a = b := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩, ⟨a10, a11, a12, a13, a14, a15⟩, ⟨a16, a17, -, -, a20, a21⟩, ⟨a22, a23, a24, a25, a26⟩,
    ⟨a27, a28, a29, a30, a31, a32, a33, a34, a35, a36, a37⟩, ⟨a38, a39, a40, a41, a42⟩, ⟨a43, -, a45, a46, a47⟩, ha⟩ := ha
  obtain ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩, ⟨b10, b11, b12, b13, b14, b15⟩, ⟨b16, b17, -, -, b20, b21⟩, ⟨b22, b23, b24, b25, b26⟩,
    ⟨b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37⟩, ⟨b38, b39, b40, b41, b42⟩, ⟨b43, -, b45, b46, b47⟩, hb⟩ := hb
  cases a; cases b
  simp only at *
  subst_vars
  simp only [Raw.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> funext i <;> simp [ha i, hb i]

/-- Wrong: `malloc`, whose memory holds anything; here ones. -/
def newMalloc : NewFn := fun room e =>
  if room then (some (fill { zeroRaw with lineStart := 1, barryAsBdfl := 1, indstack := fun _ => 1 }), e) else (none, some noMemory)
/-- Wrong: no exception without memory. -/
def newSilent : NewFn := fun room e => if room then tokNew true e else (none, e)
/-- Wrong: not at the beginning of a line, so that a first indented line is no error. -/
def newMid : NewFn := fun room e => ((tokNew room e).1.map fun t => { t with atbol := 0 }, (tokNew room e).2)
/-- Wrong: columns count from 0. -/
def newCol : NewFn := fun room e => ((tokNew room e).1.map fun t => { t with col := 0 }, (tokNew room e).2)

def NewLaw : Prop :=
  NewIs tokNew ∧ (∀ g, NewIs g → g = tokNew) ∧ ¬ NewIs newMalloc ∧ ¬ NewIs newSilent ∧ ¬ NewIs newMid ∧ ¬ NewIs newCol

theorem new_is : NewIs tokNew := by
  refine fun e => ⟨rfl, rfl, _, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun i => ?_⟩
  by_cases h : i = 0 <;> simp [fill, zeroRaw, set0, h, zeroMode]

theorem newLaw_proven : NewLaw := by
  refine ⟨new_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · funext room e
    obtain ⟨a1, a2, t, a3, a4⟩ := h e
    obtain ⟨b1, b2, u, b3, b4⟩ := new_is e
    cases room with
    | false => rw [a1, b1]
    | true => exact Prod.ext (by rw [a3, b3, fresh_unique a4 b4]) (by rw [a2, b2])
  · obtain ⟨-, -, t, a, b⟩ := h none
    obtain rfl := Option.some.inj a
    exact absurd b.1.2.2.2.2.2.1 (by decide)
  · exact absurd (h none).1 (by simp [newSilent])
  · obtain ⟨-, -, t, a, b⟩ := h none
    obtain rfl := Option.some.inj a
    exact absurd b.2.2.1.2.2.2.2.1 (by decide)
  · obtain ⟨-, -, t, a, b⟩ := h none
    obtain rfl := Option.some.inj a
    exact absurd b.2.2.2.1.2.2.2.1 (by decide)

/-! ### Tokens -/

/-- `_PyToken_Init`: the only pointer that is owned is `NULL` after it, so that `_PyToken_Free` is right whatever happens next, and the
rest of the memory is not touched. -/
def InitIs (f : CToken → CToken) : Prop := ∀ t, (f t).metadata = none ∧ ∀ m, { f t with metadata := m } = { t with metadata := m }

abbrev SetupFn := Tok → CToken → Int → Option Nat → Option Nat → Int × CToken
abbrev TypeFn := Tok → CToken → Int → Int → Int → Option Nat → Option Nat → Int × CToken

/-- `_PyLexer_token_setup`: the type goes through. The token gets the bracket depth and ends on the current line; it starts there too,
except a string or the middle of an f- or t-string, which starts on the first line of the string. Its columns are the bytes counted
since the line began, and -1 if it has no text. `metadata` stays. Nothing of the old contents of `t` is left but that. -/
def SetupIs (f : SetupFn) : Prop := ∀ s t type a b,
  let lit := type = 3 ∨ type = 60 ∨ type = 63
  let text := a.isSome ∧ b.isSome
  (f s t type a b).1 = type ∧ (f s t type a b).2.metadata = t.metadata ∧ (f s t type a b).2.start = a ∧ (f s t type a b).2.stop = b ∧
  (f s t type a b).2.level = s.level ∧ (f s t type a b).2.endLineno = s.lineno ∧
  (lit → (f s t type a b).2.lineno = s.firstLineno) ∧ (¬ lit → (f s t type a b).2.lineno = s.lineno) ∧
  (text → (f s t type a b).2.col = s.startingCol ∧ (f s t type a b).2.endCol = s.col) ∧
  (¬ text → (f s t type a b).2.col = -1 ∧ (f s t type a b).2.endCol = -1)

/-- `_PyLexer_type_comment_token_setup`: the same, on the current line, with the columns that the caller gives. -/
def TypeIs (f : TypeFn) : Prop := ∀ s t type c e a b,
  f s t type c e a b = (type, ⟨s.level, s.lineno, c, s.lineno, e, a, b, t.metadata⟩)

/-- Wrong: a string starts on the line where it ends. -/
def setupLine : SetupFn := fun s t type a b => let r := tokenSetup s t type a b; (r.1, { r.2 with lineno := s.lineno })
/-- Wrong: columns also for a token without text. -/
def setupCols : SetupFn := fun s t type a b => let r := tokenSetup s t type a b; (r.1, { r.2 with col := s.startingCol, endCol := s.col })
/-- Wrong: the metadata is dropped. -/
def setupMeta : SetupFn := fun s t type a b => tokenSetup s (tokenInit t) type a b

def exToken : CToken := ⟨7, 7, 7, 7, 7, some 7, some 7, some 7⟩

def TokenLaw : Prop :=
  (InitIs tokenInit ∧ (∀ g, InitIs g → g = tokenInit) ∧ ¬ InitIs (fun t => t) ∧ ¬ InitIs (fun _ => ⟨0, 0, 0, 0, 0, none, none, none⟩) ∧
    ¬ InitIs (fun t => { t with start := none, metadata := none })) ∧
  (SetupIs tokenSetup ∧ (∀ g, SetupIs g → g = tokenSetup) ∧ ¬ SetupIs setupLine ∧ ¬ SetupIs setupCols ∧ ¬ SetupIs setupMeta) ∧
  (TypeIs typeCommentSetup ∧ (∀ g, TypeIs g → g = typeCommentSetup) ∧ ¬ TypeIs (fun s t type _ _ a b => tokenSetup s t type a b) ∧
    ¬ TypeIs (fun s t type c e a b => typeCommentSetup s t type e c a b) ∧
    ¬ TypeIs (fun s t type c e a b => typeCommentSetup { s with lineno := s.firstLineno } t type c e a b)) ∧
  ∀ s t u type c e a b, tokenSetup s (tokenInit t) type a b = tokenSetup s (tokenInit u) type a b ∧
    typeCommentSetup s (tokenInit t) type c e a b = typeCommentSetup s (tokenInit u) type c e a b

theorem setup_is : SetupIs tokenSetup := by
  intro s t type a b
  have hl : isStringLit type = true ↔ (type = 3 ∨ type = 60 ∨ type = 63) := by
    simp only [isStringLit, Bool.or_eq_true, decide_eq_true_eq, or_assoc]; exact Iff.rfl
  by_cases h : isStringLit type = true
  · cases a <;> cases b <;> simp [tokenSetup, h, hl.1 h]
  · have h' : ¬ (type = 3 ∨ type = 60 ∨ type = 63) := fun k => h (hl.2 k)
    cases a <;> cases b <;> simp [tokenSetup, h, h']

theorem tokenLaw_proven : TokenLaw := by
  refine ⟨⟨fun t => ⟨rfl, fun _ => rfl⟩, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ⟨setup_is, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    ⟨fun _ _ _ _ _ _ _ => rfl, fun g h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun s t u type c e a b => ⟨?_, rfl⟩⟩
  · funext t
    have := (h t).2 none
    have e := (h t).1
    rw [← e] at this
    exact this.trans (by rw [e]; rfl)
  · exact absurd (h exToken).1 (by decide)
  · exact absurd ((h exToken).2 none) (by decide)
  · exact absurd ((h exToken).2 none) (by decide)
  · funext s t type a b
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := h s t type a b
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := setup_is s t type a b
    refine Prod.ext (by rw [a1, b1]) ?_
    have hline : (g s t type a b).2.lineno = (tokenSetup s t type a b).2.lineno := by
      by_cases h : type = 3 ∨ type = 60 ∨ type = 63
      · rw [a7 h, b7 h]
      · rw [a8 h, b8 h]
    have hcol : (g s t type a b).2.col = (tokenSetup s t type a b).2.col ∧ (g s t type a b).2.endCol = (tokenSetup s t type a b).2.endCol := by
      by_cases h : a.isSome ∧ b.isSome
      · rw [(a9 h).1, (b9 h).1, (a9 h).2, (b9 h).2]; exact ⟨rfl, rfl⟩
      · rw [(a10 h).1, (b10 h).1, (a10 h).2, (b10 h).2]; exact ⟨rfl, rfl⟩
    generalize hx : (g s t type a b).2 = x at *
    generalize hy : (tokenSetup s t type a b).2 = y at *
    cases x; cases y; simp_all
  · exact absurd ((h { firstLineno := 1, lineno := 2 } exToken 3 none none).2.2.2.2.2.2.1 (.inl rfl)) (by decide)
  · exact absurd ((h { startingCol := 1 } exToken 3 none none).2.2.2.2.2.2.2.2.2 (by simp)).1 (by decide)
  · exact absurd (h {} exToken 3 none none).2.1 (by decide)
  · funext s t type c e a b; rw [h]; rfl
  · exact absurd (congrArg (fun r => r.2.col) (h {} exToken 1 5 6 none none)) (by decide)
  · exact absurd (congrArg (fun r => r.2.col) (h {} exToken 1 5 6 none none)) (by decide)
  · exact absurd (congrArg (fun r => r.2.lineno) (h { firstLineno := 1 } exToken 1 5 6 none none)) (by decide)
  · by_cases h : isStringLit type = true <;> cases a <;> cases b <;> simp [tokenSetup, tokenInit, h]

end PyLean.PyGrammar.Support
