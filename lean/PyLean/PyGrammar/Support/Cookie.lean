import PyLean.PyGrammar.Support.Lex

/-!
The coding cookie, `Parser/tokenizer/helpers.c:377-510`, and `Parser/lexer/state.c`, CPython 3.15.2.
Limit: allocation succeeds, except where `_PyTokenizer_tok_new` is told that it fails.
-/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_ERROR E_DECODE isAlnum toLower)

def UTF8 : List Nat := [117, 116, 102, 45, 56]                                   -- "utf-8"
def UTF8D : List Nat := [117, 116, 102, 45, 56, 45]                              -- "utf-8-"
def LATIN1 : List Nat := [108, 97, 116, 105, 110, 45, 49]                        -- "latin-1"
def ISO8859 : List Nat := [105, 115, 111, 45, 56, 56, 53, 57, 45, 49]            -- "iso-8859-1"
def ISOLATIN : List Nat := [105, 115, 111, 45, 108, 97, 116, 105, 110, 45, 49]   -- "iso-latin-1"

/-- The loop that fills `buf`, `Parser/tokenizer/helpers.c:381-389`: `n` rounds to go. -/
def nameLoop : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, c :: s => if c = 0 then [] else if c = 95 then 45 :: nameLoop n s else toLower c :: nameLoop n s

/-- `get_normal_name`, `Parser/tokenizer/helpers.c:377-403`, on the bytes of the string. -/
def getNormalName (s : List Nat) : List Nat :=
  let buf := nameLoop 12 s
  if buf = UTF8 || buf.take 6 = UTF8D then UTF8
  else if buf = LATIN1 || buf = ISO8859 || buf = ISOLATIN || buf.take 8 = LATIN1 ++ [45] || buf.take 11 = ISO8859 ++ [45] ||
      buf.take 12 = ISOLATIN ++ [45] then ISO8859
  else s

def isBlank (c : Nat) : Bool := c = 32 || c = 9 || c = 12
def isSpTab (c : Nat) : Bool := c = 32 || c = 9
def isNameChar (c : Nat) : Bool := isAlnum (c : Int) || c = 45 || c = 95 || c = 46
def CODING : List Nat := [99, 111, 100, 105, 110, 103]

/-- The first loop, `Parser/tokenizer/helpers.c:414-419`, with `n` rounds to go: `none` is `return 1`, else the offset where it stopped. -/
def hashLoop (s : Tok) (p : Nat) : Nat → Nat → Option Nat
  | 0, i => some i
  | n + 1, i => if s.at (p + i) = 35 then some i else if !isBlank (s.at (p + i)) then none else hashLoop s p n (i + 1)

/-- The name at `t` after `coding`, `Parser/tokenizer/helpers.c:424-435`: `none` is `continue`, and an empty name goes on too. -/
def nameAt (s : Tok) (t : Nat) : Option (List Nat) :=
  if s.at t ≠ 58 && s.at t ≠ 61 then none
  else
    let r := (s.from (t + 1)).dropWhile isSpTab
    let name := r.takeWhile isNameChar
    if name.isEmpty then none else some name

/-- The second loop, `Parser/tokenizer/helpers.c:420-451`. -/
def codingLoop (s : Tok) (p : Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => none
  | n + 1, i =>
    if s.bytes (p + i) 6 = CODING then
      match nameAt s (p + i + 6) with
      | some name => some (getNormalName name)
      | none => codingLoop s p n (i + 1)
    else codingLoop s p n (i + 1)

/-- `get_coding_spec`, `Parser/tokenizer/helpers.c:407-453`: `*spec`; it returns 1, since allocation succeeds. -/
def getCodingSpec (s : Tok) (p size : Nat) : Option (List Nat) :=
  match hashLoop s p (size - 6) 0 with
  | none => none
  | some i => codingLoop s p (size - 6 - i) i

/-- `_PyTokenizer_raise_init_error`, `Parser/tokenizer/helpers.c:174-219`, on the exception that is set. -/
def raiseInitError (file : Option (List Nat)) (e : Exn) : Exn :=
  if !(e.isA "LookupError" || e.isA "SyntaxError" || e.isA "ValueError" || e.isA "UnicodeDecodeError") then e
  else if e.isA "SyntaxError" then
    { e with loc := some (match e.loc with
        | some l => { l with file := file }
        | none => ⟨file, none, none, none, none, none⟩) }
  else ⟨syntaxMro, e.msg, some ⟨file, some 0, some (-1), none, none, none⟩⟩

/-- The loop of `Parser/tokenizer/helpers.c:475-485`: does the line hold anything but blanks before a comment or its end? -/
def codeLoop (s : Tok) (p : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i =>
    let c := s.at (p + i)
    if c = 35 || c = 10 || c = 13 then false else if !isBlank c then true else codeLoop s p n (i + 1)

def bomMsg (cs : List Nat) : String := "encoding problem: " ++ String.ofList (cs.map Char.ofNat) ++ " with BOM"

/-- `_PyTokenizer_check_coding_spec`, `Parser/tokenizer/helpers.c:460-510`; `SR` is `set_readline`, an arbitrary function of the state
and the name, which may set an exception. -/
def checkCodingSpec (SR : Tok → List Nat → Bool × Tok) (s : Tok) (line size : Nat) : Bool × Tok :=
  if s.contLine then (true, { s with decState := 2 })
  else match getCodingSpec s line size with
    | none => (true, if codeLoop s line size 0 then { s with decState := 2 } else s)
    | some cs =>
      let s := { s with decState := 2 }
      match s.encoding with
      | none =>
        if cs = UTF8 then (true, { s with encoding := some cs })
        else
          let r := SR s cs
          if !r.1 then (false, errorRet { r.2 with err := r.2.err.map (raiseInitError r.2.filename) })
          else (true, { r.2 with encoding := some cs })
      | some e =>
        if e ≠ cs then
          let s := { s with lineStart := line, cur := line }
          (false, errorRet (syntaxerrorKnown s 0 (toInt32 size) (bomMsg cs)).2)
        else (true, s)

/-! ### `Parser/lexer/state.c` -/

/-- `struct token`, `Parser/lexer/state.h:29-34`. `metadata` is the object it points to, by number. -/
structure CToken where
  level : Int
  lineno : Int
  col : Int
  endLineno : Int
  endCol : Int
  start : Option Nat
  stop : Option Nat
  metadata : Option Nat
  deriving DecidableEq, Repr

/-- `_PyToken_Init`, `Parser/lexer/state.c:98-101`, on whatever the memory holds. -/
def tokenInit (t : CToken) : CToken := { t with metadata := none }

/-- `ISSTRINGLIT`, `Include/internal/pycore_token.h`. -/
def isStringLit (type : Int) : Bool :=
  type = TokKind.STRING.num || type = TokKind.FSTRING_MIDDLE.num || type = TokKind.TSTRING_MIDDLE.num

/-- `_PyLexer_type_comment_token_setup`, `Parser/lexer/state.c:103-114`. -/
def typeCommentSetup (s : Tok) (t : CToken) (type col ecol : Int) (a b : Option Nat) : Int × CToken :=
  let t := { t with level := s.level }
  let t := { t with endLineno := s.lineno, lineno := s.lineno }
  let t := { t with col := col }
  let t := { t with endCol := ecol }
  let t := { t with start := a }
  let t := { t with stop := b }
  (type, t)

/-- `_PyLexer_token_setup`, `Parser/lexer/state.c:116-137`. -/
def tokenSetup (s : Tok) (t : CToken) (type : Int) (a b : Option Nat) : Int × CToken :=
  let t := { t with level := s.level }
  let t := if isStringLit type then { t with lineno := s.firstLineno } else { t with lineno := s.lineno }
  let t := { t with endLineno := s.lineno }
  let t := { t with endCol := -1, col := -1 }
  let t := { t with start := a }
  let t := { t with stop := b }
  let t := if a ≠ none && b ≠ none then
      let t := { t with col := s.startingCol }
      { t with endCol := s.col }
    else t
  (type, t)

end PyLean.PyGrammar.Support
