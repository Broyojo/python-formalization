import PyLean.PyGrammar.Lexer.State

/-!
The tokenizer state as `Parser/lexer/state.h:75-142` has it, and the functions of `Parser/tokenizer/helpers.c` that report errors and
warnings, CPython 3.15.2, one Lean function per C function with the same branches in the same order.

A pointer into the buffer is an offset in `mem`; past the end of `mem` there are NULs, as after a C string. `null` says that `buf`, `cur`
and `inp` are `NULL`. `err` is the exception set in the thread, and `warns` the calls of `PyErr_WarnExplicitObject` so far, newest first.
What a warning does is decided by `W`, an arbitrary function of the earlier calls and of this one: `none` goes on, `some e` raises `e`.
Limits: allocation succeeds unless a function says otherwise, and code run by a warning filter does not reach the tokenizer.
-/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF E_ERROR E_TABSPACE E_DECODE E_LINECONT E_COLUMNOVERFLOW utf8Decode isIdChar isDigit)

/-- The attributes `filename`, `lineno`, `offset`, `text`, `end_lineno` and `end_offset` of a `SyntaxError`; `none` is `None`. -/
structure Loc where
  file : Option (List Nat)
  line : Option Int
  col : Option Int
  text : Option (List Nat)
  endLine : Option Int
  endCol : Option Int
  deriving DecidableEq, Repr, Inhabited

/-- An exception: the names of the classes on its MRO, its own first, `str` of it or `msg`, and its location, `none` when
no attribute of it is set. -/
structure Exn where
  mro : List String
  msg : String
  loc : Option Loc := none
  deriving DecidableEq, Repr, Inhabited

/-- `PyErr_ExceptionMatches`. -/
def Exn.isA (e : Exn) (c : String) : Bool := e.mro.contains c

/-- One call `PyErr_WarnExplicitObject(cat, msg, file, line, module, NULL)`. -/
structure Warn where
  cat : String
  msg : String
  file : Option (List Nat)
  line : Int
  module : Option (List Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev Filter := List Warn → Warn → Option Exn

/-- `struct tok_state`, `Parser/lexer/state.h:75-142`: the fields that the functions here read or write. -/
structure Tok where
  mem : List Nat := []
  buf : Nat := 0
  cur : Nat := 0
  inp : Nat := 0
  null : Bool := false
  start : Option Nat := none
  done : Nat := E_OK
  lineno : Int := 0
  firstLineno : Int := 0
  startingCol : Int := -1
  col : Int := -1
  level : Int := 0
  lineStart : Nat := 0
  multiLineStart : Nat := 0
  decodingErred : Bool := false
  /-- `STATE_INIT` 0, `STATE_SEEK_CODING` 1, `STATE_NORMAL` 2 -/
  decState : Nat := 0
  encoding : Option (List Nat) := none
  enc : Option (List Nat) := none
  contLine : Bool := false
  extra : Bool := false
  implicitNewline : Bool := false
  reportWarnings : Bool := true
  /-- `tok_mode_stack_index` -/
  modeIndex : Nat := 0
  filename : Option (List Nat) := none
  module : Option (List Nat) := none
  err : Option Exn := none
  warns : List Warn := []
  deriving DecidableEq, Repr, Inhabited

/-- `Py_CHARMASK(mem[i])`: 0 past the end. -/
def Tok.at (s : Tok) (i : Nat) : Nat := s.mem.getD i 0 % 256

/-- The `n` bytes at `p`. -/
def Tok.bytes (s : Tok) (p n : Nat) : List Nat := (List.range n).map fun i => s.at (p + i)

/-- The bytes from `p` to the end of the memory. -/
def Tok.from (s : Tok) (p : Nat) : List Nat := (s.mem.drop p).map (· % 256)

/-- `(int)x` of a `Py_ssize_t`. -/
def toInt32 (x : Int) : Int := (x + 2147483648) % 4294967296 - 2147483648

/-- `byte_col_to_char_col`, `Parser/tokenizer/helpers.c:14-24`: the loop, from `i` with `n` rounds to go. -/
def charColLoop (s : Tok) (line : Nat) : Nat → Nat → Int → Int
  | 0, _, acc => acc
  | n + 1, i, acc => charColLoop s line n (i + 1) (if s.at (line + i) / 64 ≠ 2 then acc + 1 else acc)

def charCol (s : Tok) (line : Nat) (byteCol : Int) : Int := charColLoop s line (byteCol - 1).toNat 0 1

/-- `strcspn(p, "\n")`. -/
def lineLen (s : Tok) (p : Nat) : Nat := ((s.from p).takeWhile fun b => b != 10 && b != 0).length

def syntaxMro : List String := ["SyntaxError", "Exception", "BaseException", "object"]

/-- `ERRORTOKEN` -/
def ERRORTOKEN : Int := (TokKind.ERRORTOKEN.num : Int)

/-- `_syntaxerror_range`, `Parser/tokenizer/helpers.c:27-85`; `msg` is the formatted text. Returns the token type and the state. -/
def syntaxerrorRange (s : Tok) (msg : String) (col ecol : Int) : Int × Tok :=
  if s.done = E_ERROR then (ERRORTOKEN, s)
  else
    let errtext := utf8Decode (s.bytes s.lineStart (s.cur - s.lineStart))
    let col := if col = -1 then toInt32 errtext.length else if col > 0 then charCol s s.lineStart col else col
    let ecol := if ecol = -1 then col else if ecol > 0 then charCol s s.lineStart ecol else ecol
    let n := lineLen s s.lineStart
    let errtext := if n ≠ s.cur - s.lineStart then utf8Decode (s.bytes s.lineStart n) else errtext
    (ERRORTOKEN, { s with
      err := some ⟨syntaxMro, msg, some ⟨s.filename, some s.lineno, some col, some errtext, some s.lineno, some ecol⟩⟩, done := E_ERROR })

/-- `_PyTokenizer_syntaxerror`, `Parser/tokenizer/helpers.c:88-96`. -/
def syntaxerror (s : Tok) (msg : String) : Int × Tok :=
  let r := syntaxerrorRange s msg (-1) (-1)
  r

/-- `_PyTokenizer_syntaxerror_known_range`, `Parser/tokenizer/helpers.c:99-108`. -/
def syntaxerrorKnown (s : Tok) (col ecol : Int) (msg : String) : Int × Tok :=
  let r := syntaxerrorRange s msg col ecol
  r

/-- `_PyTokenizer_indenterror`, `Parser/tokenizer/helpers.c:111-116`. -/
def indenterror (s : Tok) : Int × Tok :=
  let s := { s with done := E_TABSPACE }
  let s := { s with cur := s.inp }
  (ERRORTOKEN, s)

/-- `_PyTokenizer_error_ret`, `Parser/tokenizer/helpers.c:118-130`. -/
def errorRet (s : Tok) : Tok :=
  { s with decodingErred := true, buf := 0, cur := 0, inp := 0, null := true, start := none, done := E_DECODE }

/-- `PyUnicode_FromFormat("%c", c)` fails outside `range(0x110000)`. -/
def charArgError : Exn :=
  ⟨["OverflowError", "ArithmeticError", "Exception", "BaseException", "object"], "character argument not in range(0x110000)", none⟩

/-- `(char)c`, signed. -/
def toChar (c : Int) : Int := (c + 128) % 256 - 128

def chStr (c : Int) : String := String.singleton (Char.ofNat c.toNat)

def escLong (c : Int) : String :=
  "\"\\" ++ chStr c ++ "\" is an invalid escape sequence. Such sequences will not work in the future. Did you mean \"\\\\" ++ chStr c ++
    "\"? A raw string is also an option."

def escShort (c : Int) : String :=
  "\"\\" ++ chStr c ++ "\" is an invalid escape sequence. Did you mean \"\\\\" ++ chStr c ++ "\"? A raw string is also an option."

/-- `PyErr_WarnExplicitObject(cat, msg, tok->filename, tok->lineno, tok->module, NULL) < 0`, and the state after it. -/
def warnExplicit (W : Filter) (s : Tok) (cat msg : String) : Bool × Tok :=
  let w : Warn := ⟨cat, msg, s.filename, s.lineno, s.module⟩
  let s' := { s with warns := w :: s.warns }
  match W s.warns w with
  | none => (false, s')
  | some e => (true, { s' with err := some e })

/-- `_PyTokenizer_warn_invalid_escape_sequence`, `Parser/tokenizer/helpers.c:133-172`. -/
def warnInvalidEscape (W : Filter) (s : Tok) (c : Int) : Int × Tok :=
  if !s.reportWarnings then (0, s)
  else if toChar c < 0 then (-1, { s with err := some charArgError })
  else
    let r := warnExplicit W s "SyntaxWarning" (escLong (toChar c))
    if r.1 then
      if r.2.err.any (·.isA "SyntaxWarning") then syntaxerror { r.2 with err := none } (escShort (toChar c)) else (-1, r.2)
    else (0, r.2)

/-- `_PyTokenizer_parser_warn`, `Parser/tokenizer/helpers.c:222-254`; `msg` is the formatted text. -/
def parserWarn (W : Filter) (s : Tok) (cat msg : String) : Int × Tok :=
  if !s.reportWarnings then (0, s)
  else
    let r := warnExplicit W s cat msg
    if r.1 then
      let s := if r.2.err.any (·.isA cat) then (syntaxerror { r.2 with err := none } msg).2 else r.2
      (-1, { s with done := E_ERROR })
    else (0, r.2)

end PyLean.PyGrammar.Support
