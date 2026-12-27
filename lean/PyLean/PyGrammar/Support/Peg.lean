import PyLean.PyGrammar.Support.Cookie

/-!
Small functions of `Parser/pegen.c`, `Parser/pegen_errors.c` and `Parser/string_parser.c`, CPython 3.15.2, one Lean function per C
function with the same branches in the same order.

Functions that these call and that have rows of their own are parameters, arbitrary functions of the parser: `_PyPegen_fill_token`,
`_PyPegen_raise_error` and `RAISE_ERROR_KNOWN_LOCATION` (which take the formatted message), the tokenizer's error functions, the
constructors of the tokenizer, `_PyPegen_run_parser`, `unicodedata.normalize`, the number parsers and the escape decoder. The exception
that is set is `p.tok.err`. Limits: allocation succeeds unless a function says otherwise; `_PyArena_AddPyObject` does not fail.
-/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF E_DECODE utf8Decode utf8Encode)

/-- The tokenizer with the fields that only the parser uses. -/
structure PTok extends Tok where
  typeComments : Bool := false
  barry : Nat := 0
  /-- `IUNDERFLOW_NORMAL` 0, `IUNDERFLOW_STOP` 1 -/
  iunderflow : Nat := 0
  fpInteractive : Bool := false
  /-- `interactive_src_start` and `interactive_src_end`: the text from the first to the NUL, and the bytes between them. -/
  src : Option (List Nat) := none
  srcLen : Int := 0
  /-- `str`, the text to the NUL, and `inp - str`. -/
  str : Option (List Nat) := none
  strLen : Int := 0
  deriving DecidableEq, Repr, Inhabited

/-- `Token`; `memo` lists the types of its memos. -/
structure PToken where
  type : Int := 0
  bytes : Option (List Nat) := none
  level : Int := 0
  lineno : Int := 0
  col : Int := 0
  endLineno : Int := 0
  endCol : Int := 0
  memo : List Nat := []
  metadata : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- `Parser`; `tokens` has `size` elements. `normalize` says that `unicodedata.normalize` is there. -/
structure Parser where
  tok : PTok := {}
  tokens : List PToken := []
  mark : Int := 0
  fill : Int := 0
  size : Int := 0
  nKeywordLists : Int := 0
  startRule : Int := 0
  hasErrcode : Bool := false
  parsingStarted : Int := 0
  normalize : Bool := false
  startingLineno : Int := 0
  startingCol : Int := 0
  errorIndicator : Int := 0
  flags : Nat := 0
  featureVersion : Int := 0
  typeIgnores : List (Int × List Nat) := []
  typeIgnoreSize : Nat := 0
  knownErr : Option PToken := none
  level : Int := 0
  callInvalid : Int := 0
  last : Int × Int × Int × Int := (0, 0, 0, 0)
  deriving DecidableEq, Repr, Inhabited

/-- `struct token` as `_PyTokenizer_Get` fills it: the text between the two pointers. -/
structure NewToken where
  level : Int
  lineno : Int
  col : Int
  endLineno : Int
  endCol : Int
  text : List Nat
  metadata : Option Nat
  deriving DecidableEq, Repr, Inhabited

def Parser.setErr (p : Parser) (e : Option Exn) : Parser := { p with tok := { p.tok with err := e } }
def Parser.err (p : Parser) : Option Exn := p.tok.err
/-- `p->tokens[i]` -/
def Parser.token (p : Parser) (i : Int) : PToken := p.tokens.getD i.toNat {}
def ofS (s : String) : List Nat := s.toList.map Char.toNat
/-- A C string: the bytes before the first NUL. -/
def cstr (s : List Nat) : List Nat := s.takeWhile (· ≠ 0)

/-- `_PyPegen_fill_token` -/
abbrev Fill := Parser → Int × Parser
/-- `_PyPegen_raise_error(p, PyExc_SyntaxError, 0, msg)` -/
abbrev Raise := Parser → String → Parser
/-- `RAISE_ERROR_KNOWN_LOCATION(p, PyExc_SyntaxError, line, col, end_line, end_col, msg)` -/
abbrev RaiseAt := Parser → Int → Int → Int → Int → String → Parser

def mkExn (c : String) (msg : String) : Exn :=
  ⟨(match c with
    | "ValueError" => ["ValueError"] | "TypeError" => ["TypeError"] | "MemoryError" => ["MemoryError"]
    | c => [c]) ++ ["Exception", "BaseException", "object"], msg, none⟩

/-! ### `Parser/pegen.c` -/

/-- `_PyPegen_interactive_exit`, `Parser/pegen.c:18-24`: the result is `NULL`, and `*p->errcode`, if there is one. -/
def interactiveExit (errcode : Option Int) : Option Nat × Option Int :=
  match errcode with
  | some _ => (none, some E_EOF)
  | none => (none, none)

/-- `_PyPegen_byte_offset_to_character_offset_line`, `Parser/pegen.c:27-49`, on the UTF-8 of `line` and the NUL after it. The first
argument bounds the rounds: every round takes a byte. -/
def offsetLoop (data : List Nat) : Nat → Nat → Nat → Int → Int × Option Exn
  | 0, _, _, len => (len, none)
  | f + 1, col, stop, len =>
    if col < stop then
      let ch := data.getD col 0
      if ch < 128 then offsetLoop data f (col + 1) stop (len + 1)
      else if ch / 32 = 6 then offsetLoop data f (col + 2) stop (len + 1)
      else if ch / 16 = 14 then offsetLoop data f (col + 3) stop (len + 1)
      else if ch / 8 = 30 then offsetLoop data f (col + 4) stop (len + 1)
      else (-1, some (mkExn "ValueError" "Invalid UTF-8 sequence"))
    else (len, none)

def offsetLine (line : List Nat) (col stop : Nat) : Int × Option Exn := offsetLoop (utf8Encode line ++ [0]) (stop - col) col stop 0

/-- `_PyPegen_byte_offset_to_character_offset_raw`, `Parser/pegen.c:52-66`; `str` is the C string without its NUL. -/
def offsetRaw (str : List Nat) (col : Nat) : Int :=
  let len := str.length
  let col := if col > len + 1 then len + 1 else col
  (utf8Decode ((str ++ [0]).take col)).length

def isSurrogate (c : Nat) : Bool := 0xD800 ≤ c && c < 0xE000

def surrogateExn (line : List Nat) : Exn :=
  let i := (line.takeWhile (!isSurrogate ·)).length
  let run := ((line.drop i).takeWhile isSurrogate).length
  ⟨["UnicodeEncodeError", "UnicodeError", "ValueError", "Exception", "BaseException", "object"],
    if run = 1 then "'utf-8' codec can't encode character '\\u" ++ String.ofList (Nat.toDigits 16 (line.getD i 0)) ++ "' in position " ++
      toString i ++ ": surrogates not allowed"
    else "'utf-8' codec can't encode characters in position " ++ toString i ++ "-" ++ toString (i + run - 1) ++ ": surrogates not allowed", none⟩

/-- `_PyPegen_byte_offset_to_character_offset`, `Parser/pegen.c:69-76`: `PyUnicode_AsUTF8` first. -/
def offsetStr (line : List Nat) (col : Nat) : Int × Option Exn :=
  if line.any isSurrogate then (-1, some (surrogateExn line)) else (offsetRaw (cstr (utf8Encode line)) col, none)

/-- One list of `p->keywords`; the terminator `{NULL, -1}` is its end. -/
abbrev Keywords := List (List Nat × Int)

/-- `strncmp(a, b, n) == 0`, with NULs after the end of each. -/
def strncmpEq : List Nat → List Nat → Nat → Bool
  | _, _, 0 => true
  | a, b, n + 1 => a.headD 0 = b.headD 0 && (a.headD 0 = 0 || strncmpEq a.tail b.tail n)

/-- `_get_keyword_or_name_type`, `Parser/pegen.c:163-179`; an entry `none` of the table is `NULL`. -/
def keywordOrName (table : List (Option Keywords)) (nLists : Int) (t : NewToken) : Int :=
  let nameLen := t.endCol - t.col
  if nameLen ≥ nLists then 1
  else match table.getD nameLen.toNat none with
    | none => 1
    | some [] => 1
    | some ks =>
      let rec go : Keywords → Int
        | [] => 1
        | k :: ks => if strncmpEq k.1 t.text nameLen.toNat then k.2 else go ks
      go ks

/-- `reserved_keywords` of `Parser/parser.c:20-80`. -/
def reserved : List (Option Keywords) :=
  let w (s : String) (n : Int) : List Nat × Int := (s.toList.map Char.toNat, n)
  [some [], some [], some [w "if" 700, w "as" 698, w "in" 713, w "or" 589, w "is" 597],
    some [w "del" 634, w "def" 717, w "for" 712, w "try" 674, w "and" 590, w "not" 721],
    some [w "from" 650, w "pass" 527, w "with" 665, w "elif" 705, w "else" 704, w "None" 628, w "True" 627],
    some [w "raise" 632, w "yield" 588, w "break" 528, w "async" 716, w "class" 719, w "while" 707, w "False" 629, w "await" 598],
    some [w "import" 651, w "return" 522, w "assert" 638, w "global" 530, w "except" 695, w "lambda" 622],
    some [w "finally" 691], some [w "continue" 529, w "nonlocal" 531]]

/-- `initialize_token`, `Parser/pegen.c:182-220`, for the token at `p.fill`. `decodeErr` is `_Pypegen_raise_decode_error` and `tokErr`
`_Pypegen_tokenizer_error`. -/
def initializeToken (table : List (Option Keywords)) (decodeErr tokErr : Fill) (p : Parser) (n : NewToken) (type : Int) : Int × Parser :=
  let t := p.token p.fill
  let t := { t with type := if type = 1 then keywordOrName table p.nKeywordLists n else type }
  let t := { t with bytes := some n.text }
  let t := { t with metadata := none }
  let t := if n.metadata.isSome then { t with metadata := n.metadata } else t
  let t := { t with level := n.level }
  let t := { t with lineno := n.lineno }
  let t := { t with col := if p.tok.lineno = p.startingLineno then p.startingCol + n.col else n.col }
  let t := { t with endLineno := n.endLineno }
  let t := { t with endCol := if p.tok.lineno = p.startingLineno then p.startingCol + n.endCol else n.endCol }
  let p := { p with tokens := p.tokens.set p.fill.toNat t }
  let p := { p with fill := p.fill + 1 }
  if type = ERRORTOKEN && p.tok.done = E_DECODE then decodeErr p
  else if type = ERRORTOKEN then tokErr p else (0, p)

/-- `_PyPegen_expect_token`, `Parser/pegen.c:404-419`: the index of the token. -/
def expectToken (fill : Fill) (p : Parser) (type : Int) : Option Int × Parser :=
  let r := if p.mark = p.fill then fill p else (0, p)
  if r.1 < 0 then (none, { r.2 with errorIndicator := 1 })
  else
    let p := r.2
    if (p.token p.mark).type ≠ type then (none, p) else (some p.mark, { p with mark := p.mark + 1 })

/-- `_PyPegen_string_token`, `Parser/pegen.c:592-595`. -/
def stringToken (fill : Fill) (p : Parser) : Option Int × Parser := expectToken fill p 3

/-- `_PyPegen_expect_forced_result`, `Parser/pegen.c:422-432`. -/
def expectForcedResult {α : Type} (raise : Raise) (p : Parser) (result : Option α) (expected : String) : Option α × Parser :=
  if p.errorIndicator = 1 then (none, p)
  else match result with
    | none => (none, raise p ("expected (" ++ expected ++ ")"))
    | some r => (some r, p)

/-- What `unicodedata.normalize` gives: a string, or an object of another type, here its name. -/
inductive NormOut
  | str (s : List Nat)
  | other (type : String)

def FORBIDDEN : List String := ["None", "True", "False"]

/-- `_PyPegen_new_identifier`, `Parser/pegen.c:495-562`. `imp` is what the import of `unicodedata.normalize` gives and `norm` what the
call with `"NFKC"` gives. -/
def newIdentifier (imp : Option Exn) (norm : List Nat → Except Exn NormOut) (p : Parser) (n : List Nat) : Option (List Nat) × Parser :=
  let error (p : Parser) (e : Exn) : Option (List Nat) × Parser := (none, { p.setErr (some e) with errorIndicator := 1 })
  let finish (p : Parser) (id : List Nat) : Option (List Nat) × Parser :=
    match FORBIDDEN.find? fun w => id = w.toList.map Char.toNat with
    | some w => error p (mkExn "ValueError" ("identifier field can't represent '" ++ w ++ "' constant"))
    | none => (some id, p)
  match decodeStrict (cstr n) with
  | .error e => error p e
  | .ok id =>
    if id.all (· < 128) then finish p id
    else
      match if p.normalize then none else imp with
      | some e => error p e
      | none =>
        let p := { p with normalize := true }
        match norm id with
        | .error e => error p e
        | .ok (.other t) =>
          error p (mkExn "TypeError" ("unicodedata.normalize() must return a string, not " ++ String.ofList (t.toList.take 200)))
        | .ok (.str id2) => finish p id2

/-! Numbers. -/

/-- `_PyLong_DigitValue` -/
def digitValue (c : Nat) : Nat :=
  if 48 ≤ c && c < 58 then c - 48 else if 97 ≤ c && c < 123 then c - 87 else if 65 ≤ c && c < 91 then c - 55 else 37

def digitsValue (b : Nat) (ds : List Nat) : Nat := ds.foldl (fun v c => v * b + digitValue c) 0

/-- What `PyOS_strtoul` leaves: the result, the rest of the string, and `errno == ERANGE`. -/
structure Scan where
  value : Nat
  rest : List Nat
  erange : Bool

def scanDigits (b : Nat) (s : List Nat) : Scan :=
  let v := digitsValue b (s.takeWhile fun c => digitValue c < b)
  let rest := s.dropWhile fun c => digitValue c < b
  if v < 18446744073709551616 then ⟨v, rest, false⟩ else ⟨18446744073709551615, rest, true⟩

/-- `PyOS_strtoul(s, &end, 0)`, `Python/mystrtoul.c:100-264`, for a text that does not start with white space. -/
def strtoul0 (s : List Nat) : Scan :=
  match s with
  | 48 :: r =>
    let radix (b : Nat) (t : List Nat) : Scan := if digitValue (t.headD 0) ≥ b then ⟨0, r, false⟩ else scanDigits b t
    match r with
    | [] => ⟨0, [], false⟩
    | c :: t =>
      if c = 120 || c = 88 then radix 16 t
      else if c = 111 || c = 79 then radix 8 t
      else if c = 98 || c = 66 then radix 2 t
      else ⟨0, (r.dropWhile (· = 48)).dropWhile (fun c => c = 32 || (9 ≤ c && c < 14)), false⟩
  | _ => scanDigits 10 s

/-- `(long)x` of an `unsigned long`. -/
def toLong (x : Nat) : Int := if x < 9223372036854775808 then x else (x : Int) - 18446744073709551616

/-- `PyOS_strtol(s, &end, 0)`, `Python/mystrtoul.c:271-301`, for a text without a sign. -/
def strtol0 (s : List Nat) : Scan :=
  let u := strtoul0 s
  if u.value ≤ 9223372036854775807 then u else ⟨9223372036854775807, u.rest, true⟩

/-- An `int`, a `float` or a `complex` with real part 0; `F` is the type of doubles. -/
inductive Num (F : Type)
  | int (v : Int)
  | float (x : F)
  | imag (x : F)
  deriving DecidableEq

/-- `PyLong_FromString(s, NULL, 0)` -/
abbrev Big := List Nat → Except Exn Int
/-- `PyOS_string_to_double(s, end, NULL)`: of all of the text, or of its longest prefix that is a number if `end` is not `NULL`. -/
abbrev Dbl (F : Type) := Bool → List Nat → Except Exn F

/-- `parsenumber_raw`, `Parser/pegen.c:615-656`; `s` is not empty. -/
def numberRaw {F : Type} (big : Big) (dbl : Dbl F) (s : List Nat) : Except Exn (Num F) :=
  let last := s.getLastD 0
  let imflag := last = 106 || last = 74
  let long := (big s).map Num.int
  let u := if s.headD 0 = 48 then strtoul0 s else strtol0 s
  if s.headD 0 = 48 && toLong u.value < 0 && !u.erange then long
  else if u.rest = [] then
    if u.erange then long else .ok (.int (toLong u.value))
  else if imflag then (dbl false s).map Num.imag
  else (dbl true s).map Num.float

/-- `parsenumber`, `Parser/pegen.c:659-685`. -/
def parseNumber {F : Type} (big : Big) (dbl : Dbl F) (s : List Nat) : Except Exn (Num F) :=
  if !s.contains 95 then numberRaw big dbl s
  else
    let rec copy : List Nat → List Nat
      | [] => []
      | c :: r => if c ≠ 95 then c :: copy r else copy r
    numberRaw big dbl (copy s)

/-- `_PyAST_Constant(value, NULL, lineno, col_offset, end_lineno, end_col_offset)` -/
structure ConstNode (F : Type) where
  value : Num F
  lineno : Int
  col : Int
  endLineno : Int
  endCol : Int
  deriving DecidableEq

def underscoreMsg : String := "Underscores in numeric literals are only supported in Python 3.6 and greater"
def hugeMsg (s : String) : String := s ++ " - Consider hexadecimal for huge integer literals to avoid decimal conversion limits."

/-- `_PyPegen_number_token`, `Parser/pegen.c:688-741`. -/
def numberToken {F : Type} (fill : Fill) (raise : Raise) (raiseAt : RaiseAt) (big : Big) (dbl : Dbl F) (p : Parser) :
    Option (ConstNode F) × Parser :=
  let r := expectToken fill p 2
  match r.1 with
  | none => (none, r.2)
  | some i =>
    let p := r.2
    let t := p.token i
    let numRaw := cstr (t.bytes.getD [])
    if p.featureVersion < 6 && numRaw.contains 95 then (none, raise { p with errorIndicator := 1 } underscoreMsg)
    else match parseNumber big dbl numRaw with
      | .error e =>
        let p := { p.setErr (some e) with errorIndicator := 1 }
        if e.mro.head? = some "ValueError" then
          let p := p.setErr none
          (none, raiseAt p t.lineno (-1) t.endLineno (-1) (hugeMsg e.msg))
        else (none, p)
      | .ok c => (some ⟨c, t.lineno, t.col, t.endLineno, t.endCol⟩, p)

/-- `bad_single_statement`, `Parser/pegen.c:747-770`, on the text from `tok->cur` to the NUL; `comment` says that the inner loop runs. -/
def badSingle : Bool → List Nat → Bool
  | _, [] => false
  | true, c :: r => if c ≠ 10 then badSingle true r else badSingle false r
  | false, c :: r => if c = 32 || c = 9 || c = 10 || c = 12 then badSingle false r else if c ≠ 35 then true else badSingle true r

def badSingleStatement (p : Parser) : Bool := badSingle false (cstr (p.tok.from p.tok.cur))

/-- `compute_parser_flags`, `Parser/pegen.c:773-795`; the flags are those of `cf_flags`, `none` is `NULL`. -/
def computeParserFlags (flags : Option Nat) : Nat :=
  match flags with
  | none => 0
  | some cf =>
    let f := 0
    let f := if cf &&& 0x200 ≠ 0 then f ||| 0x2 else f
    let f := if cf &&& 0x800 ≠ 0 then f ||| 0x10 else f
    let f := if cf &&& 0x400000 ≠ 0 then f ||| 0x20 else f
    let f := if cf &&& 0x1000 ≠ 0 then f ||| 0x40 else f
    let f := if cf &&& 0x4000 ≠ 0 then f ||| 0x100 else f
    f

/-- `_PyPegen_Parser_New`, `Parser/pegen.c:800-857`: `room` allocations succeed, and `g` is what `malloc` finds in the new memory. The
result is the parser, or `NULL` with the tokenizer as it is then. -/
def parserNew (room : Nat) (g : Parser) (tok : PTok) (startRule : Int) (flags : Nat) (fv : Int) (errcode : Bool) : Except PTok Parser :=
  let nomem (t : PTok) : Except PTok Parser := .error { t with err := some (mkExn "MemoryError" "") }
  if room < 1 then nomem tok
  else
    let tok := { tok with typeComments := decide (flags &&& 0x40 > 0) }
    let p := { g with tok := tok }
    let p := { p with nKeywordLists := -1 }
    if room < 2 then nomem tok
    else if room < 3 then nomem tok
    else
      let p := { p with tokens := [{}] }
      if room < 4 then nomem tok
      else
        let p := { p with typeIgnores := [], typeIgnoreSize := 10 }
        let p := { p with mark := 0 }
        let p := { p with fill := 0 }
        let p := { p with size := 1 }
        let p := { p with hasErrcode := errcode }
        let p := { p with startRule := startRule }
        let p := { p with parsingStarted := 0 }
        let p := { p with normalize := false }
        let p := { p with errorIndicator := 0 }
        let p := { p with startingLineno := 0 }
        let p := { p with startingCol := 0 }
        let p := { p with flags := flags }
        let p := { p with featureVersion := fv }
        let p := { p with knownErr := none }
        let p := { p with level := 0 }
        let p := { p with callInvalid := 0 }
        let p := { p with last := (0, 0, 0, 0) }
        .ok p

/-- `reset_parser_state_for_error_pass`, `Parser/pegen.c:872-886`. -/
def resetForErrorPass (p : Parser) : Parser :=
  let p := { p with last := (0, 0, 0, 0) }
  let rec clear : Nat → List PToken → List PToken
    | 0, l => l
    | _, [] => []
    | n + 1, t :: l => { t with memo := [] } :: clear n l
  let p := { p with tokens := clear p.fill.toNat p.tokens }
  let p := { p with mark := 0 }
  let p := { p with callInvalid := 1 }
  { p with tok := { p.tok with iunderflow := 1 } }

/-- `_is_end_of_source`, `Parser/pegen.c:889-892`. -/
def isEndOfSource (p : Parser) : Bool :=
  let err := p.tok.done
  err = 11 || err = 23 || err = 24

/-- A constructor of the tokenizer: `exec_input`, then the state or `NULL`, and the exception that is set. -/
abbrev Make := Bool → Except (Option Exn) PTok

/-- `feature_version`, `Parser/pegen.c:1081-1082`. -/
def versionOf (cf : Option (Nat × Int)) : Int :=
  match cf with
  | some c => if c.1 &&& 0x400 ≠ 0 then c.2 else 15
  | none => 15

/-- `_PyPegen_run_parser_from_string`, `Parser/pegen.c:1052-1096`; `run` is `_PyPegen_run_parser`: its result and the exception. -/
def runParserFromString {α : Type} (fromUtf8 fromString : Make) (room : Nat) (g : Parser) (run : Parser → Option α × Option Exn)
    (startRule : Int) (filename : Option (List Nat)) (cf : Option (Nat × Int)) (module : Option (List Nat)) : Option α × Option Exn :=
  let execInput := decide (startRule = 257)
  let parserFlags := computeParserFlags (cf.map (·.1))
  let tok := if cf.any fun c => c.1 &&& 0x800 ≠ 0 then fromUtf8 execInput else fromString execInput
  match tok with
  | .error (some e) => (none, some (raiseInitError filename e))
  | .error none => (none, some (mkExn "MemoryError" ""))
  | .ok tok =>
    let tok := { tok with barry := parserFlags &&& 0x20 }
    let tok := { tok with filename := filename }
    let tok := { tok with module := module }
    match parserNew room g tok startRule parserFlags (versionOf cf) false with
    | .error t => (none, t.err)
    | .ok p => run p

/-! ### `Parser/pegen_errors.c` -/

/-- The loop of `get_error_line_from_tokenizer_buffers`: `n` rounds from the text at `cur_line`, `left` bytes before `buf_end`. -/
def lineLoop : Nat → List Nat → Int → List Nat
  | 0, cur, _ => cur
  | n + 1, cur, left =>
    match cur.dropWhile (· ≠ 10) with
    | [] => cur
    | _ :: next =>
      let d : Int := (cur.takeWhile (· ≠ 10)).length + 1
      if d > left then cur else lineLoop n next (left - d)

/-- `get_error_line_from_tokenizer_buffers`, `Parser/pegen_errors.c:244-284`. -/
def errorLine (p : Parser) (lineno : Int) : List Nat :=
  let cur := if p.tok.fpInteractive then p.tok.src else p.tok.str
  match cur with
  | none => []
  | some cur =>
    let rel := if p.startingLineno ≠ 0 then lineno - p.startingLineno + 1 else lineno
    let left := if p.tok.fpInteractive then p.tok.srcLen else p.tok.strLen
    let left := if left < 0 then (cur.length : Int) else left
    let cur := lineLoop (rel - 1).toNat cur left
    utf8Decode (cur.takeWhile (· ≠ 10))

/-- `_Pypegen_stack_overflow`, `Parser/pegen_errors.c:427-432`. -/
def stackOverflow (p : Parser) : Parser :=
  let p := { p with errorIndicator := 1 }
  p.setErr (some (mkExn "MemoryError" "Parser stack overflowed - Python source too complex to parse"))

/-! ### `Parser/string_parser.c` -/

def octalLong (t : String) : String :=
  "\"\\" ++ t ++ "\" is an invalid octal escape sequence. Such sequences will not work in the future. Did you mean \"\\\\" ++ t ++
    "\"? A raw string is also an option."
def octalShort (t : String) : String :=
  "\"\\" ++ t ++ "\" is an invalid octal escape sequence. Did you mean \"\\\\" ++ t ++ "\"? A raw string is also an option."

def strOf (cs : List Nat) : String := String.ofList (cs.map Char.ofNat)

/-- The loop over the text before the escape: line and column. -/
def escPos : List Nat → Int → Int → Int × Int
  | [], l, c => (l, c)
  | b :: r, l, c => if b = 10 then escPos r (l + 1) 0 else escPos r l (c + 1)

/-- The loop over the bytes of the token: `first` is 0 as long as `count` is. -/
def quoteLoop : List Nat → Nat → Nat → Nat
  | [], _, count => count
  | b :: r, first, count =>
    if b = 39 || b = 34 then
      let first := if count = 0 then b else first
      quoteLoop r first (if b = first then count + 1 else count)
    else count

/-- `warn_invalid_escape_sequence`, `Parser/string_parser.c:14-119`: `before` is the text from `buffer` to `first_invalid_escape` and
`after` the text from there. -/
def warnEscape (W : Filter) (raiseAt : RaiseAt) (p : Parser) (before after : List Nat) (t : PToken) : Int × Parser :=
  if p.callInvalid ≠ 0 then (0, p)
  else
    let c := after.headD 0
    if (t.type = 60 || t.type = 61 || t.type = 63 || t.type = 64) && (c = 123 || c = 125) then (0, p)
    else
      let octal := 52 ≤ c && c ≤ 55
      let o := strOf (utf8Decode ((cstr after).take 3))
      let msg := if octal then octalLong o else escLong c
      let category := if p.featureVersion ≥ 12 then "SyntaxWarning" else "DeprecationWarning"
      let r := escPos before t.lineno t.col
      let lineno := r.1
      let col := if lineno = t.lineno then r.2 + quoteLoop (t.bytes.getD []) 0 0 else r.2
      let w : Warn := ⟨category, msg, p.tok.filename, lineno, p.tok.module⟩
      let q := { p with tok := { p.tok with warns := w :: p.tok.warns } }
      match W p.tok.warns w with
      | none => (0, q)
      | some e =>
        if e.isA category then
          let q := { q.setErr none with knownErr := some t }
          (-1, raiseAt q lineno (col - 1) lineno (col + 1) (if octal then octalShort o else escShort c))
        else (-1, q.setErr (some e))

/-- `decode_utf8`, `Parser/string_parser.c:122-132`, on the text from `*sPtr` to `end`: the string, and the text from the new `*sPtr`. -/
def decodeUtf8 (s : List Nat) : Except Exn (List Nat) × List Nat :=
  let rec go : List Nat → List Nat → List Nat × List Nat
    | acc, [] => (acc.reverse, [])
    | acc, b :: r => if b ≥ 128 then go (b :: acc) r else (acc.reverse, b :: r)
  let r := go [] s
  (decodeStrict r.1, r.2)

/-- `_PyBytes_DecodeEscape2`: the bytes and the offset of the first invalid escape, if any, after its backslash. -/
abbrev Unescape := List Nat → Except Exn (List Nat × Option Nat)

/-- `decode_bytes_with_escapes`, `Parser/string_parser.c:221-239`. -/
def decodeBytesEscapes (dec : Unescape) (W : Filter) (raiseAt : RaiseAt) (p : Parser) (s : List Nat) (t : PToken) :
    Option (List Nat) × Parser :=
  match dec s with
  | .error e => (none, p.setErr (some e))
  | .ok (result, none) => (some result, p)
  | .ok (result, some i) =>
    let r := warnEscape W raiseAt p (s.take i) (s.drop i) t
    if r.1 < 0 then (none, r.2) else (some result, r.2)

end PyLean.PyGrammar.Support
