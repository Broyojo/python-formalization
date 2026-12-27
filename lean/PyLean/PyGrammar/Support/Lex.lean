import PyLean.PyGrammar.Support.Tok
import PyLean.PyGrammar.Lexer.Get

/-!
The helpers of `Parser/lexer/lexer.c`, CPython 3.15.2, over `tok->underflow` as an arbitrary function `U` of the state, which returns its
`int` and the new state; it may set an exception and move the buffer. Reading goes through `tok_nextc`. A call of `Py_FatalError` is an
outcome of its own, `.error text`. Limit: an underflow that returns 1 has added at least one byte, as all four in `Parser/tokenizer` do.
-/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF E_ERROR E_TABSPACE E_DECODE E_LINECONT E_COLUMNOVERFLOW utf8Decode utf8Encode isIdChar isDigit
  isXidStart isXidContinue isPrintable hex4 EOF)

abbrev Underflow := Tok → Bool × Tok

/-- `memchr(p, c, n)`: the offset of the first `c` among the `n` bytes at `p`. -/
def memchr (s : Tok) (p c : Nat) : Nat → Option Nat
  | 0 => none
  | n + 1 => if s.at p = c then some p else memchr s (p + 1) c n

/-- `contains_null_bytes`, `Parser/lexer/lexer.c:53-56`. -/
def containsNull (s : Tok) (str size : Nat) : Bool := (memchr s str 0 size).isSome

/-- The fast path of `tok_nextc`, `Parser/lexer/lexer.c:64-71`; the column is compared as `unsigned int`. -/
def nextFast (s : Tok) : Int × Tok :=
  if s.col % 4294967296 ≥ 2147483647 then (EOF, { s with done := E_COLUMNOVERFLOW })
  else (s.at s.cur, { s with col := s.col + 1, cur := s.cur + 1 })

/-- `tok_nextc`, `Parser/lexer/lexer.c:60-96`. -/
def nextc (U : Underflow) (s : Tok) : Int × Tok :=
  if s.cur ≠ s.inp then nextFast s
  else if s.done ≠ E_OK then (EOF, s)
  else
    let r := U s
    if !r.1 then (EOF, { r.2 with cur := r.2.inp })
    else
      let s := { r.2 with lineStart := r.2.cur }
      if containsNull s s.lineStart (s.inp - s.lineStart) then
        let s := (syntaxerror s "source code cannot contain null bytes").2
        (EOF, { s with cur := s.inp })
      else nextFast s

abbrev R (α : Type) := Except String α

/-- `tok_backup`, `Parser/lexer/lexer.c:100-111`. -/
def backup (s : Tok) (c : Int) : R Tok :=
  if c ≠ EOF then
    if s.cur ≤ s.buf then .error "tokenizer beginning of buffer"
    else
      let s := { s with cur := s.cur - 1 }
      if (s.at s.cur : Int) ≠ c % 256 then .error "tok_backup: wrong character"
      else .ok { s with col := s.col - 1 }
  else .ok s

/-- `while (s != test) tok_backup(tok, *--s)`: `seen` is `test[0..s]`, last first. -/
def unread : Tok → List Nat → R Tok
  | s, [] => .ok s
  | s, t :: seen => backup s t >>= fun s => unread s seen

/-- `lookahead`, `Parser/lexer/lexer.c:240-260`: the loop with `*s` on `rest` and the characters of `test` passed so far in `seen`. -/
def lookLoop (U : Underflow) : Tok → List Nat → List Nat → R (Bool × Tok)
  | s, [], seen =>
    let r := nextc U s
    backup r.2 r.1 >>= fun s => unread s seen >>= fun s => .ok (!isIdChar r.1, s)
  | s, t :: ts, seen =>
    let r := nextc U s
    if r.1 = (t : Int) then lookLoop U r.2 ts (t :: seen)
    else backup r.2 r.1 >>= fun s => unread s seen >>= fun s => .ok (false, s)

def lookahead (U : Underflow) (s : Tok) (test : List Nat) : R (Bool × Tok) := lookLoop U s test []

def litMsg (kind : String) : String := "invalid " ++ kind ++ " literal"

/-- `verify_end_of_number`, `Parser/lexer/lexer.c:263-318`. -/
def verifyEnd (U : Underflow) (W : Filter) (s : Tok) (c : Int) (kind : String) : R (Bool × Tok) :=
  if s.extra then .ok (true, s)
  else
    (if c = 97 then lookahead U s [110, 100]
     else if c = 101 then lookahead U s [108, 115, 101]
     else if c = 102 then lookahead U s [111, 114]
     else if c = 105 then
       let r := nextc U s
       backup r.2 r.1 >>= fun s => .ok (r.1 = 102 || r.1 = 110 || r.1 = 115, s)
     else if c = 111 then lookahead U s [114]
     else if c = 110 then lookahead U s [111, 116]
     else .ok (false, s)) >>= fun p =>
    if p.1 then
      backup p.2 c >>= fun s =>
      let w := parserWarn W s "SyntaxWarning" (litMsg kind)
      if w.1 ≠ 0 then .ok (false, w.2) else .ok (true, (nextc U w.2).2)
    else if c < 128 && isIdChar c then
      backup p.2 c >>= fun s => .ok (false, (syntaxerror s (litMsg kind)).2)
    else .ok (true, p.2)

/-- What one round of `utf8_decode` (`Objects/stringlib/codecs.h:21-253`) finds at the start of a string: a character and its length,
or the length of the malformed piece and the reason. -/
inductive U8 where
  | ok (cp n : Nat)
  | bad (n : Nat) (why : String)
  deriving DecidableEq, Repr

def u8step : List Nat → U8
  | [] => .bad 0 ""
  | b :: r =>
    let cont (x : Nat) : Bool := 128 ≤ x && x < 192
    if b < 128 then .ok b 1
    else if b < 194 then .bad 1 "invalid start byte"
    else if b < 224 then
      match r with
      | [] => .bad 1 "unexpected end of data"
      | c :: _ => if cont c then .ok ((b - 192) * 64 + (c - 128)) 2 else .bad 1 "invalid continuation byte"
    else if b < 240 then
      match r with
      | [] => .bad 1 "unexpected end of data"
      | c :: r =>
        if !cont c || (c < 160 && b = 224) || (160 ≤ c && b = 237) then .bad 1 "invalid continuation byte"
        else match r with
          | [] => .bad 2 "unexpected end of data"
          | d :: _ => if cont d then .ok ((b - 224) * 4096 + (c - 128) * 64 + (d - 128)) 3 else .bad 2 "invalid continuation byte"
    else if b < 245 then
      match r with
      | [] => .bad 1 "unexpected end of data"
      | c :: r =>
        if !cont c || (c < 144 && b = 240) || (144 ≤ c && b = 244) then .bad 1 "invalid continuation byte"
        else match r with
          | [] => .bad 2 "unexpected end of data"
          | d :: r =>
            if !cont d then .bad 2 "invalid continuation byte"
            else match r with
              | [] => .bad 3 "unexpected end of data"
              | e :: _ =>
                if cont e then .ok ((b - 240) * 262144 + (c - 128) * 4096 + (d - 128) * 64 + (e - 128)) 4
                else .bad 3 "invalid continuation byte"
    else .bad 1 "invalid start byte"

def hex2 (b : Nat) : String :=
  let h := String.ofList (Nat.toDigits 16 b)
  if b < 16 then "0" ++ h else h

/-- `str(UnicodeDecodeError('utf-8', bs, i, i + n, why))`. -/
def utf8Exn (b i n : Nat) (why : String) : Exn :=
  ⟨["UnicodeDecodeError", "UnicodeError", "ValueError", "Exception", "BaseException", "object"],
    if n = 1 then s!"'utf-8' codec can't decode byte 0x{hex2 b} in position {i}: {why}"
    else s!"'utf-8' codec can't decode bytes in position {i}-{i + n - 1}: {why}", none⟩

/-- `PyUnicode_DecodeUTF8(bs, len, NULL)`, `i` bytes into the string; the first argument bounds the rounds. -/
def strictLoop : Nat → Nat → List Nat → Except Exn (List Nat)
  | 0, _, _ => .ok []
  | _ + 1, _, [] => .ok []
  | f + 1, i, b :: r =>
    match u8step (b :: r) with
    | .ok cp n => (strictLoop f (i + n) ((b :: r).drop n)).map (cp :: ·)
    | .bad n why => .error (utf8Exn b i n why)

def decodeStrict (bs : List Nat) : Except Exn (List Nat) := strictLoop bs.length 0 bs

/-- `_PyUnicode_ScanIdentifier`, `Objects/unicodeobject.c`: the length of the longest prefix that is an identifier. -/
def scanIdentifier : List Nat → Nat
  | [] => 0
  | c :: r => if isXidStart c then 1 + (r.takeWhile isXidContinue).length else 0

def charMsg (ch : Nat) : String :=
  if isPrintable ch then "invalid character '" ++ String.singleton (Char.ofNat ch) ++ "' (U+" ++ hex4 ch ++ ")"
  else "invalid non-printable character U+" ++ hex4 ch

/-- `verify_identifier`, `Parser/lexer/lexer.c:322-368`. `tok->start` is set by the caller. -/
def verifyIdentifier (s : Tok) : Bool × Tok :=
  let start := s.start.getD 0
  if s.extra then (true, s)
  else if s.decodingErred then (false, s)
  else match decodeStrict (s.bytes start (s.cur - start)) with
    | .error e =>
      let s := { s with err := some e }
      (false, if e.isA "UnicodeDecodeError" then { s with done := E_DECODE } else { s with done := E_ERROR })
    | .ok cs =>
      let invalid := scanIdentifier cs
      if invalid < cs.length then
        let ch := cs.getD invalid 0
        let s := if invalid + 1 < cs.length then { s with cur := start + (utf8Encode (cs.take (invalid + 1))).length } else s
        (false, (syntaxerror s (charMsg ch)).2)
      else (true, s)

/-- `do { c = tok_nextc(tok); } while (Py_ISDIGIT(c));`. `none` is a loop that is still running after the given number of rounds. -/
def digitRun (U : Underflow) : Nat → Tok → Option (Int × Tok)
  | 0, _ => none
  | n + 1, s =>
    let r := nextc U s
    if isDigit r.1 then digitRun U n r.2 else some r

/-- `tok_decimal_tail`, `Parser/lexer/lexer.c:371-390`; `none` as for `digitRun`. -/
def decimalTail (U : Underflow) : Nat → Tok → Option (R (Int × Tok))
  | 0, _ => none
  | n + 1, s =>
    match digitRun U (n + 1) s with
    | none => none
    | some r =>
      if r.1 ≠ 95 then some (.ok r)
      else
        let q := nextc U r.2
        if !isDigit q.1 then some (backup q.2 q.1 >>= fun s => .ok (0, (syntaxerror s "invalid decimal literal").2))
        else decimalTail U n q.2

/-- `tok_continuation_line`, `Parser/lexer/lexer.c:393-411`. -/
def continuationLine (U : Underflow) (s : Tok) : R (Int × Tok) :=
  let r := nextc U s
  let r := if r.1 = 13 then nextc U r.2 else r
  if r.1 ≠ 10 then .ok (-1, { r.2 with done := E_LINECONT })
  else
    let r := nextc U r.2
    if r.1 = EOF then
      let s := { r.2 with done := E_EOF }
      .ok (-1, { s with cur := s.inp })
    else backup r.2 r.1 >>= fun s => .ok (r.1, s)

end PyLean.PyGrammar.Support
