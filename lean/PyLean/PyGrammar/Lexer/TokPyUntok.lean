import PyLean.PyGrammar.Lexer.TokPy

/-!
`Untokenizer` and `untokenize`, `Lib/tokenize.py:166-345` (3.15.2; the bodies are unchanged
from 3.14.7), over a fallible iterable.

Scope, stated:
* The iterable is any object: `iter(iterable)` returns an iterator or raises (`UIterable`). The
  iterator's `next()` returns the items in order, then raises `StopIteration` or another
  exception (`UIter`). Every iterator, cut at the call where `untokenize` stops, has this form;
  an iterator that never ends makes `compat` (and `untokenize`, absent an `ENDMARKER`) loop
  forever, and is out of scope. The iterator does not touch the `Untokenizer` (no re-entrancy).
* Each item is a `tuple`, `list` or `TokenInfo` of `len` items, whose items are, as far as there
  are that many: an `int` token type, a `str` token string, two `(int, int)` positions and a
  `str` line (`UTok`). These are the types `tokenize` makes, and the docstring's "a token
  number and token value". Items of other types are out of scope.
* `str.encode(name)` is a parameter (`UEnc`): the bytes it returns or what it raises, for every
  codec name and string.
* `"".join` of `str` items, `" " * n` and the other `str` operations do not raise (no
  `MemoryError` model).
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-! ## Values -/

/-- A token sequence as `untokenize` sees it (see the module docstring). `stop` is `end`. -/
structure UTok where
  len : Nat
  type : Int
  str : List Nat
  start : Int × Int := (0, 0)
  stop : Int × Int := (0, 0)
  line : List Nat := []
  deriving Repr, DecidableEq, Inhabited

/-- An iterator: `next()` returns `items` in order, then raises `fin` (`none`: `StopIteration`). -/
structure UIter where
  items : List UTok
  fin : Option Exn := none
  deriving Repr, Inhabited

/-- What `iter(iterable)` does. -/
abbrev UIterable := Except Exn UIter

/-- `s.encode(name)`: the bytes, or the exception (unknown codec, unencodable character, a codec
returning a non-`bytes`). -/
abbrev UEnc := List Nat → List Nat → Except Exn (List Nat)

/-- `ValueError(msg)`. -/
def valueErr (msg : String) : Exn := excOf "ValueError" msg

/-- `IndexError(msg)`; `IndexError` is a `LookupError`. -/
def indexErr (msg : String) : Exn :=
  { mro := ["IndexError", "LookupError", "Exception", "BaseException"], msg }

/-- The `ValueError` of unpacking a sequence of `got` items into `want` names
(`Python/ceval.c`, `_PyEval_UnpackIterableStackRef`). -/
def unpackErr (want got : Nat) : Exn :=
  if got < want then valueErr s!"not enough values to unpack (expected {want}, got {got})"
  else valueErr s!"too many values to unpack (expected {want}, got {got})"

/-- `s * n` for a `str` `s` and an `int` `n`: empty for `n ≤ 0`. -/
def strMul (s : List Nat) (n : Int) : List Nat := (List.replicate n.toNat s).flatten

/-- `s.endswith(suffix)`. -/
def endsWith (s suffix : List Nat) : Bool := suffix.reverse.isPrefixOf s.reverse

/-! ## The `Untokenizer` object -/

/-- The attributes of an `Untokenizer`. `tokens` is in append order. -/
structure UState where
  tokens : List (List Nat)
  prevRow : Int
  prevCol : Int
  prevType : Option Int
  prevLine : List Nat
  encoding : Option (List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- `Untokenizer.__init__`, `Lib/tokenize.py:168-174`. -/
def uInit : UState :=
  { tokens := [], prevRow := 1, prevCol := 0, prevType := none, prevLine := [], encoding := none }

/-- `self.tokens.append(x)`. -/
def UState.push (s : UState) (x : List Nat) : UState := { s with tokens := s.tokens ++ [x] }

/-- `add_backslash_continuation(start)`, `Lib/tokenize.py:186-201`, with `row = start[0]`.
`str.rstrip('\\\r\n')` is `rstripBs`; `''.join(takewhile(str.isspace, reversed(line)))` keeps
the trailing whitespace in reverse order. -/
def addBackslash (s : UState) (row : Int) : UState :=
  let rowOffset := row - s.prevRow
  if rowOffset = 0 then s else
  let newline : List Nat := if endsWith s.prevLine [13, 10] then [13, 10] else [10]
  let line := rstripBs s.prevLine
  let ws := line.reverse.takeWhile isSpaceCp
  { s.push (ws ++ strMul (92 :: newline) rowOffset) with prevCol := 0 }

/-- `add_whitespace(start)`, `Lib/tokenize.py:176-184`. -/
def addWs (s : UState) (start : Int × Int) : Except Exn UState :=
  let (row, col) := start
  if row < s.prevRow ∨ (row = s.prevRow ∧ col < s.prevCol) then
    .error (valueErr s!"start ({row},{col}) precedes previous end ({s.prevRow},{s.prevCol})")
  else
    let s := addBackslash s row
    let colOffset := col - s.prevCol
    if colOffset ≠ 0 then .ok (s.push (strMul [32] colOffset)) else .ok s

/-! ## Token numbers

The model writes the numbers of `Lib/token.py:7-76` as literals: `ENDMARKER` 0, `NAME` 1,
`NUMBER` 2, `STRING` 3, `NEWLINE` 4, `INDENT` 5, `DEDENT` 6, `FSTRING_START` 59, `FSTRING_MIDDLE`
60, `FSTRING_END` 61, `TSTRING_START` 62, `TSTRING_MIDDLE` 63, `TSTRING_END` 64, `NL` 66,
`ENCODING` 68. -/

/-- What `untokenize` and `compat` leave: the exception or normal end, the object's attributes
at that point, and the number of `next()` calls on the iterator. -/
abbrev URun := Except Exn Unit × UState × Nat

/-- The end of the iterator after `n` calls. -/
def finRun (fin : Option Exn) (s : UState) (n : Nat) : URun :=
  (match fin with | none => .ok () | some e => .error e, s, n + 1)

/-! ## `compat`, `Lib/tokenize.py:273-324` -/

/-- The locals of `compat`'s loop. -/
structure CLocals where
  indents : List (List Nat)
  startline : Bool
  prevstring : Bool
  depth : Int
  deriving Repr, DecidableEq, Inhabited

/-- One iteration of `compat`'s loop, `Lib/tokenize.py:281-324`. -/
def compatTok (tok : UTok) (s : UState) (L : CLocals) : Except Exn (UState × CLocals) :=
  if tok.len < 2 then .error (unpackErr 2 tok.len) else
  let toknum := tok.type
  let tokval := tok.str
  if toknum = 68 then .ok ({ s with encoding := some tokval }, L) else
  let tokval := if toknum = 1 ∨ toknum = 2 then tokval ++ [32] else tokval
  -- `if toknum == STRING: if prevstring: tokval = ' ' + tokval; prevstring = True
  --  else: prevstring = False`
  let tokval := if toknum = 3 ∧ L.prevstring then 32 :: tokval else tokval
  let prevstring := decide (toknum = 3)
  let depth :=
    if toknum = 59 ∨ toknum = 62 then L.depth + 1
    else if toknum = 61 ∨ toknum = 64 then L.depth - 1
    else L.depth
  let L := { L with prevstring, depth }
  if toknum = 5 then .ok (s, { L with indents := L.indents ++ [tokval] })
  else if toknum = 6 then
    if L.indents = [] then .error (indexErr "pop from empty list")
    else .ok (s, { L with indents := L.indents.dropLast })
  else
    let (s, startline, tokval) :=
      if toknum = 4 ∨ toknum = 66 then (s, true, tokval)
      else if L.startline ∧ L.indents ≠ [] then (s.push (L.indents.getLastD []), false, tokval)
      else if toknum = 60 ∨ toknum = 63 then
        (s, L.startline, escapeBrackets tokval [] false)
      else (s, L.startline, tokval)
    let tokval :=
      if (tokval = [123] ∨ tokval = [125]) ∧ s.tokens ≠ [] ∧ s.tokens.getLastD [] = tokval ∧ depth ≠ 0
      then 32 :: tokval else tokval
    let s :=
      if (toknum = 3 ∨ toknum = 59) ∧
          (s.prevType = some 3 ∨ s.prevType = some 61)
      then s.push [32] else s
    .ok ({ s.push tokval with prevType := some toknum }, { L with startline })

/-- The rest of `compat`'s loop over the iterator, after `n` calls. -/
def compatRest (fin : Option Exn) : List UTok → UState → CLocals → Nat → URun
  | [], s, _, n => finRun fin s n
  | t :: ts, s, L, n =>
    match compatTok t s L with
    | .error e => (.error e, s, n + 1)
    | .ok (s, L) => compatRest fin ts s L (n + 1)

/-- `compat(token, iterable)`, `Lib/tokenize.py:273-324`: `chain([token], iterable)` gives
`token` without calling `next()`, then the iterator's items. -/
def compat (fin : Option Exn) (token : UTok) (rest : List UTok) (s : UState) (n : Nat) : URun :=
  let L : CLocals :=
    { indents := [], startline := token.type = 4 ∨ token.type = 66, prevstring := false,
      depth := 0 }
  match compatTok token s L with
  | .error e => (.error e, s, n)
  | .ok (s, L) => compatRest fin rest s L n

/-! ## `Untokenizer.untokenize`, `Lib/tokenize.py:226-271` -/

/-- The body of `untokenize`'s loop after the `ENCODING`, `ENDMARKER`, `INDENT` and `DEDENT`
tests, `Lib/tokenize.py:247-261`: the object, `startline`, the token string and `end`, before
`add_whitespace`. -/
def untokPre (t : UTok) (s : UState) (indents : List (List Nat)) (startline : Bool) :
    UState × Bool × List Nat × (Int × Int) :=
  if t.type = 4 ∨ t.type = 66 then (s, true, t.str, t.stop)
  else if startline ∧ indents ≠ [] then
    let indent := indents.getLastD []
    if t.start.2 ≥ indent.length then
      ({ s.push indent with prevCol := indent.length }, false, t.str, t.stop)
    else (s, false, t.str, t.stop)
  else if t.type = 60 ∨ t.type = 63 then
    if 123 ∈ t.str ∨ 125 ∈ t.str then
      let token := escapeBrackets t.str [] false
      let lastLine := lastLineOf token
      let extra : Int := (count2 123 lastLine + count2 125 lastLine : Nat)
      (s, startline, token, (t.stop.1, t.stop.2 + extra))
    else (s, startline, t.str, t.stop)
  else (s, startline, t.str, t.stop)

/-- The `for t in it` loop of `Untokenizer.untokenize`, `Lib/tokenize.py:230-270`, after `n`
calls of `next()`. -/
def untokLoop (fin : Option Exn) : List UTok → UState → List (List Nat) → Bool → Nat → URun
  | [], s, _, _, n => finRun fin s n
  | t :: ts, s, indents, startline, n =>
    if t.len = 2 then compat fin t ts s (n + 1)
    else if t.len ≠ 5 then (.error (unpackErr 5 t.len), s, n + 1)
    else if t.type = 68 then untokLoop fin ts { s with encoding := some t.str } indents startline (n + 1)
    else if t.type = 0 then (.ok (), s, n + 1)
    else if t.type = 5 then untokLoop fin ts s (indents ++ [t.str]) startline (n + 1)
    else if t.type = 6 then
      if indents = [] then (.error (indexErr "pop from empty list"), s, n + 1)
      else untokLoop fin ts { s with prevRow := t.stop.1, prevCol := t.stop.2 } indents.dropLast
        startline (n + 1)
    else
      let (s1, startline, token, stop) := untokPre t s indents startline
      match addWs s1 t.start with
      | .error e => (.error e, s1, n + 1)
      | .ok s2 =>
        let s3 := { s2.push token with prevRow := stop.1, prevCol := stop.2 }
        let s4 := if t.type = 4 ∨ t.type = 66 then { s3 with prevRow := s3.prevRow + 1, prevCol := 0 } else s3
        untokLoop fin ts { s4 with prevType := some t.type, prevLine := t.line } indents startline (n + 1)

/-- `Untokenizer.untokenize(iterable)` on an object in state `s`, `Lib/tokenize.py:226-271`: the
`str` it returns (`"".join(self.tokens)`) or what it raises, the object afterwards, and the
number of `next()` calls. -/
def untokenizeM (it : UIterable) (s : UState) : Except Exn (List Nat) × UState × Nat :=
  match it with
  | .error e => (.error e, s, 0)
  | .ok i =>
    let (r, s, n) := untokLoop i.fin i.items s [] false 0
    (r.map fun _ => s.tokens.flatten, s, n)

/-- What module `untokenize` returns: a `str`, or `bytes` when an `ENCODING` token was seen. -/
inductive UOut where
  | str (s : List Nat)
  | bytes (b : List Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Module `untokenize(iterable)`, `Lib/tokenize.py:327-345`, with the number of `next()` calls. -/
def untokenizeMod (E : UEnc) (it : UIterable) : Except Exn UOut × Nat :=
  let ut := uInit
  let (r, ut, n) := untokenizeM it ut
  match r with
  | .error e => (.error e, n)
  | .ok out =>
    match ut.encoding with
    | some enc => ((E enc out).map UOut.bytes, n)
    | none => (.ok (.str out), n)

end PyLean.PyGrammar.Lexer.TokPy
