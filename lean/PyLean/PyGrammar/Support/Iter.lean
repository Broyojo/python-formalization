import PyLean.PyGrammar.Support.Peg
import PyLean.PyGrammar.Support.StateLaw

/-!
`Parser/tokenizer/readline_tokenizer.c`, the constructor of `Parser/tokenizer/utf8_tokenizer.c`, and `Python/Python-tokenize.c`, CPython
3.15.2, one Lean function per C function with the same branches in the same order.

`readline` is an arbitrary function of the state of the tokenizer: it may return any object, raise, and, since it may run the same
iterator again, leave any other state. The codec, `_PyTokenizer_Get`, `_PyTokenizer_ensure_utf8`, `_PyTokenizer_translate_newlines` and
`PyErr_ProgramTextObject` are arbitrary too. Limits: allocation succeeds unless a function says otherwise; the buffer has no NUL after its
text but the one that ends it, and what an earlier line left behind that is not kept (nothing reads it).
-/

namespace PyLean.PyGrammar.Support

open PyLean.PyGrammar.Lexer (E_OK E_EOF E_ERROR E_DECODE utf8Decode utf8Encode)

/-- An object that Python code returns: `bytes`, `str` (code points, surrogates included), or one of another type. -/
inductive Obj
  | bytes (b : List Nat)
  | str (cs : List Nat)
  | other

/-- `PyObject_CallNoArgs(tok->readline)`: the object or the exception, and the state after it. -/
abbrev Readline := Tok → Except Exn Obj × Tok
/-- `PyUnicode_Decode(bytes, encoding, "replace")`. -/
abbrev Codec := List Nat → List Nat → Except Exn (List Nat)

/-- `PyUnicode_AsUTF8AndSize` -/
def asUtf8 (cs : List Nat) : Except Exn (List Nat) := if cs.any isSurrogate then .error (surrogateExn cs) else .ok (utf8Encode cs)

/-- `line`, `Parser/tokenizer/readline_tokenizer.c:22-42`: the text of what `readline` returned, or the exception that is set. -/
def lineObject (dec : Codec) (encoding : Option (List Nat)) (raw : Obj) : Except Exn (List Nat) :=
  match encoding with
  | some enc =>
    match raw with
    | .bytes b => dec enc b
    | _ => .error (mkExn "TypeError" "readline() returned a non-bytes object")
  | none =>
    match raw with
    | .str line => .ok line
    | _ => .error (mkExn "TypeError" "readline() returned a non-string object")

/-- `tok_readline_string`, `Parser/tokenizer/readline_tokenizer.c:10-68`; `room` says whether `_PyLexer_tok_reserve_buf` gets as many
bytes as it asks for. -/
def readlineString (call : Readline) (dec : Codec) (room : Tok → Nat → Bool) (s : Tok) : Bool × Tok :=
  let r := call s
  let s := r.2
  let fail (e : Exn) : Bool × Tok := (false, errorRet { s with err := some e })
  let append (line : List Nat) : Bool × Tok :=
    match asUtf8 line with
    | .error e => fail e
    | .ok buf =>
      if !room s (buf.length + 2) then (false, { s with done := 15 })
      else
        let s := { s with mem := (s.mem ++ List.replicate (s.inp - s.mem.length) 0).take s.inp ++ buf }
        let s := { s with inp := s.inp + buf.length }
        (true, { s with lineStart := s.cur })
  match r.1 with
  | .error e => if e.isA "StopIteration" then (true, { s with err := none }) else fail e
  | .ok raw => match lineObject dec s.encoding raw with
    | .error e => fail e
    | .ok line => append line

/-- `tok_underflow_readline`, `Parser/tokenizer/readline_tokenizer.c:71-102`; `ensure` is `_PyTokenizer_ensure_utf8(tok->cur, tok,
tok->lineno)`. -/
def underflowReadline (call : Readline) (dec : Codec) (room : Tok → Nat → Bool) (ensure : Underflow) (s : Tok) : Bool × Tok :=
  let s := if s.start = none && s.modeIndex = 0 then { s with cur := s.buf, inp := s.buf } else s
  let r := readlineString call dec room s
  let s := r.2
  if !r.1 then (false, s)
  else if s.inp = s.cur then (false, { s with done := E_EOF })
  else
    let s := { s with implicitNewline := false }
    let s := if s.at (s.inp - 1) ≠ 10 then
        let s := { s with mem := (s.mem ++ List.replicate (s.inp - s.mem.length) 0).take s.inp ++ [10] }
        let s := { s with inp := s.inp + 1 }
        { s with implicitNewline := true }
      else s
    let s := { s with lineno := s.lineno + 1 }
    let s := { s with col := 0 }
    let r : Bool × Tok := if s.encoding.isNone then ensure s else (true, s)
    if !r.1 then (false, errorRet r.2) else (decide (r.2.done = E_OK), r.2)

/-- The numbers of the two functions that `tok->underflow` is set to here. -/
def UNDERFLOW_READLINE : Int := 1
def UNDERFLOW_STRING : Int := 2

/-- `_PyTokenizer_FromReadline`, `Parser/tokenizer/readline_tokenizer.c:105-131`: `room` allocations succeed, the buffer is at `b`, the
copy of `enc` at `e`, and the object `readline` at `o`. The result is the state with the text that `encoding` points to, and the exception
that is set. -/
def fromReadline (room : Nat) (b e o : Int) (enc : Option (List Nat)) (_execInput _preserveCrlf : Bool) (err : Option Exn) :
    Option (Raw × Option (List Nat)) × Option Exn :=
  match tokNew (decide (0 < room)) err with
  | (none, err) => (none, err)
  | (some t, err) =>
    if room < 2 then (none, some noMemory)
    else
      let t := { t with buf := b }
      let t := { t with inp := t.buf, cur := t.buf }
      let t := { t with stop := t.buf + 8192 }
      let t := { t with fp := 0 }
      match enc with
      | some s =>
        if room < 3 then (none, some noMemory)
        else
          let t := { t with encoding := e }
          let t := { t with decodingState := 2 }
          let t := { t with underflow := UNDERFLOW_READLINE }
          (some ({ t with readline := o }, some s), err)
      | none =>
        let t := { t with decodingState := 2 }
        let t := { t with underflow := UNDERFLOW_READLINE }
        (some ({ t with readline := o }, none), err)

/-- `_PyTokenizer_translate_newlines(str, exec_input, preserve_crlf, tok)`: the new text, or `NULL` with the exception. -/
abbrev Translate := List Nat → Bool → Bool → Option (List Nat)

/-- What the pointers of a tokenizer over a string point to. -/
structure Texts where
  source : List Nat
  encoding : List Nat
  deriving DecidableEq

/-- `_PyTokenizer_FromUTF8`, `Parser/tokenizer/utf8_tokenizer.c:31-55`: two allocations here, besides that of the text, which is at `b`. -/
def fromUtf8 (translate : Translate) (room : Nat) (b e : Int) (str : List Nat) (execInput preserveCrlf : Bool) (err : Option Exn) :
    Option (Raw × Texts) × Option Exn :=
  match tokNew (decide (0 < room)) err with
  | (none, err) => (none, err)
  | (some t, err) =>
    match translate str execInput preserveCrlf with
    | none => (none, some noMemory)
    | some translated =>
      let t := { t with input := b }
      let t := { t with decodingState := 2 }
      let t := { t with enc := 0 }
      let t := { t with str := b }
      if room < 2 then (none, some noMemory)
      else
        let t := { t with encoding := e }
        let t := { t with inp := b, cur := b, buf := b }
        let t := { t with stop := b }
        (some ({ t with underflow := UNDERFLOW_STRING }, ⟨translated, UTF8⟩), err)

/-! ### `Python/Python-tokenize.c` -/

/-- `tokenizeriterobject`, `Python/Python-tokenize.c:33-43`. -/
structure Iter where
  tok : Tok := {}
  done : Bool := false
  lastLine : Option (List Nat) := none
  lastLineno : Int := 0
  lastEndLineno : Int := 0
  /-- `byte_col_offset_diff` -/
  diff : Int := 0
  deriving DecidableEq, Repr, Inhabited

def STRING_NAME : List Nat := ofS "<string>"

/-- `tokenizeriter_new_impl`, `Python/Python-tokenize.c:57-86`: `room` allocations succeed before `make`, which is
`_PyTokenizer_FromReadline(readline, encoding, 1, 1)`, a state or `NULL` with an exception. -/
def iterNew (room : Nat) (make : Option (List Nat) → Bool → Bool → Except Exn Tok) (extra : Bool) (encoding : Option (List Nat)) :
    Except Exn Iter :=
  if room < 1 then .error noMemory
  else
    let filename := STRING_NAME
    if room < 2 then .error noMemory
    else match make encoding true true with
      | .error e => .error e
      | .ok tok =>
        let self : Iter := { tok := tok, done := true, lastLineno := -7, lastEndLineno := -7, diff := -7 }
        let self := { self with tok := { self.tok with filename := some filename } }
        let self := if extra then { self with tok := { self.tok with extra := true } } else self
        let self := { self with done := false }
        let self := { self with lastLine := none }
        let self := { self with diff := 0 }
        let self := { self with lastLineno := 0 }
        .ok { self with lastEndLineno := 0 }

/-- `PyErr_ProgramTextObject(filename, lineno)`: that line of the file of this name, if there is one. -/
abbrev ProgramText := Option (List Nat) → Int → Option (List Nat)

def excOf (c : String) (msg : String) (loc : Option Loc) : Exn :=
  ⟨(match c with
    | "IndentationError" => ["IndentationError", "SyntaxError", "Exception"]
    | "TabError" => ["TabError", "IndentationError", "SyntaxError", "Exception"]
    | "KeyboardInterrupt" => ["KeyboardInterrupt"]
    | c => [c, "Exception"]) ++ ["BaseException", "object"], msg, loc⟩

/-- `_tokenizer_error`, `Python/Python-tokenize.c:89-182`. `PyUnicode_DecodeUTF8` refuses the size -1 of an empty buffer with `MemoryError`
(`Objects/unicodeobject.c:5331-5334`). -/
def tokenizerError (prog : ProgramText) (it : Iter) : Int × Iter :=
  let t := it.tok
  let set (e : Exn) : Iter := { it with tok := { t with err := some e } }
  let size : Int := (t.inp : Int) - t.buf
  let report (cls msg : String) : Int × Iter :=
    if size - 1 < 0 then (-1, set noMemory) else
    let line := utf8Decode (t.bytes t.buf (size - 1).toNat)
    let offset := offsetStr line size.toNat
    if offset.1 = -1 then (-1, { it with tok := { t with err := offset.2 } })
    else (0, set (excOf cls msg (some ⟨t.filename, some t.lineno, some offset.1, some line, none, none⟩)))
  if t.err.isSome then (-1, it)
  else if t.done = 13 then report "SyntaxError" "invalid token"
  else if t.done = 11 then
    let col := if size < 0 then 0 else toInt32 size
    (-1, set (excOf "SyntaxError" "unexpected EOF in multi-line statement" (some ⟨t.filename, some t.lineno,
      if col ≥ 0 then some col else none, prog t.filename t.lineno, if t.lineno ≥ 0 then some t.lineno else none, none⟩)))
  else if t.done = 21 then report "IndentationError" "unindent does not match any outer indentation level"
  else if t.done = 12 then (-1, set (excOf "KeyboardInterrupt" "" none))
  else if t.done = 15 then (-1, set noMemory)
  else if t.done = 18 then report "TabError" "inconsistent use of tabs and spaces in indentation"
  else if t.done = 20 then report "IndentationError" "too many levels of indentation"
  else if t.done = 25 then report "SyntaxError" "unexpected character after line continuation character"
  else report "SyntaxError" "unknown tokenization error"

/-- `_get_current_line`, `Python/Python-tokenize.c:185-203`: the line, the new `*line_changed`, and the iterator. -/
def currentLine (it : Iter) (lineStart : Nat) (size : Int) (changed : Bool) : Option (List Nat) × Bool × Iter :=
  if it.tok.lineno ≠ it.lastLineno then
    let line := utf8Decode (it.tok.bytes lineStart size.toNat)
    let it := { it with lastLine := some line }
    let it := { it with diff := 0 }
    (some line, changed, it)
  else (it.lastLine, false, it)

/-- `_get_col_offsets`, `Python/Python-tokenize.c:206-240`: `*col_offset`, `*end_col_offset` and the iterator, from the first two of
them. If the token has an end but no start on `line_start` or after, the C code reads before the line; here that counts as column 0. -/
def colOffsets (it : Iter) (start stop : Option Nat) (lineStart : Nat) (line : List Nat) (changed : Bool) (lineno endLineno : Int)
    (col ecol : Int) : Int × Int × Iter :=
  let note (it : Iter) (e : Option Exn) : Iter := match e with
    | some e => { it with tok := { it.tok with err := some e } }
    | none => it
  let r : Nat × Int × Iter := match start with
    | some a =>
      if a ≥ lineStart then
        let byteOffset := a - lineStart
        if changed then
          let c := offsetLine line 0 byteOffset
          (byteOffset, c.1, { note it c.2 with diff := (byteOffset : Int) - c.1 })
        else (byteOffset, (byteOffset : Int) - it.diff, it)
      else (0, col, it)
    | none => (0, col, it)
  let byteOffset := r.1
  let col := r.2.1
  let it := r.2.2
  let q : Int × Iter := match stop with
    | some b =>
      if b ≥ it.tok.lineStart then
        let endByte := b - it.tok.lineStart
        if lineno = endLineno then
          let n := offsetLine line byteOffset endByte
          (col + n.1, { note it n.2 with diff := it.diff + ((b : Int) - (start.getD 0 : Int) - n.1) })
        else
          let e := offsetRaw (cstr (it.tok.from it.tok.lineStart)) endByte
          (e, { it with diff := it.diff + ((endByte : Int) - e) })
      else (ecol, it)
    | none => (ecol, it)
  let it := { q.2 with lastLineno := lineno }
  (col, q.1, { it with lastEndLineno := endLineno })

/-- `_PyTokenizer_Get(tok, &token)` with a token after `_PyToken_Init`: the type, its text and the state. -/
abbrev Get := Tok → Int × Option Nat × Option Nat × Tok

/-- The tuple `(type, str, (lineno, col), (end_lineno, end_col), line)`. -/
structure Item where
  type : Int
  str : List Nat
  lineno : Int
  col : Int
  endLineno : Int
  endCol : Int
  line : List Nat
  deriving DecidableEq, Repr

/-- The label `exit`, `Python/Python-tokenize.c:342-349`. -/
def exitNext (r : Option Item) (type : Int) (it : Iter) : Option Item × Iter := (r, if type = 0 then { it with done := true } else it)

/-- `Python/Python-tokenize.c:307-337`: what `tok_extra_tokens` changes in the numbers and the text; `t` is `*it->tok`. A string that
`Py_DECREF` has let go of for `NEWLINE` is still used if the newline was added; it is then empty or one character, which never dies. -/
def adjustItem (t : Tok) (trailing : Bool) (v : Item) : Item :=
  let v := if trailing then { v with lineno := v.lineno + 1, endLineno := v.lineno + 1, col := 0, endCol := 0 } else v
  if v.type > 6 && v.type < 55 then { v with type := 55 }
  else if v.type = 4 then
    let v := if !t.implicitNewline then
        if t.at (t.start.getD 0) = 13 then { v with str := [13, 10] } else { v with str := [10] }
      else v
    { v with endCol := v.endCol + 1 }
  else if v.type = 66 then if t.implicitNewline then { v with str := [] } else v
  else v

/-- `Python/Python-tokenize.c:277-341`, for a token whose text is `str`. -/
def nextItem (it : Iter) (type : Int) (start stop : Option Nat) (str : List Nat) : Option Item × Iter :=
  let trailing := type = 0 || (type = 6 && it.tok.done = E_EOF)
  let lineStart := if isStringLit type then it.tok.multiLineStart else it.tok.lineStart
  let l : Option (List Nat) × Bool × Iter :=
    if it.tok.extra && trailing then (some [], true, it)
    else
      let size : Int := (it.tok.inp : Int) - lineStart
      let size := if size ≥ 1 && it.tok.implicitNewline then size - 1 else size
      currentLine it lineStart size true
  match l.1 with
  | none => exitNext none type l.2.2
  | some line =>
    let lineno := if isStringLit type then l.2.2.tok.firstLineno else l.2.2.tok.lineno
    let endLineno := l.2.2.tok.lineno
    let c := colOffsets l.2.2 start stop lineStart line l.2.1 lineno endLineno (-1) (-1)
    let it := c.2.2
    let v : Item := ⟨type, str, lineno, c.1, endLineno, c.2.1, line⟩
    let v := if it.tok.extra then adjustItem it.tok trailing v else v
    exitNext (some v) v.type it

/-- `str`, `Python/Python-tokenize.c:266-275`: the text of the token, or the exception that is set. -/
def tokenText (t : Tok) (start stop : Option Nat) : Except Exn (List Nat) :=
  match start, stop with
  | some a, some b => decodeStrict (t.bytes a (b - a))
  | _, _ => .ok []

/-- `tokenizeriter_next`, `Python/Python-tokenize.c:243-350`. -/
def iterNext (get : Get) (prog : ProgramText) (it : Iter) : Option Item × Iter :=
  let g := get it.tok
  let type := g.1
  let start := g.2.1
  let stop := g.2.2.1
  let it := { it with tok := g.2.2.2 }
  if type = ERRORTOKEN then
    let it := if it.tok.err = none then (tokenizerError prog it).2 else it
    exitNext none type it
  else if it.done || type = ERRORTOKEN then
    let it := { it with tok := { it.tok with err := some (excOf "StopIteration" "EOF" none) } }
    exitNext none type { it with done := true }
  else
    match tokenText it.tok start stop with
    | .error e => exitNext none type { it with tok := { it.tok with err := some e } }
    | .ok str => nextItem it type start stop str

end PyLean.PyGrammar.Support
