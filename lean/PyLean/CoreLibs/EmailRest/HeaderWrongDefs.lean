import PyLean.CoreLibs.EmailRest.Header

/-! Functions that one could write in place of those of header.py, each with one mistake of meaning. They are refuted in HeaderWrong.lean. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- `decodeHeader` with other loops for the words -/
def decodeWith (n : Nat) (blanks : List (O × O × O) → M U O (List (O × O × O))) (one : List (O × O) → O × O × O → M U O (List (O × O))) (col : List O × O × O → O × O → M U O (List O × O × O)) : O → M U O O := fun header => do
  if (← W.test "hasattr(_, '_chunks')" [header]) = true then
    return W.lst (← overP W n (← W.attr "_chunks" header) [] fun l (string, charset) => do
      let e ← W.call "_charset._encode(_, _)" [string, W.str (← W.text charset)]
      return l ++ [W.tup [e, W.str (← W.text charset)]])
  else if (← asks W "ecre.search(_)" [header]) = false then return W.lst [W.tup [header, W.none]] else
  let words ← over W n (← W.call "_.splitlines()" [header]) [] fun words line => do
    let parts ← W.call "ecre.split(_)" [line]
    whileX W (linePart W parts) n (true, words)
  let decoded ← eachX one (← blanks words) []
  let (l, last, lastCs) ← eachX col decoded ([], W.none, W.none)
  return W.lst (l ++ [W.tup [last, lastCs]])
/-- keeps the white space between two encoded words -/
def dhBlanks (n : Nat) : O → M U O O := decodeWith W n (fun w => return w) (decodeOne W) (collapseOne W)
def dropped (words : List (O × O × O)) : M U O (List (O × O × O)) := do
  let drop ← eachX (blankBefore W words) (List.range words.length) []
  return (words.zipIdx.filter fun x => !drop.contains x.2).map (·.1)
/-- puts neighbours without a charset together with no blank between -/
def dhGlue (n : Nat) : O → M U O O := decodeWith W n (dropped W) (decodeOne W) fun (l, last, lastCs) p => do
  let word ← if (← W.test "isinstance(_, str)" [p.1]) = true then W.call "bytes(_, _)" [p.1, W.s "raw-unicode-escape"] else pure p.1
  if W.isNone last = true then return (l, word, p.2) else
  if (← W.test "_ != _" [p.2, lastCs]) = true then return (l ++ [W.tup [last, lastCs]], word, p.2) else
  return (l, ← W.call "_ += _" [last, word], lastCs)
/-- does not add the `=` that are missing -/
def dhPad (n : Nat) : O → M U O O := decodeWith W n (dropped W) (fun l (s, encoding, charset) => do
  if W.isNone encoding = true then return l ++ [(s, charset)] else
  if (← W.test "_ == _" [encoding, W.s "q"]) = true then return l ++ [(← W.call "email.quoprimime.header_decode(_)" [s], charset)] else
  if (← W.test "_ == _" [encoding, W.s "b"]) = true then
    let word ← tryX (W.call "email.base64mime.decode(_)" [s]) (on W "binascii.Error" fun _ => fail W "HeaderParseError" (cs "Base64 decoding error"))
    return l ++ [(word, charset)]
  else failO W "AssertionError" (← add W (W.s "Unexpected encoding: ") encoding)) (collapseOne W)
/-- makes `USASCII` of a charset that is None -/
def mhAscii (n : Nat) : O × Option O × Option O × Option O → M U O O := fun (seq, m, name, ws) => do
  let h ← W.call "Header(maxlinelen=_, header_name=_, continuation_ws=_)" [m.getD W.none, name.getD W.none, ws.getD (W.s " ")]
  overP W n seq () fun _ (s, charset) => do
    let charset ← if W.isNone charset = true then pure (W.glob "USASCII") else asCharset W charset
    do_ W "_.append(_, _)" [h, s, charset]
  return h
/-- leaves out the parts without a charset -/
def mhSkip (n : Nat) : O × Option O × Option O × Option O → M U O O := fun (seq, m, name, ws) => do
  let h ← W.call "Header(maxlinelen=_, header_name=_, continuation_ws=_)" [m.getD W.none, name.getD W.none, ws.getD (W.s " ")]
  overP W n seq () fun _ (s, charset) => do
    if W.isNone charset = false then
      let charset ← asCharset W charset
      do_ W "_.append(_, _)" [h, s, charset]
  return h
def initWithLen (m0 : O → M U O O) (extra : Int) : HeaderArgs O → M U O Unit := fun a => do
  let c := a.charset.getD W.none
  let c ← if W.isNone c = true then pure (W.glob "USASCII") else asCharset W c
  W.setattr "_charset" a.self c
  W.setattr "_continuation_ws" a.self (a.ws.getD (W.s " "))
  W.setattr "_chunks" a.self (W.lst [])
  let s := a.s.getD W.none
  if W.isNone s = false then do_ W "_.append(_, _, _)" [a.self, s, c, a.errors.getD (W.s "strict")]
  W.setattr "_maxlinelen" a.self (← m0 (a.maxlinelen.getD W.none))
  let name := a.headerName.getD W.none
  if W.isNone name = true then W.setattr "_headerlen" a.self (W.int 0) else W.setattr "_headerlen" a.self (W.int ((← W.num "len(_)" [name]) + extra))
/-- takes 76 as the line length where none is given -/
def hiZero : HeaderArgs O → M U O Unit := initWithLen W (fun m => return if W.isNone m = true then W.int 76 else m) 2
/-- forgets the blank after the colon of the header's name -/
def hiColon : HeaderArgs O → M U O Unit := initWithLen W (fun m => return if W.isNone m = true then W.int 78 else m) 1
/-- `headerStr` with a rule for what goes between two chunks -/
def strWith (n : Nat) (between : Bool → List O) : O → M U O O := fun self => do
  do_ W "_._normalize()" [self]
  let u ← overP W n (← W.attr "_chunks" self) [] fun u (string, charset) => do
    let string ← if (← W.test "_ == _" [charset, W.s "unknown-8bit"]) = true then do
      W.call "_.decode(_, _)" [← W.call "_.encode(_, _)" [string, W.s "ascii", W.s "surrogateescape"], W.s "ascii", W.s "replace"] else pure string
    return u ++ between u.isEmpty ++ [string]
  join W "" (W.lst u)
/-- puts a blank between any two chunks -/
def hsAlways (n : Nat) : O → M U O O := strWith W n fun e => if e = true then [] else [W.s " "]
/-- joins the chunks with nothing between -/
def hsNever (n : Nat) : O → M U O O := strWith W n fun _ => []
/-- has its own text at the left -/
def heTurned : O × O → M U O O := fun (self, other) => do W.call "_ == _" [W.str (← W.text self), other]
/-- compares the texts of both, so that a header is equal to any object with that text -/
def heText : O × O → M U O O := fun (self, other) => do
  let a ← W.text self
  W.call "_ == _" [W.str (← W.text other), W.str a]
/-- `headerAppend` with what a UnicodeEncodeError does, and what is done before the test -/
def appendWith (bad : O → O → M U O O) (early : Bool) : O × O × Option O × Option O → M U O Unit := fun (self, s, charset, errors) => do
  let errors := errors.getD (W.s "strict")
  let c := charset.getD W.none
  let c ← if W.isNone c = true then W.attr "_charset" self else asCharset W c
  let s ← if (← W.test "isinstance(_, str)" [s]) = true then pure s else do
    let i ← orV W (← W.attr "input_codec" c) (return W.s "us-ascii")
    if (← W.test "_ == _" [i, W.s "unknown-8bit"]) = true then W.call "_.decode(_, _)" [s, W.s "us-ascii", W.s "surrogateescape"] else W.call "_.decode(_, _)" [s, i, errors]
  if early = true then do_ W "_.append(_)" [← W.attr "_chunks" self, W.tup [s, c]]
  let o ← orV W (← W.attr "output_codec" c) (return W.s "us-ascii")
  let c ← if (← W.test "_ != _" [o, W.s "unknown-8bit"]) = false then pure c else
    tryX (do do_ W "_.encode(_, _)" [s, o, errors]; return c) (on W "UnicodeEncodeError" (bad o))
  if early = false then do_ W "_.append(_)" [← W.attr "_chunks" self, W.tup [s, c]]
/-- takes utf-8 for every text that the charset cannot encode -/
def haUtf8 : O × O × Option O × Option O → M U O Unit := appendWith W (fun _ _ => return W.glob "UTF8") false
/-- stores the text before it is tested, so that it stays when an exception is raised -/
def haLate : O × O × Option O × Option O → M U O Unit := appendWith W (fun o e => do if (← W.test "_ != _" [o, W.s "us-ascii"]) = true then raise e else return W.glob "UTF8") true
/-- knows only white space -/
def ncSpace : O × O → M U O O := fun (_, s) => W.call "_.isspace()" [s]
/-- takes a quotation mark for one of the characters, and not the backslash -/
def ncQuote : O × O → M U O O := fun (_, s) => do
  orV W (← W.call "_.isspace()" [s]) (do return W.bool (← TextLibs.Op.oneOf W s ["(", ")", "\""]))
/-- `headerEncode2` with the line length for 0, the last transition, and what is done with an embedded header -/
def encodeWith2 (n : Nat) (zero : Int) (last : Bool) (bad : O → M U O O) : O × Option O × Option O × Option O → M U O O := fun (self, chars, m, sep) => do
  do_ W "_._normalize()" [self]
  let m := m.getD W.none
  let m ← if W.isNone m = true then W.attr "_maxlinelen" self else pure m
  let m := if (← W.test "_ == _" [m, W.int 0]) = true then W.int zero else m
  let hl ← W.attr "_headerlen" self
  let ws ← W.attr "_continuation_ws" self
  let fm ← W.call "_ValueFormatter(_, _, _, _)" [hl, m, ws, chars.getD (W.s ";, \t")]
  let _ ← overP W n (← W.attr "_chunks" self) (W.none, W.none, W.none) (encodeChunk W n self fm)
  if last = true then if (← W.truth (← W.attr "_chunks" self)) = true then do_ W "_.add_transition()" [fm]
  let value ← W.call "_._str(_)" [fm, sep.getD (W.s "\n")]
  if (← asks W "_embedded_header.search(_)" [value]) = true then bad value else return value
def embedded (value : O) : M U O O := do failO W "HeaderParseError" (← W.call "_.format(_)" [W.s "header value appears to contain an embedded header: {!r}", value])
/-- takes a line length of 0 as it is, so that every place is split -/
def enZero (n : Nat) : O × Option O × Option O × Option O → M U O O := encodeWith2 W n 0 true (embedded W)
/-- gives a value with an embedded header to the caller -/
def enSilent (n : Nat) : O × Option O × Option O × Option O → M U O O := encodeWith2 W n 1000000 true fun v => return v
/-- does not add the transition at the end -/
def enNoTransition (n : Nat) : O × Option O × Option O × Option O → M U O O := encodeWith2 W n 1000000 false (embedded W)
/-- joins the texts of a run with nothing between -/
def noJoin (n : Nat) : O → M U O Unit := fun self => do
  let (chunks, lastCs, last) ← overP W n (← W.attr "_chunks" self) ([], W.none, []) fun (chunks, lastCs, last) p => do
    if (← W.test "_ == _" [p.2, lastCs]) = true then return (chunks, lastCs, last ++ [p.1]) else
    let chunks ← if W.isNone lastCs = true then pure chunks else pure (chunks ++ [W.tup [← join W "" (W.lst last), lastCs]])
    return (chunks, p.2, [p.1])
  let chunks ← if last.isEmpty = true then pure chunks else pure (chunks ++ [W.tup [← join W "" (W.lst last), lastCs]])
  W.setattr "_chunks" self (W.lst chunks)
/-- forgets the last run -/
def noLast (n : Nat) : O → M U O Unit := fun self => do
  let (chunks, _, _) ← overP W n (← W.attr "_chunks" self) ([], W.none, []) (normalizeChunk W)
  W.setattr "_chunks" self (W.lst chunks)

/-- counts the white space of continuation lines as one character -/
def fiLen : O × O × O × O × O → M U O Unit := fun (self, hl, m, ws, chars) => do
  W.setattr "_maxlen" self m
  W.setattr "_continuation_ws" self ws
  let _ ← W.num "len(_)" [ws]
  W.setattr "_continuation_ws_len" self (W.int 1)
  W.setattr "_splitchars" self chars
  W.setattr "_lines" self (W.lst [])
  W.setattr "_current_line" self (← W.call "_Accumulator(_)" [hl])
/-- does not count the header's name on the first line -/
def fiNoHeader : O × O × O × O × O → M U O Unit := fun (self, hl, m, ws, chars) => formatterInit W (self, W.int 0, m, ws, chars)
/-- leaves the current line out -/
def fjNoFlush : O × O → M U O O := fun (self, sep) => do W.call "_.join(_)" [sep, ← W.attr "_lines" self]
/-- joins first and ends the line then -/
def fjTurned : O × O → M U O O := fun (self, sep) => do
  let r ← W.call "_.join(_)" [sep, ← W.attr "_lines" self]
  do_ W "_.newline()" [self]
  return r
/-- joins with a carriage return and a line feed -/
def fsCrlf : O → M U O O := fun self => W.call "_._str(_)" [self, W.s "\r\n"]
/-- joins with nothing -/
def fsPlain : O → M U O O := fun self => W.call "_._str(_)" [self, W.s ""]
/-- keeps a transition at the end of the line -/
def nlKeeps : O → M U O Unit := fun self => do
  let e ← W.call "_.pop()" [← cur W self]
  do_ W "_.push(*_)" [← cur W self, e]
  if (← W.num "len(_)" [← cur W self]) > 0 then
    let lines ← W.attr "_lines" self
    do_ W "_.append(_)" [lines, ← curText W self]
  do_ W "_.reset()" [← cur W self]
/-- makes a line of its own of white space -/
def nlOwnLine : O → M U O Unit := fun self => do
  let e ← W.call "_.pop()" [← cur W self]
  if (← W.test "_ != _" [e, W.tup [W.s " ", W.s ""]]) = true then do_ W "_.push(*_)" [← cur W self, e]
  if (← W.num "len(_)" [← cur W self]) > 0 then
    let lines ← W.attr "_lines" self
    do_ W "_.append(_)" [lines, ← curText W self]
  do_ W "_.reset()" [← cur W self]
/-- pushes empty white space -/
def atEmpty : O → M U O Unit := fun self => do do_ W "_.push(_, _)" [← cur W self, W.s "", W.s ""]
/-- pushes the blank as text -/
def atTurned : O → M U O Unit := fun self => do do_ W "_.push(_, _)" [← cur W self, W.s "", W.s " "]
/-- appends the first line also if it is None -/
def feFirst (n : Nat) : O × O × O × O → M U O Unit := fun (self, fws, string, charset) => do
  if W.isNone (← W.attr "header_encoding" charset) = true then do_ W "_._ascii_split(_, _, _)" [self, fws, string, ← W.attr "_splitchars" self] else
  let l ← W.call "_.header_encode_lines(_, _)" [charset, string, ← W.call "_._maxlengths()" [self]]
  match ← tryX (do return some (← W.call "_.pop(_)" [l, W.int 0])) (on W "IndexError" fun _ => return none) with
  | none => return ()
  | some first => do_ W "_._append_chunk(_, _)" [self, fws, first]
/-- makes a line of its own of the last line too, so that nothing can follow on it -/
def feLast (n : Nat) : O × O × O × O → M U O Unit := fun (self, fws, string, charset) => do
  if W.isNone (← W.attr "header_encoding" charset) = true then do_ W "_._ascii_split(_, _, _)" [self, fws, string, ← W.attr "_splitchars" self] else
  let l ← W.call "_.header_encode_lines(_, _)" [charset, string, ← W.call "_._maxlengths()" [self]]
  match ← tryX (do return some (← W.call "_.pop(_)" [l, W.int 0])) (on W "IndexError" fun _ => return none) with
  | none => return ()
  | some first =>
    if W.isNone first = false then do_ W "_._append_chunk(_, _)" [self, fws, first]
    do_ W "_.newline()" [self]
    over W n l () fun _ line => do
      let lines ← W.attr "_lines" self
      do_ W "_.append(_)" [lines, ← add W (← W.attr "_continuation_ws" self) line]
/-- gives the whole length for the first line -/
def mlFull (n : Nat) : O → M U O Unit := fun self => do
  do_ W "yield _" [← W.attr "_maxlen" self]
  whileX W (fun _ => do
    let m ← W.attr "_maxlen" self
    do_ W "yield _" [← W.call "_ - _" [m, ← W.attr "_continuation_ws_len" self]]
    return .inl ()) n ()
/-- ends after two items -/
def mlOnce (n : Nat) : O → M U O Unit := fun self => do
  let m ← W.attr "_maxlen" self
  do_ W "yield _" [← W.call "_ - _" [m, W.int (← W.num "len(_)" [← cur W self])]]
  let m ← W.attr "_maxlen" self
  do_ W "yield _" [← W.call "_ - _" [m, ← W.attr "_continuation_ws_len" self]]
/-- splits at each blank or tab alone -/
def asOne (n : Nat) : O × O × O × O → M U O Unit := fun (self, fws, string, _) => do
  let parts ← W.call "re.split(_, _)" [W.s "([ \t])", ← add W fws string]
  if (← W.truth (← idx W parts (W.int 0))) = true then do_ W "_[:_] = _" [parts, W.int 0, W.lst [W.s ""]] else do_ W "_.pop(_)" [parts, W.int 0]
  let it ← W.call "iter(_)" [parts]
  whileX W (fun _ => do
    match ← W.next it with
    | none => return .inr ()
    | some fws => match ← W.next it with
      | none => return .inr ()
      | some part => do_ W "_._append_chunk(_, _)" [self, fws, part]; return .inl ()) n ()
/-- drops the white space before the text -/
def asDrop (n : Nat) : O × O × O × O → M U O Unit := fun (self, _, string, c) => asciiSplit W n (self, W.s "", string, c)
/-- splits a line also if it has just the length that is allowed -/
def acOver (n : Nat) : O × O × O → M U O Unit := fun (self, fws, string) => do
  do_ W "_.push(_, _)" [← cur W self, fws, string]
  let len ← W.num "len(_)" [← cur W self]
  if (← W.test "_ > _" [W.int (len + 1), ← W.attr "_maxlen" self]) = true then
    let r ← W.call "_.pop_from(_)" [← cur W self, W.int 1]
    do_ W "_.reset(_)" [← cur W self, r]
/-- forgets the parts that go to the next line -/
def acLose (n : Nat) : O × O × O → M U O Unit := fun (self, fws, string) => do
  do_ W "_.push(_, _)" [← cur W self, fws, string]
  let len ← W.num "len(_)" [← cur W self]
  if (← W.test "_ > _" [W.int len, ← W.attr "_maxlen" self]) = true then
    match ← splitPlace W n self with
    | some i =>
      let _ ← W.call "_.pop_from(_)" [← cur W self, W.int i]
      let lines ← W.attr "_lines" self
      do_ W "_.append(_)" [lines, ← curText W self]
      do_ W "_.reset()" [← cur W self]
    | none => return ()

/-- always begins with the size 0 -/
def aiZero : O × Option O → M U O Unit := fun (self, _) => accInit W (self, none)
/-- does not call the `__init__` of list -/
def aiNoList : O × Option O → M U O Unit := fun (self, size) => W.setattr "_initial_size" self (size.getD (W.int 0))
/-- stores the text before the white space -/
def apTurned : O × O × O → M U O Unit := fun (self, fws, string) => do_ W "_.append(_)" [self, W.tup [string, fws]]
/-- appends white space and text as two parts -/
def apTwo : O × O × O → M U O Unit := fun (self, fws, string) => do
  do_ W "_.append(_)" [self, fws]
  do_ W "_.append(_)" [self, string]
/-- leaves the parts in the list -/
def pfKeeps : O × Option O → M U O O := fun (self, i) => W.call "_[_:]" [self, i.getD (W.int 0)]
/-- empties the list -/
def pfAll : O × Option O → M U O O := fun (self, i) => do
  let popped ← W.call "_[_:]" [self, i.getD (W.int 0)]
  do_ W "_[_:] = _" [self, W.int 0, W.lst []]
  return popped
/-- raises the IndexError of list for no parts -/
def poRaises : O → M U O O := fun self => W.call "super().pop()" [self]
/-- gives None for no parts -/
def poNone : O → M U O O := fun self => do if (← W.num "_.part_count()" [self]) = 0 then return W.none else W.call "super().pop()" [self]
/-- counts the parts -/
def alParts (n : Nat) : O → M U O O := fun self => do return W.int (← W.num "_.part_count()" [self])
/-- does not count the initial size -/
def alNoSize (n : Nat) : O → M U O O := fun self => do
  let it ← W.call "iter(_)" [self]
  let _ ← W.num "._initial_size" [self]
  let k ← TextLibs.Sh.forX W (fun k p => do
    let (fws, part) ← W.pair p
    let a ← W.num "len(_)" [fws]
    return k + (a + (← W.num "len(_)" [part]))) it n 0
  return W.int k
/-- leaves the white space out -/
def asText (n : Nat) : O → M U O O := fun self => do join W "" (W.lst (← overP W n self [] fun l (_, part) => do return l ++ [← join W "" (W.tup [part])]))
/-- puts a blank between the parts -/
def asLines (n : Nat) : O → M U O O := fun self => do join W " " (W.lst (← overP W n self [] fun l (fws, part) => do return l ++ [← join W "" (W.tup [fws, part])]))
/-- keeps the parts that are there and adds the new ones -/
def arKeeps : O × Option O → M U O Unit := fun (self, v) => do
  let v := v.getD W.none
  do_ W "_.extend(_)" [self, if W.isNone v = true then W.lst [] else v]
  W.setattr "_initial_size" self (W.int 0)
/-- keeps the initial size, so that every line is as short as the first -/
def arSize : O × Option O → M U O Unit := fun (self, v) => do
  let v := v.getD W.none
  do_ W "_[:] = _" [self, if W.isNone v = true then W.lst [] else v]
/-- does not look whether there is a header's name on the line -/
def aoHeader : O → M U O O := fun self => do if (← W.truth self) = false then return W.bool true else W.call "_.isspace()" [W.str (← W.text self)]
/-- says no for an empty line, as `isspace()` does -/
def aoEmpty : O → M U O O := fun self => do if (← W.num "._initial_size" [self]) ≠ 0 then return W.bool false else W.call "_.isspace()" [W.str (← W.text self)]
/-- gives `len()`, the number of characters -/
def cnLen : O → M U O O := fun self => do return W.int (← W.num "len(_)" [self])
/-- leaves the last part out -/
def cnMinus : O → M U O O := fun self => do W.call "_ - _" [← W.call "super().__len__()" [self], W.int 1]
end
end PyLean.CoreLibs.EmailRest
