import PyLean.CoreLibs.EmailRest.RBase

/-! Lib/email/header.py, CPython 3.15.2, over the world of steps. `part_count()` and `_initial_size` are read as numbers. -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV)
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX cs)

section
variable {U O : Type} (W : World U O)

/-- `a and m` as a value -/
def andV (a : O) (m : M U O O) : M U O O := do if (← W.truth a) = true then m else return a
/-- `x in (None, 'us-ascii')` -/
def noCharset (x : O) : M U O Bool := if W.isNone x = true then return true else do
  if (← W.test "_ == _" [x, W.none]) = true then return true else W.test "_ == _" [x, W.s "us-ascii"]

/-! ### decode_header, make_header -/

/-- One part of a line between encoded words, and the encoded word after it, Lib/email/header.py:94-105 -/
def linePart (parts : O) (v : Bool × List (O × O × O)) : M U O ((Bool × List (O × O × O)) ⊕ List (O × O × O)) := do
  if (← W.truth parts) = false then return .inr v.2 else
  let u ← W.call "_.pop(_)" [parts, W.int 0]
  let u ← if v.1 = true then W.call "_.lstrip()" [u] else pure u
  let words := if (← W.truth u) = true then v.2 ++ [(u, W.none, W.none)] else v.2
  if (← W.truth parts) = true then
    let charset ← W.call "_.lower()" [← W.call "_.pop(_)" [parts, W.int 0]]
    let encoding ← W.call "_.lower()" [← W.call "_.pop(_)" [parts, W.int 0]]
    let encoded ← W.call "_.pop(_)" [parts, W.int 0]
    return .inl (false, words ++ [(encoded, encoding, charset)])
  else return .inl (false, words)
/-- Is the word before this one only white space between two encoded words, Lib/email/header.py:109-111 -/
def blankBefore (words : List (O × O × O)) (drop : List Nat) (n : Nat) : M U O (List Nat) := do
  match words[n]?, words[n - 1]?, words[n - 2]? with
  | some w, some b, some a =>
    if n ≤ 1 then return drop else
    if (← W.truth w.2.1) = false then return drop else
    if (← W.truth a.2.1) = false then return drop else
    if (← asks W "_.isspace()" [b.1]) = true then return drop ++ [n - 1] else return drop
  | _, _, _ => return drop
/-- Lib/email/header.py:119-140 -/
def decodeOne (l : List (O × O)) (w : O × O × O) : M U O (List (O × O)) := do
  let (s, encoding, charset) := w
  if W.isNone encoding = true then return l ++ [(s, charset)] else
  if (← W.test "_ == _" [encoding, W.s "q"]) = true then return l ++ [(← W.call "email.quoprimime.header_decode(_)" [s], charset)] else
  if (← W.test "_ == _" [encoding, W.s "b"]) = true then
    let pad := (← W.num "len(_)" [s]) % 4
    let s ← if pad ≠ 0 then do W.call "_ += _" [s, ← W.call "_[:_]" [W.s "===", W.int (4 - pad)]] else pure s
    let word ← tryX (W.call "email.base64mime.decode(_)" [s]) (on W "binascii.Error" fun _ => fail W "HeaderParseError" (cs "Base64 decoding error"))
    return l ++ [(word, charset)]
  else failO W "AssertionError" (← add W (W.s "Unexpected encoding: ") encoding)
/-- Lib/email/header.py:145-155 -/
def collapseOne (v : List O × O × O) (p : O × O) : M U O (List O × O × O) := do
  let (l, last, lastCs) := v
  let word ← if (← W.test "isinstance(_, str)" [p.1]) = true then W.call "bytes(_, _)" [p.1, W.s "raw-unicode-escape"] else pure p.1
  if W.isNone last = true then return (l, word, p.2) else
  if (← W.test "_ != _" [p.2, lastCs]) = true then return (l ++ [W.tup [last, lastCs]], word, p.2) else
  if W.isNone lastCs = true then return (l, ← W.call "_ += _" [last, ← add W (W.glob "b' '") word], lastCs) else
  return (l, ← W.call "_ += _" [last, word], lastCs)
/-- Lib/email/header.py:59-156 -/
def decodeHeader (n : Nat) : O → M U O O := fun header => do
  if (← W.test "hasattr(_, '_chunks')" [header]) = true then
    return W.lst (← overP W n (← W.attr "_chunks" header) [] fun l (string, charset) => do
      let e ← W.call "_charset._encode(_, _)" [string, W.str (← W.text charset)]
      return l ++ [W.tup [e, W.str (← W.text charset)]])
  else if (← asks W "ecre.search(_)" [header]) = false then return W.lst [W.tup [header, W.none]] else
  let words ← over W n (← W.call "_.splitlines()" [header]) [] fun words line => do
    let parts ← W.call "ecre.split(_)" [line]
    whileX W (linePart W parts) n (true, words)
  let drop ← eachX (blankBefore W words) (List.range words.length) []
  let words := (words.zipIdx.filter fun x => !drop.contains x.2).map (·.1)
  let decoded ← eachX (decodeOne W) words []
  let (l, last, lastCs) ← eachX (collapseOne W) decoded ([], W.none, W.none)
  return W.lst (l ++ [W.tup [last, lastCs]])
/-- `charset` as a Charset, unless it is None -/
def asCharset (charset : O) : M U O O := do
  if (← W.test "isinstance(_, Charset)" [charset]) = true then return charset else W.call "Charset(_)" [charset]
/-- Lib/email/header.py:159-181 -/
def makeHeader (n : Nat) : O × Option O × Option O × Option O → M U O O := fun (seq, m, name, ws) => do
  let h ← W.call "Header(maxlinelen=_, header_name=_, continuation_ws=_)" [m.getD W.none, name.getD W.none, ws.getD (W.s " ")]
  overP W n seq () fun _ (s, charset) => do
    let charset ← if W.isNone charset = true then pure charset else asCharset W charset
    do_ W "_.append(_, _)" [h, s, charset]
  return h

/-! ### Header -/

structure HeaderArgs (O : Type) where
  self : O
  s : Option O
  charset : Option O
  maxlinelen : Option O
  headerName : Option O
  ws : Option O
  errors : Option O
/-- Lib/email/header.py:185-230 -/
def headerInit : HeaderArgs O → M U O Unit := fun a => do
  let c := a.charset.getD W.none
  let c ← if W.isNone c = true then pure (W.glob "USASCII") else asCharset W c
  W.setattr "_charset" a.self c
  W.setattr "_continuation_ws" a.self (a.ws.getD (W.s " "))
  W.setattr "_chunks" a.self (W.lst [])
  let s := a.s.getD W.none
  if W.isNone s = false then do_ W "_.append(_, _, _)" [a.self, s, c, a.errors.getD (W.s "strict")]
  let m := a.maxlinelen.getD W.none
  W.setattr "_maxlinelen" a.self (if W.isNone m = true then W.int 78 else m)
  let name := a.headerName.getD W.none
  if W.isNone name = true then W.setattr "_headerlen" a.self (W.int 0) else W.setattr "_headerlen" a.self (W.int ((← W.num "len(_)" [name]) + 2))
/-- `string and self._nonctext(string[i])` -/
def edgeSpace (self string : O) (i : Int) : M U O O := andV W string do W.call "_._nonctext(_)" [self, ← idx W string (W.int i)]
/-- One chunk of `__str__`, Lib/email/header.py:238-259; the variables are `uchunks`, `lastcs` and `lastspace`. -/
def strChunk (self : O) (v : List O × O × O) (p : O × O) : M U O (List O × O × O) := do
  let (u, lastcs, lastspace) := v
  let (string, charset) := p
  let string ← if (← W.test "_ == _" [charset, W.s "unknown-8bit"]) = true then do
      W.call "_.decode(_, _)" [← W.call "_.encode(_, _)" [string, W.s "ascii", W.s "surrogateescape"], W.s "ascii", W.s "replace"] else pure string
  let (u, next) ← if u.isEmpty = true then pure (u, charset) else do
    let hasspace ← edgeSpace W self string 0
    if (← noCharset W lastcs) = false then
      if (← noCharset W charset) = false then pure (u, charset) else
      if (← W.truth hasspace) = true then pure (u, charset) else pure (u ++ [W.s " "], W.none)
    else if (← noCharset W charset) = true then pure (u, charset) else
      if (← W.truth lastspace) = true then pure (u, charset) else pure (u ++ [W.s " "], charset)
  return (u ++ [string], next, ← edgeSpace W self string (-1))
/-- Lib/email/header.py:232-260 -/
def headerStr (n : Nat) : O → M U O O := fun self => do
  do_ W "_._normalize()" [self]
  let (u, _, _) ← overP W n (← W.attr "_chunks" self) ([], W.none, W.none) (strChunk W self)
  join W "" (W.lst u)
/-- Lib/email/header.py:264-268 -/
def headerEq : O × O → M U O O := fun (self, other) => do W.call "_ == _" [other, W.str (← W.text self)]
/-- Lib/email/header.py:270-311 -/
def headerAppend : O × O × Option O × Option O → M U O Unit := fun (self, s, charset, errors) => do
  let errors := errors.getD (W.s "strict")
  let c := charset.getD W.none
  let c ← if W.isNone c = true then W.attr "_charset" self else asCharset W c
  let s ← if (← W.test "isinstance(_, str)" [s]) = true then pure s else do
    let i ← orV W (← W.attr "input_codec" c) (return W.s "us-ascii")
    if (← W.test "_ == _" [i, W.s "unknown-8bit"]) = true then W.call "_.decode(_, _)" [s, W.s "us-ascii", W.s "surrogateescape"] else W.call "_.decode(_, _)" [s, i, errors]
  let o ← orV W (← W.attr "output_codec" c) (return W.s "us-ascii")
  let c ← if (← W.test "_ != _" [o, W.s "unknown-8bit"]) = false then pure c else
    tryX (do do_ W "_.encode(_, _)" [s, o, errors]; return c)
      (on W "UnicodeEncodeError" fun e => do if (← W.test "_ != _" [o, W.s "us-ascii"]) = true then raise e else return W.glob "UTF8")
  do_ W "_.append(_)" [← W.attr "_chunks" self, W.tup [s, c]]
/-- Lib/email/header.py:313-316 -/
def nonctext : O × O → M U O O := fun (_, s) => do
  orV W (← W.call "_.isspace()" [s]) (do return W.bool (← TextLibs.Op.oneOf W s ["(", ")", "\\"]))
/-- One line of a chunk after its first, Lib/email/header.py:375-384 -/
def laterLine (self fm charset : O) (line : O) : M U O Unit := do
  do_ W "_.newline()" [fm]
  if W.isNone (← W.attr "header_encoding" charset) = false then
    let ws ← W.attr "_continuation_ws" self
    do_ W "_.feed(_, _, _)" [fm, ws, ← add W (W.s " ") (← W.call "_.lstrip()" [line]), charset]
  else
    let sline ← W.call "_.lstrip()" [line]
    let a ← W.num "len(_)" [line]
    let fws ← W.call "_[:_]" [line, W.int (a - (← W.num "len(_)" [sline]))]
    do_ W "_.feed(_, _, _)" [fm, fws, sline, charset]
/-- One chunk of `encode`, Lib/email/header.py:357-386; the variables are `lastcs`, `hasspace` and `lastspace`. -/
def encodeChunk (n : Nat) (self fm : O) (v : O × O × O) (p : O × O) : M U O (O × O × O) := do
  let (lastcs, hasspace, lastspace) := v
  let (string, charset) := p
  if W.isNone hasspace = false then
    let hasspace ← edgeSpace W self string 0
    if (← noCharset W lastcs) = false then
      if (← W.truth hasspace) = false then do_ W "_.add_transition()" [fm] else
      if (← noCharset W charset) = false then do_ W "_.add_transition()" [fm]
    else if (← noCharset W charset) = false then
      if (← W.truth lastspace) = false then do_ W "_.add_transition()" [fm]
  let lastspace ← edgeSpace W self string (-1)
  let lines ← W.call "_.splitlines()" [string]
  if (← W.truth lines) = true then do_ W "_.feed(_, _, _)" [fm, W.s "", ← idx W lines (W.int 0), charset] else do_ W "_.feed(_, _, _)" [fm, W.s "", W.s "", charset]
  over W n (← W.call "_[_:]" [lines, W.int 1]) () fun _ line => laterLine W self fm charset line
  if (← W.num "len(_)" [lines]) > 1 then do_ W "_.newline()" [fm]
  return (charset, W.bool false, lastspace)
/-- Lib/email/header.py:318-396 -/
def headerEncode2 (n : Nat) : O × Option O × Option O × Option O → M U O O := fun (self, chars, m, sep) => do
  do_ W "_._normalize()" [self]
  let m := m.getD W.none
  let m ← if W.isNone m = true then W.attr "_maxlinelen" self else pure m
  let m := if (← W.test "_ == _" [m, W.int 0]) = true then W.int 1000000 else m
  let hl ← W.attr "_headerlen" self
  let ws ← W.attr "_continuation_ws" self
  let fm ← W.call "_ValueFormatter(_, _, _, _)" [hl, m, ws, chars.getD (W.s ";, \t")]
  let _ ← overP W n (← W.attr "_chunks" self) (W.none, W.none, W.none) (encodeChunk W n self fm)
  if (← W.truth (← W.attr "_chunks" self)) = true then do_ W "_.add_transition()" [fm]
  let value ← W.call "_._str(_)" [fm, sep.getD (W.s "\n")]
  if (← asks W "_embedded_header.search(_)" [value]) = true then
    failO W "HeaderParseError" (← W.call "_.format(_)" [W.s "header value appears to contain an embedded header: {!r}", value])
  else return value
/-- One chunk of `_normalize`, Lib/email/header.py:404-411; the variables are `chunks`, `last_charset` and `last_chunk`. -/
def normalizeChunk (v : List O × O × List O) (p : O × O) : M U O (List O × O × List O) := do
  let (chunks, lastCs, last) := v
  if (← W.test "_ == _" [p.2, lastCs]) = true then return (chunks, lastCs, last ++ [p.1]) else
  let chunks ← if W.isNone lastCs = true then pure chunks else pure (chunks ++ [W.tup [← join W " " (W.lst last), lastCs]])
  return (chunks, p.2, [p.1])
/-- Lib/email/header.py:398-414 -/
def normalize (n : Nat) : O → M U O Unit := fun self => do
  let (chunks, lastCs, last) ← overP W n (← W.attr "_chunks" self) ([], W.none, []) (normalizeChunk W)
  let chunks ← if last.isEmpty = true then pure chunks else pure (chunks ++ [W.tup [← join W " " (W.lst last), lastCs]])
  W.setattr "_chunks" self (W.lst chunks)

/-! ### _ValueFormatter -/

/-- Lib/email/header.py:418-424 -/
def formatterInit : O × O × O × O × O → M U O Unit := fun (self, hl, m, ws, chars) => do
  W.setattr "_maxlen" self m
  W.setattr "_continuation_ws" self ws
  W.setattr "_continuation_ws_len" self (W.int (← W.num "len(_)" [ws]))
  W.setattr "_splitchars" self chars
  W.setattr "_lines" self (W.lst [])
  W.setattr "_current_line" self (← W.call "_Accumulator(_)" [hl])
/-- Lib/email/header.py:426-428 -/
def formatterJoin : O × O → M U O O := fun (self, sep) => do
  do_ W "_.newline()" [self]
  W.call "_.join(_)" [sep, ← W.attr "_lines" self]
/-- Lib/email/header.py:430-431 -/
def formatterStr : O → M U O O := fun self => W.call "_._str(_)" [self, W.s "\n"]
/-- `self._current_line` -/
def cur (self : O) : M U O O := W.attr "_current_line" self
/-- `str(self._current_line)` -/
def curText (self : O) : M U O O := do return W.str (← W.text (← cur W self))
/-- Lib/email/header.py:433-442 -/
def newline : O → M U O Unit := fun self => do
  let e ← W.call "_.pop()" [← cur W self]
  if (← W.test "_ != _" [e, W.tup [W.s " ", W.s ""]]) = true then do_ W "_.push(*_)" [← cur W self, e]
  if (← W.num "len(_)" [← cur W self]) > 0 then
    if (← andB (do asks W "_.is_onlyws()" [← cur W self]) (do W.truth (← W.attr "_lines" self))) = true then
      let lines ← W.attr "_lines" self
      let old ← idx W lines (W.int (-1))
      let new ← W.call "_ += _" [old, ← curText W self]
      putItem W lines (W.int (-1)) new
    else
      let lines ← W.attr "_lines" self
      do_ W "_.append(_)" [lines, ← curText W self]
  do_ W "_.reset()" [← cur W self]
/-- Lib/email/header.py:444-445 -/
def addTransition : O → M U O Unit := fun self => do do_ W "_.push(_, _)" [← cur W self, W.s " ", W.s ""]
/-- Lib/email/header.py:447-482 -/
def feed (n : Nat) : O × O × O × O → M U O Unit := fun (self, fws, string, charset) => do
  if W.isNone (← W.attr "header_encoding" charset) = true then do_ W "_._ascii_split(_, _, _)" [self, fws, string, ← W.attr "_splitchars" self] else
  let l ← W.call "_.header_encode_lines(_, _)" [charset, string, ← W.call "_._maxlengths()" [self]]
  match ← tryX (do return some (← W.call "_.pop(_)" [l, W.int 0])) (on W "IndexError" fun _ => return none) with
  | none => return ()
  | some first =>
    if W.isNone first = false then do_ W "_._append_chunk(_, _)" [self, fws, first]
    match ← tryX (do return some (← W.call "_.pop()" [l])) (on W "IndexError" fun _ => return none) with
    | none => return ()
    | some last =>
      do_ W "_.newline()" [self]
      let c ← cur W self
      do_ W "_.push(_, _)" [c, ← W.attr "_continuation_ws" self, last]
      over W n l () fun _ line => do
        let lines ← W.attr "_lines" self
        do_ W "_.append(_)" [lines, ← add W (← W.attr "_continuation_ws" self) line]
/-- Lib/email/header.py:484-488. A generator that has no end: an exception at a `yield`, as that of `close()`, ends it. -/
def maxlengths (n : Nat) : O → M U O Unit := fun self => do
  let m ← W.attr "_maxlen" self
  do_ W "yield _" [← W.call "_ - _" [m, W.int (← W.num "len(_)" [← cur W self])]]
  whileX W (fun _ => do
    let m ← W.attr "_maxlen" self
    do_ W "yield _" [← W.call "_ - _" [m, ← W.attr "_continuation_ws_len" self]]
    return .inl ()) n ()
/-- Lib/email/header.py:490-510 -/
def asciiSplit (n : Nat) : O × O × O × O → M U O Unit := fun (self, fws, string, _) => do
  let parts ← W.call "re.split(_, _)" [W.s "([ \t]+)", ← add W fws string]
  if (← W.truth (← idx W parts (W.int 0))) = true then do_ W "_[:_] = _" [parts, W.int 0, W.lst [W.s ""]] else do_ W "_.pop(_)" [parts, W.int 0]
  let it ← W.call "iter(_)" [parts]
  whileX W (fun _ => do
    match ← W.next it with
    | none => return .inr ()
    | some fws => match ← W.next it with
      | none => return .inr ()
      | some part =>
        do_ W "_._append_chunk(_, _)" [self, fws, part]
        return .inl ()) n ()
/-- Is part `i` a place to split at for `ch`, Lib/email/header.py:519-525 -/
def splitHere (self ch : O) (i : Int) : M U O Bool := do
  orB (andB (asks W "_.isspace()" [ch]) do
      let fws ← idx W (← idx W (← cur W self) (W.int i)) (W.int 0)
      andB (W.truth fws) (do W.test "_ == _" [← idx W fws (W.int 0), ch]))
    (do
      let prev ← idx W (← idx W (← cur W self) (W.int (i - 1))) (W.int 1)
      andB (W.truth prev) (do W.test "_ == _" [← idx W prev (W.int (-1)), ch]))
/-- The place to split at: the last one for the first of the characters that has one, Lib/email/header.py:517-530 -/
def splitPlace (n : Nat) (self : O) : M U O (Option Int) := do
  overE W n (← W.attr "_splitchars" self) () (fun _ ch => do
    let k ← W.num "_.part_count()" [← cur W self]
    eachE (fun _ (i : Nat) => do if (← splitHere W self ch (k - 1 - i)) = true then return .inr (.inr (some (k - 1 - i))) else return .inl ()) (fun _ => .inl ()) (List.range (k - 1).toNat) ()) fun _ => none
/-- Lib/email/header.py:512-542 -/
def appendChunk (n : Nat) : O × O × O → M U O Unit := fun (self, fws, string) => do
  do_ W "_.push(_, _)" [← cur W self, fws, string]
  let len ← W.num "len(_)" [← cur W self]
  if (← W.test "_ > _" [W.int len, ← W.attr "_maxlen" self]) = true then
    match ← splitPlace W n self with
    | some i =>
      let r ← W.call "_.pop_from(_)" [← cur W self, W.int i]
      let lines ← W.attr "_lines" self
      do_ W "_.append(_)" [lines, ← curText W self]
      do_ W "_.reset(_)" [← cur W self, r]
    | none =>
      let (fws, part) ← W.pair (← W.call "_.pop()" [← cur W self])
      let fws ← if (← W.num "._initial_size" [← cur W self]) > 0 then do
          do_ W "_.newline()" [self]
          if (← W.truth fws) = true then pure fws else pure (W.s " ")
        else pure fws
      do_ W "_.push(_, _)" [← cur W self, fws, part]

/-! ### _Accumulator -/

/-- Lib/email/header.py:547-549 -/
def accInit : O × Option O → M U O Unit := fun (self, size) => do
  W.setattr "_initial_size" self (size.getD (W.int 0))
  do_ W "super().__init__()" [self]
/-- Lib/email/header.py:551-552 -/
def accPush : O × O × O → M U O Unit := fun (self, fws, string) => do_ W "_.append(_)" [self, W.tup [fws, string]]
/-- Lib/email/header.py:554-557 -/
def accPopFrom : O × Option O → M U O O := fun (self, i) => do
  let i := i.getD (W.int 0)
  let popped ← W.call "_[_:]" [self, i]
  do_ W "_[_:] = _" [self, i, W.lst []]
  return popped
/-- Lib/email/header.py:559-562 -/
def accPop : O → M U O O := fun self => do
  if (← W.num "_.part_count()" [self]) = 0 then return W.tup [W.s "", W.s ""] else W.call "super().pop()" [self]
/-- Lib/email/header.py:564-566 -/
def accLen (n : Nat) : O → M U O O := fun self => do
  let it ← W.call "iter(_)" [self]
  let size ← W.num "._initial_size" [self]
  let k ← TextLibs.Sh.forX W (fun k p => do
    let (fws, part) ← W.pair p
    let a ← W.num "len(_)" [fws]
    return k + (a + (← W.num "len(_)" [part]))) it n size
  return W.int k
/-- Lib/email/header.py:568-570 -/
def accStr (n : Nat) : O → M U O O := fun self => do
  join W "" (W.lst (← overP W n self [] fun l (fws, part) => do return l ++ [← join W "" (W.tup [fws, part])]))
/-- Lib/email/header.py:572-576 -/
def accReset : O × Option O → M U O Unit := fun (self, v) => do
  let v := v.getD W.none
  do_ W "_[:] = _" [self, if W.isNone v = true then W.lst [] else v]
  W.setattr "_initial_size" self (W.int 0)
/-- Lib/email/header.py:578-579 -/
def accOnlyws : O → M U O O := fun self => do
  if (← W.num "._initial_size" [self]) ≠ 0 then return W.bool false else
  if (← W.truth self) = false then return W.bool true else W.call "_.isspace()" [W.str (← W.text self)]
/-- Lib/email/header.py:581-582 -/
def accCount : O → M U O O := fun self => W.call "super().__len__()" [self]
end
end PyLean.CoreLibs.EmailRest
