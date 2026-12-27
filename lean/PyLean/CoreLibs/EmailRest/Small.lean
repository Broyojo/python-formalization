import PyLean.CoreLibs.EmailMod.Base

/-! Lib/email/encoders.py, errors.py, iterators.py, parser.py and __init__.py, CPython 3.15.2, over the world of steps. A constant of bytes is `W.glob` with its text. `args` and `kw` of a definition with `*args, **kw` are the tuple and the dict that Python makes, passed on as `*_` and `**_`. -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-! ### encoders.py -/

/-- `msg['Content-Transfer-Encoding'] = v` -/
def putCte (msg : O) (v : String) : M U O Unit := putItem W msg (W.s "Content-Transfer-Encoding") (W.s v)
/-- Lib/email/encoders.py:19-22 -/
def qencode : O → M U O O := fun s => do
  let enc ← W.call "_encodestring(_, quotetabs=_)" [s, W.bool true]
  W.call "_.replace(_, _)" [enc, W.glob "b' '", W.glob "b'=20'"]
/-- Lib/email/encoders.py:25-33 -/
def encodeBase64 : O → M U O Unit := fun msg => do
  let orig ← W.call "_.get_payload(decode=_)" [msg, W.bool true]
  let e ← W.call "str(_, _)" [← W.call "_bencode(_)" [orig], W.s "ascii"]
  do_ W "_.set_payload(_)" [msg, e]
  putCte W msg "base64"
/-- Lib/email/encoders.py:36-44 -/
def encodeQuopri : O → M U O Unit := fun msg => do
  let orig ← W.call "_.get_payload(decode=_)" [msg, W.bool true]
  let e ← W.call "_qencode(_)" [orig]
  do_ W "_.set_payload(_)" [msg, e]
  putCte W msg "quoted-printable"
/-- Lib/email/encoders.py:47-61 -/
def encode7or8 : O → M U O Unit := fun msg => do
  let orig ← W.call "_.get_payload(decode=_)" [msg, W.bool true]
  if W.isNone orig = true then putCte W msg "7bit" else
  let ascii ← tryX (do do_ W "_.decode(_)" [orig, W.s "ascii"]; return true) (on W "UnicodeError" fun _ => return false)
  if ascii = false then putCte W msg "8bit" else putCte W msg "7bit"
/-- Lib/email/encoders.py:64-65 -/
def encodeNoop (_ : World U O) : O → M U O Unit := fun _ => return ()

/-! ### errors.py -/

/-- Lib/email/errors.py:40-43 -/
def defectInit : O × Option O → M U O Unit := fun (self, line) => do
  let line := line.getD W.none
  if W.isNone line = false then do_ W "super().__init__(_)" [self, line]
  W.setattr "line" self line
/-- Lib/email/errors.py:88-89 -/
def headerDefectInit : O × O × O → M U O Unit := fun (self, args, kw) => do_ W "super().__init__(*_, **_)" [self, args, kw]
/-- Lib/email/errors.py:100-102 -/
def nonPrintableInit : O × O → M U O Unit := fun (self, np) => do
  do_ W "super().__init__(_)" [self, np]
  W.setattr "non_printables" self np
/-- Lib/email/errors.py:104-106 -/
def nonPrintableStr : O → M U O O := fun self => do W.call "_.format(_)" [W.s "the following ASCII non-printables found in header: {}", ← W.attr "non_printables" self]

/-! ### iterators.py -/

/-- Lib/email/iterators.py:19-28 -/
def walkGen (n : Nat) : O → M U O Unit := fun self => do
  do_ W "yield _" [self]
  if (← asks W "_.is_multipart()" [self]) = true then
    over W n (← W.call "_.get_payload()" [self]) () fun _ p => do do_ W "yield from _" [← W.call "_.walk()" [p]]
/-- Lib/email/iterators.py:32-40 -/
def bodyLines (n : Nat) : O × Option O → M U O Unit := fun (msg, decode) => do
  over W n (← W.call "_.walk()" [msg]) () fun _ p => do
    let payload ← W.call "_.get_payload(decode=_)" [p, decode.getD (W.bool false)]
    if (← W.test "isinstance(_, str)" [payload]) = true then do_ W "yield from _" [← W.call "StringIO(_)" [payload]]
/-- Lib/email/iterators.py:43-53 -/
def typedParts (n : Nat) : O × Option O × Option O → M U O Unit := fun (msg, maintype, subtype) => do
  let subtype := subtype.getD W.none
  over W n (← W.call "_.walk()" [msg]) () fun _ p => do
    if (← W.test "_ == _" [← W.call "_.get_content_maintype()" [p], maintype.getD (W.s "text")]) = true then
      if W.isNone subtype = true then do_ W "yield _" [p]
      else if (← W.test "_ == _" [← W.call "_.get_content_subtype()" [p], subtype]) = true then do_ W "yield _" [p]
/-- Lib/email/iterators.py:56-68 -/
def structure_ (n : Nat) : O × Option O × Option O × Option O → M U O Unit := fun (msg, fp, level, inc) => do
  let level := level.getD (W.int 0)
  let inc := inc.getD (W.bool false)
  let fp := fp.getD W.none
  let fp ← if W.isNone fp = true then W.call "sys.stdout" [] else pure fp
  let tab ← W.call "_ * _" [W.s " ", ← W.call "_ * _" [level, W.int 4]]
  do_ W "print(_, end=_, file=_)" [← add W tab (← W.call "_.get_content_type()" [msg]), W.s "", fp]
  if (← W.truth inc) = true then do_ W "print(_, file=_)" [← fmt W " [%s]" (← W.call "_.get_default_type()" [msg]), fp]
  else do_ W "print(file=_)" [fp]
  if (← asks W "_.is_multipart()" [msg]) = true then
    over W n (← W.call "_.get_payload()" [msg]) () fun _ p => do do_ W "_structure(_, _, _, _)" [p, fp, ← add W level (W.int 1), inc]

/-! ### parser.py -/

/-- Lib/email/parser.py:17-39 -/
def parserInit : O × Option O × Option O → M U O Unit := fun (self, cls, policy) => do
  W.setattr "_class" self (cls.getD W.none)
  W.setattr "policy" self (policy.getD (W.glob "compat32"))
/-- Lib/email/parser.py:41-54 -/
def parserParse (n : Nat) : O × O × Option O → M U O O := fun (self, fp, headersonly) => do
  let c ← W.attr "_class" self
  let f ← W.call "FeedParser(_, policy=_)" [c, ← W.attr "policy" self]
  if (← W.truth (headersonly.getD (W.bool false))) = true then do_ W "_._set_headersonly()" [f]
  whileX W (fun _ => do
    let data ← W.call "_.read(_)" [fp, W.int 8192]
    if (← W.truth data) = true then
      do_ W "_.feed(_)" [f, data]
      return .inl ()
    else return .inr ()) n ()
  W.call "_.close()" [f]
/-- Lib/email/parser.py:56-64 -/
def parserParsestr : O × O × Option O → M U O O := fun (self, text, headersonly) => do W.call "_.parse(_, headersonly=_)" [self, ← W.call "StringIO(_)" [text], headersonly.getD (W.bool false)]
/-- Lib/email/parser.py:68-69; the third argument is not looked at. -/
def headerParse : O × O × Option O → M U O O := fun (self, fp, _) => W.call "Parser.parse(_, _, _)" [self, fp, W.bool true]
/-- Lib/email/parser.py:71-72 -/
def headerParsestr : O × O × Option O → M U O O := fun (self, text, _) => W.call "Parser.parsestr(_, _, _)" [self, text, W.bool true]
/-- Lib/email/parser.py:77-93 -/
def bytesInit : O × O × O → M U O Unit := fun (self, args, kw) => do W.setattr "parser" self (← W.call "Parser(*_, **_)" [args, kw])
/-- Lib/email/parser.py:95-107 -/
def bytesParse : O × O × Option O → M U O O := fun (self, fp, headersonly) => do
  let w ← W.call "TextIOWrapper(_, encoding=_, errors=_)" [fp, W.s "ascii", W.s "surrogateescape"]
  finallyX (do W.call "_.parse(_, _)" [← W.attr "parser" self, w, headersonly.getD (W.bool false)]) (do_ W "_.detach()" [w])
/-- Lib/email/parser.py:110-119 -/
def bytesParsebytes : O × O × Option O → M U O O := fun (self, text, headersonly) => do
  let t ← W.call "_.decode(_, errors=_)" [text, W.s "ASCII", W.s "surrogateescape"]
  W.call "_.parsestr(_, _)" [← W.attr "parser" self, t, headersonly.getD (W.bool false)]
/-- Lib/email/parser.py:123-124 -/
def bytesHeaderParse : O × O × Option O → M U O O := fun (self, fp, _) => W.call "BytesParser.parse(_, _, headersonly=_)" [self, fp, W.bool true]
/-- Lib/email/parser.py:126-127 -/
def bytesHeaderParsebytes : O × O × Option O → M U O O := fun (self, text, _) => W.call "BytesParser.parsebytes(_, _, headersonly=_)" [self, text, W.bool true]

/-! ### __init__.py -/

/-- `from email.parser import <c>; return <c>(*args, **kws).<m>(x)` -/
def messageFrom (c m : String) : O × O × O → M U O O := fun (x, args, kws) => do
  do_ W ("from email.parser import " ++ c) []
  W.call ("_." ++ m ++ "(_)") [← W.call (c ++ "(*_, **_)") [args, kws], x]
/-- Lib/email/__init__.py:31-37 -/
def fromString : O × O × O → M U O O := messageFrom W "Parser" "parsestr"
/-- Lib/email/__init__.py:39-45 -/
def fromBytes : O × O × O → M U O O := messageFrom W "BytesParser" "parsebytes"
/-- Lib/email/__init__.py:47-53 -/
def fromFile : O × O × O → M U O O := messageFrom W "Parser" "parse"
/-- Lib/email/__init__.py:55-61 -/
def fromBinaryFile : O × O × O → M U O O := messageFrom W "BytesParser" "parse"
end
end PyLean.CoreLibs.EmailRest
