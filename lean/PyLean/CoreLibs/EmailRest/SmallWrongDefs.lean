import PyLean.CoreLibs.EmailRest.Small

/-! Functions that one could write in place of those of encoders.py, errors.py, iterators.py, parser.py and __init__.py, each with one mistake of meaning. They are refuted in SmallWrong.lean. -/

set_option linter.unusedVariables false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (fmt join over)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise tryX finallyX cs)

section
variable {U O : Type} (W : World U O)

/-- does not encode blanks -/
def qencodeBlanks : O → M U O O := fun s => W.call "_encodestring(_, quotetabs=_)" [s, W.bool true]
/-- leaves tabs as they are -/
def qencodeTabs : O → M U O O := fun s => do
  W.call "_.replace(_, _)" [← W.call "_encodestring(_, quotetabs=_)" [s, W.bool false], W.glob "b' '", W.glob "b'=20'"]
/-- takes the payload as it is, still encoded -/
def b64Raw : O → M U O Unit := fun msg => do
  let orig ← W.call "_.get_payload(decode=_)" [msg, W.bool false]
  let e ← W.call "str(_, _)" [← W.call "_bencode(_)" [orig], W.s "ascii"]
  do_ W "_.set_payload(_)" [msg, e]
  putCte W msg "base64"
/-- sets the header before the payload is read, so that the payload is decoded by the new header -/
def b64Early : O → M U O Unit := fun msg => do
  putCte W msg "base64"
  let orig ← W.call "_.get_payload(decode=_)" [msg, W.bool true]
  let e ← W.call "str(_, _)" [← W.call "_bencode(_)" [orig], W.s "ascii"]
  do_ W "_.set_payload(_)" [msg, e]
/-- takes `encodestring` for `_qencode`, so blanks stay -/
def qpBlanks : O → M U O Unit := fun msg => do
  let orig ← W.call "_.get_payload(decode=_)" [msg, W.bool true]
  let e ← W.call "_encodestring(_, quotetabs=_)" [orig, W.bool true]
  do_ W "_.set_payload(_)" [msg, e]
  putCte W msg "quoted-printable"
/-- replaces a header that is there already -/
def qpReplace : O → M U O Unit := fun msg => do
  let orig ← W.call "_.get_payload(decode=_)" [msg, W.bool true]
  let e ← W.call "_qencode(_)" [orig]
  do_ W "_.set_payload(_)" [msg, e]
  delItem W msg (W.s "Content-Transfer-Encoding")
  putCte W msg "quoted-printable"
/-- sets nothing for a message without a payload -/
def bitsNone : O → M U O Unit := fun msg => do
  let orig ← W.call "_.get_payload(decode=_)" [msg, W.bool true]
  if W.isNone orig = true then return () else
  let ascii ← tryX (do do_ W "_.decode(_)" [orig, W.s "ascii"]; return true) (on W "UnicodeError" fun _ => return false)
  if ascii = false then putCte W msg "8bit" else putCte W msg "7bit"
/-- has the two values the other way round -/
def bitsSwapped : O → M U O Unit := fun msg => do
  let orig ← W.call "_.get_payload(decode=_)" [msg, W.bool true]
  if W.isNone orig = true then putCte W msg "7bit" else
  let ascii ← tryX (do do_ W "_.decode(_)" [orig, W.s "ascii"]; return true) (on W "UnicodeError" fun _ => return false)
  if ascii = false then putCte W msg "7bit" else putCte W msg "8bit"
/-- sets a header -/
def noopSets : O → M U O Unit := fun msg => putCte W msg "7bit"

/-- calls the `__init__` of ValueError for None too, so `args` is `(None,)` -/
def defectAlways : O × Option O → M U O Unit := fun (self, line) => do
  do_ W "super().__init__(_)" [self, line.getD W.none]
  W.setattr "line" self (line.getD W.none)
/-- sets `line` only if there is one -/
def defectUnset : O × Option O → M U O Unit := fun (self, line) => do
  let line := line.getD W.none
  if W.isNone line = false then
    do_ W "super().__init__(_)" [self, line]
    W.setattr "line" self line
/-- loses the arguments by name -/
def headerNoKw : O × O × O → M U O Unit := fun (self, args, kw) => do_ W "super().__init__(*_)" [self, args]
/-- gives the tuple of the arguments as one -/
def headerTuple : O × O × O → M U O Unit := fun (self, args, kw) => do_ W "super().__init__(_, **_)" [self, args, kw]
/-- does not call the class above, so there is no `line` -/
def npNoSuper : O × O → M U O Unit := fun (self, np) => W.setattr "non_printables" self np
/-- keeps the text of the characters -/
def npText : O × O → M U O Unit := fun (self, np) => do
  do_ W "super().__init__(_)" [self, np]
  W.setattr "non_printables" self (W.str (← W.text np))
/-- shows `line` -/
def npLine : O → M U O O := fun self => do W.call "_.format(_)" [W.s "the following ASCII non-printables found in header: {}", ← W.attr "line" self]
/-- gives the characters without the sentence -/
def npBare : O → M U O O := fun self => do W.call "_.format(_)" [W.s "{}", ← W.attr "non_printables" self]

/-- yields the message after its parts -/
def walkAfter (n : Nat) : O → M U O Unit := fun self => do
  if (← asks W "_.is_multipart()" [self]) = true then
    over W n (← W.call "_.get_payload()" [self]) () fun _ p => do do_ W "yield from _" [← W.call "_.walk()" [p]]
  do_ W "yield _" [self]
/-- goes only one level deep -/
def walkFlat (n : Nat) : O → M U O Unit := fun self => do
  do_ W "yield _" [self]
  if (← asks W "_.is_multipart()" [self]) = true then over W n (← W.call "_.get_payload()" [self]) () fun _ p => do_ W "yield _" [p]
/-- does not pass `decode` on -/
def linesDecode (n : Nat) : O × Option O → M U O Unit := fun (msg, decode) => do
  over W n (← W.call "_.walk()" [msg]) () fun _ p => do
    let payload ← W.call "_.get_payload(decode=_)" [p, W.bool false]
    if (← W.test "isinstance(_, str)" [payload]) = true then do_ W "yield from _" [← W.call "StringIO(_)" [payload]]
/-- yields each payload as one -/
def linesWhole (n : Nat) : O × Option O → M U O Unit := fun (msg, decode) => do
  over W n (← W.call "_.walk()" [msg]) () fun _ p => do
    let payload ← W.call "_.get_payload(decode=_)" [p, decode.getD (W.bool false)]
    if (← W.test "isinstance(_, str)" [payload]) = true then do_ W "yield _" [payload]
/-- takes every main type if none is given -/
def typedAny (n : Nat) : O × Option O × Option O → M U O Unit := fun (msg, maintype, subtype) => typedParts W n (msg, some (maintype.getD W.none), subtype)
/-- does not look at the subtype -/
def typedMain (n : Nat) : O × Option O × Option O → M U O Unit := fun (msg, maintype, _) => typedParts W n (msg, maintype, none)
/-- goes on with the level that it has -/
def structLevel (n : Nat) : O × Option O × Option O × Option O → M U O Unit := fun (msg, fp, level, inc) => do
  let level := level.getD (W.int 0)
  let inc := inc.getD (W.bool false)
  let fp := fp.getD W.none
  let fp ← if W.isNone fp = true then W.call "sys.stdout" [] else pure fp
  let tab ← W.call "_ * _" [W.s " ", ← W.call "_ * _" [level, W.int 4]]
  do_ W "print(_, end=_, file=_)" [← add W tab (← W.call "_.get_content_type()" [msg]), W.s "", fp]
  if (← W.truth inc) = true then do_ W "print(_, file=_)" [← fmt W " [%s]" (← W.call "_.get_default_type()" [msg]), fp]
  else do_ W "print(file=_)" [fp]
  if (← asks W "_.is_multipart()" [msg]) = true then
    over W n (← W.call "_.get_payload()" [msg]) () fun _ p => do do_ W "_structure(_, _, _, _)" [p, fp, level, inc]
/-- does not pass `include_default` on to the parts -/
def structDefault (n : Nat) : O × Option O × Option O × Option O → M U O Unit := fun (msg, fp, level, inc) => do
  let level := level.getD (W.int 0)
  let fp := fp.getD W.none
  let fp ← if W.isNone fp = true then W.call "sys.stdout" [] else pure fp
  let tab ← W.call "_ * _" [W.s " ", ← W.call "_ * _" [level, W.int 4]]
  do_ W "print(_, end=_, file=_)" [← add W tab (← W.call "_.get_content_type()" [msg]), W.s "", fp]
  if (← W.truth (inc.getD (W.bool false))) = true then do_ W "print(_, file=_)" [← fmt W " [%s]" (← W.call "_.get_default_type()" [msg]), fp]
  else do_ W "print(file=_)" [fp]
  if (← asks W "_.is_multipart()" [msg]) = true then
    over W n (← W.call "_.get_payload()" [msg]) () fun _ p => do do_ W "_structure(_, _, _)" [p, fp, ← add W level (W.int 1)]

/-- takes Message for a class that is left out, so the policy's own factory is not asked -/
def initMessage : O × Option O × Option O → M U O Unit := fun (self, cls, policy) => parserInit W (self, some (cls.getD (W.glob "Message")), policy)
/-- takes the policy `default` if none is given -/
def initDefault : O × Option O × Option O → M U O Unit := fun (self, cls, policy) => parserInit W (self, cls, some (policy.getD (W.glob "default")))
/-- reads the whole file at once -/
def parseOnce (_ : Nat) : O × O × Option O → M U O O := fun (self, fp, headersonly) => do
  let c ← W.attr "_class" self
  let f ← W.call "FeedParser(_, policy=_)" [c, ← W.attr "policy" self]
  if (← W.truth (headersonly.getD (W.bool false))) = true then do_ W "_._set_headersonly()" [f]
  do_ W "_.feed(_)" [f, ← W.call "_.read()" [fp]]
  W.call "_.close()" [f]
/-- forgets the policy -/
def parsePolicy (n : Nat) : O × O × Option O → M U O O := fun (self, fp, headersonly) => do
  let c ← W.attr "_class" self
  let f ← W.call "FeedParser(_)" [c]
  if (← W.truth (headersonly.getD (W.bool false))) = true then do_ W "_._set_headersonly()" [f]
  whileX W (fun _ => do
    let data ← W.call "_.read(_)" [fp, W.int 8192]
    if (← W.truth data) = true then
      do_ W "_.feed(_)" [f, data]
      return .inl ()
    else return .inr ()) n ()
  W.call "_.close()" [f]
/-- does not pass `headersonly` on -/
def parsestrAll : O × O × Option O → M U O O := fun (self, text, _) => parserParsestr W (self, text, none)
/-- calls `Parser.parse`, so a `parse` of a subclass is not used -/
def parsestrOwn : O × O × Option O → M U O O := fun (self, text, headersonly) => do W.call "Parser.parse(_, _, headersonly=_)" [self, ← W.call "StringIO(_)" [text], headersonly.getD (W.bool false)]
/-- looks at `headersonly` -/
def headerParseGiven : O × O × Option O → M U O O := fun (self, fp, x) => W.call "Parser.parse(_, _, _)" [self, fp, x.getD (W.bool true)]
/-- calls `parse` of the object, which is itself -/
def headerParseSelf : O × O × Option O → M U O O := fun (self, fp, _) => W.call "_.parse(_, _)" [self, fp, W.bool true]
/-- looks at `headersonly` -/
def headerStrGiven : O × O × Option O → M U O O := fun (self, t, x) => W.call "Parser.parsestr(_, _, _)" [self, t, x.getD (W.bool true)]
/-- goes to `parse` with the text -/
def headerStrParse : O × O × Option O → M U O O := fun (self, t, _) => W.call "Parser.parse(_, _, _)" [self, t, W.bool true]
/-- loses the arguments by name -/
def bytesNoKw : O × O × O → M U O Unit := fun (self, args, _) => do W.setattr "parser" self (← W.call "Parser(*_)" [args])
/-- makes a BytesParser again -/
def bytesSelf : O × O × O → M U O Unit := fun (self, args, kw) => do W.setattr "parser" self (← W.call "BytesParser(*_, **_)" [args, kw])
/-- detaches the wrapper only after a value -/
def bytesLeaks : O × O × Option O → M U O O := fun (self, fp, headersonly) => do
  let w ← W.call "TextIOWrapper(_, encoding=_, errors=_)" [fp, W.s "ascii", W.s "surrogateescape"]
  let m ← W.call "_.parse(_, _)" [← W.attr "parser" self, w, headersonly.getD (W.bool false)]
  do_ W "_.detach()" [w]
  return m
/-- closes the file -/
def bytesCloses : O × O × Option O → M U O O := fun (self, fp, headersonly) => do
  let w ← W.call "TextIOWrapper(_, encoding=_, errors=_)" [fp, W.s "ascii", W.s "surrogateescape"]
  finallyX (do W.call "_.parse(_, _)" [← W.attr "parser" self, w, headersonly.getD (W.bool false)]) (do_ W "_.close()" [w])
/-- raises for bytes that are not ascii -/
def bytesStrict : O × O × Option O → M U O O := fun (self, text, headersonly) => do
  let t ← W.call "_.decode(_)" [text, W.s "ASCII"]
  W.call "_.parsestr(_, _)" [← W.attr "parser" self, t, headersonly.getD (W.bool false)]
/-- does not pass `headersonly` on -/
def bytesAll : O × O × Option O → M U O O := fun (self, text, _) => bytesParsebytes W (self, text, none)
/-- looks at `headersonly` -/
def bhParseGiven : O × O × Option O → M U O O := fun (self, fp, x) => W.call "BytesParser.parse(_, _, headersonly=_)" [self, fp, x.getD (W.bool true)]
/-- goes to the parser of texts -/
def bhParseText : O × O × Option O → M U O O := fun (self, fp, _) => W.call "Parser.parse(_, _, headersonly=_)" [self, fp, W.bool true]
/-- looks at `headersonly` -/
def bhBytesGiven : O × O × Option O → M U O O := fun (self, t, x) => W.call "BytesParser.parsebytes(_, _, headersonly=_)" [self, t, x.getD (W.bool true)]
/-- goes to `parse` with the bytes -/
def bhBytesParse : O × O × Option O → M U O O := fun (self, t, _) => W.call "BytesParser.parse(_, _, headersonly=_)" [self, t, W.bool true]

/-- `message_from_...` that loses the arguments by name -/
def fromNoKw (c m : String) : O × O × O → M U O O := fun (x, args, _) => do
  do_ W ("from email.parser import " ++ c) []
  W.call ("_." ++ m ++ "(_)") [← W.call (c ++ "(*_)") [args], x]
/-- `message_from_...` that gives the text to the parser as its first argument -/
def fromMixed (c m : String) : O × O × O → M U O O := fun (x, args, kws) => do
  do_ W ("from email.parser import " ++ c) []
  W.call ("_." ++ m ++ "(_)") [← W.call (c ++ "(_, *_, **_)") [x, args, kws], x]
/-- loses the arguments by name -/
def strNoKw : O × O × O → M U O O := fromNoKw W "Parser" "parsestr"
/-- goes to `parse` with the text -/
def strParse : O × O × O → M U O O := messageFrom W "Parser" "parse"
/-- loses the arguments by name -/
def bytNoKw : O × O × O → M U O O := fromNoKw W "BytesParser" "parsebytes"
/-- takes the parser of texts -/
def bytText : O × O × O → M U O O := messageFrom W "Parser" "parsestr"
/-- loses the arguments by name -/
def fileNoKw : O × O × O → M U O O := fromNoKw W "Parser" "parse"
/-- takes the parser of bytes -/
def fileBytes : O × O × O → M U O O := messageFrom W "BytesParser" "parse"
/-- gives the file to the parser as its class too -/
def binMixed : O × O × O → M U O O := fromMixed W "BytesParser" "parse"
/-- takes the parser that reads only the headers -/
def binHeaders : O × O × O → M U O O := messageFrom W "BytesHeaderParser" "parse"
end
end PyLean.CoreLibs.EmailRest
