import PyLean.CoreLibs.EmailRest.Small

/-! What the functions of encoders.py, errors.py, iterators.py, parser.py and __init__.py do: every step in its order, and the outcome. Each statement holds for only one function. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Op (over over_is Over fmt join)
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (raise Tries tries_congr cs)

section
variable {U O : Type} (W : World U O)

/-- What `encodestring` of quopri gives for the bytes, with `quotetabs=True`, and in it `replace(b' ', b'=20')` -/
def QencodeIs (a : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after e := W.call "_encodestring(_, quotetabs=_)" [a, W.bool true]; Go h (W.call "_.replace(_, _)" [e, W.glob "b' '", W.glob "b'=20'"]) s k
theorem qencode_only : Only (fun a s R => QencodeIs W a s (Ret R) (Err R)) (qencode W) := by same_e qencode QencodeIs []
/-- The payload is read with `decode=True`; its `encodebytes` of base64, as a str by ascii, is set as the payload; then a header `Content-Transfer-Encoding` with `base64` is set. Any header of this name that is there already is not looked at. -/
def EncodeBase64Is (msg : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after o := W.call "_.get_payload(decode=_)" [msg, W.bool true]; after b := W.call "_bencode(_)" [o]; after e := W.call "str(_, _)" [b, W.s "ascii"]; then! W.call "_.set_payload(_)" [msg, e]; then! W.call "_[_] = _" [msg, W.s "Content-Transfer-Encoding", W.s "base64"]; gives ()
theorem encodeBase64_only : Only (fun a s R => EncodeBase64Is W a s (Ret R) (Err R)) (encodeBase64 W) := by same_e encodeBase64 EncodeBase64Is [putCte]
/-- The payload is read with `decode=True`; what `_qencode` gives for it is set as the payload, bytes as it is; then a header `Content-Transfer-Encoding` with `quoted-printable` is set. -/
def EncodeQuopriIs (msg : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after o := W.call "_.get_payload(decode=_)" [msg, W.bool true]; after e := W.call "_qencode(_)" [o]; then! W.call "_.set_payload(_)" [msg, e]; then! W.call "_[_] = _" [msg, W.s "Content-Transfer-Encoding", W.s "quoted-printable"]; gives ()
theorem encodeQuopri_only : Only (fun a s R => EncodeQuopriIs W a s (Ret R) (Err R)) (encodeQuopri W) := by same_e encodeQuopri EncodeQuopriIs [putCte]
/-- The payload is read with `decode=True`. The header `Content-Transfer-Encoding` is set to `7bit` if the payload is None or `decode('ascii')` of it works, and to `8bit` if that raises a UnicodeError. The payload is not changed. -/
def Encode7or8Is (msg : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let cte (v : String) (s : U) : Prop := then! W.call "_[_] = _" [msg, W.s "Content-Transfer-Encoding", W.s v]; gives ()
  after o := W.call "_.get_payload(decode=_)" [msg, W.bool true]; if W.isNone o = true then cte "7bit" s else after u := W.call "_.decode(_)" [o, W.s "ascii"] except "UnicodeError" as e => cte "8bit" s; cte "7bit" s
theorem encode7or8_only : Only (fun a s R => Encode7or8Is W a s (Ret R) (Err R)) (encode7or8 W) := by same_e encode7or8 Encode7or8Is [putCte]
/-- None; the message is not looked at and nothing changes. The body is constant. -/
def EncodeNoopIs (_ : World U O) (msg : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := gives ()
theorem encodeNoop_only : Only (fun a s R => EncodeNoopIs W a s (Ret R) (Err R)) (encodeNoop W) := by same_e encodeNoop EncodeNoopIs []

/-- If the line is not None, the `__init__` of ValueError gets it as its one argument; if it is None or left out, that is not called. In both cases `line` is the line. -/
def DefectInitIs (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let line := a.2.getD W.none
  if W.isNone line = false then then! W.call "super().__init__(_)" [a.1, line]; put "line" a.1 line; gives () else put "line" a.1 line; gives ()
theorem defectInit_only : Only (fun a s R => DefectInitIs W a s (Ret R) (Err R)) (defectInit W) := by same_e defectInit DefectInitIs []
/-- The `__init__` of MessageDefect with the same arguments, by position and by name; nothing else -/
def HeaderDefectInitIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "super().__init__(*_, **_)" [a.1, a.2.1, a.2.2]; gives ()
theorem headerDefectInit_only : Only (fun a s R => HeaderDefectInitIs W a s (Ret R) (Err R)) (headerDefectInit W) := by same_e headerDefectInit HeaderDefectInitIs []
/-- The `__init__` of HeaderDefect gets the characters as the line; then `non_printables` is what was given. -/
def NonPrintableInitIs (a : O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := then! W.call "super().__init__(_)" [a.1, a.2]; put "non_printables" a.1 a.2; gives ()
theorem nonPrintableInit_only : Only (fun a s R => NonPrintableInitIs W a s (Ret R) (Err R)) (nonPrintableInit W) := by same_e nonPrintableInit NonPrintableInitIs []
/-- `the following ASCII non-printables found in header: ` and then the format of `non_printables` -/
def NonPrintableStrIs (self : O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after n := W.attr "non_printables" self; Go h (W.call "_.format(_)" [W.s "the following ASCII non-printables found in header: {}", n]) s k
theorem nonPrintableStr_only : Only (fun a s R => NonPrintableStrIs W a s (Ret R) (Err R)) (nonPrintableStr W) := by same_e nonPrintableStr NonPrintableStrIs []

/-- A generator. First the message itself. Then, if `is_multipart()` is true, for each item of `get_payload()`, asked for when the one before is done, all that its own `walk()` yields. -/
def WalkGenIs (n : Nat) (self : O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  then! W.call "yield _" [self]; ask b := "_.is_multipart()" [self]; if b = true then after l := W.call "_.get_payload()" [self]; Over W h n l () (fun _ p s k => after g := W.call "_.walk()" [p]; then! W.call "yield from _" [g]; gives ()) s k else gives ()
theorem walkGen_only (n : Nat) : Only (fun a s R => WalkGenIs W n a s (Ret R) (Err R)) (walkGen W n) := by same_e walkGen WalkGenIs []
/-- A generator. For each part of `walk()`: `get_payload(decode=decode)`, where `decode` is passed on as it is and False if left out; if that is a str, all lines of a `StringIO` of it, so also `\r` alone does not end one; if it is not, as bytes, a list or None, nothing. -/
def BodyLinesIs (n : Nat) (a : O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  after w := W.call "_.walk()" [a.1];
  Over W h n w () (fun _ p s k => after l := W.call "_.get_payload(decode=_)" [p, a.2.getD (W.bool false)]; after b := W.test "isinstance(_, str)" [l]; if b = true then after g := W.call "StringIO(_)" [l]; then! W.call "yield from _" [g]; gives () else gives ()) s k
theorem bodyLines_only (n : Nat) : Only (fun a s R => BodyLinesIs W n a s (Ret R) (Err R)) (bodyLines W n) := by same_e bodyLines BodyLinesIs []
/-- A generator. For each part of `walk()`: the part itself if its `get_content_maintype()` is equal to `maintype`, which is `text` if left out, and `subtype` is None or left out, or equal to its `get_content_subtype()`. The subtype of a part is only asked for where the main type is equal and `subtype` is not None. -/
def TypedPartsIs (n : Nat) (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let sub := a.2.2.getD W.none
  after w := W.call "_.walk()" [a.1];
  Over W h n w () (fun _ p s k => after m := W.call "_.get_content_maintype()" [p]; after b := W.test "_ == _" [m, a.2.1.getD (W.s "text")]; if b = true then (if W.isNone sub = true then then! W.call "yield _" [p]; gives () else after t := W.call "_.get_content_subtype()" [p]; after b := W.test "_ == _" [t, sub]; if b = true then then! W.call "yield _" [p]; gives () else gives ()) else gives ()) s k
theorem typedParts_only (n : Nat) : Only (fun a s R => TypedPartsIs W n a s (Ret R) (Err R)) (typedParts W n) := by same_e typedParts TypedPartsIs []
/-- Prints to `fp`, or to the `sys.stdout` of now if that is None or left out: four blanks for each level and `get_content_type()`, without the end of the line; then, if `include_default` is true, a blank, `get_default_type()` in square brackets; then the end of the line. If `is_multipart()` is true, `_structure` is called for each item of `get_payload()`, with the same file, the level and one, and the same `include_default`. -/
def StructureIs (n : Nat) (a : O × Option O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop :=
  let level := a.2.2.1.getD (W.int 0); let inc := a.2.2.2.getD (W.bool false); let fp := a.2.1.getD W.none
  let to (fp : O) (s : U) : Prop :=
    let parts (s : U) : Prop := ask b := "_.is_multipart()" [a.1]; if b = true then after l := W.call "_.get_payload()" [a.1]; Over W h n l () (fun _ p s k => after l := W.call "_ + _" [level, W.int 1]; then! W.call "_structure(_, _, _, _)" [p, fp, l, inc]; gives ()) s k else gives ()
    after m := W.call "_ * _" [level, W.int 4]; after tab := W.call "_ * _" [W.s " ", m]; after t := W.call "_.get_content_type()" [a.1]; after t := W.call "_ + _" [tab, t]; then! W.call "print(_, end=_, file=_)" [t, W.s "", fp];
    after b := W.truth inc; if b = true then after d := W.call "_.get_default_type()" [a.1]; after t := W.call "_ % _" [W.s " [%s]", d]; then! W.call "print(_, file=_)" [t, fp]; parts s else then! W.call "print(file=_)" [fp]; parts s
  if W.isNone fp = true then after fp := W.call "sys.stdout" []; to fp s else to fp s
theorem structure_only (n : Nat) : Only (fun a s R => StructureIs W n a s (Ret R) (Err R)) (structure_ W n) := by same_e structure_ StructureIs []

/-- `_class` is the class, or None if left out, and `policy` the policy, or compat32 if left out. -/
def ParserInitIs (a : O × Option O × Option O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := put "_class" a.1 (a.2.1.getD W.none); put "policy" a.1 (a.2.2.getD (W.glob "compat32")); gives ()
theorem parserInit_only : Only (fun a s R => ParserInitIs W a s (Ret R) (Err R)) (parserInit W) := by same_e parserInit ParserInitIs []
/-- A new FeedParser of `_class` and `policy`, told to read only the headers if `headersonly` is true; it is fed with `read(8192)` of the file as long as that gives something true; the value is that of its `close()`. If a step raises, the parser is not closed. -/
def ParserParseIs (n : Nat) (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after c := W.attr "_class" a.1; after p := W.attr "policy" a.1; after f := W.call "FeedParser(_, policy=_)" [c, p];
  let read (s : U) : Prop := While W h (fun _ s k => after d := W.call "_.read(_)" [a.2.1, W.int 8192]; after b := W.truth d; if b = true then then! W.call "_.feed(_)" [f, d]; gives (.inl ()) else gives (.inr ())) n () s fun _ s => Go h (W.call "_.close()" [f]) s k
  after b := W.truth (a.2.2.getD (W.bool false)); if b = true then then! W.call "_._set_headersonly()" [f]; read s else read s
theorem parserParse_only (n : Nat) : Only (fun a s R => ParserParseIs W n a s (Ret R) (Err R)) (parserParse W n) := by same_e parserParse ParserParseIs []
/-- What `parse` of the object gives for a `StringIO` of the text, with `headersonly` passed on as it is, False if left out -/
def ParserParsestrIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := after f := W.call "StringIO(_)" [a.2.1]; Go h (W.call "_.parse(_, headersonly=_)" [a.1, f, a.2.2.getD (W.bool false)]) s k
theorem parserParsestr_only : Only (fun a s R => ParserParsestrIs W a s (Ret R) (Err R)) (parserParsestr W) := by same_e parserParsestr ParserParsestrIs []
/-- `Parser.parse` with True for `headersonly`, whatever was given for it -/
def HeaderParseIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "Parser.parse(_, _, _)" [a.1, a.2.1, W.bool true]) s k
theorem headerParse_only : Only (fun a s R => HeaderParseIs W a s (Ret R) (Err R)) (headerParse W) := by same_e headerParse HeaderParseIs []
/-- `Parser.parsestr` with True for `headersonly`, whatever was given for it -/
def HeaderParsestrIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "Parser.parsestr(_, _, _)" [a.1, a.2.1, W.bool true]) s k
theorem headerParsestr_only : Only (fun a s R => HeaderParsestrIs W a s (Ret R) (Err R)) (headerParsestr W) := by same_e headerParsestr HeaderParsestrIs []
/-- `parser` is a new Parser with the same arguments, by position and by name. -/
def BytesInitIs (a : O × O × O) (s : U) (k : Unit → U → Prop) (h : O → U → Prop) : Prop := after p := W.call "Parser(*_, **_)" [a.2.1, a.2.2]; put "parser" a.1 p; gives ()
theorem bytesInit_only : Only (fun a s R => BytesInitIs W a s (Ret R) (Err R)) (bytesInit W) := by same_e bytesInit BytesInitIs []
/-- A `TextIOWrapper` of the file, for ascii with surrogateescape, goes to `parse` of `parser`, with `headersonly` by position, False if left out. In any case, after a value or an exception, the wrapper is then detached, so the file stays open; an exception of `detach` is the outcome. -/
def BytesParseIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after w := W.call "TextIOWrapper(_, encoding=_, errors=_)" [a.2.1, W.s "ascii", W.s "surrogateescape"];
  let h' : O → U → Prop := fun e s => then! W.call "_.detach()" [w]; h e s
  Go h' (W.attr "parser" a.1) s fun p s => Go h' (W.call "_.parse(_, _)" [p, w, a.2.2.getD (W.bool false)]) s fun m s => then! W.call "_.detach()" [w]; gives m
theorem bytesParse_only : Only (fun a s R => BytesParseIs W a s (Ret R) (Err R)) (bytesParse W) := by same_e bytesParse BytesParseIs []
/-- The bytes, decoded by ascii with surrogateescape, go to `parsestr` of `parser`, with `headersonly` by position, False if left out. -/
def BytesParsebytesIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop :=
  after t := W.call "_.decode(_, errors=_)" [a.2.1, W.s "ASCII", W.s "surrogateescape"]; after p := W.attr "parser" a.1; Go h (W.call "_.parsestr(_, _)" [p, t, a.2.2.getD (W.bool false)]) s k
theorem bytesParsebytes_only : Only (fun a s R => BytesParsebytesIs W a s (Ret R) (Err R)) (bytesParsebytes W) := by same_e bytesParsebytes BytesParsebytesIs []
/-- `BytesParser.parse` with `headersonly=True`, whatever was given for it -/
def BytesHeaderParseIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "BytesParser.parse(_, _, headersonly=_)" [a.1, a.2.1, W.bool true]) s k
theorem bytesHeaderParse_only : Only (fun a s R => BytesHeaderParseIs W a s (Ret R) (Err R)) (bytesHeaderParse W) := by same_e bytesHeaderParse BytesHeaderParseIs []
/-- `BytesParser.parsebytes` with `headersonly=True`, whatever was given for it -/
def BytesHeaderParsebytesIs (a : O × O × Option O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := Go h (W.call "BytesParser.parsebytes(_, _, headersonly=_)" [a.1, a.2.1, W.bool true]) s k
theorem bytesHeaderParsebytes_only : Only (fun a s R => BytesHeaderParsebytesIs W a s (Ret R) (Err R)) (bytesHeaderParsebytes W) := by same_e bytesHeaderParsebytes BytesHeaderParsebytesIs []

/-- `Parser` is imported now; one is made with the other arguments, by position and by name, and the value is that of its `parsestr` for the text. -/
def FromStringIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := then! W.call "from email.parser import Parser" []; after p := W.call "Parser(*_, **_)" [a.2.1, a.2.2]; Go h (W.call "_.parsestr(_)" [p, a.1]) s k
theorem fromString_only : Only (fun a s R => FromStringIs W a s (Ret R) (Err R)) (fromString W) := by same_e fromString FromStringIs [messageFrom]; exact Iff.rfl
/-- `BytesParser` is imported now; one is made with the other arguments, by position and by name, and the value is that of its `parsebytes` for the bytes. -/
def FromBytesIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := then! W.call "from email.parser import BytesParser" []; after p := W.call "BytesParser(*_, **_)" [a.2.1, a.2.2]; Go h (W.call "_.parsebytes(_)" [p, a.1]) s k
theorem fromBytes_only : Only (fun a s R => FromBytesIs W a s (Ret R) (Err R)) (fromBytes W) := by same_e fromBytes FromBytesIs [messageFrom]; exact Iff.rfl
/-- `Parser` is imported now; one is made with the other arguments, by position and by name, and the value is that of its `parse` for the file. -/
def FromFileIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := then! W.call "from email.parser import Parser" []; after p := W.call "Parser(*_, **_)" [a.2.1, a.2.2]; Go h (W.call "_.parse(_)" [p, a.1]) s k
theorem fromFile_only : Only (fun a s R => FromFileIs W a s (Ret R) (Err R)) (fromFile W) := by same_e fromFile FromFileIs [messageFrom]; exact Iff.rfl
/-- `BytesParser` is imported now; one is made with the other arguments, by position and by name, and the value is that of its `parse` for the file. -/
def FromBinaryFileIs (a : O × O × O) (s : U) (k : O → U → Prop) (h : O → U → Prop) : Prop := then! W.call "from email.parser import BytesParser" []; after p := W.call "BytesParser(*_, **_)" [a.2.1, a.2.2]; Go h (W.call "_.parse(_)" [p, a.1]) s k
theorem fromBinaryFile_only : Only (fun a s R => FromBinaryFileIs W a s (Ret R) (Err R)) (fromBinaryFile W) := by same_e fromBinaryFile FromBinaryFileIs [messageFrom]; exact Iff.rfl
end
end PyLean.CoreLibs.EmailRest
