import PyLean.Registry
import PyLean.CoreLibs.EmailRest.SmallWrong

/-! Registry entries of Lib/email/encoders.py, Lib/email/errors.py, Lib/email/iterators.py, Lib/email/parser.py, Lib/email/__init__.py -/

namespace PyLean.CoreLibs.EmailRest

open PyLean PyLean.Registry
open PyLean.TextLibs.Sh

def EmailEncodersRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => QencodeIs W a s (Ret R) (Err R)) (qencode W)) ∧
  (Only (fun a s R => EncodeBase64Is W a s (Ret R) (Err R)) (encodeBase64 W)) ∧
  (Only (fun a s R => EncodeQuopriIs W a s (Ret R) (Err R)) (encodeQuopri W)) ∧
  (Only (fun a s R => Encode7or8Is W a s (Ret R) (Err R)) (encode7or8 W)) ∧
  (Only (fun a s R => EncodeNoopIs W a s (Ret R) (Err R)) (encodeNoop W))
theorem emailEncodersRun_proven : EmailEncodersRun := fun {U O} W =>
  ⟨qencode_only W, encodeBase64_only W, encodeQuopri_only W, encode7or8_only W, encodeNoop_only W⟩
def EmailErrorsRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => DefectInitIs W a s (Ret R) (Err R)) (defectInit W)) ∧
  (Only (fun a s R => HeaderDefectInitIs W a s (Ret R) (Err R)) (headerDefectInit W)) ∧
  (Only (fun a s R => NonPrintableInitIs W a s (Ret R) (Err R)) (nonPrintableInit W)) ∧
  (Only (fun a s R => NonPrintableStrIs W a s (Ret R) (Err R)) (nonPrintableStr W))
theorem emailErrorsRun_proven : EmailErrorsRun := fun {U O} W =>
  ⟨defectInit_only W, headerDefectInit_only W, nonPrintableInit_only W, nonPrintableStr_only W⟩
def EmailIteratorsRun : Prop := ∀ {U O : Type} (W : World U O),
  (∀ n : Nat, Only (fun a s R => WalkGenIs W n a s (Ret R) (Err R)) (walkGen W n)) ∧
  (∀ n : Nat, Only (fun a s R => BodyLinesIs W n a s (Ret R) (Err R)) (bodyLines W n)) ∧
  (∀ n : Nat, Only (fun a s R => TypedPartsIs W n a s (Ret R) (Err R)) (typedParts W n)) ∧
  (∀ n : Nat, Only (fun a s R => StructureIs W n a s (Ret R) (Err R)) (structure_ W n))
theorem emailIteratorsRun_proven : EmailIteratorsRun := fun {U O} W =>
  ⟨walkGen_only W, bodyLines_only W, typedParts_only W, structure_only W⟩
def EmailParserRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => ParserInitIs W a s (Ret R) (Err R)) (parserInit W)) ∧
  (∀ n : Nat, Only (fun a s R => ParserParseIs W n a s (Ret R) (Err R)) (parserParse W n)) ∧
  (Only (fun a s R => ParserParsestrIs W a s (Ret R) (Err R)) (parserParsestr W)) ∧
  (Only (fun a s R => HeaderParseIs W a s (Ret R) (Err R)) (headerParse W)) ∧
  (Only (fun a s R => HeaderParsestrIs W a s (Ret R) (Err R)) (headerParsestr W)) ∧
  (Only (fun a s R => BytesInitIs W a s (Ret R) (Err R)) (bytesInit W)) ∧
  (Only (fun a s R => BytesParseIs W a s (Ret R) (Err R)) (bytesParse W)) ∧
  (Only (fun a s R => BytesParsebytesIs W a s (Ret R) (Err R)) (bytesParsebytes W)) ∧
  (Only (fun a s R => BytesHeaderParseIs W a s (Ret R) (Err R)) (bytesHeaderParse W)) ∧
  (Only (fun a s R => BytesHeaderParsebytesIs W a s (Ret R) (Err R)) (bytesHeaderParsebytes W))
theorem emailParserRun_proven : EmailParserRun := fun {U O} W =>
  ⟨parserInit_only W, parserParse_only W, parserParsestr_only W, headerParse_only W, headerParsestr_only W, bytesInit_only W, bytesParse_only W, bytesParsebytes_only W, bytesHeaderParse_only W, bytesHeaderParsebytes_only W⟩
def EmailFromRun : Prop := ∀ {U O : Type} (W : World U O),
  (Only (fun a s R => FromStringIs W a s (Ret R) (Err R)) (fromString W)) ∧
  (Only (fun a s R => FromBytesIs W a s (Ret R) (Err R)) (fromBytes W)) ∧
  (Only (fun a s R => FromFileIs W a s (Ret R) (Err R)) (fromFile W)) ∧
  (Only (fun a s R => FromBinaryFileIs W a s (Ret R) (Err R)) (fromBinaryFile W))
theorem emailFromRun_proven : EmailFromRun := fun {U O} W =>
  ⟨fromString_only W, fromBytes_only W, fromFile_only W, fromBinaryFile_only W⟩

def smallEntries : List Entry := [
  { id := "email-encoders", pyFile := "Lib/email/encoders.py", pyFns := ["_qencode", "encode_base64", "encode_quopri", "encode_7or8bit", "encode_noop"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. _qencode: What `encodestring` of quopri gives for the bytes, with `quotetabs=True`, and in it `replace(b' ', b'=20')`. encode_base64: The payload is read with `decode=True`; its `encodebytes` of base64, as a str by ascii, is set as the payload; then a header `Content-Transfer-Encoding` with `base64` is set. Any header of this name that is there already is not looked at. encode_quopri: The payload is read with `decode=True`; what `_qencode` gives for it is set as the payload, bytes as it is; then a header `Content-Transfer-Encoding` with `quoted-printable` is set. encode_7or8bit: The payload is read with `decode=True`. The header `Content-Transfer-Encoding` is set to `7bit` if the payload is None or `decode('ascii')` of it works, and to `8bit` if that raises a UnicodeError. The payload is not changed. encode_noop: None; the message is not looked at and nothing changes. The body is constant."
    source := "Lib/email/encoders.py:19-22, 25-33, 36-44, 47-61, 64-65", status := .proven, prop := ``EmailEncodersRun, thm := some ``emailEncodersRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in SmallWrong.lean." },
  { id := "email-errors", pyFile := "Lib/email/errors.py", pyFns := ["MessageDefect.__init__", "HeaderDefect.__init__", "NonPrintableDefect.__init__", "NonPrintableDefect.__str__"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. MessageDefect.__init__: If the line is not None, the `__init__` of ValueError gets it as its one argument; if it is None or left out, that is not called. In both cases `line` is the line. HeaderDefect.__init__: The `__init__` of MessageDefect with the same arguments, by position and by name; nothing else. NonPrintableDefect.__init__: The `__init__` of HeaderDefect gets the characters as the line; then `non_printables` is what was given. NonPrintableDefect.__str__: `the following ASCII non-printables found in header: ` and then the format of `non_printables`."
    source := "Lib/email/errors.py:40-43, 88-89, 100-102, 104-106", status := .proven, prop := ``EmailErrorsRun, thm := some ``emailErrorsRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in SmallWrong.lean." },
  { id := "email-iterators", pyFile := "Lib/email/iterators.py", pyFns := ["walk", "body_line_iterator", "typed_subpart_iterator", "_structure"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. walk: A generator. First the message itself. Then, if `is_multipart()` is true, for each item of `get_payload()`, asked for when the one before is done, all that its own `walk()` yields. body_line_iterator: A generator. For each part of `walk()`: `get_payload(decode=decode)`, where `decode` is passed on as it is and False if left out; if that is a str, all lines of a `StringIO` of it, so also `\\r` alone does not end one; if it is not, as bytes, a list or None, nothing. typed_subpart_iterator: A generator. For each part of `walk()`: the part itself if its `get_content_maintype()` is equal to `maintype`, which is `text` if left out, and `subtype` is None or left out, or equal to its `get_content_subtype()`. The subtype of a part is only asked for where the main type is equal and `subtype` is not None. _structure: Prints to `fp`, or to the `sys.stdout` of now if that is None or left out: four blanks for each level and `get_content_type()`, without the end of the line; then, if `include_default` is true, a blank, `get_default_type()` in square brackets; then the end of the line. If `is_multipart()` is true, `_structure` is called for each item of `get_payload()`, with the same file, the level and one, and the same `include_default`."
    source := "Lib/email/iterators.py:19-28, 32-40, 43-53, 56-68", status := .proven, prop := ``EmailIteratorsRun, thm := some ``emailIteratorsRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in SmallWrong.lean." },
  { id := "email-parser", pyFile := "Lib/email/parser.py", pyFns := ["Parser.__init__", "Parser.parse", "Parser.parsestr", "HeaderParser.parse", "HeaderParser.parsestr", "BytesParser.__init__", "BytesParser.parse", "BytesParser.parsebytes", "BytesHeaderParser.parse", "BytesHeaderParser.parsebytes"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. Parser.__init__: `_class` is the class, or None if left out, and `policy` the policy, or compat32 if left out. Parser.parse: A new FeedParser of `_class` and `policy`, told to read only the headers if `headersonly` is true; it is fed with `read(8192)` of the file as long as that gives something true; the value is that of its `close()`. If a step raises, the parser is not closed. Parser.parsestr: What `parse` of the object gives for a `StringIO` of the text, with `headersonly` passed on as it is, False if left out. HeaderParser.parse: `Parser.parse` with True for `headersonly`, whatever was given for it. HeaderParser.parsestr: `Parser.parsestr` with True for `headersonly`, whatever was given for it. BytesParser.__init__: `parser` is a new Parser with the same arguments, by position and by name. BytesParser.parse: A `TextIOWrapper` of the file, for ascii with surrogateescape, goes to `parse` of `parser`, with `headersonly` by position, False if left out. In any case, after a value or an exception, the wrapper is then detached, so the file stays open; an exception of `detach` is the outcome. BytesParser.parsebytes: The bytes, decoded by ascii with surrogateescape, go to `parsestr` of `parser`, with `headersonly` by position, False if left out. BytesHeaderParser.parse: `BytesParser.parse` with `headersonly=True`, whatever was given for it. BytesHeaderParser.parsebytes: `BytesParser.parsebytes` with `headersonly=True`, whatever was given for it."
    source := "Lib/email/parser.py:17-39, 41-54, 56-64, 68-69, 71-72, 77-93, 95-107, 110-119, 123-124, 126-127", status := .proven, prop := ``EmailParserRun, thm := some ``emailParserRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in SmallWrong.lean." },
  { id := "email-from", pyFile := "Lib/email/__init__.py", pyFns := ["message_from_string", "message_from_bytes", "message_from_file", "message_from_binary_file"]
    statement := "For every outside, all arguments and every number of passes: each function returns or raises exactly what is said here, with these calls, attribute reads and changes in this order and no others; an exception of any step goes on at once unless a text says otherwise. message_from_string: `Parser` is imported now; one is made with the other arguments, by position and by name, and the value is that of its `parsestr` for the text. message_from_bytes: `BytesParser` is imported now; one is made with the other arguments, by position and by name, and the value is that of its `parsebytes` for the bytes. message_from_file: `Parser` is imported now; one is made with the other arguments, by position and by name, and the value is that of its `parse` for the file. message_from_binary_file: `BytesParser` is imported now; one is made with the other arguments, by position and by name, and the value is that of its `parse` for the file."
    source := "Lib/email/__init__.py:31-37, 39-45, 47-53, 55-61", status := .proven, prop := ``EmailFromRun, thm := some ``emailFromRun_proven
    notes := "The steps are those of the source text, each one a call, an attribute, an operator or the truth of an object of the outside, which can give anything, raise anything and change everything. What a called function of the package does is not said here, only that it is called and with what. Difftest: corelibs_email_small.py runs the source of the real module with such an outside. Wrong functions, at least three for each that is not constant, are refuted in SmallWrong.lean." }
]
end PyLean.CoreLibs.EmailRest
