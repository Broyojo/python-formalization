import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.SmallWrongDefs
import PyLean.CoreLibs.EmailRest.SmallSpec

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

namespace PyLean.CoreLibs.EmailRest
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Op (none_)

/-- A `_qencode` that does not encode blanks -/
theorem _qencode_wrong1 : Refuted (qencode_only rW) (qencodeBlanks rW) :=
  bad (qencode_only rW), (ob 2), { tape := [] }
/-- A `_qencode` that leaves tabs as they are -/
theorem _qencode_wrong2 : Refuted (qencode_only rW) (qencodeTabs rW) :=
  bad (qencode_only rW), (ob 2), { tape := [] }
/-- A `_qencode` that does not have the step `_encodestring(_, quotetabs=_)`, as if it gave None, no or 0 -/
theorem _qencode_wrong3 : Refuted (qencode_only rW) (qencode (skip "_encodestring(_, quotetabs=_)" rW)) :=
  bad (qencode_only rW), (ob 2), { tape := [] }
/-- A `encode_base64` that takes the payload as it is, still encoded -/
theorem encode_base64_wrong1 : Refuted (encodeBase64_only rW) (b64Raw rW) :=
  bad (encodeBase64_only rW), (ob 2), { tape := [] }
/-- A `encode_base64` that sets the header before the payload is read, so that the payload is decoded by the new header -/
theorem encode_base64_wrong2 : Refuted (encodeBase64_only rW) (b64Early rW) :=
  bad (encodeBase64_only rW), (ob 2), { tape := [] }
/-- A `encode_base64` that does not have the step `_bencode(_)`, as if it gave None, no or 0 -/
theorem encode_base64_wrong3 : Refuted (encodeBase64_only rW) (encodeBase64 (skip "_bencode(_)" rW)) :=
  bad (encodeBase64_only rW), (ob 2), { tape := [] }
/-- A `encode_quopri` that takes `encodestring` for `_qencode`, so blanks stay -/
theorem encode_quopri_wrong1 : Refuted (encodeQuopri_only rW) (qpBlanks rW) :=
  bad (encodeQuopri_only rW), (ob 1), { tape := [] }
/-- A `encode_quopri` that replaces a header that is there already -/
theorem encode_quopri_wrong2 : Refuted (encodeQuopri_only rW) (qpReplace rW) :=
  bad (encodeQuopri_only rW), (ob 1), { tape := [] }
/-- A `encode_quopri` that does not have the step `_.set_payload(_)`, as if it gave None, no or 0 -/
theorem encode_quopri_wrong3 : Refuted (encodeQuopri_only rW) (encodeQuopri (skip "_.set_payload(_)" rW)) :=
  bad (encodeQuopri_only rW), (ob 1), { tape := [] }
/-- A `encode_7or8bit` that sets nothing for a message without a payload -/
theorem encode_7or8bit_wrong1 : Refuted (encode7or8_only rW) (bitsNone rW) :=
  bad (encode7or8_only rW), (ob 3), { tape := [] }
/-- A `encode_7or8bit` that has the two values the other way round -/
theorem encode_7or8bit_wrong2 : Refuted (encode7or8_only rW) (bitsSwapped rW) :=
  bad (encode7or8_only rW), (ob 3), { tape := [ok (ob 1)] }
/-- A `encode_7or8bit` that does not have the step `_.get_payload(decode=_)`, as if it gave None, no or 0 -/
theorem encode_7or8bit_wrong3 : Refuted (encode7or8_only rW) (encode7or8 (skip "_.get_payload(decode=_)" rW)) :=
  bad (encode7or8_only rW), (ob 3), { tape := [] }
/-- A `encode_noop` that sets a header -/
theorem encode_noop_wrong1 : Refuted (encodeNoop_only rW) (noopSets rW) :=
  bad (encodeNoop_only rW), (ob 5), { tape := [] }
/-- A `MessageDefect.__init__` that calls the `__init__` of ValueError for None too, so `args` is `(None,)` -/
theorem MessageDefect___init___wrong1 : Refuted (defectInit_only rW) (defectAlways rW) :=
  bad (defectInit_only rW), (ob 5, none), { tape := [] }
/-- A `MessageDefect.__init__` that sets `line` only if there is one -/
theorem MessageDefect___init___wrong2 : Refuted (defectInit_only rW) (defectUnset rW) :=
  bad (defectInit_only rW), (ob 5, none), { tape := [] }
/-- A `MessageDefect.__init__` that does not have the step `line`, as if it gave None, no or 0 -/
theorem MessageDefect___init___wrong3 : Refuted (defectInit_only rW) (defectInit (skip "line" rW)) :=
  bad (defectInit_only rW), (ob 4, some (ob 3)), { tape := [] }
/-- A `HeaderDefect.__init__` that loses the arguments by name -/
theorem HeaderDefect___init___wrong1 : Refuted (headerDefectInit_only rW) (headerNoKw rW) :=
  bad (headerDefectInit_only rW), (ob 4, tupV [], lstV []), { tape := [] }
/-- A `HeaderDefect.__init__` that gives the tuple of the arguments as one -/
theorem HeaderDefect___init___wrong2 : Refuted (headerDefectInit_only rW) (headerTuple rW) :=
  bad (headerDefectInit_only rW), (ob 4, tupV [], lstV []), { tape := [] }
/-- A `HeaderDefect.__init__` that does not have the step `super().__init__(*_, **_)`, as if it gave None, no or 0 -/
theorem HeaderDefect___init___wrong3 : Refuted (headerDefectInit_only rW) (headerDefectInit (skip "super().__init__(*_, **_)" rW)) :=
  bad (headerDefectInit_only rW), (ob 4, tupV [], lstV []), { tape := [] }
/-- A `NonPrintableDefect.__init__` that does not call the class above, so there is no `line` -/
theorem NonPrintableDefect___init___wrong1 : Refuted (nonPrintableInit_only rW) (npNoSuper rW) :=
  bad (nonPrintableInit_only rW), (ob 2, ob 5), { tape := [] }
/-- A `NonPrintableDefect.__init__` that keeps the text of the characters -/
theorem NonPrintableDefect___init___wrong2 : Refuted (nonPrintableInit_only rW) (npText rW) :=
  bad (nonPrintableInit_only rW), (ob 2, ob 5), { tape := [] }
/-- A `NonPrintableDefect.__init__` that does not have the step `non_printables`, as if it gave None, no or 0 -/
theorem NonPrintableDefect___init___wrong3 : Refuted (nonPrintableInit_only rW) (nonPrintableInit (skip "non_printables" rW)) :=
  bad (nonPrintableInit_only rW), (ob 2, ob 5), { tape := [] }
/-- A `NonPrintableDefect.__str__` that shows `line` -/
theorem NonPrintableDefect___str___wrong1 : Refuted (nonPrintableStr_only rW) (npLine rW) :=
  bad (nonPrintableStr_only rW), (ob 2), { tape := [] }
/-- A `NonPrintableDefect.__str__` that gives the characters without the sentence -/
theorem NonPrintableDefect___str___wrong2 : Refuted (nonPrintableStr_only rW) (npBare rW) :=
  bad (nonPrintableStr_only rW), (ob 2), { tape := [] }
/-- A `NonPrintableDefect.__str__` that takes the object itself for its `non_printables` -/
theorem NonPrintableDefect___str___wrong3 : Refuted (nonPrintableStr_only rW) (nonPrintableStr (skip1 "non_printables" rW)) :=
  bad (nonPrintableStr_only rW), (ob 2), { tape := [] }
/-- A `walk` that yields the message after its parts -/
theorem walk_wrong1 : Refuted (walkGen_only rW EmailMod.fuel) (walkAfter rW EmailMod.fuel) :=
  bad (walkGen_only rW EmailMod.fuel), (ob 3), { tape := [] }
/-- A `walk` that goes only one level deep -/
theorem walk_wrong2 : Refuted (walkGen_only rW EmailMod.fuel) (walkFlat rW EmailMod.fuel) :=
  bad (walkGen_only rW EmailMod.fuel), (ob 3), { tape := [ok (ob 1), ok (ob 4), yes, ok (ob 3), ok (ob 5), item (ob 4)] }
/-- A `walk` that does not have the step `_.get_payload()`, as if it gave None, no or 0 -/
theorem walk_wrong3 : Refuted (walkGen_only rW EmailMod.fuel) (walkGen (skip "_.get_payload()" rW) EmailMod.fuel) :=
  bad (walkGen_only rW EmailMod.fuel), (ob 3), { tape := [ok (ob 1), ok (ob 4), yes] }
/-- A `body_line_iterator` that does not pass `decode` on -/
theorem body_line_iterator_wrong1 : Refuted (bodyLines_only rW EmailMod.fuel) (linesDecode rW EmailMod.fuel) :=
  bad (bodyLines_only rW EmailMod.fuel), (ob 1, some (.at 1 [1])), { tape := [ok (ob 4), ok (ob 2), item (ob 5)] }
/-- A `body_line_iterator` that yields each payload as one -/
theorem body_line_iterator_wrong2 : Refuted (bodyLines_only rW EmailMod.fuel) (linesWhole rW EmailMod.fuel) :=
  bad (bodyLines_only rW EmailMod.fuel), (ob 1, some (.at 1 [1])), { tape := [ok (ob 4), ok (ob 2), item (ob 5), ok (ob 0), yes] }
/-- A `body_line_iterator` that does not have the step `StringIO(_)`, as if it gave None, no or 0 -/
theorem body_line_iterator_wrong3 : Refuted (bodyLines_only rW EmailMod.fuel) (bodyLines (skip "StringIO(_)" rW) EmailMod.fuel) :=
  bad (bodyLines_only rW EmailMod.fuel), (ob 1, some (.at 1 [1])), { tape := [ok (ob 4), ok (ob 2), item (ob 5), ok (ob 0), yes] }
/-- A `typed_subpart_iterator` that takes every main type if none is given -/
theorem typed_subpart_iterator_wrong1 : Refuted (typedParts_only rW EmailMod.fuel) (typedAny rW EmailMod.fuel) :=
  bad (typedParts_only rW EmailMod.fuel), (ob 2, none, some (none_)), { tape := [ok (ob 4), ok (ob 2), item (ob 3)] }
/-- A `typed_subpart_iterator` that does not look at the subtype -/
theorem typed_subpart_iterator_wrong2 : Refuted (typedParts_only rW EmailMod.fuel) (typedMain rW EmailMod.fuel) :=
  bad (typedParts_only rW EmailMod.fuel), (ob 2, none, some (ob 3)), { tape := [ok (ob 2), ok (ob 4), item (ob 1), ok (tx "text")] }
/-- A `typed_subpart_iterator` that does not have the step `yield _`, as if it gave None, no or 0 -/
theorem typed_subpart_iterator_wrong3 : Refuted (typedParts_only rW EmailMod.fuel) (typedParts (skip "yield _" rW) EmailMod.fuel) :=
  bad (typedParts_only rW EmailMod.fuel), (ob 0, none, some (none_)), { tape := [ok (ob 4), ok (ob 5), item (ob 0), ok (tx "text")] }
/-- A `_structure` that goes on with the level that it has -/
theorem _structure_wrong1 : Refuted (structure_only rW EmailMod.fuel) (structLevel rW EmailMod.fuel) :=
  bad (structure_only rW EmailMod.fuel), (ob 0, some (ob 4), none, some (.at 1 [0])), { tape := [ok (tx "text/plain"), ok (ob 5), ok (ob 0), ok (ob 0), yes, ok (ob 5), ok (ob 3), item (ob 5)] }
/-- A `_structure` that does not pass `include_default` on to the parts -/
theorem _structure_wrong2 : Refuted (structure_only rW EmailMod.fuel) (structDefault rW EmailMod.fuel) :=
  bad (structure_only rW EmailMod.fuel), (ob 0, some (ob 4), none, some (.at 1 [0])), { tape := [ok (tx "text/plain"), ok (ob 5), ok (ob 0), ok (ob 0), yes, ok (ob 5), ok (ob 3), item (ob 5)] }
/-- A `_structure` that does not have the step `print(_, file=_)`, as if it gave None, no or 0 -/
theorem _structure_wrong3 : Refuted (structure_only rW EmailMod.fuel) (structure_ (skip "print(_, file=_)" rW) EmailMod.fuel) :=
  bad (structure_only rW EmailMod.fuel), (ob 4, some (none_), some (.int 2), some (.at 1 [1])), { tape := [] }
/-- A `Parser.__init__` that takes Message for a class that is left out, so the policy's own factory is not asked -/
theorem Parser___init___wrong1 : Refuted (parserInit_only rW) (initMessage rW) :=
  bad (parserInit_only rW), (ob 2, none, some (none_)), { tape := [] }
/-- A `Parser.__init__` that takes the policy `default` if none is given -/
theorem Parser___init___wrong2 : Refuted (parserInit_only rW) (initDefault rW) :=
  bad (parserInit_only rW), (ob 0, some (none_), none), { tape := [] }
/-- A `Parser.__init__` that does not have the step `policy`, as if it gave None, no or 0 -/
theorem Parser___init___wrong3 : Refuted (parserInit_only rW) (parserInit (skip "policy" rW)) :=
  bad (parserInit_only rW), (ob 0, some (none_), some (ob 5)), { tape := [] }
/-- A `Parser.parse` that reads the whole file at once -/
theorem Parser_parse_wrong1 : Refuted (parserParse_only rW EmailMod.fuel) (parseOnce rW EmailMod.fuel) :=
  bad (parserParse_only rW EmailMod.fuel), (ob 5, ob 5, some (ob 1)), { tape := [] }
/-- A `Parser.parse` that forgets the policy -/
theorem Parser_parse_wrong2 : Refuted (parserParse_only rW EmailMod.fuel) (parsePolicy rW EmailMod.fuel) :=
  bad (parserParse_only rW EmailMod.fuel), (ob 5, ob 5, some (ob 1)), { tape := [] }
/-- A `Parser.parse` that does not have the step `_.feed(_)`, as if it gave None, no or 0 -/
theorem Parser_parse_wrong3 : Refuted (parserParse_only rW EmailMod.fuel) (parserParse (skip "_.feed(_)" rW) EmailMod.fuel) :=
  bad (parserParse_only rW EmailMod.fuel), (ob 2, ob 4, none), { tape := [ok (ob 5), ok (ob 1), ok (ob 2), ok (ob 1), yes] }
/-- A `Parser.parsestr` that does not pass `headersonly` on -/
theorem Parser_parsestr_wrong1 : Refuted (parserParsestr_only rW) (parsestrAll rW) :=
  bad (parserParsestr_only rW), (ob 4, ob 0, some (ob 4)), { tape := [] }
/-- A `Parser.parsestr` that calls `Parser.parse`, so a `parse` of a subclass is not used -/
theorem Parser_parsestr_wrong2 : Refuted (parserParsestr_only rW) (parsestrOwn rW) :=
  bad (parserParsestr_only rW), (ob 2, ob 2, some (.at 1 [0])), { tape := [] }
/-- A `Parser.parsestr` that does not have the step `_.parse(_, headersonly=_)`, as if it gave None, no or 0 -/
theorem Parser_parsestr_wrong3 : Refuted (parserParsestr_only rW) (parserParsestr (skip "_.parse(_, headersonly=_)" rW)) :=
  bad (parserParsestr_only rW), (ob 2, ob 2, some (.at 1 [0])), { tape := [] }
/-- A `HeaderParser.parse` that looks at `headersonly` -/
theorem HeaderParser_parse_wrong1 : Refuted (headerParse_only rW) (headerParseGiven rW) :=
  bad (headerParse_only rW), (ob 2, ob 4, some (.at 1 [0])), { tape := [] }
/-- A `HeaderParser.parse` that calls `parse` of the object, which is itself -/
theorem HeaderParser_parse_wrong2 : Refuted (headerParse_only rW) (headerParseSelf rW) :=
  bad (headerParse_only rW), (ob 2, ob 3, none), { tape := [] }
/-- A `HeaderParser.parse` that does not have the step `Parser.parse(_, _, _)`, as if it gave None, no or 0 -/
theorem HeaderParser_parse_wrong3 : Refuted (headerParse_only rW) (headerParse (skip "Parser.parse(_, _, _)" rW)) :=
  bad (headerParse_only rW), (ob 2, ob 3, none), { tape := [] }
/-- A `HeaderParser.parsestr` that looks at `headersonly` -/
theorem HeaderParser_parsestr_wrong1 : Refuted (headerParsestr_only rW) (headerStrGiven rW) :=
  bad (headerParsestr_only rW), (ob 0, ob 5, some (ob 2)), { tape := [] }
/-- A `HeaderParser.parsestr` that goes to `parse` with the text -/
theorem HeaderParser_parsestr_wrong2 : Refuted (headerParsestr_only rW) (headerStrParse rW) :=
  bad (headerParsestr_only rW), (ob 3, ob 4, some (.at 1 [1])), { tape := [] }
/-- A `HeaderParser.parsestr` that does not have the step `Parser.parsestr(_, _, _)`, as if it gave None, no or 0 -/
theorem HeaderParser_parsestr_wrong3 : Refuted (headerParsestr_only rW) (headerParsestr (skip "Parser.parsestr(_, _, _)" rW)) :=
  bad (headerParsestr_only rW), (ob 3, ob 4, some (.at 1 [1])), { tape := [] }
/-- A `BytesParser.__init__` that loses the arguments by name -/
theorem BytesParser___init___wrong1 : Refuted (bytesInit_only rW) (bytesNoKw rW) :=
  bad (bytesInit_only rW), (ob 5, tupV [], lstV []), { tape := [] }
/-- A `BytesParser.__init__` that makes a BytesParser again -/
theorem BytesParser___init___wrong2 : Refuted (bytesInit_only rW) (bytesSelf rW) :=
  bad (bytesInit_only rW), (ob 5, tupV [], lstV []), { tape := [] }
/-- A `BytesParser.__init__` that does not have the step `Parser(*_, **_)`, as if it gave None, no or 0 -/
theorem BytesParser___init___wrong3 : Refuted (bytesInit_only rW) (bytesInit (skip "Parser(*_, **_)" rW)) :=
  bad (bytesInit_only rW), (ob 5, tupV [], lstV []), { tape := [] }
/-- A `BytesParser.parse` that detaches the wrapper only after a value -/
theorem BytesParser_parse_wrong1 : Refuted (bytesParse_only rW) (bytesLeaks rW) :=
  bad (bytesParse_only rW), (ob 1, ob 3, some (ob 5)), { tape := [ok (ob 1), err "ValueError" 2] }
/-- A `BytesParser.parse` that closes the file -/
theorem BytesParser_parse_wrong2 : Refuted (bytesParse_only rW) (bytesCloses rW) :=
  bad (bytesParse_only rW), (ob 3, ob 2, none), { tape := [] }
/-- A `BytesParser.parse` that does not have the step `_.detach()`, as if it gave None, no or 0 -/
theorem BytesParser_parse_wrong3 : Refuted (bytesParse_only rW) (bytesParse (skip "_.detach()" rW)) :=
  bad (bytesParse_only rW), (ob 3, ob 2, none), { tape := [] }
/-- A `BytesParser.parsebytes` that raises for bytes that are not ascii -/
theorem BytesParser_parsebytes_wrong1 : Refuted (bytesParsebytes_only rW) (bytesStrict rW) :=
  bad (bytesParsebytes_only rW), (ob 1, ob 5, none), { tape := [] }
/-- A `BytesParser.parsebytes` that does not pass `headersonly` on -/
theorem BytesParser_parsebytes_wrong2 : Refuted (bytesParsebytes_only rW) (bytesAll rW) :=
  bad (bytesParsebytes_only rW), (ob 4, ob 3, some (ob 2)), { tape := [] }
/-- A `BytesParser.parsebytes` that does not have the step `_.parsestr(_, _)`, as if it gave None, no or 0 -/
theorem BytesParser_parsebytes_wrong3 : Refuted (bytesParsebytes_only rW) (bytesParsebytes (skip "_.parsestr(_, _)" rW)) :=
  bad (bytesParsebytes_only rW), (ob 1, ob 5, none), { tape := [] }
/-- A `BytesHeaderParser.parse` that looks at `headersonly` -/
theorem BytesHeaderParser_parse_wrong1 : Refuted (bytesHeaderParse_only rW) (bhParseGiven rW) :=
  bad (bytesHeaderParse_only rW), (ob 2, ob 4, some (ob 1)), { tape := [] }
/-- A `BytesHeaderParser.parse` that goes to the parser of texts -/
theorem BytesHeaderParser_parse_wrong2 : Refuted (bytesHeaderParse_only rW) (bhParseText rW) :=
  bad (bytesHeaderParse_only rW), (ob 2, ob 4, some (ob 1)), { tape := [] }
/-- A `BytesHeaderParser.parse` that does not have the step `BytesParser.parse(_, _, headersonly=_)`, as if it gave None, no or 0 -/
theorem BytesHeaderParser_parse_wrong3 : Refuted (bytesHeaderParse_only rW) (bytesHeaderParse (skip "BytesParser.parse(_, _, headersonly=_)" rW)) :=
  bad (bytesHeaderParse_only rW), (ob 2, ob 4, some (ob 1)), { tape := [] }
/-- A `BytesHeaderParser.parsebytes` that looks at `headersonly` -/
theorem BytesHeaderParser_parsebytes_wrong1 : Refuted (bytesHeaderParsebytes_only rW) (bhBytesGiven rW) :=
  bad (bytesHeaderParsebytes_only rW), (ob 4, ob 4, some (.at 1 [0])), { tape := [] }
/-- A `BytesHeaderParser.parsebytes` that goes to `parse` with the bytes -/
theorem BytesHeaderParser_parsebytes_wrong2 : Refuted (bytesHeaderParsebytes_only rW) (bhBytesParse rW) :=
  bad (bytesHeaderParsebytes_only rW), (ob 4, ob 4, some (.at 1 [0])), { tape := [] }
/-- A `BytesHeaderParser.parsebytes` that does not have the step `BytesParser.parsebytes(_, _, headersonly=_)`, as if it gave None, no or 0 -/
theorem BytesHeaderParser_parsebytes_wrong3 : Refuted (bytesHeaderParsebytes_only rW) (bytesHeaderParsebytes (skip "BytesParser.parsebytes(_, _, headersonly=_)" rW)) :=
  bad (bytesHeaderParsebytes_only rW), (ob 4, ob 4, some (.at 1 [0])), { tape := [] }
/-- A `message_from_string` that loses the arguments by name -/
theorem message_from_string_wrong1 : Refuted (fromString_only rW) (strNoKw rW) :=
  bad (fromString_only rW), (ob 3, tupV [], lstV []), { tape := [] }
/-- A `message_from_string` that goes to `parse` with the text -/
theorem message_from_string_wrong2 : Refuted (fromString_only rW) (strParse rW) :=
  bad (fromString_only rW), (ob 3, tupV [], lstV []), { tape := [] }
/-- A `message_from_string` that does not have the step `_.parsestr(_)`, as if it gave None, no or 0 -/
theorem message_from_string_wrong3 : Refuted (fromString_only rW) (fromString (skip "_.parsestr(_)" rW)) :=
  bad (fromString_only rW), (ob 3, tupV [], lstV []), { tape := [] }
/-- A `message_from_bytes` that loses the arguments by name -/
theorem message_from_bytes_wrong1 : Refuted (fromBytes_only rW) (bytNoKw rW) :=
  bad (fromBytes_only rW), (ob 5, tupV [], lstV []), { tape := [] }
/-- A `message_from_bytes` that takes the parser of texts -/
theorem message_from_bytes_wrong2 : Refuted (fromBytes_only rW) (bytText rW) :=
  bad (fromBytes_only rW), (ob 5, tupV [], lstV []), { tape := [] }
/-- A `message_from_bytes` that does not have the step `from email.parser import BytesParser`, as if it gave None, no or 0 -/
theorem message_from_bytes_wrong3 : Refuted (fromBytes_only rW) (fromBytes (skip "from email.parser import BytesParser" rW)) :=
  bad (fromBytes_only rW), (ob 5, tupV [], lstV []), { tape := [] }
/-- A `message_from_file` that loses the arguments by name -/
theorem message_from_file_wrong1 : Refuted (fromFile_only rW) (fileNoKw rW) :=
  bad (fromFile_only rW), (ob 5, tupV [], lstV []), { tape := [] }
/-- A `message_from_file` that takes the parser of bytes -/
theorem message_from_file_wrong2 : Refuted (fromFile_only rW) (fileBytes rW) :=
  bad (fromFile_only rW), (ob 5, tupV [], lstV []), { tape := [] }
/-- A `message_from_file` that does not have the step `Parser(*_, **_)`, as if it gave None, no or 0 -/
theorem message_from_file_wrong3 : Refuted (fromFile_only rW) (fromFile (skip "Parser(*_, **_)" rW)) :=
  bad (fromFile_only rW), (ob 5, tupV [], lstV []), { tape := [] }
/-- A `message_from_binary_file` that gives the file to the parser as its class too -/
theorem message_from_binary_file_wrong1 : Refuted (fromBinaryFile_only rW) (binMixed rW) :=
  bad (fromBinaryFile_only rW), (ob 0, tupV [], lstV []), { tape := [] }
/-- A `message_from_binary_file` that takes the parser that reads only the headers -/
theorem message_from_binary_file_wrong2 : Refuted (fromBinaryFile_only rW) (binHeaders rW) :=
  bad (fromBinaryFile_only rW), (ob 0, tupV [], lstV []), { tape := [] }
/-- A `message_from_binary_file` that does not have the step `_.parse(_)`, as if it gave None, no or 0 -/
theorem message_from_binary_file_wrong3 : Refuted (fromBinaryFile_only rW) (fromBinaryFile (skip "_.parse(_)" rW)) :=
  bad (fromBinaryFile_only rW), (ob 0, tupV [], lstV []), { tape := [] }
end PyLean.CoreLibs.EmailRest
