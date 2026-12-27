import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.Small

/-! The functions of Lib/email/encoders.py, Lib/email/errors.py, Lib/email/iterators.py, Lib/email/parser.py, Lib/email/__init__.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def smallIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "encoders:_qencode" => qencode W (x.v 0)
  | "encoders:encode_base64" => unit (encodeBase64 W (x.v 0))
  | "encoders:encode_quopri" => unit (encodeQuopri W (x.v 0))
  | "encoders:encode_7or8bit" => unit (encode7or8 W (x.v 0))
  | "encoders:encode_noop" => unit (encodeNoop W (x.v 0))
  | "errors:MessageDefect.__init__" => unit (defectInit W (x.v 0, x.o 1))
  | "errors:HeaderDefect.__init__" => unit (headerDefectInit W (x.v 0, x.v 1, x.v 2))
  | "errors:NonPrintableDefect.__init__" => unit (nonPrintableInit W (x.v 0, x.v 1))
  | "errors:NonPrintableDefect.__str__" => nonPrintableStr W (x.v 0)
  | "iterators:walk" => unit (walkGen W fuel (x.v 0))
  | "iterators:body_line_iterator" => unit (bodyLines W fuel (x.v 0, x.o 1))
  | "iterators:typed_subpart_iterator" => unit (typedParts W fuel (x.v 0, x.o 1, x.o 2))
  | "iterators:_structure" => unit (structure_ W fuel (x.v 0, x.o 1, x.o 2, x.o 3))
  | "parser:Parser.__init__" => unit (parserInit W (x.v 0, x.o 1, x.o 2))
  | "parser:Parser.parse" => parserParse W fuel (x.v 0, x.v 1, x.o 2)
  | "parser:Parser.parsestr" => parserParsestr W (x.v 0, x.v 1, x.o 2)
  | "parser:HeaderParser.parse" => headerParse W (x.v 0, x.v 1, x.o 2)
  | "parser:HeaderParser.parsestr" => headerParsestr W (x.v 0, x.v 1, x.o 2)
  | "parser:BytesParser.__init__" => unit (bytesInit W (x.v 0, x.v 1, x.v 2))
  | "parser:BytesParser.parse" => bytesParse W (x.v 0, x.v 1, x.o 2)
  | "parser:BytesParser.parsebytes" => bytesParsebytes W (x.v 0, x.v 1, x.o 2)
  | "parser:BytesHeaderParser.parse" => bytesHeaderParse W (x.v 0, x.v 1, x.o 2)
  | "parser:BytesHeaderParser.parsebytes" => bytesHeaderParsebytes W (x.v 0, x.v 1, x.o 2)
  | "init:message_from_string" => fromString W (x.v 0, x.v 1, x.v 2)
  | "init:message_from_bytes" => fromBytes W (x.v 0, x.v 1, x.v 2)
  | "init:message_from_file" => fromFile W (x.v 0, x.v 1, x.v 2)
  | "init:message_from_binary_file" => fromBinaryFile W (x.v 0, x.v 1, x.v 2)
  | _ => none
end PyLean.CoreLibs.EmailRest
