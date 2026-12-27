import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.Charset

/-! The functions of Lib/email/charset.py, Lib/email/_encoded_words.py by their names, for the difftest and for telling wrong functions apart -/

namespace PyLean.CoreLibs.EmailRest

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod

def charsetIn (W : World St V) (fn : String) (l : List V) : Option (M St V V) :=
  let x : Args := ⟨l⟩
  match fn with
  | "charset:add_charset" => unit (addCharset W (x.v 0, x.o 1, x.o 2, x.o 3))
  | "charset:add_alias" => unit (addAlias W (x.v 0, x.v 1))
  | "charset:add_codec" => unit (addCodec W (x.v 0, x.v 1))
  | "charset:_encode" => encodeAs W (x.v 0, x.v 1)
  | "charset:Charset.__init__" => unit (charsetInit W (x.v 0, x.o 1))
  | "charset:Charset.__repr__" => charsetRepr W (x.v 0)
  | "charset:Charset.__eq__" => charsetEq W (x.v 0, x.v 1)
  | "charset:Charset.get_body_encoding" => bodyEncoding W (x.v 0)
  | "charset:Charset.get_output_charset" => outputCharset W (x.v 0)
  | "charset:Charset.header_encode" => headerEncode W (x.v 0, x.v 1)
  | "charset:Charset.header_encode_lines" => headerEncodeLines W EmailMod.fuel (x.v 0, x.v 1, x.v 2)
  | "charset:Charset._get_encoder" => getEncoder W (x.v 0, x.v 1)
  | "charset:Charset.body_encode" => bodyEncode W (x.v 0, x.v 1)
  | "_encoded_words:decode_q" => decodeQ W (x.v 0)
  | "_encoded_words:_QByteMap.__missing__" => byteMissing W (x.v 0, x.v 1)
  | "_encoded_words:encode_q" => encodeQ W EmailMod.fuel (x.v 0)
  | "_encoded_words:len_q" => lenQ W EmailMod.fuel (x.v 0)
  | "_encoded_words:decode_b" => decodeB W (x.v 0)
  | "_encoded_words:encode_b" => encodeB W (x.v 0)
  | "_encoded_words:len_b" => lenB W (x.v 0)
  | "_encoded_words:decode" => decodeWord W (x.v 0)
  | "_encoded_words:encode" => encodeWord W (x.v 0, x.o 1, x.o 2, x.o 3)
  | _ => none
end PyLean.CoreLibs.EmailRest
