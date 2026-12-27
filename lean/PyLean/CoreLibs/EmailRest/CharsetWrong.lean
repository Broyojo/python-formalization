import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.EmailRest.RTape
import PyLean.CoreLibs.EmailRest.CharsetWrongDefs
import PyLean.CoreLibs.EmailRest.CharsetSpec

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

namespace PyLean.CoreLibs.EmailRest
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.TextLibs.Op (none_)

/-- A `add_charset` that refuses SHORTEST for the header too -/
theorem add_charset_wrong1 : Refuted (addCharset_only rW) (addBoth rW) :=
  bad (addCharset_only rW), (ob 5, some (.int 3), some (.int 1), some (none_)), { tape := [] }
/-- A `add_charset` that changes the table before it checks -/
theorem add_charset_wrong2 : Refuted (addCharset_only rW) (addLate rW) :=
  bad (addCharset_only rW), (ob 3, some (.int 3), some (none_), some (ob 1)), { tape := [] }
/-- A `add_charset` that does not have the step `_ == _`, as if it gave None, no or 0 -/
theorem add_charset_wrong3 : Refuted (addCharset_only rW) (addCharset (skip "_ == _" rW)) :=
  bad (addCharset_only rW), (ob 3, some (.int 3), some (none_), some (ob 1)), { tape := [] }
/-- A `add_alias` that maps the canonical name to the alias -/
theorem add_alias_wrong1 : Refuted (addAlias_only rW) (aliasTurned rW) :=
  bad (addAlias_only rW), (ob 2, ob 5), { tape := [] }
/-- A `add_alias` that leaves an alias that is there already -/
theorem add_alias_wrong2 : Refuted (addAlias_only rW) (aliasOnce rW) :=
  bad (addAlias_only rW), (ob 2, ob 5), { tape := [] }
/-- A `add_alias` that does not have the step `_[_] = _`, as if it gave None, no or 0 -/
theorem add_alias_wrong3 : Refuted (addAlias_only rW) (addAlias (skip "_[_] = _" rW)) :=
  bad (addAlias_only rW), (ob 2, ob 5), { tape := [] }
/-- A `add_codec` that maps the codec to the charset -/
theorem add_codec_wrong1 : Refuted (addCodec_only rW) (codecTurned rW) :=
  bad (addCodec_only rW), (ob 0, ob 1), { tape := [] }
/-- A `add_codec` that puts the codec into the table of the aliases -/
theorem add_codec_wrong2 : Refuted (addCodec_only rW) (codecAlias rW) :=
  bad (addCodec_only rW), (ob 0, ob 1), { tape := [] }
/-- A `add_codec` that does not have the step `_[_] = _`, as if it gave None, no or 0 -/
theorem add_codec_wrong3 : Refuted (addCodec_only rW) (addCodec (skip "_[_] = _" rW)) :=
  bad (addCodec_only rW), (ob 0, ob 1), { tape := [] }
/-- A `_encode` that encodes by ascii strictly for an unknown charset -/
theorem _encode_wrong1 : Refuted (encodeAs_only rW) (encodeStrict rW) :=
  bad (encodeAs_only rW), (ob 5, tx "unknown-8bit"), { tape := [] }
/-- A `_encode` that takes utf-8 for an unknown charset -/
theorem _encode_wrong2 : Refuted (encodeAs_only rW) (encodeUtf rW) :=
  bad (encodeAs_only rW), (ob 5, tx "unknown-8bit"), { tape := [] }
/-- A `_encode` that does not have the step `_.encode(_)`, as if it gave None, no or 0 -/
theorem _encode_wrong3 : Refuted (encodeAs_only rW) (encodeAs (skip "_.encode(_)" rW)) :=
  bad (encodeAs_only rW), (ob 3, ob 3), { tape := [] }
/-- A `Charset.__init__` that does not look for aliases of the name that is given -/
theorem Charset___init___wrong1 : Refuted (charsetInit_only rW) (initNoAlias rW) :=
  bad (charsetInit_only rW), (ob 1, none), { tape := [] }
/-- A `Charset.__init__` that lets the LookupError of a charset that Python does not know go on -/
theorem Charset___init___wrong2 : Refuted (charsetInit_only rW) (initCodecFirst rW) :=
  bad (charsetInit_only rW), (ob 4, some (ob 3)), { tape := [yes, ok (ob 1), ok (ob 2), no, err "LookupError" 0] }
/-- A `Charset.__init__` that takes us-ascii as the output charset where the table has none -/
theorem Charset___init___wrong3 : Refuted (charsetInit_only rW) (initConv rW) :=
  bad (charsetInit_only rW), (ob 5, none), { tape := [yes, ok (ob 0), ok (ob 0), yes, ok (ob 3), ok (ob 1), ok (ob 2), ok (ob 5), ok (tupV [ob 3, ob 4, ob 4])] }
/-- A `Charset.__init__` that does not have the step `_.lower()`, as if it gave None, no or 0 -/
theorem Charset___init___wrong4 : Refuted (charsetInit_only rW) (charsetInit (skip "_.lower()" rW)) :=
  bad (charsetInit_only rW), (ob 1, none), { tape := [] }
/-- A `Charset.__repr__` that gives the output charset -/
theorem Charset___repr___wrong1 : Refuted (charsetRepr_only rW) (reprOut rW) :=
  bad (charsetRepr_only rW), (ob 0), { tape := [] }
/-- A `Charset.__repr__` that does not make the name lower-case -/
theorem Charset___repr___wrong2 : Refuted (charsetRepr_only rW) (reprCase rW) :=
  bad (charsetRepr_only rW), (ob 0), { tape := [] }
/-- A `Charset.__repr__` that does not have the step `_.lower()`, as if it gave None, no or 0 -/
theorem Charset___repr___wrong3 : Refuted (charsetRepr_only rW) (charsetRepr (skip "_.lower()" rW)) :=
  bad (charsetRepr_only rW), (ob 0), { tape := [] }
/-- A `Charset.__eq__` that compares with the other as it is written -/
theorem Charset___eq___wrong1 : Refuted (charsetEq_only rW) (eqCase rW) :=
  bad (charsetEq_only rW), (ob 0, .int 1), { tape := [] }
/-- A `Charset.__eq__` that compares the attributes `input_charset`, so nothing is equal to a str -/
theorem Charset___eq___wrong2 : Refuted (charsetEq_only rW) (eqInput rW) :=
  bad (charsetEq_only rW), (ob 0, .int 1), { tape := [] }
/-- A `Charset.__eq__` that does not have the step `_.lower()`, as if it gave None, no or 0 -/
theorem Charset___eq___wrong3 : Refuted (charsetEq_only rW) (charsetEq (skip "_.lower()" rW)) :=
  bad (charsetEq_only rW), (ob 0, .int 1), { tape := [] }
/-- A `Charset.get_body_encoding` that gives `base64` for SHORTEST too -/
theorem Charset_get_body_encoding_wrong1 : Refuted (bodyEncoding_only rW) (bodyShort rW) :=
  bad (bodyEncoding_only rW), (ob 1), { tape := [] }
/-- A `Charset.get_body_encoding` that gives the text `7bit` where there is no encoding -/
theorem Charset_get_body_encoding_wrong2 : Refuted (bodyEncoding_only rW) (bodyNone rW) :=
  bad (bodyEncoding_only rW), (ob 3), { tape := [ok (.int 2)] }
/-- A `Charset.get_body_encoding` that takes the opposite of `_ != _` -/
theorem Charset_get_body_encoding_wrong3 : Refuted (bodyEncoding_only rW) (bodyEncoding (deny "_ != _" rW)) :=
  bad (bodyEncoding_only rW), (ob 1), { tape := [] }
/-- A `Charset.get_output_charset` that gives the output charset also if it is None -/
theorem Charset_get_output_charset_wrong1 : Refuted (outputCharset_only rW) (outNone rW) :=
  bad (outputCharset_only rW), (ob 1), { tape := [] }
/-- A `Charset.get_output_charset` that prefers the input charset -/
theorem Charset_get_output_charset_wrong2 : Refuted (outputCharset_only rW) (outInput rW) :=
  bad (outputCharset_only rW), (ob 1), { tape := [] }
/-- A `Charset.get_output_charset` that takes the object itself for its `input_charset` -/
theorem Charset_get_output_charset_wrong3 : Refuted (outputCharset_only rW) (outputCharset (skip1 "input_charset" rW)) :=
  bad (outputCharset_only rW), (ob 1), { tape := [] }
/-- A `Charset.header_encode` that takes utf-8 where there is no output codec -/
theorem Charset_header_encode_wrong1 : Refuted (headerEncode_only rW) (headUtf rW) :=
  bad (headerEncode_only rW), (ob 4, ob 5), { tape := [] }
/-- A `Charset.header_encode` that gives the bytes, not the text, where no encoding is needed -/
theorem Charset_header_encode_wrong2 : Refuted (headerEncode_only rW) (headCharset rW) :=
  bad (headerEncode_only rW), (ob 4, ob 5), { tape := [] }
/-- A `Charset.header_encode` that does not have the step `_.header_encode(_, _)`, as if it gave None, no or 0 -/
theorem Charset_header_encode_wrong3 : Refuted (headerEncode_only rW) (headerEncode (skip "_.header_encode(_, _)" rW)) :=
  bad (headerEncode_only rW), (ob 4, ob 5), { tape := [ok (ob 3), yes, ok (ob 0), ok (ob 1)] }
/-- A `Charset.header_encode_lines` that leaves out the None that says that nothing fits on the first line -/
theorem Charset_header_encode_lines_wrong1 : Refuted (headerEncodeLines_only rW EmailMod.fuel) (linesNoNone rW EmailMod.fuel) :=
  bad (headerEncodeLines_only rW EmailMod.fuel), (ob 4, ob 4, ob 2), { tape := [ok (ob 5), no, ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 4), ok (ob 0), is 5, ok (ob 5), ok (ob 5), ok (ob 2), item (ob 1), ok (ob 1), ok (ob 0), ok (ob 0), yes] }
/-- A `Charset.header_encode_lines` that forgets that an encoded word needs 7 more characters -/
theorem Charset_header_encode_lines_wrong2 : Refuted (headerEncodeLines_only rW EmailMod.fuel) (linesRoom rW EmailMod.fuel) :=
  bad (headerEncodeLines_only rW EmailMod.fuel), (ob 4, ob 0, ob 3), { tape := [ok (ob 0), yes, ok (ob 2), ok (ob 3)] }
/-- A `Charset.header_encode_lines` that begins each line after the first empty, so that the character that did not fit is lost -/
theorem Charset_header_encode_lines_wrong3 : Refuted (headerEncodeLines_only rW EmailMod.fuel) (linesDrop rW EmailMod.fuel) :=
  bad (headerEncodeLines_only rW EmailMod.fuel), (ob 4, ob 4, ob 2), { tape := [ok (ob 5), no, ok (ob 0), ok (ob 0), ok (ob 0), ok (ob 4), ok (ob 0), is 5, ok (ob 5), ok (ob 5), ok (ob 2), item (ob 1), ok (ob 1), ok (ob 0), ok (ob 0), yes] }
/-- A `Charset.header_encode_lines` that does not have the step `_.join(_)`, as if it gave None, no or 0 -/
theorem Charset_header_encode_lines_wrong4 : Refuted (headerEncodeLines_only rW EmailMod.fuel) (headerEncodeLines (skip "_.join(_)" rW) EmailMod.fuel) :=
  bad (headerEncodeLines_only rW EmailMod.fuel), (ob 4, ob 0, ob 3), { tape := [ok (ob 0), yes, ok (ob 2), ok (ob 3)] }
/-- A `Charset._get_encoder` that takes base64 where both are of the same length -/
theorem Charset__get_encoder_wrong1 : Refuted (getEncoder_only rW) (encTie rW) :=
  bad (getEncoder_only rW), (ob 2, ob 5), { tape := [ok (.int 1), ok (.int 3), ok (.int 3)] }
/-- A `Charset._get_encoder` that takes quoted-printable where there is no encoding -/
theorem Charset__get_encoder_wrong2 : Refuted (getEncoder_only rW) (encPlain rW) :=
  bad (getEncoder_only rW), (ob 2, ob 0), { tape := [] }
/-- A `Charset._get_encoder` that does not have the step `email.quoprimime.header_length(_)`, as if it gave None, no or 0 -/
theorem Charset__get_encoder_wrong3 : Refuted (getEncoder_only rW) (getEncoder (skip "email.quoprimime.header_length(_)" rW)) :=
  bad (getEncoder_only rW), (ob 2, ob 5), { tape := [ok (.int 1), ok (.int 3), ok (.int 3)] }
/-- A `Charset.body_encode` that encodes an empty text too -/
theorem Charset_body_encode_wrong1 : Refuted (bodyEncode_only rW) (bodyEmpty rW) :=
  bad (bodyEncode_only rW), (ob 0, tx ""), { tape := [] }
/-- A `Charset.body_encode` that gives the text itself to quoprimime, so that a character above 255 is not one of its bytes -/
theorem Charset_body_encode_wrong2 : Refuted (bodyEncode_only rW) (bodyLatin rW) :=
  bad (bodyEncode_only rW), (ob 1, tx "a"), { tape := [ok (.int 3), ok (.int 1)] }
/-- A `Charset.body_encode` that takes the opposite of `isinstance(_, str)` -/
theorem Charset_body_encode_wrong3 : Refuted (bodyEncode_only rW) (bodyEncode (deny "isinstance(_, str)" rW)) :=
  bad (bodyEncode_only rW), (ob 4, tx "a"), { tape := [] }
/-- A `decode_q` that leaves each `_` as it is -/
theorem decode_q_wrong1 : Refuted (decodeQ_only rW) (dqBlank rW) :=
  bad (decodeQ_only rW), (ob 1), { tape := [] }
/-- A `decode_q` that makes blanks after the hex digits are decoded, so that `=5F` is a blank too -/
theorem decode_q_wrong2 : Refuted (decodeQ_only rW) (dqLate rW) :=
  bad (decodeQ_only rW), (ob 1), { tape := [] }
/-- A `decode_q` that does not have the step `_q_byte_subber(_)`, as if it gave None, no or 0 -/
theorem decode_q_wrong3 : Refuted (decodeQ_only rW) (decodeQ (skip "_q_byte_subber(_)" rW)) :=
  bad (decodeQ_only rW), (ob 1), { tape := [] }
/-- A `_QByteMap.__missing__` that gives the value and does not keep it -/
theorem _QByteMap___missing___wrong1 : Refuted (byteMissing_only rW) (missForgets rW) :=
  bad (byteMissing_only rW), (ob 3, .int 255), { tape := [] }
/-- A `_QByteMap.__missing__` that writes lower-case digits -/
theorem _QByteMap___missing___wrong2 : Refuted (byteMissing_only rW) (missLower rW) :=
  bad (byteMissing_only rW), (ob 3, .int 255), { tape := [] }
/-- A `_QByteMap.__missing__` that takes the object itself for its `safe` -/
theorem _QByteMap___missing___wrong3 : Refuted (byteMissing_only rW) (byteMissing (skip1 "safe" rW)) :=
  bad (byteMissing_only rW), (ob 3, .int 255), { tape := [] }
/-- A `encode_q` that puts blanks between the bytes -/
theorem encode_q_wrong1 : Refuted (encodeQ_only rW EmailMod.fuel) (eqBytes rW EmailMod.fuel) :=
  bad (encodeQ_only rW EmailMod.fuel), (ob 5), { tape := [] }
/-- A `encode_q` that gives the bytes in the turned order -/
theorem encode_q_wrong2 : Refuted (encodeQ_only rW EmailMod.fuel) (eqRaw rW EmailMod.fuel) :=
  bad (encodeQ_only rW EmailMod.fuel), (ob 0), { tape := [ok (ob 2), item (ob 2), ok (ob 4), item (ob 5)] }
/-- A `encode_q` that does not have the step `_.join(_)`, as if it gave None, no or 0 -/
theorem encode_q_wrong3 : Refuted (encodeQ_only rW EmailMod.fuel) (encodeQ (skip "_.join(_)" rW) EmailMod.fuel) :=
  bad (encodeQ_only rW EmailMod.fuel), (ob 5), { tape := [] }
/-- A `len_q` that counts the bytes -/
theorem len_q_wrong1 : Refuted (lenQ_only rW EmailMod.fuel) (lqCount rW EmailMod.fuel) :=
  bad (lenQ_only rW EmailMod.fuel), (ob 4), { tape := [ok (ob 1), item (ob 3)] }
/-- A `len_q` that takes 3 for every byte that is not one character long -/
theorem len_q_wrong2 : Refuted (lenQ_only rW EmailMod.fuel) (lqThree rW EmailMod.fuel) :=
  bad (lenQ_only rW EmailMod.fuel), (ob 4), { tape := [ok (ob 1), item (ob 3)] }
/-- A `len_q` that does not have the step `_[_]`, as if it gave None, no or 0 -/
theorem len_q_wrong3 : Refuted (lenQ_only rW EmailMod.fuel) (lenQ (skip "_[_]" rW) EmailMod.fuel) :=
  bad (lenQ_only rW EmailMod.fuel), (ob 4), { tape := [ok (ob 1), item (ob 3)] }
/-- A `decode_b` that does not report the padding that it adds -/
theorem decode_b_wrong1 : Refuted (decodeB_only rW) (dbSilent rW) :=
  bad (decodeB_only rW), (ob 2), { tape := [is 7] }
/-- A `decode_b` that is lax from the beginning, so that other characters are dropped without a defect -/
theorem decode_b_wrong2 : Refuted (decodeB_only rW) (dbStrict rW) :=
  bad (decodeB_only rW), (ob 5), { tape := [] }
/-- A `decode_b` that gives up after the second attempt -/
theorem decode_b_wrong3 : Refuted (decodeB_only rW) (dbOnce rW) :=
  bad (decodeB_only rW), (ob 3), { tape := [is 4, err "binascii.Error" 0, err "binascii.Error" 2] }
/-- A `decode_b` that does not have the step `_[:_]`, as if it gave None, no or 0 -/
theorem decode_b_wrong4 : Refuted (decodeB_only rW) (decodeB (skip "_[:_]" rW)) :=
  bad (decodeB_only rW), (ob 2), { tape := [is 7] }
/-- A `encode_b` that uses `encodebytes`, which breaks lines -/
theorem encode_b_wrong1 : Refuted (encodeB_only rW) (ebMime rW) :=
  bad (encodeB_only rW), (ob 1), { tape := [] }
/-- A `encode_b` that gives bytes -/
theorem encode_b_wrong2 : Refuted (encodeB_only rW) (ebBytes rW) :=
  bad (encodeB_only rW), (ob 1), { tape := [] }
/-- A `encode_b` that does not have the step `base64.b64encode(_)`, as if it gave None, no or 0 -/
theorem encode_b_wrong3 : Refuted (encodeB_only rW) (encodeB (skip "base64.b64encode(_)" rW)) :=
  bad (encodeB_only rW), (ob 1), { tape := [] }
/-- A `len_b` that forgets the last group if it is not full -/
theorem len_b_wrong1 : Refuted (lenB_only rW) (lbDown rW) :=
  bad (lenB_only rW), (ob 2), { tape := [is 8] }
/-- A `len_b` that counts the last group without its padding -/
theorem len_b_wrong2 : Refuted (lenB_only rW) (lbThree rW) :=
  bad (lenB_only rW), (ob 2), { tape := [is 8] }
/-- A `len_b` that does not have the step `len(_)`, as if it gave None, no or 0 -/
theorem len_b_wrong3 : Refuted (lenB_only rW) (lenB (skip "len(_)" rW)) :=
  bad (lenB_only rW), (ob 4), { tape := [] }
/-- A `decode` that does not know of the language, so that it stays a part of the charset -/
theorem decode_wrong1 : Refuted (decodeWord_only rW) (dwLang rW) :=
  bad (decodeWord_only rW), (ob 5), { tape := [ok (tupV [ob 1, ob 3, ob 0, ob 5, ob 2])] }
/-- A `decode` that puts U+FFFD in the place of bytes that cannot be decoded, so that they are lost -/
theorem decode_wrong2 : Refuted (decodeWord_only rW) (dwReplace rW) :=
  bad (decodeWord_only rW), (ob 1), { tape := [ok (tupV [ob 2, ob 1, ob 3, ob 5, ob 2]), ok (tupV [ob 2, tx "*", ob 3]), ok (tx "unknown-8bit"), ok (ob 1), ok (ob 2), ok (tupV [ob 5, ob 2]), err "UnicodeDecodeError" 0] }
/-- A `decode` that adds no defect for a charset that Python does not know -/
theorem decode_wrong3 : Refuted (decodeWord_only rW) (dwSilent rW) :=
  bad (decodeWord_only rW), (ob 5), { tape := [ok (tupV [ob 0, ob 5, ob 5, ob 3, ob 3]), ok (tupV [tx "x-y", tx "", tx ""]), ok (tx "unknown-8bit"), ok (ob 0), ok (ob 0), ok (tupV [ob 3, ob 2]), err "UnicodeEncodeError" 2] }
/-- A `decode` that does not have the step `_ != _`, as if it gave None, no or 0 -/
theorem decode_wrong4 : Refuted (decodeWord_only rW) (decodeWord (skip "_ != _" rW)) :=
  bad (decodeWord_only rW), (ob 5), { tape := [ok (tupV [ob 0, ob 5, ob 5, ob 3, ob 3]), ok (tupV [tx "x-y", tx "", tx ""]), ok (tx "unknown-8bit"), ok (ob 0), ok (ob 0), ok (tupV [ob 3, ob 2]), err "UnicodeEncodeError" 2] }
/-- A `encode` that takes the shorter encoding, without the 5 characters in favour of q -/
theorem encode_wrong1 : Refuted (encodeWord_only rW) (ewShortest rW) :=
  bad (encodeWord_only rW), (ob 2, none, none, none), { tape := [] }
/-- A `encode` that puts the `*` there without a language too -/
theorem encode_wrong2 : Refuted (encodeWord_only rW) (ewStar rW) :=
  bad (encodeWord_only rW), (ob 2, none, none, none), { tape := [] }
/-- A `encode` that encodes strictly for unknown-8bit -/
theorem encode_wrong3 : Refuted (encodeWord_only rW) (ewStrict rW) :=
  bad (encodeWord_only rW), (ob 4, some (ob 0), some (none_), some (ob 5)), { tape := [] }
/-- A `encode` that takes the opposite of each truth of an object -/
theorem encode_wrong4 : Refuted (encodeWord_only rW) (encodeWord (denyAll rW)) :=
  bad (encodeWord_only rW), (ob 2, none, none, none), { tape := [] }
end PyLean.CoreLibs.EmailRest
