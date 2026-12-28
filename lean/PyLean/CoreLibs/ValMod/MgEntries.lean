import PyLean.Registry
import PyLean.CoreLibs.ValMod.MgFormat
import PyLean.CoreLibs.ValMod.CsWrong
import PyLean.CoreLibs.ValMod.QeVal

/-! Registry entries of the statements about actual messages, headers and charsets of the package email -/

namespace PyLean.CoreLibs.ValMod.Mg

open PyLean.Registry

def tested : String := " Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py --area message)."
def entries : List Entry := [
  { id := "values-message-type"
    pyFile := "Lib/email/message.py"
    pyFns := ["_splitparam", "Message.get_content_type", "Message.get_content_maintype", "Message.get_content_subtype", "Message.get_content_disposition"]
    statement := "For every text, _splitparam gives what stands before the first semicolon and what stands after it (None without one), each without the white space at its ends. For every list of headers of texts and every default type: get_content_type is the default type if there is no Content-Type; else the text of the first one before its semicolon, stripped and in lower case, if it has exactly one slash, and text/plain if not. get_content_maintype and get_content_subtype are what stands before and after the first slash of that type (an IndexError for the subtype if a default type without a slash is given). get_content_disposition is None without Content-Disposition, else its first part in lower case."
    source := "Lib/email/message.py:29-37, 608-630, 632-639, 641-648, 973-983"
    status := .proven, prop := ``TypeValues, thm := some ``typeValues_proven
    notes := "The pieces are given by relations (Cut: before and after the first sign, which the first does not have; Trim: the longest text without white space at its ends), which the statement says have exactly one answer. Limits: the headers are pairs of texts without surrogates and the policy is compat32, so that a header is given back as it was set; the default type is any text. Three to five wrong functions for each are refuted. Lean: ValMod/MgType.lean." ++ tested },
  { id := "values-message-formatparam"
    pyFile := "Lib/email/message.py"
    pyFns := ["_formatparam"]
    statement := "For every name, value and quote: for None, no value or the empty text the result is the name alone. A text of ASCII stands after =; in quotation marks, with a backslash before each quotation mark and backslash and nowhere else, if quote is true or left out or the text has one of the signs of tspecials; as it is if not. Any other text stands after *=utf-8'' with every byte of its UTF-8 that is not one of the 66 unreserved characters as % and two hexadecimal digits in capitals. A tuple of a charset, a language and a text stands after *= as charset'language' and the bytes in that charset written the same way. A text that does not fit the charset raises UnicodeEncodeError with the codec, the text and the first run of characters that do not fit."
    source := "Lib/email/message.py:39-71"
    status := .proven, prop := ``FormatLaw, thm := some ``formatLaw_proven
    notes := "The quoted text and the percent text are given by relations. Limits: the charset of a tuple is one of the names of ASCII, UTF-8 and Latin-1 in encOf (or empty, which is ASCII); quote is True or False. utils.quote is the body of the project, and urllib.parse.quote that of TextLibs. Six wrong functions are refuted. Lean: ValMod/MgFormat.lean." ++ tested },
  { id := "values-charset"
    pyFile := "Lib/email/charset.py"
    pyFns := ["_encode", "Charset.__init__", "Charset._get_encoder", "Charset.header_encode", "Charset.body_encode"]
    statement := "_encode(t, codec): the bytes of which the codec gives t back, and for unknown-8bit the bytes of which t is the text with U+DC80 to U+DCFF for 0x80 to 0xFF; UnicodeEncodeError if there are none. Charset(name), for a text or bytes of ASCII: input_charset is the alias of the name in lower case, else that of the codec that Python has for it, else the name; the encodings are quoted-printable for the ten Latin charsets, windows-1252 and viscii, base64 for big5, gb2312 and koi8-r, base64 for headers and none for bodies for the Japanese ones, whose output is iso-2022-jp, none for us-ascii, and for all others the shorter one for headers and base64 for bodies; a codec is None for us-ascii. A name that is not ASCII raises CharsetError with the name. _get_encoder: the module of the encoding, None without one; for SHORTEST base64mime exactly if 4 * ceil(n / 3) is less than the length of the q encoding, which has one character for each letter, digit, blank and !*+-/ and three for every other byte. header_encode: the text without an encoding or if it is empty; else =?codec?q or b?x?=, where x has only the characters that RFC 2047 allows in a phrase and decodes to the bytes of the text, with the shorter of the two lengths for SHORTEST. body_encode: an empty body as it is; with base64 or quoted-printable a text whose lines have at most 76 characters and which decode of base64mime, or of quoprimime with line feeds for the line ends, takes back to the bytes; without an encoding bytes as they are and a text of ASCII as it is, while another text raises UnicodeDecodeError, or UnicodeEncodeError if it is not in the charset."
    source := "Lib/email/charset.py:188-192, 239-281, 398-411, 318-335, 413-442, 36-63, 65-126, 130-134"
    status := .proven, prop := ``Csv.CharsetValues, thm := some ``Csv.charsetValues_proven
    notes := "Assumed: ALIASES, CHARSETS and CODEC_MAP are as the module leaves them at import. codecs.lookup is any function from names to names or a LookupError. For the texts the codecs are ASCII, UTF-8, Latin-1 and unknown-8bit; other codecs are not modelled. The encoders of base64mime and quoprimime are those of TextLibs, whose laws are emailb64-lines-law, emailquo-body-law and emailquo-header-law; the decoders in the statement are those of the same modules. For a body the statement speaks of a charset with body encoding 1, 2 or None, as the tables have them. The arguments of UnicodeDecodeError are in the model and the test, not in the statement. Three to five wrong functions for each are refuted. Lean: ValMod/CsVal.lean, ValMod/CsWrong.lean." ++ tested },
  { id := "values-header-text"
    pyFile := "Lib/email/header.py"
    pyFns := ["Header._normalize", "Header.__str__", "Header.__eq__", "_ValueFormatter._ascii_split"]
    statement := "For every list of chunks (a text and a charset): after _normalize the chunks are one for each run of neighbours with equal charsets, in order, with the texts of the run joined by a blank and its first charset; every list has such runs. str(header) is the texts of these runs in order, with a blank between two that follow each other exactly if one is us-ascii, the other is not, and the text of the one that is us-ascii has no white space, parenthesis or backslash at the end that they share; in a chunk of unknown-8bit U+FFFD stands for each byte that is not ASCII, and a character that stands for no byte makes it a UnicodeEncodeError. header == t is whether t is that text. _ascii_split(fws, t) calls _append_chunk for pairs that put together are fws + t: the first of a pair has only blanks and tabs, the second has none of them, only the first pair can be without white space and only the last one without text."
    source := "Lib/email/header.py:398-414, 232-260, 264-268, 490-510; Lib/email/charset.py:283-287"
    status := .proven, prop := ``Hd.HeaderValues, thm := some ``Hd.headerValues_proven
    notes := "The runs, the text and the pairs are given by relations; that there is only one such text and one such list of pairs is part of the statement. Assumed: a charset is equal to another, or to a text, if the names are equal in lower case (its __eq__ and __str__); no charset of a chunk has the name none, which append refuses as Python has no codec of that name; the other operand of == is a text. For _ascii_split the statement is about the calls, and what _append_chunk does with them is in the entry email-header; the argument splitchars is not used by the body. re.split with ([ \\t]+) is a direct function, compared with re by the test. Three or four wrong functions for each are refuted. Lean: ValMod/HdVal.lean, with the rule for loops in ValMod/Gw.lean." ++ tested },
  { id := "values-encoders-qencode"
    pyFile := "Lib/email/encoders.py"
    pyFns := ["_qencode"]
    statement := "For all bytes the result has no blank and no tab, and binascii.a2b_qp (which is also quopri.decodestring) gives the bytes back from it, if they have no \\r\\n."
    source := "Lib/email/encoders.py:19-22; Lib/quopri.py:101-103"
    status := .proven, prop := ``Qe.QencodeLaw, thm := some ``Qe.qencodeLaw_proven
    notes := "quopri.encodestring is the body of binascii.b2a_qp in TextLibs/BinasciiRest.lean. For bytes with \\r\\n the encoder writes every line end in the form of the first one, so that a mixture does not come back (refuted in TextLibs, QpRoundTrip); there the statement says only that no blank and no tab is left. Four wrong functions are refuted. Lean: ValMod/QeVal.lean." ++ tested } ]
end PyLean.CoreLibs.ValMod.Mg
