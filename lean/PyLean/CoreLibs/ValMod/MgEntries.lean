import PyLean.Registry
import PyLean.CoreLibs.ValMod.MgFormat
import PyLean.CoreLibs.ValMod.CsWrong
import PyLean.CoreLibs.ValMod.QeVal
import PyLean.CoreLibs.ValMod.GnMulti
import PyLean.CoreLibs.ValMod.PmWrong
import PyLean.CoreLibs.ValMod.CgVal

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
    notes := "quopri.encodestring is the body of binascii.b2a_qp in TextLibs/BinasciiRest.lean. For bytes with \\r\\n the encoder writes every line end in the form of the first one, so that a mixture does not come back (refuted in TextLibs, QpRoundTrip); there the statement says only that no blank and no tab is left. Four wrong functions are refuted. Lean: ValMod/QeVal.lean." ++ tested },
  { id := "values-generator-text"
    pyFile := "Lib/email/generator.py"
    pyFns := ["Generator._dispatch", "Generator._write_headers", "BytesGenerator._write_headers", "Generator._write_lines", "Generator._handle_text", "BytesGenerator._handle_text"]
    statement := "_dispatch calls the method whose name is _handle_ with the main type and the subtype, joined by _ and with _ for each -, if the class has it, else the one of the main type, else _writeBody. _write_headers writes the folded headers in order and an empty line; before the first header whose folding fails, or that is refused, it stops and raises. With verify_generated_headers a header is refused if it does not end with linesep, or if before that a line end (\\r\\n, \\r or \\n) is followed by a sign that is no blank and no tab; the exception has the text of the source. _write_lines writes the text with the line end of the generator for each \\r\\n, \\r and \\n; a BytesGenerator writes ASCII and escaped bytes, and at the first line with another character raises UnicodeEncodeError for that line, after all before it is written. _handle_text writes nothing for None, raises for a payload that is no text, and else writes the payload in this way, with > before each line that begins with `From ` if mangle_from_ is true. If the payload has surrogates: a BytesGenerator whose cte_type is not 7bit writes the bytes, and keeps the text with the > as the payload of the message; else, without a charset, U+FFFD is written for each byte that is not ASCII, and with one, the payload that a copy of the message has after set_payload(payload, charset), whose two headers are kept in _munge_cte."
    source := "Lib/email/generator.py:151-160, 206-220, 226-239, 245-264, 420-421, 429-444, 446-456; Lib/email/message.py:302-312"
    status := .proven, prop := ``Gn.GeneratorValues, thm := some ``Gn.generatorValues_proven
    notes := "What is written is given by relations (Wrote, Lines, Quoted, Ends); GnWrong.lean proves that they fix the output. Assumed: linesep is ASCII; the generator has the five _handle_ methods of the source, not those of a subclass. The folded text of a header is a function of its name and value (policy.fold), and what the copy has after set_payload is a function of payload and charset; the statement is for all such functions, exceptions included. A payload that is no text is a list or bytes. The two generators raise different exceptions for it: TypeError of the source, and in a BytesGenerator AttributeError, as _has_surrogates calls its encode. `^From ` with MULTILINE and the two searches are direct functions, compared with re by the test. Four wrong functions for headers and text, three for _dispatch are refuted. Lean: ValMod/GnVal.lean, GnText.lean, GnWrong.lean." ++ tested },
  { id := "values-generator-parts"
    pyFile := "Lib/email/generator.py"
    pyFns := ["Generator._handle_multipart", "Generator._handle_message_delivery_status"]
    statement := "_handle_multipart, for a payload that is None (no part), a list, or one part: if a part cannot be written, its exception is raised and nothing is written. Else the output is the preamble with a line end after it, if there is one; `--b` and a line end; the texts of the parts with a line end, `--b` and a line end between two; a line end, `--b--` and a line end; and the epilogue. b is the boundary of the message, or, if that is absent or empty, the one that _make_boundary gives for the texts joined by line ends, which is then set in the message. The preamble and the epilogue have the line ends of the generator, and > before `From ` if mangle_from_ is true. A text in the place of the parts is written as get_payload gives it, and nothing else is. _handle_message_delivery_status writes the texts of the parts, each without the line end at its end if it has one, with a line end between two."
    source := "Lib/email/generator.py:269-325, 338-357"
    status := .proven, prop := ``Gn.PartValues, thm := some ``Gn.partValues_proven
    notes := "What a clone of the generator writes for a part is a function of the part, and the new boundary a function of the text; the statement is for all such functions. Assumed: linesep is ASCII, and for _handle_message_delivery_status it is \\n, \\r or \\r\\n; for a BytesGenerator the preamble, the epilogue and the boundary have only ASCII characters and escaped bytes (the test has others too); a text in the place of the parts is in a message without a charset. Four and three wrong functions are refuted. Lean: ValMod/GnMulti.lean." ++ tested },
  { id := "values-generator-bytes-back"
    pyFile := "Lib/email/generator.py"
    pyFns := ["Generator._handle_multipart"]
    statement := "A BytesGenerator writes a text in the place of the parts of a multipart as the bytes that it stands for."
    source := "Lib/email/generator.py:274-279, 420-421; Doc/library/email.generator.rst:24-27"
    status := .refuted, prop := ``Gn.BytesBack, thm := some ``Gn.bytesBack_refuted, bug := some "corelibs-email-bytes-multipart-text"
    notes := "The parser makes such a payload of a multipart without its start boundary. get_payload has put U+FFFD for each byte that is not ASCII, and that cannot be encoded: UnicodeEncodeError. Known upstream (gh-136686)." },
  { id := "values-message-params"
    pyFile := "Lib/email/message.py"
    pyFns := ["Message._get_params_preserve", "Message.set_param", "Message.del_param", "Message.set_boundary"]
    statement := "For every list of headers. _get_params_preserve: failobj if the header is absent; else decode_params of one pair for each piece of _parseparam, in order: the texts before and after its first =, without white space at the ends, or the piece and an empty text if it has no =. set_param: if the header has the parameter (names without case) with a first value that is not empty, the new text is that of all parameters with the new name and value for each one of the name, joined by `; `, where those with no text at the start are left out; else it is the old text, `; ` and the new parameter, with text/plain for an absent Content-Type and the parameter alone for another absent or empty header. With a charset the value is written as an RFC 2231 tuple. If the text is the old one nothing is done. Else, with replace, it is put in the first header of the name, or KeyError with the name in lower case if there is none; without replace all headers of the name are deleted and one is put at the end. If _formatparam raises, nothing is changed; if the policy refuses the name, its exception is raised, and without replace the headers of the name are gone. del_param: nothing for an absent header; else the text of the parameters of other names, stored in the same way. set_boundary: errors.HeaderParseError if there is no Content-Type; else each Content-Type header, in its place, has the parameters joined by `; `, with boundary=\"b\" for each boundary, or one at the end if there was none; a parameter with an empty value is written as its name, and a tuple as str of the tuple."
    source := "Lib/email/message.py:668-687, 745-794, 796-816, 879-923, 589-602"
    status := .proven, prop := ``Pm.ParamValues, thm := some ``Pm.paramValues_proven
    notes := "_parseparam, utils.decode_params, get_params and str of a tuple are functions of the text, and header_store_parse stores the text or raises for the name; the statement is for all such functions. get_param is taken to be the first of the name in get_params. The parameters are written by the body of _formatparam, whose law is values-message-formatparam; its limit for the charsets holds here too. Assumed for set_boundary: the policy accepts the name Content-Type in any case, and a value is a text or a tuple. Tested against CPython 3.15.2 on real headers with compat32 (difftest/corelibs_values.py --area params). Three or four wrong functions for each are refuted. Lean: ValMod/PmVal.lean, PmWrong.lean." },
  { id := "values-message-charset"
    pyFile := "Lib/email/message.py"
    pyFns := ["Message.get_content_charset"]
    statement := "failobj if there is no parameter charset, or if its text has a character that is not ASCII; else the text with a to z for A to Z. The text of a tuple (charset, language, t) is the one that the codec of the charset (us-ascii for None or an empty one) encodes to the bytes of t, where the bytes are the characters below 256, \\u and four or \\U and eight hexadecimal digits for others; it is t itself if the codec has no text for the bytes or is not known."
    source := "Lib/email/message.py:925-953"
    status := .proven, prop := ``Cg.CharsetLaw, thm := some ``Cg.charsetLaw_proven
    notes := "What get_param gives is any text, or tuple of a text or None, anything, and a text. ASCII, UTF-8 and Latin-1 are the codecs of TextLibs/UrlModel.lean, under the names in encOf; for another name any function that gives a text, an error of the codec or a LookupError. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area params). Four wrong functions are refuted. Lean: ValMod/CgVal.lean." },
  { id := "values-message-set-param-replaces"
    pyFile := "Lib/email/message.py"
    pyFns := ["Message.set_param"]
    statement := "If the parameter already exists in the header, set_param replaces its value with the new one."
    source := "Lib/email/message.py:749-750, 768-772; Doc/library/email.compat32-message.rst:535-537"
    status := .refuted, prop := ``Pm.SetReplaces, thm := some ``Pm.setReplaces_refuted, bug := some "corelibs-email-set-param-empty"
    notes := "The body asks for the truth of the value, so a parameter with an empty value counts as absent: a second one of the name is put at the end, and get_param still gives the empty one. The counterexample is Content-Type: text/plain; a=\"\"." },
  { id := "values-message-boundary-keeps"
    pyFile := "Lib/email/message.py"
    pyFns := ["Message.set_boundary"]
    statement := "set_boundary keeps a parameter that has an RFC 2231 value: the new header has it as name*=."
    source := "Lib/email/message.py:912-918; RFC 2231 section 4"
    status := .refuted, prop := ``Pm.BoundaryKeeps, thm := some ``Pm.boundaryKeeps_refuted, bug := some "corelibs-email-boundary-rfc2231"
    notes := "The value is a tuple here, and %s writes it as Python does: name=('utf-8', '', '\"x\"')." } ]
end PyLean.CoreLibs.ValMod.Mg
