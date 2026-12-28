import PyLean.Registry
import PyLean.CoreLibs.ValMod.MgFormat
import PyLean.CoreLibs.ValMod.CsWrong
import PyLean.CoreLibs.ValMod.QeVal
import PyLean.CoreLibs.ValMod.GnMulti
import PyLean.CoreLibs.ValMod.PmWrong
import PyLean.CoreLibs.ValMod.CgVal
import PyLean.CoreLibs.ValMod.GpVal
import PyLean.CoreLibs.ValMod.KdVal
import PyLean.CoreLibs.ValMod.NtVal
import PyLean.CoreLibs.ValMod.EnVal
import PyLean.CoreLibs.ValMod.FwVal
import PyLean.CoreLibs.ValMod.CkVal
import PyLean.CoreLibs.ValMod.PsVal
import PyLean.CoreLibs.ValMod.SeVal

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
    status := .proven, prop := ``FormatReal, thm := some ``formatReal_proven
    notes := "The quoted text and the percent text are given by relations. Limits: the charset of a tuple is one of the names of ASCII, UTF-8 and Latin-1 in encOf (or empty, which is ASCII); quote is True or False; None as the charset or the language of a tuple, which decode_rfc2231 can give, is in the model but not in the statement. utils.quote is the body of the project, and urllib.parse.quote that of TextLibs. Six wrong functions are refuted. Lean: ValMod/MgFormat.lean." ++ tested },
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
    status := .proven, prop := ``Qe.QencodeReal, thm := some ``Qe.qencodeReal_proven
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
    notes := "What a clone of the generator writes for a part is a function of the part, and the new boundary a function of the text; the statement is for all such functions. Assumed: the message has a Content-Type header, as set_boundary raises HeaderParseError without one; linesep is ASCII, and for _handle_message_delivery_status it is \\n, \\r or \\r\\n; for a BytesGenerator the preamble, the epilogue and the boundary have only ASCII characters and escaped bytes (the test has others too); a text in the place of the parts is in a message without a charset. Four and three wrong functions are refuted. Lean: ValMod/GnMulti.lean." ++ tested },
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
    notes := "_parseparam, utils.decode_params, get_params and str of a tuple are functions of the text, and header_store_parse stores the text or raises for the name; the statement is for all such functions. What decode_params itself gives is not fixed here, its own row is open. get_param is taken to be the first of the name in get_params. The parameters are written by the body of _formatparam, whose law is values-message-formatparam; its limit for the charsets holds here too. Assumed for set_boundary: the policy accepts the name Content-Type in any case, and a value is a text or a tuple. Tested against CPython 3.15.2 on real headers with compat32 (difftest/corelibs_values.py --area params). Three or four wrong functions for each are refuted. Lean: ValMod/PmVal.lean, PmWrong.lean." },
  { id := "values-message-charset"
    pyFile := "Lib/email/message.py"
    pyFns := ["Message.get_content_charset"]
    statement := "failobj if there is no parameter charset, or if its text has a character that is not ASCII; else the text with a to z for A to Z. The text of a tuple (charset, language, t) is the one that the codec of the charset (us-ascii for None or an empty one) encodes to the bytes of t, where the bytes are the characters below 256, \\u and four or \\U and eight hexadecimal digits for others; it is t itself if the codec has no text for the bytes or is not known."
    source := "Lib/email/message.py:925-953"
    status := .proven, prop := ``Cg.CharsetReal, thm := some ``Cg.charsetReal_proven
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
    notes := "The value is a tuple here, and %s writes it as Python does: name=('utf-8', '', '\"x\"')." },
  { id := "values-message-decode-uu"
    pyFile := "Lib/email/message.py"
    pyFns := ["_decode_uu"]
    statement := "For all bytes. A line `begin` has `begin `, an octal number as int(mode, 8) reads it, and nothing or a blank and any text after it. Without such a line: ValueError with its text. Else the result is that of the lines after the first of them: the bytes of the lines put together, up to the first line that is `end` without white space at its ends, or to the last line if there is no `end`; an empty line before that is ValueError `Truncated input`. A line stands for what a2b_uu gives for it, or, if that fails, for what it gives for its first bytes, as many as its length byte asks for; if that fails too, its binascii.Error is raised. For a file of uuencode the result is the data: any lines that are no `begin`, `begin`, octal digits and a name, the lines of b2a_uu for parts of at most 45 bytes with blanks or backticks for zero, `end`, and anything after it, with \\n or \\r\\n for the line ends."
    source := "Lib/email/message.py:110-138"
    status := .proven, prop := ``Uu.UuReal, thm := some ``Uu.uuReal_proven
    notes := "splitlines is that of StrSearch, a2b_uu and b2a_uu are the bodies of TextLibs/BinasciiRest.lean. The texts of the ValueError of int are not in the statement, as it is caught. Tested against CPython 3.15.2 on whole and broken files (difftest/corelibs_values.py --area params). Four wrong functions are refuted. Lean: ValMod/UuVal.lean." },
  { id := "values-message-get-payload"
    pyFile := "Lib/email/message.py"
    pyFns := ["Message.get_payload"]
    statement := "For a list: None if decode is true; else the list, or its item i as for a list, with IndexError outside it. An index for a payload that is no list: TypeError `Expected list, got ` and the type. Not decoded: None, bytes, and a text without surrogates, or with one that stands for no byte, are given as they are; a text that stands for bytes that are not all ASCII gives the text that the charset of the message encodes to these bytes; for ASCII or a charset that Python does not know, U+FFFD for each byte from 80. Decoded, by the header Content-Transfer-Encoding without white space at its ends and in lower case, where a text is taken as the bytes that it stands for, or those of raw-unicode-escape if it stands for none: quoted-printable gives the data back from what quopri.encodestring writes for it; base64 gives the data back from its base64 text cut into lines in any way, and reports no defect; the four names of uuencode give the result of _decode_uu, or the bytes as they are if that raises; any other encoding, or none, gives the bytes as they are. A message without a payload gives None, but AttributeError with base64 or uuencode, and TypeError with quoted-printable."
    source := "Lib/email/message.py:249-341; Lib/email/_encoded_words.py:100-136"
    status := .proven, prop := ``Gp.GetReal, thm := some ``Gp.getReal_proven
    notes := "Assumed: the header is absent or a text (an object with an attribute cte, as EmailMessage has, is not described), i is None or an int, decode True or False. get_content_charset gives a text of ASCII without NUL (see values-message-charset; a name with other characters, which it never gives, makes the codec lookup raise UnicodeEncodeError and is not described); a codec that is not ASCII, UTF-8 or Latin-1 is any function. For broken base64 and quoted-printable, and for bytes that UTF-8 does not decode, the result is in the model and the test, not in the statement; the data of quoted-printable have no \\r\\n, see values-encoders-qencode. decode_b is the body of EmailRest, _decode_uu that of values-message-decode-uu. Tested against CPython 3.15.2 with a policy that keeps the defects (difftest/corelibs_values.py --area params). Five wrong functions are refuted. Lean: ValMod/GpVal.lean." },
  { id := "values-median-grouped"
    pyFile := "Lib/statistics.py"
    pyFns := ["median_grouped"]
    statement := "For every list of ints, Fractions, finite floats and Decimals, in any order. Empty: StatisticsError `no median for empty data`. Else there is an item x of the data, the middle of its class, with l items smaller than it and c equal to it, where l <= n/2 < l + c; the result is (x - w/2) + w * (n/2 - l) / c with w = float(interval), each operation rounded to the nearest float. If w and x are finite and each of the exact values w/2, x - w/2, w * (n/2 - l), that over c, and the sum is a float itself, the result is exactly x - w/2 + w * (n/2 - l)/c. An error of float(interval), then one of float(x), is raised, a ValueError as TypeError `Value cannot be converted to a float`."
    source := "Lib/statistics.py:396-465"
    status := .proven, prop := ``St.GroupedReal, thm := some ``St.groupedReal_proven
    notes := "Assumed: fewer than 2^53 items, no infinity or NaN among them. l and c count the items of the data as given, not of a sorted copy; the bounds determine the number that x is, but among equal items of different types not which one. The body is that of CalStat/Stat.lean with the sort of ListSort and the two bisections. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area numbers). Four wrong functions are refuted: + w/2, the class counted as below it, the plain middle item, x as lower limit. Lean: ValMod/StVal.lean." },
  { id := "values-rank"
    pyFile := "Lib/statistics.py"
    pyFns := ["_rank"]
    statement := "For every list of ints, Fractions, finite floats and Decimals, both values of reverse, and start an int or a float that is half of an integer: the result has one float for each item, in the order of the data, with the exact value start - 1 + b + (m + 1)/2, where b items come before the item (smaller ones, or larger ones with reverse) and m are equal to it, itself included; that is the mean of the positions of the equals. Any ties but `average`: ValueError."
    source := "Lib/statistics.py:1652-1703"
    status := .proven, prop := ``St.RankReal, thm := some ``St.rankReal_proven
    notes := "Assumed: |2 start| + 2n + 4 < 2^53, so that no sum is rounded; no key function (the items are its results); no infinity or NaN. The text of the ValueError is in calstat-statistics-rank-exact. b and m are counted over the data, not over the sorted pairs. correlation() calls it with start = (n - 1)/-2, which is inside. The body is that of CalStat/Stat.lean. Tested against CPython 3.15.2, also with other starts (difftest/corelibs_values.py --area numbers). Four wrong functions are refuted: lowest position, lowest plus one half, reverse ignored, start ignored. Lean: ValMod/StVal.lean." },
  { id := "values-kde"
    pyFile := "Lib/statistics.py"
    pyFns := ["kde"]
    statement := "The function that kde(data, h, kernel, cumulative=c) gives, called at x when the list has become data', all ints and finite floats. An exception of the checks is raised by kde. A kernel without a support: the sum of K((x - x_i)/h) over data' over n*h, or that of the cumulative kernel over n. A kernel with support s: only the items from x - h*s to x + h*s, the ends included, count, in increasing order; the density is the sum of K((x - x_i)/h) over them over n*h, and the cumulative value is the number of items below x - h*s plus the sum of the cumulative kernel over them, over n. The items are those of data', but those of the first list if the two have the same length."
    source := "Lib/statistics.py:936-1092"
    status := .proven, prop := ``Kd.KdeReal, thm := some ``Kd.kdeReal_proven
    notes := "The sum is that of Python's sum() on floats, the kernels are the bodies of the table _kernel_specs (Lib/statistics.py:810-933) over an abstract libm, and the checks are the function kdeSpec, stated in calstat-statistics-kde-exact, where the repr of h and of the kernel name in two of the messages is left open, in the test too. Assumed: the bounds x - h*s and x + h*s are finite and in order, as they are for h > 0 without overflow. A Fraction after the first item is outside: the kernel then computes in Fractions. That a changed list of equal length is not seen is what the source says at 1068 and 1078. Tested against CPython 3.15.2 for all kernels (difftest/corelibs_values.py --area numbers). Four wrong functions are refuted: n instead of n*h, a window cut on one side, the items below forgotten, the ends left out. Lean: ValMod/KdVal.lean." },
  { id := "values-namedtuple"
    pyFile := "Lib/collections/__init__.py"
    pyFns := ["namedtuple"]
    statement := "For a list of names. With rename=True and a type name that is allowed, the i-th field is `_i` exactly if the name is no identifier, a keyword, starts with an underscore or is one of the names before it, and else the name. With rename=False and allowed names without repetition the fields are the names. In both cases __new__ has the fields as parameters, and _field_defaults has as many pairs as there are defaults, the i-th of them the i-th of the last fields with the i-th default. The exceptions with their texts, in this order: the first of the type name and the names that is no identifier, or is a keyword; the first name that starts with an underscore or repeats one before it; more defaults than fields."
    source := "Lib/collections/__init__.py:361-533"
    status := .proven, prop := ``Nt.NtRow, thm := some ``Nt.ntRow_proven
    notes := "Assumed for the two cases that succeed: NFKC leaves the names as they are (otherwise see coll-namedtuple-rename-total); `_i` is an identifier. isidentifier and NFKC are functions of the Unicode database, taken as any functions. A str for the names is split by the model of str.split, see coll-namedtuple-conversions; module= is not described; the test compares a SyntaxError of the compiler by its text only. What the class does (_make, _replace, _asdict, fields by name) is in the older entries. The body is that of Coll/Namedtuple.lean. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area numbers). Four wrong functions are refuted: every field renamed, the defaults reversed, given to the first fields, the repetition looked for first. Lean: ValMod/NtVal.lean." },
  { id := "values-parse-keqv-list"
    pyFile := "Lib/urllib/request.py"
    pyFns := ["parse_keqv_list"]
    statement := "For every list of texts. If each is `k=v` with a value that is not empty, cut at the first `=`, the result is a dict without a repeated key; (k, v) is in it exactly if an item is the pair (k, v) and no later item has the key k. The value of `k=\"v\"` is v, that of `k=\"` is empty, any other is as written, a quotation mark at one end included. The first item that is no such pair decides the exception: without `=` ValueError `not enough values to unpack (expected 2, got 1)`, with nothing after the first `=` IndexError `string index out of range`."
    source := "Lib/urllib/request.py:1413-1421"
    status := .proven, prop := ``Rp.KeqvReal, thm := some ``Rp.keqvReal_proven
    notes := "Assumed: the argument is a list of str. The order of the dict is not described. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area requests). Four wrong functions are refuted: the first of two equal keys kept, the cut at the last `=`, a quotation mark taken off at one end alone, the marks left on. Lean: ValMod/RpVal.lean." },
  { id := "values-getproxies-environment"
    pyFile := "Lib/urllib/request.py"
    pyFns := ["getproxies_environment"]
    statement := "For every environment, a list of variables with distinct names. The result is a dict, and it has v for the scheme k exactly if v is not empty and one of these holds: v is the value of the last variable `<p>_proxy`, these letters in lower case, with p.lower() = k; or there is no such variable, the last variable `<p>_<q>` with q.lower() = `proxy`, p.lower() = k and a value that is not empty has the value v, and not both k is `http` and a variable REQUEST_METHOD exists. So a lower-case variable that is empty removes the scheme."
    source := "Lib/urllib/request.py:1888-1921"
    status := .proven, prop := ``En.EnvReal, thm := some ``En.envReal_proven
    notes := "Assumed: str.lower is any function that leaves `proxy` as it is; q has five characters. Only the suffix has to be in lower case: `HTTP_proxy` counts as a lower-case variable, also with REQUEST_METHOD. The order of the dict is compared by the test, not in the statement. Names on Windows, where os.environ has them in upper case, are inside as actual names. Tested against CPython 3.15.2 with the real os.environ (difftest/corelibs_values.py --area requests). Four wrong functions are refuted: REQUEST_METHOD ignored, an empty lower-case variable ignored, the last variable of any case, http removed also when it is in lower case. Lean: ValMod/EnVal.lean." },
  { id := "values-futures-install-waiters"
    pyFile := "Lib/concurrent/futures/_base.py"
    pyFns := ["_create_and_install_waiters"]
    statement := "For every list of futures in any of the five states, with any waiters. `_AS_COMPLETED` gives an _AsCompletedWaiter, FIRST_COMPLETED a _FirstCompletedWaiter, FIRST_EXCEPTION and ALL_COMPLETED an _AllCompletedWaiter with stop_on_exception True and False, whose count is the number of futures of the list that are pending, running, or cancelled and not yet notified. The waiter is added at the end of the waiters of each future, as often as the future is in the list; other futures and the waiters from before stay. Any other text: ValueError `Invalid return condition: ` with its repr, and no future is changed."
    source := "Lib/concurrent/futures/_base.py:149-168"
    status := .proven, prop := ``Fw.InstReal, thm := some ``Fw.instReal_proven
    notes := "Assumed: return_when is a str, whose repr is given; the callers hold the locks of the futures, so no state changes meanwhile. The callers pass a set, which has no repetition. The body is that of FutMod/Waiters.lean. Tested against CPython 3.15.2 with actual Future objects (difftest/corelibs_values.py --area requests). Four wrong functions are refuted: all futures counted, a cancelled one not counted, the waiter given only to those that are not done, the waiter put first. Lean: ValMod/FwVal.lean." },
  { id := "values-cacheftp-check-cache"
    pyFile := "Lib/urllib/request.py"
    pyFns := ["CacheFTPHandler.check_cache"]
    statement := "For every time t, limit max_conns, cache with distinct keys (each with a connection and a time) and value of soonest. If soonest <= t the entries with a time before t are closed, in order, and taken out of both dicts, else none. If no entry is left: ValueError `min() iterable argument is empty`, and soonest stays. If the number of the entries left is not max_conns, soonest becomes the earliest of their times. If it is max_conns, the first entry with the earliest time is taken out as well, but not closed; soonest becomes the earliest time of the others, or, when there are no others, the same ValueError is raised."
    source := "Lib/urllib/request.py:1609-1627"
    status := .proven, prop := ``Cft.CheckReal, thm := some ``Cft.checkReal_proven
    notes := "Assumed: `cache` and `timeout` have the same keys in the same order, as connect_ftp (1597-1607) leaves them; the times are ints (only their order counts; the test has floats); close() of a connection returns. The closed connections and the state after an exception are part of the result. So at most max_conns - 1 connections stay, see values-cacheftp-one-connection. Tested against CPython 3.15.2 with a given time (difftest/corelibs_values.py --area requests). Four wrong functions are refuted: one entry more, an entry whose time is now closed, the last of equal times taken out, nothing closed. Lean: ValMod/CkVal.lean." },
  { id := "values-cacheftp-one-connection"
    pyFile := "Lib/urllib/request.py"
    pyFns := ["CacheFTPHandler.check_cache"]
    statement := "REFUTED: check_cache raises nothing when an entry has not run out yet, as is the case when connect_ftp has just put one in. With max_conns = 1 and one connection it takes this one out and raises ValueError `min() iterable argument is empty`."
    source := "Lib/urllib/request.py:1621-1627"
    status := .refuted, prop := ``Cft.CheckNoExc, thm := some ``Cft.checkNoExc_refuted, bug := some "corelibs-urllib-cacheftp-one-connection"
    notes := "After setMaxConns(1) every ftp URL fails, before anything is fetched. Doc/library/urllib.request.rst: `Set maximum number of cached connections to *m*.`" },
  { id := "values-use-posix-spawn"
    pyFile := "Lib/subprocess.py"
    pyFns := ["_use_posix_spawn"]
    statement := "For every sys.platform, value of the variable _PYTHON_SUBPROCESS_USE_POSIX_SPAWN and outcome of os.confstr. Without os.posix_spawn: False. Else the variable `0` or `1` decides; else True on darwin and sunos5; else os.confstr does. It raises an AttributeError, ValueError or OSError, or gives None: False; any other exception goes on. It gives a text: the result is always a bool. It is True only on linux and for a text of `glibc`, white space and a rest whose fields between dots are all ints. On linux, for `glibc` and decimal numbers with dots between them, it is True exactly if the first is above 2, or is 2 with a second of at least 24, compared as numbers: False for 2.4 and 2.17."
    source := "Lib/subprocess.py:816-864"
    status := .proven, prop := ``Psx.SpawnReal, thm := some ``Psx.spawnReal_proven
    notes := "Assumed: the module is not on Windows (_mswindows is false); an exception is of one of the named classes itself, a subclass such as PermissionError is not described (UnicodeError classes aside); each number has at most 4300 digits, the limit of int(). `are ints` is HttpMod.intOfStr, the model of int(str), also with white space, signs, underscores and other decimal digits, which the test uses. The body is that of SubprocMod/Flags.lean. Tested against CPython 3.15.2 with given os and sys (difftest/corelibs_values.py --area requests). Four wrong functions are refuted: versions compared as texts, the first number alone, the name of the library ignored, the platform ignored. Lean: ValMod/PsVal.lean." },
  { id := "values-select-selector-select"
    pyFile := "Lib/selectors.py"
    pyFns := ["SelectSelector.select"]
    statement := "For every map of registered numbers, each for reading, writing or both, and every pair of lists r and w that select.select gives: the result is a list in which no number is twice, and (key, m) is in it exactly if key is registered, its number is in r or w, and m has EVENT_READ exactly if the number is in r and registered for reading, and EVENT_WRITE exactly if it is in w and registered for writing. Numbers that are not registered are left out. If select.select raises InterruptedError the result is the empty list; any other exception goes on. select.select is called once, with None for None and else with the timeout, 0 for a negative one."
    source := "Lib/selectors.py:310-327"
    status := .proven, prop := ``Sel.SelReal, thm := some ``Sel.selReal_proven
    notes := "Assumed: the timeout is None or an int; no number is registered twice, as register() sees to; a frozenset is iterated in some order with each number once, so the order of the result is open. m can be 0, for a number that the lower call reports without having been asked. That the sets of readers and writers are given to select.select is checked by the test, not stated. The branch of Windows (_select, 303-306) is not described. The body is that of SelectMod/Maps.lean. Tested against CPython 3.15.2 with a given answer of select.select (difftest/corelibs_values.py --area requests). Four wrong functions are refuted: only the readers, the two lists exchanged, a file in both only for reading, a negative timeout given on. Lean: ValMod/SeVal.lean." } ]
end PyLean.CoreLibs.ValMod.Mg
