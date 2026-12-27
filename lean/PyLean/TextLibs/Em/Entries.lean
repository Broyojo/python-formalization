import PyLean.Registry
import PyLean.TextLibs.Em.QuoLaw
import PyLean.TextLibs.Em.B64Law

/-! Registry entries of Lib/email/quoprimime.py and Lib/email/base64mime.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.JsonMod PyLean.Registry PyLean.TextLibs.Gp PyLean.TextLibs.Ck

namespace Em

def QuoCheckBody : Prop := Exact (CheckSteps "_QUOPRI_HEADER_MAP") (checkP "_QUOPRI_HEADER_MAP") ∧ Exact (CheckSteps "_QUOPRI_BODY_MAP") (checkP "_QUOPRI_BODY_MAP")
theorem quoCheckBody_proven : QuoCheckBody := ⟨check_exact _, check_exact _⟩
def QuoLengthBody : Prop := (∀ n, Exact (LengthSteps "_QUOPRI_HEADER_MAP" n) (lengthP "_QUOPRI_HEADER_MAP" n)) ∧
  ∀ n, Exact (LengthSteps "_QUOPRI_BODY_MAP" n) (lengthP "_QUOPRI_BODY_MAP" n)
theorem quoLengthBody_proven : QuoLengthBody := ⟨fun n => length_exact _ n, fun n => length_exact _ n⟩
def QuoAppendBody : Prop := Exact MaxAppendSteps maxAppendP
theorem quoAppendBody_proven : QuoAppendBody := maxAppend_exact
def QuoQuoteBody : Prop := Exact UnquoteSteps unquoteP ∧ Exact QuoteSteps quoteP ∧ Exact UnquoteMatchSteps unquoteMatchP
theorem quoQuoteBody_proven : QuoQuoteBody := ⟨unquote_exact, quote_exact, unquoteMatch_exact⟩
def QuoHeaderBody : Prop := Exact HeaderEncodeSteps headerEncodeP ∧ Exact HeaderDecodeSteps headerDecodeP
theorem quoHeaderBody_proven : QuoHeaderBody := ⟨headerEncode_exact, headerDecode_exact⟩
def QuoEncodeBody : Prop := ∀ n, Exact (BodyEncodeSteps n) (bodyEncodeP n)
theorem quoEncodeBody_proven : QuoEncodeBody := fun n => bodyEncode_exact n
def QuoDecodeBody : Prop := ∀ n, Exact (DecodeSteps n) (decodeP n)
theorem quoDecodeBody_proven : QuoDecodeBody := fun n => decode_exact n
def QuoRoundTrip : Prop := BodyLaw ∧ EolLaw
theorem quoRoundTrip_proven : QuoRoundTrip := ⟨bodyLaw_proven, eolLaw_proven⟩
def QuoHeaderLaw : Prop := HeaderLaw ∧ LengthLaw
theorem quoHeaderLaw_proven : QuoHeaderLaw := ⟨headerLaw_proven, lengthLaw_proven⟩
def B64HeaderBody : Prop := Exact B64LengthSteps b64LengthP ∧ Exact B64HeaderSteps b64HeaderP
theorem b64HeaderBody_proven : B64HeaderBody := ⟨b64Length_exact, b64Header_exact⟩
def B64CodeBody : Prop := Exact B64BodySteps b64BodyP ∧ Exact B64DecodeSteps b64DecodeP
theorem b64CodeBody_proven : B64CodeBody := ⟨b64Body_exact, b64Decode_exact⟩

end Em

def emScope : String := "TextLibs/Em/Quo.lean, QuoBody.lean, B64.lean. Every object is a value of any type, and every call and every operation on one is any function of the state: it can raise any exception, change anything, and answer differently the next time (JsonMod/AnyProg.lean). Exact says that the body fulfils the steps and that no function with another outcome does. A function of the module that the body calls is a call of the global: its own body is in its own entry. Limits: the parameters are given (the defaults in the signatures are not stated); the globals of the module, CRLF and hexdigits among them, are those it was imported with; a loop or an iterator that does not end is left open; the recursion limit, MemoryError and __context__. Difftest difftest/textlibs_email_quo.py: scripted objects and globals that log and raise, and real texts. "
def emReal : String := "The bodies run in the world emQ (Em/Str.lean, Em/QuoReal.lean): the methods of str and bytes, the builtins, the tables, binascii and the functions of the module are the real ones, each checked by the difftest (cases with real arguments) or taken from Binascii*.lean. "

def emEntries : List Entry := [
  { id := "emailquo-check-any", pyFile := "Lib/email/quoprimime.py", pyFns := ["header_check", "body_check"]
    statement := "header_check(octet) and body_check(octet): c = chr(octet), then e = MAP[octet] with _QUOPRI_HEADER_MAP and _QUOPRI_BODY_MAP; the result is that of c != e, as it is. Every exception goes out."
    source := "Lib/email/quoprimime.py:74-81", status := .proven
    prop := ``Em.QuoCheckBody, thm := some ``Em.quoCheckBody_proven
    notes := emScope },
  { id := "emailquo-length-any", pyFile := "Lib/email/quoprimime.py", pyFns := ["header_length", "body_length"]
    statement := "header_length(bytearray) and body_length(bytearray): for the items of iter(bytearray) in turn len(MAP[octet]) is made, with _QUOPRI_HEADER_MAP and _QUOPRI_BODY_MAP, and added to the sum so far, which begins as 0; the sum is the result. A StopIteration of the lookup or of len goes out as RuntimeError('generator raised StopIteration'), every other exception as it is."
    source := "Lib/email/quoprimime.py:84-104", status := .proven
    prop := ``Em.QuoLengthBody, thm := some ``Em.quoLengthBody_proven
    notes := emScope },
  { id := "emailquo-append-any", pyFile := "Lib/email/quoprimime.py", pyFns := ["_max_append"]
    statement := "_max_append(L, s, maxlen, extra): s that is no str is replaced by chr(s). If L is true and len(L[-1]) + len(s) <= maxlen, then L[-1] += extra + s, with L[-1] read again (extra is not counted). Else L.append(s.lstrip()), with the method looked up before lstrip runs. The result is None. Every exception goes out."
    source := "Lib/email/quoprimime.py:107-115", status := .proven
    prop := ``Em.QuoAppendBody, thm := some ``Em.quoAppendBody_proven
    notes := emScope },
  { id := "emailquo-quote-any", pyFile := "Lib/email/quoprimime.py", pyFns := ["unquote", "quote", "_unquote_match"]
    statement := "unquote(s) = chr(int(s[1:3], 16)); quote(c) = _QUOPRI_MAP[ord(c)]; _unquote_match(match) = unquote(match.group(0)). Every exception goes out."
    source := "Lib/email/quoprimime.py:118-124, 285-288", status := .proven
    prop := ``Em.QuoQuoteBody, thm := some ``Em.quoQuoteBody_proven
    notes := emScope },
  { id := "emailquo-header-any", pyFile := "Lib/email/quoprimime.py", pyFns := ["header_encode", "header_decode"]
    statement := "header_encode(header_bytes, charset): '' if header_bytes is false; else encoded = header_bytes.decode('latin1').translate(_QUOPRI_HEADER_MAP) and '=?' + str(charset) + '?q?' + str(encoded) + '?=', charset converted first. header_decode(s): re.sub(r'=[a-fA-F0-9]{2}', _unquote_match, s.replace('_', ' '), flags=re.ASCII). Every exception goes out."
    source := "Lib/email/quoprimime.py:127-145, 292-300", status := .proven
    prop := ``Em.QuoHeaderBody, thm := some ``Em.quoHeaderBody_proven
    notes := emScope },
  { id := "emailquo-encode-any", pyFile := "Lib/email/quoprimime.py", pyFns := ["body_encode"]
    statement := "body_encode(body, maxlinelen, eol): ValueError('maxlinelen must be at least 4') if maxlinelen < 4; a false body is given back. Else body = body.translate(_QUOPRI_BODY_ENCODE_MAP) is cut: for each line of body.splitlines(), with laststart = len(line) - 1 - maxlinelen and start = 0, while start <= laststart a piece is taken with stop = start + maxlinelen - 1: line[start:stop-1] if line[stop-2] == '=', line[start:stop] if line[stop-1] == '=', else line[start:stop] + '='; the next start is stop - 2, stop - 1 and stop, so an '=' that ends a piece as its soft break is met again. The rest line[start:] is taken as it is, unless the line is true and line[-1] in ' \\t': then it is line[start:-1] and quote(line[-1]) if start - laststart >= 3, line[-1] + '=' + eol if it is 2, else '=' + eol + quote(line[-1]). '' is added if body[-1] is in '\\r\\n'. The result is eol.join of the pieces. The steps give every operation in order; every exception goes out."
    source := "Lib/email/quoprimime.py:153-226", status := .proven
    prop := ``Em.QuoEncodeBody, thm := some ``Em.quoEncodeBody_proven
    notes := emScope },
  { id := "emailquo-decode-any", pyFile := "Lib/email/quoprimime.py", pyFns := ["decode"]
    statement := "decode(encoded, eol): something false is given back. Else for each line of encoded.splitlines(), after rstrip(): an empty one adds eol; in any other one a character that is not '=' is added as it is, '=' as the last character adds nothing and ends the line without eol, '=' with two characters after it that are both in hexdigits adds unquote of the three, any other '=' is added as it is, and eol is added where the line is used up. Last, if encoded[-1] is not in '\\r\\n' and decoded.endswith(eol), decoded[:-len(eol)] is the result, else decoded. The steps give every operation in order; every exception goes out."
    source := "Lib/email/quoprimime.py:232-276", status := .proven
    prop := ``Em.QuoDecodeBody, thm := some ``Em.quoDecodeBody_proven
    notes := emScope },
  { id := "emailquo-body-law", pyFile := "Lib/email/quoprimime.py", pyFns := ["body_encode", "decode"]
    statement := "For every non-empty str t of characters below U+0100, every maxlinelen m >= 4 and eol '\\n' or '\\r\\n': no line of e = body_encode(t, m, eol) has more than m characters, and decode(e, eol) is t with every line end ('\\n', '\\r', '\\r\\n') replaced by eol. So it is t itself for eol '\\n' if t has no '\\r', and for eol '\\r\\n' if every '\\r' and '\\n' of t is part of a '\\r\\n'."
    source := "docstring at Lib/email/quoprimime.py:154-170 ('at most, maxlinelen characters', 'the decoded text will be identical to the original text')", status := .proven
    prop := ``Em.QuoRoundTrip, thm := some ``Em.quoRoundTrip_proven
    notes := emReal ++ "Em/QuoText.lean, QuoText2.lean (the texts), QuoEval.lean, QuoEval2.lean (the bodies compute them), QuoLaw.lean. A line is one of e.splitlines(). Characters from U+0100 on are left out: they are not octets, and U+2028 is taken for a line end. Lengths up to PY_SSIZE_T_MAX, an invariant; the fuel is any number above the length." },
  { id := "emailquo-header-law", pyFile := "Lib/email/quoprimime.py", pyFns := ["header_encode", "header_decode", "header_length", "body_length"]
    statement := "For every bytes d and str charset: header_encode(d, charset) is '' for no bytes, else '=?' + charset + '?q?' + e + '?=', where e has only the characters that RFC 2047, section 5 (3), allows (letters, digits and !*+-/=_), len(e) == header_length(d), and header_decode(e) is the str whose characters are the bytes of d. body_length(d) is the sum of 1 for each byte that is a tab or from 0x20 to 0x7E and not '=', and 3 for every other one."
    source := "docstrings at Lib/email/quoprimime.py:85-93, 98-103, 128-137; RFC 2047", status := .proven
    prop := ``Em.QuoHeaderLaw, thm := some ``Em.quoHeaderLaw_proven
    notes := emReal ++ "Em/QuoLaw.lean. subQ is re.sub with the pattern of :300, every match from the left." },
  { id := "emailquo-octet-law", pyFile := "Lib/email/quoprimime.py", pyFns := ["header_check", "body_check", "quote", "unquote"]
    statement := "For every c from 0 to 255: header_check(c) is False exactly for letters, digits and - ! * + /, and body_check(c) exactly for the tab and 0x20 to 0x7E without '='; quote(chr(c)) is '=' and two upper case hexadecimal digits, and unquote of it is chr(c)."
    source := "docstrings at Lib/email/quoprimime.py:75, 80, 119; comments :59, :65", status := .proven
    prop := ``Em.OctetLaw, thm := some ``Em.octetLaw_proven
    notes := emReal ++ "Em/QuoLaw.lean. The space is in header_check's True: it becomes '_'." },
  { id := "emailb64-header-any", pyFile := "Lib/email/base64mime.py", pyFns := ["header_length", "header_encode"]
    statement := "header_length(bytearray): groups_of_3, leftover = divmod(len(bytearray), 3); n = groups_of_3 * 4, and n += 4 if leftover is true. header_encode(header_bytes, charset): '' if header_bytes is false; a str is replaced by header_bytes.encode(charset); e = b64encode(header_bytes).decode('ascii') and the result is '=?' + str(charset) + '?b?' + str(e) + '?=', charset converted first. Every exception goes out."
    source := "Lib/email/base64mime.py:49-70", status := .proven
    prop := ``Em.B64HeaderBody, thm := some ``Em.b64HeaderBody_proven
    notes := emScope },
  { id := "emailb64-code-any", pyFile := "Lib/email/base64mime.py", pyFns := ["body_encode", "decode"]
    statement := "body_encode(s, maxlinelen, eol): '' if s is false. If eol is false, b2a_base64(s, newline=False).decode('ascii'), and maxlinelen is not used. Else enc = b2a_base64(s, wrapcol=maxlinelen).decode('ascii'), and enc.replace('\\n', eol) if eol != '\\n', else enc. decode(string): bytes() if string is false, else a2b_base64 of string.encode('raw-unicode-escape') for a str and of string itself for anything else. Every exception goes out."
    source := "Lib/email/base64mime.py:73-109", status := .proven
    prop := ``Em.B64CodeBody, thm := some ``Em.b64CodeBody_proven
    notes := emScope },
  { id := "emailb64-one-line-law", pyFile := "Lib/email/base64mime.py", pyFns := ["header_length", "header_encode", "body_encode", "decode"]
    statement := "For every bytes d there is a text e with body_encode(d, m, '') == e for every m, header_length(d) == len(e), decode(e) == d, and header_encode(d, charset) == '=?' + charset + '?b?' + e + '?=' ('' for no bytes)."
    source := "docstrings at Lib/email/base64mime.py:50, 60-64, 98", status := .proven
    prop := ``Em.B64OneLine, thm := some ``Em.b64OneLine_proven
    notes := emReal ++ "Em/B64Law.lean, on b64RoundTripAll_proven and b2aLength_proven. Limit: the binascii.Error of an encoding longer than PY_SSIZE_T_MAX is not modelled." },
  { id := "emailb64-lines-law", pyFile := "Lib/email/base64mime.py", pyFns := ["body_encode", "decode"]
    statement := "For every non-empty bytes d, 0 <= m < 2**64 and eol '\\n' or '\\r\\n': e = body_encode(d, m, eol) ends with eol, decode(e) == d, and no line of e has more than max(m, 4) characters; for m = 0 e is one line."
    source := "docstring at Lib/email/base64mime.py:74-82 ('at most, maxlinelen characters', 'will end with eol')", status := .proven
    prop := ``Em.B64Lines, thm := some ``Em.b64Lines_proven
    notes := emReal ++ "Em/B64Law.lean. The docstring's 'at most maxlinelen' is not met for m from 1 to 3, where a line has the 4 characters of one group, and not for 0, which means no limit: b2a_base64 takes 4 for a smaller width on purpose (Modules/binascii.c:991) and documents 0. Limit: the binascii.Error of an encoding longer than PY_SSIZE_T_MAX is not modelled." }
]

end PyLean.TextLibs
