import PyLean.TextLibs.Em.AddrEntries
import PyLean.TextLibs.Em.UtilLaw

/-! Registry entries of Lib/email/utils.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.JsonMod PyLean.Registry PyLean.TextLibs.Gp PyLean.TextLibs.Ck

namespace Em

def UtilCharsBody : Prop := Exact HasSurSteps hasSurP ∧ Exact SanitizeSteps sanitizeP
theorem utilCharsBody_proven : UtilCharsBody := ⟨hasSur_exact, sanitize_exact⟩
def UtilFormatBody : Prop := Exact FormataddrSteps formataddrP
theorem utilFormatBody_proven : UtilFormatBody := formataddr_exact
def UtilStripBody : Prop := (∀ n, Exact (IterEscSteps n) (iterEscP n)) ∧ ∀ n, Exact (StripSteps n) (stripP n)
theorem utilStripBody_proven : UtilStripBody := ⟨iterEsc_exact, strip_exact⟩
def UtilCheckBody : Prop := (∀ n, Exact (CheckParenSteps n) (checkParenP n)) ∧ (∀ n, Exact (PreSteps n) (preP n)) ∧ ∀ n, Exact (PostSteps n) (postP n)
theorem utilCheckBody_proven : UtilCheckBody := ⟨checkParen_exact, pre_exact, post_exact⟩
def UtilAddressesBody : Prop := ∀ n, Exact (GetaddressesSteps n) (getaddressesP n)
theorem utilAddressesBody_proven : UtilAddressesBody := getaddresses_exact
def UtilAddrBody : Prop := Exact ParseaddrSteps parseaddrP
theorem utilAddrBody_proven : UtilAddrBody := parseaddr_exact
def UtilUnquoteBody : Prop := Exact UnquSteps unquP
theorem utilUnquoteBody_proven : UtilUnquoteBody := unqu_exact
def UtilDateBody : Prop := Exact FmtTimeSteps fmtTimeP ∧ Exact FormatdateSteps formatdateP ∧ Exact FormatDtSteps formatDtP ∧ Exact LocaltimeSteps localtimeP
theorem utilDateBody_proven : UtilDateBody := ⟨fmtTime_exact, formatdate_exact, formatDt_exact, localtime_exact⟩
def UtilMsgidBody : Prop := Exact MakeMsgidSteps makeMsgidP
theorem utilMsgidBody_proven : UtilMsgidBody := makeMsgid_exact
def UtilToDateBody : Prop := Exact ToDatetimeSteps toDatetimeP
theorem utilToDateBody_proven : UtilToDateBody := toDatetime_exact
def Util2231Body : Prop := Exact Dec2231Steps dec2231P ∧ Exact Enc2231Steps enc2231P ∧ Exact CollapseSteps collapseP
theorem util2231Body_proven : Util2231Body := ⟨dec2231_exact, enc2231_exact, collapse_exact⟩
def UtilParamsBody : Prop := ∀ n, Exact (DecParamsSteps n) (decParamsP n)
theorem utilParamsBody_proven : UtilParamsBody := decParams_exact

end Em

def utScope : String := "TextLibs/Em/Util.lean, Util2.lean. Every object is a value of any type, and every read of an attribute, every call and every operation is any function of the state: it can raise any exception, change anything, and answer differently the next time (JsonMod/AnyProg.lean). Exact says that the body fulfils the steps and that no function with another outcome does. Another function of the module, of another module or a builtin is a call of any object: its own body, where it is modelled, is in its own entry. Limits: a list that a body makes and keeps to itself is a list of objects; the globals are those the module was imported with; the parameters are given (the defaults in the signatures are not stated); an import inside a body is not a step; a keyword argument is part of the name of the call; a loop or an iterator that does not end is left open; the recursion limit, MemoryError, __context__ and __cause__. Difftest difftest/textlibs_email_utils.py, with objects and calls that raise. "
def utReal : String := "The functions run in the world utQ (Em/UtilTape.lean), where each function of the module that is called is its body, the parser is that of Addr.lean in its own world, and str, encode, the regular expressions and '%' are the real ones; checked by the difftest. F bounds the passes of a loop and n the calls open at a time. Limits: the lengths stay below PY_SSIZE_T_MAX, an invariant; the recursion limit of CPython is not modelled. "

def emUtilEntries : List Entry := [
  { id := "emailutils-chars-any", pyFile := "Lib/email/utils.py", pyFns := ["_has_surrogates", "_sanitize"]
    statement := "_has_surrogates(s): s.encode() is called; the result is False, or True if it raised UnicodeEncodeError. _sanitize(string): string.encode('utf-8', 'surrogateescape').decode('utf-8', 'replace'). Every other exception goes out."
    source := "Lib/email/utils.py:47-56, 60-66", status := .proven
    prop := ``Em.UtilCharsBody, thm := some ``Em.utilCharsBody_proven
    notes := utScope },
  { id := "emailutils-format-any", pyFile := "Lib/email/utils.py", pyFns := ["formataddr"]
    statement := "formataddr(pair, charset): name, address = pair; address.encode('ascii'), whose exceptions go out; the address itself if name is false. Else name.encode('ascii'): after a UnicodeEncodeError a charset that is a str becomes Charset(charset), and the result is '%s <%s>' % (charset.header_encode(name), address); without an exception it is '%s%s%s <%s>' % (quotes, name, quotes, address), where quotes is '\"' if specialsre.search(name) is true, else '', and name is escapesre.sub(r'\\\\\\g<0>', name). Every other exception goes out."
    source := "Lib/email/utils.py:72-104", status := .proven
    prop := ``Em.UtilFormatBody, thm := some ``Em.utilFormatBody_proven
    notes := utScope },
  { id := "emailutils-strip-any", pyFile := "Lib/email/utils.py", pyFns := ["_iter_escaped_chars", "_strip_quoted_realnames"]
    statement := "_iter_escaped_chars(addr) yields, for pos, ch of enumerate(addr): (pos, '\\\\' + ch) after an escaping backslash, nothing at such a backslash, else (pos, ch); at the end (pos, '\\\\') if a backslash is left. _strip_quoted_realnames(addr): addr itself if '\"' is not in it. Else over the pairs of _iter_escaped_chars(addr): a ch == '\"' opens at pos, and the next one closes: addr[start:open_pos] is kept if start != open_pos, and start is pos + 1. At the end addr[start:] is kept if start < len(addr); ''.join of what was kept. Every exception goes out, also one thrown into the generator at a yield."
    source := "Lib/email/utils.py:107-119, 122-144", status := .proven
    prop := ``Em.UtilStripBody, thm := some ``Em.utilStripBody_proven
    notes := utScope ++ "A yield is a call that can do anything. That the generator runs only as far as it is asked is not stated: _strip_quoted_realnames iterates over any object that the call gives." },
  { id := "emailutils-check-any", pyFile := "Lib/email/utils.py", pyFns := ["_check_parenthesis", "_pre_parse_validation", "_post_parse_validation"]
    statement := "_check_parenthesis(addr): over the pairs of _iter_escaped_chars(_strip_quoted_realnames(addr)), '(' counts up and ')' down; False as soon as the count is below 0, and at the end whether it is 0. _pre_parse_validation(fields): the list of the v of fields, with the str \"('', '')\" in the place of each for which _check_parenthesis(v) is false. _post_parse_validation(tuples): the list of the v of tuples, with ('', '') in the place of each with '[' in v[1]. Every exception goes out."
    source := "Lib/email/utils.py:193-205, 208-215, 218-227", status := .proven
    prop := ``Em.UtilCheckBody, thm := some ``Em.utilCheckBody_proven
    notes := utScope },
  { id := "emailutils-getaddresses-any", pyFile := "Lib/email/utils.py", pyFns := ["getaddresses"]
    statement := "getaddresses(fieldvalues, strict): if strict is false, _AddressList(', '.join(str(v) for v in fieldvalues)).addresslist. Else fields = _pre_parse_validation([str(v) for v in fieldvalues]), result = _post_parse_validation(_AddressList(', '.join(fields)).addresslist), and n is the sum of 1 + _strip_quoted_realnames(v).count(',') over the v of fields; [('', '')] if len(result) != n, else result. The steps give every operation in order; every exception goes out."
    source := "Lib/email/utils.py:149-190", status := .proven
    prop := ``Em.UtilAddressesBody, thm := some ``Em.utilAddressesBody_proven
    notes := utScope },
  { id := "emailutils-parseaddr-any", pyFile := "Lib/email/utils.py", pyFns := ["parseaddr"]
    statement := "parseaddr(addr, strict): if strict is false, addrs = _AddressList(addr).addresslist, and ('', '') if it is false, else addrs[0]. Else a list is replaced by its item 0, whose IndexError goes out for []; ('', '') for what is no str; addr = _pre_parse_validation([addr])[0], addrs = _post_parse_validation(_AddressList(addr).addresslist); ('', '') if addrs is false or len(addrs) > 1, else addrs[0]. Every exception goes out."
    source := "Lib/email/utils.py:329-356", status := .proven
    prop := ``Em.UtilAddrBody, thm := some ``Em.utilAddrBody_proven
    notes := utScope },
  { id := "emailutils-unquote-any", pyFile := "Lib/email/utils.py", pyFns := ["unquote"]
    statement := "unquote(str): if len(str) > 1: str[1:-1].replace('\\\\\\\\', '\\\\').replace('\\\\\"', '\"') if str.startswith('\"') and str.endswith('\"'); else str[1:-1] if str.startswith('<') and str.endswith('>'). In every other case str itself. Every exception goes out."
    source := "Lib/email/utils.py:360-367", status := .proven
    prop := ``Em.UtilUnquoteBody, thm := some ``Em.utilUnquoteBody_proven
    notes := utScope },
  { id := "emailutils-date-any", pyFile := "Lib/email/utils.py", pyFns := ["_format_timetuple_and_zone", "formatdate", "format_datetime", "localtime"]
    statement := "_format_timetuple_and_zone(t, zone): '%s, %02d %s %04d %02d:%02d:%02d %s' of the name of the day t[6], t[2], the name of the month t[1] - 1, t[0], t[3], t[4], t[5] and zone, read in this order. formatdate(timeval, localtime, usegmt): dt = datetime.datetime.fromtimestamp(timeval, datetime.timezone.utc), with time.time() for None; the result is format_datetime(dt.astimezone(), False) if localtime is true, format_datetime(dt, usegmt) if usegmt is, else format_datetime(dt.replace(tzinfo=None), usegmt). format_datetime(dt, usegmt): now = dt.timetuple(); if usegmt is true ValueError('usegmt option requires a UTC datetime') if dt.tzinfo is None or != datetime.timezone.utc, else the zone 'GMT'; if it is false the zone '-0000' if dt.tzinfo is None, else dt.strftime('%z'); then _format_timetuple_and_zone(now, zone). localtime(dt): dt.astimezone(), with datetime.datetime.now() for None. Every exception goes out."
    source := "Lib/email/utils.py:230-237, 239-266, 268-284, 482-493", status := .proven
    prop := ``Em.UtilDateBody, thm := some ``Em.utilDateBody_proven
    notes := utScope ++ "The clock and datetime are calls of any objects." },
  { id := "emailutils-msgid-any", pyFile := "Lib/email/utils.py", pyFns := ["make_msgid"]
    statement := "make_msgid(idstring, domain): in this order int(time.time() * 100), os.getpid(), random.getrandbits(64), '.' + idstring ('' for None), socket.getfqdn() if domain is None, and then '<%d.%d.%d%s@%s>' % of the five. Every exception goes out."
    source := "Lib/email/utils.py:287-312", status := .proven
    prop := ``Em.UtilMsgidBody, thm := some ``Em.utilMsgidBody_proven
    notes := utScope ++ "The clock, the process id, the random source and the name of the host are calls that can give any object." },
  { id := "emailutils-todatetime-any", pyFile := "Lib/email/utils.py", pyFns := ["parsedate_to_datetime"]
    statement := "parsedate_to_datetime(data): p = _parsedate_tz(data); ValueError('Invalid date value or format \"%s\"' % str(data)) if it is None. *dtuple, tz = p; the result is datetime.datetime(*dtuple[:6]) if tz is None, else datetime.datetime(*dtuple[:6], tzinfo=datetime.timezone(datetime.timedelta(seconds=tz))). An OverflowError of these becomes the same ValueError; every other exception goes out."
    source := "Lib/email/utils.py:315-326", status := .proven
    prop := ``Em.UtilToDateBody, thm := some ``Em.utilToDateBody_proven
    notes := utScope ++ "The assignment to *dtuple, tz is one operation, which can raise." },
  { id := "emailutils-rfc2231-any", pyFile := "Lib/email/utils.py", pyFns := ["decode_rfc2231", "encode_rfc2231", "collapse_rfc2231_value"]
    statement := "decode_rfc2231(s): parts = s.split(\"'\", 2); (None, None, s) if len(parts) <= 2, else parts. encode_rfc2231(s, charset, language): q = urllib.parse.quote(s, safe='', encoding=charset or 'ascii'); q if both are None, else \"%s'%s'%s\" % (charset, language, q) with '' for a language that is None. collapse_rfc2231_value(value, errors, fallback_charset): unquote(value) if value is no tuple or len(value) != 3. Else charset, language, text = value; charset is fallback_charset for None; rawbytes = bytes(text, 'raw-unicode-escape'); codecs.lookup(charset), then str(rawbytes, charset, errors), and unquote(text) if either raised LookupError. Every other exception goes out."
    source := "Lib/email/utils.py:372-377, 380-392, 452-473", status := .proven
    prop := ``Em.Util2231Body, thm := some ``Em.util2231Body_proven
    notes := utScope ++ "Body of 3.15.2, with codecs.lookup (:469). Only LookupError is caught, so the ValueError of codecs.lookup for a charset with a NUL goes out; upstream holds that to be right (python/cpython#134156)." },
  { id := "emailutils-params-any", pyFile := "Lib/email/utils.py", pyFns := ["decode_params"]
    statement := "decode_params(params): the result begins with params[0]. For each name, value of params[1:]: encoded = name.endswith('*'), value = unquote(value), and the match of rfc2231_continuation: without one (name, '\"%s\"' % quote(value)) is added to the result, with one (num, value, encoded), num an int or None, to the list of the name in a dict. Then for the names of the dict in their order: with a 0 among the numbers the entries with None are left out, without one None counts as 0; they are sorted by number; an encoded value is urllib.parse.unquote(s, encoding='latin-1'); value = quote(''.join(values)); (name, '\"%s\"' % value) is added, or, if one was encoded, (name, (charset, language, '\"%s\"' % value)) of decode_rfc2231(value). The steps give every operation in order; every exception goes out."
    source := "Lib/email/utils.py:398-450", status := .proven
    prop := ``Em.UtilParamsBody, thm := some ``Em.utilParamsBody_proven
    notes := utScope ++ "The sort with key=lambda x: x[0] is one operation. Exceptions that go out are the IndexError of params[0] for an empty list (:403) and the ValueError of int(num) for more than 4300 digits (:415)." },
  { id := "emailutils-pair-law", pyFile := "Lib/email/utils.py", pyFns := ["formataddr", "parseaddr", "_iter_escaped_chars", "_strip_quoted_realnames", "_check_parenthesis", "_pre_parse_validation", "_post_parse_validation"]
    statement := "For every ASCII str name and every address local@domain of two dot-atoms, parseaddr(formataddr((name, address)), strict=s), for both values of s, is (name, address) if name has one of the characters ][\\()<>@,:;\". and no CR, and (' '.join(words), address) if it has none of them, where words are the parts of name between blanks, tabs, CR and LF. So the pair comes back for every name with such a character, and of the others exactly for those that are their words with single blanks between them."
    source := "docstring of formataddr at Lib/email/utils.py:73-75 ('The inverse of parseaddr()'); RFC 5322, sections 3.2.3, 3.2.4 and 3.4", status := .proven
    prop := ``Em.PairLaw, thm := some ``Em.pairLaw_proven
    notes := utReal ++ "Em/PairRun.lean, PairAddr.lean, PairLaw.lean. An atom has no character of ()<>@,:;.\\\"[] and no white space; control characters are allowed. Not in the law: a name that needs quotes and has a CR (getdelimited ends a quoted string at a CR, Lib/email/_parseaddr.py:449-451), a name that is not ASCII (an encoded word, which parseaddr leaves encoded), and an address with a quoted local part, a domain literal or no @." },
  { id := "emailutils-unquote-law", pyFile := "Lib/email/utils.py", pyFns := ["unquote"]
    statement := "For every str t, unquote('\"' + quote(t) + '\"') == t, where quote is that of Lib/email/_parseaddr.py, and unquote('<' + t + '>') == t."
    source := "docstrings at Lib/email/utils.py:361 and Lib/email/_parseaddr.py:206-211", status := .proven
    prop := ``Em.UnquoteLaw, thm := some ``Em.unquoteLaw_proven
    notes := utReal ++ "Em/UtilLaw.lean. str.replace is the real one, from left to right without overlap." },
  { id := "emailutils-date-law", pyFile := "Lib/email/utils.py", pyFns := ["_format_timetuple_and_zone"]
    statement := "For every year from 100 to 9999, month 1 to 12, day of the week 0 to 6, day, hour, minute and second from 0 to 99, and every zone '+hhmm', '-hhmm' or of the names of RFC 5322, _parsedate_tz(_format_timetuple_and_zone((y, m, d, hh, mm, ss, w, _, _), zone)) == [y, m, d, hh, mm, ss, 0, 1, -1, offset]: the numbers come back, with the offset of the zone, None for '-0000'."
    source := "RFC 5322, section 3.3; docstrings at Lib/email/utils.py:240-242 and Lib/email/_parseaddr.py:58-66", status := .proven
    prop := ``Em.DateRound, thm := some ``Em.dateRound_proven
    notes := utReal ++ "Em/UtilLaw.lean, with DateLaw of Em/DateLaw.lean for the reading. A year below 100 is left out: the parser adds a century." }
]

end PyLean.TextLibs
