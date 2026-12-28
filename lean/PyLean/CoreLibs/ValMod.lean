import PyLean.Registry
import PyLean.CoreLibs.ValMod.RequestWrong
import PyLean.CoreLibs.ValMod.DateWrong
import PyLean.CoreLibs.ValMod.DateValues
import PyLean.CoreLibs.ValMod.PolicyLaws
import PyLean.CoreLibs.ValMod.Marks
import PyLean.CoreLibs.ValMod.SmallLaws
import PyLean.CoreLibs.ValMod.WebLaws
import PyLean.CoreLibs.ValMod.Web2Laws
import PyLean.CoreLibs.ValMod.More

/-! Registry entries of the statements about actual values -/

namespace PyLean.CoreLibs.ValMod

open PyLean.Registry

def entries : List Entry := [
  { id := "values-cookiejar-hosts"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["is_HDN", "domain_match", "liberal_is_HDN", "user_domain_match", "reach"]
    statement := "For all texts: is_HDN is True exactly for a text that is not empty, neither starts nor ends with a dot and does not end in a dot and digits; domain_match(A, B) is True exactly if they are equal without regard to case, or B is a dot and a host name, A is a host name, and B stands in A after at least one character (not only at the end of A); user_domain_match is True exactly if they are equal without regard to case, or neither ends in a dot and digits, B begins with a dot and A ends with B; liberal_is_HDN is True exactly for a text that does not end in a dot and digits; and reach(h) is .b exactly for a host name h = a.b with no dot in a, where b has a dot or is local, else h."
    source := "Lib/http/cookiejar.py:537-550, 552-589, 591-599, 601-619, 693-726"
    status := .proven, prop := ``HostValues, thm := some ``hostValues_proven
    notes := "Texts are lists of code points of any length; lower() and upper() are the Unicode ones of the project. The regular expression IPV4_RE is a direct matcher, compared with re by the test. A note, not developed: domain_match finds B with rfind and does not test that it is at the end of A (lines 581-584); the statement says what the code does. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/HostLaws.lean, ValMod/RequestWrong.lean." },
  { id := "values-cookiejar-request"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["strip_quotes", "unmatched", "uppercase_escaped_char", "escape_path", "request_host", "eff_request_host", "request_path", "request_port", "is_third_party"]
    statement := "For all actual requests (a URL, a host and an origin that are texts) and all texts: the text without one pair of quotes, or without a first or last quote, as the code has it; the text of a match without the matched part; an escape in capitals; the path with every byte of its UTF-8 form that is not safe as %XX and its escapes in capitals; the host of the URL or of the Host header without the port, in lower case; with .local added if it has no dot; the path with a slash at its start; the port after the first colon if int() takes it, None if not, and 80 without a colon; and whether the host does not match the reach of the origin."
    source := "Lib/http/cookiejar.py:461-466, 340-343, 677-678, 679-691, 622-636, 638-647, 649-657, 659-671, 728-742"
    status := .proven, prop := ``RequestValues, thm := some ``requestValues_proven
    notes := "Texts are lists of code points of any length; lower() and upper() are the Unicode ones of the project. Assumed: unicodedata.normalize (NFKC) and ipaddress.ip_address are any functions, as urllib.parse uses them only to refuse a host. A path with surrogates raises UnicodeEncodeError (stated for escape_path; request_path is stated for a path without them). Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/HostLaws.lean, ValMod/RequestWrong.lean." },
  { id := "values-cookiejar-dates"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["_timegm", "time2isoz", "time2netscape", "offset_from_tz_string", "_str2time", "http2time", "iso2time"]
    statement := "For actual numbers and texts: _timegm gives the seconds since 1970 of a date by the calendar of the project, or None out of the ranges that it tests; time2isoz and time2netscape give the text of the one date and time that has this number of seconds; offset_from_tz_string follows a grammar of zones; _str2time, http2time and iso2time give the number n exactly if the parts of the text say n, and else None. Says is a relation: a month by its name in any case or its number, a day and a time in their ranges, a zone, and the year that is meant: YearMeant has it as the year written if that is from 1000 on, and for a smaller one by the distance from the present year (a year of two digits is the one within 50 years that ends with them; 500 gives 2400 in 2026). Laws: http2time and iso2time give back t for the texts that time2netscape and time2isoz make of any t from 1970 to the year 9999, and http2time for the RFC form of it."
    source := "Lib/http/cookiejar.py:82-88, 95-112, 114-131, 137-149, 151-205, 233-287, 307-334"
    status := .proven, prop := ``DateValues, thm := some ``dateValues_proven
    notes := "Assumed: the present year is any from 0 to 9000; the present time is a whole number of seconds; the years written are 1 to 9999; the texts of http2time have at most 4300 characters (the limit of int()); in _str2time the numbers are texts of ASCII digits. iso2time is stated for texts without a fraction in the seconds; what happens with one is the entry values-cookiejar-iso-no-error. The regular expressions are direct matchers, compared with re by the test. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/DateValues.lean, ValMod/DateWrong.lean, ValMod/DateLaws.lean." },
  { id := "values-cookiejar-policy"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["DefaultCookiePolicy.is_blocked", "DefaultCookiePolicy.is_not_allowed", "DefaultCookiePolicy.set_ok_version", "DefaultCookiePolicy.set_ok_verifiability", "DefaultCookiePolicy.set_ok_name", "DefaultCookiePolicy.set_ok_path", "DefaultCookiePolicy.set_ok_port", "DefaultCookiePolicy.return_ok_version", "DefaultCookiePolicy.return_ok_verifiability", "DefaultCookiePolicy.return_ok_port", "DefaultCookiePolicy.return_ok_domain", "DefaultCookiePolicy.domain_return_ok", "DefaultCookiePolicy.path_return_ok"]
    statement := "For all settings of the policy, all cookies and all requests with actual texts and numbers, the answer is True exactly if a condition holds that is stated without the steps: a domain of the list matches; the version is one that the settings accept; a request that is unverifiable and for a third party is refused exactly if the setting for the version of the cookie asks for that; the name does not start with $ in a Netscape cookie under the strict setting; the path of the cookie is the path of the request or a start of it that ends at a slash; the port of the request is one of the items of the list of ports; the domain rules of the return of a cookie."
    source := "Lib/http/cookiejar.py:928-932, 943-949, 970-989, 991-1001, 1003-1010, 1012-1021, 1086-1105, 1125-1135, 1137-1147, 1161-1173, 1175-1200, 1202-1226, 1228-1239"
    status := .proven, prop := ``PolicyValues, thm := some ``policyValues_proven
    notes := "Assumed: unicodedata.normalize (NFKC) and ipaddress.ip_address are any functions, as urllib.parse uses them only to refuse a host. Assumed: the version of the cookie is not None where the method compares it (the entry says where), the path has no surrogates, and the log is not looked at. The host of the URL of the request is one that urllib.parse accepts (else it raises ValueError) in the verifiability, path and domain methods. set_ok_port is stated for every cookie that Cookie() can make: with port None, port_specified is False (Cookie.__init__ raises ValueError for the other case, cookiejar.py:778-779), and the answer is True. The texts of the log are not stated. set_ok_verifiability and return_ok_verifiability have the same body but for the log and share their wrong functions. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/PolicyLaws.lean." },
  { id := "values-cookiejar-cookie-text"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["Cookie.__str__"]
    statement := "For all texts: str(cookie) is <Cookie name=value for domain:port/path>, where =value is left out if the value is None, and :port if the port is None."
    source := "Lib/http/cookiejar.py:818-826"
    status := .proven, prop := ``Web.CookieText, thm := some ``Web.cookieText_proven
    notes := "The body has one description only: an equation on texts. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Web2.lean, ValMod/Web2Laws.lean." },
  { id := "values-robots-rules"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["RuleLine.applies_to", "RuleLine.__str__", "Entry.applies_to"]
    statement := "For all rules and paths: applies_to gives 1 more than the length of the longest text at the start of the path that fits the pattern, where fits is a relation (a star is any text, any other character itself), of the whole path only for a rule with $, and 0 if none fits; the text of a rule is Allow or Disallow, a colon, a space, the path, and $ for a rule with one; and an entry applies to an agent exactly if one of its names other than * is, in lower case, part of the name of the agent before its slash, in lower case."
    source := "Lib/urllib/robotparser.py:253-267, 269-271, 299-310"
    status := .proven, prop := ``Web.RobotValues, thm := some ``Web.robotValues_proven
    notes := "For the agent None, Entry.applies_to is True exactly if * is one of the names. Assumed: the pattern is what translate_pattern makes, so the regular expression is a direct matcher, compared with re by the test. Texts are lists of code points of any length; lower() and upper() are the Unicode ones of the project. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/WebLaws.lean." },
  { id := "values-robots-agent"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["RobotFileParser._find_entry", "RobotFileParser.crawl_delay", "RobotFileParser.request_rate"]
    statement := "For all groups of a file (names and entries in the order of the file) and all agents: the entry is that of the whole name in lower case, else the first whose names it holds, else that of *, else None; the delay and the rate are those of this entry, and None without one or if no file was read."
    source := "Lib/urllib/robotparser.py:166-173, 202-208, 210-216"
    status := .proven, prop := ``Web.AgentValues, thm := some ``Web.agentValues_proven
    notes := "Assumed: mtime() gives the time that was kept, 0 for none; the delay and the rate of an entry are any values. Texts are lists of code points of any length; lower() and upper() are the Unicode ones of the project. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Web2.lean, ValMod/Web2Laws.lean." },
  { id := "values-urlrequest-passwords"
    pyFile := "Lib/urllib/request.py"
    pyFns := ["HTTPPasswordMgr.is_suburi", "HTTPPasswordMgr._is_suburi_with_scheme", "HTTPPasswordMgr.reduce_uri", "HTTPPasswordMgr._reduce_uri_with_scheme"]
    statement := "For all texts: is_suburi is True exactly if the hosts are the same and the path is the same or below it (a slash follows); with schemes also if these agree or one of them is None; and reduce_uri gives the scheme, the host with the port 80 or 443 of http or https added if it has none and that is asked for, and the path, / if it is empty, or takes the text for a host if it is no URL with a host."
    source := "Lib/urllib/request.py:866-878, 860-864, 832-853, 855-858"
    status := .proven, prop := ``Web.PasswordValues, thm := some ``Web.passwordValues_proven
    notes := "Assumed: unicodedata.normalize (NFKC) and ipaddress.ip_address are any functions, as urllib.parse uses them only to refuse a host. The splits are the ones of the project's model of urllib.parse. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Web.lean, ValMod/WebLaws.lean." },
  { id := "values-urlrequest-headers"
    pyFile := "Lib/urllib/request.py"
    pyFns := ["Request.has_header", "Request.get_header", "Request.header_items"]
    statement := "For all dicts of headers: has_header is True exactly if one of the two dicts has the name as it is written; get_header gives the value of the first, else that of the unredirected ones, else the default; header_items has every name once, with the value of the first dict before that of the other."
    source := "Lib/urllib/request.py:377-379, 381-384, 390-392"
    status := .proven, prop := ``Web.HeaderValues, thm := some ``Web.headerValues_proven
    notes := "Assumed: the names and values are texts, and a dict has a name once. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Web.lean, ValMod/WebLaws.lean." },
  { id := "values-urlrequest-http-list"
    pyFile := "Lib/urllib/request.py"
    pyFns := ["parse_http_list"]
    statement := "Every text is a list by a grammar (items with commas between them; an item has characters and quoted parts; in a quoted part a comma is no end, and a backslash gives the character after it), and parse_http_list gives its items without the white space around them; so they are the same for every reading by the grammar. An empty item at the end is left out."
    source := "Lib/urllib/request.py:1423-1464"
    status := .proven, prop := ``Web.HttpListValues, thm := some ``Web.httpListValues_proven
    notes := "A quoted part that is not closed goes to the end of the text, as the grammar says. Strip() is the Unicode one of the project. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/HttpList.lean, ValMod/Web2Laws.lean." },
  { id := "values-urlrequest-parse"
    pyFile := "Lib/urllib/request.py"
    pyFns := ["Request._parse"]
    statement := "For every URL: the type is the text before the first colon, in lower case, if it is not empty and has no slash, else ValueError with the text of the URL; the host is what stands between // and the next slash, question mark or number sign, unquoted, and None without //; the selector is the rest, with a slash at its start after a host."
    source := "Lib/urllib/request.py:342-348"
    status := .proven, prop := ``More.MoreValues, thm := some ``More.moreValues_proven
    notes := "Assumed: repr() of the URL in the message is any function. _splittype and _splithost are direct matchers, compared with the real ones by the test; unquote is the project's model (TextLibs/UrlModel.lean). A URL that the constructor has unwrapped and freed of its fragment is what _parse sees; that is not this entry. The same proposition has the statements of threading and headerregistry. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/More.lean." },
  { id := "values-email-addresses"
    pyFile := "Lib/email/headerregistry.py"
    pyFns := ["Address.addr_spec", "Address.__str__", "Address.__eq__", "Group.__str__", "Group.__eq__"]
    statement := "For all texts: the address is the username, quoted exactly if it has a character that ends a dot atom, then @ and the domain; without a domain the username alone, and <> if that is empty too; the text of an Address has the display name, quoted if it has a special character, and the address in angle brackets; that of a Group its addresses with a comma between them, or the one address for a group without a name; and == compares the parts, and gives NotImplemented for another class."
    source := "Lib/email/headerregistry.py:67-78, 85-92, 94-99, 135-143, 145-149"
    status := .proven, prop := ``Sm.MailValues, thm := some ``Sm.mailValues_proven
    notes := "The addresses of a Group stand after its name, quoted in the same way, and a colon, and before a semicolon; for the name None with no address or with several the text None stands there. Assumed: the fields are texts (the name of a Group a text or None) and the addresses are Address objects, as the constructor leaves them. The quoting is stated by what it shows: the quotes around the text with a backslash before each quote and backslash. The same proposition has the statements of email.header and email.charset. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Mail.lean, ValMod/SmallLaws.lean." },
  { id := "values-email-header-addresses"
    pyFile := "Lib/email/headerregistry.py"
    pyFns := ["AddressHeader.addresses"]
    statement := "For all groups: the tuple of the addresses of all groups in their order; it is kept, and the next time the kept tuple is given and nothing changes."
    source := "Lib/email/headerregistry.py:373-377"
    status := .proven, prop := ``More.MoreValues, thm := some ``More.moreValues_proven
    notes := "Assumed: the groups are Group objects with tuples of Address objects. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/More.lean." },
  { id := "values-email-header-parts"
    pyFile := "Lib/email/header.py"
    pyFns := ["Header._nonctext", "_Accumulator.__len__", "_Accumulator.__str__", "_Accumulator.is_onlyws"]
    statement := "For all actual parts of an accumulator: its text is the parts one after the other, its length the sum of their lengths and the initial size, is_onlyws is True exactly if the initial size is 0 and the text has nothing but white space, or is empty; and _nonctext is True exactly for white space, a parenthesis and a backslash."
    source := "Lib/email/header.py:313-316, 564-566, 568-570, 578-579"
    status := .proven, prop := ``Sm.MailValues, thm := some ``Sm.mailValues_proven
    notes := "Assumed: _nonctext is given one character, as Header.encode does; the parts are pairs of texts. Texts are lists of code points of any length; lower() and upper() are the Unicode ones of the project. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Mail.lean, ValMod/SmallLaws.lean." },
  { id := "values-email-charset-eq"
    pyFile := "Lib/email/charset.py"
    pyFns := ["Charset.__eq__"]
    statement := "For all names: a Charset is equal to a text or a Charset exactly if the names in lower case are equal."
    source := "Lib/email/charset.py:286-287"
    status := .proven, prop := ``Sm.MailValues, thm := some ``Sm.mailValues_proven
    notes := "Assumed: the other object is a text or a Charset. Texts are lists of code points of any length; lower() and upper() are the Unicode ones of the project. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Mail.lean, ValMod/SmallLaws.lean." },
  { id := "values-email-audio"
    pyFile := "Lib/email/mime/audio.py"
    pyFns := ["_aiff", "_au", "_wav"]
    statement := "For all bytes: the name of the format exactly if the bytes have its marks at their places (FORM and AIFF or AIFC at 8; .snd; RIFF, WAVE at 8 and \"fmt \" at 12), else None."
    source := "Lib/email/mime/audio.py:74-80, 84-88, 92-97"
    status := .proven, prop := ``MarkValues, thm := some ``markValues_proven
    notes := "The marks are stated as parts of the data, by what stands before them. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Marks.lean." },
  { id := "values-email-image"
    pyFile := "Lib/email/mime/image.py"
    pyFns := ["_jpeg", "_png", "_gif", "_tiff", "_rgb", "_pbm", "_pgm", "_ppm", "_rast", "_xbm", "_bmp", "_webp", "_exr"]
    statement := "For all bytes: the name of the format exactly if the bytes have its marks at their places, else None."
    source := "Lib/email/mime/image.py:64-69, 73-75, 79-82, 86-89, 93-96, 100-104, 108-112, 116-120, 124-127, 131-134, 138-140, 144-146, 150-152"
    status := .proven, prop := ``MarkValues, thm := some ``markValues_proven
    notes := "The marks are stated as parts of the data, by what stands before them. The same proposition has the three functions of audio.py. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Marks.lean." },
  { id := "values-subprocess"
    pyFile := "Lib/subprocess.py"
    pyFns := ["CalledProcessError.__str__", "_translate_newlines", "_optim_args_from_interpreter_flags", "CompletedProcess.__repr__", "getstatusoutput", "getoutput", "Popen.__repr__", "Popen._translate_newlines"]
    statement := "For actual values: the decoded text with every CR LF and every CR as one LF, or the exception of the decoder; -O as often as the flag says; the output without one line feed at its end, with the status, 0 for success; the texts of the error (with the name of the signal if there is one), of the completed process (stdout and stderr only if they are not None) and of a Popen, cut to 80 characters as the code does."
    source := "Lib/subprocess.py:145-155, 401-404, 411-418, 608-615, 770-800, 802-812, 1251-1258, 1272-1274"
    status := .proven, prop := ``Sm.SubprocValues, thm := some ``Sm.subprocValues_proven
    notes := "Assumed: the decoder, repr(), the names of the signals and the output of the command are any functions, so the steps inside them are not stated. The returncode of the CalledProcessError is an integer. The command of getstatusoutput and getoutput gives its output or a CalledProcessError; any other exception passes on, which the entry of steps states. The class of the Popen has the name Popen. The two _translate_newlines have the same result and share their wrong functions. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Small.lean, ValMod/SmallLaws.lean." },
  { id := "values-threading"
    pyFile := "Lib/threading.py"
    pyFns := ["active_count", "_enumerate", "enumerate"]
    statement := "For all dicts of active and of starting threads: the sum of their lengths, and the list of the active ones followed by the starting ones."
    source := "Lib/threading.py:1630-1640, 1653-1655, 1657-1666"
    status := .proven, prop := ``Sm.ThreadValues, thm := some ``Sm.threadValues_proven
    notes := "The lock is taken and released, which the entry of steps states. The two lists have the same result and share their wrong functions. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Small.lean, ValMod/SmallLaws.lean." },
  { id := "values-thread-repr"
    pyFile := "Lib/threading.py"
    pyFns := ["Thread.__repr__"]
    statement := "For all threads: <class(name, state)>, with the state stopped if the handle is done, else started if the event is set, else initial, then daemon for a daemon and the number if it has one; AssertionError with its text before the constructor ran."
    source := "Lib/threading.py:1099-1110"
    status := .proven, prop := ``More.MoreValues, thm := some ``More.moreValues_proven
    notes := "Assumed: the name is a text and the number an integer. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/More.lean." },
  { id := "values-thread-pool"
    pyFile := "Lib/concurrent/futures/thread.py"
    pyFns := ["ThreadPoolExecutor.__init__"]
    statement := "For all numbers: the number of workers is the one given, else the least of 32 and 4 more than the CPU count, which is 1 if it is unknown; ValueError exactly if it is not above 0; the prefix of the names is the one given, else ThreadPoolExecutor-n with the next number of the counter."
    source := "Lib/concurrent/futures/thread.py:161-197"
    status := .proven, prop := ``Sm.ThreadValues, thm := some ``Sm.threadValues_proven
    notes := "Assumed: max_workers is an integer or None. The other attributes are those of the entry of steps. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py). Three wrong functions for each function, which give another result for actual values, are refuted. Lean: ValMod/Small.lean, ValMod/SmallLaws.lean." },
  { id := "values-cookiejar-iso-no-error"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["iso2time"]
    statement := "Every text gives a number or None: False for seconds with a fraction, which ISO_DATE_RE takes and int() does not."
    source := "Lib/http/cookiejar.py:307-334; the docstring of http2time says that None is returned for a format that is not recognized"
    status := .refuted, prop := ``IsoNoError, thm := some ``isoNoError_refuted, bug := some "corelibs-cookiejar-iso2time-fraction" },
  { id := "values-cookiejar-http-no-error"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["http2time"]
    statement := "Every text of at most 4300 characters gives a number or None: False for the strict form with a month that is none."
    source := "Lib/http/cookiejar.py:233-287; the docstring of http2time says that None is returned for a format that is not recognized"
    status := .refuted, prop := ``HttpNoError, thm := some ``httpNoError_refuted, bug := some "corelibs-cookiejar-http2time-month" } ]

end PyLean.CoreLibs.ValMod
