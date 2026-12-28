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
import PyLean.CoreLibs.ValMod.RobotsLaws
import PyLean.CoreLibs.ValMod.CkLaws3
import PyLean.CoreLibs.ValMod.LinesLaws
import PyLean.CoreLibs.ValMod.SetHandler
import PyLean.CoreLibs.ValMod.MgEntries
import PyLean.CoreLibs.ValMod.InWrong
import PyLean.CoreLibs.ValMod.UqProxyWrong
import PyLean.CoreLibs.ValMod.UqAuthWrong
import PyLean.CoreLibs.ValMod.UqReqWrong
import PyLean.CoreLibs.ValMod.UqOpenWrong
import PyLean.CoreLibs.ValMod.UqPathWrong
import PyLean.CoreLibs.ValMod.UqRedirWrong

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
  { id := "values-cookiejar-words"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["split_header_words", "join_header_words", "parse_ns_headers"]
    statement := "For all lists of texts: split_header_words gives the pairs that a grammar of items (a name, a name with a value, a name with a value in quotes, a comma, other signs) reads in each text, one list for each stretch between commas that has a pair; every text has exactly one reading. join_header_words writes the lists that are not empty, joined by a comma and a blank, a value in quotes and with backslashes unless it has only the signs of a token; split_header_words reads the lists back, for all values, if the names are not empty and have no blank, =, ; or comma. parse_ns_headers cuts each text at every ;, and gives name and value of each part without blanks at the ends, the known names in lower case, the version without quotes, for expires the time of http2time, and version 0 if none is said; a text whose first part has no name gives nothing. The exception of http2time for a month that is none goes on."
    source := "Lib/http/cookiejar.py:349-432, 436-459, 468-533"
    status := .proven, prop := ``Ja.WordValues, thm := some ``Ja.wordValues_proven
    notes := "Texts are lists of code points of any length. The pairs that are joined are tuples of a text and a text or None. The four regular expressions of split_header_words and that of join_header_words are direct matchers, compared with re by the test. http2time is its own body; for texts of at most 4300 characters its time is that of values-cookiejar-dates; the present year is any from 0 to 9000. The fuel is longer than the lists and the texts. Tested against CPython 3.15.2 on real cookies, jars and files (difftest/corelibs_values.py --area jar). Four wrong functions for each are refuted. Lean: ValMod/Words.lean, Words2.lean, Words3.lean, CkLaws.lean." },
  { id := "values-cookiejar-jar"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["deepvalues", "CookieJar.__iter__", "CookieJar.__len__", "CookieJar.__repr__", "CookieJar.__str__", "Cookie.__repr__", "CookieJar._cookies_for_domain", "CookieJar._cookies_for_request"]
    statement := "For all dicts of dicts of any depth deepvalues gives the values that are no dicts, from the left. For all jars: iteration gives all cookies by domain, path and name in the order of the dicts, len their number, repr and str the name of the class and the texts of all cookies between brackets. The repr of a cookie is the name of its class and its fifteen arguments, rest and rfc2109, each with its name and the repr of its value. For all answers of a policy: the cookies for a request are those of the jar whose domain, whose path and which themselves the policy lets through, in the order of the jar; those for one domain are the same of that domain; for a domain that is not in the jar it is an empty list if the policy refuses it, and a KeyError otherwise."
    source := "Lib/http/cookiejar.py:1241-1253, 1769-1770, 1772-1776, 1778-1781, 1783-1786, 828-840, 1286-1302, 1304-1309"
    status := .proven, prop := ``Ja.JarValues, thm := some ``Ja.jarValues_proven
    notes := "Assumed: the keys of the jar are texts, and those of one dict are different (for the cookies for a request); a cookie has no attribute items; its attributes are any values; repr of a value is any function, and str of a cookie is any function that gives a text; the three methods of the policy answer True or False without an exception and without a change of the jar. The generator of deepvalues is the list of what it gives, so a change of the jar during the iteration is not described. Tested against CPython 3.15.2 on real cookies, jars and files (difftest/corelibs_values.py --area jar). At least three wrong functions for each are refuted. Lean: ValMod/CkJar.lean, CkJar2.lean, CkLaws2.lean." },
  { id := "values-cookiejar-files"
    pyFile := "Lib/http/cookiejar.py"
    pyFns := ["CookieJar._cookie_attrs", "lwp_cookie_str", "LWPCookieJar.as_lwp_str", "MozillaCookieJar.save"]
    statement := "For all cookies: _cookie_attrs puts those with longer paths first, keeps the order of the others, and gives $Version of the first one if it is above 0, then for each cookie its name and value and, above version 0, the path, the domain (without the dot that the server did not write) and the port as they were given. lwp_cookie_str writes the name, the value and the attributes as header words, false and missing ones left out, the others by their names in order, and split_header_words reads these pairs back if the names are tokens; as_lwp_str writes one line for each cookie that is neither to be discarded nor expired, or that the two flags let through. MozillaCookieJar.save leaves in the file with the given name, or else that of the jar, the head and one line for each such cookie, and closes it; without a name it raises ValueError and opens nothing. The lines, cut at line ends and tabs, are again the seven fields of each cookie if no field has a tab or a line end."
    source := "Lib/http/cookiejar.py:1311-1368, 1847-1873, 1888-1902, 2099-2138"
    status := .proven, prop := ``Ja.FileValues, thm := some ``Ja.fileValues_proven
    notes := "Texts are lists of code points of any length. Assumed of a cookie: version is an int, expires None or an int, the flags True or False (but rfc2109 is False and the class is Cookie itself in the statement; the four functions read neither), name, domain and path texts, the others a text or None, as Cookie() makes them; the names in rest are different, and for the LWP lines the expiry is in the years 1 to 9999. The present time is a whole number of seconds. The file is its name and what was written to it; opening and writing do not fail; that os.open is asked for O_CREAT, O_WRONLY, O_TRUNC and the mode 0600 is part of the model. A cookie with expiry 0 is written by lwp_cookie_str without one. That a Mozilla file saved and loaded gives equal cookies (version 0, no port, comment or path_specified, discard exactly without an expiry, expiry not 0, no tab or line end, domain_specified and domain_initial_dot as the domain says) is only tested, as _really_load is not described here. Tested against CPython 3.15.2 on real cookies, jars and files (difftest/corelibs_values.py --area jar). At least four wrong functions for each are refuted. Lean: ValMod/CkLine.lean, CkLwp.lean, CkSave.lean, CkLaws3.lean." },
  { id := "values-email-names"
    pyFile := "Lib/email/_policybase.py"
    pyFns := ["validate_header_name", "Compat32.header_source_parse"]
    statement := "validate_header_name accepts exactly the texts that are at least one character from ! to ~, none of them a colon, and the same with one LF at the end; every other text is a ValueError with its repr. header_source_parse, for all first lines and all lists of further lines: The name is the text before the first colon of the first line, unchanged. The value is the one text that is left of the rest of all lines, joined, without the blanks, tabs, CR and LF before it and the CR and LF after it. A first line without a colon is the ValueError of an unpacking of one item."
    source := "Lib/email/_policybase.py:21-25, 310-320"
    status := .proven, prop := ``Hl.LineValues, thm := some ``Hl.lineValues_proven
    notes := "Texts are lists of code points of any length. The regular expression is a direct matcher, compared with re by the test. One proposition (Hl.LineValues) holds the statements for the five functions of the entries values-email-names, values-email-policy and values-email-lines. repr is any function. That a name with a LF at its end is accepted comes from the $ of the expression, _policybase.py:19. For no line at all the function raises IndexError, which is only tested. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py --area email). Four wrong functions for each are refuted. Lean: ValMod/Lines.lean, LinesLaws.lean." },
  { id := "values-email-policy"
    pyFile := "Lib/email/policy.py"
    pyFns := ["EmailPolicy.header_source_parse", "EmailPolicy.header_fetch_parse"]
    statement := "header_source_parse, for all first lines and all lists of further lines: The name is the text before the first colon of the first line, unchanged. The value is the one text that is left of the rest of all lines, joined, without the blanks, tabs, CR and LF before it and the CR and LF after it. A first line without a colon is the ValueError of an unpacking of one item. header_fetch_parse gives for every text what the header factory gives for the name and the text without any CR or LF, and an object with an attribute name as it is."
    source := "Lib/email/policy.py:124-135, 157-170"
    status := .proven, prop := ``Hl.LineValues, thm := some ``Hl.lineValues_proven
    notes := "Texts are lists of code points of any length. The regular expression is a direct matcher, compared with re by the test. One proposition (Hl.LineValues) holds the statements for the five functions of the entries values-email-names, values-email-policy and values-email-lines. The factory is any function of the name and the text, which may raise. The bodies of the two header_source_parse are the same statements, so they have one model. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py --area email). Four wrong functions for each are refuted. Lean: ValMod/Lines.lean, LinesLaws.lean." },
  { id := "values-email-lines"
    pyFile := "Lib/email/generator.py"
    pyFns := ["Generator._write_lines"]
    statement := "For all texts: after what the file has, the text is written with the separator of the generator in the place of each of its line ends (CR LF, CR or LF) and nothing else changed; there is only one such text."
    source := "Lib/email/generator.py:151-160"
    status := .proven, prop := ``Hl.LineValues, thm := some ``Hl.lineValues_proven
    notes := "Texts are lists of code points of any length. The regular expression is a direct matcher, compared with re by the test. One proposition (Hl.LineValues) holds the statements for the five functions of the entries values-email-names, values-email-policy and values-email-lines. The file is its text and write does not fail; write is that of Generator, which adds a text. The separator _NL is any text. Tested against CPython 3.15.2 on real arguments (difftest/corelibs_values.py --area email). Four wrong functions for each are refuted. Lean: ValMod/Lines.lean, LinesLaws.lean." },
  { id := "values-email-set-handler"
    pyFile := "Lib/email/contentmanager.py"
    pyFns := ["ContentManager._find_set_handler"]
    statement := "For all registries and all classes of an object: the handler of the first key that is in the registry, where the keys are, for each class of the __mro__ in order, the class, its module and qualname joined by a dot (the qualname alone for an empty module), its qualname and its name, and at last None. If none is there, a KeyError with the full path of the class of the object itself."
    source := "Lib/email/contentmanager.py:40-59"
    status := .proven, prop := ``Hl.FindValues, thm := some ``Hl.findValues_proven
    notes := "Assumed: the __mro__ has at least one class; __module__, __qualname__ and __name__ are texts (a class without __module__ counts as one with an empty one); classes are compared by identity, keys are classes, texts or None, and handlers are any objects. Tested against CPython 3.15.2 on real classes (difftest/corelibs_values.py --area email). Four wrong functions are refuted. Lean: ValMod/SetHandler.lean." },
  { id := "values-email-append-doc"
    pyFile := "Lib/email/_policybase.py"
    pyFns := ["_append_doc"]
    statement := "For all texts: the first without its last line (all of it if it has one line), a LF, and the second without its first line. A second text without a LF is an IndexError."
    source := "Lib/email/_policybase.py:103-106"
    status := .proven, prop := ``Hl.FindValues, thm := some ``Hl.findValues_proven
    notes := "Texts are lists of code points of any length; only LF ends a line. Tested against CPython 3.15.2 on real texts (difftest/corelibs_values.py --area email). Three wrong functions are refuted. Lean: ValMod/SetHandler.lean." },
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
  { id := "values-robots-normal"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["normalize", "normalize_uri", "normalize_pattern", "translate_pattern"]
    statement := "For all texts: normalize reads the text as bytes (an escape %XY is its byte, any other character its UTF-8 bytes) and writes every byte in one way: letters, digits, _.-~ and / as they are, the others as % and two capital digits. normalize_uri does so for the text before the first ? and for the query after it, in which = and & stay as they are; normalize_pattern also leaves * and $ in both. What is written is read as the same bytes and separators, so two texts have the same normal form exactly if they mean the same, and a normal form is its own. translate_pattern gives for a path with stars the escaped first piece, (?>.*?p) for each piece p in the middle, and .* and the last piece."
    source := "Lib/urllib/robotparser.py:330-332, 334-340, 342-348, 350-355"
    status := .proven, prop := ``Web.RobotNorms, thm := some ``Web.robotNorms_proven
    notes := "Texts are lists of code points of any length, without surrogates but U+DC80 to U+DCFF, which is what RobotFileParser.read makes of any bytes. unquote and quote with surrogateescape are the ones of the project's model of urllib.parse; re.sub is the replacement of the runs that the character class matches, and the test compares it with re. That the expression matches what the pattern means is not proven here, as no model of re is used: RuleLine.applies_to has it (values-robots-rules), and the test compares it. For a path without a star translate_pattern gives .* and the path; RuleLine never asks for that. Tested against CPython 3.15.2 on real arguments and whole files (difftest/corelibs_values.py --area robots). Wrong functions: 4, 4, 3 and 3. Lean: ValMod/Escapes.lean, Robots.lean, Robots2.lean, RobotsLaws.lean." },
  { id := "values-robots-ruleline"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["RuleLine.__init__"]
    statement := "For all paths and both allowances: runs of stars are one star, which fits the same paths; a path without $ gives its normal form and the allowance, True for an empty path; a path in which only $ and stars follow the first $ gives the normal form of what is before it, and is for the whole path; with anything else after a $ the ValueError '$ not at the end of path' is raised. The matcher is None without a star, else match, or fullmatch for a rule with $, of the expression of translate_pattern."
    source := "Lib/urllib/robotparser.py:232-251"
    status := .proven, prop := ``Web.RuleValues, thm := some ``Web.ruleValues_proven
    notes := "Texts are lists of code points of any length, without surrogates but U+DC80 to U+DCFF, which is what RobotFileParser.read makes of any bytes. The two calls of re.sub are direct functions, compared with re by the test. Tested against CPython 3.15.2 on real arguments and whole files (difftest/corelibs_values.py --area robots). Four wrong functions are refuted. Lean: ValMod/Robots3.lean, Robots7.lean, RobotsLaws.lean." },
  { id := "values-robots-groups"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["merge_entries", "RobotFileParser._add_entry"]
    statement := "For all entries: merge_entries gives the names of the first that are among those of the second, letter by letter, the rules of both, and the delay and the rate of the second, or of the first if the second has none. _add_entry puts the entry at the end of the entries, and in the dict the names that are new come after the old ones, in lower case, in the order in which they come first; the entry of a name is the old one with the new entry merged as often as the new one has the name in any case of its letters, the new entry itself if there was none, and nothing else changes."
    source := "Lib/urllib/robotparser.py:357-363, 84-91"
    status := .proven, prop := ``Web.GroupValues, thm := some ``Web.groupValues_proven
    notes := "Rules, delay and rate are any values; names are any texts, and lower() is the Unicode one of the project. The dict is a list of pairs in its order. That names are compared letter by letter in the one and in lower case in the other is a finding: robots-case-combined. Tested against CPython 3.15.2 on real arguments and whole files (difftest/corelibs_values.py --area robots). Three wrong functions for each are refuted. Lean: ValMod/Robots2.lean, Robots6.lean, RobotsLaws.lean." },
  { id := "values-robots-parse"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["RobotFileParser.parse"]
    statement := "For all lists of lines: a line is a name, a colon, a value and a comment that starts with #; the name counts in lower case and both without blanks at their ends, and a line without a colon before the comment says nothing. The lines are cut in groups, each of one or more names of agents and then what is said for them up to the next name; site maps, unknown names and empty lines belong to no group, and what comes before the first name is ignored. parse calls _add_entry with one entry for each group, in order: its names, its rules that RuleLine does not refuse, and the last delay and rate that are decimal numbers; it adds the site maps in order, and calls modified()."
    source := "Lib/urllib/robotparser.py:93-164"
    status := .proven, prop := ``Web.ParseValues, thm := some ``Web.parseValues_proven
    notes := "Texts are lists of code points of any length, without surrogates but U+DC80 to U+DCFF, which is what RobotFileParser.read makes of any bytes. Assumed: int() takes every number of a delay or a rate that isdecimal() accepts, that is, it has at most 4300 digits; for a longer one parse raises (robots-long-number). _add_entry only gets the entries here; what it does is in values-robots-groups, and the test runs both. The relation Cut is a grammar, and that every list of lines has such groups is a part of the statement. Tested against CPython 3.15.2 on real arguments and whole files (difftest/corelibs_values.py --area robots). Four wrong functions are refuted. Lean: ValMod/Robots4.lean, Robots5.lean, RobotsLaws.lean." },
  { id := "values-robots-fetch"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["RobotFileParser.can_fetch", "Entry.allowance"]
    statement := "For all files, agents and URLs: False if robots.txt was refused, True if there is none, False if it was not read; else a URL whose host urlsplit refuses raises that ValueError; else the text after the scheme and the authority of the URL, in normal form, or / for nothing, is looked up. It is allowed if it is /robots.txt, if there is no entry for the agent, if no rule of the entry fits, or if one of the rules with the longest match is an Allow; otherwise it is not."
    source := "Lib/urllib/robotparser.py:175-200, 312-327"
    status := .proven, prop := ``Web.CanValues, thm := some ``Web.canValues_proven
    notes := "Texts are lists of code points of any length, without surrogates but U+DC80 to U+DCFF, which is what RobotFileParser.read makes of any bytes. The rules of the entries are those that RuleLine makes, as values-robots-ruleline and values-robots-parse give them; the entry is that of values-robots-agent; the longest match is that of values-robots-rules. If the text after the authority starts with two slashes, two more are put before it: a finding, robots-two-slashes. The fragment of a URL is a part of the text that is looked up (known upstream: gh-164088). The ValueError for a malformed URL is known too: gh-153795. unicodedata and ipaddress are any functions; they matter only for a URL that is refused. Tested against CPython 3.15.2 on real arguments and whole files (difftest/corelibs_values.py --area robots). Five wrong functions are refuted. Lean: ValMod/Robots6.lean, RobotsLaws.lean." },
  { id := "values-robots-text"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["Entry.__str__", "RobotFileParser.__str__"]
    statement := "For all entries: the text of an entry without names is empty; else it is, joined by line ends, a line for each name, one for a delay and one for a rate if there is one (also if it is 0), and the texts of its rules, or Allow: without any. The text of a parser is that of its entries and its default entry, without the empty ones, with an empty line between two. For entries whose texts a line can keep (no # and no blanks at the ends) and whose numbers are not negative, the lines of the text are cut, in the sense of parse, in one group for each entry, with its names, its delay, its rate and its rules, an Allow with nothing for an entry without rules."
    source := "Lib/urllib/robotparser.py:282-297, 223-227"
    status := .proven, prop := ``Web.TextValues, thm := some ``Web.textValues_proven
    notes := "Assumed: a delay is None or a whole number, a rate is None or a pair of them, and the rules are those of RuleLine, as parse makes them; names are any texts (one with a line end would not be read back, but parse gets lines). That the rules and the numbers of the groups are again the same values is not proven, only tested: parse of the lines of str(parser) gives equal entries. Tested against CPython 3.15.2 on real arguments and whole files (difftest/corelibs_values.py --area robots). Three wrong functions for each are refuted. Lean: ValMod/Robots7.lean, RobotsLaws.lean." },
  { id := "robots-case-combined"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["merge_entries", "RobotFileParser._add_entry"]
    statement := "For two groups whose one name is that of the agent but for the case of its letters, the entry that is found for the agent has a name, that is, it still is for somebody."
    source := "RFC 9309, 2.2.1, named in Lib/urllib/robotparser.py:1-11; Lib/urllib/robotparser.py:84-91, 357-363"
    status := .refuted, prop := ``Web.CaseCombined, thm := some ``Web.caseCombined_refuted, bug := some "corelibs-robotparser-case-merge"
    notes := "False: bugs/corelibs-robotparser-case-merge.yaml. The groups are those of _add_entry, by addEntry_v and find_v. Lean: ValMod/RobotsLaws.lean." },
  { id := "robots-two-slashes"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["RobotFileParser.can_fetch"]
    statement := "What can_fetch looks up is the normal form of the text after the authority of the URL, or / for nothing."
    source := "RFC 9309, 2.2.2, named in Lib/urllib/robotparser.py:1-11; Lib/urllib/robotparser.py:188-193"
    status := .refuted, prop := ``Web.PathAsked, thm := some ``Web.pathAsked_refuted, bug := some "corelibs-robotparser-two-slashes"
    notes := "False for http://h//a: bugs/corelibs-robotparser-two-slashes.yaml. Asked is the relation of canFetch_v. Lean: ValMod/RobotsLaws.lean." },
  { id := "robots-long-number"
    pyFile := "Lib/urllib/robotparser.py"
    pyFns := ["RobotFileParser.parse"]
    statement := "Every value that passes the check with isdecimal() is a number for int()."
    source := "The comment at Lib/urllib/robotparser.py:143-145"
    status := .refuted, prop := ``Web.DecimalTaken, thm := some ``Web.decimalTaken_refuted, bug := some "corelibs-robotparser-long-number"
    notes := "False for 4301 digits, so that parse raises: bugs/corelibs-robotparser-long-number.yaml. The refutation is of the check that the comment relies on, not of a run of parse. Lean: ValMod/RobotsLaws.lean." },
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
    status := .refuted, prop := ``HttpNoError, thm := some ``httpNoError_refuted, bug := some "corelibs-cookiejar-http2time-month" },
  { id := "values-inspect-findclass", pyFile := "Lib/inspect.py"
    pyFns := ["_findclass"]
    statement := "For a function whose __qualname__ is p1.p2. ... .pn.name, where no part has a dot (each text is such a name in exactly one way that the statement covers): the object that is reached from the module sys.modules[func.__module__] through the attributes p1, ..., pn, in this order and without name, if it is a class, else None. None also if that module is not there or is None, and then the __qualname__ is not asked for. The first exception of the function's attributes or of getattr goes on."
    source := "Lib/inspect.py:707-715"
    status := .proven, prop := ``Ins.FindClassValues, thm := some ``Ins.findClassValues
    notes := "Texts are lists of code points of any length. func.__module__ is a text or None (another object that can be hashed is as a name that is not there); getattr is any function that gives an object or raises, without an effect on the others. Wrong functions refuted: the last part followed too; the parts before the last dot as one name; without the test for a class. Tested against CPython 3.15.2 on real modules, classes, functions, frames and annotations (difftest/corelibs_values.py --area inspect). Lean: ValMod/InVal.lean, InWrong.lean." },
  { id := "values-inspect-findsource", pyFile := "Lib/inspect.py"
    pyFns := ["findsource"]
    statement := "The lines of the file and the index of the first line of the object in them: 0 for a module; n - 1, where n is the int that the dict of the class itself has for __firstlineno__, or co_firstlineno of the code object, of the code of a function, of the frame of a traceback, of a frame, and for a method of its function. OSError('lineno is out of bounds') if n is greater than the number of lines, OSError('source code not available') for a class without the key or with an object from which 1 is not taken, OSError('could not find code object') for any other object, OSError('could not get source code') if there are no lines. The file is that of getsourcefile, after linecache.checkcache of it, or, if there is none, that of getfile, which must begin with < and end with >, else OSError('source code not available'). The lines are linecache.getlines of the file, with the dict of the module if getmodule gives one; if these are none, the name begins with < and the object has __code__, those of linecache._getlines_from_code. The calls are made in this order, each once, and the first exception goes on."
    source := "Lib/inspect.py:981-1038"
    status := .proven, prop := ``Ins.FindSourceValues, thm := some ``Ins.findSourceValues
    notes := "Texts are lists of code points of any length. getsourcefile, getfile, getmodule and linecache are any functions on the state of the outside, which may raise; a module is a true value; vars(object) of a class does not fail. An index of -1, for a first line 0, is given as it is. The body is cut in three parts, one after the other. Wrong functions refuted: the number counted from 1; the bound taken one line too far; a method not followed to its function. Tested against CPython 3.15.2 on real modules, classes, functions, frames and annotations (difftest/corelibs_values.py --area inspect). Lean: ValMod/InVal.lean, InWrong.lean." },
  { id := "values-inspect-formatannotation", pyFile := "Lib/inspect.py"
    pyFns := ["formatannotation"]
    statement := "With quote_annotation_strings false a text is given as it is. Else, for an object whose __module__ is the text typing: its repr, cut into its longest stretches of word characters and dots and the characters between them (there is such a cut for every text), with typing. taken away from the start of each stretch, once, and from nowhere else. Else: str() of a types.GenericAlias; for a class its __qualname__ if its __module__ is builtins or is base_module, else the module, one dot and the __qualname__, or TypeError for a __module__ that is None or an int; the __forward_arg__ of a ForwardRef; and the repr of any other object, a text too. An exception of the repr goes on."
    source := "Lib/inspect.py:1373-1389"
    status := .proven, prop := ``Ins.FmtValues, thm := some ``Ins.fmtValues
    notes := "Texts are lists of code points of any length. Word characters are str.isalnum() and the underscore, as in the model of re; the regular expression is a direct matcher, compared with re by the test. A __module__ is missing, None, an int or a text. Wrong functions refuted: without the dot; base_module not looked at; every typing. replaced, also inside of a longer name. Tested against CPython 3.15.2 on real modules, classes, functions, frames and annotations (difftest/corelibs_values.py --area inspect). Lean: ValMod/InVal.lean, InWrong.lean." },
  { id := "values-inspect-from-builtin", pyFile := "Lib/inspect.py"
    pyFns := ["_signature_from_builtin"]
    statement := "_signature_from_builtin(cls, func, skip_bound_arg) for a function that _signature_is_builtin lets through and whose __text_signature__ is a text that is not empty: what _signature_fromstr gives or raises for cls, func, this text and skip_bound_arg, in this order. If it does not let it through: TypeError with the repr of the function and ' is not a Python builtin function'. If the text is missing, None or empty: ValueError('no signature found for builtin ' and the repr). An exception of the test, of the attribute or of the repr goes on."
    source := "Lib/inspect.py:2307-2320"
    status := .proven, prop := ``Ins.FromBuiltinValues, thm := some ``Ins.fromBuiltinValues
    notes := "Texts are lists of code points of any length. _signature_fromstr, which has rows of its own, is any function of its four arguments. The default True of skip_bound_arg is tested. Wrong functions refuted: skip_bound_arg not passed on; cls and func in the other order; an empty text parsed. Tested against CPython 3.15.2 on real modules, classes, functions, frames and annotations (difftest/corelibs_values.py --area inspect). Lean: ValMod/InVal.lean, InWrong.lean." },
  { id := "values-urlrequest-bypass-environment", pyFile := "Lib/urllib/request.py"
    pyFns := ["proxy_bypass_environment"]
    statement := "True exactly if the value of 'no' in proxies (in the environment's proxies if proxies is None or not given) is '*' or has, between its commas and without the white space around it, an item that is not empty and that the host is below: with n the item without the dots at its start, the host or the host without its port is n or ends with a dot and n, all in lower case."
    source := "Lib/urllib/request.py:1923-1955"
    status := .proven, prop := ``Uq.BypassEnvValues, thm := some ``Uq.bypassEnvValues
    notes := "For all texts; proxies is a dict of texts. A port is a colon and ASCII digits, or none, at the end. lower() is any function in the proof and the project's one in the test. An item of dots only has the empty name: a host that ends with a dot is below it. Wrong functions refuted: a suffix without a dot before it; the items not stripped; the port not cut off; only the first item. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqProxy.lean, UqProxyWrong.lean." },
  { id := "values-urlrequest-bypass-winreg", pyFile := "Lib/urllib/request.py"
    pyFns := ["_proxy_bypass_winreg_override"]
    statement := "True exactly if one of the items between the semicolons, without the white space around it, is '<local>' while the host without its port has no dot, or is another text that fnmatch takes for the host without its port."
    source := "Lib/urllib/request.py:2024-2045"
    status := .proven, prop := ``Uq.WinregValues, thm := some ``Uq.winregValues
    notes := "For all texts. fnmatch, which has rows of its own, is any function that does not raise; the test gives the real one's answers. Wrong functions refuted: the port not cut off; '<local>' for every host; the items not stripped; a stop at a '<local>' that does not hold. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqProxy.lean, UqProxyWrong.lean." },
  { id := "values-urlrequest-bypass-macos", pyFile := "Lib/urllib/request.py"
    pyFns := ["proxy_bypass", "getproxies"]
    statement := "On macOS, for an actual environment: if it has a proxy (for some k the last variable <k>_proxy in lower case, or without such a one the last in any case that is not empty, but not for http in a CGI script; no_proxy counts too), then getproxies() is the dict of exactly these, and proxy_bypass(host) is the answer of the no_proxy rule (values-urlrequest-bypass-environment) for its no, False without one. If it has none, both are what the settings of the system give, or raise."
    source := "Lib/urllib/request.py:2065-2076, 2078-2079"
    status := .proven, prop := ``Uq.MacValues, thm := some ``Uq.macValues
    notes := "The names of the environment are different, and lower() leaves 'proxy' as it is. proxy_bypass_macosx_sysconf and getproxies_macosx_sysconf are any functions that give an answer or raise. The two functions exist only on macOS: the test runs their source from Lib/urllib/request.py with a _scproxy of its own. Wrong functions refuted, for proxy_bypass: the system asked too after a no; the system asked without a no_proxy; the system never asked; for getproxies: both dicts together; the system first; the system never asked. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqProxy.lean, UqProxyWrong.lean." },
  { id := "values-urlrequest-is-local-authority", pyFile := "Lib/urllib/request.py"
    pyFns := ["_is_local_authority"]
    statement := "True exactly for the empty authority, 'localhost', the name that socket.gethostname gives, and, if resolve is true, a name for which socket.gethostbyname gives one of the addresses of FileHandler.get_names. An exception of the two that is caught counts as no name and no address."
    source := "Lib/urllib/request.py:1499-1517"
    status := .proven, prop := ``Uq.IsLocalValues, thm := some ``Uq.isLocalValues
    notes := "The exceptions are gaierror and AttributeError, for gethostbyname also UnicodeEncodeError; another one, or one of get_names, is outside. The case of the letters counts. Wrong functions refuted: resolve not looked at; the empty authority refused; the name itself looked for among the addresses. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqProxy.lean, UqProxyWrong.lean." },
  { id := "values-urlrequest-parse-proxy", pyFile := "Lib/urllib/request.py"
    pyFns := ["_parse_proxy"]
    statement := "By a grammar that covers every text: a proxy s:r (s not empty, without slash and colon, cut at the first colon) with r beginning with // has the scheme s in lower case and the parts of its authority, which ends at the first slash after the first @, or at the first slash if there is no @, or with the text; if r, or a text that is no such URL, begins with one slash only: ValueError with the repr; else there is no scheme and the parts are those of the whole text. The parts: the host begins after the last @, the password after the first colon before it; without an @ or a colon they are None."
    source := "Lib/urllib/request.py:729-760"
    status := .proven, prop := ``Uq.ParseProxyValues, thm := some ``Uq.parseProxyValues
    notes := "For all texts. _splittype, _splituser and _splitpasswd are the project's matchers for them (TextLibs/UrlModel.lean). Wrong functions refuted: the authority ends at the first slash, also inside of the password; the scheme kept for host:port; the user ends at the last colon; the user cut at the first @. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqProxy.lean, UqProxyWrong.lean." },
  { id := "values-urlrequest-password-stores", pyFile := "Lib/urllib/request.py"
    pyFns := ["HTTPPasswordMgr.add_password", "HTTPPasswordMgr.find_user_password", "HTTPPasswordMgrWithDefaultRealm.find_user_password", "HTTPPasswordMgrWithPriorAuth.update_authenticated", "HTTPPasswordMgrWithPriorAuth.is_authenticated"]
    statement := "For all stores, realms and URIs. A reduced URI covers another if the schemes agree or one is None, the authorities are the same, and the path is the same or below it. find_user_password gives the pair of the first entry of the realm that has a URI covering the asked one with its default port put in; if there is none, of the first that covers it as it is written; else (None, None). With the default realm: this pair if it has a user, else that of the realm None. is_authenticated: the value of the first covering key in the same two rounds, else None. add_password gives the pair to the two tuples of the reduced URIs, with and without the default ports, in the dict of the realm; update_authenticated gives the value to each reduced URI, with and without; no other key changes, old keys keep their place, and new ones come after them. A URI that urlsplit refuses is its ValueError: then no password has changed, and of the authenticated URIs only those before it."
    source := "Lib/urllib/request.py:810-819, 821-830, 883-888, 904-912, 914-920"
    status := .proven, prop := ``Uq.PasswordStores, thm := some ``Uq.passwordStores
    notes := "The reduced URI is the one that values-urlrequest-passwords fixes for _reduce_uri_with_scheme; NFKC and ip_address are any functions there. A user is a text or None; a password and the value of is_authenticated are any objects. A uri that is one text is the list of it; other sequences than lists are not tested. After a refused URI a realm that was new is in the store with an empty dict; the statement counts it as no entry. The repr of the host in one ValueError is not compared. Wrong functions refuted, for each method at least three: only as written; the two URIs in the other order; the last entry; any realm; only the same URI; the realm None never, first, or only for a realm that is not there; only with the default port; the dict of the realm begun anew; each URI a key of its own; an old value kept; only the first URI. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqAuth.lean, UqAuthWrong.lean." },
  { id := "values-urlrequest-basic-auth", pyFile := "Lib/urllib/request.py"
    pyFns := ["AbstractBasicAuthHandler.retry_http_basic_auth", "AbstractBasicAuthHandler.http_request"]
    statement := "The value of the header is 'Basic ' and the base64 of the UTF-8 bytes of user:password. retry_http_basic_auth: without a password, or if the request has the header with this very value in one of its two dicts, None and nothing changed; else it is put among the headers that are not redirected, under the capitalized name, and the request is opened again and that result returned. http_request: Authorization is put there exactly if the manager has is_authenticated, this says yes for the URL, and the request has no such header; nothing else changes. A surrogate in the user or the password is the UnicodeEncodeError, and nothing changes."
    source := "Lib/urllib/request.py:997-1007, 1009-1020"
    status := .proven, prop := ``Uq.BasicValues, thm := some ``Uq.basicValues
    notes := "The user and the password are what the manager gives, written by format (None as the text None). base64, UTF-8 and capitalize are any functions in the proof (that base64 text has no white space at its ends is assumed for http_request, which strips it), the real answers in the test. That find_user_password is asked with (realm, host) or (None, URL), and open with the request and its timeout, is checked by the test and stated by urlrequest-auth. Wrong functions refuted: the header among the redirected ones; the header sent again without end; the password without the user; an empty password as none; without a word of the manager; an own header replaced; only the redirected headers looked at. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqReq.lean, UqReqWrong.lean." },
  { id := "values-urlrequest-digest", pyFile := "Lib/urllib/request.py"
    pyFns := ["AbstractDigestAuthHandler.get_algorithm_impls", "AbstractDigestAuthHandler.get_cnonce", "AbstractDigestAuthHandler.get_authorization"]
    statement := "get_algorithm_impls gives for MD5, SHA (SHA-1) and SHA-256, written so, H(x) = the hex digest of x and KD(s, d) = that of s:d; ValueError for another name. get_cnonce: the first 16 digits of the SHA-1 of count:nonce:time: and the eight random bytes. get_authorization, after RFC 7616: the response is the digest of HA1:nonce:HA2 without a qop, and of HA1:nonce:nc:cnonce:auth:HA2 if auth is one of the texts between the commas of the qop, with HA1 the digest of user:realm:password, HA2 that of method:selector, and nc the count of this nonce in eight hexadecimal digits: one more than before for the last nonce, else 1. The header has username, realm, nonce, uri, response, opaque (if not empty) in quotation marks, algorithm, and with a qop qop=auth, nc and cnonce, in this order. None without realm, nonce or user; URLError for another qop, with the count unchanged."
    source := "Lib/urllib/request.py:1193-1207, 1120-1129, 1131-1191"
    status := .proven, prop := ``Uq.DigestValues, thm := some ``Uq.digestValues
    notes := "The hashes and the ASCII encoding are any functions in the proof, the real ones in the test (UnicodeEncodeError for a character that is not ASCII); the statement of the header is for texts that can be encoded, the test also for others. An item of the qop is compared with the white space around it: 'auth-int, auth' is not supported by the code, though RFC 7616 allows white space in the list. The algorithm is written in quotation marks, as in the code. Request data and get_entity_digest, which gives None, change nothing. str(count) is Lean's decimal text. Wrong functions refuted: SHA as SHA-256; KD without the colon or in the other order; MD5 for an unknown name; 8 digits; without the random bytes; without the count; the count going on with a new nonce; auth-int taken for auth; password and realm in the other order; the response of RFC 2069 with a qop. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqReq.lean, UqReqWrong.lean." },
  { id := "values-urlrequest-openers", pyFile := "Lib/urllib/request.py"
    pyFns := ["build_opener", "OpenerDirector.add_handler"]
    statement := "For all handlers. build_opener adds the default classes in their order, without each one that is the class of an argument (a class or an object) or a base class of it, and then the arguments in their order. add_handler: a method <p>_open, <p>_response or <p>_request files the handler under this kind and the protocol p; <p>_error with a rest files it as an error handler of p for what follows the underscore after error, a number if int() takes it (for error without a further underscore: the text from error on); p is not empty and has no underscore, and redirect_request, do_open and proxy_open are no such methods. In each place the handler is put in once for each such method, after those that are not greater than it, and once into handlers, with a call of add_parent, exactly if there is such a method. No other place changes."
    source := "Lib/urllib/request.py:539-573, 406-453"
    status := .proven, prop := ``Uq.BuildValues, thm := some ``Uq.buildValues
    notes := "issubclass, the order of the handlers and int() are any functions. That bisect.insort puts a new item after all that are not greater is assumed for the sorted lists that add_handler leaves; the model goes through the list. The TypeError for an object without add_parent, and exceptions of a comparison or of a class that is called, are in the entries before. In the test real handler classes, and up to five handlers with orders that are the same. Wrong functions refuted: only the class itself left out; the question of the subclass the other way round; an object that leaves nothing out; the arguments first; a handler before those of its order; add_parent also without a method; the code of an error left a text; do_open as a method of the protocol do. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqOpen.lean, UqOpen3.lean, UqOpenWrong.lean." },
  { id := "values-urlrequest-http-request", pyFile := "Lib/urllib/request.py"
    pyFns := ["AbstractHTTPHandler._get_content_length", "AbstractHTTPHandler.do_request_"]
    statement := "_get_content_length: the number of bytes of an object with a buffer, or of characters of a text; 0 for no data with PATCH, POST or PUT in any case; else None (a file, another iterable, no data). do_request_: URLError without a host, TypeError for data that is a text; else the redirected headers stay as they are, and a name that the request has in none of its two dicts gets the first value offered for it: with data Content-type application/x-www-form-urlencoded, and, if the request has neither Content-length nor Transfer-encoding, the length, or chunked if it is None; then Host, which is the request's host, or the authority in the full URL if this is the selector (a proxy); then the headers of the opener under their capitalized names."
    source := "Lib/urllib/request.py:1252-1255, 1257-1293; Lib/http/client.py:886-915"
    status := .proven, prop := ``Uq.HttpRequestValues, thm := some ``Uq.httpRequestValues
    notes := "Data is None, an object with read, an object with a buffer, a str or another object; the function of http.client is modelled with it. Assumed: capitalize leaves the four names here and a capitalized name as they are (true for str.capitalize; the test uses it). The authority in the full URL is any function (_splittype and _splithost have their own entries) with a text for its result; a full URL without an authority would put None there. Wrong functions refuted: None or 0 for no data whatever the method; 0 for a file; the proxy's host as Host; the length although there is Transfer-encoding; the headers of the opener over those of the request; no type for data. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqOpen.lean, UqOpenWrong.lean." },
  { id := "values-urlrequest-do-open", pyFile := "Lib/urllib/request.py"
    pyFns := ["AbstractHTTPHandler.do_open"]
    statement := "For all requests and connections. URLError without a host, and no connection. Else, in this order: the connection to the host; the debug level; for a tunnel, set_tunnel with its host and the header Proxy-Authorization, if the request has one, and no other; the request with its method and selector, and these headers and no others: Connection: close, and each other header of the request under its name in title case, a redirected one before one that is not; for a tunnel without Proxy-Authorization; in chunks exactly if the request has Transfer-encoding. Then the response, with the full URL of the request, after the socket is closed, if there is one. An exception of the request or of getresponse closes the connection; an OSError of the request becomes a URLError of it, every other one is raised as it is."
    source := "Lib/urllib/request.py:1295-1358"
    status := .proven, prop := ``Uq.DoOpenValues, thm := some ``Uq.doOpenValues
    notes := "The connection is any object that raises, or not, at the two places. Assumed: title() is any function that leaves Connection as it is and gives different names of the request, and Connection, different titles; else the last one of a title counts, in the order of the merged dict: this case is only tested (names as X-a and X-A), not stated. The response is not read here. Wrong functions refuted: Proxy-Authorization to the server too; the header that is not redirected before the other one; without Connection: close; a connection left open after an exception. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqOpen2.lean, UqOpenWrong.lean." },
  { id := "values-urlrequest-proxy-open", pyFile := "Lib/urllib/request.py"
    pyFns := ["ProxyHandler.proxy_open"]
    statement := "For all requests and all texts of a proxy, with its scheme, user, password and host as values-urlrequest-parse-proxy says; the ValueError of _parse_proxy is raised. If proxy_bypass says yes for the request's host: None, and nothing changes. Else the host of the request becomes the unquoted host of the proxy. An https request that has no tunnel gets one to its own host, and keeps its type and selector; for every other one the type becomes that of the proxy (its own, if the proxy has none), and the selector the full URL. If user and password are not empty, the redirected header Proxy-authorization is set to 'Basic ' and the base64 of the UTF-8 bytes of the unquoted user, a colon and the unquoted password; no other header changes. The request is opened anew, and this result returned, exactly if the proxy has another type than the request had, and that was not https; else None."
    source := "Lib/urllib/request.py:777-803, 358-364"
    status := .proven, prop := ``Uq.ProxyOpenValues, thm := some ``Uq.proxyOpenValues
    notes := "proxy_bypass, unquote, UTF-8, base64 and capitalize are any functions, the real answers in the test; set_proxy is modelled with it. A user or password that cannot be encoded is the UnicodeEncodeError. The argument type is not used by the code. Wrong functions refuted: a tunnel for http too; only the path asked of the proxy; the bypass not asked; never opened anew. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqOpen3.lean, UqOpenWrong.lean." },
  { id := "values-urlrequest-redirect-request", pyFile := "Lib/urllib/request.py"
    pyFns := ["HTTPRedirectHandler.redirect_request"]
    statement := "For all codes, methods, headers and URLs: a new request exactly for 301, 302, 303 with GET, HEAD or POST, and for 307, 308 with GET or HEAD; else HTTPError. The new request is HEAD for HEAD and else GET; its URL is the given one with %20 for each space; its headers are the redirected ones of the old request, in their order, without Content-Length and Content-Type in any case of the letters."
    source := "Lib/urllib/request.py:623-656"
    status := .proven, prop := ``Uq.RedirectValues, thm := some ``Uq.redirectValues
    notes := "Methods are compared as they are written. That the HTTPError has the URL, code, message, headers and file, and the new request the origin_req_host of the old one and unverifiable=True, is checked by the test. lower() is any function. Which URLs may be followed is http_error_302's. Wrong functions refuted: POST also for 307; the method kept; Content-Type kept; a plus sign for a space. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqOpen3.lean, UqOpenWrong.lean." },
  { id := "values-urlrequest-url-texts", pyFile := "Lib/urllib/request.py"
    pyFns := ["request_host", "Request.full_url"]
    statement := "For all texts. request_host: the authority of the URL, or, if it is empty, the header Host (empty if there is none), in lower case and without a colon and ASCII digits at its end; the ValueError of urlparse for an authority that it refuses. The setter of full_url: exactly one URL is in a text, namely the text without white space at its ends, then without < and > around it and white space inside them, then without URL: in front and white space after that; _full_url is this URL up to its last #, and fragment what follows this #, or the whole URL and None if it has no #."
    source := "Lib/urllib/request.py:269-283, 312-316"
    status := .proven, prop := ``Uq.UrlTextValues, thm := some ``Uq.urlTextValues
    notes := "The authority of a URL is by the grammar that textlibs-urllib-split-spec gives for urlsplit; NFKC and ip_address are any functions there. A line feed after the digits, which only a header can have, stays. The setter then calls _parse, which values-urlrequest-parse fixes; the test checks the call. The getter is not in this entry. Wrong functions refuted: the port kept; the header Host before the URL; not in lower case; cut at the first colon; cut at the first #; the fragment left in the URL; URL: left; an empty fragment as None. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked and no file is written. Lean: ValMod/UqPath.lean, UqPathWrong.lean." },
  { id := "values-urlrequest-data-open", pyFile := "Lib/urllib/request.py"
    pyFns := ["DataHandler.data_open"]
    statement := "For all texts. A URL is cut at its first colon and at the first comma after that; without them, ValueError. The part between is the media type: a character below 32 or 127 in it is a ValueError. The body has the bytes that the UTF-8 of the rest gives when each %XX is read; if the media type ends in ;base64, this is cut off, and the body has what base64.decodebytes gives for these bytes (its error is raised). The headers are read from the text with Content-type, the media type, or text/plain;charset=US-ASCII if it is empty, and Content-length, the number of bytes of the body. So any bytes that are written with quote are read back."
    source := "Lib/urllib/request.py:1636-1668"
    status := .proven, prop := ``Uq.DataOpenValues, thm := some ``Uq.dataOpenValues
    notes := "decodebytes is any function in the proof, the real one in the test. ;base64 is compared as it is written, in small letters, as in the code. A surrogate in the data is the UnicodeEncodeError. The statement is of the text that message_from_string gets; the test also checks the header Content-length and the url of the response. Reading %XX is the scan of textlibs-urllib-unquote-spec. Wrong functions refuted: cut at the last comma; %XX left; ;base64 left in the media type; the length of the text for that of the body. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked and no file is written. Lean: ValMod/UqPath.lean, UqPathWrong.lean." },
  { id := "values-urlrequest-paths", pyFile := "Lib/urllib/request.py"
    pyFns := ["pathname2url", "url2pathname"]
    statement := "On POSIX, for all texts. pathname2url: file: if add_scheme is set, // if the path begins with /, and then the bytes of the path, each one that is not an ASCII letter or digit or one of _ . - ~ / written as %XX. url2pathname: the unquoted path of the URL, for which file: is put in front unless require_scheme is set; query and fragment are dropped; the ValueError of urlsplit, and URLError for another scheme than file or an authority that is not local. url2pathname(pathname2url(p)) == p, with the scheme in both or in neither, for every path p that can be encoded."
    source := "Lib/urllib/request.py:1673-1709, 1712-1744"
    status := .proven, prop := ``Uq.PathValues, thm := some ``Uq.pathValues
    notes := "The branches for Windows are left out; there is no drive on POSIX. The encoding of file names is any one in which / is one byte, and no other sign begins with this byte; a path that it cannot encode is its error. _is_local_authority and unquote are any functions; for the round trip an empty authority is local, and unquote reads back what was quoted (textlibs-urllib-quote-round-trip): with surrogateescape this holds for the names that os.fsdecode gives, and the test checks it for them. Scheme, authority and path of a URL are by the grammar of textlibs-urllib-split-spec. Wrong functions refuted: no // before an absolute path; / quoted; file:// before a relative path; the query left in the path; every authority local; the path not unquoted; any scheme taken. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked and no file is written. Lean: ValMod/UqPath.lean, UqPathWrong.lean." },
  { id := "values-urlrequest-retrieve", pyFile := "Lib/urllib/request.py"
    pyFns := ["urlretrieve"]
    statement := "For all responses. For a file: URL and no name (None or an empty one): the normalized path and the headers, and nothing is written. Else into the file of the name, or into a new temporary one, every block that read(8192) gives before the first empty one is written, whole and in order. The hook, if there is one, is called with (0, 8192, size) before the first, and with (n, 8192, size) after the n-th; size is the Content-Length, or -1. Then the file and the response are closed. If the blocks together are shorter than the Content-Length: ContentTooShortError with both numbers and the result; else the result is the name of the file and the headers."
    source := "Lib/urllib/request.py:194-252"
    status := .proven, prop := ``Uq.RetrieveValues, thm := some ``Uq.retrieveValues
    notes := "The response, the file and the hook do not raise here (their exceptions are in urlrequest-request); a Content-Length that is no number is int()'s ValueError, after which both are closed. The normalized path is an argument of the statement; that urlopen gets the URL and the data, that the headers are those of the response, and that the name of a temporary file is noted for urlcleanup, is checked by the test. Wrong functions refuted: the hook one behind; a short block taken for the last; an error for too many bytes too; an empty name used as a name. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked and no file is written. Lean: ValMod/UqPath.lean, UqPathWrong.lean." },
  { id := "values-urlrequest-redirect", pyFile := "Lib/urllib/request.py"
    pyFns := ["HTTPRedirectHandler.http_error_302"]
    statement := "For all requests and headers. None without a Location and a URI header; Location goes before URI. An exception of urlparse is raised. A scheme other than http, https, ftp and none is an HTTPError with this value as its URL and a message that names it. Else the new URL U is made so: the parts of the value, with the path / if there is a host and no path, put together again; each character from ! to ~ as it is, each other one up to U+00FF as %XX (UnicodeEncodeError for one above); and joined to the URL of the request (urljoin's exception is raised). If redirect_request refuses, HTTPError with the URL of the request. If redirect_dict counts four visits of U, or has ten URLs, HTTPError with the message about an infinite loop. Else the new request of redirect_request is opened, and redirect_dict has one more visit of U and nothing else changed."
    source := "Lib/urllib/request.py:662-720"
    status := .proven, prop := ``Uq.Http302Values, thm := some ``Uq.http302Values
    notes := "urlparse, urlunparse and urljoin are any functions with a result or an exception (they have their own entries), in the test the project's models of them. redirect_request is the body of values-urlrequest-redirect-request; that U has %20 for a space already comes from the quoting. HTTPError has the code, headers and file of the call; that the response is read and closed before the new request is opened, and only then, that the old and the new request share one dict, and that timeout is passed on, is checked by the test. The response may be read without an exception here. Wrong functions refuted: URI before Location; ftp refused; the empty path of a host left empty; a percent sign quoted again; one visit too many. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqRedir.lean, UqRedirWrong.lean." },
  { id := "values-urlrequest-parse-realm", pyFile := "Lib/urllib/request.py"
    pyFns := ["AbstractBasicAuthHandler._parse_realm"]
    statement := "For all texts. A challenge begins at the start of the header or with a comma, and has, after blanks and tabs, a scheme (no blank, tab or comma), blanks or tabs, realm= in any case of the letters, and a value: what stands between two same quotes with no quote of either kind inside; or, without such a pair, all up to the next quote or the end, which is nothing if a quote comes first. The challenges are read from the left, each after the end of the one before; every header has exactly one reading. The method yields the scheme and the realm of each, with one warning for each value without quotes; if there is none, the first word of the header and None, or '' and None for an empty header. A header of white space only is an IndexError."
    source := "Lib/urllib/request.py:950-969, 930-940"
    status := .proven, prop := ``Uq.ParseRealmValues, thm := some ``Uq.parseRealmValues
    notes := "str.split is any function. The regular expression is a direct matcher in the model, compared with re by the test. A value without quotes goes on over commas, so that it takes in the challenges behind it: this is what the code does. The IndexError comes from header.split()[0], for example for U+00A0, where a ValueError about the scheme comes for an empty header; no program is known to meet it, and no bug is filed. The warnings are counted, their text and class are checked by the test; that they come as the pairs are asked for is in the entry before. Wrong functions refuted: only the first challenge; a comma ends a value without quotes; nothing for a header without a realm; realm= only in small letters; no warning. Tested against CPython 3.15.2 (difftest/corelibs_values.py --area urllib2); no host is asked. Lean: ValMod/UqRedir.lean, UqRedirWrong.lean." }
] ++ Mg.entries

end PyLean.CoreLibs.ValMod
