import PyLean.Registry
import PyLean.TextLibs.Ck.QuoteLaw

/-! Registry entries of Lib/http/cookies.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.JsonMod PyLean.Registry PyLean.TextLibs.Gp PyLean.TextLibs.Ck

namespace Ck

def ControlBody : Prop := Exact HasCtlSteps hasCtlP
theorem controlBody_proven : ControlBody := hasCtl_exact
def QuoteBody : Prop := Exact QuoteSteps quoteP
theorem quoteBody_proven : QuoteBody := quote_fixes.exact
def UnquoteBody : Prop := Exact UnquoteSteps unquoteP ∧ Exact UnqReplaceSteps unqReplaceP
theorem unquoteBody_proven : UnquoteBody := ⟨unquote_fixes.exact, unqReplace_exact⟩
def GetdateBody : Prop := Exact GetdateSteps getdateP
theorem getdateBody_proven : GetdateBody := getdate_exact
def MorselInitBody : Prop := Exact MoInitSteps moInitP
theorem morselInitBody_proven : MorselInitBody := moInit_exact
def MorselSetitemBody : Prop := Exact MoSetitemSteps moSetitemP ∧ Exact MoSetdefaultSteps moSetdefaultP
theorem morselSetitemBody_proven : MorselSetitemBody := ⟨moSetitem_exact, moSetdefault_exact⟩
def MorselEqBody : Prop := Exact MoEqSteps moEqP
theorem morselEqBody_proven : MorselEqBody := moEq_exact
def MorselCopyBody : Prop := Exact MoCopySteps moCopyP
theorem morselCopyBody_proven : MorselCopyBody := moCopy_exact
def MorselUpdateBody : Prop := (∀ n, Exact (MoUpdateSteps n) (moUpdateP n)) ∧ Exact MoIorSteps moIorP
theorem morselUpdateBody_proven : MorselUpdateBody := ⟨fun n => moUpdate_exact n, moIor_exact⟩
def MorselSetBody : Prop := Exact MoSetSteps moSetP ∧ Exact MoIsReservedSteps moIsReservedP
theorem morselSetBody_proven : MorselSetBody := ⟨moSet_exact, moIsReserved_exact⟩
def MorselStateBody : Prop := Exact MoGetstateSteps moGetstateP ∧ Exact MoSetstateSteps moSetstateP
theorem morselStateBody_proven : MorselStateBody := ⟨moGetstate_exact, moSetstate_exact⟩
def MorselOutputBody : Prop := Exact MoOutputSteps moOutputP ∧ Exact MoReprSteps moReprP
theorem morselOutputBody_proven : MorselOutputBody := ⟨moOutput_exact, moRepr_exact⟩
def MorselJsBody : Prop := Exact MoJsSteps moJsP ∧ Exact MoJsOutputSteps moJsOutputP
theorem morselJsBody_proven : MorselJsBody := ⟨moJs_exact, moJsOutput_exact⟩
def MorselStringBody : Prop := ∀ n, Exact (OsSteps n) (osP n)
theorem morselStringBody_proven : MorselStringBody := fun n => os_exact n
def ValueCodingBody : Prop := Exact BaDecodeSteps baDecodeP ∧ Exact BaEncodeSteps baEncodeP ∧ Exact SiDecodeSteps siDecodeP ∧ Exact SiEncodeSteps siEncodeP
theorem valueCodingBody_proven : ValueCodingBody := ⟨baDecode_exact, baEncode_exact, siDecode_exact, siEncode_exact⟩
def CookieSetBody : Prop := Exact BaInitSteps baInitP ∧ Exact BaSetSteps baSetP ∧ Exact BaSetitemSteps baSetitemP
theorem cookieSetBody_proven : CookieSetBody := ⟨baInit_exact, baSet_exact, baSetitem_exact⟩
def CookieOutputBody : Prop := (∀ n, Exact (BaOutputSteps n) (baOutputP n)) ∧ (∀ n, Exact (BaReprSteps n) (baReprP n)) ∧ ∀ n, Exact (BaJsSteps n) (baJsP n)
theorem cookieOutputBody_proven : CookieOutputBody := ⟨fun n => baOutput_exact n, fun n => baRepr_exact n, fun n => baJs_exact n⟩
def CookieLoadBody : Prop := ∀ n, Exact (BaLoadSteps n) (baLoadP n)
theorem cookieLoadBody_proven : CookieLoadBody := fun n => baLoad_exact n
def CookieParseBody : Prop := ∀ n, Exact (BaParseSteps n) (baParseP n)
theorem cookieParseBody_proven : CookieParseBody := fun n => baParse_exact n
def PatternLaw : Prop := ∀ t : PStr, patMatch t = cookieMatch t
theorem patternLaw_proven : PatternLaw := patMatch_eq

end Ck

def ckScope : String := "TextLibs/Ck/Base.lean, Morsel.lean, Cookie.lean. Every object is a value of any type, and every call and every operation on one is any function of the state: it can raise any exception, change anything, and answer differently the next time (JsonMod/AnyProg.lean). Exact says that the body fulfils the steps and that no function with another outcome does. A function of the module that the body calls is a call of the global: its own body is in its own entry. Limits: the parameters are given (the defaults in the signatures are not stated); an import inside a body finds its module; the globals of the module are those it was imported with; an iterator that does not end is left open; asserts are on (no -O); the recursion limit, MemoryError and __context__. Difftest difftest/textlibs_cookies.py: scripted objects and globals that log and raise. "

def ckEntries : List Entry := [
  { id := "cookies-control-any", pyFile := "Lib/http/cookies.py", pyFns := ["_has_control_character"]
    statement := "_has_control_character(*val): for the values in turn str(v) is made and _control_character_re.search(...) called, in a generator that any() reads: True at the first true result, and the later values are not touched; False after the last. An exception goes out, but a StopIteration from str or search as RuntimeError('generator raised StopIteration'); one from the truth test goes out as it is."
    source := "Lib/http/cookies.py:177-181", status := .proven
    prop := ``Ck.ControlBody, thm := some ``Ck.controlBody_proven
    notes := ckScope },
  { id := "cookies-quote-any", pyFile := "Lib/http/cookies.py", pyFns := ["_quote"]
    statement := "_quote(str): None is given back without a call, and so is an object for which _is_legal_key(str) is true; else the result is '\"' + str.translate(_Translator) + '\"', from left to right. Every exception goes out."
    source := "Lib/http/cookies.py:184-194", status := .proven
    prop := ``Ck.QuoteBody, thm := some ``Ck.quoteBody_proven
    notes := ckScope },
  { id := "cookies-unquote-any", pyFile := "Lib/http/cookies.py", pyFns := ["_unquote", "_unquote_replace"]
    statement := "_unquote(str): None, something with len(str) < 2, something with str[0] != '\"' and something with str[-1] != '\"' are given back as they are, tested in this order; the last item is read only if the first is a quote. Else the result is _unquote_sub(_unquote_replace, str[1:-1]). _unquote_replace(m): if m[1] is true, chr(int(m[1], 8)) with m[1] read again; else m[2]. Every exception goes out."
    source := "Lib/http/cookies.py:199-223", status := .proven
    prop := ``Ck.UnquoteBody, thm := some ``Ck.unquoteBody_proven
    notes := ckScope },
  { id := "cookies-getdate-any", pyFile := "Lib/http/cookies.py", pyFns := ["_getdate"]
    statement := "_getdate(future, weekdayname, monthname): time() is called, then gmtime(now + future), whose result must unpack into nine values year, month, day, hh, mm, ss, wd, y, z; then weekdayname[wd] and monthname[month] are read, in this order, and the result is \"%s, %02d %3s %4d %02d:%02d:%02d GMT\" % (weekdayname[wd], day, monthname[month], year, hh, mm, ss). Every exception goes out."
    source := "Lib/http/cookies.py:238-243", status := .proven
    prop := ``Ck.GetdateBody, thm := some ``Ck.getdateBody_proven
    notes := ckScope },
  { id := "cookies-morsel-init", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel.__init__"]
    statement := "Morsel.__init__ sets _key, _value and _coded_value to None, in this order, then calls dict.update(self, self._reserved_defaults)."
    source := "Lib/http/cookies.py:284-289", status := .proven
    prop := ``Ck.MorselInitBody, thm := some ``Ck.morselInitBody_proven
    notes := ckScope },
  { id := "cookies-morsel-setitem", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel.__setitem__", "Morsel.setdefault"]
    statement := "morsel[K] = V and morsel.setdefault(K, V): the key is K.lower(). If it is not in self._reserved: CookieError('Invalid attribute %r' % (key,)), with the lower-case key. Else if _has_control_character(key, V) is true: CookieError('Control characters are not allowed in cookies %r %r' % (key, V)). Else dict.__setitem__(self, key, V) and None, or the result of dict.setdefault(self, key, V). Every exception on the way goes out, and nothing is stored then."
    source := "Lib/http/cookies.py:303-317", status := .proven
    prop := ``Ck.MorselSetitemBody, thm := some ``Ck.morselSetitemBody_proven
    notes := ckScope },
  { id := "cookies-morsel-eq", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel.__eq__"]
    statement := "morsel == other: NotImplemented if isinstance(other, Morsel) is false. Else dict.__eq__(self, other), and as long as the result is true the comparisons of _value, _key and _coded_value, in this order, self on the left; the last result made is the result, as it is, and the attributes after it are not read."
    source := "Lib/http/cookies.py:319-325", status := .proven
    prop := ``Ck.MorselEqBody, thm := some ``Ck.morselEqBody_proven
    notes := ckScope },
  { id := "cookies-morsel-copy", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel.copy"]
    statement := "morsel.copy(): m = Morsel(), dict.update(m, self), m.__dict__.update(self.__dict__), and m is the result; the method update is read before self.__dict__."
    source := "Lib/http/cookies.py:329-333", status := .proven
    prop := ``Ck.MorselCopyBody, thm := some ``Ck.morselCopyBody_proven
    notes := ckScope },
  { id := "cookies-morsel-update", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel.update", "Morsel.__ior__"]
    statement := "morsel.update(values): the items of dict(values).items() are met in turn, each checked like morsel[key] = val, with key.lower() and the same two CookieErrors, and stored in a new dict; only after the last one dict.update(self, data) is called, so an item that is refused, or any exception before, leaves the morsel as it was. morsel |= values calls self.update(values) and gives self."
    source := "Lib/http/cookies.py:335-349", status := .proven
    prop := ``Ck.MorselUpdateBody, thm := some ``Ck.morselUpdateBody_proven
    notes := ckScope },
  { id := "cookies-morsel-set", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel.set", "Morsel.isReservedKey"]
    statement := "morsel.set(key, val, coded_val): in this order CookieError('Attempt to set a reserved key %r' % (key,)) if key.lower() is in self._reserved; CookieError('Illegal key %r' % (key,)) if _is_legal_key(key) is false; CookieError('Control characters are not allowed in cookies %r %r %r' % (key, val, coded_val)) if _has_control_character(key, val, coded_val) is true. Else _key, _value and _coded_value are set, in this order. isReservedKey(K) is the bool of K.lower() in self._reserved."
    source := "Lib/http/cookies.py:351-366", status := .proven
    prop := ``Ck.MorselSetBody, thm := some ``Ck.morselSetBody_proven
    notes := ckScope },
  { id := "cookies-morsel-state", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel.__getstate__", "Morsel.__setstate__"]
    statement := "__getstate__ gives a new dict {'key': self._key, 'value': self._value, 'coded_value': self._coded_value}. __setstate__(state) reads state['key'], state['value'] and state['coded_value']; CookieError('Control characters are not allowed in cookies {key!r} {value!r} {coded_value!r}') if _has_control_character of the three is true, and nothing is set; else the attributes are set in this order. Whether the key is legal or reserved is not checked here."
    source := "Lib/http/cookies.py:368-384", status := .proven
    prop := ``Ck.MorselStateBody, thm := some ``Ck.morselStateBody_proven
    notes := ckScope },
  { id := "cookies-morsel-output", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel.output", "Morsel.__repr__"]
    statement := "morsel.output(attrs, header) is the text '{header} {self.OutputString(attrs)}', the text of the header made before the call; __repr__ is '<{self.__class__.__name__}: {self.OutputString()}>', in this order. Every exception goes out. (A % with only %s on a tuple written out is compiled as an f-string: each argument is computed and converted before the next one.)"
    source := "Lib/http/cookies.py:386-392", status := .proven
    prop := ``Ck.MorselOutputBody, thm := some ``Ck.morselOutputBody_proven
    notes := ckScope },
  { id := "cookies-morsel-js", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel._js_output", "Morsel.js_output"]
    statement := "morsel._js_output(attrs): t = self.OutputString(attrs); CookieError('Control characters are not allowed in cookies') if _has_control_character(t); else urllib.parse.quote(t, safe='', encoding='utf-8') within the fixed text of the script, with decodeURIComponent. morsel.js_output(attrs) calls warnings._deprecated('http.cookies.Morsel.js_output', message=warnings._DEPRECATED_MSG + '; use output() instead', remove=(3, 19)) first, whose exception goes out, and then gives self._js_output(attrs)."
    source := "Lib/http/cookies.py:394-418", status := .proven
    prop := ``Ck.MorselJsBody, thm := some ``Ck.morselJsBody_proven
    notes := ckScope },
  { id := "cookies-morsel-string", pyFile := "Lib/http/cookies.py", pyFns := ["Morsel.OutputString"]
    statement := "morsel.OutputString(attrs): the first piece is '{self.key}={self.coded_value}'. attrs None stands for self._reserved. The items of sorted(self.items()) are met in turn; one whose value == '' and one whose key is not in attrs is left out. The piece of another one is '{Name}=...' with Name = self._reserved[key]: _getdate(value) for 'expires' and an int, %d of the value for 'max-age' and an int, _quote(value) for 'comment' and a str; for a key in self._flags it is str(Name) if the value is true, else there is none; for any other one the text of the value. The result is '; '.join(pieces). All conversions and tests happen in the order of the text; every exception goes out."
    source := "Lib/http/cookies.py:420-451", status := .proven
    prop := ``Ck.MorselStringBody, thm := some ``Ck.morselStringBody_proven
    notes := ckScope },
  { id := "cookies-value-coding", pyFile := "Lib/http/cookies.py", pyFns := ["BaseCookie.value_decode", "BaseCookie.value_encode", "SimpleCookie.value_decode", "SimpleCookie.value_encode"]
    statement := "BaseCookie.value_decode(val) is the tuple (val, val) and value_encode(val) the tuple (t, t) with t = str(val), made once. SimpleCookie.value_decode(val) is (_unquote(val), val) and value_encode(val) is (t, _quote(t)) with t = str(val). Every exception goes out."
    source := "Lib/http/cookies.py:495-511, 647-652", status := .proven
    prop := ``Ck.ValueCodingBody, thm := some ``Ck.valueCodingBody_proven
    notes := ckScope },
  { id := "cookies-cookie-set", pyFile := "Lib/http/cookies.py", pyFns := ["BaseCookie.__init__", "BaseCookie.__set", "BaseCookie.__setitem__"]
    statement := "BaseCookie(input) calls self.load(input) if input is true, else nothing. __set(key, real, coded): M = self.get(key, Morsel()), with a Morsel made in every case; M.set(key, real, coded); and only if that raises nothing dict.__setitem__(self, key, M). cookie[key] = value: a Morsel is stored with dict.__setitem__ as it is, the key not looked at; for anything else rval, cval = self.value_encode(value), then self.__set(key, rval, cval). All give None; every exception goes out."
    source := "Lib/http/cookies.py:513-530", status := .proven
    prop := ``Ck.CookieSetBody, thm := some ``Ck.cookieSetBody_proven
    notes := ckScope },
  { id := "cookies-cookie-output", pyFile := "Lib/http/cookies.py", pyFns := ["BaseCookie.output", "BaseCookie.__repr__", "BaseCookie.js_output"]
    statement := "For the items (key, value) of sorted(self.items()) in turn: output(attrs, header, sep) makes value.output(attrs, header), with CookieError('Control characters are not allowed in cookies') at the first for which _has_control_character is true, and gives sep.join of them; __repr__ makes '{key}={value.value!r}' and gives '<{class name}: {texts joined by a space}>'; js_output(attrs) calls warnings._deprecated('http.cookies.BaseCookie.js_output', ...) first, makes value._js_output(attrs), and gives them joined without anything between. Every exception goes out."
    source := "Lib/http/cookies.py:532-563", status := .proven
    prop := ``Ck.CookieOutputBody, thm := some ``Ck.cookieOutputBody_proven
    notes := ckScope },
  { id := "cookies-cookie-load", pyFile := "Lib/http/cookies.py", pyFns := ["BaseCookie.load"]
    statement := "cookie.load(rawdata): a str goes to self.__parse_string(rawdata); for anything else self[key] = value for the items of rawdata.items() in turn, and what was set before an exception stays set. None."
    source := "Lib/http/cookies.py:565-577", status := .proven
    prop := ``Ck.CookieLoadBody, thm := some ``Ck.cookieLoadBody_proven
    notes := ckScope },
  { id := "cookies-cookie-parse", pyFile := "Lib/http/cookies.py", pyFns := ["BaseCookie.__parse_string"]
    statement := "__parse_string(str, patt): n = len(str), i = 0; while 0 <= i < n: match = patt.match(str, i), and the loop ends if it is false; key and value are its groups 'key' and 'val', i its end. A key with key[0] == '$' is ignored before the first pair, and after it the attribute key[1:] with the value as it is. One with key.lower() in Morsel._reserved is an attribute with _unquote(value), or True if there is no value and it is in Morsel._flags. Any other one is a pair with self.value_decode(value). The function returns with nothing set at a reserved key before the first pair, at a reserved key without a value that is no flag, and at another key without a value. After the loop, also if a text did not match, the lines are applied in turn: M[key] = value for an attribute, for a pair rval, cval = value, self.__set(key, rval, cval), M = self[key]; AssertionError at an attribute if M is None. Every exception goes out."
    source := "Lib/http/cookies.py:579-637", status := .proven
    prop := ``Ck.CookieParseBody, thm := some ``Ck.cookieParseBody_proven
    notes := ckScope },
  { id := "cookies-quote-law", pyFile := "Lib/http/cookies.py", pyFns := ["_quote", "_unquote"]
    statement := "For every str t: _unquote(_quote(t)) == t. _quote(t) is t itself if t has at least one character and all are letters, digits or among !#$%&'*+-.^_`|~: ; else it begins and ends with a quote. It has no control character, no ';', no ',' and no character from U+0080 to U+00FF."
    source := "comment at Lib/http/cookies.py:150-156 ('They provide a two-way quoting algorithm')", status := .proven
    prop := ``Ck.QuoteLaw, thm := some ``Ck.quoteLaw_proven
    notes := "The bodies run in the world txtW (Ck/QuoteLaw.lean): _is_legal_key and _unquote_sub are the regular expressions as they stand (Ck/Rx.lean, Ck/Text.lean, with the backtracking order of re), str.translate, len and slices the real ones. Lengths up to PY_SSIZE_T_MAX, an invariant. Exact str; optimised builds (-O) are the same." },
  { id := "cookies-control-law", pyFile := "Lib/http/cookies.py", pyFns := ["_has_control_character"]
    statement := "For str values: _has_control_character(*val) is True exactly if some value has a character below U+0020, or U+007F."
    source := "docstring at Lib/http/cookies.py:178", status := .proven
    prop := ``Ck.ControlLaw, thm := some ``Ck.controlLaw_proven
    notes := "In the world txtW, with the regular expression as it stands. For other values cookies-control-any says that str(v) is searched." },
  { id := "cookies-pattern-law", pyFile := "Lib/http/cookies.py", pyFns := ["BaseCookie.__parse_string"]
    statement := "_CookiePattern.match(t), for every text t: spaces are skipped; the key is the shortest beginning, all of key characters, that can be followed by (spaces, '=', spaces and) a value and then an end, or by an end alone; an end is spaces and then ';', the end of the text, or nothing more if there was a space. The value is the first of these that is followed by an end: a string in quotes, a date, the longest run of value characters; if none is, but spaces follow the '=', it is empty. The match ends after that end."
    source := "Lib/http/cookies.py:465-486", status := .proven
    prop := ``Ck.PatternLaw, thm := some ``Ck.patternLaw_proven
    notes := "patMatch is the regular expression as it stands, with the priorities of re (greedy, lazy, alternatives from the left) and re.ASCII, in Ck/Rx.lean; cookieMatch is the reading in one pass that the statement describes. The date alternative keeps its regular expression in both. The scan from an index i is the match of the rest of the text: the pattern has nothing that looks back." },
  { id := "cookies-load-own", pyFile := "Lib/http/cookies.py", pyFns := ["BaseCookie.__parse_string"]
    statement := "SimpleCookie.load gives back what output(header='', sep=';') wrote: for the text of pairs ` key=_quote(value)` separated by ';', with any str values and with keys that Morsel.set takes and that do not begin with '$', exactly these pairs are set, in this order, each with the value and the coded value _quote(value), no attribute is set, and the result is None."
    source := "round trip; Lib/http/cookies.py:565-637, 647-652", status := .proven
    prop := ``Ck.LoadOwn, thm := some ``Ck.loadOwn_proven
    notes := "In the world jar (Ck/Load.lean) the pattern, _unquote, len and SimpleCookie.value_decode are the real ones and the cookie writes down what is set. A key with '$' first is read as an attribute of the cookie mechanism (:601-607), which is why it is left out; morsels with attributes, and the default header and separator, are left out too. The difftest also compares output and load of the real SimpleCookie for such pairs (case own)." }
]

end PyLean.TextLibs
