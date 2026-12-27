import PyLean.TextLibs.Em.Entries
import PyLean.TextLibs.Em.AddrLaw
import PyLean.TextLibs.Em.AddrTwice
import PyLean.TextLibs.Em.DateLaw

/-! Registry entries of Lib/email/_parseaddr.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.JsonMod PyLean.Registry PyLean.TextLibs.Gp PyLean.TextLibs.Ck

namespace Em

def AddrInitBody : Prop := Exact AdInitSteps adInitP
theorem addrInitBody_proven : AddrInitBody := adInit_exact
def AddrNextBody : Prop := ∀ n, Exact (GotonextSteps n) (gotonextP n)
theorem addrNextBody_proven : AddrNextBody := gotonext_exact
def AddrAtomBody : Prop := (∀ n, Exact (GetatomSteps n) (getatomP n)) ∧ ∀ n, Exact (GetphraselistSteps n) (getphraselistP n)
theorem addrAtomBody_proven : AddrAtomBody := ⟨getatom_exact, getphraselist_exact⟩
def AddrDelimBody : Prop := (∀ n, Exact (GetdelimitedSteps n) (getdelimitedP n)) ∧ Exact GetquoteSteps getquoteP ∧ Exact GetcommentSteps getcommentP ∧
  Exact GetdomainliteralSteps getdomainliteralP
theorem addrDelimBody_proven : AddrDelimBody := ⟨getdelimited_exact, getquote_exact, getcomment_exact, getdomainliteral_exact⟩
def AddrSpecBody : Prop := (∀ n, Exact (GetdomainSteps n) (getdomainP n)) ∧ (∀ n, Exact (GetaddrspecSteps n) (getaddrspecP n)) ∧ ∀ n, Exact (GetrouteaddrSteps n) (getrouteaddrP n)
theorem addrSpecBody_proven : AddrSpecBody := ⟨getdomain_exact, getaddrspec_exact, getrouteaddr_exact⟩
def AddrAddressBody : Prop := (∀ n, Exact (GetaddressSteps n) (getaddressP n)) ∧ ∀ n, Exact (GetaddrlistSteps n) (getaddrlistP n)
theorem addrAddressBody_proven : AddrAddressBody := ⟨getaddress_exact, getaddrlist_exact⟩
def AddrListBody : Prop := Exact AlInitSteps alInitP ∧ Exact AlLenSteps alLenP ∧ Exact AlItemSteps alItemP
theorem addrListBody_proven : AddrListBody := ⟨alInit_exact, alLen_exact, alItem_exact⟩
def AddrSetBody : Prop := (∀ n, Exact (AlAddSteps n) (alAddP n)) ∧ (∀ n, Exact (AlIaddSteps n) (alIaddP n)) ∧ (∀ n, Exact (AlSubSteps n) (alSubP n)) ∧
  ∀ n, Exact (AlIsubSteps n) (alIsubP n)
theorem addrSetBody_proven : AddrSetBody := ⟨alAdd_exact, alIadd_exact, alSub_exact, alIsub_exact⟩
def DateParseBody : Prop := Exact ParsedateTzSteps parsedateTzP
theorem dateParseBody_proven : DateParseBody := parsedateTz_exact
def DateTupleBody : Prop := Exact ParsedateTz1Steps parsedateTz1P ∧ Exact ParsedateSteps parsedateP ∧ Exact MktimeTzSteps mktimeTzP ∧ Exact QuoteStrSteps quoteStrP
theorem dateTupleBody_proven : DateTupleBody := ⟨parsedateTz1_exact, parsedate_exact, mktimeTz_exact, quoteStr_exact⟩

end Em

def adScope : String := "TextLibs/Em/Addr.lean, Addr2.lean, Date.lean. Every object, self included, is a value of any type, and every read of an attribute, every store, call and operation is any function of the state: it can raise any exception, change anything, and answer differently the next time (JsonMod/AnyProg.lean). Exact says that the body fulfils the steps and that no function with another outcome does. A method of the parser that another one calls is a call of any object: its own body is in its own entry. Limits: a list that a body makes and keeps to itself is a list of objects; the globals of the module and the attributes of the classes are those it was imported with; the parameters are given (the defaults in the signatures are not stated); a loop or an iterator that does not end is left open; the recursion limit, MemoryError and __context__. Difftest difftest/textlibs_email_addr.py: scripted objects and globals that log and raise, and real texts. "
def adReal : String := "The parser runs in the world adW (Em/AddrTape.lean): self is its field, its position and its lists of comments (names of lists, so that two attributes can be one list), its methods are the bodies of Addr.lean and Addr2.lean, and the methods of str are the real ones; checked by the difftest (cases all and at) on texts from the grammar, damaged. F bounds the passes of a loop and n the calls open at a time. Limits: the length is at most PY_SSIZE_T_MAX, an invariant; CPython's recursion limit is not modelled, so for comments or groups nested deeper than it allows CPython raises RecursionError. "

def emAddrEntries : List Entry := [
  { id := "emailaddr-init-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddrlistClass.__init__"]
    statement := "AddrlistClass.__init__(self, field) stores in this order: specials = '()<>@,:;.\"[]', pos = 0, LWS = ' \\t', CR = '\\r\\n', FWS = self.LWS + self.CR, atomends = self.specials + self.LWS + self.CR, phraseends = self.atomends.replace('.', ''), field, commentlist = []. Every exception goes out."
    source := "Lib/email/_parseaddr.py:225-244", status := .proven
    prop := ``Em.AddrInitBody, thm := some ``Em.addrInitBody_proven
    notes := adScope },
  { id := "emailaddr-gotonext-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddrlistClass.gotonext"]
    statement := "gotonext(self): while self.pos < len(self.field), a character in self.LWS + '\\n\\r' is passed, and gathered if it is not in '\\n\\r'; at '(' self.commentlist.append(self.getcomment()), with append looked up first; any other character ends the loop. The result is ''.join of what was gathered. Every exception goes out."
    source := "Lib/email/_parseaddr.py:246-258", status := .proven
    prop := ``Em.AddrNextBody, thm := some ``Em.addrNextBody_proven
    notes := adScope },
  { id := "emailaddr-atom-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddrlistClass.getatom", "AddrlistClass.getphraselist"]
    statement := "getatom(self, atomends): self.atomends is taken for None; characters are gathered and passed until one is in atomends or the field ends; ''.join of '' and these. getphraselist(self): until the field ends, a character in self.FWS is passed, '\"' begins self.getquote(), '(' a comment, which is appended to self.commentlist, one in self.phraseends ends the loop, and any other begins self.getatom(self.phraseends); the result is the list of the quoted strings and atoms. The tests are made in this order. Every exception goes out."
    source := "Lib/email/_parseaddr.py:475-516", status := .proven
    prop := ``Em.AddrAtomBody, thm := some ``Em.addrAtomBody_proven
    notes := adScope },
  { id := "emailaddr-delimited-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddrlistClass.getdelimited", "AddrlistClass.getquote", "AddrlistClass.getcomment", "AddrlistClass.getdomainliteral"]
    statement := "getdelimited(self, beginchar, endchars, allowcomments): '' if self.field[self.pos] != beginchar; else it is passed, and until the field ends: the character after a backslash is gathered whatever it is, one in endchars is passed and ends the loop, with allowcomments a '(' begins self.getcomment(), whose text is gathered, a backslash is passed and dropped, any other character is gathered. The result is ''.join. getquote is getdelimited('\"', '\"\\r', False), getcomment getdelimited('(', ')\\r', True), getdomainliteral '[%s]' % getdelimited('[', ']\\r', False). Every exception goes out."
    source := "Lib/email/_parseaddr.py:426-473", status := .proven
    prop := ``Em.AddrDelimBody, thm := some ``Em.addrDelimBody_proven
    notes := adScope },
  { id := "emailaddr-spec-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddrlistClass.getdomain", "AddrlistClass.getaddrspec", "AddrlistClass.getrouteaddr"]
    statement := "getdomain(self): blanks in self.LWS are passed, comments appended to self.commentlist, domain literals, '.' and atoms gathered, '' is the result at a second '@', any other character in self.atomends ends it; ''.join. getaddrspec(self): gotonext, then '.', quoted strings as '\"%s\"' % quote(...) and atoms are gathered with the white space after a string or an atom, and a blank last item goes before a '.' and before a character in self.atomends, which ends the loop (at the end of the field it stays); without an '@' the result is what was gathered; else '@' is passed, gotonext, and '' if getdomain() is false, else what was gathered + '@' + the domain. getrouteaddr(self): None if the character is not '<'; else it is passed, domains after '@' and ':' are passed over, '>' ends it with '', and the first other character begins getaddrspec(), the result, after which one more character is passed. The steps give every operation in order; every exception goes out."
    source := "Lib/email/_parseaddr.py:333-424", status := .proven
    prop := ``Em.AddrSpecBody, thm := some ``Em.addrSpecBody_proven
    notes := adScope },
  { id := "emailaddr-address-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddrlistClass.getaddress", "AddrlistClass.getaddrlist"]
    statement := "getaddress(self): self.commentlist = []; gotonext; the position and the list are kept; plist = getphraselist(); gotonext. At the end of the field [(' '.join(self.commentlist), plist[0])], or [] if plist is false. At '.' or '@' the position and the list (the same object, with the comments since) are set back and it is [(' '.join(self.commentlist), getaddrspec())], getaddrspec first. At ':' the members of a group, getaddress() added up until ';' or the end. At '<' getrouteaddr() with the name ' '.join(plist), and ' (' + ' '.join(self.commentlist) + ')' if there are comments. Else as at the end, and a character in self.specials is passed if plist is false. Last gotonext, and a ',' is passed. getaddrlist(self): until the field ends the items of getaddress() are added to the result, ('', '') if it is false. The steps give every operation in order; every exception goes out."
    source := "Lib/email/_parseaddr.py:260-331", status := .proven
    prop := ``Em.AddrAddressBody, thm := some ``Em.addrAddressBody_proven
    notes := adScope },
  { id := "emailaddr-list-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddressList.__init__", "AddressList.__len__", "AddressList.__getitem__"]
    statement := "AddressList.__init__(self, field): AddrlistClass.__init__(self, field), then self.addresslist = self.getaddrlist() if field is true, else []. __len__ is len(self.addresslist), __getitem__(index) is self.addresslist[index]. Every exception goes out."
    source := "Lib/email/_parseaddr.py:520-528, 561-563", status := .proven
    prop := ``Em.AddrListBody, thm := some ``Em.addrListBody_proven
    notes := adScope },
  { id := "emailaddr-set-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddressList.__add__", "AddressList.__iadd__", "AddressList.__sub__", "AddressList.__isub__"]
    statement := "a + b: a new AddressList(None) with a.addresslist[:], to which each x of b.addresslist that is not in a.addresslist is appended. a += b: each x of b.addresslist that is not in a.addresslist, read again each time, is appended to it; a. a - b: a new AddressList(None), to which each x of a.addresslist that is not in b.addresslist is appended. a -= b: for each x of b.addresslist that is in a.addresslist, a.addresslist.remove(x); a. The steps give every operation in order; every exception goes out."
    source := "Lib/email/_parseaddr.py:530-559", status := .proven
    prop := ``Em.AddrSetBody, thm := some ``Em.addrSetBody_proven
    notes := adScope },
  { id := "emaildate-parse-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["_parsedate_tz"]
    statement := "_parsedate_tz(data): None for something false and for an empty data.split(). Else the name of the day goes, a first field of three is split at '-', a zone at the end of the last of four fields is cut off it, or, if it has none, an empty fifth field is added, and None if there are fewer than five fields. From dd, mm, yy, tm, tz: None if one of the first three is false; dd and mm change places if only dd.lower() is a month, and None if neither is; a time in the place of the year, and a zone in the place of the year, change places with it; commas at the end go; the time is split at ':' or, in one part, at '.', into two or three parts, else None; None after a ValueError of int; a year below 69 gets 2000, one from 69 to 99 1900; the zone is _timezones[tz.upper()] or int, None after a ValueError and for a 0 that starts with '-', and becomes sign * (n // 100 * 3600 + n % 100 * 60). The result is [yy, mm, dd, thh, tmm, tss, 0, 1, -1, tzoffset]. The steps give every operation in order; every other exception goes out."
    source := "Lib/email/_parseaddr.py:57-180", status := .proven
    prop := ``Em.DateParseBody, thm := some ``Em.dateParseBody_proven
    notes := adScope },
  { id := "emaildate-tuple-any", pyFile := "Lib/email/_parseaddr.py", pyFns := ["parsedate_tz", "parsedate", "mktime_tz", "quote"]
    statement := "parsedate_tz(data): res = _parsedate_tz(data); None if it is false; res[9] = 0 if res[9] is None; tuple(res). parsedate(data): t = parsedate_tz(data); t[:9] if it is a tuple, else t. mktime_tz(data): time.mktime(data[:8] + (-1,)) if data[9] is None, else calendar.timegm(data) - data[9], with data[9] read again after the call. quote(str): str.replace('\\\\', '\\\\\\\\').replace('\"', '\\\\\"'). Every exception goes out."
    source := "Lib/email/_parseaddr.py:45-55, 183-212", status := .proven
    prop := ``Em.DateTupleBody, thm := some ``Em.dateTupleBody_proven
    notes := adScope ++ "The import of calendar in mktime_tz is not a step." },
  { id := "emailaddr-total-law", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddrlistClass.getaddrlist", "AddressList.__init__"]
    statement := "For every str t: AddressList(t).addresslist is a list of at most len(t) pairs of str. No exception is raised, every loop ends, and the position is then at the end of t or behind it: nothing is left unread."
    source := "docstring at Lib/email/_parseaddr.py:261-264 ('Parse all addresses. Returns a list containing all of the addresses.')", status := .proven
    prop := ``Em.AddressesLaw, thm := some ``Em.addressesLaw_proven
    notes := adReal ++ "Em/AddrRun.lean, AddrLaw.lean. The proof bounds the fuel: 2 * len(t) + 2 passes and 20 * len(t) + 6 open calls are enough." },
  { id := "emailaddr-forward-law", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddrlistClass.gotonext", "AddrlistClass.getatom", "AddrlistClass.getphraselist", "AddrlistClass.getdomain", "AddrlistClass.getaddrspec", "AddrlistClass.getaddress", "AddrlistClass.getquote", "AddrlistClass.getcomment", "AddrlistClass.getdomainliteral", "AddrlistClass.getrouteaddr"]
    statement := "From every position >= 0 in every str field, each of these methods returns without an exception, leaves the field as it is and never moves the position back; the result is a str except for getphraselist and getaddress. For getquote, getcomment and getdomainliteral the position must be inside the field, and for getrouteaddr at a '<': these are the conditions under which the module calls them."
    source := "Lib/email/_parseaddr.py:216-223 (class docstring), the callers at :254-255, :312-314, :378-379, :409-412, :507-510", status := .proven
    prop := ``Em.ForwardLaw, thm := some ``Em.forwardLaw_proven
    notes := adReal ++ "Em/AddrLaw.lean." },
  { id := "emailaddr-comment-twice", pyFile := "Lib/email/_parseaddr.py", pyFns := ["AddrlistClass.getaddress"]
    statement := "A comment is the display name wherever it stands in an address without '<': 'a(c)@d' and 'a@d (c)' are read alike."
    source := "comment at Lib/email/_parseaddr.py:292-293 ('since we start over') and the statement at :295", status := .refuted
    prop := ``Em.CommentOnce, thm := some ``Em.commentOnce_refuted
    bug := some "emailaddr-comment-twice"
    notes := adReal ++ "bugs/emailaddr-comment-twice.yaml: AddressList('a(c)@d').addresslist is [('c c', 'a@d')], since oldcl at :280 is the list itself and not a copy." },
  { id := "emaildate-total-law", pyFile := "Lib/email/_parseaddr.py", pyFns := ["_parsedate_tz", "parsedate_tz", "parsedate"]
    statement := "For every str t, none of the three raises, and either all give None, or there are ints y, m, d, hh, mm, ss and an offset o, None or an int, with _parsedate_tz(t) == [y, m, d, hh, mm, ss, 0, 1, -1, o], parsedate_tz(t) the tuple of the same with 0 for an o that is None, and parsedate(t) the tuple of the first nine."
    source := "docstrings at Lib/email/_parseaddr.py:46-49, 58-66, 184", status := .proven
    prop := ``Em.DateTotal, thm := some ``Em.dateTotal_proven
    notes := "Em/DateRun.lean (the body computes a function of the text), DateLaw.lean. The bodies run in the worlds dtQ0, dtQ1 and dtQ (Em/AddrTape.lean): the methods of str, int with its limit of 4300 digits, whose ValueError is caught, and the three tables are the real ones, checked by the difftest on dates built and then damaged. The numbers are not checked by the module: the day can be 99." },
  { id := "emaildate-format-law", pyFile := "Lib/email/_parseaddr.py", pyFns := ["_parsedate_tz"]
    statement := "For every date '[Day, ]d Mon yyyy hh:mm[:ss] zone' as RFC 5322 writes it (Day one of Mon to Sun, d with one or two digits, Mon one of Jan to Dec, a year from 0100 to 9999 in four digits): the result is [yyyy, number of the month, d, hh, mm, ss or 0, 0, 1, -1, offset]. The offset is 3600 * h + 60 * m for '+hhmm', its negative for '-hhmm', None for '-0000', 0 for UT and GMT, and 3600 times -5, -4, -6, -5, -7, -6, -8, -7 for EST, EDT, CST, CDT, MST, MDT, PST, PDT."
    source := "RFC 5322, sections 3.3 and 4.3; docstring at Lib/email/_parseaddr.py:58-66", status := .proven
    prop := ``Em.DateLaw, thm := some ``Em.dateLaw_proven
    notes := "Em/DateLaw.lean. The text and the expected numbers are written without the parser: dig writes a number, Zone lists the zones. One blank between the parts and no comment. The numbers may be any of two digits. A year below 0100 is left out: the module adds a century (:153-159)." },
  { id := "emailaddr-quote-law", pyFile := "Lib/email/_parseaddr.py", pyFns := ["quote"]
    statement := "For every str t, a reader of RFC 5322 quoted strings (a backslash stands for the character after it, and a bare quote is an error) reads quote(t) without an error and gives back t."
    source := "docstring at Lib/email/_parseaddr.py:206-211; RFC 5322, section 3.2.4", status := .proven
    prop := ``Em.QuoteLaw, thm := some ``Em.quoteLaw_proven
    notes := "Em/DateLaw.lean, readQ is the reader. str.replace is the real one, checked by the difftest." }
]

end PyLean.TextLibs
