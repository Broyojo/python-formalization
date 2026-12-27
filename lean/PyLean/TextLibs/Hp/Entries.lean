import PyLean.Registry
import PyLean.TextLibs.Hp.Laws
import PyLean.TextLibs.Hp.Call

/-! Registry entries of Lib/_markupbase.py and Lib/html/parser.py. -/

namespace PyLean.TextLibs

open PyLean PyLean.Registry

def hpScope : String := "TextLibs/Hp/Markup.lean, Parser.lean. A text is a list of code points and a position any int. Every method that the body calls on self, a handler or another method, is any function of the state of the parser and of what a subclass has beside it: it can raise any exception, change every attribute, call back into the parser, and answer differently the next time. Only says that the body fulfils the statement and that no function with another outcome does (Steps.lean). An exception of a call goes out at once, with what was changed before it. The regular expressions are patterns written part for part as in the source, run by a matcher that tries what re tries, in its order; it finds a match exactly where the pattern can read the text, by rules that do not mention the matcher (RxLaw.lean, rmatch_law and rsearch_law). Limits: the attributes keep their types (texts, ints, truth values for convert_charrefs, scripting and _support_cdata, tuples of texts for the two lists of elements), the methods that give a position give an int, and what a handler returns is not kept; the arguments are given (the defaults of report, escapable and flag are not stated); subclasses of str; -O, which drops the asserts; MemoryError, RecursionError, __context__. Loops have a bound on their passes, beyond which the statement says nothing; hp-feed-ends and hp-declaration-ends show that it is not reached. Difftest difftest/textlibs_htmlparser.py: every body with scripted methods that log, raise, change the parser and call back, and whole parsers on texts from the grammar, damaged and cut. "
def hpReal : String := "The parser is a class with the bodies of the two modules (Hp/Parser.lean, html and base) and any handlers. "
def hpRecord : String := "The handlers only record what they are called with and getpos(). It is proved that such a parser, initialised with any of the settings and fed, is the function feedAll of Hp/Tok.lean (record_does, TokLoop.lean), which the difftest also compares with CPython (cases hp.tok). Limits: CDATA_CONTENT_ELEMENTS and RCDATA_CONTENT_ELEMENTS are those of the class, and int() has its limit of 4300 digits, whose ValueError is an outcome. "

def hpEntries : List Entry := [
  { id := "hp-base-init", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase.__init__"]
    statement := "ParserBase.__init__(self) raises RuntimeError('_markupbase.ParserBase must be subclassed') if the class of self is ParserBase itself; else it returns None. It changes nothing."
    source := "Lib/_markupbase.py:27-30", status := .proven
    prop := ``Hp.BaseInit, thm := some ``Hp.baseInit_proven
    notes := "Hp/Markup.lean. self.__class__ is taken as a fact about the object; a subclass that overrides it with a property is out of scope." },
  { id := "hp-updatepos-body", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase.updatepos"]
    statement := "updatepos(i, j) returns j. For i >= j it changes nothing. Else, for the part of rawdata from i to j: with no newline in it the offset grows by j - i; with n newlines the line number grows by n and the offset becomes the distance from behind the last one to j. For positions outside of the text the slice rules of count and rindex hold."
    source := "Lib/_markupbase.py:44-55", status := .proven
    prop := ``Hp.UpdateposBody, thm := some ``Hp.updateposBody_proven
    notes := hpScope },
  { id := "hp-positions", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase.reset", "ParserBase.getpos", "ParserBase.updatepos"]
    statement := "Say the position of a text is (1 + its newlines, the characters behind its last newline). reset() makes getpos() the position of the empty text, and changes nothing else. If getpos() is the position of some text before rawdata together with rawdata[:i], then after updatepos(i, j), for 0 <= i <= j <= len(rawdata), it is that of the same text with rawdata[:j], and nothing else has changed."
    source := "docstring at Lib/_markupbase.py:37 and comment at :40-43 (updatepos is to be called for each piece of data exactly once, in order); bodies :32-34, 36-38, 44-55", status := .proven
    prop := ``Hp.Positions, thm := some ``Hp.positions_proven
    notes := "Hp/Laws.lean. i <= j within the text is what the comment asks for. Wrong functions that it refutes: a line number that begins at 0, an offset that counts the newline, one that adds to the offset after a newline, the first newline in place of the last. That every handler of an HTMLParser is called at such a position is hp-accounted." },
  { id := "hp-scan-name", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase._scan_name"]
    statement := "_scan_name(i, declstartpos): (None, -1) if i is the end of rawdata. If a name, a letter and then letters, digits and '-_.', with the white space behind it reaches from i to the end, also (None, -1); else the name, stripped and in lower case, and the position behind the white space. If no name begins at i: self.updatepos(declstartpos, i), then AssertionError('expected name token at ' and the repr of rawdata[declstartpos:declstartpos+20])."
    source := "Lib/_markupbase.py:376-392", status := .proven
    prop := ``Hp.ScanNameBody, thm := some ``Hp.scanNameBody_proven
    notes := hpScope },
  { id := "hp-parse-declaration", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase.parse_declaration"]
    statement := "parse_declaration(i): AssertionError('unexpected call to parse_declaration') if '<!' does not stand at i. '<!>' gives i + 3; '<!' at the end of the text and '<!-', whatever follows, give -1. So '<!--' gives -1 too: the call of self.parse_comment(i) behind this test is never reached. '<![' is self.parse_marked_section(i). Else self._scan_name(i + 2, i) gives the kind; a negative position is returned; for a doctype _decl_otherchars becomes ''. Then, until the text ends, which gives -1: '>' ends the declaration: handle_decl for a doctype, unknown_decl for another, gets the text from i + 2 to it, and the position behind it is returned; a quoted string is passed, -1 if it has no end; a letter begins a name; a character of _decl_otherchars is passed; '[' begins the internal subset of a doctype, and is an AssertionError for others, with one text for attlist, linktype, link and element and another for the rest; any other character is AssertionError('unexpected %r char in declaration'). A negative position from a method is returned."
    source := "Lib/_markupbase.py:60-137", status := .proven
    prop := ``Hp.DeclarationBody, thm := some ``Hp.declarationBody_proven
    notes := hpScope },
  { id := "hp-marked-comment", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase.parse_marked_section", "ParserBase.parse_comment"]
    statement := "parse_marked_section(i, report): AssertionError unless '<![' stands at i; self._scan_name(i + 3, i) gives the word, and a negative position is returned. temp, cdata, ignore, include and rcdata end at the first ']]>' from i + 3 on, if, else and endif at the first ']>', white space being allowed between the characters; without it -1; with report, unknown_decl gets the text between i + 3 and it; the position behind it is returned. Another word is AssertionError('unknown status keyword %r in marked section'). parse_comment(i, report): AssertionError unless '<!--' stands at i; the first '--' with a '>' behind it, white space allowed, from i + 4 on ends it, -1 without one; with report, handle_comment gets the text between; the position behind it is returned."
    source := "Lib/_markupbase.py:141-162, 165-175", status := .proven
    prop := ``Hp.MarkedBody, thm := some ``Hp.markedBody_proven
    notes := hpScope },
  { id := "hp-doctype-subset", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase._parse_doctype_subset"]
    statement := "_parse_doctype_subset(i, declstartpos): until the text ends, which gives -1: '<!--' is self.parse_comment(j, report=0); '<!' and a name, one of attlist, element, entity and notation, is the method for it, called with the position behind the name and declstartpos; '<', '<!' and '<!' with one character at the end of the text give -1; '%' and a name is a parameter entity, whose ';' may be missing; ']' ends the subset, and the position of the '>' behind it and white space is returned, -1 if the text ends first; white space is passed. Another character behind '<', another name, another character behind ']' and any other character are AssertionErrors with their texts, after self.updatepos(declstartpos, where it is). A negative position from a method is returned (from _scan_name behind '<!' only -1)."
    source := "Lib/_markupbase.py:179-246", status := .proven
    prop := ``Hp.SubsetBody, thm := some ``Hp.subsetBody_proven
    notes := hpScope },
  { id := "hp-doctype-parts", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase._parse_doctype_element", "ParserBase._parse_doctype_attlist", "ParserBase._parse_doctype_notation", "ParserBase._parse_doctype_entity"]
    statement := "Each reads a name with self._scan_name first. _parse_doctype_element: the position behind the first '>' after it, -1 without one. _parse_doctype_attlist: at '>' the position behind it, else attributes: a name, a type, which is a name or '(' to the next ')' and white space, a quoted default if there is one, '#' and a name if there is one, then '>' or the next attribute. _parse_doctype_notation: names and quoted strings up to the '>'. _parse_doctype_entity: the same, after a '%' and white space if they are there. -1 wherever the text ends first, and for a string without an end; a negative position from _scan_name is returned, but _parse_doctype_element looks for -1 only, and _parse_doctype_attlist does not test the position behind its first name and behind a type (that of the module's _scan_name, -1, gives -1 there too)."
    source := "Lib/_markupbase.py:249-257, 260-314, 317-337, 340-372", status := .proven
    prop := ``Hp.SubsetPartsBody, thm := some ``Hp.subsetPartsBody_proven
    notes := hpScope },
  { id := "hp-declaration-ends", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase.parse_declaration", "ParserBase.parse_marked_section", "ParserBase._parse_doctype_subset", "ParserBase._parse_doctype_element", "ParserBase._parse_doctype_attlist", "ParserBase._parse_doctype_notation", "ParserBase._parse_doctype_entity", "ParserBase._scan_name"]
    statement := "For every text, every i >= 0 and any handlers that return or raise, parse_declaration(i) ends, both in an HTMLParser and in a class that has only the methods of ParserBase: with an exception, with -1, or with a position behind i."
    source := "invariant (no hang); -1 for an incomplete declaration, comment at Lib/_markupbase.py:137", status := .proven
    prop := ``Hp.DeclarationEnds, thm := some ``Hp.declarationEnds_proven
    notes := hpReal ++ "Hp/Doctype.lean, DeclEnds.lean: every loop makes at most as many passes as there are characters, since every pass moves on. HTMLParser itself does not call parse_declaration; a subclass can." },
  { id := "hp-base-unknown-decl", pyFile := "Lib/_markupbase.py", pyFns := ["ParserBase.unknown_decl"]
    statement := "ParserBase.unknown_decl(data) returns None for every object data, which is not looked at, and no attribute of the parser changes."
    source := "Lib/_markupbase.py:395-396", status := .proven
    prop := ``Hp.BaseUnknownDecl, thm := some ``Hp.baseUnknownDecl_proven
    notes := "The body is constant: `pass`. Hp/Parser.lean; difftest hp.body." },
  { id := "hp-empty-handlers", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.handle_starttag", "HTMLParser.handle_endtag", "HTMLParser.handle_charref", "HTMLParser.handle_entityref", "HTMLParser.handle_data", "HTMLParser.handle_comment", "HTMLParser.handle_decl", "HTMLParser.handle_pi", "HTMLParser.unknown_decl"]
    statement := "handle_starttag(tag, attrs), handle_endtag(tag), handle_charref(name), handle_entityref(name), handle_data(data), handle_comment(data), handle_decl(decl), handle_pi(data) and unknown_decl(data) of HTMLParser return None for all objects as arguments, which are not looked at, and no attribute of the parser changes."
    source := "Lib/html/parser.py:551-552, 555-556, 559-560, 563-564, 567-568, 571-572, 575-576, 579-580, 582-583", status := .proven
    prop := ``Hp.EmptyHandlers, thm := some ``Hp.emptyHandlers_proven
    notes := "The bodies are constant: `pass`. One conjunct for each. Hp/Parser.lean; difftest hp.body. When the parser calls them, and with what, is in hp-goahead-body, hp-starttag-body, hp-endtag-body and hp-declaration-comment-pi, where they are any code." },
  { id := "hp-starttag-text", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.get_starttag_text"]
    statement := "get_starttag_text() returns the attribute __starttag_text, None or a text, as it is, and changes nothing."
    source := "Lib/html/parser.py:203, 205-207", status := .proven
    prop := ``Hp.StarttagText, thm := some ``Hp.starttagText_proven
    notes := "The body is constant but for the one attribute that it reads. What parse_starttag stores there is in hp-starttag-body; reset() leaves it (hp-init-reset). Difftest hp.body." },
  { id := "hp-attr-value", pyFile := "Lib/html/parser.py", pyFns := ["_replace_attr_charref", "_unescape_attrvalue"]
    statement := "_unescape_attrvalue(s): from left to right, each '&' with a number ('#', or '#x', and digits) or a name (a letter, then letters and digits) and a ';' or '=' behind it, if there is one, is replaced and every other character kept. The replacement, _replace_attr_charref, is html.unescape of the reference if it is numeric, or if it does not end in '=' and is in the table html5 without its '&'; else the reference itself. The first exception goes out."
    source := "Lib/html/parser.py:28, 93-103, 105-106", status := .proven
    prop := ``Hp.AttrValueBody, thm := some ``Hp.attrValueBody_proven
    notes := "Hp/Parser.lean, ParserOnly.lean. html.unescape and html5 are those of the model of Lib/html/__init__.py, with int()'s limit of 4300 digits. _replace_attr_charref is only called with a match of attr_charref, by sub; its statement is of match.group(0), any text. The statement of _unescape_attrvalue has one solution." },
  { id := "hp-init-reset", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.__init__", "HTMLParser.reset"]
    statement := "HTMLParser.__init__(convert_charrefs, scripting) stores the two and calls self.reset(). reset() makes rawdata '', lasttag '???', interesting the pattern [&<], cdata_elem None, _support_cdata and _escapable True, _pending empty, _pending_len 0, _parse_threshold 1, lineno 1 and offset 0, and leaves every other attribute as it was."
    source := "Lib/html/parser.py:137-150, 152-163, Lib/_markupbase.py:32-34", status := .proven
    prop := ``Hp.InitBody, thm := some ``Hp.initBody_proven
    notes := hpScope ++ "The arguments are given; how a call is bound to them, and the defaults, are in hp-init-call. super() is ParserBase: a class with another base between the two is out of scope. That what a parser did before reset() is without effect is part of hp-accounted, for any state." },
  { id := "hp-init-call", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.__init__"]
    statement := "HTMLParser(*args, **kw): with no argument by position and no keyword but convert_charrefs and scripting, convert_charrefs is stored, True if it is not given, and scripting, False if it is not given, and reset() runs. With any other argument it is a TypeError, and nothing is stored."
    source := "Lib/html/parser.py:137-150", status := .proven
    prop := ``Hp.InitCalls, thm := some ``Hp.initCalls_proven
    notes := hpScope ++ "Hp/Call.lean, with the binding of a call of Pp/Call.lean. The two arguments are bools, as in the rest of the model; the text of the TypeError is not stated. Call.lean refutes convert_charrefs False by default, scripting True by default, and convert_charrefs taken by position. Difftest hp.init." },
  { id := "hp-feed-close-body", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.feed", "HTMLParser.close"]
    statement := "feed(data): _pending_len grows by len(data). If it is below _parse_threshold, data is appended to _pending and that is all. Else rawdata gets all of _pending and data behind it, _pending is emptied and _pending_len 0, and self.goahead(0) runs; then _parse_threshold is 1 if rawdata is shorter than before the call, else len(rawdata). close(): _pending, if it is not empty, goes to rawdata in the same way, and self.goahead(1) runs."
    source := "Lib/html/parser.py:165-193, 195-201", status := .proven
    prop := ``Hp.FeedBody, thm := some ``Hp.feedBody_proven
    notes := hpScope },
  { id := "hp-cdata-mode", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.set_cdata_mode", "HTMLParser.clear_cdata_mode", "HTMLParser._set_support_cdata"]
    statement := "set_cdata_mode(elem, escapable): cdata_elem is elem in lower case, _escapable is escapable, and interesting is the end of the text for plaintext; else '</elem', in any case of ASCII letters, before white space, '/' or '>', or also '&' if escapable and not convert_charrefs. clear_cdata_mode(): interesting is [&<], cdata_elem None, _escapable True. _set_support_cdata(flag) stores flag in _support_cdata. Nothing else changes."
    source := "Lib/html/parser.py:209-219, 221-224, 226-237", status := .proven
    prop := ``Hp.CdataBody, thm := some ``Hp.cdataBody_proven
    notes := hpScope ++ "elem has no character that is special in a regular expression; the parser calls the method only with names from its two lists, noscript and plaintext." },
  { id := "hp-goahead-body", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.goahead"]
    statement := "goahead(end) goes through rawdata from 0. Data goes up to the next '<' if convert_charrefs is true and no raw mode is on; without a '<' up to the end, but it waits if behind the last '&' of the last 34 characters there is neither white space nor ';'. Otherwise data goes up to where interesting is found, or to the end, but in a raw mode it waits. It goes to handle_data, by html.unescape if convert_charrefs and _escapable. Then '<': the method for the construct is called, parse_starttag, parse_endtag, parse_comment, parse_pi or parse_html_declaration; a '<' that begins none is data if a character follows or end is true. A negative position waits, and with end: an unfinished tag is dropped without a call, '</' alone is data, and an unfinished comment, CDATA section, doctype, processing instruction or other declaration goes to its handler with all the text. '&#': a whole reference with a character behind it goes to handle_charref; what could be one waits, and with end all the text behind '&#' goes to handle_charref; else '&#' is data if two more characters follow. Another '&': the same with a name and handle_entityref. After each the position moves with self.updatepos. With end, what is left is data. rawdata is then the text from the last position on."
    source := "Lib/html/parser.py:242-385", status := .proven
    prop := ``Hp.GoaheadBody, thm := some ``Hp.goaheadBody_proven
    notes := hpScope ++ "The words of the statement are those of GoaheadSteps in Hp/ParserSpec.lean, with every test in its order." },
  { id := "hp-declaration-comment-pi", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.parse_html_declaration", "HTMLParser.parse_comment", "HTMLParser.parse_bogus_comment", "HTMLParser.parse_pi"]
    statement := "parse_html_declaration(i): AssertionError unless '<!' stands at i; '<!--' is self.parse_comment(i); '<![CDATA[', if _support_cdata, goes up to the first ']]>', with the text from i + 3 for unknown_decl; '<!doctype', in any case of letters, up to the first '>', with the text from i + 2 for handle_decl; all else is self.parse_bogus_comment(i). parse_comment(i, report): AssertionError unless '<!--' stands at i; '>' or '->' at i + 4 ends it at once, else the first '-->' or '--!>'. parse_bogus_comment(i, report): AssertionError unless '<!' or '</' stands at i; up to the first '>'. Both give the text between to handle_comment if report. parse_pi(i): AssertionError unless '<?' stands at i; up to the first '>', the text from i + 2 for handle_pi. Each returns the position behind the end, and -1 without a call if there is no end."
    source := "Lib/html/parser.py:390-411, 415-428, 432-441, 444-453", status := .proven
    prop := ``Hp.ConstructBody, thm := some ``Hp.constructBody_proven
    notes := hpScope },
  { id := "hp-starttag-body", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.parse_starttag", "HTMLParser.handle_startendtag"]
    statement := "parse_starttag(i): the text of the last start tag becomes None, and self.check_for_whole_start_tag(i) gives the end; a negative one is returned. The text up to it is kept for get_starttag_text. The name is read, in lower case, and is lasttag; then attributes, one for each match of attrfind_tolerant, each where the one before ended: the name in lower case, and None without an '=', else the value without its quotes and with its references replaced. If '>' is left, handle_starttag gets them, and then self.set_cdata_mode is called for an element whose content is raw (CDATA_CONTENT_ELEMENTS, noscript with scripting, plaintext) or, with escapable=True, for one of RCDATA_CONTENT_ELEMENTS; if '/>' is left, handle_startendtag; if something else, the whole tag goes to handle_data. The end is returned. handle_startendtag(tag, attrs) is handle_starttag(tag, attrs) and then handle_endtag(tag)."
    source := "Lib/html/parser.py:456-502, 546-548", status := .proven
    prop := ``Hp.StarttagBody, thm := some ``Hp.starttagBody_proven
    notes := hpScope ++ "The loop over the attributes is also stated by the rules AttrRun, which have one outcome." },
  { id := "hp-whole-starttag", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.check_for_whole_start_tag"]
    statement := "check_for_whole_start_tag(i): the end of the match of locatetagend at i + 1 if '>' is its last character, else -1; AssertionError if there is no match. So, in the words of the pattern alone: a result other than -1 is the end of a way to read the pattern from i + 1 on, behind a '>', and an AssertionError means that there is no way to read it. Nothing changes."
    source := "Lib/html/parser.py:57-70, 506-513", status := .proven
    prop := ``Hp.WholeBody, thm := some ``Hp.wholeBody_proven
    notes := hpScope ++ "Reads (RxLaw.lean) says what a pattern can read, by rules." },
  { id := "hp-endtag-body", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.parse_endtag"]
    statement := "parse_endtag(i): AssertionError unless '</' stands at i; -1 if no '>' follows. With a letter behind '</' the tag ends where a start tag would, -1 if it is not whole; its name in lower case goes to handle_endtag, then self.clear_cdata_mode() is called and the end returned; its attributes are dropped. '</>' gives i + 3 without a call. Anything else is self.parse_bogus_comment(i)."
    source := "Lib/html/parser.py:516-543", status := .proven
    prop := ``Hp.EndtagBody, thm := some ``Hp.endtagBody_proven
    notes := hpScope },
  { id := "hp-feed-ends", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.feed", "HTMLParser.close", "HTMLParser.goahead"]
    statement := "feed(data) and close() of an HTMLParser in any state end, for every text and any handlers that return or raise, also ones that change the parser or call it."
    source := "invariant (no hang)", status := .proven
    prop := ``Hp.FeedEnds, thm := some ``Hp.feedEnds_proven
    notes := hpReal ++ "Hp/Ends.lean: each pass of goahead moves on in the text that it holds in a variable, whatever the handlers do to self.rawdata. An exception is an end. A handler that never returns is excluded (Fair)." },
  { id := "hp-accounted", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.feed", "HTMLParser.close", "HTMLParser.goahead", "HTMLParser.parse_starttag", "HTMLParser.parse_endtag", "HTMLParser.parse_html_declaration", "HTMLParser.parse_comment", "HTMLParser.parse_bogus_comment", "HTMLParser.parse_pi"]
    statement := "An HTMLParser that is initialised, whatever it did before, fed with any texts and closed raises, or the texts one after another are cut into pieces such that every piece makes one call, which says it, at the getpos() of its beginning: data is the piece, or html.unescape of it with convert_charrefs; '<' name ... '>' and '</' name ... '>' are a start tag, a start and end tag or an end tag with the name in lower case; '&#' n and '&' n, with or without ';', the reference n; '<!--' c and one of its ends, '<!' or '</' c '>' the comment c; '<!' d '>', '<?' d '>' and '<![' d ']]>' the declaration, instruction or section d, where the end can be missing (that this is only so at the end of the input is not in the law). Only '</>' makes no call, and a tag that is not finished when the parser is closed, which is then the last piece."
    source := "Doc/library/html.parser.rst:97-101, 105-108, 118-120; docstring at Lib/_markupbase.py:37", status := .proven
    prop := ``Hp.Accounted, thm := some ``Hp.accounted_proven
    notes := hpReal ++ hpRecord ++ "Hp/TokLaw.lean. The attributes of a start tag are not in this law (hp-starttag-body has them), nor which pieces are data." },
  { id := "hp-pieces-plain", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.feed", "HTMLParser.close", "HTMLParser.goahead"]
    statement := "For every setting of convert_charrefs, scripting and the CDATA sections, and every text without '&' and quotes: however it is cut into pieces that are fed one after another before close(), the handlers get the same calls with the same arguments in the same order, but for how data is cut into calls of handle_data; or the same exception."
    source := "Doc/library/html.parser.rst:99-101, 356-358", status := .proven
    prop := ``Hp.PlainPieces, thm := some ``Hp.plainPieces_proven
    notes := hpReal ++ hpRecord ++ "Hp/Halt.lean, Chunk.lean. With '&' or quotes it is false for some texts: hp-pieces-quote, hp-pieces-reference, hp-pieces-entity; hp-pieces-most says for which it seems to hold. That the positions of calls that are not data agree is not stated." },
  { id := "hp-pieces-quote", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.goahead", "HTMLParser.check_for_whole_start_tag"]
    statement := "The law of hp-pieces-plain holds for every text without '&', quotes or not."
    source := "Doc/library/html.parser.rst:99-101, 356-358", status := .refuted
    prop := ``Hp.QuotePieces, thm := some ``Hp.quotePieces_refuted
    bug := some "textlibs-html-parser-quote-chunking"
    notes := hpReal ++ hpRecord ++ "bugs/textlibs-html-parser-quote-chunking.yaml." },
  { id := "hp-pieces-reference", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.goahead"]
    statement := "With convert_charrefs, the law of hp-pieces-plain holds for every text without quotes."
    source := "Doc/library/html.parser.rst:99-101, 356-358", status := .refuted
    prop := ``Hp.ReferencePieces, thm := some ``Hp.referencePieces_refuted
    bug := some "textlibs-html-parser-charref-chunking"
    notes := hpReal ++ hpRecord ++ "bugs/textlibs-html-parser-charref-chunking.yaml: a numeric reference of more than 34 characters." },
  { id := "hp-pieces-entity", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.goahead"]
    statement := "Without convert_charrefs, the law of hp-pieces-plain holds for every text without quotes."
    source := "Doc/library/html.parser.rst:99-101, 356-358", status := .refuted
    prop := ``Hp.EntityPieces, thm := some ``Hp.entityPieces_refuted
    bug := some "textlibs-html-parser-entity-chunking"
    notes := hpReal ++ hpRecord ++ "bugs/textlibs-html-parser-entity-chunking.yaml: '&amp--' and '>'." },
  { id := "hp-pieces-most", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.goahead"]
    statement := "The law of hp-pieces-plain holds for every text that has none of these: a quoted value with a '>' in it whose '=' has white space, a quote or '/' before it or white space behind it; with convert_charrefs, '&#' or '&#x' and 30 hexadecimal digits; without it, '&', a name of letters and digits, and '-' or '.'."
    source := "Doc/library/html.parser.rst:99-101, 356-358", status := .open
    prop := ``Hp.MostPieces
    notes := "Not proved: Halt.lean needs that the patterns read a quoted value alike with and without the text behind it, and that html.unescape of a text is that of its parts where data is cut. A search on 3.15.2 with 51924 texts from the grammar of the difftest, damaged and cut at random, found no difference; with the three kinds of text left in there are some." },
  { id := "hp-charref-number", pyFile := "Lib/html/parser.py", pyFns := ["HTMLParser.goahead"]
    statement := "What handle_charref gets is a number: decimal digits, or 'x' or 'X' and hexadecimal digits."
    source := "Doc/library/html.parser.rst:184-187", status := .refuted
    prop := ``Hp.CharrefNumbers, thm := some ``Hp.charrefNumbers_refuted
    bug := some "textlibs-html-parser-charref-letter"
    notes := hpReal ++ hpRecord ++ "bugs/textlibs-html-parser-charref-letter.yaml: '&#12a <b>c</b>' gives one call with '12a <b>c</b>'." }
]

end PyLean.TextLibs
