import PyLean.Registry
import PyLean.CoreLibs.ConfigMod.Stage1
import PyLean.CoreLibs.ConfigMod.RoundTrip
import PyLean.CoreLibs.ConfigMod.ViewRows

/-! Lib/configparser.py. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean.Registry

def scope : String := "repr(), format() and every other call of something outside are any functions of the state, which may raise and change what is outside of the parser, but not the parser. "
/-- What the entries about the parser take for granted. -/
def limits : String := scope ++ "Limits: a parser is its dicts of sections, defaults, proxies and converters, and dict_type behaves as dict does; names of sections and keys are hashable values with a plain ==, for which 1 and True are two names, and optionxform gives a str; the options of the constructor do not change during a call; keyword arguments that no method knows are not modelled; the text of a SectionProxy or a partial inside of another text is not that of Python, nor is a lone surrogate in the text of a ValueError, and an int of more than 4300 digits has a text here; a SectionProxy counts as true, also an empty one. A parser, its proxies and its converters are one state, so that the reference from these to the parser is not stated. Where a loop over something outside has a number of passes n, running out of them is an outcome of the model and none of Python. "
def entries : List PyLean.Registry.Entry := [
  { id := "configparser-given-errors", pyFile := "Lib/configparser.py"
    pyFns := ["Error.__init__", "InterpolationError.__init__", "InvalidWriteError.__init__"]
    statement := "Error(msg) and InvalidWriteError(msg) have the message msg and the args (msg,), and no other attribute. InterpolationError(option, section, msg), also as InterpolationSyntaxError, has the message msg, the attributes option and section, and the args (option, section, msg). Whatever the values are. No other functions have these outcomes. Refuted: args with the message alone; empty args; option and section exchanged; InvalidWriteError as an Error."
    source := "Lib/configparser.py:179-181, 265-269 and 385-386", status := .proven
    prop := ``GivenBoth, thm := some ``givenBoth_proven, notes := "The default '' of msg is the caller's. The values are of any type. Error.__repr__, which is also __str__, returns message." },
  { id := "configparser-errors", pyFile := "Lib/configparser.py"
    pyFns := ["NoSectionError.__init__", "DuplicateSectionError.__init__", "DuplicateOptionError.__init__", "NoOptionError.__init__", "InterpolationMissingOptionError.__init__", "InterpolationDepthError.__init__", "MissingSectionHeaderError.__init__", "MultilineContinuationError.__init__"]
    statement := "The exact text, args and attributes of eight exceptions, for all values. The repr of each value is asked for in the order of the source, which is not always that of the text; an exception of one passes, and what they change stays. The duplicate errors say 'While reading from SOURCE [line NN]: section' (or option) if there is a source, without the line if that is None, and 'Section' or 'Option' if there is no source, even if there is a line. The line has two places at least in them, and is a plain %d in the other two. The depth error says 10 steps. No other function has these outcomes."
    source := "Lib/configparser.py:192-195, 206-221, 231-248, 254-259, 275-281, 295-302, 343-351 and 356-365", status := .proven
    prop := ``ErrorsRow, thm := some ``errorsRow_proven, notes := scope ++ "The defaults of source and lineno are None. A class derived from one of these is out of scope. The text of a SectionProxy or a partial among the values is not that of Python, and an int of more than 4300 digits has a text here." },
  { id := "configparser-parsing-error", pyFile := "Lib/configparser.py"
    pyFns := ["ParsingError.__init__", "ParsingError.append", "ParsingError.combine", "ParsingError._raise_all"]
    statement := "ParsingError(source) has the text 'Source contains parsing errors: SOURCE', the attribute source, no errors, and args (source,); with a line number and a line it appends them. append puts the pair at the end of errors and '\\n\\t[line NN]: LINE' at the end of the message, the number formatted first; if that raises, the pair is in errors and the message is as before. combine does the same with every pair of every exception that the iterator gives, and changes the message at its end only: if the iterator or a repr raises, the pairs so far are in errors. _raise_all raises the first exception that the iterator gives, combined with the others; it raises nothing if there is none, and also if a StopIteration comes from any call in it. Exact for every iterator, and no other function has these outcomes."
    source := "Lib/configparser.py:308-336", status := .proven
    prop := ``ParsingRow, thm := some ``parsingRow_proven, notes := scope ++ "message is a str, as the constructor makes it; the others are exceptions of this module. A loop of the model ends after n items, for a parameter n; that outcome is none of Python. A number of values after source other than none and two is the TypeError of append, not modelled. combine returns the exception itself; that is stated in _raise_all, which raises it. The text of a SectionProxy or a partial among the values is not that of Python." },
  { id := "configparser-raise-all-law", pyFile := "Lib/configparser.py"
    pyFns := ["ParsingError._raise_all", "ParsingError.combine"]
    statement := "For a list of parsing errors whose lines have a repr: an empty list raises nothing. Else the first exception is raised, with its class, source and args, with the pairs of all in their order, and with the text of every pair of the others after its own message. No pair is lost or stands twice, also for a MissingSectionHeaderError, whose own line is not a pair."
    source := "Lib/configparser.py:320-336", status := .proven
    prop := ``RaiseAllLaw, thm := some ``raiseAllLaw_proven, notes := "repr() and format() give a text and change nothing; that is the case for the str and int that the reader puts there. The messages of the others are lost, their pairs are not." },
  { id := "configparser-comments", pyFile := "Lib/configparser.py"
    pyFns := ["_Line.__new__", "_Line.__init__", "_CommentSpec.__init__", "_CommentSpec.strip", "_CommentSpec.wrap"]
    statement := "wrap(line) is a str equal to the line. Its clean is the line without white space at both ends, and then: empty, if one of the prefixes for whole lines is at the beginning; else what is before the first inline prefix that stands at the beginning or after a white space character, without white space at the end. The first place counts, not the order of the prefixes, and a prefix inside a word is none. has_comments says whether that took anything away. strip is this second step alone. For every list of prefixes, also an empty one or one with an empty prefix. No other line has these values."
    source := "Lib/configparser.py:579-606", status := .proven
    prop := ``CommentRow, thm := some ``commentRow_proven, notes := "For a line with no newline inside, that is, none but at its ends; the regular expression stops at a newline, and the model and its difftest have that case too, but this statement does not. A line is a str. White space is what str.isspace says." },
  { id := "configparser-patterns", pyFile := "Lib/configparser.py", pyFns := []
    statement := "What the regular expressions match, said without them. SECTCRE: a [, a name that is not empty and has no newline, and the last ] before a newline; the rest is ignored. OPTCRE and OPTCRE_NV, for any list of delimiters: if a delimiter begins anywhere, the option, white space, a delimiter and the value without white space in front; the option does not end in white space and no delimiter begins inside of it; the delimiter is the first of the list that begins at its place, and none begins after more white space. If none begins: no match, or with OPTCRE_NV the whole text without a delimiter and a value. The keys of the interpolations: '%(' or '${', a name that is not empty and goes up to the first ) or }, and ')s' or '}'. GETTERCRE: 'get', a name that is not empty, and the end or one last newline."
    source := "Lib/configparser.py:429, 490, 613-649, 674-680 and 1378", status := .proven
    prop := ``PatternLaw, thm := some ``patternLaw_proven, notes := "For the options: a text with no newline inside, and for OPTCRE_NV without white space at its end; clean has none. The expressions of the model are compared with those of re by the difftest." },
  { id := "configparser-constant-bodies", pyFile := "Lib/configparser.py"
    pyFns := ["Error.__repr__", "RawConfigParser.defaults", "RawConfigParser.converters", "SectionProxy.parser", "SectionProxy.name", "_UnnamedSection.__repr__", "UnnamedSectionDisabledError.__init__", "_ReadState.__init__", "Interpolation.before_get", "Interpolation.before_set", "Interpolation.before_read", "Interpolation.before_write"]
    statement := "These bodies are constant or give one attribute. defaults() and converters give the object in _defaults and _converters itself, parser and name of a proxy that in _parser and _name, repr() of an Error its message; nothing changes. repr(UNNAMED_SECTION) is '<UNNAMED_SECTION>'. UnnamedSectionDisabledError() has the message 'Support for UNNAMED_SECTION is disabled.', which is its only arg, and no other attribute. A new _ReadState has an empty set and an empty list, no section, name or option, and the numbers 0. The four methods of Interpolation return the value that they get; parser, section, option and defaults are not looked at, and nothing changes. before_read and before_write are the same for the two classes derived from it."
    source := "Lib/configparser.py:183-184, 371-372, 377-378, 401-411, 562-573, 702-703, 1263-1265 and 1344-1352", status := .proven
    prop := ``ConstRow, thm := some ``constRow_proven, notes := "Constant bodies, so a short proof. Objects are abstract references. A repr that is no str is the TypeError of the caller. cur_indent_level is no attribute of a new _ReadState; the reader sets it before it asks for it, and the model has 0 there." },
  { id := "configparser-reader-lines", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser._handle_continuation_line", "RawConfigParser._handle_header", "RawConfigParser._handle_option", "RawConfigParser._handle_rest"]
    statement := "The four steps of the reader, exact from every state: value or exception, and the new state. Continuation: only with an open section, an option with a name and more white space than its line; then the clean line is appended to the value, or it is a MultilineContinuationError if that is None. Header: an open section of a strict parser that this source has had is a DuplicateSectionError; the default one is the defaults and may come twice; a new one gets an empty dict and a proxy; the option is closed. Option: a line that the expression does not match, or without a name, is a ParsingError that is kept; in the second case the empty name is still stored. The name is stripped at its end, goes through optionxform, and twice the same is a DuplicateOptionError for a strict parser; the value is a list with one text, or None. Rest: with allow_unnamed_section and no section UNNAMED_SECTION is opened first; then a header, a MissingSectionHeaderError or an option. No other function has these outcomes."
    source := "Lib/configparser.py:1113-1184", status := .proven
    prop := ``LineRow, thm := some ``lineRow_proven, notes := limits ++ "What the expressions match is configparser-patterns." },
  { id := "configparser-reader", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser._read_inner", "RawConfigParser._join_multiline_values", "RawConfigParser._read"]
    statement := "_read_inner, for any iterable of lines that may raise at each step: each line is made a _Line, numbered from 1. An empty clean line adds an empty text to the value of the open option if there was no comment on it, the option has a name and its value is not None; with empty_lines_in_values=False it ends the value instead. Any other line has as its indent the place of its first character that is no white space, and is a continuation or one of the rest. The errors that were kept are returned. _join_multiline_values joins each list by newlines and strips its end, for the defaults and then for every section, and gives every value to before_read, in order; the first exception ends it. _read raises the kept errors as one, and joins the values in every case; an exception of the joining replaces one of the reading. No other function has these outcomes."
    source := "Lib/configparser.py:1063-1111 and 1186-1196", status := .proven
    prop := ``ReadRow, thm := some ``readRow_proven, notes := limits ++ "The lines are str; bytes are a TypeError of re, not modelled. How the errors become one is configparser-parsing-error." },
  { id := "configparser-read-files", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.read", "RawConfigParser.read_file"]
    statement := "read: io.text_encoding first; a str, bytes or path is one name, all else is iterated. Each file is opened, read by the method _read with its name, and closed whatever that does. An OSError of opening, reading or closing, and no other exception, leaves the file out of the result; what was read stays. The result has the names in order, for a path os.fspath of it. read_file: a source None is f.name, or '<???>' if that is an AttributeError; any other exception passes. For every _read, also of a subclass, and no other function has these outcomes."
    source := "Lib/configparser.py:744-784", status := .proven
    prop := ``FilesRow, thm := some ``filesRow_proven, notes := limits },
  { id := "configparser-read-string", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.read_string"]
    statement := "read_string(text, source) is _read on the lines of the text, each with its newline, but for the last one if the text does not end in one; the lines are the only cut of the text for which that holds. The name is the source, and '<???>' for None. Exact, with every outcome of _read."
    source := "Lib/configparser.py:786-789", status := .proven
    prop := ``StringRow, thm := some ``stringRow_proven, notes := limits ++ "The hypothesis says only that an AttributeError is one. The text is a str; another value is a TypeError of io.StringIO. read_file and _read are those of the class." },
  { id := "configparser-read-dict", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.read_dict", "RawConfigParser._read_defaults", "ConfigParser._read_defaults"]
    statement := "read_dict: for each pair of items(), str() of the name unless it is UNNAMED_SECTION, and add_section; its DuplicateSectionError or ValueError pass only if the parser is strict and this dict has had the name. Then for each option str(), optionxform, and str() of the value unless that is None; twice the same option in this dict is a DuplicateOptionError for a strict parser, and else set() is called. RawConfigParser._read_defaults stores each value as it is under optionxform of its key. ConfigParser._read_defaults calls read_dict with the defaults as the default section, with no interpolation meanwhile, and puts the interpolation back also after an exception. Any call may raise, and what was done before stays. For every add_section, set and read_dict, also of a subclass; no other function has these outcomes."
    source := "Lib/configparser.py:791-821, 1198-1202 and 1286-1297", status := .proven
    prop := ``DictRow, thm := some ``dictRow_proven, notes := limits },
  { id := "configparser-sections-change", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.add_section", "RawConfigParser.remove_section", "RawConfigParser.__getitem__", "RawConfigParser.__setitem__", "RawConfigParser.__delitem__", "RawConfigParser.popitem"]
    statement := "add_section: ValueError with the repr for the default section, for UNNAMED_SECTION the AttributeError of a parser whose constructor has not set _allow_unnamed_section yet, UnnamedSectionDisabledError, DuplicateSectionError, in this order; else a new empty dict and a proxy. remove_section removes both and says whether the section was there. parser[name] is the proxy that was made with the section, or KeyError(name). parser[name] = value does nothing if the value is that proxy itself; else the options of the section are dropped and read_dict reads the value. del parser[name] is a ValueError for the default section and KeyError(name) for one that is not there. popitem removes the first section and gives its name and proxy, or is KeyError(). Exact, and no other function has these outcomes."
    source := "Lib/configparser.py:710-726, 919-930, 1020-1051", status := .proven
    prop := ``SectionRow, thm := some ``sectionRow_proven, notes := limits ++ "Every section has a proxy, as add_section and the reader make it; if the making of a proxy raised, remove_section has a KeyError that the model does not have." },
  { id := "configparser-sections-look", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.sections", "RawConfigParser.has_section", "RawConfigParser.__contains__", "RawConfigParser.__len__", "RawConfigParser.__iter__"]
    statement := "sections() is the list of the names in order, without the default one. Iterating the parser gives the default name and then these; len() is their number; has_section says whether a name is in the first, `in` whether it is in the second. None of these changes anything. After add_section(name) without an exception the name was in neither, and is now the last; after remove_section(name) that gives True it is gone and the others are as they were."
    source := "Lib/configparser.py:705-708, 728-733, 1053-1061, with 710-726 and 1020-1026", status := .proven
    prop := ``KeysLaw, thm := some ``keysLaw_proven, notes := limits ++ "An iterator is modelled by the names it gives if the parser does not change meanwhile." },
  { id := "configparser-options", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.options", "RawConfigParser.set", "RawConfigParser.remove_option", "RawConfigParser.has_option", "RawConfigParser.optionxform"]
    statement := "options(section): the names of the section, then those of the defaults that it does not have, or NoSectionError. set: a true value goes through before_set first, before the section is looked at; a false or the default section means the defaults, one that is not there is a NoSectionError, and only then optionxform is called and the value stored. remove_option works on the same dict and says whether the option was there. has_option looks into the section and the defaults, and gives False without a call of optionxform for a section that is not there. optionxform is str.lower, and an AttributeError for what is no str. Exact, and no other function has these outcomes."
    source := "Lib/configparser.py:735-742, 932-961 and 1005-1018", status := .proven
    prop := ``OptionRow, thm := some ``optionRow_proven, notes := limits ++ "In optionxform an object of another type has no method lower." },
  { id := "configparser-get", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser._unify_values", "RawConfigParser.get"]
    statement := "_unify_values gives three dicts, searched in this order: vars, with str() of each value that is not None and optionxform of each key; the section; the defaults. NoSectionError if the section is not there and is not the default one. get: that error gives the fallback if there is one; then optionxform; the first dict that has the name gives the value, else the fallback or NoOptionError with the name after optionxform. The value goes to before_get unless raw is true or it is None; a fallback never does. items(section): the options of the defaults and then of the section, with vars over both but no name of vars alone; each value goes to before_get, also None, unless raw is true. For any before_get; any call may raise. Exact, and no other function has these outcomes."
    source := "Lib/configparser.py:823-858, 889-917 and 1204-1222", status := .proven
    prop := ``GetRow, thm := some ``getRow_proven, notes := limits ++ "items is stated here for a section and any before_get, and as a whole in configparser-items. vars is any object with items(). raw is a bool." },
  { id := "configparser-items", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.items"]
    statement := "items(section) gives the list of the options of the defaults and then of the section, as configparser-get says, with the before_get of the interpolation that the parser has. items() gives a new ItemsView of the parser; raw and vars are not looked at, nothing is asked of the parser and nothing changes. Iterating that view gives, for the parser as it is then, the pair (default section, its proxy) and then (name, proxy) for each section in order, where the proxy is the object that parser[name] gives, and changes nothing. If a name has no proxy, the first such name is a KeyError(name). Exact, and no other function has these outcomes."
    source := "Lib/configparser.py:889-917, Lib/_collections_abc.py:811-813 and 882-884, Doc/library/configparser.rst:1214-1222", status := .proven
    prop := ``ItemsRow, thm := some ``itemsRow_proven, notes := limits ++ "The view is iterated to its end without a change of the parser meanwhile; a change of the sections then is a RuntimeError of dict. Its other methods are those of collections.abc.ItemsView. raw is a bool. __iter__ and __getitem__ are those of the class. A name without a proxy comes only from an add_section that raised in between." },
  { id := "configparser-convert", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser._get", "RawConfigParser._get_conv", "RawConfigParser._convert_to_boolean", "RawConfigParser.getboolean"]
    statement := "_get calls get and then the converter. _get_conv does so without the fallback, and a NoSectionError or NoOptionError of either gives the fallback if there is one; every other exception passes. getboolean is _get_conv with _convert_to_boolean. That looks up value.lower() in BOOLEAN_STATES: its value, a ValueError 'Not a boolean: ...', or an AttributeError for what is no str. For every method get; exact, and no other function has these outcomes."
    source := "Lib/configparser.py:860-871, 884-887 and 1224-1229", status := .proven
    prop := ``ConvertRow, thm := some ``convertRow_proven, notes := limits ++ "An object of another type has no method lower. getboolean of an option without a value is an AttributeError; upstream gh-155436." },
  { id := "configparser-numbers", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.getint", "RawConfigParser.getfloat"]
    statement := "getint(section, option) is get(section, option, raw, vars) without the fallback, and then int() of the value; getfloat is the same with float(). A NoSectionError or NoOptionError of get or of the conversion gives the fallback if there is one, else it passes, as does every other exception, also the ValueError of a text that is no number. For every method get, and int() and float() as two calls that may do anything. Exact, and no other function has these outcomes. Refuted: getint with float(), getfloat with int(), and either without a conversion."
    source := "Lib/configparser.py:874-882, with 860-871", status := .proven
    prop := ``NumberRow, thm := some ``numberRow_proven, notes := limits ++ "What int() and float() give is not stated here: they are the builtins, each one call on the value." },
  { id := "configparser-types", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser._validate_value_types", "ConfigParser.set", "ConfigParser.add_section"]
    statement := "_validate_value_types looks at the section, the option and the value in this order: for UNNAMED_SECTION the AttributeError of a parser whose constructor has not set _allow_unnamed_section yet, UnnamedSectionDisabledError, or a TypeError with one of three texts for what is no str. A value that is no str passes only with allow_no_value and if it is false; its truth is asked for only then. ConfigParser.set and add_section do this first and then what RawConfigParser does. Exact, and no other function has these outcomes."
    source := "Lib/configparser.py:1242-1261 and 1273-1284", status := .proven
    prop := ``TypesRow, thm := some ``typesRow_proven, notes := limits },
  { id := "configparser-converters", pyFile := "Lib/configparser.py"
    pyFns := ["ConverterMapping.__init__", "ConverterMapping.__getitem__", "ConverterMapping.__setitem__", "ConverterMapping.__delitem__", "ConverterMapping.__iter__", "ConverterMapping.__len__"]
    statement := "A new mapping has None for each name of dir(parser) of the form get<name> that is callable, in order. m[key] = f: a ValueError for a key that is no str, with its text and type, or for the empty one; else the value is stored, and get<key> is set on the parser and on the proxies of all its sections. del m[key]: KeyError(key) for what is no str, the empty one or one that is not there; else it is gone, and get<key> is taken from the parser and the proxies that have it. m[key] is the value or KeyError(key); iterating gives the names in the order of the dict of the mapping, so the order in which they were first set, and len their number. Exact, and no other function has these outcomes."
    source := "Lib/configparser.py:1378-1426", status := .proven
    prop := ``ConverterRow, thm := some ``converterRow_proven, notes := limits ++ "An iterator is modelled by the names it gives if the mapping does not change meanwhile. A key that is no str does not add to a str. A getter of the class is not taken away by del; that is why deletion looks at the attributes of the object alone." },
  { id := "configparser-proxy", pyFile := "Lib/configparser.py"
    pyFns := ["SectionProxy.__init__", "SectionProxy.__repr__", "SectionProxy.__getitem__", "SectionProxy.__setitem__", "SectionProxy.__delitem__", "SectionProxy.__contains__", "SectionProxy.__len__", "SectionProxy.__iter__", "SectionProxy._options"]
    statement := "A new proxy has the parser, the name and one attribute get<name> for each converter, with the getter of the parser behind it; an attribute that the parser does not have is an AttributeError. repr() is <Section: NAME>. proxy[key] asks has_option, then get, else KeyError(key). Setting checks the types and calls set of the parser, also of a subclass. Deleting is a KeyError(key) unless has_option and then remove_option are true. `in` is has_option. _options() is options() of the section, or the dict of the defaults for the default one; len() and iterating go over it. Exact, and no other function has these outcomes."
    source := "Lib/configparser.py:1303-1342", status := .proven
    prop := ``ProxyRow, thm := some ``proxyRow_proven, notes := limits ++ "The class of the parser is one of the module, but for get and set, which are any methods." },
  { id := "configparser-proxy-get", pyFile := "Lib/configparser.py"
    pyFns := ["SectionProxy.get"]
    statement := "proxy.get(option, fallback) is parser.get(name, option, fallback=fallback), with raw and vars; so an option that is not there gives None and no exception if no fallback was given. With _impl, as in proxy.getint, it is that getter with the same arguments. Exact."
    source := "Lib/configparser.py:1354-1367", status := .proven
    prop := ``ProxyGetRow, thm := some ``proxyGetRow_proven, notes := limits ++ "_impl is a getter of the parser, as the constructor sets it." },
  { id := "configparser-init", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.__init__"]
    statement := "The constructor sets the dicts, the expressions for the delimiters and allow_no_value, the converters, the proxy of the default section and the interpolation: the one of the class if none is given, Interpolation() for None, the object itself if it is an Interpolation, and else a TypeError with its type. Then the converters that were given are set one by one, and the defaults, if they are true, are read by _read_defaults, also of a subclass. In this order; the first exception ends it. The attribute _allow_unnamed_section is set after that: a ConfigParser whose default section is UNNAMED_SECTION and whose defaults are true is, whether or not allow_unnamed_section is true, the AttributeError '<class name>' object has no attribute '_allow_unnamed_section', and nothing but their truth is asked of the defaults. Exact, and no other function has these outcomes."
    source := "Lib/configparser.py:656-700", status := .proven
    prop := ``InitBoth, thm := some ``initBoth_proven, notes := limits ++ "delimiters and the prefixes are tuples of str. converters is a dict, and the expressions are those of the class. _allow_unnamed_section is the only attribute whose absence is modelled; a _read_defaults of a subclass that reads a source would see it too, and is out of scope. The hypothesis says only that an AttributeError is no ValueError and no DuplicateSectionError. RawConfigParser._read_defaults does not ask for the attribute." },
  { id := "configparser-write", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser._validate_key_contents", "RawConfigParser._write_section", "RawConfigParser.write"]
    statement := "_validate_key_contents: InvalidWriteError for a key that begins like a section header, or has one of the delimiters in it; the first in the order of the parser is named. _write_section: '[NAME]' unless it is the unnamed one; for each option the check, before_write, and one call of write with the name, the delimiter and str(value) with every line end as newline and tab, or the name alone for None with allow_no_value; then an empty line. write: the defaults if there are any, the unnamed section if it has options, then the sections in order. Every call may raise, and what was written before stays. Exact, and no other function has these outcomes."
    source := "Lib/configparser.py:963-1003 and 1231-1240", status := .proven
    prop := ``WriteRow, thm := some ``writeRow_proven, notes := limits ++ "The keys are str. A delimiter '' is in every key." },
  { id := "configparser-basic", pyFile := "Lib/configparser.py"
    pyFns := ["BasicInterpolation._interpolate_some", "BasicInterpolation.before_get"]
    statement := "The value is cut at each %: %% gives one %; %(name)s the value of optionxform(name) in the dicts, which is worked on in the same way if it has a % in it; anything else is an InterpolationSyntaxError with the rest of the text in it, and a name that is not there an InterpolationMissingOptionError. At each level the raw value is asked for by get first, for the texts of the errors, and level 11 is an InterpolationDepthError. before_get joins the pieces. For any get; exact in value, exceptions and calls, and no other function has these outcomes."
    source := "Lib/configparser.py:431-434 and 444-483", status := .proven
    prop := ``BasicRow, thm := some ``basicRow_proven, notes := limits ++ "The cut at the first character is stated on its own, without the search. What a reference is, is configparser-patterns. An object of another type has no method find." },
  { id := "configparser-extended", pyFile := "Lib/configparser.py"
    pyFns := ["ExtendedInterpolation._interpolate_some", "ExtendedInterpolation.before_get"]
    statement := "The same with $: $$ gives one $; ${name} the value in the dicts, ${section:name} what get gives raw for them, with optionxform of the name before; more than one colon is an error. A value None gives nothing. A KeyError, NoSectionError or NoOptionError in this is an InterpolationMissingOptionError. A value with a $ in it is worked on with the raw items of its section as the only dict. Depth and syntax errors as with %. For any get and items; exact in value, exceptions and calls, and no other function has these outcomes."
    source := "Lib/configparser.py:492-495 and 505-559", status := .proven
    prop := ``ExtendedRow, thm := some ``extendedRow_proven, notes := limits ++ "vars are not in the dict of a value inside of another one, see configparser-vars-in-references. An object of another type has no method find." },
  { id := "configparser-before-set", pyFile := "Lib/configparser.py"
    pyFns := ["BasicInterpolation.before_set", "ExtendedInterpolation.before_set"]
    statement := "A str passes if no % (or $) is left after all %% are taken out from the left, and then all references %(name)s (or ${name}), the first one first; both are stated without the search. Else it is a ValueError 'invalid interpolation syntax in REPR at position N', where N is the place in what is left, and not in the value. What is no str is an AttributeError for replace. Nothing changes and nothing else is looked at. No other function has these outcomes."
    source := "Lib/configparser.py:436-442 and 497-503", status := .proven
    prop := ``BeforeSetRow, thm := some ``beforeSetRow_proven, notes := limits ++ "An object of another type has no method replace." },
  { id := "configparser-strict-law", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser._read_inner", "RawConfigParser._handle_header", "RawConfigParser._handle_option", "RawConfigParser._handle_continuation_line", "RawConfigParser._handle_rest"]
    statement := "A strict parser loses nothing without an error: if a source is read to its end, then at every place in it each option that it has given so far has at the end of the source the value from that place, perhaps with more lines behind it, and no section is gone. For all lines, constructor options and states."
    source := "Lib/configparser.py:1085-1184, Doc/library/configparser.rst:962-966", status := .proven
    prop := ``StrictLaw, thm := some ``strictLaw_proven, notes := limits ++ "The lines are a list. The default section is not among the others, which add_section and the reader see to. The values are the lists of the reader, before they are joined." },
  { id := "configparser-line-numbers", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser._read_inner", "RawConfigParser._handle_option", "RawConfigParser._handle_rest"]
    statement := "The reader goes on after a line that it cannot read: each kept error is a ParsingError with the name of the source and one pair, the number of the line from 1 on and the line itself, and the numbers grow. For all lines, constructor options and states."
    source := "Lib/configparser.py:1085-1184", status := .proven
    prop := ``LineNumberLaw, thm := some ``lineNumberLaw_proven, notes := limits ++ "The lines are a list." },
  { id := "configparser-interpolation-ends", pyFile := "Lib/configparser.py"
    pyFns := ["BasicInterpolation._interpolate_some", "ExtendedInterpolation._interpolate_some", "RawConfigParser.get"]
    statement := "get() ends for both interpolations, whatever the values are and also if they refer to each other in a circle: for a text of L characters L + 1 passes are enough, and ten levels."
    source := "Lib/configparser.py:444-483, 505-559 and 823-858", status := .proven
    prop := ``EndsLaw, thm := some ``endsLaw_proven, notes := limits ++ "Without vars. The calls of something outside end. How many references are followed in all is not bounded here." },
  { id := "configparser-set-get-law", pyFile := "Lib/configparser.py"
    pyFns := ["ConfigParser.set", "RawConfigParser.get", "BasicInterpolation.before_set", "ExtendedInterpolation.before_set"]
    statement := "A value that is set can be got back: for every text v, with each % doubled for BasicInterpolation, each $ for ExtendedInterpolation and as it is without an interpolation, ConfigParser.set accepts it, get gives v, and get with raw=True gives what was set."
    source := "Lib/configparser.py:1273-1277, 823-858, 431-559", status := .proven
    prop := ``SetGetLaw, thm := some ``setGetLaw_proven, notes := limits ++ "optionxform is a function of the name without another effect. The name of the section is not empty, for an empty one means the defaults in set and not in get; the section is there, and the default one is not among the others. The interpolation is one of the module." },
  { id := "configparser-write-read-law", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.write", "RawConfigParser._write_section", "RawConfigParser._validate_key_contents", "RawConfigParser.read_string", "RawConfigParser._read", "RawConfigParser._join_multiline_values"]
    statement := "What write writes is read back: for every parser with the contents below, write gives no error and changes nothing, and a new parser with the same arguments reads the text without an error to the same sections, options, values and defaults, all in the same order. The contents: no unnamed section; names of sections that differ from each other and from the default one, not empty; names of options that differ in their dict, are as optionxform leaves them, are not empty, have no white space at their end and are not refused by write. A value is a str whose first line, written behind the name and the delimiter, is an option with this name and value and no header, and whose other lines are kept, or empty if empty_lines_in_values is true; it has no carriage return and no white space at its end. Or it is None with allow_no_value and a name without a delimiter in it. Every line that is written, a header too, has no white space at its ends but for the indentation, does not begin with a comment prefix and has no inline comment."
    source := "Lib/configparser.py:786-789, 963-1003, 1063-1196 and 1231-1240", status := .proven
    prop := ``WriteReadLaw, thm := some ``writeReadLaw_proven, notes := limits ++ "optionxform is a function of the name without another effect; the file puts each text at its end; no interpolation of the user; the converters of the reading parser have their getters. That other contents are not read back is not proven; among 60000 random parsers exactly those with these contents were. The refuted configparser-write-read-back has the cases that write accepts and that are lost." },
  { id := "configparser-write-read-plain", pyFile := "Lib/configparser.py"
    pyFns := []
    statement := "The conditions of configparser-write-read-law for an option, for the default arguments and a value of one line: they hold for every name that is not empty, has no =, no :, no newline and no white space at its ends, does not begin with #, ; or [, and is as optionxform leaves it, and for every value without a newline, a carriage return and white space at its ends, also the empty one."
    source := "Lib/configparser.py:613-685 and 988-1003", status := .proven
    prop := ``PlainLaw, thm := some ``plainLaw_proven, notes := "With spaces around the delimiter." },
  { id := "configparser-set-accepts-readable", pyFile := "Lib/configparser.py"
    pyFns := ["BasicInterpolation.before_set", "ConfigParser.set"]
    statement := "What ConfigParser.set accepts for the only option of a parser is no InterpolationSyntaxError in get."
    source := "Lib/configparser.py:436-442, 1273-1277", status := .refuted
    prop := ``AcceptedReadable, thm := some ``acceptedReadable_refuted, bug := some "corelibs-configparser-set-accepts-bad-syntax", notes := "set takes %(a)%%s, and get refuses it." },
  { id := "configparser-valueless-references", pyFile := "Lib/configparser.py"
    pyFns := ["BasicInterpolation._interpolate_some", "BasicInterpolation.before_get"]
    statement := "With values that are str or None, get with BasicInterpolation is no TypeError."
    source := "Doc/library/configparser.rst:560-564, Lib/configparser.py:474", status := .refuted
    prop := ``NoTypeError, thm := some ``noTypeError_refuted, bug := some "corelibs-configparser-valueless-interpolation", notes := "A reference to an option without a value is one. Known upstream." },
  { id := "configparser-vars-in-references", pyFile := "Lib/configparser.py"
    pyFns := ["ExtendedInterpolation._interpolate_some"]
    statement := "For x = REF(y), y = REF(z), ExtendedInterpolation gives with any vars what BasicInterpolation gives."
    source := "Doc/library/configparser.rst:1172-1180, Lib/configparser.py:550-552", status := .refuted
    prop := ``VarsReach, thm := some ``varsReach_refuted, bug := some "corelibs-configparser-extended-vars-lost", notes := "With vars {z: 1} it is an InterpolationMissingOptionError. Known upstream." },
  { id := "configparser-items-as-get", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.items", "RawConfigParser.get"]
    statement := "items(section) gives for each option the value that get gives."
    source := "Doc/library/configparser.rst:1220-1222, Lib/configparser.py:854 and 912-917", status := .refuted
    prop := ``ItemsAsGet, thm := some ``itemsAsGet_refuted, bug := some "corelibs-configparser-items-valueless", notes := "For an option without a value it is an empty str and None." },
  { id := "configparser-read-leaves-values", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser._join_multiline_values", "RawConfigParser._read"]
    statement := "Reading an empty text changes no value."
    source := "Lib/configparser.py:1186-1196", status := .refuted
    prop := ``ReadLeaves, thm := some ``readLeaves_refuted, bug := some "corelibs-configparser-read-joins-lists", notes := "A list that RawConfigParser.set has stored becomes a str. Without an interpolation of the user." },
  { id := "configparser-write-read-back", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.write", "RawConfigParser._validate_key_contents"]
    statement := "What write writes without an exception for one section with one option is read back as the same."
    source := "Doc/library/configparser.rst:1245-1247, Lib/configparser.py:1231-1240", status := .refuted
    prop := ``WriteReadBack, thm := some ``writeReadBack_refuted, bug := some "corelibs-configparser-comment-key-lost", notes := "The option #k is written and read as a comment. Known upstream. Other contents that are lost or changed: white space around a name or value, a line of a value that begins with a comment prefix or white space, an empty name of a section or option, None without allow_no_value; a name that begins with [ if there is a ] in the value, which is read as a header. With allow_unnamed_section the reader adds an empty unnamed section." },
  { id := "configparser-init-complete", pyFile := "Lib/configparser.py"
    pyFns := ["RawConfigParser.__init__"]
    statement := "With allow_unnamed_section=True the constructor of ConfigParser never ends in the AttributeError for an attribute that the new parser does not have yet."
    source := "Lib/configparser.py:696-700 and 1251-1253", status := .refuted
    prop := ``InitComplete, thm := some ``initComplete_refuted, bug := some "corelibs-configparser-init-unnamed-defaults", notes := "default_section=UNNAMED_SECTION with defaults: _read_defaults calls add_section before _allow_unnamed_section is set." }
  ]
end PyLean.CoreLibs.ConfigMod
