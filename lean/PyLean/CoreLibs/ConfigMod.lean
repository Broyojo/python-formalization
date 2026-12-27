import PyLean.Registry
import PyLean.CoreLibs.ConfigMod.Stage1

/-! Lib/configparser.py. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean.Registry

def scope : String := "repr(), format() and every other call of something outside are any functions of the state, which may raise and change what is outside of the parser, but not the parser. "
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
    prop := ``ErrorsRow, thm := some ``errorsRow_proven, notes := scope ++ "The defaults of source and lineno are None. A class derived from one of these is out of scope." },
  { id := "configparser-parsing-error", pyFile := "Lib/configparser.py"
    pyFns := ["ParsingError.__init__", "ParsingError.append", "ParsingError.combine", "ParsingError._raise_all"]
    statement := "ParsingError(source) has the text 'Source contains parsing errors: SOURCE', the attribute source, no errors, and args (source,); with a line number and a line it appends them. append puts the pair at the end of errors and '\\n\\t[line NN]: LINE' at the end of the message, the number formatted first; if that raises, the pair is in errors and the message is as before. combine does the same with every pair of every exception that the iterator gives, and changes the message at its end only: if the iterator or a repr raises, the pairs so far are in errors. _raise_all raises the first exception that the iterator gives, combined with the others; it raises nothing if there is none, and also if a StopIteration comes from any call in it. Exact for every iterator, and no other function has these outcomes."
    source := "Lib/configparser.py:308-336", status := .proven
    prop := ``ParsingRow, thm := some ``parsingRow_proven, notes := scope ++ "message is a str, as the constructor makes it; the others are exceptions of this module. A loop of the model ends after n items, for a parameter n; that outcome is none of Python. More than two values after source are the TypeError of append, not modelled." },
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
    prop := ``PatternLaw, thm := some ``patternLaw_proven, notes := "For the options: a text with no newline inside, and for OPTCRE_NV without white space at its end; clean has none. The expressions of the model are compared with those of re by the difftest." }
  ]
end PyLean.CoreLibs.ConfigMod
