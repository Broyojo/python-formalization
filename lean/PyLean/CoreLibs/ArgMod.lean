import PyLean.Registry
import PyLean.CoreLibs.ArgMod.BuildWrong
import PyLean.CoreLibs.ArgMod.HelpLaws

/-! Lib/argparse.py. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean.Registry

def scope : String := "Type functions, actions and classes of the user, containers of choices, files, sys.argv, streams, the formatter, and repr() or str() of objects are any functions of the state outside; they may raise and answer differently each time. "
/-- What the entries about parsing take for granted. -/
def limits : String := scope ++ "Limits: SUPPRESS is known by its text; a parser and its actions do not change while it parses, and its methods are not overridden, except error, exit, print_help, _print_message, _warning and convert_arg_line_to_args, which are calls to the outside; the texts are the English ones, without a translation; != is taken as the opposite of ==; the depth of @files inside each other has a bound, whose end is a RecursionError; what the regular expressions of nargs match is compared with re by the difftest of the whole parse, and a number of arguments beyond the limit of re is not modelled; an nargs that is none of the documented ones, which only the add_argument of a group accepts, is a TypeError as soon as its pattern is needed, which only the statement about _get_nargs_pattern says; a dest is a str. "
def building : String := scope ++ "Limits: a dest that is given is a str; keywords that a constructor does not know are a TypeError without its text; the classes of the module are not derived from, and their methods not overridden; the formatter that checks a help or metavar, and the usage for the prefix of subparsers, are calls to the outside. "
/-- What the entries about the help take for granted. -/
def helping : String := "textwrap.wrap and fill, the operator % with a dict, str(), upper(), splitlines(), len() of a text without colours, choices and __name__ are any functions, which may raise, but give the same for the same arguments. Limits: the texts are the English ones; SUPPRESS is known by its text; metavar is None, a str or a tuple of str; an action below another has none below it; the classes are the four of the module and their mixes, with no other method overridden; an exception leaves the indent as it was, except in add_argument. "
def H (s : String) : String := s ++ " No other functions do this; at least three wrong ones are refuted for each."
def entries : List PyLean.Registry.Entry := [
  { id := "argparse-values", pyFile := "Lib/argparse.py"
    pyFns := ["_get_action_name", "ArgumentError.__init__", "ArgumentParser._get_value", "ArgumentParser._check_value", "ArgumentParser._get_values"]
    statement := "The exact outcome and calls, for every action, text and state. The name of an action in an error: its option strings joined by '/', else its metavar, a tuple as 'a[, ...]' or with commas, else its dest, else its choices in braces, else None; and None, without any call, for None. An ArgumentError keeps that name and its message, also for None. _get_value calls the type function; ArgumentTypeError gives its text, TypeError and ValueError give 'invalid TYPE value: repr', others pass. _check_value: no choices pass; a str as choices is its characters; else the first equal item; the error lists the choices, with a suggestion if that is on and there is one. _get_values: what each nargs gives, which defaults are converted and checked, and that SUPPRESS is given for an absent '?' or '*'. No other functions have these outcomes. Refuted: six wrong names, four wrong ArgumentErrors, and at least three wrong functions for each of the others."
    source := "Lib/argparse.py:898-918, 928-930 and 2743-2837", status := .proven
    prop := ``ValueRow, thm := some ``valueRow_proven, notes := limits },
  { id := "argparse-actions", pyFile := "Lib/argparse.py"
    pyFns := ["BooleanOptionalAction.__call__", "_StoreAction.__call__", "_StoreConstAction.__call__", "_AppendAction.__call__", "_AppendConstAction.__call__", "_CountAction.__call__", "_HelpAction.__call__", "_VersionAction.__call__", "_SubParsersAction.__call__", "_ExtendAction.__call__"]
    statement := "What each action does to the namespace and in which order it calls the outside. store and store_const set the dest; append, append_const and extend copy what is there, a list or None, and put the value or the values at its end; count adds one, from None or an absent attribute; the boolean option sets False for an option string of its opposites; help prints the help and exits; version prints and exits. The subparsers set the dest, if it is not SUPPRESS, find the parser by the name, warn if the name is deprecated, parse the other words into a new namespace, copy its attributes over, and keep the extras apart. An unknown name is an ArgumentError with the names. No other functions have these outcomes; at least three wrong ones are refuted for each class."
    source := "Lib/argparse.py:1090-1092, 1131-1132, 1156-1157, 1231-1235, 1260-1264, 1285-1289, 1308-1310, 1332-1339, 1423-1458 and 1461-1465", status := .proven
    prop := ``ActionRow, thm := some ``actionRow_proven, notes := limits ++ "The values of a subparsers action are texts." },
  { id := "argparse-patterns", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._get_nargs_pattern", "ArgumentParser._match_argument", "ArgumentParser._match_arguments_partial"]
    statement := "The exact pattern of each nargs, also for an option, where the letter '-' is taken out of it. What a pattern takes, said without regular expressions: the first in the order of preference of all ways to cut the letters; for an option in closed form for each nargs. _match_argument gives the number that is taken; for an action that matches nothing the ArgumentError with the text for its nargs ('expected one argument', 'expected at most one argument', 'expected at least one argument', or 'expected N argument(s)'), and for an nargs that is no int the TypeError of the pattern. For positionals: the longest front part of the actions that match together, with the number for each. No other functions have these outcomes; at least three wrong ones are refuted for each."
    source := "Lib/argparse.py:2536-2573 and 2665-2705", status := .proven
    prop := ``PatternRow, thm := some ``patternRow_proven, notes := limits ++ " An nargs that is a bool or a float is not modelled. If an option with the nargs 'A...' matches nothing, ngettext also gives the DeprecationWarning 'Plural value must be an integer, got str' (:2550, gettext.py:180-196) before the ArgumentError, or instead of it if the filter raises; this is not modelled." },
  { id := "argparse-options", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._parse_optional", "ArgumentParser._get_option_tuples"]
    statement := "How a word is read. _get_option_tuples: with two prefix characters all option strings that begin with the word, before its '=' if there is one, if abbreviations are allowed; with one prefix character the option of two characters with the rest as its argument, and every option string that begins with the word. _parse_optional: no option for an empty word, one without a prefix character, a single character, a negative number if no option looks like one, and a word with a space; the exact option string first, then the part before '=', then the tuples; else an unknown option. The exact list in its order, and the exceptions for words that the callers do not give. No other functions have these outcomes; three wrong ones are refuted for each."
    source := "Lib/argparse.py:2575-2663", status := .proven
    prop := ``OptionRow, thm := some ``optionRow_proven, notes := limits },
  { id := "argparse-parse", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._parse_known_args", "ArgumentParser._read_args_from_files"]
    statement := "The whole parse, for every parser, list of words and state: each word is '-', 'O' or 'A'; a plan cuts the words into options with their arguments, positionals and extras; then the actions run in the order of the plan, each after its deprecation warning, the look at its exclusive groups and its values; then the defaults that are texts are converted if the attribute still is that default; then the required actions and groups are checked, with the exact texts. The errors of the plan come after the actions before them. The files are read line by line, each closed, and files in files too. No other functions have these outcomes; at least three wrong ones are refuted for each."
    source := "Lib/argparse.py:2199-2531", status := .proven
    prop := ``ParseRow, thm := some ``parseRow_proven, notes := limits ++ "The test whether an attribute still is the default is the identity of objects; two equal texts of one character are one object in CPython, which the model says for all equal texts." },
  { id := "argparse-methods", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._parse_known_args2", "ArgumentParser.parse_known_args", "ArgumentParser.parse_args", "ArgumentParser.parse_intermixed_args", "ArgumentParser.parse_known_intermixed_args"]
    statement := "sys.argv[1:] without a list of words; the defaults of the actions, but for SUPPRESS, and then those of the parser, for attributes that are not there; the parse; the extras of the subparsers after the others, and their attribute deleted; an ArgumentError goes to error() if exit_on_error. The intermixed methods refuse a parser with a positional that takes the rest or a subparser, with a TypeError. The two methods without 'known' make 'unrecognized arguments: ' of extras, to error() or as an ArgumentError. No other functions have these outcomes; three wrong ones are refuted for each."
    source := "Lib/argparse.py:2148-2197 and 2711-2737", status := .proven
    prop := ``MethodRow, thm := some ``methodRow_proven, notes := limits },
  { id := "argparse-words-used-once", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._parse_known_args", "ArgumentParser._match_arguments_partial"]
    statement := "Every word is used exactly once and in order: the pieces of a parse are the words, cut in parts, and each part belongs to one option with what it takes, to one positional, or to the extras. With an error the parts before it are the words up to there. The second round of an intermixed parse cuts the loose words in the same way."
    source := "Lib/argparse.py:2266-2463", status := .proven
    prop := ``UseLaw, thm := some ``useLaw, notes := "About the plan, which argparse-parse shows to be what the parse does." },
  { id := "argparse-double-dash", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._parse_known_args"]
    statement := "After the first '--' every word is a plain argument, whatever it is, a second '--' too; and how the words before it are read does not depend on those after it."
    source := "Lib/argparse.py:2214-2240", status := .proven
    prop := ``DashesLaw, thm := some ``dashesLaw, notes := "About how words are read. An option before the '--' does not take it, unless its nargs is '...'." },
  { id := "argparse-abbreviation", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._parse_optional", "ArgumentParser._get_option_tuples"]
    statement := "An abbreviation of a long option is read as the option itself, alone and with '=text': the same action, option string and argument, if the option is the only one that begins with it."
    source := "Lib/argparse.py:2575-2663", status := .proven
    prop := ``AbbrevLaw, thm := some ``abbrevLaw, notes := "The abbreviation has two prefix characters in front and no '='; no option string has a '='; abbreviations are allowed. About the reading of this word." },
  { id := "argparse-short-options-in-one-word", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._parse_known_args"]
    statement := "-xyzV gives the actions of -x and -y, which take no argument, and then exactly what -zV gives, errors too."
    source := "Lib/argparse.py:2266-2364", status := .proven
    prop := ``BundleLaw, thm := some ``bundleLaw, notes := "The letters are not prefix characters, and only the last one may be followed by '='. The word has been read as its first option with the rest as argument: no option string is the word or begins with it, as '-xyz' would. About the plan, which argparse-parse shows to be what the parse does." },
  { id := "argparse-exclusive-groups", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._parse_known_args"]
    statement := "Which uses of actions the exclusive groups accept. If no two different actions of one group count, the actions run exactly as in a parser without groups. If two do, there is no success: an exception comes; argparse-parse says where. At the end the required groups are satisfied exactly if an action of each counted."
    source := "Lib/argparse.py:2204-2212, 2247-2264 and 2488-2501", status := .proven
    prop := ``GroupLaw, thm := some ``groupLaw, notes := limits ++ "An action counts if it was used with an option string or with at least one word." },
  { id := "argparse-spelled-namespace", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser._parse_known_args"]
    statement := "Parsing the words 'option=text' gives the namespace that they spell: no extras, no error, no call to the outside, and each attribute has its text at the end, whatever that is: empty, with spaces, with '-' in front, '--' or with '='. Every other attribute is what it was."
    source := "Lib/argparse.py:2199-2504", status := .proven
    prop := ``SpellLaw, thm := some ``spellLaw, notes := "For options that store one text as it is; no '=' in an option string; no positionals, exclusive groups or files; the other actions are not required and have no text as default. The options are not deprecated and have no choices; no text is '==SUPPRESS=='. If two of the words set the same attribute, the last one counts." },
  { id := "argparse-known-args-agree", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser.parse_args", "ArgumentParser.parse_known_args", "ArgumentParser.parse_intermixed_args", "ArgumentParser.parse_known_intermixed_args"]
    statement := "parse_args is parse_known_args where that gives no extras: the same exception, or the same namespace and state. Where it gives extras, parse_args is an error of error() or an ArgumentError, unless error() comes back. The same holds of the intermixed pair."
    source := "Lib/argparse.py:2148-2159 and 2711-2737", status := .proven
    prop := ``KnownLaw, thm := some ``knownLaw, notes := limits },
  { id := "argparse-constructors", pyFile := "Lib/argparse.py"
    pyFns := ["Action.__init__", "BooleanOptionalAction.__init__", "_StoreAction.__init__", "_StoreConstAction.__init__", "_StoreTrueAction.__init__", "_StoreFalseAction.__init__", "_AppendAction.__init__", "_AppendConstAction.__init__", "_CountAction.__init__", "_HelpAction.__init__", "_VersionAction.__init__", "_SubParsersAction._ChoicesPseudoAction.__init__", "_SubParsersAction.__init__"]
    statement := "Every attribute of a new action of each class, for all arguments: which arguments are kept, and which value the others have. store and append refuse nargs == 0, and a const without nargs '?', with their exact texts and in this order. The boolean option puts '--no-X' after each '--X' and '-noX' after each '-X' of more than two characters, keeps the opposites apart, and refuses the first option string that is an opposite already. No other constructors do this; at least three wrong ones are refuted for each class."
    source := "Lib/argparse.py:1001-1023, 1049-1087, 1100-1129, 1137-1154, 1162-1176, 1181-1195, 1200-1229, 1240-1258, 1269-1283, 1294-1306, 1315-1330 and 1346-1377", status := .proven
    prop := ``Small.MakerRow, thm := some ``Small.makerRow_proven, notes := scope ++ "metavar of store_const, and deprecated of version, are taken and dropped; the model has them as they are. All arguments are given here; the defaults of the parameters, but for the dest of help and version, are in argparse-add-argument and, for the subparsers, in argparse-parser-constructor." },
  { id := "argparse-version-deprecated", pyFile := "Lib/argparse.py"
    pyFns := ["_VersionAction.__init__"]
    statement := "REFUTED: an action whose class takes the argument deprecated has it as its attribute."
    source := "Lib/argparse.py:1315-1330", status := .refuted
    prop := ``Small.DeprecatedKept, thm := some ``Small.deprecatedKept_refuted, bug := some "corelibs-argparse-version-deprecated", notes := "With action='version' it is always False. The other classes keep it." },
  { id := "argparse-object-text", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentError.__str__", "_AttributeHolder.__repr__", "Action._get_kwargs", "ArgumentParser._get_kwargs", "Action.format_usage", "BooleanOptionalAction.format_usage"]
    statement := "An ArgumentError is 'argument NAME: message', or the message alone without a name. The repr of an action, parser or namespace is the name of the class with, in parentheses, the repr of each positional argument, 'name=repr' for each attribute whose name is an identifier, and one '**{...}' for the others, in this order; an exception of a repr passes. _get_kwargs of an action gives eleven attributes, and that of a parser six, in their order; the first that is missing is an AttributeError. format_usage is the first option string, an IndexError without one, and for the boolean option all of them with ' | ' between. No other functions have these outcomes; three wrong ones are refuted for each."
    source := "Lib/argparse.py:119-132, 932-938, 1025-1042, 1094-1095 and 2075-2084", status := .proven
    prop := ``Small.TextRow, thm := some ``Small.textRow_proven, notes := scope ++ "Which name is an identifier is any function." },
  { id := "argparse-namespace", pyFile := "Lib/argparse.py"
    pyFns := ["Namespace.__init__", "Namespace.__eq__", "Namespace.__contains__"]
    statement := "Namespace(**kwargs) has these attributes, in this order, and no others. == with an object that is no Namespace is NotImplemented; else it is that of the two dicts: the same number, and for each name of the first the same value in the second, by identity or ==, up to the first that differs. 'in' asks for a name alone. No other functions have these outcomes; three wrong ones are refuted for each."
    source := "Lib/argparse.py:1539-1549", status := .proven
    prop := ``Small.NamespaceRow, thm := some ``Small.namespaceRow_proven, notes := scope ++ "The keyword arguments have different names." },
  { id := "argparse-filetype", pyFile := "Lib/argparse.py"
    pyFns := ["FileType.__init__", "FileType.__call__", "FileType.__repr__"]
    statement := "FileType(...) warns with a PendingDeprecationWarning and keeps its four arguments. A call with '-' gives sys.stdin for a mode with 'r', sys.stdout for one with 'w', 'a' or 'x', its buffer if there is a 'b', and else a ValueError; any other name is opened with the four, and an OSError becomes an ArgumentTypeError with the name and its text. The repr has the mode, the size if it is not -1, and encoding and errors if they are not None. No other functions have these outcomes; three wrong ones are refuted for each."
    source := "Lib/argparse.py:1488-1526", status := .proven
    prop := ``Small.FileRow, thm := some ``Small.fileRow_proven, notes := scope },
  { id := "argparse-prog-name", pyFile := "Lib/argparse.py"
    pyFns := ["_prog_name", "__getattr__"]
    statement := "The name that is given; else the last part of sys.argv[0], if __main__ has no spec or its spec has another name and origin; else the interpreter with ' -m module', where '.__main__' at the end is cut off, or with the path of a directory or archive. The module attribute __version__ is '1.1' after a DeprecationWarning, and any other name an AttributeError. No other functions have these outcomes; three wrong ones are refuted for each."
    source := "Lib/argparse.py:1958-1980 and 2968-2974", status := .proven
    prop := ``Small.ProgRow, thm := some ``Small.progRow_proven, notes := scope ++ "The last part of a path is any function. An AttributeError or missing name in sys, for an interpreter without argv, is outside." },
  { id := "argparse-printing", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser.format_usage", "ArgumentParser.format_help", "ArgumentParser._get_formatter", "ArgumentParser._get_validation_formatter", "ArgumentParser.print_usage", "ArgumentParser.print_help", "ArgumentParser._print_message", "ArgumentParser._get_theme"]
    statement := "The exact calls and their order. The help is the usage, the description, one section for each group, and the epilog, given to a formatter, which makes the text. The formatter for the checks is made once, without colour. print_usage and print_help write to sys.stdout without a file, and make the text again with a new formatter after a TypeError. A text that is empty is not written; a file that is None or counts as false is sys.stderr; an AttributeError or OSError of write is dropped. The theme is asked for only with colour, and only if the file can show it. No other functions have these outcomes; three wrong ones are refuted for each."
    source := "Lib/argparse.py:2843-2888 and 2894-2931", status := .proven
    prop := ``Small.PrintRow, thm := some ``Small.printRow_proven, notes := scope ++ "The formatter is any object here." },
  { id := "argparse-exit", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser.exit", "ArgumentParser.error", "ArgumentParser._warning"]
    statement := "exit writes its message to sys.stderr, if there is one, and always raises SystemExit with the status. error prints the usage to sys.stderr and exits with 2 and 'PROG: error: message', in the colours of the theme; it never comes back. _warning writes 'PROG: warning: message' alone. No other functions have these outcomes; three wrong ones are refuted for each."
    source := "Lib/argparse.py:2937-2966", status := .proven
    prop := ``Small.ExitRow, thm := some ``Small.exitRow_proven, notes := scope ++ "The English texts." },
  { id := "argparse-constant-bodies", pyFile := "Lib/argparse.py"
    pyFns := ["_AttributeHolder._get_kwargs", "_AttributeHolder._get_args", "_copy_items", "_identity", "Action.__call__", "ArgumentParser.convert_arg_line_to_args", "_SubParsersAction._get_subactions", "_ColorlessTheme.__getattr__"]
    statement := "Constant bodies and bodies that give one part, for all arguments and without a change of the state: the attributes in their order; an empty list; a new empty list for None, a list with the same items for a list, a str, int or bool itself without any call, and for any other object what copy.copy gives; the argument itself; NotImplementedError '.__call__() not defined'; a list with the line alone; the list _choices_actions; an empty text, or an AttributeError with the name if it begins with '_'. At least one wrong function is refuted for each."
    source := "Lib/argparse.py:134-138, 141-154, 163-168, 1044-1045, 1420-1421 and 2533-2534", status := .proven
    prop := ``Small.ConstBodies, thm := some ``Small.constBodies, notes := "The bodies are constant or give one part. That a copied list is a new object is not stated." },
  { id := "argparse-conflicts", pyFile := "Lib/argparse.py"
    pyFns := ["_ActionsContainer._get_handler", "_ActionsContainer._check_conflict", "_ActionsContainer._handle_conflict_error", "_ActionsContainer._handle_conflict_resolve", "_ActionsContainer._remove_action", "_ArgumentGroup._remove_action", "_MutuallyExclusiveGroup._remove_action"]
    statement := "The handler is 'error' or 'resolve', else a ValueError. The option strings of a new action that are there already are looked for in their order; without any, nothing happens. 'error' is an ArgumentError of the new action that names them all. 'resolve' takes them one after the other from the old action and from the dict, and removes an action that has no option string left from the container that added it. Removing takes the first occurrence out of the shared list, then out of the list of the group, for an exclusive group from the container that it is in first; a list without it is a ValueError. The exact state after it; no other functions have these outcomes, and at least three wrong ones are refuted for each."
    source := "Lib/argparse.py:1729-1730, 1837-1881, 1929-1931 and 1951-1953", status := .proven
    prop := ``Build.ConflictRow, thm := some ``Build.conflictRow_proven, notes := building ++ "The container of an exclusive group is a parser or an argument group, as the module makes sure." },
  { id := "argparse-resolve-mutex", pyFile := "Lib/argparse.py"
    pyFns := ["_ActionsContainer._handle_conflict_resolve", "_MutuallyExclusiveGroup._add_action"]
    statement := "REFUTED: add_argument keeps every action in the list of an argument group or an exclusive group among the actions of the parser."
    source := "Lib/argparse.py:1714, 1869-1881 and 1943-1953", status := .refuted
    prop := ``Build.GroupKnown, thm := some ``Build.groupKnown_refuted, bug := some "corelibs-argparse-resolve-mutex", notes := "With conflict_handler='resolve' a replaced option stays in its exclusive group, which, if required, no command line can satisfy." },
  { id := "argparse-add-action", pyFile := "Lib/argparse.py"
    pyFns := ["_ActionsContainer._add_action", "_ArgumentGroup._add_action", "_MutuallyExclusiveGroup._add_action", "ArgumentParser._add_action"]
    statement := "The conflicts first; then the action is the last of the shared list, its container is the one that adds it, each of its option strings leads to it, and the flag is set if one of them is '-', perhaps a point, and a digit. A group has it last in its own list too. A parser gives options to one group and positionals to the other. An exclusive group refuses a required action, else adds it to the container that it is in, and to its list. The exact state; no other functions have these outcomes, and three wrong ones are refuted for each."
    source := "Lib/argparse.py:1708-1727, 1924-1927, 1943-1949 and 2127-2132", status := .proven
    prop := ``Build.AddRow, thm := some ``Build.addRow_proven, notes := building },
  { id := "argparse-add-argument", pyFile := "Lib/argparse.py"
    pyFns := ["_ActionsContainer.add_argument", "_ActionsContainer._get_positional_kwargs", "_ActionsContainer._get_optional_kwargs", "_ActionsContainer._check_help"]
    statement := "The whole of add_argument: which names make a positional or an option; the order of its checks with their exact texts; the state after it, also after an exception. The dest of an option is that of its first option string with two prefix characters and more than two in all, else the first with more than two, else the first, without the prefix characters and with '_' for '-'. A positional is required unless nargs is '?', '*', '...' or SUPPRESS. The default is the one given, else that of set_defaults for the dest, else argument_default. Then: a list as the action, which cannot be looked up; unknown action; the constructor, that of 'parsers' too; an action without arguments for a positional; a list as the type; a type for which nothing callable is registered and that is no callable itself, or FileType itself; the metavar; the help; the conflicts. What is registered for a type, by a name for example, counts instead of it, in every container that shares the registry. No other functions have these outcomes; at least three wrong ones are refuted for each."
    source := "Lib/argparse.py:1354-1377, 1639-1696, 1778-1831 and 1883-1889", status := .proven
    prop := ``Build.ArgRow, thm := some ``Build.argRow_proven, notes := building ++ "The constructors are those of argparse-constructors. The metavar and the help are checked by a parser only, not by a group. An object as action or type can be a key of a dict: its hash does not raise. The object that is registered for a name is what _get_value calls in argparse-values. The new dict of an action 'parsers' is an empty list here." },
  { id := "argparse-groups", pyFile := "Lib/argparse.py"
    pyFns := ["_ArgumentGroup.__init__", "_MutuallyExclusiveGroup.__init__", "_ActionsContainer.add_argument_group", "_ArgumentGroup.add_argument_group", "_ActionsContainer.add_mutually_exclusive_group", "_MutuallyExclusiveGroup.add_mutually_exclusive_group", "_ActionsContainer._add_container_actions"]
    statement := "A new group shares the lists, dicts and registries of its container and takes over its prefix characters, argument_default and conflict handler, each unless it is given. With prefix_chars the DeprecationWarning with its exact text and stacklevel 3 is first, and nothing is made if it raises; then the handler is checked. A parser keeps it as its last group; a group in a group, and an exclusive group in an exclusive group, are ValueErrors. The actions of a parent: each of its groups goes to the group with the same title, or a new one like it; each exclusive group becomes a new one, as required as it, in the parser or that group; then all actions are added in their order, to the exclusive group, the group or the parser. Two groups of the parser with one title are a ValueError with the title. The exact state; no other functions have these outcomes, and at least three wrong ones are refuted for each."
    source := "Lib/argparse.py:1698-1706, 1732-1776, 1894-1922, 1933-1934, 1938-1941 and 1955-1956", status := .proven
    prop := ``Build.GroupRow, thm := some ``Build.groupRow_proven, notes := building ++ "A keyword that add_argument_group does not know is a TypeError and is not modelled. The bodies of _ArgumentGroup.add_argument_group and _MutuallyExclusiveGroup.add_mutually_exclusive_group are constant." },
  { id := "argparse-parser-constructor", pyFile := "Lib/argparse.py"
    pyFns := ["ArgumentParser.__init__", "_ActionsContainer.__init__", "ArgumentParser.add_subparsers", "ArgumentParser._get_optional_actions", "ArgumentParser._get_positional_actions"]
    statement := "A new parser: the conflict handler is checked first; then prog by _prog_name, whose exception comes before the groups; it keeps prog, usage, epilog, formatter_class, fromfile_prefix_chars, add_help, allow_abbrev, exit_on_error, suggest_on_error and color as given; its own empty lists and dicts, the twelve registered classes, None for the identity as type, the groups 'positional arguments' and 'options', then the help option with '-' or else the first prefix character, and an IndexError without any; then for each parent its actions, and its set_defaults over those that are there. A parent that is no parser, a group too, is the TypeError 'parents must be a list of ArgumentParser' when its turn comes; what the earlier ones gave stays. add_subparsers works once, takes the class of the parser as parser_class if none is given, has a group of its own for a title or description, takes as prefix prog or the usage with the required options and the positionals, by its formatter_class and prog, makes the action by the class for the keyword action, else that for 'parsers', gives it the color of the parser, checks the help and adds a positional action. The two lists are the actions with, and those without option strings, in order, and together all. No other functions have these outcomes; at least three wrong ones are refuted for each."
    source := "Lib/argparse.py:1554-1602, 2008-2069, 2090-2125 and 2134-2142", status := .proven
    prop := ``Build.ParserRow, thm := some ``Build.parserRow_proven, notes := building ++ "The exact outcome of _prog_name is that of argparse-prog-name. The attribute _cached_formatter (:2044) is not stated: it is None at first and is filled by the first check of a metavar or help, that of -h too. The title of add_subparsers is None or a str. add_help is a bool and parents a list. The usage text of add_subparsers is a call of the outside. What an action class that is called gives is the outside's, except for the classes of the module." },
  { id := "argparse-add-parser", pyFile := "Lib/argparse.py"
    pyFns := ["_SubParsersAction.add_parser"]
    statement := "prog is the prefix, a space and the name, and color that of the action, unless they are given. The name, and then an alias, that is there already is a ValueError with it. With a help, even None, an entry for the help is made before the parser, and stays if that fails. The parser is made with the other keywords, the help is checked, the name and every alias lead to the parser, and all of them are deprecated, if so. No other function has these outcomes; five wrong ones are refuted."
    source := "Lib/argparse.py:1379-1418", status := .proven
    prop := ``Build.NameRow, thm := some ``Build.nameRow_proven, notes := "The class of the parser, its check of the help and str() of the prefix are any functions of the outside, and do not change the action." },
  { id := "argparse-defaults-and-registries", pyFile := "Lib/argparse.py"
    pyFns := ["_ActionsContainer.set_defaults", "_ActionsContainer.get_default", "_ActionsContainer.register", "_ActionsContainer._registry_get", "_ActionsContainer._pop_action_class"]
    statement := "set_defaults puts its values over the old ones, and gives each action of the container whose dest is among them that value as its default; nothing else changes. get_default is that of the first action with this dest whose default is not None, else that of set_defaults, else None. What was registered last for a value is found, all else is as before; a value without an entry gives the default, a registry that is not there a KeyError. The class of an action is what is registered for 'action', else its value itself, and 'action' leaves the keywords. No other functions do this; three wrong ones are refuted for each."
    source := "Lib/argparse.py:1608-1632 and 1833-1835", status := .proven
    prop := ``Build.DefaultsRow, thm := some ``Build.defaultsRow_proven, notes := "The names in set_defaults are different; the container is one that the module made. Values that cannot be keys of a dict are not modelled." },
  { id := "argparse-help-small", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter._join_parts", "HelpFormatter._is_long_option", "HelpFormatter._get_default_metavar_for_optional", "HelpFormatter._get_default_metavar_for_positional", "MetavarTypeHelpFormatter._get_default_metavar_for_optional", "MetavarTypeHelpFormatter._get_default_metavar_for_positional", "HelpFormatter._metavar_formatter", "HelpFormatter._format_args", "HelpFormatter._format_action_invocation", "HelpFormatter._get_help_string", "ArgumentDefaultsHelpFormatter._get_help_string"]
    statement := H "The exact text or exception for every action. Parts are joined without the empty ones and SUPPRESS. A long option has more than two characters. The default metavar is the dest, in capitals for an option, or type.__name__. A metavar that is a tuple is taken as it is, else one text is repeated: the metavar, the choices in braces, or the default. For each nargs the text of the arguments, such as '[A ...]' or 'A [A ...]', the TypeError for a tuple of another length and the ValueError for a bad nargs. An option shows all its strings, each in the colour of its length, then its arguments once. ' (default: %(default)s)' is added exactly if the help has no '%(default)', the default is not SUPPRESS, the action is not required, and it is an option or takes '?' or '*'."
    source := "Lib/argparse.py:346-349, 441-442, 632-711, 816-823, 855-875 and 887-891", status := .proven
    prop := ``Help.SmallTexts, thm := some ``Help.smallTexts, notes := helping },
  { id := "argparse-help-texts", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter._format_text", "HelpFormatter._apply_text_markup", "HelpFormatter._expand_help", "HelpFormatter._split_lines", "HelpFormatter._fill_text", "RawDescriptionHelpFormatter._fill_text", "RawTextHelpFormatter._split_lines"]
    statement := H "The exact text or exception. A run of ASCII blanks is one space before a text is filled or split, unless the class is one for raw text, where the lines stay. _format_text uses % only if '%(prog)' is there, and a width of at least 11. Markup: from the left, text without a backtick between one or two backticks on both sides loses them and gets colours; without colours nothing changes. _expand_help: the dict has prog and the attributes that are not SUPPRESS, __name__ for a value that has one, and choices with commas; the whole text goes through %; with colours it is made again piece by piece, only the values of %(key) being coloured; what counts as a specifier is said by its grammar. _split_lines with colours: the lines of the text without them, with the coloured words dealt out to the lines, or the plain lines if textwrap split a word."
    source := "Lib/argparse.py:550-575, 713-762, 774-814, 833-834 and 844-845", status := .proven
    prop := ``Help.Texts, thm := some ``Help.texts, notes := helping ++ "\\d in the pattern for a specifier is an ASCII digit; the operator % has refused any other before. The names in vars(action) are different." },
  { id := "argparse-help-entry", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter._format_action", "HelpFormatter._iter_indented_subactions"]
    statement := H "The exact entry of an action: the names beside the help if they fit in the column, else on their own line; the lines of the help at the column of the help, at least 11 wide; the names alone without a help; an empty help for a blank one. A help that is empty after its expansion gives only the names, without the end of the line if they fit; one of blanks an IndexError. The entries of the actions below follow, with one more indent."
    source := "Lib/argparse.py:577-630 and 764-772", status := .proven
    prop := ``Help.Entry, thm := some ``Help.entry, notes := helping },
  { id := "argparse-help-own-line", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter._format_action"]
    statement := "REFUTED: the entry of an action that has a help text ends its line."
    source := "Lib/argparse.py:612-619", status := .refuted
    prop := ``Help.OwnLine, thm := some ``Help.ownLine_refuted, bug := some "corelibs-argparse-blank-help", notes := "With help='%(default)s' and a default of '' the next option is on the same line; with a default of ' ' the help is an IndexError." },
  { id := "argparse-help-sections", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter._Section.format_help", "HelpFormatter.format_help"]
    statement := H "The exact text of a section: its items in turn, with one more indent unless it is the root; nothing if they give nothing; else an empty line, 'heading:' at the outer indent, unless it is None or SUPPRESS, the items and an empty line. The whole help is the root section with at most one empty line in a row, no newline in front and one at the end. The depth of sections that the model allows is always enough."
    source := "Lib/argparse.py:260-286 and 339-344", status := .proven
    prop := ``Help.Sections, thm := some ``Help.sections, notes := helping },
  { id := "argparse-help-filling", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter._indent", "HelpFormatter._dedent", "HelpFormatter._Section.__init__", "HelpFormatter._add_item", "HelpFormatter.start_section", "HelpFormatter.end_section", "HelpFormatter.add_text", "HelpFormatter.add_usage", "HelpFormatter.add_argument", "HelpFormatter.add_arguments", "HelpFormatter._iter_indented_subactions"]
    statement := H "The whole state after each call, also after an exception. An indent below 0 is an AssertionError and leaves the level. An item goes to the end of the current section, and nothing else changes. A section that starts is an item of the current one, its parent. SUPPRESS adds nothing, nor does a text of None. add_argument keeps the greatest length of a name with its indent, of the action and those below it; if one of those raises, the indent stays one deeper. start_section and then end_section leave the indent, the level and the current section as they were."
    source := "Lib/argparse.py:243-258, 288-333 and 764-772", status := .proven
    prop := ``Help.Filling, thm := some ``Help.filling, notes := helping ++ "start_section is stated for a current section that is there, and the return from the actions below for an indent that is not negative." },
  { id := "argparse-help-theme", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter.__init__", "HelpFormatter._set_color", "HelpFormatter._get_theme_and_decolor", "HelpFormatter._theme", "HelpFormatter._decolor"]
    statement := H "The constructor: the width given, or that of the terminal less 2, which is asked only then; the column of the help is at most max_help_position, and else 20 less than the width but not less than two indents; one empty root section; no colour. _set_color forgets the theme. The first use of the theme or of decolor asks can_colorize about the file, only if colour is set, and get_theme only if it says yes; an exception leaves nothing kept. After one use that does not raise, no other asks again until _set_color."
    source := "Lib/argparse.py:180-237", status := .proven
    prop := ``Help.Theme, thm := some ``Help.theme, notes := "shutil.get_terminal_size, can_colorize and get_theme are any functions of the state outside, which may raise. The theme is known as that of _colorize or the empty one." },
  { id := "argparse-usage", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter._format_usage", "HelpFormatter._get_actions_usage_parts"]
    statement := H "The exact usage or exception. The text of each action, with brackets unless it is required or in a group, and without its outer brackets in a group; '(a | b)' or '[a | b]' for a group of several; options before positionals. A usage text goes through %. Else program and parts are on one line if they fit with the prefix; else in blocks: after a program that takes at most three quarters of the width, options and then positionals, indented past it; after a longer one, on lines of their own. An argument whose text is empty in a group of several is an IndexError."
    source := "Lib/argparse.py:351-439 and 444-548", status := .proven
    prop := ``Help.Usage, thm := some ``Help.usage, notes := helping ++ "The actions that are given are different objects." },
  { id := "argparse-usage-once", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter._get_actions_usage_parts"]
    statement := "Every action that is shown is in the usage exactly once, whatever the exclusive groups are: also if it is in several of them, or they hold actions that are not given. Three wrong functions are refuted."
    source := "Lib/argparse.py:452-487", status := .proven
    prop := ``Help.UsageOnce, thm := some ``Help.usageOnce, notes := "The actions that are given are different objects. argparse-usage shows how the parts come from these entries." },
  { id := "argparse-usage-wraps", pyFile := "Lib/argparse.py"
    pyFns := ["HelpFormatter._format_usage"]
    statement := "The wrapped usage loses, doubles and moves no part: its lines are lists of parts that give the program, the options and the positionals, in this order. A line with more than one part ends within the width. Each block has one way to be cut, since the first part of a line had no room in the line before."
    source := "Lib/argparse.py:378-433", status := .proven
    prop := ``Help.UsageLaw, thm := some ``Help.usageLaw, notes := "The width is counted without colours, as decolor gives the text. A single part may be wider than the width." }
]
end PyLean.CoreLibs.ArgMod
