import PyLean.TextLibs.Op.Tape
import PyLean.TextLibs.Op.HelpSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/optparse.py that it is made of. -/

namespace PyLean.TextLibs.Op
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
/-- `_repr`: `__name__` in place of `__class__` -/
theorem op_repr_wrong1 : Refuted (repr_only oW) (repr_ (swap "__class__" "__name__" oW)) :=
  bad (repr_only oW), ((ob 2)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `_repr`: the arguments of `_ % _` the other way round -/
theorem op_repr_wrong2 : Refuted (repr_only oW) (repr_ (turn "_ % _" oW)) :=
  bad (repr_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 0)] }

/-- `_repr`: the text 'x' in place of '<%s at 0x%x: %s>' -/
theorem op_repr_wrong3 : Refuted (repr_only oW) (repr_ (text' "<%s at 0x%x: %s>" "x" oW)) :=
  bad (repr_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 0)] }

/-- `_repr`: what `id(_)` is asked for in place of what it gives -/
theorem op_repr_wrong4 : Refuted (repr_only oW) (repr_ (skip1 "id(_)" oW)) :=
  bad (repr_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 0)] }

/-- `_repr`: without `id(_)` -/
theorem op_repr_wrong5 : Refuted (repr_only oW) (repr_ (skip "id(_)" oW)) :=
  bad (repr_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 0)] }

/-- `_repr`: `__class__` in place of `__name__` -/
theorem op_repr_wrong6 : Refuted (repr_only oW) (repr_ (swap "__name__" "__class__" oW)) :=
  bad (repr_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 0)] }

/-- `OptParseError.__init__`: `other` is set in place of `msg` -/
theorem opOptParseError___init___wrong1 : Refuted (parseErrorInit_only oW) (parseErrorInit (swap "msg" "other" oW)) :=
  bad (parseErrorInit_only oW), ((ob 0), (ob 5)), { tape := [ok (ob 3)] }

/-- `OptParseError.__init__`: `msg` is not set -/
theorem opOptParseError___init___wrong2 : Refuted (parseErrorInit_only oW) (parseErrorInit (skip "msg" oW)) :=
  bad (parseErrorInit_only oW), ((ob 0), (ob 5)), { tape := [ok (ob 3)] }

/-- `OptParseError.__init__`: does all of it twice -/
theorem opOptParseError___init___wrong3 : Refuted (parseErrorInit_only oW) (fun a => again ((parseErrorInit oW) a)) :=
  bad (parseErrorInit_only oW), ((ob 0), (ob 5)), { tape := [ok (ob 3)] }

/-- `OptParseError.__init__`: gives None where it has to raise -/
theorem opOptParseError___init___wrong4 : Refuted (parseErrorInit_only oW) (fun a => mute () ((parseErrorInit oW) a)) :=
  bad (parseErrorInit_only oW), ((ob 2), (ob 4)), { tape := [{ raise := some (errV "ValueError" 2) }] }

/-- `OptParseError.__str__`: `other` in place of `msg` -/
theorem opOptParseError___str___wrong1 : Refuted (parseErrorStr_only oW) (parseErrorStr (swap "msg" "other" oW)) :=
  bad (parseErrorStr_only oW), ((ob 4)), { tape := [ok (ob 5)] }

/-- `OptParseError.__str__`: does all of it twice -/
theorem opOptParseError___str___wrong2 : Refuted (parseErrorStr_only oW) (fun a => again ((parseErrorStr oW) a)) :=
  bad (parseErrorStr_only oW), ((ob 4)), { tape := [ok (ob 5)] }

/-- `OptParseError.__str__`: gives None in place of its value -/
theorem opOptParseError___str___wrong3 : Refuted (parseErrorStr_only oW) (fun a => forget ((parseErrorStr oW) a)) :=
  bad (parseErrorStr_only oW), ((ob 4)), { tape := [ok (ob 5)] }

/-- `OptParseError.__str__`: gives None where it has to raise -/
theorem opOptParseError___str___wrong4 : Refuted (parseErrorStr_only oW) (fun a => mute none_ ((parseErrorStr oW) a)) :=
  bad (parseErrorStr_only oW), ((ob 2)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionError.__init__`: `other` is set in place of `msg` -/
theorem opOptionError___init___wrong1 : Refuted (optionErrorInit_only oW) (optionErrorInit (swap "msg" "other" oW)) :=
  bad (optionErrorInit_only oW), ((ob 4), (ob 3), (ob 2)), { tape := [ok (ob 1), ok (ob 3), ok (ob 1)] }

/-- `OptionError.__init__`: what `str(_)` is asked for in place of what it gives -/
theorem opOptionError___init___wrong2 : Refuted (optionErrorInit_only oW) (optionErrorInit (skip1 "str(_)" oW)) :=
  bad (optionErrorInit_only oW), ((ob 4), (ob 3), (ob 2)), { tape := [ok (ob 1), ok (ob 3), ok (ob 1)] }

/-- `OptionError.__init__`: `msg` is not set -/
theorem opOptionError___init___wrong3 : Refuted (optionErrorInit_only oW) (optionErrorInit (skip "msg" oW)) :=
  bad (optionErrorInit_only oW), ((ob 4), (ob 3), (ob 2)), { tape := [ok (ob 1), ok (ob 3), ok (ob 1)] }

/-- `OptionError.__init__`: `other` is set in place of `option_id` -/
theorem opOptionError___init___wrong4 : Refuted (optionErrorInit_only oW) (optionErrorInit (swap "option_id" "other" oW)) :=
  bad (optionErrorInit_only oW), ((ob 4), (ob 3), (ob 2)), { tape := [ok (ob 1), ok (ob 3), ok (ob 1)] }

/-- `OptionError.__init__`: `option_id` is not set -/
theorem opOptionError___init___wrong5 : Refuted (optionErrorInit_only oW) (optionErrorInit (skip "option_id" oW)) :=
  bad (optionErrorInit_only oW), ((ob 4), (ob 3), (ob 2)), { tape := [ok (ob 1), ok (ob 3), ok (ob 1)] }

/-- `OptionError.__init__`: without `str(_)` -/
theorem opOptionError___init___wrong6 : Refuted (optionErrorInit_only oW) (optionErrorInit (skip "str(_)" oW)) :=
  bad (optionErrorInit_only oW), ((ob 4), (ob 3), (ob 2)), { tape := [ok (ob 1), ok (ob 3), ok (ob 1)] }

/-- `OptionError.__str__`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionError___str___wrong1 : Refuted (optionErrorStr_only oW) (optionErrorStr (denyAll oW)) :=
  bad (optionErrorStr_only oW), ((ob 5)), { tape := [ok (ob 3), no, ok (ob 3)] }

/-- `OptionError.__str__`: `msg` in place of `option_id` -/
theorem opOptionError___str___wrong2 : Refuted (optionErrorStr_only oW) (optionErrorStr (swap "option_id" "msg" oW)) :=
  bad (optionErrorStr_only oW), ((ob 5)), { tape := [ok (ob 3), no, ok (ob 3)] }

/-- `OptionError.__str__`: the text 'option : ' in place of 'option : a' -/
theorem opOptionError___str___wrong3 : Refuted (optionErrorStr_only oW) (optionErrorStr (text' "option : a" "option : " oW)) :=
  bad (optionErrorStr_only oW), ((ob 5)), { tape := [ok (ob 1), yes, ok (ob 1), { t := cs "" }, ok (ob 3), { t := cs "a" }] }

/-- `OptionError.__str__`: `option_id` in place of `msg` -/
theorem opOptionError___str___wrong4 : Refuted (optionErrorStr_only oW) (optionErrorStr (swap "msg" "option_id" oW)) :=
  bad (optionErrorStr_only oW), ((ob 5)), { tape := [ok (ob 3), no, ok (ob 3)] }

/-- `OptionError.__str__`: the text 'option : b/c' in place of 'option : ' -/
theorem opOptionError___str___wrong5 : Refuted (optionErrorStr_only oW) (optionErrorStr (text' "option : " "option : b/c" oW)) :=
  bad (optionErrorStr_only oW), ((ob 3)), { tape := [ok (ob 4), yes, ok (ob 2), { t := cs "" }, ok (ob 2), { t := cs "" }] }

/-- `OptionError.__str__`: the text 'option b/c: ' in place of 'option : b/c' -/
theorem opOptionError___str___wrong6 : Refuted (optionErrorStr_only oW) (optionErrorStr (text' "option : b/c" "option b/c: " oW)) :=
  bad (optionErrorStr_only oW), ((ob 1)), { tape := [ok (ob 1), yes, ok (ob 0), { t := cs "" }, ok (ob 2), { t := cs "b/c" }] }

/-- `BadOptionError.__init__`: `other` is set in place of `opt_str` -/
theorem opBadOptionError___init___wrong1 : Refuted (badOptionInit_only oW) (badOptionInit (swap "opt_str" "other" oW)) :=
  bad (badOptionInit_only oW), ((ob 0), (ob 0)), { tape := [ok (ob 3)] }

/-- `BadOptionError.__init__`: `opt_str` is not set -/
theorem opBadOptionError___init___wrong2 : Refuted (badOptionInit_only oW) (badOptionInit (skip "opt_str" oW)) :=
  bad (badOptionInit_only oW), ((ob 0), (ob 0)), { tape := [ok (ob 3)] }

/-- `BadOptionError.__init__`: does all of it twice -/
theorem opBadOptionError___init___wrong3 : Refuted (badOptionInit_only oW) (fun a => again ((badOptionInit oW) a)) :=
  bad (badOptionInit_only oW), ((ob 0), (ob 0)), { tape := [ok (ob 3)] }

/-- `BadOptionError.__init__`: gives None where it has to raise -/
theorem opBadOptionError___init___wrong4 : Refuted (badOptionInit_only oW) (fun a => mute () ((badOptionInit oW) a)) :=
  bad (badOptionInit_only oW), ((ob 0), (ob 2)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `BadOptionError.__str__`: `other` in place of `opt_str` -/
theorem opBadOptionError___str___wrong1 : Refuted (badOptionStr_only oW) (badOptionStr (swap "opt_str" "other" oW)) :=
  bad (badOptionStr_only oW), ((ob 0)), { tape := [ok (ob 0), ok (ob 0), ok (ob 3)] }

/-- `BadOptionError.__str__`: the arguments of `_ % _` the other way round -/
theorem opBadOptionError___str___wrong2 : Refuted (badOptionStr_only oW) (badOptionStr (turn "_ % _" oW)) :=
  bad (badOptionStr_only oW), ((ob 5)), { tape := [ok (ob 3), ok (ob 2), ok (ob 3)] }

/-- `BadOptionError.__str__`: the text 'x' in place of 'no such option: %s' -/
theorem opBadOptionError___str___wrong3 : Refuted (badOptionStr_only oW) (badOptionStr (text' "no such option: %s" "x" oW)) :=
  bad (badOptionStr_only oW), ((ob 0)), { tape := [ok (ob 0), ok (ob 0), ok (ob 3)] }

/-- `BadOptionError.__str__`: what `gettext(_)` is asked for in place of what it gives -/
theorem opBadOptionError___str___wrong4 : Refuted (badOptionStr_only oW) (badOptionStr (skip1 "gettext(_)" oW)) :=
  bad (badOptionStr_only oW), ((ob 0)), { tape := [ok (ob 0), ok (ob 0), ok (ob 3)] }

/-- `BadOptionError.__str__`: without `gettext(_)` -/
theorem opBadOptionError___str___wrong5 : Refuted (badOptionStr_only oW) (badOptionStr (skip "gettext(_)" oW)) :=
  bad (badOptionStr_only oW), ((ob 0)), { tape := [ok (ob 0), ok (ob 0), ok (ob 3)] }

/-- `BadOptionError.__str__`: without `_ % _` -/
theorem opBadOptionError___str___wrong6 : Refuted (badOptionStr_only oW) (badOptionStr (skip "_ % _" oW)) :=
  bad (badOptionStr_only oW), ((ob 0)), { tape := [ok (ob 0), ok (ob 0), ok (ob 3)] }

/-- `AmbiguousOptionError.__init__`: `other` is set in place of `possibilities` -/
theorem opAmbiguousOptionError___init___wrong1 : Refuted (ambiguousInit_only oW) (ambiguousInit (swap "possibilities" "other" oW)) :=
  bad (ambiguousInit_only oW), ((ob 0), (ob 2), (ob 2)), { tape := [ok (ob 1), ok (ob 3)] }

/-- `AmbiguousOptionError.__init__`: the arguments of `BadOptionError.__init__(_, _)` the other way round -/
theorem opAmbiguousOptionError___init___wrong2 : Refuted (ambiguousInit_only oW) (ambiguousInit (turn "BadOptionError.__init__(_, _)" oW)) :=
  bad (ambiguousInit_only oW), ((ob 0), (ob 2), (ob 2)), { tape := [ok (ob 1), ok (ob 3)] }

/-- `AmbiguousOptionError.__init__`: `possibilities` is not set -/
theorem opAmbiguousOptionError___init___wrong3 : Refuted (ambiguousInit_only oW) (ambiguousInit (skip "possibilities" oW)) :=
  bad (ambiguousInit_only oW), ((ob 0), (ob 2), (ob 2)), { tape := [ok (ob 1), ok (ob 3)] }

/-- `AmbiguousOptionError.__init__`: without `BadOptionError.__init__(_, _)` -/
theorem opAmbiguousOptionError___init___wrong4 : Refuted (ambiguousInit_only oW) (ambiguousInit (skip "BadOptionError.__init__(_, _)" oW)) :=
  bad (ambiguousInit_only oW), ((ob 0), (ob 2), (ob 2)), { tape := [ok (ob 1), ok (ob 3)] }

/-- `AmbiguousOptionError.__str__`: `possibilities` in place of `opt_str` -/
theorem opAmbiguousOptionError___str___wrong1 : Refuted (ambiguousStr_only oW) (ambiguousStr (swap "opt_str" "possibilities" oW)) :=
  bad (ambiguousStr_only oW), ((ob 4)), { tape := [ok (ob 4), { raise := some (errV "ValueError" 2) }] }

/-- `AmbiguousOptionError.__str__`: the arguments of `_.join(_)` the other way round -/
theorem opAmbiguousOptionError___str___wrong2 : Refuted (ambiguousStr_only oW) (ambiguousStr (turn "_.join(_)" oW)) :=
  bad (ambiguousStr_only oW), ((ob 4)), { tape := [ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 1)] }

/-- `AmbiguousOptionError.__str__`: the text ', ' in place of 'ambiguous option: %s (%s?)' -/
theorem opAmbiguousOptionError___str___wrong3 : Refuted (ambiguousStr_only oW) (ambiguousStr (text' "ambiguous option: %s (%s?)" ", " oW)) :=
  bad (ambiguousStr_only oW), ((ob 3)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `AmbiguousOptionError.__str__`: what `gettext(_)` is asked for in place of what it gives -/
theorem opAmbiguousOptionError___str___wrong4 : Refuted (ambiguousStr_only oW) (ambiguousStr (skip1 "gettext(_)" oW)) :=
  bad (ambiguousStr_only oW), ((ob 3)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `AmbiguousOptionError.__str__`: without `gettext(_)` -/
theorem opAmbiguousOptionError___str___wrong5 : Refuted (ambiguousStr_only oW) (ambiguousStr (skip "gettext(_)" oW)) :=
  bad (ambiguousStr_only oW), ((ob 3)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `AmbiguousOptionError.__str__`: `opt_str` in place of `possibilities` -/
theorem opAmbiguousOptionError___str___wrong6 : Refuted (ambiguousStr_only oW) (ambiguousStr (swap "possibilities" "opt_str" oW)) :=
  bad (ambiguousStr_only oW), ((ob 4)), { tape := [ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 1)] }

/-- `HelpFormatter.__init__`: `other` is set in place of `parser` -/
theorem opHelpFormatter___init___wrong1 : Refuted (helpInit_only oW) (helpInit (swap "parser" "other" oW)) :=
  bad (helpInit_only oW), ((ob 5), (ob 5), (ob 5), none_, (ob 3)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `HelpFormatter.__init__`: the arguments of `_ - _` the other way round -/
theorem opHelpFormatter___init___wrong2 : Refuted (helpInit_only oW) (helpInit (turn "_ - _" oW)) :=
  bad (helpInit_only oW), ((ob 1), (ob 4), (ob 5), (ob 3), (ob 0)), { tape := [ok (ob 1), ok (ob 1), ok (ob 2), { raise := some (errV "ValueError" 1) }] }

/-- `HelpFormatter.__init__`: the text '%default' in place of 'COLUMNS' -/
theorem opHelpFormatter___init___wrong3 : Refuted (helpInit_only oW) (helpInit (text' "COLUMNS" "%default" oW)) :=
  bad (helpInit_only oW), ((ob 0), (ob 1), (ob 5), none_, (ob 5)), { tape := [ok (ob 4), ok (ob 3), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `HelpFormatter.__init__`: what `os.environ[_]` is asked for in place of what it gives -/
theorem opHelpFormatter___init___wrong4 : Refuted (helpInit_only oW) (helpInit (skip1 "os.environ[_]" oW)) :=
  bad (helpInit_only oW), ((ob 0), (ob 1), (ob 5), none_, (ob 5)), { tape := [ok (ob 4), ok (ob 3), { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `HelpFormatter.__init__`: `parser` is not set -/
theorem opHelpFormatter___init___wrong5 : Refuted (helpInit_only oW) (helpInit (skip "parser" oW)) :=
  bad (helpInit_only oW), ((ob 5), (ob 5), (ob 5), none_, (ob 3)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `HelpFormatter.__init__`: `other` is set in place of `indent_increment` -/
theorem opHelpFormatter___init___wrong6 : Refuted (helpInit_only oW) (helpInit (swap "indent_increment" "other" oW)) :=
  bad (helpInit_only oW), ((ob 4), (ob 0), (ob 0), (ob 3), (ob 4)), { tape := [ok (ob 4), { raise := some (errV "OSError" 0) }] }

/-- `HelpFormatter.set_parser`: `other` is set in place of `parser` -/
theorem opHelpFormatter_set_parser_wrong1 : Refuted (setParser_only oW) (setParser (swap "parser" "other" oW)) :=
  bad (setParser_only oW), ((ob 4), (ob 0)), { tape := [ok (ob 1)] }

/-- `HelpFormatter.set_parser`: `parser` is not set -/
theorem opHelpFormatter_set_parser_wrong2 : Refuted (setParser_only oW) (setParser (skip "parser" oW)) :=
  bad (setParser_only oW), ((ob 4), (ob 0)), { tape := [ok (ob 1)] }

/-- `HelpFormatter.set_parser`: does all of it twice -/
theorem opHelpFormatter_set_parser_wrong3 : Refuted (setParser_only oW) (fun a => again ((setParser oW) a)) :=
  bad (setParser_only oW), ((ob 4), (ob 0)), { tape := [ok (ob 1)] }

/-- `HelpFormatter.set_parser`: gives None where it has to raise -/
theorem opHelpFormatter_set_parser_wrong4 : Refuted (setParser_only oW) (fun a => mute () ((setParser oW) a)) :=
  bad (setParser_only oW), ((ob 3), (ob 3)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `HelpFormatter.set_short_opt_delimiter`: the opposite of what `_ == _` says -/
theorem opHelpFormatter_set_short_opt_delimiter_wrong1 : Refuted (setShortDelim_only oW) (setShortDelim (deny "_ == _" oW)) :=
  bad (setShortDelim_only oW), ((ob 2), (tx "x")), { tape := [ok (ob 0)] }

/-- `HelpFormatter.set_short_opt_delimiter`: `other` is set in place of `_short_opt_fmt` -/
theorem opHelpFormatter_set_short_opt_delimiter_wrong2 : Refuted (setShortDelim_only oW) (setShortDelim (swap "_short_opt_fmt" "other" oW)) :=
  bad (setShortDelim_only oW), ((ob 3), (tx "")), { tape := [ok (ob 2)] }

/-- `HelpFormatter.set_short_opt_delimiter`: the arguments of `_ % _` the other way round -/
theorem opHelpFormatter_set_short_opt_delimiter_wrong3 : Refuted (setShortDelim_only oW) (setShortDelim (turn "_ % _" oW)) :=
  bad (setShortDelim_only oW), ((ob 2), (tx "x")), { tape := [ok (ob 0)] }

/-- `HelpFormatter.set_short_opt_delimiter`: the text 'invalid metavar delimiter for short options: %r' in place of ' ' -/
theorem opHelpFormatter_set_short_opt_delimiter_wrong4 : Refuted (setShortDelim_only oW) (setShortDelim (text' " " "invalid metavar delimiter for short options: %r" oW)) :=
  bad (setShortDelim_only oW), ((ob 5), (tx " ")), { tape := [ok (ob 5)] }

/-- `HelpFormatter.set_short_opt_delimiter`: `_short_opt_fmt` is not set -/
theorem opHelpFormatter_set_short_opt_delimiter_wrong5 : Refuted (setShortDelim_only oW) (setShortDelim (skip "_short_opt_fmt" oW)) :=
  bad (setShortDelim_only oW), ((ob 3), (tx "")), { tape := [ok (ob 2)] }

/-- `HelpFormatter.set_short_opt_delimiter`: the arguments of `_ + _` the other way round -/
theorem opHelpFormatter_set_short_opt_delimiter_wrong6 : Refuted (setShortDelim_only oW) (setShortDelim (turn "_ + _" oW)) :=
  bad (setShortDelim_only oW), ((ob 0), (ob 1)), { tape := [yes, ok (ob 2), ok (ob 1), ok (ob 5)] }

/-- `HelpFormatter.set_long_opt_delimiter`: the opposite of what `_ == _` says -/
theorem opHelpFormatter_set_long_opt_delimiter_wrong1 : Refuted (setLongDelim_only oW) (setLongDelim (deny "_ == _" oW)) :=
  bad (setLongDelim_only oW), ((ob 4), (tx "")), { tape := [ok (ob 3)] }

/-- `HelpFormatter.set_long_opt_delimiter`: `other` is set in place of `_long_opt_fmt` -/
theorem opHelpFormatter_set_long_opt_delimiter_wrong2 : Refuted (setLongDelim_only oW) (setLongDelim (swap "_long_opt_fmt" "other" oW)) :=
  bad (setLongDelim_only oW), ((ob 0), (tx "=")), { tape := [ok (ob 2)] }

/-- `HelpFormatter.set_long_opt_delimiter`: the arguments of `_ + _` the other way round -/
theorem opHelpFormatter_set_long_opt_delimiter_wrong3 : Refuted (setLongDelim_only oW) (setLongDelim (turn "_ + _" oW)) :=
  bad (setLongDelim_only oW), ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), ok (ob 1), ok (ob 4)] }

/-- `HelpFormatter.set_long_opt_delimiter`: the text '%s' in place of '=' -/
theorem opHelpFormatter_set_long_opt_delimiter_wrong4 : Refuted (setLongDelim_only oW) (setLongDelim (text' "=" "%s" oW)) :=
  bad (setLongDelim_only oW), ((ob 0), (tx "=")), { tape := [ok (ob 2)] }

/-- `HelpFormatter.set_long_opt_delimiter`: `_long_opt_fmt` is not set -/
theorem opHelpFormatter_set_long_opt_delimiter_wrong5 : Refuted (setLongDelim_only oW) (setLongDelim (skip "_long_opt_fmt" oW)) :=
  bad (setLongDelim_only oW), ((ob 0), (tx "=")), { tape := [ok (ob 2)] }

/-- `HelpFormatter.set_long_opt_delimiter`: the arguments of `_ % _` the other way round -/
theorem opHelpFormatter_set_long_opt_delimiter_wrong6 : Refuted (setLongDelim_only oW) (setLongDelim (turn "_ % _" oW)) :=
  bad (setLongDelim_only oW), ((ob 4), (tx "")), { tape := [ok (ob 3)] }

/-- `HelpFormatter.indent`: `indent_increment` in place of `current_indent` -/
theorem opHelpFormatter_indent_wrong1 : Refuted (indent_only oW) (indent (swap "current_indent" "indent_increment" oW)) :=
  bad (indent_only oW), ((ob 5)), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `HelpFormatter.indent`: 2 in place of 1 -/
theorem opHelpFormatter_indent_wrong2 : Refuted (indent_only oW) (indent (int' (1) (2) oW)) :=
  bad (indent_only oW), ((ob 1)), { tape := [ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 1)] }

/-- `HelpFormatter.indent`: `current_indent` is not set -/
theorem opHelpFormatter_indent_wrong3 : Refuted (indent_only oW) (indent (skip "current_indent" oW)) :=
  bad (indent_only oW), ((ob 1)), { tape := [ok (ob 2), ok (ob 5), ok (ob 1), { raise := some (errV "OSError" 0) }] }

/-- `HelpFormatter.indent`: `level` in place of `indent_increment` -/
theorem opHelpFormatter_indent_wrong4 : Refuted (indent_only oW) (indent (swap "indent_increment" "level" oW)) :=
  bad (indent_only oW), ((ob 5)), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `HelpFormatter.indent`: `level` is not set -/
theorem opHelpFormatter_indent_wrong5 : Refuted (indent_only oW) (indent (skip "level" oW)) :=
  bad (indent_only oW), ((ob 1)), { tape := [ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 1)] }

/-- `HelpFormatter.indent`: `current_indent` in place of `level` -/
theorem opHelpFormatter_indent_wrong6 : Refuted (indent_only oW) (indent (swap "level" "current_indent" oW)) :=
  bad (indent_only oW), ((ob 1)), { tape := [ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 1)] }

/-- `HelpFormatter.dedent`: the opposite of what `_ >= _` says -/
theorem opHelpFormatter_dedent_wrong1 : Refuted (dedent_only oW) (dedent (deny "_ >= _" oW)) :=
  bad (dedent_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 2), no] }

/-- `HelpFormatter.dedent`: `indent_increment` in place of `current_indent` -/
theorem opHelpFormatter_dedent_wrong2 : Refuted (dedent_only oW) (dedent (swap "current_indent" "indent_increment" oW)) :=
  bad (dedent_only oW), ((ob 2)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `HelpFormatter.dedent`: the text 'x' in place of 'Indent decreased below 0.' -/
theorem opHelpFormatter_dedent_wrong3 : Refuted (dedent_only oW) (dedent (text' "Indent decreased below 0." "x" oW)) :=
  bad (dedent_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 2), no] }

/-- `HelpFormatter.dedent`: `current_indent` is not set -/
theorem opHelpFormatter_dedent_wrong4 : Refuted (dedent_only oW) (dedent (skip "current_indent" oW)) :=
  bad (dedent_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 2), no] }

/-- `HelpFormatter.dedent`: `level` in place of `indent_increment` -/
theorem opHelpFormatter_dedent_wrong5 : Refuted (dedent_only oW) (dedent (swap "indent_increment" "level" oW)) :=
  bad (dedent_only oW), ((ob 0)), { tape := [ok (ob 3), { raise := some (errV "ValueError" 2) }] }

/-- `HelpFormatter.dedent`: 1 in place of 0 -/
theorem opHelpFormatter_dedent_wrong6 : Refuted (dedent_only oW) (dedent (int' (0) (1) oW)) :=
  bad (dedent_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 2), no] }

/-- `HelpFormatter.format_usage`: the text 'x' in place of 'subclasses must implement' -/
theorem opHelpFormatter_format_usage_wrong1 : Refuted (abstract_only oW) (abstract_ (text' "subclasses must implement" "x" oW)) :=
  bad (abstract_only oW), ((ob 3), (ob 3)), { tape := [] }

/-- `HelpFormatter.format_heading`: the text 'x' in place of 'subclasses must implement' -/
theorem opHelpFormatter_format_heading_wrong1 : Refuted (abstract_only oW) (abstract_ (text' "subclasses must implement" "x" oW)) :=
  bad (abstract_only oW), ((ob 0), (ob 1)), { tape := [] }

/-- `HelpFormatter._format_text`: `current_indent` in place of `width` -/
theorem opHelpFormatter__format_text_wrong1 : Refuted (formatText_only oW) (formatText (swap "width" "current_indent" oW)) :=
  bad (formatText_only oW), ((ob 5), (ob 0)), { tape := [ok (ob 5), { raise := some (errV "ValueError" 0) }] }

/-- `HelpFormatter._format_text`: the arguments of `_ - _` the other way round -/
theorem opHelpFormatter__format_text_wrong2 : Refuted (formatText_only oW) (formatText (turn "_ - _" oW)) :=
  bad (formatText_only oW), ((ob 5), (ob 2)), { tape := [ok (ob 5), ok (ob 2), ok (ob 5), { raise := some (errV "OSError" 1) }] }

/-- `HelpFormatter._format_text`: the text 'x' in place of ' ' -/
theorem opHelpFormatter__format_text_wrong3 : Refuted (formatText_only oW) (formatText (text' " " "x" oW)) :=
  bad (formatText_only oW), ((ob 4), (ob 1)), { tape := [ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 4), ok (ob 5), ok (ob 3)] }

/-- `HelpFormatter._format_text`: without `import textwrap` -/
theorem opHelpFormatter__format_text_wrong4 : Refuted (formatText_only oW) (formatText (skip "import textwrap" oW)) :=
  bad (formatText_only oW), ((ob 0), (ob 1)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `HelpFormatter._format_text`: `width` in place of `current_indent` -/
theorem opHelpFormatter__format_text_wrong5 : Refuted (formatText_only oW) (formatText (swap "current_indent" "width" oW)) :=
  bad (formatText_only oW), ((ob 2), (ob 3)), { tape := [ok (ob 3), ok (ob 5), { raise := some (errV "OSError" 2) }] }

/-- `HelpFormatter._format_text`: the arguments of `max(_, _)` the other way round -/
theorem opHelpFormatter__format_text_wrong6 : Refuted (formatText_only oW) (formatText (turn "max(_, _)" oW)) :=
  bad (formatText_only oW), ((ob 5), (ob 1)), { tape := [ok (ob 4), ok (ob 4), ok (ob 3), ok (ob 3), { raise := some (errV "ValueError" 0) }] }

/-- `HelpFormatter.format_description`: a value that is true is taken for a false one, and the other way round -/
theorem opHelpFormatter_format_description_wrong1 : Refuted (formatDescription_only oW) (formatDescription (denyAll oW)) :=
  bad (formatDescription_only oW), ((ob 4), (ob 5)), { tape := [no] }

/-- `HelpFormatter.format_description`: the arguments of `_._format_text(_)` the other way round -/
theorem opHelpFormatter_format_description_wrong2 : Refuted (formatDescription_only oW) (formatDescription (turn "_._format_text(_)" oW)) :=
  bad (formatDescription_only oW), ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), ok (ob 4)] }

/-- `HelpFormatter.format_description`: the text 'x' in place of '\n' -/
theorem opHelpFormatter_format_description_wrong3 : Refuted (formatDescription_only oW) (formatDescription (text' "\n" "x" oW)) :=
  bad (formatDescription_only oW), ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), ok (ob 4)] }

/-- `HelpFormatter.format_description`: without `_._format_text(_)` -/
theorem opHelpFormatter_format_description_wrong4 : Refuted (formatDescription_only oW) (formatDescription (skip "_._format_text(_)" oW)) :=
  bad (formatDescription_only oW), ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), ok (ob 4)] }

/-- `HelpFormatter.format_description`: the arguments of `_ + _` the other way round -/
theorem opHelpFormatter_format_description_wrong5 : Refuted (formatDescription_only oW) (formatDescription (turn "_ + _" oW)) :=
  bad (formatDescription_only oW), ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), ok (ob 4)] }

/-- `HelpFormatter.format_description`: without `_ + _` -/
theorem opHelpFormatter_format_description_wrong6 : Refuted (formatDescription_only oW) (formatDescription (skip "_ + _" oW)) :=
  bad (formatDescription_only oW), ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), ok (ob 4)] }

/-- `HelpFormatter.format_epilog`: a value that is true is taken for a false one, and the other way round -/
theorem opHelpFormatter_format_epilog_wrong1 : Refuted (formatEpilog_only oW) (formatEpilog (denyAll oW)) :=
  bad (formatEpilog_only oW), ((ob 4), (ob 0)), { tape := [no] }

/-- `HelpFormatter.format_epilog`: the arguments of `_._format_text(_)` the other way round -/
theorem opHelpFormatter_format_epilog_wrong2 : Refuted (formatEpilog_only oW) (formatEpilog (turn "_._format_text(_)" oW)) :=
  bad (formatEpilog_only oW), ((ob 2), (ob 0)), { tape := [yes, ok (ob 4), ok (ob 5), ok (ob 4)] }

/-- `HelpFormatter.format_epilog`: the text 'x' in place of '\n' -/
theorem opHelpFormatter_format_epilog_wrong3 : Refuted (formatEpilog_only oW) (formatEpilog (text' "\n" "x" oW)) :=
  bad (formatEpilog_only oW), ((ob 2), (ob 0)), { tape := [yes, ok (ob 4), ok (ob 5), ok (ob 4)] }

/-- `HelpFormatter.format_epilog`: without `_._format_text(_)` -/
theorem opHelpFormatter_format_epilog_wrong4 : Refuted (formatEpilog_only oW) (formatEpilog (skip "_._format_text(_)" oW)) :=
  bad (formatEpilog_only oW), ((ob 2), (ob 0)), { tape := [yes, ok (ob 4), ok (ob 5), ok (ob 4)] }

/-- `HelpFormatter.format_epilog`: the arguments of `_ + _` the other way round -/
theorem opHelpFormatter_format_epilog_wrong5 : Refuted (formatEpilog_only oW) (formatEpilog (turn "_ + _" oW)) :=
  bad (formatEpilog_only oW), ((ob 2), (ob 0)), { tape := [yes, ok (ob 4), ok (ob 5), ok (ob 4)] }

/-- `HelpFormatter.format_epilog`: without `_ + _` -/
theorem opHelpFormatter_format_epilog_wrong6 : Refuted (formatEpilog_only oW) (formatEpilog (skip "_ + _" oW)) :=
  bad (formatEpilog_only oW), ((ob 2), (ob 0)), { tape := [yes, ok (ob 4), ok (ob 5), ok (ob 4)] }

/-- `HelpFormatter.expand_default`: a value that is true is taken for a false one, and the other way round -/
theorem opHelpFormatter_expand_default_wrong1 : Refuted (expandDefault_only oW) (expandDefault (denyAll oW)) :=
  bad (expandDefault_only oW), ((ob 4), (ob 3)), { tape := [ok (ob 3), ok (ob 5), yes, ok none_] }

/-- `HelpFormatter.expand_default`: `help` in place of `parser` -/
theorem opHelpFormatter_expand_default_wrong2 : Refuted (expandDefault_only oW) (expandDefault (swap "parser" "help" oW)) :=
  bad (expandDefault_only oW), ((ob 3), (ob 3)), { tape := [ok none_, ok (ob 5)] }

/-- `HelpFormatter.expand_default`: the arguments of `_.get(_)` the other way round -/
theorem opHelpFormatter_expand_default_wrong3 : Refuted (expandDefault_only oW) (expandDefault (turn "_.get(_)" oW)) :=
  bad (expandDefault_only oW), ((ob 1), (ob 2)), { tape := [ok (ob 2), ok (ob 1), yes, ok (ob 1), ok (ob 1), ok none_, ok (ob 1), ok (ob 2), ok (ob 4), ok (ob 0), ok (ob 3)] }

/-- `HelpFormatter.expand_default`: None is not known as None -/
theorem opHelpFormatter_expand_default_wrong4 : Refuted (expandDefault_only oW) (expandDefault (noNone oW)) :=
  bad (expandDefault_only oW), ((ob 3), (ob 3)), { tape := [ok none_, ok (ob 5)] }

/-- `HelpFormatter.expand_default`: what `str(_)` is asked for in place of what it gives -/
theorem opHelpFormatter_expand_default_wrong5 : Refuted (expandDefault_only oW) (expandDefault (skip1 "str(_)" oW)) :=
  bad (expandDefault_only oW), ((ob 1), (ob 2)), { tape := [ok (ob 2), ok (ob 1), yes, ok (ob 1), ok (ob 1), ok none_, ok (ob 1), ok (ob 2), ok (ob 4), ok (ob 0), ok (ob 3)] }

/-- `HelpFormatter.expand_default`: without `_.get(_)` -/
theorem opHelpFormatter_expand_default_wrong6 : Refuted (expandDefault_only oW) (expandDefault (skip "_.get(_)" oW)) :=
  bad (expandDefault_only oW), ((ob 1), (ob 2)), { tape := [ok (ob 2), ok (ob 1), yes, ok (ob 1), ok (ob 1), ok none_, ok (ob 1), ok (ob 2), ok (ob 4), ok (ob 0), ok (ob 3)] }

/-- `HelpFormatter.format_option`: the opposite of what `_ < _` says -/
theorem opHelpFormatter_format_option_wrong1 : Refuted (formatOption_only oW 200) (formatOption (deny "_ < _" oW) 200) :=
  bad (formatOption_only oW 200), ((ob 5), (ob 2)), { tape := [ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 1), ok (ob 5), ok (ob 2), is (0), no, ok (ob 1), ok (ob 1), { raise := some (errV "ValueError" 1) }] }

/-- `HelpFormatter.format_option`: `help_position` in place of `option_strings` -/
theorem opHelpFormatter_format_option_wrong2 : Refuted (formatOption_only oW 200) (formatOption (swap "option_strings" "help_position" oW) 200) :=
  bad (formatOption_only oW 200), ((ob 5), (ob 1)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `HelpFormatter.format_option`: the arguments of `_[_]` the other way round -/
theorem opHelpFormatter_format_option_wrong3 : Refuted (formatOption_only oW 200) (formatOption (turn "_[_]" oW) 200) :=
  bad (formatOption_only oW 200), ((ob 2), (ob 4)), { tape := [ok (ob 2), { raise := some (errV "ValueError" 2) }] }

/-- `HelpFormatter.format_option`: the text '%*s%-*s  ' in place of '%*s%s\n' -/
theorem opHelpFormatter_format_option_wrong4 : Refuted (formatOption_only oW 200) (formatOption (text' "%*s%s\n" "%*s%-*s  " oW) 200) :=
  bad (formatOption_only oW 200), ((ob 3), (ob 3)), { tape := [ok (ob 3), ok (ob 5), ok (ob 0), ok (ob 1), ok (ob 5), ok (ob 1), is (2), yes, ok (ob 1), ok (ob 3), ok (ob 0), { raise := some (errV "ValueError" 2) }] }

/-- `HelpFormatter.format_option`: without `_[_]` -/
theorem opHelpFormatter_format_option_wrong5 : Refuted (formatOption_only oW 200) (formatOption (skip "_[_]" oW) 200) :=
  bad (formatOption_only oW 200), ((ob 2), (ob 4)), { tape := [ok (ob 2), { raise := some (errV "ValueError" 2) }] }

/-- `HelpFormatter.format_option`: the opposite of what `_ != _` says -/
theorem opHelpFormatter_format_option_wrong6 : Refuted (formatOption_only oW 200) (formatOption (deny "_ != _" oW) 200) :=
  bad (formatOption_only oW 200), ((ob 4), (ob 1)), { tape := [ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 0), ok (ob 4), ok (ob 2), is (0), no, ok (ob 1), ok (ob 0), ok (ob 0), no, ok (ob 5), yes, ok (ob 1)] }

/-- `HelpFormatter.store_option_strings`: `option_strings` in place of `option_list` -/
theorem opHelpFormatter_store_option_strings_wrong1 : Refuted (storeStrings_only oW 200) (storeStrings (swap "option_list" "option_strings" oW) 200) :=
  bad (storeStrings_only oW 200), ((ob 4), (ob 2)), { tape := [ok (ob 2), { raise := some (errV "OSError" 2) }] }

/-- `HelpFormatter.store_option_strings`: the arguments of `_.format_option_strings(_)` the other way round -/
theorem opHelpFormatter_store_option_strings_wrong2 : Refuted (storeStrings_only oW 200) (storeStrings (turn "_.format_option_strings(_)" oW) 200) :=
  bad (storeStrings_only oW 200), ((ob 2), (ob 4)), { tape := [ok (ob 2), ok (ob 1), ok (ob 3), { stop := false, o := (ob 4) }, { raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `HelpFormatter.store_option_strings`: 3 in place of 2 -/
theorem opHelpFormatter_store_option_strings_wrong3 : Refuted (storeStrings_only oW 200) (storeStrings (int' (2) (3) oW) 200) :=
  bad (storeStrings_only oW 200), ((ob 2), (ob 4)), { tape := [ok (ob 3), ok (ob 0), ok (ob 2), { stop := false, o := (ob 1) }, ok (ob 4), ok (ob 0), ok (ob 4), is (2), ok (ob 2), ok (ob 0), ok (ob 4), { raise := some (errV "OSError" 0) }] }

/-- `HelpFormatter.store_option_strings`: what `_.indent()` is asked for in place of what it gives -/
theorem opHelpFormatter_store_option_strings_wrong4 : Refuted (storeStrings_only oW 200) (storeStrings (skip1 "_.indent()" oW) 200) :=
  bad (storeStrings_only oW 200), ((ob 3), (ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `HelpFormatter.store_option_strings`: `help_position` is not set -/
theorem opHelpFormatter_store_option_strings_wrong5 : Refuted (storeStrings_only oW 200) (storeStrings (skip "help_position" oW) 200) :=
  bad (storeStrings_only oW 200), ((ob 2), (ob 0)), { tape := [ok (ob 2), ok (ob 5), ok (ob 3), { stop := true }, ok (ob 0), ok (ob 5), ok (ob 0), { stop := true }, ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 0), ok (ob 5)] }

/-- `HelpFormatter.store_option_strings`: `current_indent` in place of `option_strings` -/
theorem opHelpFormatter_store_option_strings_wrong6 : Refuted (storeStrings_only oW 200) (storeStrings (swap "option_strings" "current_indent" oW) 200) :=
  bad (storeStrings_only oW 200), ((ob 0), (ob 1)), { tape := [ok (ob 3), ok (ob 5), ok (ob 1), { stop := false, o := (ob 2) }, ok (ob 3), ok (ob 5), { raise := some (errV "ValueError" 0) }] }

/-- `HelpFormatter.format_option_strings`: a value that is true is taken for a false one, and the other way round -/
theorem opHelpFormatter_format_option_strings_wrong1 : Refuted (optionStrings_only oW 200) (optionStrings (denyAll oW) 200) :=
  bad (optionStrings_only oW 200), ((ob 3), (ob 0)), { tape := [ok (ob 2), yes, { raise := some (errV "OSError" 1) }] }

/-- `HelpFormatter.format_option_strings`: `_short_opts` in place of `metavar` -/
theorem opHelpFormatter_format_option_strings_wrong2 : Refuted (optionStrings_only oW 200) (optionStrings (swap "metavar" "_short_opts" oW) 200) :=
  bad (optionStrings_only oW 200), ((ob 3), (ob 0)), { tape := [ok (ob 2), yes, { raise := some (errV "OSError" 1) }] }

/-- `HelpFormatter.format_option_strings`: the arguments of `_ + _` the other way round -/
theorem opHelpFormatter_format_option_strings_wrong3 : Refuted (optionStrings_only oW 200) (optionStrings (turn "_ + _" oW) 200) :=
  bad (optionStrings_only oW 200), ((ob 0), (ob 1)), { tape := [ok (ob 3), no, ok (ob 0), ok (ob 3), ok (ob 3), yes, ok (ob 2), ok (ob 0)] }

/-- `HelpFormatter.format_option_strings`: the text 'x' in place of ', ' -/
theorem opHelpFormatter_format_option_strings_wrong4 : Refuted (optionStrings_only oW 200) (optionStrings (text' ", " "x" oW) 200) :=
  bad (optionStrings_only oW 200), ((ob 0), (ob 1)), { tape := [ok (ob 3), no, ok (ob 0), ok (ob 3), ok (ob 3), yes, ok (ob 2), ok (ob 0)] }

/-- `HelpFormatter.format_option_strings`: what `_.takes_value()` is asked for in place of what it gives -/
theorem opHelpFormatter_format_option_strings_wrong5 : Refuted (optionStrings_only oW 200) (optionStrings (skip1 "_.takes_value()" oW) 200) :=
  bad (optionStrings_only oW 200), ((ob 2), (ob 1)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `HelpFormatter.format_option_strings`: without `_.takes_value()` -/
theorem opHelpFormatter_format_option_strings_wrong6 : Refuted (optionStrings_only oW 200) (optionStrings (skip "_.takes_value()" oW) 200) :=
  bad (optionStrings_only oW 200), ((ob 2), (ob 1)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `IndentedHelpFormatter.__init__`: the arguments of `HelpFormatter.__init__(_, _, _, _, _)` the other way round -/
theorem opIndentedHelpFormatter___init___wrong1 : Refuted (indentedInit_only oW) (indentedInit (turn "HelpFormatter.__init__(_, _, _, _, _)" oW)) :=
  bad (indentedInit_only oW), ((ob 5), (some none_), (some none_), (some (ob 4)), (some (ob 2))), { tape := [ok (ob 1)] }

/-- `IndentedHelpFormatter.__init__`: 25 in place of 24 -/
theorem opIndentedHelpFormatter___init___wrong2 : Refuted (indentedInit_only oW) (indentedInit (int' (24) (25) oW)) :=
  bad (indentedInit_only oW), ((ob 4), (some (ob 3)), none, (some none_), (some none_)), { tape := [ok (ob 5)] }

/-- `IndentedHelpFormatter.__init__`: without `HelpFormatter.__init__(_, _, _, _, _)` -/
theorem opIndentedHelpFormatter___init___wrong3 : Refuted (indentedInit_only oW) (indentedInit (skip "HelpFormatter.__init__(_, _, _, _, _)" oW)) :=
  bad (indentedInit_only oW), ((ob 5), (some none_), (some none_), (some (ob 4)), (some (ob 2))), { tape := [ok (ob 1)] }

/-- `IndentedHelpFormatter.__init__`: 3 in place of 2 -/
theorem opIndentedHelpFormatter___init___wrong4 : Refuted (indentedInit_only oW) (indentedInit (int' (2) (3) oW)) :=
  bad (indentedInit_only oW), ((ob 5), none, (some (ob 3)), none, none), { tape := [ok (ob 4)] }

/-- `IndentedHelpFormatter.__init__`: 2 in place of 1 -/
theorem opIndentedHelpFormatter___init___wrong5 : Refuted (indentedInit_only oW) (indentedInit (int' (1) (2) oW)) :=
  bad (indentedInit_only oW), ((ob 5), none, (some (ob 3)), none, none), { tape := [ok (ob 4)] }

/-- `IndentedHelpFormatter.format_usage`: the arguments of `_ % _` the other way round -/
theorem opIndentedHelpFormatter_format_usage_wrong1 : Refuted (indentedUsage_only oW) (indentedUsage (turn "_ % _" oW)) :=
  bad (indentedUsage_only oW), ((ob 4), (ob 3)), { tape := [ok (ob 2), ok (ob 5)] }

/-- `IndentedHelpFormatter.format_usage`: the text 'x' in place of 'Usage: %s\n' -/
theorem opIndentedHelpFormatter_format_usage_wrong2 : Refuted (indentedUsage_only oW) (indentedUsage (text' "Usage: %s\n" "x" oW)) :=
  bad (indentedUsage_only oW), ((ob 4), (ob 3)), { tape := [ok (ob 2), ok (ob 5)] }

/-- `IndentedHelpFormatter.format_usage`: what `gettext(_)` is asked for in place of what it gives -/
theorem opIndentedHelpFormatter_format_usage_wrong3 : Refuted (indentedUsage_only oW) (indentedUsage (skip1 "gettext(_)" oW)) :=
  bad (indentedUsage_only oW), ((ob 4), (ob 3)), { tape := [ok (ob 2), ok (ob 5)] }

/-- `IndentedHelpFormatter.format_usage`: without `gettext(_)` -/
theorem opIndentedHelpFormatter_format_usage_wrong4 : Refuted (indentedUsage_only oW) (indentedUsage (skip "gettext(_)" oW)) :=
  bad (indentedUsage_only oW), ((ob 4), (ob 3)), { tape := [ok (ob 2), ok (ob 5)] }

/-- `IndentedHelpFormatter.format_usage`: without `_ % _` -/
theorem opIndentedHelpFormatter_format_usage_wrong5 : Refuted (indentedUsage_only oW) (indentedUsage (skip "_ % _" oW)) :=
  bad (indentedUsage_only oW), ((ob 4), (ob 3)), { tape := [ok (ob 2), ok (ob 5)] }

/-- `IndentedHelpFormatter.format_heading`: `other` in place of `current_indent` -/
theorem opIndentedHelpFormatter_format_heading_wrong1 : Refuted (indentedHeading_only oW) (indentedHeading (swap "current_indent" "other" oW)) :=
  bad (indentedHeading_only oW), ((ob 1), (ob 0)), { tape := [ok (ob 3), ok (ob 2)] }

/-- `IndentedHelpFormatter.format_heading`: the arguments of `_ % _` the other way round -/
theorem opIndentedHelpFormatter_format_heading_wrong2 : Refuted (indentedHeading_only oW) (indentedHeading (turn "_ % _" oW)) :=
  bad (indentedHeading_only oW), ((ob 1), (ob 0)), { tape := [ok (ob 3), ok (ob 2)] }

/-- `IndentedHelpFormatter.format_heading`: the text 'x' in place of '%*s%s:\n' -/
theorem opIndentedHelpFormatter_format_heading_wrong3 : Refuted (indentedHeading_only oW) (indentedHeading (text' "%*s%s:\n" "x" oW)) :=
  bad (indentedHeading_only oW), ((ob 1), (ob 0)), { tape := [ok (ob 3), ok (ob 2)] }

/-- `IndentedHelpFormatter.format_heading`: without `_ % _` -/
theorem opIndentedHelpFormatter_format_heading_wrong4 : Refuted (indentedHeading_only oW) (indentedHeading (skip "_ % _" oW)) :=
  bad (indentedHeading_only oW), ((ob 1), (ob 0)), { tape := [ok (ob 3), ok (ob 2)] }

/-- `TitledHelpFormatter.__init__`: the arguments of `HelpFormatter.__init__(_, _, _, _, _)` the other way round -/
theorem opTitledHelpFormatter___init___wrong1 : Refuted (titledInit_only oW) (titledInit (turn "HelpFormatter.__init__(_, _, _, _, _)" oW)) :=
  bad (titledInit_only oW), ((ob 1), (some none_), none, (some (ob 5)), (some none_)), { tape := [ok (ob 2)] }

/-- `TitledHelpFormatter.__init__`: 25 in place of 24 -/
theorem opTitledHelpFormatter___init___wrong2 : Refuted (titledInit_only oW) (titledInit (int' (24) (25) oW)) :=
  bad (titledInit_only oW), ((ob 1), (some none_), none, (some (ob 5)), (some none_)), { tape := [ok (ob 2)] }

/-- `TitledHelpFormatter.__init__`: without `HelpFormatter.__init__(_, _, _, _, _)` -/
theorem opTitledHelpFormatter___init___wrong3 : Refuted (titledInit_only oW) (titledInit (skip "HelpFormatter.__init__(_, _, _, _, _)" oW)) :=
  bad (titledInit_only oW), ((ob 1), (some none_), none, (some (ob 5)), (some none_)), { tape := [ok (ob 2)] }

/-- `TitledHelpFormatter.__init__`: 1 in place of 0 -/
theorem opTitledHelpFormatter___init___wrong4 : Refuted (titledInit_only oW) (titledInit (int' (0) (1) oW)) :=
  bad (titledInit_only oW), ((ob 3), (some none_), none, (some none_), none), { tape := [ok (ob 2)] }

/-- `TitledHelpFormatter.format_usage`: the arguments of `_.format_heading(_)` the other way round -/
theorem opTitledHelpFormatter_format_usage_wrong1 : Refuted (titledUsage_only oW) (titledUsage (turn "_.format_heading(_)" oW)) :=
  bad (titledUsage_only oW), ((ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 5), { t := cs "" }, { t := cs "" }] }

/-- `TitledHelpFormatter.format_usage`: the text 'b/c  a\n' in place of 'Usage' -/
theorem opTitledHelpFormatter_format_usage_wrong2 : Refuted (titledUsage_only oW) (titledUsage (text' "Usage" "b/c  a\n" oW)) :=
  bad (titledUsage_only oW), ((ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 5), { t := cs "" }, { t := cs "" }] }

/-- `TitledHelpFormatter.format_usage`: what `gettext(_)` is asked for in place of what it gives -/
theorem opTitledHelpFormatter_format_usage_wrong3 : Refuted (titledUsage_only oW) (titledUsage (skip1 "gettext(_)" oW)) :=
  bad (titledUsage_only oW), ((ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 5), { t := cs "" }, { t := cs "" }] }

/-- `TitledHelpFormatter.format_usage`: without `gettext(_)` -/
theorem opTitledHelpFormatter_format_usage_wrong4 : Refuted (titledUsage_only oW) (titledUsage (skip "gettext(_)" oW)) :=
  bad (titledUsage_only oW), ((ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 5), { t := cs "" }, { t := cs "" }] }

/-- `TitledHelpFormatter.format_usage`: the text 'a  \n' in place of 'b/c  a\n' -/
theorem opTitledHelpFormatter_format_usage_wrong5 : Refuted (titledUsage_only oW) (titledUsage (text' "b/c  a\n" "a  \n" oW)) :=
  bad (titledUsage_only oW), ((ob 0), (ob 1)), { tape := [ok (ob 4), ok (ob 0), { t := cs "b/c" }, { t := cs "a" }] }

/-- `TitledHelpFormatter.format_usage`: without `_.format_heading(_)` -/
theorem opTitledHelpFormatter_format_usage_wrong6 : Refuted (titledUsage_only oW) (titledUsage (skip "_.format_heading(_)" oW)) :=
  bad (titledUsage_only oW), ((ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 5), { t := cs "" }, { t := cs "" }] }

/-- `TitledHelpFormatter.format_heading`: `other` in place of `level` -/
theorem opTitledHelpFormatter_format_heading_wrong1 : Refuted (titledHeading_only oW) (titledHeading (swap "level" "other" oW)) :=
  bad (titledHeading_only oW), ((ob 3), (ob 2)), { tape := [{ t := cs "" }, ok (ob 5), ok (ob 3), is (1), ok (ob 3), { t := cs "" }] }

/-- `TitledHelpFormatter.format_heading`: the arguments of `_[_]` the other way round -/
theorem opTitledHelpFormatter_format_heading_wrong2 : Refuted (titledHeading_only oW) (titledHeading (turn "_[_]" oW)) :=
  bad (titledHeading_only oW), ((ob 3), (ob 2)), { tape := [{ t := cs "" }, ok (ob 5), ok (ob 3), is (1), ok (ob 3), { t := cs "" }] }

/-- `TitledHelpFormatter.format_heading`: the text '\n\n' in place of '=-' -/
theorem opTitledHelpFormatter_format_heading_wrong3 : Refuted (titledHeading_only oW) (titledHeading (text' "=-" "\n\n" oW)) :=
  bad (titledHeading_only oW), ((ob 3), (ob 2)), { tape := [{ t := cs "" }, ok (ob 5), ok (ob 3), is (1), ok (ob 3), { t := cs "" }] }

/-- `TitledHelpFormatter.format_heading`: without `_[_]` -/
theorem opTitledHelpFormatter_format_heading_wrong4 : Refuted (titledHeading_only oW) (titledHeading (skip "_[_]" oW)) :=
  bad (titledHeading_only oW), ((ob 3), (ob 2)), { tape := [{ t := cs "" }, ok (ob 5), ok (ob 3), is (1), ok (ob 3), { t := cs "" }] }

/-- `TitledHelpFormatter.format_heading`: the arguments of `_ * _` the other way round -/
theorem opTitledHelpFormatter_format_heading_wrong5 : Refuted (titledHeading_only oW) (titledHeading (turn "_ * _" oW)) :=
  bad (titledHeading_only oW), ((ob 3), (ob 2)), { tape := [{ t := cs "" }, ok (ob 5), ok (ob 3), is (1), ok (ob 3), { t := cs "" }] }

/-- `TitledHelpFormatter.format_heading`: the text 'a\na\n' in place of '\n\n' -/
theorem opTitledHelpFormatter_format_heading_wrong6 : Refuted (titledHeading_only oW) (titledHeading (text' "\n\n" "a\na\n" oW)) :=
  bad (titledHeading_only oW), ((ob 3), (ob 2)), { tape := [{ t := cs "" }, ok (ob 5), ok (ob 3), is (1), ok (ob 3), { t := cs "" }] }

/-- `_parse_num`: the opposite of what `_ == _` says -/
theorem op_parse_num_wrong1 : Refuted (parseNum_only oW) (parseNum (deny "_ == _" oW)) :=
  bad (parseNum_only oW), ((ob 2), (ob 3)), { tape := [ok (ob 5), ok (ob 1), yes, ok (ob 3)] }

/-- `_parse_num`: the arguments of `_[:_]` the other way round -/
theorem op_parse_num_wrong2 : Refuted (parseNum_only oW) (parseNum (turn "_[:_]" oW)) :=
  bad (parseNum_only oW), ((ob 4), (ob 3)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `_parse_num`: the text '0b' in place of '0x' -/
theorem op_parse_num_wrong3 : Refuted (parseNum_only oW) (parseNum (text' "0x" "0b" oW)) :=
  bad (parseNum_only oW), ((ob 2), (ob 3)), { tape := [ok (ob 5), ok (ob 1), yes, ok (ob 3)] }

/-- `_parse_num`: what `_.lower()` is asked for in place of what it gives -/
theorem op_parse_num_wrong4 : Refuted (parseNum_only oW) (parseNum (skip1 "_.lower()" oW)) :=
  bad (parseNum_only oW), ((ob 2), (ob 3)), { tape := [ok (ob 5), ok (ob 1), yes, ok (ob 3)] }

/-- `_parse_num`: without `_[:_]` -/
theorem op_parse_num_wrong5 : Refuted (parseNum_only oW) (parseNum (skip "_[:_]" oW)) :=
  bad (parseNum_only oW), ((ob 4), (ob 3)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `_parse_num`: a value that is true is taken for a false one, and the other way round -/
theorem op_parse_num_wrong6 : Refuted (parseNum_only oW) (parseNum (denyAll oW)) :=
  bad (parseNum_only oW), ((ob 0), (ob 4)), { tape := [ok (ob 1), ok (ob 1), no, ok (ob 2), ok (ob 5), yes, ok (ob 5), yes, ok (ob 1)] }

/-- `_parse_int`: the arguments of `_parse_num(_, _)` the other way round -/
theorem op_parse_int_wrong1 : Refuted (parseInt_only oW) (parseInt (turn "_parse_num(_, _)" oW)) :=
  bad (parseInt_only oW), ((ob 0)), { tape := [ok (ob 5)] }

/-- `_parse_int`: without `_parse_num(_, _)` -/
theorem op_parse_int_wrong2 : Refuted (parseInt_only oW) (parseInt (skip "_parse_num(_, _)" oW)) :=
  bad (parseInt_only oW), ((ob 0)), { tape := [ok (ob 5)] }

/-- `_parse_int`: does all of it twice -/
theorem op_parse_int_wrong3 : Refuted (parseInt_only oW) (fun a => again ((parseInt oW) a)) :=
  bad (parseInt_only oW), ((ob 0)), { tape := [ok (ob 5)] }

/-- `_parse_int`: gives None in place of its value -/
theorem op_parse_int_wrong4 : Refuted (parseInt_only oW) (fun a => forget ((parseInt oW) a)) :=
  bad (parseInt_only oW), ((ob 0)), { tape := [ok (ob 5)] }

/-- `check_builtin`: `other` in place of `type` -/
theorem opcheck_builtin_wrong1 : Refuted (checkBuiltin_only oW) (checkBuiltin (swap "type" "other" oW)) :=
  bad (checkBuiltin_only oW), ((ob 4), (ob 1), (ob 3)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `check_builtin`: the arguments of `_(_)` the other way round -/
theorem opcheck_builtin_wrong2 : Refuted (checkBuiltin_only oW) (checkBuiltin (turn "_(_)" oW)) :=
  bad (checkBuiltin_only oW), ((ob 4), (ob 1), (ob 5)), { tape := [ok none_, ok (tupV [(ob 3), (ob 5)]), ok (ob 3)] }

/-- `check_builtin`: what `_builtin_cvt[_]` is asked for in place of what it gives -/
theorem opcheck_builtin_wrong3 : Refuted (checkBuiltin_only oW) (checkBuiltin (skip1 "_builtin_cvt[_]" oW)) :=
  bad (checkBuiltin_only oW), ((ob 3), (ob 5), (ob 2)), { tape := [ok none_, { raise := some (errV "OSError" 1) }] }

/-- `check_builtin`: without `_builtin_cvt[_]` -/
theorem opcheck_builtin_wrong4 : Refuted (checkBuiltin_only oW) (checkBuiltin (skip "_builtin_cvt[_]" oW)) :=
  bad (checkBuiltin_only oW), ((ob 3), (ob 5), (ob 2)), { tape := [ok none_, { raise := some (errV "OSError" 1) }] }

/-- `check_builtin`: every exception of the conversion is an OptionValueError -/
theorem opcheck_builtin_wrong5 : Refuted (checkBuiltin_only oW) (checkBuiltin (grab "ValueError" oW)) :=
  bad (checkBuiltin_only oW), ((ob 1), (ob 5), (ob 4)), { tape := [ok (ob 1), ok (tupV [(ob 5), (ob 3)]), { raise := some (errV "OSError" 2) }] }

/-- `check_builtin`: without `_(_)` -/
theorem opcheck_builtin_wrong6 : Refuted (checkBuiltin_only oW) (checkBuiltin (skip "_(_)" oW)) :=
  bad (checkBuiltin_only oW), ((ob 3), (ob 3), (ob 1)), { tape := [ok none_, ok (tupV [(ob 1), (ob 5)]), ok (ob 5)] }

/-- `check_choice`: the opposite of what `_ in _` says -/
theorem opcheck_choice_wrong1 : Refuted (checkChoice_only oW) (checkChoice (deny "_ in _" oW)) :=
  bad (checkChoice_only oW), ((ob 0), (ob 2), (ob 3)), { tape := [ok (ob 5), yes] }

/-- `check_choice`: `other` in place of `choices` -/
theorem opcheck_choice_wrong2 : Refuted (checkChoice_only oW) (checkChoice (swap "choices" "other" oW)) :=
  bad (checkChoice_only oW), ((ob 0), (ob 2), (ob 3)), { tape := [ok (ob 5), yes] }

/-- `check_choice`: the arguments of `map(_, _)` the other way round -/
theorem opcheck_choice_wrong3 : Refuted (checkChoice_only oW) (checkChoice (turn "map(_, _)" oW)) :=
  bad (checkChoice_only oW), ((ob 2), (ob 3), (ob 1)), { tape := [ok (ob 1), no, ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `check_choice`: the text 'option %s: invalid choice: %r (choose from %s)' in place of ', ' -/
theorem opcheck_choice_wrong4 : Refuted (checkChoice_only oW) (checkChoice (text' ", " "option %s: invalid choice: %r (choose from %s)" oW)) :=
  bad (checkChoice_only oW), ((ob 4), (ob 5), (ob 0)), { tape := [ok (ob 0), no, ok (ob 2), ok (ob 3), ok (ob 2), ok (ob 3), ok (ob 2)] }

/-- `check_choice`: what `gettext(_)` is asked for in place of what it gives -/
theorem opcheck_choice_wrong5 : Refuted (checkChoice_only oW) (checkChoice (skip1 "gettext(_)" oW)) :=
  bad (checkChoice_only oW), ((ob 4), (ob 5), (ob 0)), { tape := [ok (ob 0), no, ok (ob 2), ok (ob 3), ok (ob 2), ok (ob 3), ok (ob 2)] }

/-- `check_choice`: without `map(_, _)` -/
theorem opcheck_choice_wrong6 : Refuted (checkChoice_only oW) (checkChoice (skip "map(_, _)" oW)) :=
  bad (checkChoice_only oW), ((ob 2), (ob 3), (ob 1)), { tape := [ok (ob 1), no, ok (ob 3), { raise := some (errV "OSError" 2) }] }
end PyLean.TextLibs.Op
