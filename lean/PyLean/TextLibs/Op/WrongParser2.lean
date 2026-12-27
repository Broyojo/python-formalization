import PyLean.TextLibs.Op.Tape
import PyLean.TextLibs.Op.ParserSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/optparse.py that it is made of. -/

namespace PyLean.TextLibs.Op
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
/-- `OptionParser._create_option_list`: `other` is set in place of `option_list` -/
theorem opOptionParser__create_option_list_wrong1 : Refuted (parserCreateList_only oW) (parserCreateList (swap "option_list" "other" oW)) :=
  bad (parserCreateList_only oW), ((ob 3)), { tape := [ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `OptionParser._create_option_list`: what `_._create_option_mappings()` is asked for in place of what it gives -/
theorem opOptionParser__create_option_list_wrong2 : Refuted (parserCreateList_only oW) (parserCreateList (skip1 "_._create_option_mappings()" oW)) :=
  bad (parserCreateList_only oW), ((ob 4)), { tape := [ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 4), ok (ob 3)] }

/-- `OptionParser._create_option_list`: `option_list` is not set -/
theorem opOptionParser__create_option_list_wrong3 : Refuted (parserCreateList_only oW) (parserCreateList (skip "option_list" oW)) :=
  bad (parserCreateList_only oW), ((ob 3)), { tape := [ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `OptionParser._create_option_list`: `other` is set in place of `option_groups` -/
theorem opOptionParser__create_option_list_wrong4 : Refuted (parserCreateList_only oW) (parserCreateList (swap "option_groups" "other" oW)) :=
  bad (parserCreateList_only oW), ((ob 4)), { tape := [ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 4), ok (ob 3)] }

/-- `OptionParser._create_option_list`: `option_groups` is not set -/
theorem opOptionParser__create_option_list_wrong5 : Refuted (parserCreateList_only oW) (parserCreateList (skip "option_groups" oW)) :=
  bad (parserCreateList_only oW), ((ob 4)), { tape := [ok (ob 4), ok (ob 3), ok (ob 2), ok (ob 4), ok (ob 3)] }

/-- `OptionParser._create_option_list`: without `[]` -/
theorem opOptionParser__create_option_list_wrong6 : Refuted (parserCreateList_only oW) (parserCreateList (skip "[]" oW)) :=
  bad (parserCreateList_only oW), ((ob 2)), { tape := [{ raise := some (errV "ValueError" 2) }] }

/-- `OptionParser._add_help_option`: the text '-h' in place of 'show this help message and exit' -/
theorem opOptionParser__add_help_option_wrong1 : Refuted (addHelp_only oW) (addHelp (text' "show this help message and exit" "-h" oW)) :=
  bad (addHelp_only oW), ((ob 4)), { tape := [ok (ob 0), ok (ob 1)] }

/-- `OptionParser._add_help_option`: what `gettext(_)` is asked for in place of what it gives -/
theorem opOptionParser__add_help_option_wrong2 : Refuted (addHelp_only oW) (addHelp (skip1 "gettext(_)" oW)) :=
  bad (addHelp_only oW), ((ob 4)), { tape := [ok (ob 0), ok (ob 1)] }

/-- `OptionParser._add_help_option`: without `gettext(_)` -/
theorem opOptionParser__add_help_option_wrong3 : Refuted (addHelp_only oW) (addHelp (skip "gettext(_)" oW)) :=
  bad (addHelp_only oW), ((ob 4)), { tape := [ok (ob 0), ok (ob 1)] }

/-- `OptionParser._add_help_option`: the text '--help' in place of '-h' -/
theorem opOptionParser__add_help_option_wrong4 : Refuted (addHelp_only oW) (addHelp (text' "-h" "--help" oW)) :=
  bad (addHelp_only oW), ((ob 4)), { tape := [ok (ob 0), ok (ob 1)] }

/-- `OptionParser._add_help_option`: without `_.add_option(_, _, action=_, help=_)` -/
theorem opOptionParser__add_help_option_wrong5 : Refuted (addHelp_only oW) (addHelp (skip "_.add_option(_, _, action=_, help=_)" oW)) :=
  bad (addHelp_only oW), ((ob 4)), { tape := [ok (ob 0), ok (ob 1)] }

/-- `OptionParser._add_help_option`: the text 'help' in place of '--help' -/
theorem opOptionParser__add_help_option_wrong6 : Refuted (addHelp_only oW) (addHelp (text' "--help" "help" oW)) :=
  bad (addHelp_only oW), ((ob 4)), { tape := [ok (ob 0), ok (ob 1)] }

/-- `OptionParser._add_version_option`: the text '--version' in place of "show program's version number and exit" -/
theorem opOptionParser__add_version_option_wrong1 : Refuted (addVersion_only oW) (addVersion (text' "show program's version number and exit" "--version" oW)) :=
  bad (addVersion_only oW), ((ob 5)), { tape := [ok (ob 3), ok (ob 4)] }

/-- `OptionParser._add_version_option`: what `gettext(_)` is asked for in place of what it gives -/
theorem opOptionParser__add_version_option_wrong2 : Refuted (addVersion_only oW) (addVersion (skip1 "gettext(_)" oW)) :=
  bad (addVersion_only oW), ((ob 5)), { tape := [ok (ob 3), ok (ob 4)] }

/-- `OptionParser._add_version_option`: without `gettext(_)` -/
theorem opOptionParser__add_version_option_wrong3 : Refuted (addVersion_only oW) (addVersion (skip "gettext(_)" oW)) :=
  bad (addVersion_only oW), ((ob 5)), { tape := [ok (ob 3), ok (ob 4)] }

/-- `OptionParser._add_version_option`: the text 'version' in place of '--version' -/
theorem opOptionParser__add_version_option_wrong4 : Refuted (addVersion_only oW) (addVersion (text' "--version" "version" oW)) :=
  bad (addVersion_only oW), ((ob 5)), { tape := [ok (ob 3), ok (ob 4)] }

/-- `OptionParser._add_version_option`: without `_.add_option(_, action=_, help=_)` -/
theorem opOptionParser__add_version_option_wrong5 : Refuted (addVersion_only oW) (addVersion (skip "_.add_option(_, action=_, help=_)" oW)) :=
  bad (addVersion_only oW), ((ob 5)), { tape := [ok (ob 3), ok (ob 4)] }

/-- `OptionParser._add_version_option`: the text "show program's version number and exit" in place of 'version' -/
theorem opOptionParser__add_version_option_wrong6 : Refuted (addVersion_only oW) (addVersion (text' "version" "show program's version number and exit" oW)) :=
  bad (addVersion_only oW), ((ob 5)), { tape := [ok (ob 3), ok (ob 4)] }

/-- `OptionParser._populate_option_list`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser__populate_option_list_wrong1 : Refuted (populate_only oW) (populate (denyAll oW)) :=
  bad (populate_only oW), ((ob 3), none_, (some (.at 1 [0]))), { tape := [ok (ob 0), no, ok (ob 2), no] }

/-- `OptionParser._populate_option_list`: `version` in place of `standard_option_list` -/
theorem opOptionParser__populate_option_list_wrong2 : Refuted (populate_only oW) (populate (swap "standard_option_list" "version" oW)) :=
  bad (populate_only oW), ((ob 4), none_, (some (.at 1 [0]))), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionParser._populate_option_list`: the arguments of `_.add_options(_)` the other way round -/
theorem opOptionParser__populate_option_list_wrong3 : Refuted (populate_only oW) (populate (turn "_.add_options(_)" oW)) :=
  bad (populate_only oW), ((ob 4), (ob 2), (some (.at 1 [0]))), { tape := [ok (ob 0), no, yes, ok (ob 0), ok (ob 5), no] }

/-- `OptionParser._populate_option_list`: what `_._add_version_option()` is asked for in place of what it gives -/
theorem opOptionParser__populate_option_list_wrong4 : Refuted (populate_only oW) (populate (skip1 "_._add_version_option()" oW)) :=
  bad (populate_only oW), ((ob 4), none_, (some (.at 1 [0]))), { tape := [ok (ob 4), no, ok (ob 3), yes, ok (ob 4)] }

/-- `OptionParser._populate_option_list`: without `_.add_options(_)` -/
theorem opOptionParser__populate_option_list_wrong5 : Refuted (populate_only oW) (populate (skip "_.add_options(_)" oW)) :=
  bad (populate_only oW), ((ob 4), (ob 2), (some (.at 1 [0]))), { tape := [ok (ob 0), no, yes, ok (ob 0), ok (ob 5), no] }

/-- `OptionParser._populate_option_list`: `standard_option_list` in place of `version` -/
theorem opOptionParser__populate_option_list_wrong6 : Refuted (populate_only oW) (populate (swap "version" "standard_option_list" oW)) :=
  bad (populate_only oW), ((ob 3), none_, (some (.at 1 [0]))), { tape := [ok (ob 0), no, ok (ob 2), no] }

/-- `OptionParser._init_parsing_state`: `other` is set in place of `rargs` -/
theorem opOptionParser__init_parsing_state_wrong1 : Refuted (initParsing_only oW) (initParsing (swap "rargs" "other" oW)) :=
  bad (initParsing_only oW), ((ob 3)), { tape := [ok (ob 3), ok (ob 5), ok (ob 4)] }

/-- `OptionParser._init_parsing_state`: `rargs` is not set -/
theorem opOptionParser__init_parsing_state_wrong2 : Refuted (initParsing_only oW) (initParsing (skip "rargs" oW)) :=
  bad (initParsing_only oW), ((ob 3)), { tape := [ok (ob 3), ok (ob 5), ok (ob 4)] }

/-- `OptionParser._init_parsing_state`: `other` is set in place of `largs` -/
theorem opOptionParser__init_parsing_state_wrong3 : Refuted (initParsing_only oW) (initParsing (swap "largs" "other" oW)) :=
  bad (initParsing_only oW), ((ob 3)), { tape := [ok (ob 3), ok (ob 5), ok (ob 4)] }

/-- `OptionParser._init_parsing_state`: `largs` is not set -/
theorem opOptionParser__init_parsing_state_wrong4 : Refuted (initParsing_only oW) (initParsing (skip "largs" oW)) :=
  bad (initParsing_only oW), ((ob 3)), { tape := [ok (ob 3), ok (ob 5), ok (ob 4)] }

/-- `OptionParser._init_parsing_state`: `other` is set in place of `values` -/
theorem opOptionParser__init_parsing_state_wrong5 : Refuted (initParsing_only oW) (initParsing (swap "values" "other" oW)) :=
  bad (initParsing_only oW), ((ob 3)), { tape := [ok (ob 3), ok (ob 5), ok (ob 4)] }

/-- `OptionParser._init_parsing_state`: `values` is not set -/
theorem opOptionParser__init_parsing_state_wrong6 : Refuted (initParsing_only oW) (initParsing (skip "values" oW)) :=
  bad (initParsing_only oW), ((ob 3)), { tape := [ok (ob 3), ok (ob 5), ok (ob 4)] }

/-- `OptionParser.set_usage`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_set_usage_wrong1 : Refuted (setUsage_only oW) (setUsage (denyAll oW)) :=
  bad (setUsage_only oW), ((ob 4), (ob 1)), { tape := [ok (ob 3), ok (ob 4), no, ok (ob 2)] }

/-- `OptionParser.set_usage`: `other` is set in place of `usage` -/
theorem opOptionParser_set_usage_wrong2 : Refuted (setUsage_only oW) (setUsage (swap "usage" "other" oW)) :=
  bad (setUsage_only oW), ((ob 3), (gl "SUPPRESS_USAGE")), { tape := [ok (ob 3)] }

/-- `OptionParser.set_usage`: the arguments of `_.startswith(_)` the other way round -/
theorem opOptionParser_set_usage_wrong3 : Refuted (setUsage_only oW) (setUsage (turn "_.startswith(_)" oW)) :=
  bad (setUsage_only oW), ((ob 4), (ob 1)), { tape := [ok (ob 3), ok (ob 4), no, ok (ob 2)] }

/-- `OptionParser.set_usage`: the text '%prog [options]' in place of 'usage: ' -/
theorem opOptionParser_set_usage_wrong4 : Refuted (setUsage_only oW) (setUsage (text' "usage: " "%prog [options]" oW)) :=
  bad (setUsage_only oW), ((ob 4), (ob 1)), { tape := [ok (ob 3), ok (ob 4), no, ok (ob 2)] }

/-- `OptionParser.set_usage`: what `_.lower()` is asked for in place of what it gives -/
theorem opOptionParser_set_usage_wrong5 : Refuted (setUsage_only oW) (setUsage (skip1 "_.lower()" oW)) :=
  bad (setUsage_only oW), ((ob 5), (ob 2)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.set_usage`: `usage` is not set -/
theorem opOptionParser_set_usage_wrong6 : Refuted (setUsage_only oW) (setUsage (skip "usage" oW)) :=
  bad (setUsage_only oW), ((ob 3), (gl "SUPPRESS_USAGE")), { tape := [ok (ob 3)] }

/-- `OptionParser.enable_interspersed_args`: `other` is set in place of `allow_interspersed_args` -/
theorem opOptionParser_enable_interspersed_args_wrong1 : Refuted (setInterspersed_only oW true) (setInterspersed (swap "allow_interspersed_args" "other" oW) true) :=
  bad (setInterspersed_only oW true), ((ob 2)), { tape := [ok (ob 1)] }

/-- `OptionParser.enable_interspersed_args`: `allow_interspersed_args` is not set -/
theorem opOptionParser_enable_interspersed_args_wrong2 : Refuted (setInterspersed_only oW true) (setInterspersed (skip "allow_interspersed_args" oW) true) :=
  bad (setInterspersed_only oW true), ((ob 2)), { tape := [ok (ob 1)] }

/-- `OptionParser.enable_interspersed_args`: does all of it twice -/
theorem opOptionParser_enable_interspersed_args_wrong3 : Refuted (setInterspersed_only oW true) (fun a => again ((setInterspersed oW true) a)) :=
  bad (setInterspersed_only oW true), ((ob 2)), { tape := [ok (ob 1)] }

/-- `OptionParser.enable_interspersed_args`: gives None where it has to raise -/
theorem opOptionParser_enable_interspersed_args_wrong4 : Refuted (setInterspersed_only oW true) (fun a => mute () ((setInterspersed oW true) a)) :=
  bad (setInterspersed_only oW true), ((ob 4)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionParser.disable_interspersed_args`: `other` is set in place of `allow_interspersed_args` -/
theorem opOptionParser_disable_interspersed_args_wrong1 : Refuted (setInterspersed_only oW false) (setInterspersed (swap "allow_interspersed_args" "other" oW) false) :=
  bad (setInterspersed_only oW false), ((ob 5)), { tape := [ok (ob 5)] }

/-- `OptionParser.disable_interspersed_args`: `allow_interspersed_args` is not set -/
theorem opOptionParser_disable_interspersed_args_wrong2 : Refuted (setInterspersed_only oW false) (setInterspersed (skip "allow_interspersed_args" oW) false) :=
  bad (setInterspersed_only oW false), ((ob 5)), { tape := [ok (ob 5)] }

/-- `OptionParser.disable_interspersed_args`: does all of it twice -/
theorem opOptionParser_disable_interspersed_args_wrong3 : Refuted (setInterspersed_only oW false) (fun a => again ((setInterspersed oW false) a)) :=
  bad (setInterspersed_only oW false), ((ob 5)), { tape := [ok (ob 5)] }

/-- `OptionParser.disable_interspersed_args`: gives None where it has to raise -/
theorem opOptionParser_disable_interspersed_args_wrong4 : Refuted (setInterspersed_only oW false) (fun a => mute () ((setInterspersed oW false) a)) :=
  bad (setInterspersed_only oW false), ((ob 4)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.set_process_default_values`: `other` is set in place of `process_default_values` -/
theorem opOptionParser_set_process_default_values_wrong1 : Refuted (setProcessDefaults_only oW) (setProcessDefaults (swap "process_default_values" "other" oW)) :=
  bad (setProcessDefaults_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 3)] }

/-- `OptionParser.set_process_default_values`: `process_default_values` is not set -/
theorem opOptionParser_set_process_default_values_wrong2 : Refuted (setProcessDefaults_only oW) (setProcessDefaults (skip "process_default_values" oW)) :=
  bad (setProcessDefaults_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 3)] }

/-- `OptionParser.set_process_default_values`: does all of it twice -/
theorem opOptionParser_set_process_default_values_wrong3 : Refuted (setProcessDefaults_only oW) (fun a => again ((setProcessDefaults oW) a)) :=
  bad (setProcessDefaults_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 3)] }

/-- `OptionParser.set_process_default_values`: gives None where it has to raise -/
theorem opOptionParser_set_process_default_values_wrong4 : Refuted (setProcessDefaults_only oW) (fun a => mute () ((setProcessDefaults oW) a)) :=
  bad (setProcessDefaults_only oW), ((ob 4), (ob 3)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.set_default`: `other` in place of `defaults` -/
theorem opOptionParser_set_default_wrong1 : Refuted (setDefault_only oW) (setDefault (swap "defaults" "other" oW)) :=
  bad (setDefault_only oW), ((ob 1), (ob 1), (ob 1)), { tape := [ok (ob 4), ok (ob 2)] }

/-- `OptionParser.set_default`: without `_[_] = _` -/
theorem opOptionParser_set_default_wrong2 : Refuted (setDefault_only oW) (setDefault (skip "_[_] = _" oW)) :=
  bad (setDefault_only oW), ((ob 1), (ob 1), (ob 1)), { tape := [ok (ob 4), ok (ob 2)] }

/-- `OptionParser.set_default`: does all of it twice -/
theorem opOptionParser_set_default_wrong3 : Refuted (setDefault_only oW) (fun a => again ((setDefault oW) a)) :=
  bad (setDefault_only oW), ((ob 1), (ob 1), (ob 1)), { tape := [ok (ob 4), ok (ob 2)] }

/-- `OptionParser.set_default`: gives None where it has to raise -/
theorem opOptionParser_set_default_wrong4 : Refuted (setDefault_only oW) (fun a => mute () ((setDefault oW) a)) :=
  bad (setDefault_only oW), ((ob 3), (ob 3), (ob 4)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionParser.set_defaults`: `other` in place of `defaults` -/
theorem opOptionParser_set_defaults_wrong1 : Refuted (setDefaults_only oW) (setDefaults (swap "defaults" "other" oW)) :=
  bad (setDefaults_only oW), ((ob 2), (ob 4)), { tape := [ok (ob 2), ok (ob 1)] }

/-- `OptionParser.set_defaults`: the arguments of `_.update(_)` the other way round -/
theorem opOptionParser_set_defaults_wrong2 : Refuted (setDefaults_only oW) (setDefaults (turn "_.update(_)" oW)) :=
  bad (setDefaults_only oW), ((ob 2), (ob 4)), { tape := [ok (ob 2), ok (ob 1)] }

/-- `OptionParser.set_defaults`: without `_.update(_)` -/
theorem opOptionParser_set_defaults_wrong3 : Refuted (setDefaults_only oW) (setDefaults (skip "_.update(_)" oW)) :=
  bad (setDefaults_only oW), ((ob 2), (ob 4)), { tape := [ok (ob 2), ok (ob 1)] }

/-- `OptionParser.set_defaults`: does all of it twice -/
theorem opOptionParser_set_defaults_wrong4 : Refuted (setDefaults_only oW) (fun a => again ((setDefaults oW) a)) :=
  bad (setDefaults_only oW), ((ob 2), (ob 4)), { tape := [ok (ob 2), ok (ob 1)] }

/-- `OptionParser._get_all_options`: `option_groups` in place of `option_list` -/
theorem opOptionParser__get_all_options_wrong1 : Refuted (allOptions_only oW 200) (allOptions (swap "option_list" "option_groups" oW) 200) :=
  bad (allOptions_only oW 200), ((ob 1)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionParser._get_all_options`: the arguments of `_.extend(_)` the other way round -/
theorem opOptionParser__get_all_options_wrong2 : Refuted (allOptions_only oW 200) (allOptions (turn "_.extend(_)" oW) 200) :=
  bad (allOptions_only oW 200), ((ob 2)), { tape := [ok (ob 0), ok (ob 1), ok (ob 5), ok (ob 4), { stop := false, o := (ob 0) }, ok (ob 4), ok (ob 1), { stop := true }] }

/-- `OptionParser._get_all_options`: what `_[:]` is asked for in place of what it gives -/
theorem opOptionParser__get_all_options_wrong3 : Refuted (allOptions_only oW 200) (allOptions (skip1 "_[:]" oW) 200) :=
  bad (allOptions_only oW 200), ((ob 0)), { tape := [ok (ob 4), { raise := some (errV "OSError" 2) }] }

/-- `OptionParser._get_all_options`: without `_[:]` -/
theorem opOptionParser__get_all_options_wrong4 : Refuted (allOptions_only oW 200) (allOptions (skip "_[:]" oW) 200) :=
  bad (allOptions_only oW 200), ((ob 0)), { tape := [ok (ob 4), { raise := some (errV "OSError" 2) }] }

/-- `OptionParser._get_all_options`: `option_list` in place of `option_groups` -/
theorem opOptionParser__get_all_options_wrong5 : Refuted (allOptions_only oW 200) (allOptions (swap "option_groups" "option_list" oW) 200) :=
  bad (allOptions_only oW 200), ((ob 1)), { tape := [ok (ob 2), ok (ob 5), ok (ob 4), ok (ob 1), { stop := true }] }

/-- `OptionParser._get_all_options`: without `_.extend(_)` -/
theorem opOptionParser__get_all_options_wrong6 : Refuted (allOptions_only oW 200) (allOptions (skip "_.extend(_)" oW) 200) :=
  bad (allOptions_only oW 200), ((ob 2)), { tape := [ok (ob 0), ok (ob 1), ok (ob 5), ok (ob 4), { stop := false, o := (ob 0) }, ok (ob 4), ok (ob 1), { stop := true }] }

/-- `OptionParser.get_default_values`: the opposite of what `isinstance(_, str)` says -/
theorem opOptionParser_get_default_values_wrong1 : Refuted (defaultValues_only oW 200) (defaultValues (deny "isinstance(_, str)" oW) 200) :=
  bad (defaultValues_only oW 200), ((ob 4)), { tape := [ok (ob 2), yes, ok (ob 0), ok (ob 1), ok (ob 5), ok (ob 2), { stop := false, o := (ob 2) }, ok none_, ok none_, no, { stop := true }, ok (ob 2)] }

/-- `OptionParser.get_default_values`: `defaults` in place of `process_default_values` -/
theorem opOptionParser_get_default_values_wrong2 : Refuted (defaultValues_only oW 200) (defaultValues (swap "process_default_values" "defaults" oW) 200) :=
  bad (defaultValues_only oW 200), ((ob 1)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionParser.get_default_values`: the arguments of `_.get(_)` the other way round -/
theorem opOptionParser_get_default_values_wrong3 : Refuted (defaultValues_only oW 200) (defaultValues (turn "_.get(_)" oW) 200) :=
  bad (defaultValues_only oW 200), ((ob 4)), { tape := [ok (ob 2), yes, ok (ob 0), ok (ob 1), ok (ob 5), ok (ob 2), { stop := false, o := (ob 2) }, ok none_, ok none_, no, { stop := true }, ok (ob 2)] }

/-- `OptionParser.get_default_values`: what `Values(_)` is asked for in place of what it gives -/
theorem opOptionParser_get_default_values_wrong4 : Refuted (defaultValues_only oW 200) (defaultValues (skip1 "Values(_)" oW) 200) :=
  bad (defaultValues_only oW 200), ((ob 4)), { tape := [ok (ob 4), no, ok (ob 5), ok (ob 3)] }

/-- `OptionParser.get_default_values`: without `Values(_)` -/
theorem opOptionParser_get_default_values_wrong5 : Refuted (defaultValues_only oW 200) (defaultValues (skip "Values(_)" oW) 200) :=
  bad (defaultValues_only oW 200), ((ob 4)), { tape := [ok (ob 4), no, ok (ob 5), ok (ob 3)] }

/-- `OptionParser.get_default_values`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_get_default_values_wrong6 : Refuted (defaultValues_only oW 200) (defaultValues (denyAll oW) 200) :=
  bad (defaultValues_only oW 200), ((ob 4)), { tape := [ok (ob 4), no, ok (ob 5), ok (ob 3)] }

/-- `OptionParser.add_option_group`: the opposite of what `isinstance(_, str)` says -/
theorem opOptionParser_add_option_group_wrong1 : Refuted (addGroup_only oW) (addGroup (deny "isinstance(_, str)" oW)) :=
  bad (addGroup_only oW), ((ob 3), [(ob 1)], [((tx "help"), (ob 4))]), { tape := [no] }

/-- `OptionParser.add_option_group`: `parser` in place of `option_groups` -/
theorem opOptionParser_add_option_group_wrong2 : Refuted (addGroup_only oW) (addGroup (swap "option_groups" "parser" oW)) :=
  bad (addGroup_only oW), ((ob 0), [(ob 3), (ob 5)], []), { tape := [yes, ok (ob 2), ok (ob 1), ok (ob 3)] }

/-- `OptionParser.add_option_group`: the arguments of `_.append(_)` the other way round -/
theorem opOptionParser_add_option_group_wrong3 : Refuted (addGroup_only oW) (addGroup (turn "_.append(_)" oW)) :=
  bad (addGroup_only oW), ((ob 0), [(ob 3), (ob 5)], []), { tape := [yes, ok (ob 2), ok (ob 1), ok (ob 3)] }

/-- `OptionParser.add_option_group`: the text 'tuple index out of range' in place of 'invalid arguments' -/
theorem opOptionParser_add_option_group_wrong4 : Refuted (addGroup_only oW) (addGroup (text' "invalid arguments" "tuple index out of range" oW)) :=
  bad (addGroup_only oW), ((ob 3), [(ob 1)], [((tx "help"), (ob 4))]), { tape := [no] }

/-- `OptionParser.add_option_group`: without `_.append(_)` -/
theorem opOptionParser_add_option_group_wrong5 : Refuted (addGroup_only oW) (addGroup (skip "_.append(_)" oW)) :=
  bad (addGroup_only oW), ((ob 0), [(ob 3), (ob 5)], []), { tape := [yes, ok (ob 2), ok (ob 1), ok (ob 3)] }

/-- `OptionParser.add_option_group`: the opposite of what `isinstance(_, OptionGroup)` says -/
theorem opOptionParser_add_option_group_wrong6 : Refuted (addGroup_only oW) (addGroup (deny "isinstance(_, OptionGroup)" oW)) :=
  bad (addGroup_only oW), ((ob 2), [(ob 4)], []), { tape := [no, yes, ok (ob 0)] }

/-- `OptionParser.get_option_group`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_get_option_group_wrong1 : Refuted (getGroup_only oW) (getGroup (denyAll oW)) :=
  bad (getGroup_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok (ob 1), yes, no] }

/-- `OptionParser.get_option_group`: `_long_opt` in place of `_short_opt` -/
theorem opOptionParser_get_option_group_wrong2 : Refuted (getGroup_only oW) (getGroup (swap "_short_opt" "_long_opt" oW)) :=
  bad (getGroup_only oW), ((ob 3), (ob 2)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionParser.get_option_group`: the arguments of `_.get(_)` the other way round -/
theorem opOptionParser_get_option_group_wrong3 : Refuted (getGroup_only oW) (getGroup (turn "_.get(_)" oW)) :=
  bad (getGroup_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok (ob 1), yes, no] }

/-- `OptionParser.get_option_group`: None is not known as None -/
theorem opOptionParser_get_option_group_wrong4 : Refuted (getGroup_only oW) (getGroup (noNone oW)) :=
  bad (getGroup_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok (ob 1), yes, no] }

/-- `OptionParser.get_option_group`: without `_.get(_)` -/
theorem opOptionParser_get_option_group_wrong5 : Refuted (getGroup_only oW) (getGroup (skip "_.get(_)" oW)) :=
  bad (getGroup_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok (ob 1), yes, no] }

/-- `OptionParser.get_option_group`: `container` in place of `_long_opt` -/
theorem opOptionParser_get_option_group_wrong6 : Refuted (getGroup_only oW) (getGroup (swap "_long_opt" "container" oW)) :=
  bad (getGroup_only oW), ((ob 3), (ob 0)), { tape := [ok (ob 2), ok none_, ok (ob 1), ok none_] }

/-- `OptionParser._get_args`: 2 in place of 1 -/
theorem opOptionParser__get_args_wrong1 : Refuted (getArgs_only oW) (getArgs (int' (1) (2) oW)) :=
  bad (getArgs_only oW), ((ob 5), none_), { tape := [ok (ob 4)] }

/-- `OptionParser._get_args`: None is not known as None -/
theorem opOptionParser__get_args_wrong2 : Refuted (getArgs_only oW) (getArgs (noNone oW)) :=
  bad (getArgs_only oW), ((ob 5), none_), { tape := [ok (ob 4)] }

/-- `OptionParser._get_args`: what `_[:]` is asked for in place of what it gives -/
theorem opOptionParser__get_args_wrong3 : Refuted (getArgs_only oW) (getArgs (skip1 "_[:]" oW)) :=
  bad (getArgs_only oW), ((ob 1), (ob 4)), { tape := [ok (ob 5)] }

/-- `OptionParser._get_args`: without `_[:]` -/
theorem opOptionParser__get_args_wrong4 : Refuted (getArgs_only oW) (getArgs (skip "_[:]" oW)) :=
  bad (getArgs_only oW), ((ob 1), (ob 4)), { tape := [ok (ob 5)] }

/-- `OptionParser._get_args`: what `sys.argv[_:]` is asked for in place of what it gives -/
theorem opOptionParser__get_args_wrong5 : Refuted (getArgs_only oW) (getArgs (skip1 "sys.argv[_:]" oW)) :=
  bad (getArgs_only oW), ((ob 5), none_), { tape := [ok (ob 4)] }

/-- `OptionParser._get_args`: without `sys.argv[_:]` -/
theorem opOptionParser__get_args_wrong6 : Refuted (getArgs_only oW) (getArgs (skip "sys.argv[_:]" oW)) :=
  bad (getArgs_only oW), ((ob 5), none_), { tape := [ok (ob 4)] }

/-- `OptionParser.parse_args`: `other` is set in place of `rargs` -/
theorem opOptionParser_parse_args_wrong1 : Refuted (parseArgs_only oW) (parseArgs (swap "rargs" "other" oW)) :=
  bad (parseArgs_only oW), ((ob 2), none, none), { tape := [ok (ob 0), ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `OptionParser.parse_args`: the arguments of `_._get_args(_)` the other way round -/
theorem opOptionParser_parse_args_wrong2 : Refuted (parseArgs_only oW) (parseArgs (turn "_._get_args(_)" oW)) :=
  bad (parseArgs_only oW), ((ob 3), (some (ob 0)), (some (ob 4))), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionParser.parse_args`: None is not known as None -/
theorem opOptionParser_parse_args_wrong3 : Refuted (parseArgs_only oW) (parseArgs (noNone oW)) :=
  bad (parseArgs_only oW), ((ob 1), none, (some (ob 0))), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionParser.parse_args`: what `_.get_default_values()` is asked for in place of what it gives -/
theorem opOptionParser_parse_args_wrong4 : Refuted (parseArgs_only oW) (parseArgs (skip1 "_.get_default_values()" oW)) :=
  bad (parseArgs_only oW), ((ob 2), none, none), { tape := [ok (ob 0), ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `OptionParser.parse_args`: `rargs` is not set -/
theorem opOptionParser_parse_args_wrong5 : Refuted (parseArgs_only oW) (parseArgs (skip "rargs" oW)) :=
  bad (parseArgs_only oW), ((ob 2), none, none), { tape := [ok (ob 0), ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `OptionParser.parse_args`: `other` is set in place of `largs` -/
theorem opOptionParser_parse_args_wrong6 : Refuted (parseArgs_only oW) (parseArgs (swap "largs" "other" oW)) :=
  bad (parseArgs_only oW), ((ob 3), none, (some (ob 2))), { tape := [ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 0), ok (ob 3), ok (ob 2)] }

/-- `OptionParser.check_values`: gives None in place of its value -/
theorem opOptionParser_check_values_wrong1 : Refuted (checkValues_only oW) (fun a => forget ((checkValues oW) a)) :=
  bad (checkValues_only oW), ((ob 0), (ob 1), (ob 1)), { tape := [] }

/-- `OptionParser._process_args`: the opposite of what `_ == _` says -/
theorem opOptionParser__process_args_wrong1 : Refuted (processArgs_only oW 200) (processArgs (deny "_ == _" oW) 200) :=
  bad (processArgs_only oW 200), ((ob 2), (ob 1), (ob 3), (ob 0)), { tape := [yes, ok (ob 2), yes, ok (ob 4)] }

/-- `OptionParser._process_args`: `other` in place of `allow_interspersed_args` -/
theorem opOptionParser__process_args_wrong2 : Refuted (processArgs_only oW 200) (processArgs (swap "allow_interspersed_args" "other" oW) 200) :=
  bad (processArgs_only oW 200), ((ob 3), (ob 4), (ob 1), (ob 3)), { tape := [yes, ok (ob 4), no, ok (ob 0), no, ok (ob 5), no, ok (ob 2), no] }

/-- `OptionParser._process_args`: the arguments of `_[_]` the other way round -/
theorem opOptionParser__process_args_wrong3 : Refuted (processArgs_only oW 200) (processArgs (turn "_[_]" oW) 200) :=
  bad (processArgs_only oW 200), ((ob 2), (ob 1), (ob 3), (ob 0)), { tape := [yes, ok (ob 2), yes, ok (ob 4)] }

/-- `OptionParser._process_args`: the text '-' in place of '--' -/
theorem opOptionParser__process_args_wrong4 : Refuted (processArgs_only oW 200) (processArgs (text' "--" "-" oW) 200) :=
  bad (processArgs_only oW 200), ((ob 2), (ob 1), (ob 3), (ob 0)), { tape := [yes, ok (ob 2), yes, ok (ob 4)] }

/-- `OptionParser._process_args`: without `_[_]` -/
theorem opOptionParser__process_args_wrong5 : Refuted (processArgs_only oW 200) (processArgs (skip "_[_]" oW) 200) :=
  bad (processArgs_only oW 200), ((ob 2), (ob 1), (ob 3), (ob 0)), { tape := [yes, ok (ob 2), yes, ok (ob 4)] }

/-- `OptionParser._process_args`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser__process_args_wrong6 : Refuted (processArgs_only oW 200) (processArgs (denyAll oW) 200) :=
  bad (processArgs_only oW 200), ((ob 1), (ob 5), (ob 1), (ob 1)), { tape := [no] }

/-- `OptionParser._match_long_opt`: `other` in place of `_long_opt` -/
theorem opOptionParser__match_long_opt_wrong1 : Refuted (matchLong_only oW) (matchLong (swap "_long_opt" "other" oW)) :=
  bad (matchLong_only oW), ((ob 4), (ob 2)), { tape := [ok (ob 5), ok (ob 0)] }

/-- `OptionParser._match_long_opt`: the arguments of `_match_abbrev(_, _)` the other way round -/
theorem opOptionParser__match_long_opt_wrong2 : Refuted (matchLong_only oW) (matchLong (turn "_match_abbrev(_, _)" oW)) :=
  bad (matchLong_only oW), ((ob 4), (ob 2)), { tape := [ok (ob 5), ok (ob 0)] }

/-- `OptionParser._match_long_opt`: without `_match_abbrev(_, _)` -/
theorem opOptionParser__match_long_opt_wrong3 : Refuted (matchLong_only oW) (matchLong (skip "_match_abbrev(_, _)" oW)) :=
  bad (matchLong_only oW), ((ob 4), (ob 2)), { tape := [ok (ob 5), ok (ob 0)] }

/-- `OptionParser._match_long_opt`: does all of it twice -/
theorem opOptionParser__match_long_opt_wrong4 : Refuted (matchLong_only oW) (fun a => again ((matchLong oW) a)) :=
  bad (matchLong_only oW), ((ob 4), (ob 2)), { tape := [ok (ob 5), ok (ob 0)] }

/-- `OptionParser._process_long_opt`: the opposite of what `_ in _` says -/
theorem opOptionParser__process_long_opt_wrong1 : Refuted (processLong_only oW) (processLong (deny "_ in _" oW)) :=
  bad (processLong_only oW), ((ob 4), (ob 0), (ob 3)), { tape := [ok (ob 1), no, { raise := some (errV "OSError" 2) }] }

/-- `OptionParser._process_long_opt`: `nargs` in place of `_long_opt` -/
theorem opOptionParser__process_long_opt_wrong2 : Refuted (processLong_only oW) (processLong (swap "_long_opt" "nargs" oW)) :=
  bad (processLong_only oW), ((ob 2), (ob 3), (ob 3)), { tape := [ok (ob 5), no, ok (ob 4), ok (ob 0), ok (ob 1), ok (ob 1), no, ok (ob 5)] }

/-- `OptionParser._process_long_opt`: the arguments of `_.pop(_)` the other way round -/
theorem opOptionParser__process_long_opt_wrong3 : Refuted (processLong_only oW) (processLong (turn "_.pop(_)" oW)) :=
  bad (processLong_only oW), ((ob 4), (ob 4), (ob 5)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionParser._process_long_opt`: the text '%(option)s option requires %(number)d argument' in place of '=' -/
theorem opOptionParser__process_long_opt_wrong4 : Refuted (processLong_only oW) (processLong (text' "=" "%(option)s option requires %(number)d argument" oW)) :=
  bad (processLong_only oW), ((ob 4), (ob 0), (ob 3)), { tape := [ok (ob 1), no, { raise := some (errV "OSError" 2) }] }

/-- `OptionParser._process_long_opt`: what `_.takes_value()` is asked for in place of what it gives -/
theorem opOptionParser__process_long_opt_wrong5 : Refuted (processLong_only oW) (processLong (skip1 "_.takes_value()" oW)) :=
  bad (processLong_only oW), ((ob 2), (ob 3), (ob 3)), { tape := [ok (ob 5), no, ok (ob 4), ok (ob 0), ok (ob 1), ok (ob 1), no, ok (ob 5)] }

/-- `OptionParser._process_long_opt`: without `_.pop(_)` -/
theorem opOptionParser__process_long_opt_wrong6 : Refuted (processLong_only oW) (processLong (skip "_.pop(_)" oW)) :=
  bad (processLong_only oW), ((ob 4), (ob 4), (ob 5)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionParser._process_short_opts`: the opposite of what `_ < _` says -/
theorem opOptionParser__process_short_opts_wrong1 : Refuted (processShort_only oW 200) (processShort (deny "_ < _" oW) 200) :=
  bad (processShort_only oW 200), ((ob 1), (ob 1), (ob 2)), { tape := [ok (ob 0), ok (ob 2), ok (ob 4), { stop := false, o := (ob 1) }, ok (ob 3), ok (ob 4), ok (ob 1), yes, ok (ob 1), yes, is (0), ok (.int (1)), is (5), ok (ob 1), ok (ob 5), { stop := true }] }

/-- `OptionParser._process_short_opts`: `nargs` in place of `_short_opt` -/
theorem opOptionParser__process_short_opts_wrong2 : Refuted (processShort_only oW 200) (processShort (swap "_short_opt" "nargs" oW) 200) :=
  bad (processShort_only oW 200), ((ob 3), (ob 1), (ob 4)), { tape := [ok (ob 4), ok (ob 4), ok (ob 4), { stop := false, o := (ob 2) }, ok (ob 4), ok (ob 3), ok none_] }

/-- `OptionParser._process_short_opts`: the arguments of `_.pop(_)` the other way round -/
theorem opOptionParser__process_short_opts_wrong3 : Refuted (processShort_only oW 200) (processShort (turn "_.pop(_)" oW) 200) :=
  bad (processShort_only oW 200), ((ob 3), (ob 3), (ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser._process_short_opts`: the text '%(option)s option requires %(number)d argument' in place of '-' -/
theorem opOptionParser__process_short_opts_wrong4 : Refuted (processShort_only oW 200) (processShort (text' "-" "%(option)s option requires %(number)d argument" oW) 200) :=
  bad (processShort_only oW 200), ((ob 3), (ob 1), (ob 4)), { tape := [ok (ob 4), ok (ob 4), ok (ob 4), { stop := false, o := (ob 2) }, ok (ob 4), ok (ob 3), ok none_] }

/-- `OptionParser._process_short_opts`: what `_.takes_value()` is asked for in place of what it gives -/
theorem opOptionParser__process_short_opts_wrong5 : Refuted (processShort_only oW 200) (processShort (skip1 "_.takes_value()" oW) 200) :=
  bad (processShort_only oW 200), ((ob 2), (ob 5), (ob 0)), { tape := [ok (ob 0), ok (ob 1), ok (ob 2), { stop := false, o := (ob 2) }, ok (ob 3), ok (ob 1), ok (ob 4), yes, ok (ob 4), no, ok (ob 5), { stop := true }] }

/-- `OptionParser._process_short_opts`: without `_.pop(_)` -/
theorem opOptionParser__process_short_opts_wrong6 : Refuted (processShort_only oW 200) (processShort (skip "_.pop(_)" oW) 200) :=
  bad (processShort_only oW 200), ((ob 3), (ob 3), (ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.get_prog_name`: `other` in place of `prog` -/
theorem opOptionParser_get_prog_name_wrong1 : Refuted (progName_only oW) (progName (swap "prog" "other" oW)) :=
  bad (progName_only oW), ((ob 5)), { tape := [ok (ob 4), ok none_] }

/-- `OptionParser.get_prog_name`: 1 in place of 0 -/
theorem opOptionParser_get_prog_name_wrong2 : Refuted (progName_only oW) (progName (int' (0) (1) oW)) :=
  bad (progName_only oW), ((ob 3)), { tape := [ok none_, ok (ob 5), ok (ob 2)] }

/-- `OptionParser.get_prog_name`: None is not known as None -/
theorem opOptionParser_get_prog_name_wrong3 : Refuted (progName_only oW) (progName (noNone oW)) :=
  bad (progName_only oW), ((ob 3)), { tape := [ok none_, ok (ob 5), ok (ob 2)] }

/-- `OptionParser.get_prog_name`: what `sys.argv[_]` is asked for in place of what it gives -/
theorem opOptionParser_get_prog_name_wrong4 : Refuted (progName_only oW) (progName (skip1 "sys.argv[_]" oW)) :=
  bad (progName_only oW), ((ob 3)), { tape := [ok none_, ok (ob 5), ok (ob 2)] }

/-- `OptionParser.get_prog_name`: without `sys.argv[_]` -/
theorem opOptionParser_get_prog_name_wrong5 : Refuted (progName_only oW) (progName (skip "sys.argv[_]" oW)) :=
  bad (progName_only oW), ((ob 3)), { tape := [ok none_, ok (ob 5), ok (ob 2)] }

/-- `OptionParser.get_prog_name`: what `os.path.basename(_)` is asked for in place of what it gives -/
theorem opOptionParser_get_prog_name_wrong6 : Refuted (progName_only oW) (progName (skip1 "os.path.basename(_)" oW)) :=
  bad (progName_only oW), ((ob 3)), { tape := [ok none_, ok (ob 5), ok (ob 2)] }

/-- `OptionParser.expand_prog_name`: the arguments of `_.replace(_, _)` the other way round -/
theorem opOptionParser_expand_prog_name_wrong1 : Refuted (expandProg_only oW) (expandProg (turn "_.replace(_, _)" oW)) :=
  bad (expandProg_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 5), ok (ob 3)] }

/-- `OptionParser.expand_prog_name`: the text 'x' in place of '%prog' -/
theorem opOptionParser_expand_prog_name_wrong2 : Refuted (expandProg_only oW) (expandProg (text' "%prog" "x" oW)) :=
  bad (expandProg_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 5), ok (ob 3)] }

/-- `OptionParser.expand_prog_name`: what `_.get_prog_name()` is asked for in place of what it gives -/
theorem opOptionParser_expand_prog_name_wrong3 : Refuted (expandProg_only oW) (expandProg (skip1 "_.get_prog_name()" oW)) :=
  bad (expandProg_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 5), ok (ob 3)] }

/-- `OptionParser.expand_prog_name`: without `_.get_prog_name()` -/
theorem opOptionParser_expand_prog_name_wrong4 : Refuted (expandProg_only oW) (expandProg (skip "_.get_prog_name()" oW)) :=
  bad (expandProg_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 5), ok (ob 3)] }

/-- `OptionParser.expand_prog_name`: without `_.replace(_, _)` -/
theorem opOptionParser_expand_prog_name_wrong5 : Refuted (expandProg_only oW) (expandProg (skip "_.replace(_, _)" oW)) :=
  bad (expandProg_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 5), ok (ob 3)] }

/-- `OptionParser.get_description`: `other` in place of `description` -/
theorem opOptionParser_get_description_wrong1 : Refuted (parserDescription_only oW) (parserDescription (swap "description" "other" oW)) :=
  bad (parserDescription_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 4)] }

/-- `OptionParser.get_description`: the arguments of `_.expand_prog_name(_)` the other way round -/
theorem opOptionParser_get_description_wrong2 : Refuted (parserDescription_only oW) (parserDescription (turn "_.expand_prog_name(_)" oW)) :=
  bad (parserDescription_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 4)] }

/-- `OptionParser.get_description`: without `_.expand_prog_name(_)` -/
theorem opOptionParser_get_description_wrong3 : Refuted (parserDescription_only oW) (parserDescription (skip "_.expand_prog_name(_)" oW)) :=
  bad (parserDescription_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 4)] }

/-- `OptionParser.get_description`: does all of it twice -/
theorem opOptionParser_get_description_wrong4 : Refuted (parserDescription_only oW) (fun a => again ((parserDescription oW) a)) :=
  bad (parserDescription_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 4)] }

/-- `OptionParser.exit`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_exit_wrong1 : Refuted (exit_only oW) (exit_ (denyAll oW)) :=
  bad (exit_only oW), ((ob 3), (some none_), (some none_)), { tape := [ok (ob 1)] }

/-- `OptionParser.exit`: 1 in place of 0 -/
theorem opOptionParser_exit_wrong2 : Refuted (exit_only oW) (exit_ (int' (0) (1) oW)) :=
  bad (exit_only oW), ((ob 2), none, none), { tape := [ok (ob 0)] }

/-- `OptionParser.exit`: what `sys.stderr.write(_)` is asked for in place of what it gives -/
theorem opOptionParser_exit_wrong3 : Refuted (exit_only oW) (exit_ (skip1 "sys.stderr.write(_)" oW)) :=
  bad (exit_only oW), ((ob 3), (some none_), (some (ob 2))), { tape := [yes, ok (ob 4), ok (ob 3)] }

/-- `OptionParser.exit`: without `sys.stderr.write(_)` -/
theorem opOptionParser_exit_wrong4 : Refuted (exit_only oW) (exit_ (skip "sys.stderr.write(_)" oW)) :=
  bad (exit_only oW), ((ob 3), (some none_), (some (ob 2))), { tape := [yes, ok (ob 4), ok (ob 3)] }

/-- `OptionParser.exit`: what `sys.exit(_)` is asked for in place of what it gives -/
theorem opOptionParser_exit_wrong5 : Refuted (exit_only oW) (exit_ (skip1 "sys.exit(_)" oW)) :=
  bad (exit_only oW), ((ob 3), (some none_), (some none_)), { tape := [ok (ob 1)] }

/-- `OptionParser.exit`: without `sys.exit(_)` -/
theorem opOptionParser_exit_wrong6 : Refuted (exit_only oW) (exit_ (skip "sys.exit(_)" oW)) :=
  bad (exit_only oW), ((ob 3), (some none_), (some none_)), { tape := [ok (ob 1)] }

/-- `OptionParser.error`: the arguments of `_.print_usage(_)` the other way round -/
theorem opOptionParser_error_wrong1 : Refuted (error_only oW) (error_ (turn "_.print_usage(_)" oW)) :=
  bad (error_only oW), ((ob 2), (ob 5)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.error`: the text ': error: a\n' in place of 'b/c: error: b/c\n' -/
theorem opOptionParser_error_wrong2 : Refuted (error_only oW) (error_ (text' "b/c: error: b/c\n" ": error: a\n" oW)) :=
  bad (error_only oW), ((ob 3), (ob 0)), { tape := [ok (ob 1), ok (ob 0), { t := cs "b/c" }, { t := cs "b/c" }, ok (ob 1)] }

/-- `OptionParser.error`: what `_.get_prog_name()` is asked for in place of what it gives -/
theorem opOptionParser_error_wrong3 : Refuted (error_only oW) (error_ (skip1 "_.get_prog_name()" oW)) :=
  bad (error_only oW), ((ob 3), (ob 2)), { tape := [ok (ob 1), ok (ob 0), { t := cs "" }, { t := cs "" }, ok (ob 5)] }

/-- `OptionParser.error`: without `_.print_usage(_)` -/
theorem opOptionParser_error_wrong4 : Refuted (error_only oW) (error_ (skip "_.print_usage(_)" oW)) :=
  bad (error_only oW), ((ob 2), (ob 5)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.error`: the arguments of `_.exit(_, _)` the other way round -/
theorem opOptionParser_error_wrong5 : Refuted (error_only oW) (error_ (turn "_.exit(_, _)" oW)) :=
  bad (error_only oW), ((ob 3), (ob 2)), { tape := [ok (ob 1), ok (ob 0), { t := cs "" }, { t := cs "" }, ok (ob 5)] }

/-- `OptionParser.error`: the text 'a: error: a\n' in place of ': error: a\n' -/
theorem opOptionParser_error_wrong6 : Refuted (error_only oW) (error_ (text' ": error: a\n" "a: error: a\n" oW)) :=
  bad (error_only oW), ((ob 3), (ob 1)), { tape := [ok (ob 3), ok (ob 0), { t := cs "" }, { t := cs "a" }, ok (ob 0)] }

/-- `OptionParser.get_usage`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_get_usage_wrong1 : Refuted (getUsage_only oW) (getUsage (denyAll oW)) :=
  bad (getUsage_only oW), ((ob 1)), { tape := [ok (ob 0), no] }

/-- `OptionParser.get_usage`: `formatter` in place of `usage` -/
theorem opOptionParser_get_usage_wrong2 : Refuted (getUsage_only oW) (getUsage (swap "usage" "formatter" oW)) :=
  bad (getUsage_only oW), ((ob 1)), { tape := [ok (ob 0), no] }

/-- `OptionParser.get_usage`: the arguments of `_.expand_prog_name(_)` the other way round -/
theorem opOptionParser_get_usage_wrong3 : Refuted (getUsage_only oW) (getUsage (turn "_.expand_prog_name(_)" oW)) :=
  bad (getUsage_only oW), ((ob 0)), { tape := [ok (ob 2), yes, ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 5)] }

/-- `OptionParser.get_usage`: without `_.expand_prog_name(_)` -/
theorem opOptionParser_get_usage_wrong4 : Refuted (getUsage_only oW) (getUsage (skip "_.expand_prog_name(_)" oW)) :=
  bad (getUsage_only oW), ((ob 0)), { tape := [ok (ob 2), yes, ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 5)] }

/-- `OptionParser.get_usage`: `usage` in place of `formatter` -/
theorem opOptionParser_get_usage_wrong5 : Refuted (getUsage_only oW) (getUsage (swap "formatter" "usage" oW)) :=
  bad (getUsage_only oW), ((ob 0)), { tape := [ok (ob 2), yes, ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 5)] }

/-- `OptionParser.get_usage`: the arguments of `_.format_usage(_)` the other way round -/
theorem opOptionParser_get_usage_wrong6 : Refuted (getUsage_only oW) (getUsage (turn "_.format_usage(_)" oW)) :=
  bad (getUsage_only oW), ((ob 0)), { tape := [ok (ob 2), yes, ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 5)] }

/-- `OptionParser.print_usage`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_print_usage_wrong1 : Refuted (printIf_only oW "usage" "_.get_usage()") (printIf (denyAll oW) "usage" "_.get_usage()") :=
  bad (printIf_only oW "usage" "_.get_usage()"), ((ob 3), (some none_)), { tape := [ok (ob 2), no] }

/-- `OptionParser.print_usage`: `other` in place of `usage` -/
theorem opOptionParser_print_usage_wrong2 : Refuted (printIf_only oW "usage" "_.get_usage()") (printIf (swap "usage" "other" oW) "usage" "_.get_usage()") :=
  bad (printIf_only oW "usage" "_.get_usage()"), ((ob 3), (some none_)), { tape := [ok (ob 2), no] }

/-- `OptionParser.print_usage`: what `_.get_usage()` is asked for in place of what it gives -/
theorem opOptionParser_print_usage_wrong3 : Refuted (printIf_only oW "usage" "_.get_usage()") (printIf (skip1 "_.get_usage()" oW) "usage" "_.get_usage()") :=
  bad (printIf_only oW "usage" "_.get_usage()"), ((ob 0), none), { tape := [ok (ob 1), yes, ok (ob 2), ok (ob 3)] }

/-- `OptionParser.print_usage`: without `_.get_usage()` -/
theorem opOptionParser_print_usage_wrong4 : Refuted (printIf_only oW "usage" "_.get_usage()") (printIf (skip "_.get_usage()" oW) "usage" "_.get_usage()") :=
  bad (printIf_only oW "usage" "_.get_usage()"), ((ob 0), none), { tape := [ok (ob 1), yes, ok (ob 2), ok (ob 3)] }

/-- `OptionParser.print_usage`: without `print(_, file=_)` -/
theorem opOptionParser_print_usage_wrong5 : Refuted (printIf_only oW "usage" "_.get_usage()") (printIf (skip "print(_, file=_)" oW) "usage" "_.get_usage()") :=
  bad (printIf_only oW "usage" "_.get_usage()"), ((ob 0), none), { tape := [ok (ob 1), yes, ok (ob 2), ok (ob 3)] }

/-- `OptionParser.get_version`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_get_version_wrong1 : Refuted (getVersion_only oW) (getVersion (denyAll oW)) :=
  bad (getVersion_only oW), ((ob 0)), { tape := [ok (ob 4), no] }

/-- `OptionParser.get_version`: `other` in place of `version` -/
theorem opOptionParser_get_version_wrong2 : Refuted (getVersion_only oW) (getVersion (swap "version" "other" oW)) :=
  bad (getVersion_only oW), ((ob 0)), { tape := [ok (ob 4), no] }

/-- `OptionParser.get_version`: the arguments of `_.expand_prog_name(_)` the other way round -/
theorem opOptionParser_get_version_wrong3 : Refuted (getVersion_only oW) (getVersion (turn "_.expand_prog_name(_)" oW)) :=
  bad (getVersion_only oW), ((ob 1)), { tape := [ok (ob 0), yes, ok (ob 2), ok (ob 4)] }

/-- `OptionParser.get_version`: without `_.expand_prog_name(_)` -/
theorem opOptionParser_get_version_wrong4 : Refuted (getVersion_only oW) (getVersion (skip "_.expand_prog_name(_)" oW)) :=
  bad (getVersion_only oW), ((ob 1)), { tape := [ok (ob 0), yes, ok (ob 2), ok (ob 4)] }

/-- `OptionParser.print_version`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_print_version_wrong1 : Refuted (printIf_only oW "version" "_.get_version()") (printIf (denyAll oW) "version" "_.get_version()") :=
  bad (printIf_only oW "version" "_.get_version()"), ((ob 1), (some none_)), { tape := [ok (ob 1), no] }

/-- `OptionParser.print_version`: `other` in place of `version` -/
theorem opOptionParser_print_version_wrong2 : Refuted (printIf_only oW "version" "_.get_version()") (printIf (swap "version" "other" oW) "version" "_.get_version()") :=
  bad (printIf_only oW "version" "_.get_version()"), ((ob 1), (some none_)), { tape := [ok (ob 1), no] }

/-- `OptionParser.print_version`: what `_.get_version()` is asked for in place of what it gives -/
theorem opOptionParser_print_version_wrong3 : Refuted (printIf_only oW "version" "_.get_version()") (printIf (skip1 "_.get_version()" oW) "version" "_.get_version()") :=
  bad (printIf_only oW "version" "_.get_version()"), ((ob 0), none), { tape := [ok (ob 5), yes, ok (ob 4), ok (ob 5)] }

/-- `OptionParser.print_version`: without `_.get_version()` -/
theorem opOptionParser_print_version_wrong4 : Refuted (printIf_only oW "version" "_.get_version()") (printIf (skip "_.get_version()" oW) "version" "_.get_version()") :=
  bad (printIf_only oW "version" "_.get_version()"), ((ob 0), none), { tape := [ok (ob 5), yes, ok (ob 4), ok (ob 5)] }

/-- `OptionParser.print_version`: without `print(_, file=_)` -/
theorem opOptionParser_print_version_wrong5 : Refuted (printIf_only oW "version" "_.get_version()") (printIf (skip "print(_, file=_)" oW) "version" "_.get_version()") :=
  bad (printIf_only oW "version" "_.get_version()"), ((ob 0), none), { tape := [ok (ob 5), yes, ok (ob 4), ok (ob 5)] }

/-- `OptionParser.format_option_help`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_format_option_help_wrong1 : Refuted (parserOptionHelp_only oW 200) (parserOptionHelp (denyAll oW) 200) :=
  bad (parserOptionHelp_only oW 200), ((ob 4), (some none_)), { tape := [ok (ob 4), ok (ob 2), ok (ob 5), ok (ob 5), ok (ob 3), ok (ob 3), yes, { raise := some (errV "OSError" 2) }] }

/-- `OptionParser.format_option_help`: `option_list` in place of `formatter` -/
theorem opOptionParser_format_option_help_wrong2 : Refuted (parserOptionHelp_only oW 200) (parserOptionHelp (swap "formatter" "option_list" oW) 200) :=
  bad (parserOptionHelp_only oW 200), ((ob 0), (some none_)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionParser.format_option_help`: the arguments of `_.store_option_strings(_)` the other way round -/
theorem opOptionParser_format_option_help_wrong3 : Refuted (parserOptionHelp_only oW 200) (parserOptionHelp (turn "_.store_option_strings(_)" oW) 200) :=
  bad (parserOptionHelp_only oW 200), ((ob 4), (some (ob 1))), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.format_option_help`: the text '\n' in place of 'Options' -/
theorem opOptionParser_format_option_help_wrong4 : Refuted (parserOptionHelp_only oW 200) (parserOptionHelp (text' "Options" "\n" oW) 200) :=
  bad (parserOptionHelp_only oW 200), ((ob 0), none), { tape := [ok (ob 5), ok (ob 0), ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `OptionParser.format_option_help`: None is not known as None -/
theorem opOptionParser_format_option_help_wrong5 : Refuted (parserOptionHelp_only oW 200) (parserOptionHelp (noNone oW) 200) :=
  bad (parserOptionHelp_only oW 200), ((ob 0), (some none_)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionParser.format_option_help`: what `gettext(_)` is asked for in place of what it gives -/
theorem opOptionParser_format_option_help_wrong6 : Refuted (parserOptionHelp_only oW 200) (parserOptionHelp (skip1 "gettext(_)" oW) 200) :=
  bad (parserOptionHelp_only oW 200), ((ob 0), none), { tape := [ok (ob 5), ok (ob 0), ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `OptionParser.format_epilog`: `other` in place of `epilog` -/
theorem opOptionParser_format_epilog_wrong1 : Refuted (parserEpilog_only oW) (parserEpilog (swap "epilog" "other" oW)) :=
  bad (parserEpilog_only oW), ((ob 2), (ob 5)), { tape := [ok (ob 5), ok (ob 0)] }

/-- `OptionParser.format_epilog`: the arguments of `_.format_epilog(_)` the other way round -/
theorem opOptionParser_format_epilog_wrong2 : Refuted (parserEpilog_only oW) (parserEpilog (turn "_.format_epilog(_)" oW)) :=
  bad (parserEpilog_only oW), ((ob 4), (ob 0)), { tape := [ok (ob 1), ok (ob 0)] }

/-- `OptionParser.format_epilog`: without `_.format_epilog(_)` -/
theorem opOptionParser_format_epilog_wrong3 : Refuted (parserEpilog_only oW) (parserEpilog (skip "_.format_epilog(_)" oW)) :=
  bad (parserEpilog_only oW), ((ob 2), (ob 5)), { tape := [ok (ob 5), ok (ob 0)] }

/-- `OptionParser.format_epilog`: does all of it twice -/
theorem opOptionParser_format_epilog_wrong4 : Refuted (parserEpilog_only oW) (fun a => again ((parserEpilog oW) a)) :=
  bad (parserEpilog_only oW), ((ob 2), (ob 5)), { tape := [ok (ob 5), ok (ob 0)] }

/-- `OptionParser.format_help`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionParser_format_help_wrong1 : Refuted (parserFormatHelp_only oW) (parserFormatHelp (denyAll oW)) :=
  bad (parserFormatHelp_only oW), ((ob 4), (some (ob 5))), { tape := [ok (ob 5), yes, { raise := some (errV "ValueError" 1) }] }

/-- `OptionParser.format_help`: `usage` in place of `formatter` -/
theorem opOptionParser_format_help_wrong2 : Refuted (parserFormatHelp_only oW) (parserFormatHelp (swap "formatter" "usage" oW)) :=
  bad (parserFormatHelp_only oW), ((ob 1), none), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.format_help`: the arguments of `_ + _` the other way round -/
theorem opOptionParser_format_help_wrong3 : Refuted (parserFormatHelp_only oW) (parserFormatHelp (turn "_ + _" oW)) :=
  bad (parserFormatHelp_only oW), ((ob 4), (some (ob 5))), { tape := [ok (ob 3), yes, ok (ob 0), ok (ob 0), ok (ob 0), no, ok (ob 3), ok (ob 1), ok (ob 4)] }

/-- `OptionParser.format_help`: the text 'x' in place of '\n' -/
theorem opOptionParser_format_help_wrong4 : Refuted (parserFormatHelp_only oW) (parserFormatHelp (text' "\n" "x" oW)) :=
  bad (parserFormatHelp_only oW), ((ob 4), (some (ob 5))), { tape := [ok (ob 3), yes, ok (ob 0), ok (ob 0), ok (ob 0), no, ok (ob 3), ok (ob 1), ok (ob 4)] }

/-- `OptionParser.format_help`: None is not known as None -/
theorem opOptionParser_format_help_wrong5 : Refuted (parserFormatHelp_only oW) (parserFormatHelp (noNone oW)) :=
  bad (parserFormatHelp_only oW), ((ob 1), (some none_)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.format_help`: what `_.get_usage()` is asked for in place of what it gives -/
theorem opOptionParser_format_help_wrong6 : Refuted (parserFormatHelp_only oW) (parserFormatHelp (skip1 "_.get_usage()" oW)) :=
  bad (parserFormatHelp_only oW), ((ob 4), (some (ob 5))), { tape := [ok (ob 5), yes, { raise := some (errV "ValueError" 1) }] }

/-- `OptionParser.print_help`: the arguments of `_.write(_)` the other way round -/
theorem opOptionParser_print_help_wrong1 : Refuted (printHelp_only oW) (printHelp (turn "_.write(_)" oW)) :=
  bad (printHelp_only oW), ((ob 3), (some (ob 5))), { tape := [ok (ob 1), ok (ob 4)] }

/-- `OptionParser.print_help`: what `_.format_help()` is asked for in place of what it gives -/
theorem opOptionParser_print_help_wrong2 : Refuted (printHelp_only oW) (printHelp (skip1 "_.format_help()" oW)) :=
  bad (printHelp_only oW), ((ob 3), (some (ob 5))), { tape := [ok (ob 1), ok (ob 4)] }

/-- `OptionParser.print_help`: without `_.format_help()` -/
theorem opOptionParser_print_help_wrong3 : Refuted (printHelp_only oW) (printHelp (skip "_.format_help()" oW)) :=
  bad (printHelp_only oW), ((ob 3), (some (ob 5))), { tape := [ok (ob 1), ok (ob 4)] }

/-- `OptionParser.print_help`: without `_.write(_)` -/
theorem opOptionParser_print_help_wrong4 : Refuted (printHelp_only oW) (printHelp (skip "_.write(_)" oW)) :=
  bad (printHelp_only oW), ((ob 3), (some (ob 5))), { tape := [ok (ob 1), ok (ob 4)] }

/-- `_match_abbrev`: the opposite of what `_ in _` says -/
theorem op_match_abbrev_wrong1 : Refuted (matchAbbrev_only oW 200) (matchAbbrev (deny "_ in _" oW) 200) :=
  bad (matchAbbrev_only oW 200), ((ob 2), (ob 4)), { tape := [yes] }

/-- `_match_abbrev`: the arguments of `_.startswith(_)` the other way round -/
theorem op_match_abbrev_wrong2 : Refuted (matchAbbrev_only oW 200) (matchAbbrev (turn "_.startswith(_)" oW) 200) :=
  bad (matchAbbrev_only oW 200), ((ob 0), (ob 5)), { tape := [no, ok (ob 3), ok (ob 4), { stop := false, o := (ob 4) }, ok (ob 2), yes, { stop := true }] }

/-- `_match_abbrev`: what `_.keys()` is asked for in place of what it gives -/
theorem op_match_abbrev_wrong3 : Refuted (matchAbbrev_only oW 200) (matchAbbrev (skip1 "_.keys()" oW) 200) :=
  bad (matchAbbrev_only oW 200), ((ob 4), (ob 4)), { tape := [no, ok (ob 4), ok (ob 1), { stop := true }] }

/-- `_match_abbrev`: without `_.keys()` -/
theorem op_match_abbrev_wrong4 : Refuted (matchAbbrev_only oW 200) (matchAbbrev (skip "_.keys()" oW) 200) :=
  bad (matchAbbrev_only oW 200), ((ob 4), (ob 4)), { tape := [no, ok (ob 4), ok (ob 1), { stop := true }] }

/-- `_match_abbrev`: a value that is true is taken for a false one, and the other way round -/
theorem op_match_abbrev_wrong5 : Refuted (matchAbbrev_only oW 200) (matchAbbrev (denyAll oW) 200) :=
  bad (matchAbbrev_only oW 200), ((ob 0), (ob 5)), { tape := [no, ok (ob 3), ok (ob 4), { stop := false, o := (ob 4) }, ok (ob 2), yes, { stop := true }] }

/-- `_match_abbrev`: what `_.sort()` is asked for in place of what it gives -/
theorem op_match_abbrev_wrong6 : Refuted (matchAbbrev_only oW 200) (matchAbbrev (skip1 "_.sort()" oW) 200) :=
  bad (matchAbbrev_only oW 200), ((ob 3), (ob 0)), { tape := [no, ok (ob 4), ok (ob 1), { stop := false, o := (ob 3) }, ok (ob 5), yes, { stop := false, o := (ob 5) }, ok (ob 5), yes, { stop := true }, ok (ob 2)] }

/-- `__getattr__`: the opposite of what `_ == _` says -/
theorem op__getattr___wrong1 : Refuted (moduleGetattr_only oW) (moduleGetattr (deny "_ == _" oW)) :=
  bad (moduleGetattr_only oW), ((tx "x")), { tape := [] }

/-- `__getattr__`: the text '1.5.3' in place of '__version__' -/
theorem op__getattr___wrong2 : Refuted (moduleGetattr_only oW) (moduleGetattr (text' "__version__" "1.5.3" oW)) :=
  bad (moduleGetattr_only oW), ((ob 1)), { tape := [no, { t := cs "" }] }

/-- `__getattr__`: without `from warnings import _deprecated` -/
theorem op__getattr___wrong3 : Refuted (moduleGetattr_only oW) (moduleGetattr (skip "from warnings import _deprecated" oW)) :=
  bad (moduleGetattr_only oW), ((tx "__version__")), { tape := [ok (ob 4), ok (ob 3)] }

/-- `__getattr__`: the text "module 'optparse' has no attribute 'x'" in place of '1.5.3' -/
theorem op__getattr___wrong4 : Refuted (moduleGetattr_only oW) (moduleGetattr (text' "1.5.3" "module 'optparse' has no attribute 'x'" oW)) :=
  bad (moduleGetattr_only oW), ((tx "__version__")), { tape := [ok (ob 4), ok (ob 3)] }

/-- `__getattr__`: without `_deprecated(_, remove=_)` -/
theorem op__getattr___wrong5 : Refuted (moduleGetattr_only oW) (moduleGetattr (skip "_deprecated(_, remove=_)" oW)) :=
  bad (moduleGetattr_only oW), ((tx "__version__")), { tape := [ok (ob 4), ok (ob 3)] }

/-- `__getattr__`: the text "module 'optparse' has no attribute a" in place of "module 'optparse' has no attribute 'x'" -/
theorem op__getattr___wrong6 : Refuted (moduleGetattr_only oW) (moduleGetattr (text' "module 'optparse' has no attribute 'x'" "module 'optparse' has no attribute a" oW)) :=
  bad (moduleGetattr_only oW), ((tx "x")), { tape := [] }
end PyLean.TextLibs.Op
