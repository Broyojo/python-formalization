import PyLean.TextLibs.Op.Tape
import PyLean.TextLibs.Op.ParserSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/optparse.py that it is made of. -/

namespace PyLean.TextLibs.Op
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
/-- `OptionContainer.__init__`: `other` is set in place of `option_class` -/
theorem opOptionContainer___init___wrong1 : Refuted (contInit_only oW) (contInit (swap "option_class" "other" oW)) :=
  bad (contInit_only oW), ((ob 4), (ob 4), (ob 1), (ob 1)), { tape := [ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 1)] }

/-- `OptionContainer.__init__`: the arguments of `_.set_conflict_handler(_)` the other way round -/
theorem opOptionContainer___init___wrong2 : Refuted (contInit_only oW) (contInit (turn "_.set_conflict_handler(_)" oW)) :=
  bad (contInit_only oW), ((ob 4), (ob 4), (ob 1), (ob 1)), { tape := [ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 1)] }

/-- `OptionContainer.__init__`: what `_._create_option_list()` is asked for in place of what it gives -/
theorem opOptionContainer___init___wrong3 : Refuted (contInit_only oW) (contInit (skip1 "_._create_option_list()" oW)) :=
  bad (contInit_only oW), ((ob 1), (ob 5), (ob 0), (ob 5)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionContainer.__init__`: `option_class` is not set -/
theorem opOptionContainer___init___wrong4 : Refuted (contInit_only oW) (contInit (skip "option_class" oW)) :=
  bad (contInit_only oW), ((ob 4), (ob 4), (ob 1), (ob 1)), { tape := [ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 1)] }

/-- `OptionContainer.__init__`: the arguments of `_.set_description(_)` the other way round -/
theorem opOptionContainer___init___wrong5 : Refuted (contInit_only oW) (contInit (turn "_.set_description(_)" oW)) :=
  bad (contInit_only oW), ((ob 4), (ob 4), (ob 1), (ob 1)), { tape := [ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 1)] }

/-- `OptionContainer.__init__`: without `_._create_option_list()` -/
theorem opOptionContainer___init___wrong6 : Refuted (contInit_only oW) (contInit (skip "_._create_option_list()" oW)) :=
  bad (contInit_only oW), ((ob 1), (ob 5), (ob 0), (ob 5)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionContainer._create_option_mappings`: `other` is set in place of `_short_opt` -/
theorem opOptionContainer__create_option_mappings_wrong1 : Refuted (createMappings_only oW) (createMappings (swap "_short_opt" "other" oW)) :=
  bad (createMappings_only oW), ((ob 1)), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `OptionContainer._create_option_mappings`: `_short_opt` is not set -/
theorem opOptionContainer__create_option_mappings_wrong2 : Refuted (createMappings_only oW) (createMappings (skip "_short_opt" oW)) :=
  bad (createMappings_only oW), ((ob 1)), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `OptionContainer._create_option_mappings`: `other` is set in place of `_long_opt` -/
theorem opOptionContainer__create_option_mappings_wrong3 : Refuted (createMappings_only oW) (createMappings (swap "_long_opt" "other" oW)) :=
  bad (createMappings_only oW), ((ob 1)), { tape := [ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 1)] }

/-- `OptionContainer._create_option_mappings`: `_long_opt` is not set -/
theorem opOptionContainer__create_option_mappings_wrong4 : Refuted (createMappings_only oW) (createMappings (skip "_long_opt" oW)) :=
  bad (createMappings_only oW), ((ob 1)), { tape := [ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 1)] }

/-- `OptionContainer._create_option_mappings`: `other` is set in place of `defaults` -/
theorem opOptionContainer__create_option_mappings_wrong5 : Refuted (createMappings_only oW) (createMappings (swap "defaults" "other" oW)) :=
  bad (createMappings_only oW), ((ob 1)), { tape := [ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 1)] }

/-- `OptionContainer._create_option_mappings`: `defaults` is not set -/
theorem opOptionContainer__create_option_mappings_wrong6 : Refuted (createMappings_only oW) (createMappings (skip "defaults" oW)) :=
  bad (createMappings_only oW), ((ob 1)), { tape := [ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 1)] }

/-- `OptionContainer._share_option_mappings`: `_long_opt` in place of `_short_opt` -/
theorem opOptionContainer__share_option_mappings_wrong1 : Refuted (shareMappings_only oW) (shareMappings (swap "_short_opt" "_long_opt" oW)) :=
  bad (shareMappings_only oW), ((ob 1), (ob 5)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionContainer._share_option_mappings`: `_short_opt` is not set -/
theorem opOptionContainer__share_option_mappings_wrong2 : Refuted (shareMappings_only oW) (shareMappings (skip "_short_opt" oW)) :=
  bad (shareMappings_only oW), ((ob 5), (ob 4)), { tape := [ok (ob 4), { raise := some (errV "ValueError" 0) }] }

/-- `OptionContainer._share_option_mappings`: `defaults` in place of `_long_opt` -/
theorem opOptionContainer__share_option_mappings_wrong3 : Refuted (shareMappings_only oW) (shareMappings (swap "_long_opt" "defaults" oW)) :=
  bad (shareMappings_only oW), ((ob 2), (ob 2)), { tape := [ok (ob 5), ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `OptionContainer._share_option_mappings`: `_long_opt` is not set -/
theorem opOptionContainer__share_option_mappings_wrong4 : Refuted (shareMappings_only oW) (shareMappings (skip "_long_opt" oW)) :=
  bad (shareMappings_only oW), ((ob 3), (ob 0)), { tape := [ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 2), ok (ob 2)] }

/-- `OptionContainer._share_option_mappings`: `_short_opt` in place of `defaults` -/
theorem opOptionContainer__share_option_mappings_wrong5 : Refuted (shareMappings_only oW) (shareMappings (swap "defaults" "_short_opt" oW)) :=
  bad (shareMappings_only oW), ((ob 3), (ob 0)), { tape := [ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 2), ok (ob 2)] }

/-- `OptionContainer._share_option_mappings`: `defaults` is not set -/
theorem opOptionContainer__share_option_mappings_wrong6 : Refuted (shareMappings_only oW) (shareMappings (skip "defaults" oW)) :=
  bad (shareMappings_only oW), ((ob 3), (ob 0)), { tape := [ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 3), ok (ob 2), ok (ob 2)] }

/-- `OptionContainer.set_conflict_handler`: the opposite of what `_ == _` says -/
theorem opOptionContainer_set_conflict_handler_wrong1 : Refuted (setConflictHandler_only oW) (setConflictHandler (deny "_ == _" oW)) :=
  bad (setConflictHandler_only oW), ((ob 2), (tx "")), { tape := [ok (ob 1)] }

/-- `OptionContainer.set_conflict_handler`: `other` is set in place of `conflict_handler` -/
theorem opOptionContainer_set_conflict_handler_wrong2 : Refuted (setConflictHandler_only oW) (setConflictHandler (swap "conflict_handler" "other" oW)) :=
  bad (setConflictHandler_only oW), ((ob 3), (tx "error")), { tape := [ok (ob 2)] }

/-- `OptionContainer.set_conflict_handler`: the arguments of `_ % _` the other way round -/
theorem opOptionContainer_set_conflict_handler_wrong3 : Refuted (setConflictHandler_only oW) (setConflictHandler (turn "_ % _" oW)) :=
  bad (setConflictHandler_only oW), ((ob 2), (tx "")), { tape := [ok (ob 1)] }

/-- `OptionContainer.set_conflict_handler`: the text 'error' in place of 'invalid conflict_resolution value %r' -/
theorem opOptionContainer_set_conflict_handler_wrong4 : Refuted (setConflictHandler_only oW) (setConflictHandler (text' "invalid conflict_resolution value %r" "error" oW)) :=
  bad (setConflictHandler_only oW), ((ob 2), (tx "")), { tape := [ok (ob 1)] }

/-- `OptionContainer.set_conflict_handler`: `conflict_handler` is not set -/
theorem opOptionContainer_set_conflict_handler_wrong5 : Refuted (setConflictHandler_only oW) (setConflictHandler (skip "conflict_handler" oW)) :=
  bad (setConflictHandler_only oW), ((ob 3), (tx "error")), { tape := [ok (ob 2)] }

/-- `OptionContainer.set_conflict_handler`: the text 'resolve' in place of 'error' -/
theorem opOptionContainer_set_conflict_handler_wrong6 : Refuted (setConflictHandler_only oW) (setConflictHandler (text' "error" "resolve" oW)) :=
  bad (setConflictHandler_only oW), ((ob 3), (tx "error")), { tape := [ok (ob 2)] }

/-- `OptionContainer.set_description`: `other` is set in place of `description` -/
theorem opOptionContainer_set_description_wrong1 : Refuted (setDescription_only oW) (setDescription (swap "description" "other" oW)) :=
  bad (setDescription_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 1)] }

/-- `OptionContainer.set_description`: `description` is not set -/
theorem opOptionContainer_set_description_wrong2 : Refuted (setDescription_only oW) (setDescription (skip "description" oW)) :=
  bad (setDescription_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 1)] }

/-- `OptionContainer.set_description`: does all of it twice -/
theorem opOptionContainer_set_description_wrong3 : Refuted (setDescription_only oW) (fun a => again ((setDescription oW) a)) :=
  bad (setDescription_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 1)] }

/-- `OptionContainer.set_description`: gives None where it has to raise -/
theorem opOptionContainer_set_description_wrong4 : Refuted (setDescription_only oW) (fun a => mute () ((setDescription oW) a)) :=
  bad (setDescription_only oW), ((ob 0), (ob 4)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionContainer.get_description`: `other` in place of `description` -/
theorem opOptionContainer_get_description_wrong1 : Refuted (getDescription_only oW) (getDescription (swap "description" "other" oW)) :=
  bad (getDescription_only oW), ((ob 3)), { tape := [ok (ob 4)] }

/-- `OptionContainer.get_description`: does all of it twice -/
theorem opOptionContainer_get_description_wrong2 : Refuted (getDescription_only oW) (fun a => again ((getDescription oW) a)) :=
  bad (getDescription_only oW), ((ob 3)), { tape := [ok (ob 4)] }

/-- `OptionContainer.get_description`: gives None in place of its value -/
theorem opOptionContainer_get_description_wrong3 : Refuted (getDescription_only oW) (fun a => forget ((getDescription oW) a)) :=
  bad (getDescription_only oW), ((ob 3)), { tape := [ok (ob 4)] }

/-- `OptionContainer.get_description`: gives None where it has to raise -/
theorem opOptionContainer_get_description_wrong4 : Refuted (getDescription_only oW) (fun a => mute none_ ((getDescription oW) a)) :=
  bad (getDescription_only oW), ((ob 1)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionContainer.destroy`: what `del _._short_opt` is asked for in place of what it gives -/
theorem opOptionContainer_destroy_wrong1 : Refuted (contDestroy_only oW) (contDestroy (skip1 "del _._short_opt" oW)) :=
  bad (contDestroy_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 5), ok (ob 5)] }

/-- `OptionContainer.destroy`: without `del _._short_opt` -/
theorem opOptionContainer_destroy_wrong2 : Refuted (contDestroy_only oW) (contDestroy (skip "del _._short_opt" oW)) :=
  bad (contDestroy_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 5), ok (ob 5)] }

/-- `OptionContainer.destroy`: what `del _._long_opt` is asked for in place of what it gives -/
theorem opOptionContainer_destroy_wrong3 : Refuted (contDestroy_only oW) (contDestroy (skip1 "del _._long_opt" oW)) :=
  bad (contDestroy_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 5), ok (ob 5)] }

/-- `OptionContainer.destroy`: without `del _._long_opt` -/
theorem opOptionContainer_destroy_wrong4 : Refuted (contDestroy_only oW) (contDestroy (skip "del _._long_opt" oW)) :=
  bad (contDestroy_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 5), ok (ob 5)] }

/-- `OptionContainer.destroy`: what `del _.defaults` is asked for in place of what it gives -/
theorem opOptionContainer_destroy_wrong5 : Refuted (contDestroy_only oW) (contDestroy (skip1 "del _.defaults" oW)) :=
  bad (contDestroy_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 5), ok (ob 5)] }

/-- `OptionContainer.destroy`: without `del _.defaults` -/
theorem opOptionContainer_destroy_wrong6 : Refuted (contDestroy_only oW) (contDestroy (skip "del _.defaults" oW)) :=
  bad (contDestroy_only oW), ((ob 4)), { tape := [ok (ob 1), ok (ob 5), ok (ob 5)] }

/-- `OptionContainer._check_conflict`: the opposite of what `_ in _` says -/
theorem opOptionContainer__check_conflict_wrong1 : Refuted (checkConflict_only oW 200) (checkConflict (deny "_ in _" oW) 200) :=
  bad (checkConflict_only oW 200), ((ob 0), (ob 0)), { tape := [ok (ob 2), ok (ob 0), { stop := false, o := (ob 3) }, ok (ob 4), no, { stop := true }, ok (ob 1), ok (ob 5), { stop := true }] }

/-- `OptionContainer._check_conflict`: `_short_opt` in place of `_short_opts` -/
theorem opOptionContainer__check_conflict_wrong2 : Refuted (checkConflict_only oW 200) (checkConflict (swap "_short_opts" "_short_opt" oW) 200) :=
  bad (checkConflict_only oW 200), ((ob 4), (ob 4)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionContainer._check_conflict`: the arguments of `_[_]` the other way round -/
theorem opOptionContainer__check_conflict_wrong3 : Refuted (checkConflict_only oW 200) (checkConflict (turn "_[_]" oW) 200) :=
  bad (checkConflict_only oW 200), ((ob 0), (ob 4)), { tape := [ok (ob 4), ok (ob 0), { stop := false, o := (ob 1) }, ok (ob 0), yes, ok (ob 4), ok (ob 5), { stop := true }, ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `OptionContainer._check_conflict`: the text 'resolve' in place of 'error' -/
theorem opOptionContainer__check_conflict_wrong4 : Refuted (checkConflict_only oW 200) (checkConflict (text' "error" "resolve" oW) 200) :=
  bad (checkConflict_only oW 200), ((ob 5), (ob 2)), { tape := [ok (ob 5), ok (ob 4), { stop := false, o := (ob 1) }, ok (ob 5), yes, ok (ob 2), ok (ob 2), { stop := true }, ok (ob 1), ok (ob 4), { stop := true }, ok (ob 2), no, no] }

/-- `OptionContainer._check_conflict`: without `_[_]` -/
theorem opOptionContainer__check_conflict_wrong5 : Refuted (checkConflict_only oW 200) (checkConflict (skip "_[_]" oW) 200) :=
  bad (checkConflict_only oW 200), ((ob 0), (ob 4)), { tape := [ok (ob 4), ok (ob 0), { stop := false, o := (ob 1) }, ok (ob 0), yes, ok (ob 4), ok (ob 5), { stop := true }, ok (ob 0), { raise := some (errV "OSError" 2) }] }

/-- `OptionContainer._check_conflict`: the opposite of what `_ == _` says -/
theorem opOptionContainer__check_conflict_wrong6 : Refuted (checkConflict_only oW 200) (checkConflict (deny "_ == _" oW) 200) :=
  bad (checkConflict_only oW 200), ((ob 5), (ob 2)), { tape := [ok (ob 5), ok (ob 4), { stop := false, o := (ob 1) }, ok (ob 5), yes, ok (ob 2), ok (ob 2), { stop := true }, ok (ob 1), ok (ob 4), { stop := true }, ok (ob 2), no, no] }

/-- `OptionContainer.add_option`: the opposite of what `isinstance(_, str)` says -/
theorem opOptionContainer_add_option_wrong1 : Refuted (addOption_only oW 200) (addOption (deny "isinstance(_, str)" oW) 200) :=
  bad (addOption_only oW 200), ((ob 2), [(ob 5), (ob 4)], []), { tape := [no] }

/-- `OptionContainer.add_option`: `option_list` in place of `option_class` -/
theorem opOptionContainer_add_option_wrong2 : Refuted (addOption_only oW 200) (addOption (swap "option_class" "option_list" oW) 200) :=
  bad (addOption_only oW 200), ((ob 4), [(ob 0)], []), { tape := [yes, { raise := some (errV "ValueError" 1) }] }

/-- `OptionContainer.add_option`: the arguments of `_._check_conflict(_)` the other way round -/
theorem opOptionContainer_add_option_wrong3 : Refuted (addOption_only oW 200) (addOption (turn "_._check_conflict(_)" oW) 200) :=
  bad (addOption_only oW 200), ((ob 4), [(ob 5)], []), { tape := [yes, ok (ob 3), ok (ob 3), ok (ob 2), { raise := some (errV "OSError" 1) }] }

/-- `OptionContainer.add_option`: the text 'not an Option instance: %r' in place of 'invalid arguments' -/
theorem opOptionContainer_add_option_wrong4 : Refuted (addOption_only oW 200) (addOption (text' "invalid arguments" "not an Option instance: %r" oW) 200) :=
  bad (addOption_only oW 200), ((ob 2), [(ob 5), (ob 4)], []), { tape := [no] }

/-- `OptionContainer.add_option`: None is not known as None -/
theorem opOptionContainer_add_option_wrong5 : Refuted (addOption_only oW 200) (addOption (noNone oW) 200) :=
  bad (addOption_only oW 200), ((ob 0), [(ob 0)], [((tx "action"), (ob 3)), ((tx "b"), (ob 0))]), { tape := [yes, ok (ob 3), ok (ob 2), ok (ob 0), ok (ob 2), ok (ob 4), ok (ob 1), ok (ob 2), ok (ob 0), { stop := true }, ok (ob 0), ok (ob 1), { stop := true }, ok none_] }

/-- `OptionContainer.add_option`: `container` is not set -/
theorem opOptionContainer_add_option_wrong6 : Refuted (addOption_only oW 200) (addOption (skip "container" oW) 200) :=
  bad (addOption_only oW 200), ((ob 5), [(ob 3)], []), { tape := [yes, ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 5), ok (ob 5), { raise := some (errV "ValueError" 2) }] }

/-- `OptionContainer.add_options`: the arguments of `_.add_option(_)` the other way round -/
theorem opOptionContainer_add_options_wrong1 : Refuted (addOptions_only oW 200) (addOptions (turn "_.add_option(_)" oW) 200) :=
  bad (addOptions_only oW 200), ((ob 5), (ob 2)), { tape := [ok (ob 1), { stop := false, o := (ob 0) }, ok (ob 3), { stop := true }] }

/-- `OptionContainer.add_options`: without `_.add_option(_)` -/
theorem opOptionContainer_add_options_wrong2 : Refuted (addOptions_only oW 200) (addOptions (skip "_.add_option(_)" oW) 200) :=
  bad (addOptions_only oW 200), ((ob 5), (ob 2)), { tape := [ok (ob 1), { stop := false, o := (ob 0) }, ok (ob 3), { stop := true }] }

/-- `OptionContainer.add_options`: does all of it twice -/
theorem opOptionContainer_add_options_wrong3 : Refuted (addOptions_only oW 200) (fun a => again ((addOptions oW 200) a)) :=
  bad (addOptions_only oW 200), ((ob 1), (ob 0)), { tape := [ok (ob 3), { stop := true }] }

/-- `OptionContainer.add_options`: gives None where it has to raise -/
theorem opOptionContainer_add_options_wrong4 : Refuted (addOptions_only oW 200) (fun a => mute () ((addOptions oW 200) a)) :=
  bad (addOptions_only oW 200), ((ob 1), (ob 1)), { tape := [ok (ob 1), { raise := some (errV "OSError" 1) }] }

/-- `OptionContainer.get_option`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionContainer_get_option_wrong1 : Refuted (getOption_only oW) (getOption (denyAll oW)) :=
  bad (getOption_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 3), ok (ob 5), yes] }

/-- `OptionContainer.get_option`: `_long_opt` in place of `_short_opt` -/
theorem opOptionContainer_get_option_wrong2 : Refuted (getOption_only oW) (getOption (swap "_short_opt" "_long_opt" oW)) :=
  bad (getOption_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 3), ok (ob 5), yes] }

/-- `OptionContainer.get_option`: the arguments of `_.get(_)` the other way round -/
theorem opOptionContainer_get_option_wrong3 : Refuted (getOption_only oW) (getOption (turn "_.get(_)" oW)) :=
  bad (getOption_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 3), ok (ob 5), yes] }

/-- `OptionContainer.get_option`: without `_.get(_)` -/
theorem opOptionContainer_get_option_wrong4 : Refuted (getOption_only oW) (getOption (skip "_.get(_)" oW)) :=
  bad (getOption_only oW), ((ob 0), (ob 2)), { tape := [ok (ob 3), ok (ob 5), yes] }

/-- `OptionContainer.get_option`: `_short_opt` in place of `_long_opt` -/
theorem opOptionContainer_get_option_wrong5 : Refuted (getOption_only oW) (getOption (swap "_long_opt" "_short_opt" oW)) :=
  bad (getOption_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 5), ok none_, ok (ob 4), ok none_] }

/-- `OptionContainer.has_option`: the opposite of what `_ in _` says -/
theorem opOptionContainer_has_option_wrong1 : Refuted (hasOption_only oW) (hasOption (deny "_ in _" oW)) :=
  bad (hasOption_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 0), yes] }

/-- `OptionContainer.has_option`: `_long_opt` in place of `_short_opt` -/
theorem opOptionContainer_has_option_wrong2 : Refuted (hasOption_only oW) (hasOption (swap "_short_opt" "_long_opt" oW)) :=
  bad (hasOption_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 0), yes] }

/-- `OptionContainer.has_option`: `_short_opt` in place of `_long_opt` -/
theorem opOptionContainer_has_option_wrong3 : Refuted (hasOption_only oW) (hasOption (swap "_long_opt" "_short_opt" oW)) :=
  bad (hasOption_only oW), ((ob 5), (ob 1)), { tape := [ok (ob 4), no, ok (ob 1), yes] }

/-- `OptionContainer.has_option`: does all of it twice -/
theorem opOptionContainer_has_option_wrong4 : Refuted (hasOption_only oW) (fun a => again ((hasOption oW) a)) :=
  bad (hasOption_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 0), yes] }

/-- `OptionContainer.remove_option`: `_short_opts` in place of `_short_opt` -/
theorem opOptionContainer_remove_option_wrong1 : Refuted (removeOption_only oW 200) (removeOption (swap "_short_opt" "_short_opts" oW) 200) :=
  bad (removeOption_only oW 200), ((ob 3), (ob 2)), { tape := [{ raise := some (errV "ValueError" 1) }] }

/-- `OptionContainer.remove_option`: the arguments of `_.get(_)` the other way round -/
theorem opOptionContainer_remove_option_wrong2 : Refuted (removeOption_only oW 200) (removeOption (turn "_.get(_)" oW) 200) :=
  bad (removeOption_only oW 200), ((ob 5), (ob 4)), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `OptionContainer.remove_option`: the text 'x' in place of 'no such option %r' -/
theorem opOptionContainer_remove_option_wrong3 : Refuted (removeOption_only oW 200) (removeOption (text' "no such option %r" "x" oW) 200) :=
  bad (removeOption_only oW 200), ((ob 0), (ob 1)), { tape := [ok (ob 4), ok none_, ok (ob 1), ok none_, ok (ob 4)] }

/-- `OptionContainer.remove_option`: without `_.get(_)` -/
theorem opOptionContainer_remove_option_wrong4 : Refuted (removeOption_only oW 200) (removeOption (skip "_.get(_)" oW) 200) :=
  bad (removeOption_only oW 200), ((ob 5), (ob 4)), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `OptionContainer.remove_option`: `_long_opts` in place of `_short_opts` -/
theorem opOptionContainer_remove_option_wrong5 : Refuted (removeOption_only oW 200) (removeOption (swap "_short_opts" "_long_opts" oW) 200) :=
  bad (removeOption_only oW 200), ((ob 0), (ob 1)), { tape := [ok (ob 5), ok (ob 4), { raise := some (errV "OSError" 2) }] }

/-- `OptionContainer.remove_option`: the arguments of `del _[_]` the other way round -/
theorem opOptionContainer_remove_option_wrong6 : Refuted (removeOption_only oW 200) (removeOption (turn "del _[_]" oW) 200) :=
  bad (removeOption_only oW 200), ((ob 0), (ob 3)), { tape := [ok (ob 5), ok (ob 4), ok (ob 1), ok (ob 3), { stop := false, o := (ob 0) }, ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `OptionContainer.format_option_help`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionContainer_format_option_help_wrong1 : Refuted (contOptionHelp_only oW 200) (contOptionHelp (denyAll oW) 200) :=
  bad (contOptionHelp_only oW 200), ((ob 5), (ob 2)), { tape := [ok (ob 3), no] }

/-- `OptionContainer.format_option_help`: `help` in place of `option_list` -/
theorem opOptionContainer_format_option_help_wrong2 : Refuted (contOptionHelp_only oW 200) (contOptionHelp (swap "option_list" "help" oW) 200) :=
  bad (contOptionHelp_only oW 200), ((ob 5), (ob 2)), { tape := [ok (ob 3), no] }

/-- `OptionContainer.format_option_help`: the arguments of `_.format_option(_)` the other way round -/
theorem opOptionContainer_format_option_help_wrong3 : Refuted (contOptionHelp_only oW 200) (contOptionHelp (turn "_.format_option(_)" oW) 200) :=
  bad (contOptionHelp_only oW 200), ((ob 2), (ob 5)), { tape := [ok (ob 3), yes, ok (ob 3), ok (ob 5), { stop := false, o := (ob 0) }, ok (ob 3), ok (ob 2), { stop := true }, ok (ob 2)] }

/-- `OptionContainer.format_option_help`: without `_.format_option(_)` -/
theorem opOptionContainer_format_option_help_wrong4 : Refuted (contOptionHelp_only oW 200) (contOptionHelp (skip "_.format_option(_)" oW) 200) :=
  bad (contOptionHelp_only oW 200), ((ob 2), (ob 5)), { tape := [ok (ob 3), yes, ok (ob 3), ok (ob 5), { stop := false, o := (ob 0) }, ok (ob 3), ok (ob 2), { stop := true }, ok (ob 2)] }

/-- `OptionContainer.format_option_help`: `option_list` in place of `help` -/
theorem opOptionContainer_format_option_help_wrong5 : Refuted (contOptionHelp_only oW 200) (contOptionHelp (swap "help" "option_list" oW) 200) :=
  bad (contOptionHelp_only oW 200), ((ob 2), (ob 5)), { tape := [ok (ob 3), yes, ok (ob 3), ok (ob 5), { stop := false, o := (ob 0) }, ok (ob 3), ok (ob 2), { stop := true }, ok (ob 2)] }

/-- `OptionContainer.format_option_help`: the arguments of `_.join(_)` the other way round -/
theorem opOptionContainer_format_option_help_wrong6 : Refuted (contOptionHelp_only oW 200) (contOptionHelp (turn "_.join(_)" oW) 200) :=
  bad (contOptionHelp_only oW 200), ((ob 3), (ob 1)), { tape := [ok (ob 0), yes, ok (ob 5), ok (ob 2), { stop := true }, ok (ob 4)] }

/-- `OptionContainer.format_description`: the arguments of `_.format_description(_)` the other way round -/
theorem opOptionContainer_format_description_wrong1 : Refuted (contFormatDescription_only oW) (contFormatDescription (turn "_.format_description(_)" oW)) :=
  bad (contFormatDescription_only oW), ((ob 1), (ob 5)), { tape := [ok (ob 1), ok (ob 2)] }

/-- `OptionContainer.format_description`: what `_.get_description()` is asked for in place of what it gives -/
theorem opOptionContainer_format_description_wrong2 : Refuted (contFormatDescription_only oW) (contFormatDescription (skip1 "_.get_description()" oW)) :=
  bad (contFormatDescription_only oW), ((ob 1), (ob 5)), { tape := [ok (ob 1), ok (ob 2)] }

/-- `OptionContainer.format_description`: without `_.get_description()` -/
theorem opOptionContainer_format_description_wrong3 : Refuted (contFormatDescription_only oW) (contFormatDescription (skip "_.get_description()" oW)) :=
  bad (contFormatDescription_only oW), ((ob 1), (ob 5)), { tape := [ok (ob 1), ok (ob 2)] }

/-- `OptionContainer.format_description`: without `_.format_description(_)` -/
theorem opOptionContainer_format_description_wrong4 : Refuted (contFormatDescription_only oW) (contFormatDescription (skip "_.format_description(_)" oW)) :=
  bad (contFormatDescription_only oW), ((ob 1), (ob 5)), { tape := [ok (ob 1), ok (ob 2)] }

/-- `OptionContainer.format_help`: a value that is true is taken for a false one, and the other way round -/
theorem opOptionContainer_format_help_wrong1 : Refuted (contFormatHelp_only oW) (contFormatHelp (denyAll oW)) :=
  bad (contFormatHelp_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 3), no, ok (ob 1), no, ok (ob 4)] }

/-- `OptionContainer.format_help`: `option_list` in place of `description` -/
theorem opOptionContainer_format_help_wrong2 : Refuted (contFormatHelp_only oW) (contFormatHelp (swap "description" "option_list" oW)) :=
  bad (contFormatHelp_only oW), ((ob 3), (ob 5)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionContainer.format_help`: the arguments of `_.join(_)` the other way round -/
theorem opOptionContainer_format_help_wrong3 : Refuted (contFormatHelp_only oW) (contFormatHelp (turn "_.join(_)" oW)) :=
  bad (contFormatHelp_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 3), no, ok (ob 1), no, ok (ob 4)] }

/-- `OptionContainer.format_help`: the text 'x' in place of '\n' -/
theorem opOptionContainer_format_help_wrong4 : Refuted (contFormatHelp_only oW) (contFormatHelp (text' "\n" "x" oW)) :=
  bad (contFormatHelp_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 3), no, ok (ob 1), no, ok (ob 4)] }

/-- `OptionContainer.format_help`: without `_.join(_)` -/
theorem opOptionContainer_format_help_wrong5 : Refuted (contFormatHelp_only oW) (contFormatHelp (skip "_.join(_)" oW)) :=
  bad (contFormatHelp_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 3), no, ok (ob 1), no, ok (ob 4)] }

/-- `OptionContainer.format_help`: `description` in place of `option_list` -/
theorem opOptionContainer_format_help_wrong6 : Refuted (contFormatHelp_only oW) (contFormatHelp (swap "option_list" "description" oW)) :=
  bad (contFormatHelp_only oW), ((ob 1), (ob 1)), { tape := [ok (ob 3), no, ok (ob 1), no, ok (ob 4)] }

/-- `OptionGroup.__init__`: `conflict_handler` in place of `option_class` -/
theorem opOptionGroup___init___wrong1 : Refuted (groupInit_only oW) (groupInit (swap "option_class" "conflict_handler" oW)) :=
  bad (groupInit_only oW), ((ob 0), (ob 3), (ob 2), (some none_)), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }] }

/-- `OptionGroup.__init__`: the arguments of `OptionContainer.__init__(_, _, _, _)` the other way round -/
theorem opOptionGroup___init___wrong2 : Refuted (groupInit_only oW) (groupInit (turn "OptionContainer.__init__(_, _, _, _)" oW)) :=
  bad (groupInit_only oW), ((ob 1), (ob 0), (ob 2), none), { tape := [ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 4)] }

/-- `OptionGroup.__init__`: `parser` is not set -/
theorem opOptionGroup___init___wrong3 : Refuted (groupInit_only oW) (groupInit (skip "parser" oW)) :=
  bad (groupInit_only oW), ((ob 2), (ob 2), (ob 4), (some none_)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionGroup.__init__`: `option_class` in place of `conflict_handler` -/
theorem opOptionGroup___init___wrong4 : Refuted (groupInit_only oW) (groupInit (swap "conflict_handler" "option_class" oW)) :=
  bad (groupInit_only oW), ((ob 1), (ob 0), (ob 2), none), { tape := [ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 4)] }

/-- `OptionGroup.__init__`: `title` is not set -/
theorem opOptionGroup___init___wrong5 : Refuted (groupInit_only oW) (groupInit (skip "title" oW)) :=
  bad (groupInit_only oW), ((ob 1), (ob 0), (ob 2), none), { tape := [ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 4)] }

/-- `OptionGroup.__init__`: `other` is set in place of `parser` -/
theorem opOptionGroup___init___wrong6 : Refuted (groupInit_only oW) (groupInit (swap "parser" "other" oW)) :=
  bad (groupInit_only oW), ((ob 2), (ob 2), (ob 4), (some none_)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionGroup._create_option_list`: `other` in place of `parser` -/
theorem opOptionGroup__create_option_list_wrong1 : Refuted (groupCreateList_only oW) (groupCreateList (swap "parser" "other" oW)) :=
  bad (groupCreateList_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 5), ok none_, ok (ob 1)] }

/-- `OptionGroup._create_option_list`: the arguments of `_._share_option_mappings(_)` the other way round -/
theorem opOptionGroup__create_option_list_wrong2 : Refuted (groupCreateList_only oW) (groupCreateList (turn "_._share_option_mappings(_)" oW)) :=
  bad (groupCreateList_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 5), ok none_, ok (ob 1)] }

/-- `OptionGroup._create_option_list`: `option_list` is not set -/
theorem opOptionGroup__create_option_list_wrong3 : Refuted (groupCreateList_only oW) (groupCreateList (skip "option_list" oW)) :=
  bad (groupCreateList_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 5), ok none_, ok (ob 1)] }

/-- `OptionGroup._create_option_list`: `other` is set in place of `option_list` -/
theorem opOptionGroup__create_option_list_wrong4 : Refuted (groupCreateList_only oW) (groupCreateList (swap "option_list" "other" oW)) :=
  bad (groupCreateList_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 5), ok none_, ok (ob 1)] }

/-- `OptionGroup._create_option_list`: without `[]` -/
theorem opOptionGroup__create_option_list_wrong5 : Refuted (groupCreateList_only oW) (groupCreateList (skip "[]" oW)) :=
  bad (groupCreateList_only oW), ((ob 0)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionGroup._create_option_list`: without `_._share_option_mappings(_)` -/
theorem opOptionGroup__create_option_list_wrong6 : Refuted (groupCreateList_only oW) (groupCreateList (skip "_._share_option_mappings(_)" oW)) :=
  bad (groupCreateList_only oW), ((ob 2)), { tape := [ok (ob 3), ok (ob 5), ok none_, ok (ob 1)] }

/-- `OptionGroup.set_title`: `other` is set in place of `title` -/
theorem opOptionGroup_set_title_wrong1 : Refuted (setTitle_only oW) (setTitle (swap "title" "other" oW)) :=
  bad (setTitle_only oW), ((ob 1), (ob 3)), { tape := [ok (ob 3)] }

/-- `OptionGroup.set_title`: `title` is not set -/
theorem opOptionGroup_set_title_wrong2 : Refuted (setTitle_only oW) (setTitle (skip "title" oW)) :=
  bad (setTitle_only oW), ((ob 1), (ob 3)), { tape := [ok (ob 3)] }

/-- `OptionGroup.set_title`: does all of it twice -/
theorem opOptionGroup_set_title_wrong3 : Refuted (setTitle_only oW) (fun a => again ((setTitle oW) a)) :=
  bad (setTitle_only oW), ((ob 1), (ob 3)), { tape := [ok (ob 3)] }

/-- `OptionGroup.set_title`: gives None where it has to raise -/
theorem opOptionGroup_set_title_wrong4 : Refuted (setTitle_only oW) (fun a => mute () ((setTitle oW) a)) :=
  bad (setTitle_only oW), ((ob 1), (ob 3)), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `OptionGroup.destroy`: what `OptionContainer.destroy(_)` is asked for in place of what it gives -/
theorem opOptionGroup_destroy_wrong1 : Refuted (groupDestroy_only oW) (groupDestroy (skip1 "OptionContainer.destroy(_)" oW)) :=
  bad (groupDestroy_only oW), ((ob 2)), { tape := [ok (ob 4), ok (ob 4)] }

/-- `OptionGroup.destroy`: without `OptionContainer.destroy(_)` -/
theorem opOptionGroup_destroy_wrong2 : Refuted (groupDestroy_only oW) (groupDestroy (skip "OptionContainer.destroy(_)" oW)) :=
  bad (groupDestroy_only oW), ((ob 2)), { tape := [ok (ob 4), ok (ob 4)] }

/-- `OptionGroup.destroy`: what `del _.option_list` is asked for in place of what it gives -/
theorem opOptionGroup_destroy_wrong3 : Refuted (groupDestroy_only oW) (groupDestroy (skip1 "del _.option_list" oW)) :=
  bad (groupDestroy_only oW), ((ob 2)), { tape := [ok (ob 4), ok (ob 4)] }

/-- `OptionGroup.destroy`: without `del _.option_list` -/
theorem opOptionGroup_destroy_wrong4 : Refuted (groupDestroy_only oW) (groupDestroy (skip "del _.option_list" oW)) :=
  bad (groupDestroy_only oW), ((ob 2)), { tape := [ok (ob 4), ok (ob 4)] }

/-- `OptionGroup.format_help`: `other` in place of `title` -/
theorem opOptionGroup_format_help_wrong1 : Refuted (groupFormatHelp_only oW) (groupFormatHelp (swap "title" "other" oW)) :=
  bad (groupFormatHelp_only oW), ((ob 5), (ob 3)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `OptionGroup.format_help`: the arguments of `_.format_heading(_)` the other way round -/
theorem opOptionGroup_format_help_wrong2 : Refuted (groupFormatHelp_only oW) (groupFormatHelp (turn "_.format_heading(_)" oW)) :=
  bad (groupFormatHelp_only oW), ((ob 1), (ob 2)), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `OptionGroup.format_help`: what `_.indent()` is asked for in place of what it gives -/
theorem opOptionGroup_format_help_wrong3 : Refuted (groupFormatHelp_only oW) (groupFormatHelp (skip1 "_.indent()" oW)) :=
  bad (groupFormatHelp_only oW), ((ob 5), (ob 3)), { tape := [ok (ob 1), ok (ob 0), { raise := some (errV "OSError" 0) }] }

/-- `OptionGroup.format_help`: without `_.format_heading(_)` -/
theorem opOptionGroup_format_help_wrong4 : Refuted (groupFormatHelp_only oW) (groupFormatHelp (skip "_.format_heading(_)" oW)) :=
  bad (groupFormatHelp_only oW), ((ob 1), (ob 2)), { tape := [ok (ob 0), { raise := some (errV "OSError" 1) }] }

/-- `OptionGroup.format_help`: the arguments of `OptionContainer.format_help(_, _)` the other way round -/
theorem opOptionGroup_format_help_wrong5 : Refuted (groupFormatHelp_only oW) (groupFormatHelp (turn "OptionContainer.format_help(_, _)" oW)) :=
  bad (groupFormatHelp_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 2), ok (ob 2), ok (ob 1), ok (ob 1), ok (ob 2), ok (ob 2)] }

/-- `OptionGroup.format_help`: what `_.dedent()` is asked for in place of what it gives -/
theorem opOptionGroup_format_help_wrong6 : Refuted (groupFormatHelp_only oW) (groupFormatHelp (skip1 "_.dedent()" oW)) :=
  bad (groupFormatHelp_only oW), ((ob 2), (ob 0)), { tape := [ok (ob 2), ok (ob 2), ok (ob 1), ok (ob 1), ok (ob 2), ok (ob 2)] }

/-- `OptionParser.__init__`: `other` in place of `formatter` -/
theorem opOptionParser___init___wrong1 : Refuted (parserInit_only oW) (parserInit (swap "formatter" "other" oW)) :=
  bad (parserInit_only oW), ((ob 1), ⟨(some (ob 5)), (some none_), (some (ob 2)), none, none, none, (some (ob 0)), none, none, (some (ob 1))⟩), { tape := [ok (ob 3), ok (ob 1), ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 0), ok (ob 5), { raise := some (errV "OSError" 0) }] }

/-- `OptionParser.__init__`: the arguments of `OptionContainer.__init__(_, _, _, _)` the other way round -/
theorem opOptionParser___init___wrong2 : Refuted (parserInit_only oW) (parserInit (turn "OptionContainer.__init__(_, _, _, _)" oW)) :=
  bad (parserInit_only oW), ((ob 2), ⟨(some none_), (some none_), none, (some none_), (some none_), (some none_), (some none_), (some none_), (some (ob 2)), none⟩), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `OptionParser.__init__`: the text 'x' in place of 'error' -/
theorem opOptionParser___init___wrong3 : Refuted (parserInit_only oW) (parserInit (text' "error" "x" oW)) :=
  bad (parserInit_only oW), ((ob 0), ⟨none, (some (ob 2)), (some none_), none, none, (some none_), (some (ob 5)), (some (ob 2)), (some (ob 5)), (some none_)⟩), { tape := [{ raise := some (errV "ValueError" 1) }] }

/-- `OptionParser.__init__`: what `_._init_parsing_state()` is asked for in place of what it gives -/
theorem opOptionParser___init___wrong4 : Refuted (parserInit_only oW) (parserInit (skip1 "_._init_parsing_state()" oW)) :=
  bad (parserInit_only oW), ((ob 3), ⟨(some (ob 0)), (some (ob 4)), (some (ob 0)), none, (some (ob 2)), (some none_), (some (ob 4)), (some (ob 2)), none, (some none_)⟩), { tape := [ok (ob 2), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 2), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 3), ok (ob 1)] }

/-- `OptionParser.__init__`: `prog` is not set -/
theorem opOptionParser___init___wrong5 : Refuted (parserInit_only oW) (parserInit (skip "prog" oW)) :=
  bad (parserInit_only oW), ((ob 1), ⟨(some none_), none, (some (ob 5)), none, none, (some (ob 3)), (some none_), (some none_), (some none_), (some (ob 3))⟩), { tape := [ok (ob 3), ok (ob 3), { raise := some (errV "ValueError" 2) }] }

/-- `OptionParser.__init__`: `other` is set in place of `prog` -/
theorem opOptionParser___init___wrong6 : Refuted (parserInit_only oW) (parserInit (swap "prog" "other" oW)) :=
  bad (parserInit_only oW), ((ob 1), ⟨(some none_), none, (some (ob 5)), none, none, (some (ob 3)), (some none_), (some none_), (some none_), (some (ob 3))⟩), { tape := [ok (ob 3), ok (ob 3), { raise := some (errV "ValueError" 2) }] }

/-- `OptionParser.destroy`: `other` in place of `option_groups` -/
theorem opOptionParser_destroy_wrong1 : Refuted (parserDestroy_only oW 200) (parserDestroy (swap "option_groups" "other" oW) 200) :=
  bad (parserDestroy_only oW 200), ((ob 4)), { tape := [ok (ob 2), ok (ob 2), { raise := some (errV "OSError" 0) }] }

/-- `OptionParser.destroy`: what `OptionContainer.destroy(_)` is asked for in place of what it gives -/
theorem opOptionParser_destroy_wrong2 : Refuted (parserDestroy_only oW 200) (parserDestroy (skip1 "OptionContainer.destroy(_)" oW) 200) :=
  bad (parserDestroy_only oW 200), ((ob 3)), { tape := [{ raise := some (errV "ValueError" 0) }] }

/-- `OptionParser.destroy`: without `OptionContainer.destroy(_)` -/
theorem opOptionParser_destroy_wrong3 : Refuted (parserDestroy_only oW 200) (parserDestroy (skip "OptionContainer.destroy(_)" oW) 200) :=
  bad (parserDestroy_only oW 200), ((ob 3)), { tape := [{ raise := some (errV "ValueError" 0) }] }

/-- `OptionParser.destroy`: what `_.destroy()` is asked for in place of what it gives -/
theorem opOptionParser_destroy_wrong4 : Refuted (parserDestroy_only oW 200) (parserDestroy (skip1 "_.destroy()" oW) 200) :=
  bad (parserDestroy_only oW 200), ((ob 4)), { tape := [ok (ob 0), ok (ob 5), ok (ob 2), { stop := false, o := (ob 1) }, { raise := some (errV "OSError" 0) }] }

/-- `OptionParser.destroy`: without `_.destroy()` -/
theorem opOptionParser_destroy_wrong5 : Refuted (parserDestroy_only oW 200) (parserDestroy (skip "_.destroy()" oW) 200) :=
  bad (parserDestroy_only oW 200), ((ob 4)), { tape := [ok (ob 0), ok (ob 5), ok (ob 2), { stop := false, o := (ob 1) }, { raise := some (errV "OSError" 0) }] }

/-- `OptionParser.destroy`: what `del _.option_list` is asked for in place of what it gives -/
theorem opOptionParser_destroy_wrong6 : Refuted (parserDestroy_only oW 200) (parserDestroy (skip1 "del _.option_list" oW) 200) :=
  bad (parserDestroy_only oW 200), ((ob 2)), { tape := [ok (ob 3), ok (ob 5), ok (ob 1), { stop := true }, ok (ob 2), ok (ob 1), ok (ob 5)] }
end PyLean.TextLibs.Op
