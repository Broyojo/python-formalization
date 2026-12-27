import PyLean.TextLibs.Op.Tape
import PyLean.TextLibs.Op.OptionSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/optparse.py that it is made of. -/

namespace PyLean.TextLibs.Op
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
/-- `Option.__init__`: `other` in place of `CHECK_METHODS` -/
theorem opOption___init___wrong1 : Refuted (optInit_only oW 200) (optInit (swap "CHECK_METHODS" "other" oW) 200) :=
  bad (optInit_only oW 200), ((ob 4), [], (ob 4)), { tape := [ok (ob 4), ok (ob 5), ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 4), ok (ob 4), ok (ob 3), ok (ob 0), { stop := true }] }

/-- `Option.__init__`: the arguments of `_._check_opt_strings(_)` the other way round -/
theorem opOption___init___wrong2 : Refuted (optInit_only oW 200) (optInit (turn "_._check_opt_strings(_)" oW) 200) :=
  bad (optInit_only oW 200), ((ob 3), [(ob 4)], (ob 4)), { tape := [ok (ob 5), ok (ob 5), ok (ob 5), ok (ob 1), { raise := some (errV "ValueError" 0) }] }

/-- `Option.__init__`: `_short_opts` is not set -/
theorem opOption___init___wrong3 : Refuted (optInit_only oW 200) (optInit (skip "_short_opts" oW) 200) :=
  bad (optInit_only oW 200), ((ob 1), [(ob 5), (ob 1)], (ob 4)), { tape := [ok (ob 2), { raise := some (errV "OSError" 2) }] }

/-- `Option.__init__`: `other` is set in place of `_short_opts` -/
theorem opOption___init___wrong4 : Refuted (optInit_only oW 200) (optInit (swap "_short_opts" "other" oW) 200) :=
  bad (optInit_only oW 200), ((ob 1), [(ob 5), (ob 1)], (ob 4)), { tape := [ok (ob 2), { raise := some (errV "OSError" 2) }] }

/-- `Option.__init__`: the arguments of `_._set_opt_strings(_)` the other way round -/
theorem opOption___init___wrong5 : Refuted (optInit_only oW 200) (optInit (turn "_._set_opt_strings(_)" oW) 200) :=
  bad (optInit_only oW 200), ((ob 1), [(ob 4)], (ob 4)), { tape := [ok (ob 2), ok (ob 3), ok (ob 4), ok (ob 2), ok (ob 3), { raise := some (errV "ValueError" 0) }] }

/-- `Option.__init__`: `_long_opts` is not set -/
theorem opOption___init___wrong6 : Refuted (optInit_only oW 200) (optInit (skip "_long_opts" oW) 200) :=
  bad (optInit_only oW 200), ((ob 2), [(ob 0)], (ob 4)), { tape := [ok (ob 3), ok (ob 5), ok (ob 0), { raise := some (errV "OSError" 0) }] }

/-- `Option._check_opt_strings`: a value that is true is taken for a false one, and the other way round -/
theorem opOption__check_opt_strings_wrong1 : Refuted (checkOptStrings_only oW 200) (checkOptStrings (denyAll oW) 200) :=
  bad (checkOptStrings_only oW 200), ((ob 0), (ob 3)), { tape := [ok (ob 5), { stop := false, o := (ob 4) }, yes, { stop := true }] }

/-- `Option._check_opt_strings`: the text 'x' in place of 'at least one option string must be supplied' -/
theorem opOption__check_opt_strings_wrong2 : Refuted (checkOptStrings_only oW 200) (checkOptStrings (text' "at least one option string must be supplied" "x" oW) 200) :=
  bad (checkOptStrings_only oW 200), ((ob 5), (ob 0)), { tape := [ok (ob 2), { stop := true }] }

/-- `Option._check_opt_strings`: RuntimeError in place of TypeError -/
theorem opOption__check_opt_strings_wrong3 : Refuted (checkOptStrings_only oW 200) (checkOptStrings (swap "TypeError" "RuntimeError" oW) 200) :=
  bad (checkOptStrings_only oW 200), ((ob 5), (ob 0)), { tape := [ok (ob 2), { stop := true }] }

/-- `Option._check_opt_strings`: does all of it twice -/
theorem opOption__check_opt_strings_wrong4 : Refuted (checkOptStrings_only oW 200) (fun a => again ((checkOptStrings oW 200) a)) :=
  bad (checkOptStrings_only oW 200), ((ob 0), (ob 3)), { tape := [ok (ob 5), { stop := false, o := (ob 4) }, yes, { stop := true }] }

/-- `Option._set_opt_strings`: the opposite of what `_ == _` says -/
theorem opOption__set_opt_strings_wrong1 : Refuted (setOptStrings_only oW 200) (setOptStrings (deny "_ == _" oW) 200) :=
  bad (setOptStrings_only oW 200), ((ob 3), (ob 4)), { tape := [ok (ob 0), { stop := false, o := (ob 2) }, is (2), is (2), ok (ob 2), no, ok (ob 5)] }

/-- `Option._set_opt_strings`: `_short_opts` in place of `_long_opts` -/
theorem opOption__set_opt_strings_wrong2 : Refuted (setOptStrings_only oW 200) (setOptStrings (swap "_long_opts" "_short_opts" oW) 200) :=
  bad (setOptStrings_only oW 200), ((ob 4), (ob 3)), { tape := [ok (ob 2), { stop := false, o := (ob 1) }, is (2), is (0), ok (ob 1), yes, ok (ob 5), yes, ok (ob 0), ok (ob 1), { stop := true }] }

/-- `Option._set_opt_strings`: the arguments of `_ % _` the other way round -/
theorem opOption__set_opt_strings_wrong3 : Refuted (setOptStrings_only oW 200) (setOptStrings (turn "_ % _" oW) 200) :=
  bad (setOptStrings_only oW 200), ((ob 3), (ob 4)), { tape := [ok (ob 1), { stop := false, o := (ob 0) }, is (1), ok (ob 4)] }

/-- `Option._set_opt_strings`: the text '-' in place of 'invalid option string %r: must be at least two characters long' -/
theorem opOption__set_opt_strings_wrong4 : Refuted (setOptStrings_only oW 200) (setOptStrings (text' "invalid option string %r: must be at least two characters long" "-" oW) 200) :=
  bad (setOptStrings_only oW 200), ((ob 3), (ob 4)), { tape := [ok (ob 1), { stop := false, o := (ob 0) }, is (1), ok (ob 4)] }

/-- `Option._set_opt_strings`: without `_ % _` -/
theorem opOption__set_opt_strings_wrong5 : Refuted (setOptStrings_only oW 200) (setOptStrings (skip "_ % _" oW) 200) :=
  bad (setOptStrings_only oW 200), ((ob 3), (ob 4)), { tape := [ok (ob 1), { stop := false, o := (ob 0) }, is (1), ok (ob 4)] }

/-- `Option._set_opt_strings`: the opposite of what `_ != _` says -/
theorem opOption__set_opt_strings_wrong6 : Refuted (setOptStrings_only oW 200) (setOptStrings (deny "_ != _" oW) 200) :=
  bad (setOptStrings_only oW 200), ((ob 5), (ob 2)), { tape := [ok (ob 1), { stop := false, o := (ob 0) }, is (3), is (2), ok (ob 1), yes, ok (ob 3), no, ok (ob 2)] }

/-- `Option._set_attrs`: the opposite of what `_ in _` says -/
theorem opOption__set_attrs_wrong1 : Refuted (setAttrs_only oW 200) (setAttrs (deny "_ in _" oW) 200) :=
  bad (setAttrs_only oW 200), ((ob 0), (ob 2)), { tape := [ok (ob 1), ok (ob 1), { stop := false, o := (ob 1) }, no, yes, ok (ob 1), { stop := true }, no] }

/-- `Option._set_attrs`: `other` in place of `ATTRS` -/
theorem opOption__set_attrs_wrong2 : Refuted (setAttrs_only oW 200) (setAttrs (swap "ATTRS" "other" oW) 200) :=
  bad (setAttrs_only oW 200), ((ob 5), (ob 4)), { tape := [ok (ob 1), ok (ob 5), { stop := true }, no] }

/-- `Option._set_attrs`: the arguments of `_[_]` the other way round -/
theorem opOption__set_attrs_wrong3 : Refuted (setAttrs_only oW 200) (setAttrs (turn "_[_]" oW) 200) :=
  bad (setAttrs_only oW 200), ((ob 4), (ob 5)), { tape := [ok (ob 1), ok (ob 1), { stop := false, o := (ob 1) }, yes, { raise := some (errV "OSError" 0) }] }

/-- `Option._set_attrs`: the text 'invalid keyword arguments: %s' in place of ', ' -/
theorem opOption__set_attrs_wrong4 : Refuted (setAttrs_only oW 200) (setAttrs (text' ", " "invalid keyword arguments: %s" oW) 200) :=
  bad (setAttrs_only oW 200), ((ob 4), (ob 4)), { tape := [ok (ob 2), ok (ob 0), { stop := true }, yes, ok (ob 4), ok (ob 1), ok (ob 4), ok (ob 0)] }

/-- `Option._set_attrs`: what `_.keys()` is asked for in place of what it gives -/
theorem opOption__set_attrs_wrong5 : Refuted (setAttrs_only oW 200) (setAttrs (skip1 "_.keys()" oW) 200) :=
  bad (setAttrs_only oW 200), ((ob 0), (ob 4)), { tape := [ok (ob 2), ok (ob 3), { stop := true }, yes, { raise := some (errV "OSError" 2) }] }

/-- `Option._set_attrs`: without `_[_]` -/
theorem opOption__set_attrs_wrong6 : Refuted (setAttrs_only oW 200) (setAttrs (skip "_[_]" oW) 200) :=
  bad (setAttrs_only oW 200), ((ob 4), (ob 5)), { tape := [ok (ob 1), ok (ob 1), { stop := false, o := (ob 1) }, yes, { raise := some (errV "OSError" 0) }] }

/-- `Option._check_action`: the opposite of what `_ in _` says -/
theorem opOption__check_action_wrong1 : Refuted (checkAction_only oW) (checkAction (deny "_ in _" oW)) :=
  bad (checkAction_only oW), ((ob 1)), { tape := [ok (ob 4), ok none_, ok (ob 2), yes] }

/-- `Option._check_action`: `ACTIONS` in place of `action` -/
theorem opOption__check_action_wrong2 : Refuted (checkAction_only oW) (checkAction (swap "action" "ACTIONS" oW)) :=
  bad (checkAction_only oW), ((ob 0)), { tape := [ok none_, ok (ob 5)] }

/-- `Option._check_action`: the arguments of `_ % _` the other way round -/
theorem opOption__check_action_wrong3 : Refuted (checkAction_only oW) (checkAction (turn "_ % _" oW)) :=
  bad (checkAction_only oW), ((ob 1)), { tape := [ok (ob 3), ok none_, ok (ob 5), no, ok none_, ok (ob 0)] }

/-- `Option._check_action`: the text 'invalid action: %r' in place of 'store' -/
theorem opOption__check_action_wrong4 : Refuted (checkAction_only oW) (checkAction (text' "store" "invalid action: %r" oW)) :=
  bad (checkAction_only oW), ((ob 0)), { tape := [ok none_, ok (ob 5)] }

/-- `Option._check_action`: `action` is not set -/
theorem opOption__check_action_wrong5 : Refuted (checkAction_only oW) (checkAction (skip "action" oW)) :=
  bad (checkAction_only oW), ((ob 0)), { tape := [ok none_, ok (ob 5)] }

/-- `Option._check_action`: `action` in place of `ACTIONS` -/
theorem opOption__check_action_wrong6 : Refuted (checkAction_only oW) (checkAction (swap "ACTIONS" "action" oW)) :=
  bad (checkAction_only oW), ((ob 1)), { tape := [ok (ob 4), ok none_, ok (ob 2), yes] }

/-- `Option._check_type`: the opposite of what `isinstance(_, type)` says -/
theorem opOption__check_type_wrong1 : Refuted (checkType_only oW) (checkType (deny "isinstance(_, type)" oW)) :=
  bad (checkType_only oW), ((ob 3)), { tape := [ok (ob 0), ok none_, yes, ok none_] }

/-- `Option._check_type`: `action` in place of `type` -/
theorem opOption__check_type_wrong2 : Refuted (checkType_only oW) (checkType (swap "type" "action" oW)) :=
  bad (checkType_only oW), ((ob 3)), { tape := [ok (ob 0), ok none_, yes, ok none_] }

/-- `Option._check_type`: the arguments of `_ % _` the other way round -/
theorem opOption__check_type_wrong3 : Refuted (checkType_only oW) (checkType (turn "_ % _" oW)) :=
  bad (checkType_only oW), ((ob 5)), { tape := [ok (ob 2), ok none_, no, ok none_, ok none_, ok (ob 4), no, ok none_, ok (ob 1)] }

/-- `Option._check_type`: the text 'string' in place of 'invalid option type: %r' -/
theorem opOption__check_type_wrong4 : Refuted (checkType_only oW) (checkType (text' "invalid option type: %r" "string" oW)) :=
  bad (checkType_only oW), ((ob 5)), { tape := [ok (ob 2), ok none_, no, ok none_, ok none_, ok (ob 4), no, ok none_, ok (ob 1)] }

/-- `Option._check_type`: `type` is not set -/
theorem opOption__check_type_wrong5 : Refuted (checkType_only oW) (checkType (skip "type" oW)) :=
  bad (checkType_only oW), ((ob 3)), { tape := [ok none_, ok none_, ok (ob 0), yes, ok none_, ok (ob 2)] }

/-- `Option._check_type`: the opposite of what `_ in _` says -/
theorem opOption__check_type_wrong6 : Refuted (checkType_only oW) (checkType (deny "_ in _" oW)) :=
  bad (checkType_only oW), ((ob 0)), { tape := [ok none_, ok none_, ok (ob 0), no] }

/-- `Option._check_choice`: the opposite of what `_ == _` says -/
theorem opOption__check_choice_wrong1 : Refuted (checkChoiceAttr_only oW) (checkChoiceAttr (deny "_ == _" oW)) :=
  bad (checkChoiceAttr_only oW), ((ob 1)), { tape := [ok none_, ok none_] }

/-- `Option._check_choice`: `choices` in place of `type` -/
theorem opOption__check_choice_wrong2 : Refuted (checkChoiceAttr_only oW) (checkChoiceAttr (swap "type" "choices" oW)) :=
  bad (checkChoiceAttr_only oW), ((ob 1)), { tape := [ok none_, ok none_] }

/-- `Option._check_choice`: the arguments of `_ % _` the other way round -/
theorem opOption__check_choice_wrong3 : Refuted (checkChoiceAttr_only oW) (checkChoiceAttr (turn "_ % _" oW)) :=
  bad (checkChoiceAttr_only oW), ((ob 4)), { tape := [ok none_, ok (ob 5), ok none_, ok (ob 5)] }

/-- `Option._check_choice`: the text 'must not supply choices for type %r' in place of 'choice' -/
theorem opOption__check_choice_wrong4 : Refuted (checkChoiceAttr_only oW) (checkChoiceAttr (text' "choice" "must not supply choices for type %r" oW)) :=
  bad (checkChoiceAttr_only oW), ((ob 5)), { tape := [ok (ob 3), yes, ok none_] }

/-- `Option._check_choice`: what `type(_)` is asked for in place of what it gives -/
theorem opOption__check_choice_wrong5 : Refuted (checkChoiceAttr_only oW) (checkChoiceAttr (skip1 "type(_)" oW)) :=
  bad (checkChoiceAttr_only oW), ((ob 0)), { tape := [ok (ob 0), yes, ok (ob 5), ok none_, no, ok none_, ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 1), ok (ob 0)] }

/-- `Option._check_choice`: without `_ % _` -/
theorem opOption__check_choice_wrong6 : Refuted (checkChoiceAttr_only oW) (checkChoiceAttr (skip "_ % _" oW)) :=
  bad (checkChoiceAttr_only oW), ((ob 4)), { tape := [ok none_, ok (ob 5), ok none_, ok (ob 5)] }

/-- `Option._check_dest`: the opposite of what `_ in _` says -/
theorem opOption__check_dest_wrong1 : Refuted (checkDest_only oW) (checkDest (deny "_ in _" oW)) :=
  bad (checkDest_only oW), ((ob 2)), { tape := [ok none_, ok (ob 5), yes, ok (ob 1)] }

/-- `Option._check_dest`: `STORE_ACTIONS` in place of `action` -/
theorem opOption__check_dest_wrong2 : Refuted (checkDest_only oW) (checkDest (swap "action" "STORE_ACTIONS" oW)) :=
  bad (checkDest_only oW), ((ob 0)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Option._check_dest`: the arguments of `_[_]` the other way round -/
theorem opOption__check_dest_wrong3 : Refuted (checkDest_only oW) (checkDest (turn "_[_]" oW)) :=
  bad (checkDest_only oW), ((ob 5)), { tape := [ok none_, ok (ob 0), yes, ok none_, ok (ob 0), no, ok (ob 5), ok (ob 2), ok (ob 5), ok (ob 2)] }

/-- `Option._check_dest`: the text '_' in place of '-' -/
theorem opOption__check_dest_wrong4 : Refuted (checkDest_only oW) (checkDest (text' "-" "_" oW)) :=
  bad (checkDest_only oW), ((ob 2)), { tape := [ok none_, ok (ob 5), yes, ok none_, ok (ob 3), yes, ok (ob 3), ok (ob 1), ok (ob 5), ok (ob 4), ok (ob 4)] }

/-- `Option._check_dest`: `dest` is not set -/
theorem opOption__check_dest_wrong5 : Refuted (checkDest_only oW) (checkDest (skip "dest" oW)) :=
  bad (checkDest_only oW), ((ob 5)), { tape := [ok none_, ok (ob 0), yes, ok none_, ok (ob 0), no, ok (ob 5), ok (ob 2), ok (ob 5), ok (ob 2)] }

/-- `Option._check_dest`: a value that is true is taken for a false one, and the other way round -/
theorem opOption__check_dest_wrong6 : Refuted (checkDest_only oW) (checkDest (denyAll oW)) :=
  bad (checkDest_only oW), ((ob 5)), { tape := [ok none_, ok (ob 0), yes, ok none_, ok (ob 0), no, ok (ob 5), ok (ob 2), ok (ob 5), ok (ob 2)] }

/-- `Option._check_const`: the opposite of what `_ in _` says -/
theorem opOption__check_const_wrong1 : Refuted (checkConst_only oW) (checkConst (deny "_ in _" oW)) :=
  bad (checkConst_only oW), ((ob 4)), { tape := [ok none_, ok (ob 4), yes] }

/-- `Option._check_const`: `CONST_ACTIONS` in place of `action` -/
theorem opOption__check_const_wrong2 : Refuted (checkConst_only oW) (checkConst (swap "action" "CONST_ACTIONS" oW)) :=
  bad (checkConst_only oW), ((ob 4)), { tape := [ok none_, ok (ob 4), yes] }

/-- `Option._check_const`: the arguments of `_ % _` the other way round -/
theorem opOption__check_const_wrong3 : Refuted (checkConst_only oW) (checkConst (turn "_ % _" oW)) :=
  bad (checkConst_only oW), ((ob 0)), { tape := [ok none_, ok (ob 0), no, ok (ob 1), ok none_, ok (ob 0)] }

/-- `Option._check_const`: the text 'x' in place of "'const' must not be supplied for action %r" -/
theorem opOption__check_const_wrong4 : Refuted (checkConst_only oW) (checkConst (text' "'const' must not be supplied for action %r" "x" oW)) :=
  bad (checkConst_only oW), ((ob 0)), { tape := [ok none_, ok (ob 0), no, ok (ob 1), ok none_, ok (ob 0)] }

/-- `Option._check_const`: without `_ % _` -/
theorem opOption__check_const_wrong5 : Refuted (checkConst_only oW) (checkConst (skip "_ % _" oW)) :=
  bad (checkConst_only oW), ((ob 0)), { tape := [ok none_, ok (ob 0), no, ok (ob 1), ok none_, ok (ob 0)] }

/-- `Option._check_const`: `const` in place of `CONST_ACTIONS` -/
theorem opOption__check_const_wrong6 : Refuted (checkConst_only oW) (checkConst (swap "CONST_ACTIONS" "const" oW)) :=
  bad (checkConst_only oW), ((ob 4)), { tape := [ok none_, ok (ob 4), yes] }

/-- `Option._check_nargs`: the opposite of what `_ in _` says -/
theorem opOption__check_nargs_wrong1 : Refuted (checkNargs_only oW) (checkNargs (deny "_ in _" oW)) :=
  bad (checkNargs_only oW), ((ob 1)), { tape := [ok none_, ok (ob 0), no, ok none_] }

/-- `Option._check_nargs`: `TYPED_ACTIONS` in place of `action` -/
theorem opOption__check_nargs_wrong2 : Refuted (checkNargs_only oW) (checkNargs (swap "action" "TYPED_ACTIONS" oW)) :=
  bad (checkNargs_only oW), ((ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Option._check_nargs`: the arguments of `_ % _` the other way round -/
theorem opOption__check_nargs_wrong3 : Refuted (checkNargs_only oW) (checkNargs (turn "_ % _" oW)) :=
  bad (checkNargs_only oW), ((ob 1)), { tape := [ok none_, ok (ob 1), no, ok (ob 5), ok none_, ok (ob 1)] }

/-- `Option._check_nargs`: the text 'x' in place of "'nargs' must not be supplied for action %r" -/
theorem opOption__check_nargs_wrong4 : Refuted (checkNargs_only oW) (checkNargs (text' "'nargs' must not be supplied for action %r" "x" oW)) :=
  bad (checkNargs_only oW), ((ob 1)), { tape := [ok none_, ok (ob 1), no, ok (ob 5), ok none_, ok (ob 1)] }

/-- `Option._check_nargs`: `nargs` is not set -/
theorem opOption__check_nargs_wrong5 : Refuted (checkNargs_only oW) (checkNargs (skip "nargs" oW)) :=
  bad (checkNargs_only oW), ((ob 3)), { tape := [ok none_, ok (ob 5), yes, ok none_, ok (ob 1)] }

/-- `Option._check_nargs`: `nargs` in place of `TYPED_ACTIONS` -/
theorem opOption__check_nargs_wrong6 : Refuted (checkNargs_only oW) (checkNargs (swap "TYPED_ACTIONS" "nargs" oW)) :=
  bad (checkNargs_only oW), ((ob 1)), { tape := [ok none_, ok (ob 0), no, ok none_] }

/-- `Option._check_callback`: the opposite of what `_ == _` says -/
theorem opOption__check_callback_wrong1 : Refuted (checkCallback_only oW) (checkCallback (deny "_ == _" oW)) :=
  bad (checkCallback_only oW), ((ob 1)), { tape := [ok none_, ok none_, ok (ob 5)] }

/-- `Option._check_callback`: `callback` in place of `action` -/
theorem opOption__check_callback_wrong2 : Refuted (checkCallback_only oW) (checkCallback (swap "action" "callback" oW)) :=
  bad (checkCallback_only oW), ((ob 1)), { tape := [ok none_, ok none_, ok (ob 5)] }

/-- `Option._check_callback`: the arguments of `_ % _` the other way round -/
theorem opOption__check_callback_wrong3 : Refuted (checkCallback_only oW) (checkCallback (turn "_ % _" oW)) :=
  bad (checkCallback_only oW), ((ob 5)), { tape := [ok none_, ok (ob 5), ok none_, ok (ob 5)] }

/-- `Option._check_callback`: the text 'callback supplied (%r) for non-callback option' in place of 'callback' -/
theorem opOption__check_callback_wrong4 : Refuted (checkCallback_only oW) (checkCallback (text' "callback" "callback supplied (%r) for non-callback option" oW)) :=
  bad (checkCallback_only oW), ((ob 1)), { tape := [ok (ob 5), no, ok none_, ok (ob 2)] }

/-- `Option._check_callback`: without `_ % _` -/
theorem opOption__check_callback_wrong5 : Refuted (checkCallback_only oW) (checkCallback (skip "_ % _" oW)) :=
  bad (checkCallback_only oW), ((ob 5)), { tape := [ok none_, ok (ob 5), ok none_, ok (ob 5)] }

/-- `Option._check_callback`: the opposite of what `callable(_)` says -/
theorem opOption__check_callback_wrong6 : Refuted (checkCallback_only oW) (checkCallback (deny "callable(_)" oW)) :=
  bad (checkCallback_only oW), ((ob 1)), { tape := [ok (ob 3), yes, ok none_, yes, ok none_, ok none_] }

/-- `Option.__str__`: `_long_opts` in place of `_short_opts` -/
theorem opOption___str___wrong1 : Refuted (optStr_only oW) (optStr (swap "_short_opts" "_long_opts" oW)) :=
  bad (optStr_only oW), ((ob 0)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Option.__str__`: the arguments of `_ + _` the other way round -/
theorem opOption___str___wrong2 : Refuted (optStr_only oW) (optStr (turn "_ + _" oW)) :=
  bad (optStr_only oW), ((ob 3)), { tape := [ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 4)] }

/-- `Option.__str__`: the text 'x' in place of '/' -/
theorem opOption___str___wrong3 : Refuted (optStr_only oW) (optStr (text' "/" "x" oW)) :=
  bad (optStr_only oW), ((ob 3)), { tape := [ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 4)] }

/-- `Option.__str__`: without `_ + _` -/
theorem opOption___str___wrong4 : Refuted (optStr_only oW) (optStr (skip "_ + _" oW)) :=
  bad (optStr_only oW), ((ob 3)), { tape := [ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 4)] }

/-- `Option.__str__`: `_short_opts` in place of `_long_opts` -/
theorem opOption___str___wrong5 : Refuted (optStr_only oW) (optStr (swap "_long_opts" "_short_opts" oW)) :=
  bad (optStr_only oW), ((ob 3)), { tape := [ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 4)] }

/-- `Option.__str__`: the arguments of `_.join(_)` the other way round -/
theorem opOption___str___wrong6 : Refuted (optStr_only oW) (optStr (turn "_.join(_)" oW)) :=
  bad (optStr_only oW), ((ob 3)), { tape := [ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 4)] }

/-- `Option.takes_value`: `other` in place of `type` -/
theorem opOption_takes_value_wrong1 : Refuted (takesValue_only oW) (takesValue (swap "type" "other" oW)) :=
  bad (takesValue_only oW), ((ob 2)), { tape := [ok none_] }

/-- `Option.takes_value`: None is not known as None -/
theorem opOption_takes_value_wrong2 : Refuted (takesValue_only oW) (takesValue (noNone oW)) :=
  bad (takesValue_only oW), ((ob 2)), { tape := [ok none_] }

/-- `Option.takes_value`: does all of it twice -/
theorem opOption_takes_value_wrong3 : Refuted (takesValue_only oW) (fun a => again ((takesValue oW) a)) :=
  bad (takesValue_only oW), ((ob 2)), { tape := [ok none_] }

/-- `Option.takes_value`: gives None in place of its value -/
theorem opOption_takes_value_wrong4 : Refuted (takesValue_only oW) (fun a => forget ((takesValue oW) a)) :=
  bad (takesValue_only oW), ((ob 2)), { tape := [ok none_] }

/-- `Option.get_opt_string`: a value that is true is taken for a false one, and the other way round -/
theorem opOption_get_opt_string_wrong1 : Refuted (getOptString_only oW) (getOptString (denyAll oW)) :=
  bad (getOptString_only oW), ((ob 5)), { tape := [ok (ob 3), yes, ok (ob 4), ok (ob 1)] }

/-- `Option.get_opt_string`: `_short_opts` in place of `_long_opts` -/
theorem opOption_get_opt_string_wrong2 : Refuted (getOptString_only oW) (getOptString (swap "_long_opts" "_short_opts" oW)) :=
  bad (getOptString_only oW), ((ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `Option.get_opt_string`: the arguments of `_[_]` the other way round -/
theorem opOption_get_opt_string_wrong3 : Refuted (getOptString_only oW) (getOptString (turn "_[_]" oW)) :=
  bad (getOptString_only oW), ((ob 5)), { tape := [ok (ob 3), yes, ok (ob 4), ok (ob 1)] }

/-- `Option.get_opt_string`: 1 in place of 0 -/
theorem opOption_get_opt_string_wrong4 : Refuted (getOptString_only oW) (getOptString (int' (0) (1) oW)) :=
  bad (getOptString_only oW), ((ob 5)), { tape := [ok (ob 3), yes, ok (ob 4), ok (ob 1)] }

/-- `Option.get_opt_string`: without `_[_]` -/
theorem opOption_get_opt_string_wrong5 : Refuted (getOptString_only oW) (getOptString (skip "_[_]" oW)) :=
  bad (getOptString_only oW), ((ob 5)), { tape := [ok (ob 3), yes, ok (ob 4), ok (ob 1)] }

/-- `Option.get_opt_string`: `_long_opts` in place of `_short_opts` -/
theorem opOption_get_opt_string_wrong6 : Refuted (getOptString_only oW) (getOptString (swap "_short_opts" "_long_opts" oW)) :=
  bad (getOptString_only oW), ((ob 0)), { tape := [ok (ob 1), no, ok (ob 2), ok (ob 2)] }

/-- `Option.check_value`: `type` in place of `TYPE_CHECKER` -/
theorem opOption_check_value_wrong1 : Refuted (checkValue_only oW) (checkValue (swap "TYPE_CHECKER" "type" oW)) :=
  bad (checkValue_only oW), ((ob 0), (ob 3), (ob 4)), { tape := [ok (ob 5), ok none_, ok none_] }

/-- `Option.check_value`: the arguments of `_.get(_)` the other way round -/
theorem opOption_check_value_wrong2 : Refuted (checkValue_only oW) (checkValue (turn "_.get(_)" oW)) :=
  bad (checkValue_only oW), ((ob 0), (ob 3), (ob 4)), { tape := [ok (ob 5), ok none_, ok none_] }

/-- `Option.check_value`: None is not known as None -/
theorem opOption_check_value_wrong3 : Refuted (checkValue_only oW) (checkValue (noNone oW)) :=
  bad (checkValue_only oW), ((ob 0), (ob 3), (ob 4)), { tape := [ok (ob 5), ok none_, ok none_] }

/-- `Option.check_value`: without `_.get(_)` -/
theorem opOption_check_value_wrong4 : Refuted (checkValue_only oW) (checkValue (skip "_.get(_)" oW)) :=
  bad (checkValue_only oW), ((ob 0), (ob 3), (ob 4)), { tape := [ok (ob 5), ok none_, ok none_] }

/-- `Option.check_value`: `TYPE_CHECKER` in place of `type` -/
theorem opOption_check_value_wrong5 : Refuted (checkValue_only oW) (checkValue (swap "type" "TYPE_CHECKER" oW)) :=
  bad (checkValue_only oW), ((ob 0), (ob 3), (ob 4)), { tape := [ok (ob 5), ok none_, ok none_] }

/-- `Option.check_value`: the arguments of `_(_, _, _)` the other way round -/
theorem opOption_check_value_wrong6 : Refuted (checkValue_only oW) (checkValue (turn "_(_, _, _)" oW)) :=
  bad (checkValue_only oW), ((ob 1), (ob 4), (ob 4)), { tape := [ok (ob 3), ok none_, ok (ob 5), ok (ob 4)] }

/-- `Option.convert_value`: the opposite of what `_ == _` says -/
theorem opOption_convert_value_wrong1 : Refuted (convertValue_only oW 200) (convertValue (deny "_ == _" oW) 200) :=
  bad (convertValue_only oW 200), ((ob 0), (ob 5), (ob 0)), { tape := [ok (ob 4), yes, ok (ob 5)] }

/-- `Option.convert_value`: `other` in place of `nargs` -/
theorem opOption_convert_value_wrong2 : Refuted (convertValue_only oW 200) (convertValue (swap "nargs" "other" oW) 200) :=
  bad (convertValue_only oW 200), ((ob 0), (ob 5), (ob 0)), { tape := [ok (ob 4), yes, ok (ob 5)] }

/-- `Option.convert_value`: the arguments of `_.check_value(_, _)` the other way round -/
theorem opOption_convert_value_wrong3 : Refuted (convertValue_only oW 200) (convertValue (turn "_.check_value(_, _)" oW) 200) :=
  bad (convertValue_only oW 200), ((ob 4), (ob 3), (ob 2)), { tape := [ok (ob 2), yes, ok (ob 1)] }

/-- `Option.convert_value`: 2 in place of 1 -/
theorem opOption_convert_value_wrong4 : Refuted (convertValue_only oW 200) (convertValue (int' (1) (2) oW) 200) :=
  bad (convertValue_only oW 200), ((ob 0), (ob 5), (ob 0)), { tape := [ok (ob 4), yes, ok (ob 5)] }

/-- `Option.convert_value`: None is not known as None -/
theorem opOption_convert_value_wrong5 : Refuted (convertValue_only oW 200) (convertValue (noNone oW) 200) :=
  bad (convertValue_only oW 200), ((ob 5), (ob 1), none_), { tape := [] }

/-- `Option.convert_value`: what `tuple(_)` is asked for in place of what it gives -/
theorem opOption_convert_value_wrong6 : Refuted (convertValue_only oW 200) (convertValue (skip1 "tuple(_)" oW) 200) :=
  bad (convertValue_only oW 200), ((ob 3), (ob 4), (ob 5)), { tape := [ok none_, ok (ob 4), { stop := true }, ok (ob 1)] }

/-- `Option.process`: `dest` in place of `action` -/
theorem opOption_process_wrong1 : Refuted (process_only oW) (process (swap "action" "dest" oW)) :=
  bad (process_only oW), ((ob 5), (ob 5), (ob 3), (ob 1), (ob 0)), { tape := [ok (ob 1), ok none_, ok none_, ok (ob 1)] }

/-- `Option.process`: the arguments of `_.convert_value(_, _)` the other way round -/
theorem opOption_process_wrong2 : Refuted (process_only oW) (process (turn "_.convert_value(_, _)" oW)) :=
  bad (process_only oW), ((ob 1), (ob 2), (ob 5), (ob 4), (ob 1)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Option.process`: without `_.convert_value(_, _)` -/
theorem opOption_process_wrong3 : Refuted (process_only oW) (process (skip "_.convert_value(_, _)" oW)) :=
  bad (process_only oW), ((ob 1), (ob 2), (ob 5), (ob 4), (ob 1)), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Option.process`: `action` in place of `dest` -/
theorem opOption_process_wrong4 : Refuted (process_only oW) (process (swap "dest" "action" oW)) :=
  bad (process_only oW), ((ob 5), (ob 5), (ob 3), (ob 1), (ob 0)), { tape := [ok (ob 1), ok none_, ok none_, ok (ob 1)] }

/-- `Option.process`: the arguments of `_.take_action(_, _, _, _, _, _)` the other way round -/
theorem opOption_process_wrong5 : Refuted (process_only oW) (process (turn "_.take_action(_, _, _, _, _, _)" oW)) :=
  bad (process_only oW), ((ob 5), (ob 5), (ob 3), (ob 1), (ob 0)), { tape := [ok (ob 1), ok none_, ok none_, ok (ob 1)] }

/-- `Option.process`: without `_.take_action(_, _, _, _, _, _)` -/
theorem opOption_process_wrong6 : Refuted (process_only oW) (process (skip "_.take_action(_, _, _, _, _, _)" oW)) :=
  bad (process_only oW), ((ob 5), (ob 5), (ob 3), (ob 1), (ob 0)), { tape := [ok (ob 1), ok none_, ok none_, ok (ob 1)] }

/-- `Option.take_action`: the opposite of what `_ == _` says -/
theorem opOption_take_action_wrong1 : Refuted (takeAction_only oW) (takeAction (deny "_ == _" oW)) :=
  bad (takeAction_only oW), ((ob 1), (ob 0), (ob 2), (ob 3), (ob 1), (ob 1), (ob 1)), { tape := [yes, ok (ob 0)] }

/-- `Option.take_action`: `callback_args` in place of `const` -/
theorem opOption_take_action_wrong2 : Refuted (takeAction_only oW) (takeAction (swap "const" "callback_args" oW)) :=
  bad (takeAction_only oW), ((ob 2), (ob 0), (ob 5), (ob 1), (ob 1), (ob 3), (ob 3)), { tape := [no, yes, ok none_, ok (ob 5)] }

/-- `Option.take_action`: the arguments of `setattr(_, _, _)` the other way round -/
theorem opOption_take_action_wrong3 : Refuted (takeAction_only oW) (takeAction (turn "setattr(_, _, _)" oW)) :=
  bad (takeAction_only oW), ((ob 0), (ob 2), (ob 5), (ob 2), (ob 5), (ob 1), (ob 5)), { tape := [yes, ok (ob 5)] }

/-- `Option.take_action`: the text 'store_const' in place of 'store' -/
theorem opOption_take_action_wrong4 : Refuted (takeAction_only oW) (takeAction (text' "store" "store_const" oW)) :=
  bad (takeAction_only oW), ((ob 1), (ob 0), (ob 2), (ob 3), (ob 1), (ob 1), (ob 1)), { tape := [yes, ok (ob 0)] }

/-- `Option.take_action`: what `_.print_help()` is asked for in place of what it gives -/
theorem opOption_take_action_wrong5 : Refuted (takeAction_only oW) (takeAction (skip1 "_.print_help()" oW)) :=
  bad (takeAction_only oW), ((ob 0), (ob 0), (ob 1), (ob 2), (ob 2), (ob 2), (ob 0)), { tape := [no, no, no, no, no, no, no, no, yes, ok (ob 4), ok (ob 1)] }

/-- `Option.take_action`: without `setattr(_, _, _)` -/
theorem opOption_take_action_wrong6 : Refuted (takeAction_only oW) (takeAction (skip "setattr(_, _, _)" oW)) :=
  bad (takeAction_only oW), ((ob 1), (ob 0), (ob 2), (ob 3), (ob 1), (ob 1), (ob 1)), { tape := [yes, ok (ob 0)] }

/-- `Values.__init__`: a value that is true is taken for a false one, and the other way round -/
theorem opValues___init___wrong1 : Refuted (valuesInit_only oW 200) (valuesInit (denyAll oW) 200) :=
  bad (valuesInit_only oW 200), ((ob 5), none), { tape := [] }

/-- `Values.__init__`: the arguments of `setattr(_, _, _)` the other way round -/
theorem opValues___init___wrong2 : Refuted (valuesInit_only oW 200) (valuesInit (turn "setattr(_, _, _)" oW) 200) :=
  bad (valuesInit_only oW 200), ((ob 4), (some (ob 3))), { tape := [yes, ok (ob 2), ok (ob 5), { stop := false, o := (tupV [(ob 0), (ob 1)]) }, ok (ob 4), { stop := true }] }

/-- `Values.__init__`: what `_.items()` is asked for in place of what it gives -/
theorem opValues___init___wrong3 : Refuted (valuesInit_only oW 200) (valuesInit (skip1 "_.items()" oW) 200) :=
  bad (valuesInit_only oW 200), ((ob 4), (some (ob 3))), { tape := [yes, ok (ob 4), ok (ob 3), { stop := true }] }

/-- `Values.__init__`: without `_.items()` -/
theorem opValues___init___wrong4 : Refuted (valuesInit_only oW 200) (valuesInit (skip "_.items()" oW) 200) :=
  bad (valuesInit_only oW 200), ((ob 4), (some (ob 3))), { tape := [yes, ok (ob 4), ok (ob 3), { stop := true }] }

/-- `Values.__init__`: without `setattr(_, _, _)` -/
theorem opValues___init___wrong5 : Refuted (valuesInit_only oW 200) (valuesInit (skip "setattr(_, _, _)" oW) 200) :=
  bad (valuesInit_only oW 200), ((ob 4), (some (ob 3))), { tape := [yes, ok (ob 2), ok (ob 5), { stop := false, o := (tupV [(ob 0), (ob 1)]) }, ok (ob 4), { stop := true }] }

/-- `Values.__str__`: `other` in place of `__dict__` -/
theorem opValues___str___wrong1 : Refuted (valuesStr_only oW) (valuesStr (swap "__dict__" "other" oW)) :=
  bad (valuesStr_only oW), ((ob 0)), { tape := [ok (ob 1), ok (ob 3)] }

/-- `Values.__str__`: what `str(_)` is asked for in place of what it gives -/
theorem opValues___str___wrong2 : Refuted (valuesStr_only oW) (valuesStr (skip1 "str(_)" oW)) :=
  bad (valuesStr_only oW), ((ob 0)), { tape := [ok (ob 1), ok (ob 3)] }

/-- `Values.__str__`: without `str(_)` -/
theorem opValues___str___wrong3 : Refuted (valuesStr_only oW) (valuesStr (skip "str(_)" oW)) :=
  bad (valuesStr_only oW), ((ob 0)), { tape := [ok (ob 1), ok (ob 3)] }

/-- `Values.__str__`: does all of it twice -/
theorem opValues___str___wrong4 : Refuted (valuesStr_only oW) (fun a => again ((valuesStr oW) a)) :=
  bad (valuesStr_only oW), ((ob 0)), { tape := [ok (ob 1), ok (ob 3)] }

/-- `Values.__eq__`: the opposite of what `isinstance(_, Values)` says -/
theorem opValues___eq___wrong1 : Refuted (valuesEq_only oW) (valuesEq (deny "isinstance(_, Values)" oW)) :=
  bad (valuesEq_only oW), ((ob 1), (ob 2)), { tape := [no, no] }

/-- `Values.__eq__`: `other` in place of `__dict__` -/
theorem opValues___eq___wrong2 : Refuted (valuesEq_only oW) (valuesEq (swap "__dict__" "other" oW)) :=
  bad (valuesEq_only oW), ((ob 0), (ob 3)), { tape := [no, yes, ok (ob 0), ok (ob 0)] }

/-- `Values.__eq__`: without `_ == _` -/
theorem opValues___eq___wrong3 : Refuted (valuesEq_only oW) (valuesEq (skip "_ == _" oW)) :=
  bad (valuesEq_only oW), ((ob 0), (ob 3)), { tape := [no, yes, ok (ob 0), ok (ob 0)] }

/-- `Values.__eq__`: the opposite of what `isinstance(_, dict)` says -/
theorem opValues___eq___wrong4 : Refuted (valuesEq_only oW) (valuesEq (deny "isinstance(_, dict)" oW)) :=
  bad (valuesEq_only oW), ((ob 1), (ob 2)), { tape := [no, no] }

/-- `Values._update_careful`: the opposite of what `_ in _` says -/
theorem opValues__update_careful_wrong1 : Refuted (updateCareful_only oW 200) (updateCareful (deny "_ in _" oW) 200) :=
  bad (updateCareful_only oW 200), ((ob 1), (ob 1)), { tape := [ok (ob 0), ok (ob 2), { stop := false, o := (ob 2) }, no, { stop := true }] }

/-- `Values._update_careful`: the arguments of `_[_]` the other way round -/
theorem opValues__update_careful_wrong2 : Refuted (updateCareful_only oW 200) (updateCareful (turn "_[_]" oW) 200) :=
  bad (updateCareful_only oW 200), ((ob 5), (ob 5)), { tape := [ok (ob 4), ok (ob 4), { stop := false, o := (ob 0) }, yes, ok none_, { stop := true }] }

/-- `Values._update_careful`: what `dir(_)` is asked for in place of what it gives -/
theorem opValues__update_careful_wrong3 : Refuted (updateCareful_only oW 200) (updateCareful (skip1 "dir(_)" oW) 200) :=
  bad (updateCareful_only oW 200), ((ob 3), (ob 2)), { tape := [ok (ob 5), ok (ob 3), { stop := true }] }

/-- `Values._update_careful`: without `dir(_)` -/
theorem opValues__update_careful_wrong4 : Refuted (updateCareful_only oW 200) (updateCareful (skip "dir(_)" oW) 200) :=
  bad (updateCareful_only oW 200), ((ob 3), (ob 2)), { tape := [ok (ob 5), ok (ob 3), { stop := true }] }

/-- `Values._update_careful`: the arguments of `setattr(_, _, _)` the other way round -/
theorem opValues__update_careful_wrong5 : Refuted (updateCareful_only oW 200) (updateCareful (turn "setattr(_, _, _)" oW) 200) :=
  bad (updateCareful_only oW 200), ((ob 1), (ob 5)), { tape := [ok (ob 0), ok (ob 5), { stop := false, o := (ob 4) }, yes, ok (ob 0), ok (ob 2), { stop := true }] }

/-- `Values._update_careful`: without `_[_]` -/
theorem opValues__update_careful_wrong6 : Refuted (updateCareful_only oW 200) (updateCareful (skip "_[_]" oW) 200) :=
  bad (updateCareful_only oW 200), ((ob 2), (ob 1)), { tape := [ok (ob 1), ok (ob 5), { stop := false, o := (ob 1) }, yes, ok none_, { stop := true }] }

/-- `Values._update_loose`: `other` in place of `__dict__` -/
theorem opValues__update_loose_wrong1 : Refuted (updateLoose_only oW) (updateLoose (swap "__dict__" "other" oW)) :=
  bad (updateLoose_only oW), ((ob 0), (ob 5)), { tape := [ok (ob 1), ok (ob 5)] }

/-- `Values._update_loose`: the arguments of `_.update(_)` the other way round -/
theorem opValues__update_loose_wrong2 : Refuted (updateLoose_only oW) (updateLoose (turn "_.update(_)" oW)) :=
  bad (updateLoose_only oW), ((ob 0), (ob 5)), { tape := [ok (ob 1), ok (ob 5)] }

/-- `Values._update_loose`: without `_.update(_)` -/
theorem opValues__update_loose_wrong3 : Refuted (updateLoose_only oW) (updateLoose (skip "_.update(_)" oW)) :=
  bad (updateLoose_only oW), ((ob 0), (ob 5)), { tape := [ok (ob 1), ok (ob 5)] }

/-- `Values._update_loose`: does all of it twice -/
theorem opValues__update_loose_wrong4 : Refuted (updateLoose_only oW) (fun a => again ((updateLoose oW) a)) :=
  bad (updateLoose_only oW), ((ob 0), (ob 5)), { tape := [ok (ob 1), ok (ob 5)] }

/-- `Values._update`: the opposite of what `_ == _` says -/
theorem opValues__update_wrong1 : Refuted (update_only oW) (update (deny "_ == _" oW)) :=
  bad (update_only oW), ((ob 2), (ob 3), (ob 5)), { tape := [yes, ok (ob 4)] }

/-- `Values._update`: the arguments of `_._update_loose(_)` the other way round -/
theorem opValues__update_wrong2 : Refuted (update_only oW) (update (turn "_._update_loose(_)" oW)) :=
  bad (update_only oW), ((ob 3), (ob 5), (ob 4)), { tape := [no, yes, ok (ob 0)] }

/-- `Values._update`: the text 'loose' in place of 'careful' -/
theorem opValues__update_wrong3 : Refuted (update_only oW) (update (text' "careful" "loose" oW)) :=
  bad (update_only oW), ((ob 2), (ob 3), (ob 5)), { tape := [yes, ok (ob 4)] }

/-- `Values._update`: without `_._update_loose(_)` -/
theorem opValues__update_wrong4 : Refuted (update_only oW) (update (skip "_._update_loose(_)" oW)) :=
  bad (update_only oW), ((ob 3), (ob 5), (ob 4)), { tape := [no, yes, ok (ob 0)] }

/-- `Values._update`: the arguments of `_ % _` the other way round -/
theorem opValues__update_wrong5 : Refuted (update_only oW) (update (turn "_ % _" oW)) :=
  bad (update_only oW), ((ob 3), (ob 2), (ob 4)), { tape := [no, no, ok (ob 1)] }

/-- `Values._update`: the text 'invalid update mode: %r' in place of 'loose' -/
theorem opValues__update_wrong6 : Refuted (update_only oW) (update (text' "loose" "invalid update mode: %r" oW)) :=
  bad (update_only oW), ((ob 3), (ob 5), (ob 4)), { tape := [no, yes, ok (ob 0)] }

/-- `Values.read_module`: the arguments of `_._update(_, _)` the other way round -/
theorem opValues_read_module_wrong1 : Refuted (readModule_only oW) (readModule (turn "_._update(_, _)" oW)) :=
  bad (readModule_only oW), ((ob 2), (ob 3), none), { tape := [ok (ob 5), ok (ob 2), ok (ob 0), ok (ob 1)] }

/-- `Values.read_module`: the text 'x' in place of 'careful' -/
theorem opValues_read_module_wrong2 : Refuted (readModule_only oW) (readModule (text' "careful" "x" oW)) :=
  bad (readModule_only oW), ((ob 2), (ob 3), none), { tape := [ok (ob 5), ok (ob 2), ok (ob 0), ok (ob 1)] }

/-- `Values.read_module`: what `__import__(_)` is asked for in place of what it gives -/
theorem opValues_read_module_wrong3 : Refuted (readModule_only oW) (readModule (skip1 "__import__(_)" oW)) :=
  bad (readModule_only oW), ((ob 4), (ob 5), none), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Values.read_module`: without `__import__(_)` -/
theorem opValues_read_module_wrong4 : Refuted (readModule_only oW) (readModule (skip "__import__(_)" oW)) :=
  bad (readModule_only oW), ((ob 4), (ob 5), none), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `Values.read_module`: what `sys.modules[_]` is asked for in place of what it gives -/
theorem opValues_read_module_wrong5 : Refuted (readModule_only oW) (readModule (skip1 "sys.modules[_]" oW)) :=
  bad (readModule_only oW), ((ob 2), (ob 3), none), { tape := [ok (ob 5), ok (ob 2), ok (ob 0), ok (ob 1)] }

/-- `Values.read_module`: without `sys.modules[_]` -/
theorem opValues_read_module_wrong6 : Refuted (readModule_only oW) (readModule (skip "sys.modules[_]" oW)) :=
  bad (readModule_only oW), ((ob 2), (ob 3), none), { tape := [ok (ob 5), ok (ob 2), ok (ob 0), ok (ob 1)] }

/-- `Values.read_file`: the arguments of `exec(_, _)` the other way round -/
theorem opValues_read_file_wrong1 : Refuted (readFile_only oW) (readFile (turn "exec(_, _)" oW)) :=
  bad (readFile_only oW), ((ob 5), (ob 4), none), { tape := [ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 2)] }

/-- `Values.read_file`: the text 'x' in place of 'careful' -/
theorem opValues_read_file_wrong2 : Refuted (readFile_only oW) (readFile (text' "careful" "x" oW)) :=
  bad (readFile_only oW), ((ob 5), (ob 4), none), { tape := [ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 2)] }

/-- `Values.read_file`: what `open(_)` is asked for in place of what it gives -/
theorem opValues_read_file_wrong3 : Refuted (readFile_only oW) (readFile (skip1 "open(_)" oW)) :=
  bad (readFile_only oW), ((ob 5), (ob 4), none), { tape := [ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 2)] }

/-- `Values.read_file`: without `{}` -/
theorem opValues_read_file_wrong4 : Refuted (readFile_only oW) (readFile (skip "{}" oW)) :=
  bad (readFile_only oW), ((ob 0), (ob 3), none), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `Values.read_file`: the arguments of `_._update(_, _)` the other way round -/
theorem opValues_read_file_wrong5 : Refuted (readFile_only oW) (readFile (turn "_._update(_, _)" oW)) :=
  bad (readFile_only oW), ((ob 5), (ob 4), none), { tape := [ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 2)] }

/-- `Values.read_file`: what `_.read()` is asked for in place of what it gives -/
theorem opValues_read_file_wrong6 : Refuted (readFile_only oW) (readFile (skip1 "_.read()" oW)) :=
  bad (readFile_only oW), ((ob 5), (ob 4), none), { tape := [ok (ob 0), ok (ob 4), ok (ob 2), ok (ob 4), ok (ob 2)] }

/-- `Values.ensure_value`: the opposite of what `hasattr(_, _)` says -/
theorem opValues_ensure_value_wrong1 : Refuted (ensureValue_only oW) (ensureValue (deny "hasattr(_, _)" oW)) :=
  bad (ensureValue_only oW), ((ob 0), (ob 5), (ob 4)), { tape := [yes, ok (ob 0), ok none_] }

/-- `Values.ensure_value`: the arguments of `getattr(_, _)` the other way round -/
theorem opValues_ensure_value_wrong2 : Refuted (ensureValue_only oW) (ensureValue (turn "getattr(_, _)" oW)) :=
  bad (ensureValue_only oW), ((ob 0), (ob 5), (ob 4)), { tape := [yes, ok (ob 0), ok none_] }

/-- `Values.ensure_value`: None is not known as None -/
theorem opValues_ensure_value_wrong3 : Refuted (ensureValue_only oW) (ensureValue (noNone oW)) :=
  bad (ensureValue_only oW), ((ob 0), (ob 1), (ob 5)), { tape := [yes, ok none_, ok (ob 1), ok none_] }

/-- `Values.ensure_value`: without `getattr(_, _)` -/
theorem opValues_ensure_value_wrong4 : Refuted (ensureValue_only oW) (ensureValue (skip "getattr(_, _)" oW)) :=
  bad (ensureValue_only oW), ((ob 0), (ob 5), (ob 4)), { tape := [yes, ok (ob 0), ok none_] }

/-- `Values.ensure_value`: the arguments of `setattr(_, _, _)` the other way round -/
theorem opValues_ensure_value_wrong5 : Refuted (ensureValue_only oW) (ensureValue (turn "setattr(_, _, _)" oW)) :=
  bad (ensureValue_only oW), ((ob 5), (ob 2), (ob 1)), { tape := [no, ok (ob 1), ok none_] }

/-- `Values.ensure_value`: without `setattr(_, _, _)` -/
theorem opValues_ensure_value_wrong6 : Refuted (ensureValue_only oW) (ensureValue (skip "setattr(_, _, _)" oW)) :=
  bad (ensureValue_only oW), ((ob 5), (ob 2), (ob 1)), { tape := [no, ok (ob 1), ok none_] }
end PyLean.TextLibs.Op
