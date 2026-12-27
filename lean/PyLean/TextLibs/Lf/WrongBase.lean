import PyLean.TextLibs.Lf.WrongDefs
import PyLean.TextLibs.Lf.Tape
import PyLean.TextLibs.Lf.FileSpec
import PyLean.TextLibs.Lf.DictSpec

/-! Wrong functions: none of them fulfils the statement of the function of Lib/logging/config.py that it is named after. -/

namespace PyLean.TextLibs.Lf
open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (gl)
open PyLean.TextLibs.Op (forget again mute none_)
open PyLean.CoreLibs.Cli (cs)

/-- `ConvertingMixin.convert_with_key` is not `storeAlways`. -/
theorem lfConvertingMixin_convert_with_key_wrong1 : Refuted (convertKey_only fW) (storeAlways fW) :=
  bad (convertKey_only fW), (ob 0, ob 5, ob 0, some (.at 1 [1])), { tape := [ok (ob 5), ok (ob 0)] }

/-- `ConvertingMixin.convert_with_key`: each truth is taken for its opposite -/
theorem lfConvertingMixin_convert_with_key_wrong2 : Refuted (convertKey_only fW) (convertKey (denyAll fW)) :=
  bad (convertKey_only fW), (ob 3, ob 0, ob 0, some (.at 1 [0])), { tape := [ok (ob 5), ok (ob 3), no] }

/-- `ConvertingMixin.convert_with_key`: without `type(_) in (ConvertingDict, ConvertingList, ConvertingTuple)`, as if it gave None, no or 0 -/
theorem lfConvertingMixin_convert_with_key_wrong3 : Refuted (convertKey_only fW) (convertKey (skip "type(_) in (ConvertingDict, ConvertingList, ConvertingTuple)" fW)) :=
  bad (convertKey_only fW), (ob 3, ob 0, ob 0, some (.at 1 [0])), { tape := [ok (ob 5), ok (ob 3), no] }

/-- `ConvertingMixin.convert_with_key`: `key` is not set -/
theorem lfConvertingMixin_convert_with_key_wrong4 : Refuted (convertKey_only fW) (convertKey (skip "key" fW)) :=
  bad (convertKey_only fW), (ob 0, ob 2, ob 4, some (.at 1 [0])), { tape := [ok (ob 1), ok (ob 0), yes, ok (ob 0), ok (ob 3)] }

/-- `ConvertingMixin.convert`: the opposite of what `type(_) in (ConvertingDict, ConvertingList, ConvertingTuple)` says -/
theorem lfConvertingMixin_convert_wrong1 : Refuted (convertIn_only fW) (convertIn (deny "type(_) in (ConvertingDict, ConvertingList, ConvertingTuple)" fW)) :=
  bad (convertIn_only fW), (ob 1, ob 1), { tape := [ok (ob 4), ok (ob 3), no] }

/-- `ConvertingMixin.convert`: without `_.convert(_)`, as if it gave None, no or 0 -/
theorem lfConvertingMixin_convert_wrong2 : Refuted (convertIn_only fW) (convertIn (skip "_.convert(_)" fW)) :=
  bad (convertIn_only fW), (ob 3, ob 4), { tape := [ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `ConvertingMixin.convert`: `parent` is not set -/
theorem lfConvertingMixin_convert_wrong3 : Refuted (convertIn_only fW) (convertIn (skip "parent" fW)) :=
  bad (convertIn_only fW), (ob 5, ob 3), { tape := [ok (ob 2), ok (ob 2), yes, ok (ob 2)] }

/-- `ConvertingMixin.convert`: the attribute `parent` has another name -/
theorem lfConvertingMixin_convert_wrong4 : Refuted (convertIn_only fW) (convertIn (swap "parent" "other" fW)) :=
  bad (convertIn_only fW), (ob 5, ob 3), { tape := [ok (ob 2), ok (ob 2), yes, ok (ob 2)] }

/-- `ConvertingDict.__getitem__`: without `_.convert_with_key(_, _)`, as if it gave None, no or 0 -/
theorem lfConvertingDict___getitem___wrong1 : Refuted (itemOf_only fW "dict.__getitem__(_, _)") (itemOf (skip "_.convert_with_key(_, _)" fW) "dict.__getitem__(_, _)") :=
  bad (itemOf_only fW "dict.__getitem__(_, _)"), (ob 2, ob 0), { tape := [ok (ob 4), { raise := some (errV "OSError" 2) }] }

/-- `ConvertingDict.__getitem__`: the arguments of `dict.__getitem__(_, _)` the other way round -/
theorem lfConvertingDict___getitem___wrong2 : Refuted (itemOf_only fW "dict.__getitem__(_, _)") (itemOf (turn "dict.__getitem__(_, _)" fW) "dict.__getitem__(_, _)") :=
  bad (itemOf_only fW "dict.__getitem__(_, _)"), (ob 5, ob 1), { tape := [{ raise := some (errV "ValueError" 2) }] }

/-- `ConvertingDict.__getitem__`: None in place of its value -/
theorem lfConvertingDict___getitem___wrong3 : Refuted (itemOf_only fW "dict.__getitem__(_, _)") (fun a => forget (itemOf fW "dict.__getitem__(_, _)" a)) :=
  bad (itemOf_only fW "dict.__getitem__(_, _)"), (ob 2, ob 1), { tape := [ok (ob 1), ok (ob 5)] }

/-- `ConvertingDict.__getitem__`: all of it twice -/
theorem lfConvertingDict___getitem___wrong4 : Refuted (itemOf_only fW "dict.__getitem__(_, _)") (fun a => again (itemOf fW "dict.__getitem__(_, _)" a)) :=
  bad (itemOf_only fW "dict.__getitem__(_, _)"), (ob 2, ob 1), { tape := [ok (ob 1), ok (ob 5)] }

/-- `ConvertingDict.get` is not `getPlain`. -/
theorem lfConvertingDict_get_wrong1 : Refuted (dictGet_only fW) (getPlain fW) :=
  bad (dictGet_only fW), (ob 4, ob 4, some none_), { tape := [{}, ok (ob 5)] }

/-- `ConvertingDict.get`: None is not known as None -/
theorem lfConvertingDict_get_wrong2 : Refuted (dictGet_only fW) (dictGet (noNone fW)) :=
  bad (dictGet_only fW), (ob 5, ob 2, none), { tape := [{ raise := some (errV "ValueError" 1) }] }

/-- `ConvertingDict.get`: without `dict.get(_, _, _)`, as if it gave None, no or 0 -/
theorem lfConvertingDict_get_wrong3 : Refuted (dictGet_only fW) (dictGet (skip "dict.get(_, _, _)" fW)) :=
  bad (dictGet_only fW), (ob 0, ob 0, some none_), { tape := [{ raise := some (errV "KeyboardInterrupt" 0) }] }

/-- `ConvertingDict.get`: the arguments of `_.convert_with_key(_, _)` the other way round -/
theorem lfConvertingDict_get_wrong4 : Refuted (dictGet_only fW) (dictGet (turn "_.convert_with_key(_, _)" fW)) :=
  bad (dictGet_only fW), (ob 2, ob 0, some none_), { tape := [ok (ob 4), ok (ob 3)] }

/-- `ConvertingDict.pop` is not `popStores`. -/
theorem lfConvertingDict_pop_wrong1 : Refuted (dictPop_only fW) (popStores fW) :=
  bad (dictPop_only fW), (ob 3, ob 1, some none_), { tape := [ok (ob 1), ok (ob 0)] }

/-- `ConvertingDict.pop`: None is not known as None -/
theorem lfConvertingDict_pop_wrong2 : Refuted (dictPop_only fW) (dictPop (noNone fW)) :=
  bad (dictPop_only fW), (ob 3, ob 3, none), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `ConvertingDict.pop`: without `_.convert_with_key(_, _, replace=_)`, as if it gave None, no or 0 -/
theorem lfConvertingDict_pop_wrong3 : Refuted (dictPop_only fW) (dictPop (skip "_.convert_with_key(_, _, replace=_)" fW)) :=
  bad (dictPop_only fW), (ob 3, ob 1, some none_), { tape := [ok (ob 1), ok (ob 0)] }

/-- `ConvertingDict.pop`: the arguments of `dict.pop(_, _, _)` the other way round -/
theorem lfConvertingDict_pop_wrong4 : Refuted (dictPop_only fW) (dictPop (turn "dict.pop(_, _, _)" fW)) :=
  bad (dictPop_only fW), (ob 0, ob 1, some none_), { tape := [{ raise := some (errV "OSError" 2) }] }

/-- `ConvertingList.__getitem__`: without `_.convert_with_key(_, _)`, as if it gave None, no or 0 -/
theorem lfConvertingList___getitem___wrong1 : Refuted (itemOf_only fW "list.__getitem__(_, _)") (itemOf (skip "_.convert_with_key(_, _)" fW) "list.__getitem__(_, _)") :=
  bad (itemOf_only fW "list.__getitem__(_, _)"), (ob 0, ob 1), { tape := [ok (ob 2), ok (ob 1)] }

/-- `ConvertingList.__getitem__`: the arguments of `list.__getitem__(_, _)` the other way round -/
theorem lfConvertingList___getitem___wrong2 : Refuted (itemOf_only fW "list.__getitem__(_, _)") (itemOf (turn "list.__getitem__(_, _)" fW) "list.__getitem__(_, _)") :=
  bad (itemOf_only fW "list.__getitem__(_, _)"), (ob 5, ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `ConvertingList.__getitem__`: None in place of its value -/
theorem lfConvertingList___getitem___wrong3 : Refuted (itemOf_only fW "list.__getitem__(_, _)") (fun a => forget (itemOf fW "list.__getitem__(_, _)" a)) :=
  bad (itemOf_only fW "list.__getitem__(_, _)"), (ob 0, ob 1), { tape := [ok (ob 2), ok (ob 1)] }

/-- `ConvertingList.__getitem__`: all of it twice -/
theorem lfConvertingList___getitem___wrong4 : Refuted (itemOf_only fW "list.__getitem__(_, _)") (fun a => again (itemOf fW "list.__getitem__(_, _)" a)) :=
  bad (itemOf_only fW "list.__getitem__(_, _)"), (ob 0, ob 1), { tape := [ok (ob 2), ok (ob 1)] }

/-- `ConvertingList.pop`: without `list.pop(_, _)`, as if it gave None, no or 0 -/
theorem lfConvertingList_pop_wrong1 : Refuted (listPop_only fW) (listPop (skip "list.pop(_, _)" fW)) :=
  bad (listPop_only fW), (ob 4, some none_), { tape := [{ raise := some (errV "OSError" 1) }] }

/-- `ConvertingList.pop`: the arguments of `_.convert(_)` the other way round -/
theorem lfConvertingList_pop_wrong2 : Refuted (listPop_only fW) (listPop (turn "_.convert(_)" fW)) :=
  bad (listPop_only fW), (ob 4, some none_), { tape := [ok (ob 0), ok (ob 0)] }

/-- `ConvertingList.pop`: None in place of its value -/
theorem lfConvertingList_pop_wrong3 : Refuted (listPop_only fW) (fun a => forget (listPop fW a)) :=
  bad (listPop_only fW), (ob 2, some none_), { tape := [ok (ob 2), ok (ob 2)] }

/-- `ConvertingList.pop`: all of it twice -/
theorem lfConvertingList_pop_wrong4 : Refuted (listPop_only fW) (fun a => again (listPop fW a)) :=
  bad (listPop_only fW), (ob 2, some none_), { tape := [ok (ob 2), ok (ob 2)] }

/-- `ConvertingTuple.__getitem__`: without `_.convert_with_key(_, _, replace=_)`, as if it gave None, no or 0 -/
theorem lfConvertingTuple___getitem___wrong1 : Refuted (tupleItem_only fW) (tupleItem (skip "_.convert_with_key(_, _, replace=_)" fW)) :=
  bad (tupleItem_only fW), (ob 0, ob 1), { tape := [ok (ob 4), ok (ob 3)] }

/-- `ConvertingTuple.__getitem__`: the arguments of `tuple.__getitem__(_, _)` the other way round -/
theorem lfConvertingTuple___getitem___wrong2 : Refuted (tupleItem_only fW) (tupleItem (turn "tuple.__getitem__(_, _)" fW)) :=
  bad (tupleItem_only fW), (ob 3, ob 4), { tape := [{ raise := some (errV "OSError" 0) }] }

/-- `ConvertingTuple.__getitem__`: None in place of its value -/
theorem lfConvertingTuple___getitem___wrong3 : Refuted (tupleItem_only fW) (fun a => forget (tupleItem fW a)) :=
  bad (tupleItem_only fW), (ob 0, ob 1), { tape := [ok (ob 4), ok (ob 3)] }

/-- `ConvertingTuple.__getitem__`: all of it twice -/
theorem lfConvertingTuple___getitem___wrong4 : Refuted (tupleItem_only fW) (fun a => again (tupleItem fW a)) :=
  bad (tupleItem_only fW), (ob 0, ob 1), { tape := [ok (ob 4), ok (ob 3)] }

/-- `BaseConfigurator.__init__`: without `ConvertingDict(_)`, as if it gave None, no or 0 -/
theorem lfBaseConfigurator___init___wrong1 : Refuted (confInit_only fW) (confInit (skip "ConvertingDict(_)" fW)) :=
  bad (confInit_only fW), (ob 4, ob 2), { tape := [{ raise := some (errV "ValueError" 0) }] }

/-- `BaseConfigurator.__init__`: `config` is not set -/
theorem lfBaseConfigurator___init___wrong2 : Refuted (confInit_only fW) (confInit (skip "config" fW)) :=
  bad (confInit_only fW), (ob 1, ob 3), { tape := [ok (ob 4), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `BaseConfigurator.__init__`: the attribute `config` has another name -/
theorem lfBaseConfigurator___init___wrong3 : Refuted (confInit_only fW) (confInit (swap "config" "other" fW)) :=
  bad (confInit_only fW), (ob 1, ob 3), { tape := [ok (ob 4), { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `BaseConfigurator.__init__`: all of it twice -/
theorem lfBaseConfigurator___init___wrong4 : Refuted (confInit_only fW) (fun a => again (confInit fW a)) :=
  bad (confInit_only fW), (ob 4, ob 2), { tape := [ok (ob 5), ok (ob 5), ok (ob 4), ok (ob 2)] }

/-- `BaseConfigurator.resolve` is not `resolveBare`. -/
theorem lfBaseConfigurator_resolve_wrong1 : Refuted (resolve_only fW fuel) (resolveBare fW fuel) :=
  bad (resolve_only fW fuel), (ob 4, ob 5), { tape := [ok (ob 2), ok (ob 5), { raise := some (errV "ImportError" 1) }, { t := cs "b/c" }, { t := cs "b/c" }, ok (ob 4)] }

/-- `BaseConfigurator.resolve`: `_ - _` in place of `_ + _` -/
theorem lfBaseConfigurator_resolve_wrong2 : Refuted (resolve_only fW fuel) (resolve (swap "_ + _" "_ - _" fW) fuel) :=
  bad (resolve_only fW fuel), (ob 0, ob 0), { tape := [ok (ob 1), ok (ob 2), ok (ob 1), ok (ob 1), { stop := false, o := ob 2 }, { raise := some (errV "OSError" 2) }] }

/-- `BaseConfigurator.resolve`: no `except ImportError` -/
theorem lfBaseConfigurator_resolve_wrong3 : Refuted (resolve_only fW fuel) (resolve (lose "ImportError" fW) fuel) :=
  bad (resolve_only fW fuel), (ob 4, ob 5), { tape := [ok (ob 2), ok (ob 5), { raise := some (errV "ImportError" 1) }, { t := cs "b/c" }, { t := cs "b/c" }, ok (ob 4)] }

/-- `BaseConfigurator.resolve`: without `_.importer(_)`, as if it gave None, no or 0 -/
theorem lfBaseConfigurator_resolve_wrong4 : Refuted (resolve_only fW fuel) (resolve (skip "_.importer(_)" fW) fuel) :=
  bad (resolve_only fW fuel), (ob 1, ob 4), { tape := [ok (ob 1), ok (ob 3), { raise := some (errV "OSError" 1) }] }

/-- `BaseConfigurator.ext_convert`: without `_.resolve(_)`, as if it gave None, no or 0 -/
theorem lfBaseConfigurator_ext_convert_wrong1 : Refuted (extConvert_only fW) (extConvert (skip "_.resolve(_)" fW)) :=
  bad (extConvert_only fW), (ob 2, ob 3), { tape := [ok (ob 2)] }

/-- `BaseConfigurator.ext_convert`: the arguments of `_.resolve(_)` the other way round -/
theorem lfBaseConfigurator_ext_convert_wrong2 : Refuted (extConvert_only fW) (extConvert (turn "_.resolve(_)" fW)) :=
  bad (extConvert_only fW), (ob 2, ob 3), { tape := [ok (ob 2)] }

/-- `BaseConfigurator.ext_convert`: None in place of its value -/
theorem lfBaseConfigurator_ext_convert_wrong3 : Refuted (extConvert_only fW) (fun a => forget (extConvert fW a)) :=
  bad (extConvert_only fW), (ob 2, ob 3), { tape := [ok (ob 2)] }

/-- `BaseConfigurator.ext_convert`: all of it twice -/
theorem lfBaseConfigurator_ext_convert_wrong4 : Refuted (extConvert_only fW) (fun a => again (extConvert fW a)) :=
  bad (extConvert_only fW), (ob 2, ob 3), { tape := [ok (ob 2)] }

/-- `BaseConfigurator.cfg_convert` is not `firstWord`. -/
theorem lfBaseConfigurator_cfg_convert_wrong1 : Refuted (cfgConvert_only fW fuel) (firstWord fW) :=
  bad (cfgConvert_only fW fuel), (ob 3, ob 3), { tape := [ok (ob 4), ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 2), no] }

/-- `BaseConfigurator.cfg_convert`: each truth is taken for its opposite -/
theorem lfBaseConfigurator_cfg_convert_wrong2 : Refuted (cfgConvert_only fW fuel) (cfgConvert (denyAll fW) fuel) :=
  bad (cfgConvert_only fW fuel), (ob 3, ob 3), { tape := [ok (ob 4), ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 2), no] }

/-- `BaseConfigurator.cfg_convert`: None is not known as None -/
theorem lfBaseConfigurator_cfg_convert_wrong3 : Refuted (cfgConvert_only fW fuel) (cfgConvert (noNone fW) fuel) :=
  bad (cfgConvert_only fW fuel), (ob 2, ob 0), { tape := [ok (ob 4), {}, ok (ob 5)] }

/-- `BaseConfigurator.cfg_convert`: without `_.groups()`, as if it gave None, no or 0 -/
theorem lfBaseConfigurator_cfg_convert_wrong4 : Refuted (cfgConvert_only fW fuel) (cfgConvert (skip "_.groups()" fW) fuel) :=
  bad (cfgConvert_only fW fuel), (ob 2, ob 0), { tape := [ok (ob 2), ok (ob 1), ok (ob 1), ok (ob 0), ok (ob 1), { raise := some (errV "TypeError" 2) }] }

/-- `BaseConfigurator.convert` is not `convertBoxes`. -/
theorem lfBaseConfigurator_convert_wrong1 : Refuted (convert_only fW) (convertBoxes fW) :=
  bad (convert_only fW), (ob 5, ob 2), { tape := [yes, yes, yes, no] }

/-- `BaseConfigurator.convert`: the opposite of what `isinstance(_, str)` says -/
theorem lfBaseConfigurator_convert_wrong2 : Refuted (convert_only fW) (convert (deny "isinstance(_, str)" fW)) :=
  bad (convert_only fW), (ob 5, ob 2), { tape := [yes, yes, yes, no] }

/-- `BaseConfigurator.convert`: None is not known as None -/
theorem lfBaseConfigurator_convert_wrong3 : Refuted (convert_only fW) (convert (noNone fW)) :=
  bad (convert_only fW), (ob 3, ob 5), { tape := [yes, yes, yes, yes, ok (ob 1), ok (ob 0), yes, ok (ob 4), ok (ob 1), ok (ob 4), ok (ob 4), no] }

/-- `BaseConfigurator.convert`: without `isinstance(_, ConvertingList)`, as if it gave None, no or 0 -/
theorem lfBaseConfigurator_convert_wrong4 : Refuted (convert_only fW) (convert (skip "isinstance(_, ConvertingList)" fW)) :=
  bad (convert_only fW), (ob 2, ob 1), { tape := [yes, { raise := some (errV "KeyboardInterrupt" 1) }] }

/-- `BaseConfigurator.configure_custom` is not `customBare`. -/
theorem lfBaseConfigurator_configure_custom_wrong1 : Refuted (custom_only fW fuel) (customBare fW fuel) :=
  bad (custom_only fW fuel), (ob 0, ob 2), { tape := [ok (ob 4), yes, ok (ob 2), ok (ob 5), {}, ok (ob 3), {}] }

/-- `BaseConfigurator.configure_custom`: `_ == _` in place of `_ != _` -/
theorem lfBaseConfigurator_configure_custom_wrong2 : Refuted (custom_only fW fuel) (custom (swap "_ != _" "_ == _" fW) fuel) :=
  bad (custom_only fW fuel), (ob 5, ob 2), { tape := [ok (ob 1), yes, ok (ob 0), ok (ob 2), { stop := false, o := tx "." }, { raise := some (errV "ValueError" 2) }] }

/-- `BaseConfigurator.configure_custom`: None is not known as None -/
theorem lfBaseConfigurator_configure_custom_wrong3 : Refuted (custom_only fW fuel) (custom (noNone fW) fuel) :=
  bad (custom_only fW fuel), (ob 0, ob 2), { tape := [ok (ob 4), yes, ok (ob 2), ok (ob 5), {}, ok (ob 3), {}] }

/-- `BaseConfigurator.configure_custom`: without `_[_] = _`, as if it gave None, no or 0 -/
theorem lfBaseConfigurator_configure_custom_wrong4 : Refuted (custom_only fW fuel) (custom (skip "_[_] = _" fW) fuel) :=
  bad (custom_only fW fuel), (ob 2, ob 1), { tape := [ok (ob 2), no, ok (ob 5), ok (ob 3), ok (ob 4), { stop := false, o := ob 0 }, yes, ok (ob 1), yes, ok (ob 1), { raise := some (errV "ValueError" 0) }] }

/-- `BaseConfigurator.as_tuple`: the opposite of what `isinstance(_, list)` says -/
theorem lfBaseConfigurator_as_tuple_wrong1 : Refuted (asTuple_only fW) (asTuple (deny "isinstance(_, list)" fW)) :=
  bad (asTuple_only fW), (ob 5, ob 5), { tape := [no] }

/-- `BaseConfigurator.as_tuple`: without `tuple(_)`, as if it gave None, no or 0 -/
theorem lfBaseConfigurator_as_tuple_wrong2 : Refuted (asTuple_only fW) (asTuple (skip "tuple(_)" fW)) :=
  bad (asTuple_only fW), (ob 1, ob 0), { tape := [yes, ok (ob 2)] }

/-- `BaseConfigurator.as_tuple`: None in place of its value -/
theorem lfBaseConfigurator_as_tuple_wrong3 : Refuted (asTuple_only fW) (fun a => forget (asTuple fW a)) :=
  bad (asTuple_only fW), (ob 5, ob 5), { tape := [no] }

/-- `BaseConfigurator.as_tuple`: all of it twice -/
theorem lfBaseConfigurator_as_tuple_wrong4 : Refuted (asTuple_only fW) (fun a => again (asTuple fW a)) :=
  bad (asTuple_only fW), (ob 5, ob 5), { tape := [no] }
end PyLean.TextLibs.Lf
