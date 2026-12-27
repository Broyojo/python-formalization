import PyLean.TextLibs.Pl.Tape

/-! Wrong functions: none of them fulfils the statement of the function that it is made of. -/

namespace PyLean.TextLibs.Pl
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
/-- `_PathParents.__init__`: `_drv` in place of `_path` -/
theorem parentsInit_wrong1 : Refuted (parentsInit_only pW) (parentsInit (swap "_path" "_drv" pW)) :=
  bad parentsInit_only pW, ((ob 3), (ob 0)), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `_PathParents.__init__`: without `_path` -/
theorem parentsInit_wrong2 : Refuted (parentsInit_only pW) (parentsInit (skip "_path" pW)) :=
  bad parentsInit_only pW, ((ob 3), (ob 0)), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `_PathParents.__init__`: `_root` in place of `_path` -/
theorem parentsInit_wrong3 : Refuted (parentsInit_only pW) (parentsInit (swap "_path" "_root" pW)) :=
  bad parentsInit_only pW, ((ob 3), (ob 0)), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `_PathParents.__init__`: without `_drv` -/
theorem parentsInit_wrong4 : Refuted (parentsInit_only pW) (parentsInit (skip "_drv" pW)) :=
  bad parentsInit_only pW, ((ob 4), (ob 3)), { tape := [ok (ob 1), ok (ob 5), { raise := some (errV "OSError" 2) }] }
/-- `_PathParents.__len__`: without `len(_)` -/
theorem parentsLen_wrong1 : Refuted (parentsLen_only pW) (parentsLen (skip "len(_)" pW)) :=
  bad parentsLen_only pW, (ob 0), { tape := [ok (ob 2), is 1] }
/-- `_PathParents.__len__`: gives None where it has to raise -/
theorem parentsLen_wrong2 : Refuted (parentsLen_only pW) (fun a => mute 0 (parentsLen pW a)) :=
  bad parentsLen_only pW, (ob 5), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `_PathParents.__len__`: does all of it twice -/
theorem parentsLen_wrong3 : Refuted (parentsLen_only pW) (fun a => again (parentsLen pW a)) :=
  bad parentsLen_only pW, (ob 0), { tape := [ok (ob 2), is 1] }
/-- `_PathParents.__getitem__`: `_.indices(_)` in place of `_ += _` -/
theorem parentsGetitem_wrong1 : Refuted (parentsItem_only pW) (parentsItem (swap "_ += _" "_.indices(_)" pW)) :=
  bad parentsItem_only pW, ((ob 3), (ob 3)), { tape := [no, is 1, no, is 0, no, yes, is 1, ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 2)] }
/-- `_PathParents.__getitem__`: the opposite of what `_ < _` says -/
theorem parentsGetitem_wrong2 : Refuted (parentsItem_only pW) (parentsItem (deny "_ < _" pW)) :=
  bad parentsItem_only pW, ((ob 2), (ob 4)), { tape := [no, is 0, no, is 0, yes] }
/-- `_PathParents.__getitem__`: without `_ += _` -/
theorem parentsGetitem_wrong3 : Refuted (parentsItem_only pW) (parentsItem (skip "_ += _" pW)) :=
  bad parentsItem_only pW, ((ob 3), (ob 3)), { tape := [no, is 1, no, is 0, no, yes, is 1, ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 2)] }
/-- `_PathParents.__getitem__`: 0 in place of -1 -/
theorem parentsGetitem_wrong4 : Refuted (parentsItem_only pW) (parentsItem (int' (-1) (0) pW)) :=
  bad parentsItem_only pW, ((ob 4), (ob 3)), { tape := [no, is 5, no, is 1, yes] }
/-- `_PathParents.__getitem__`: the arguments of `_ += _` the other way round -/
theorem parentsGetitem_wrong5 : Refuted (parentsItem_only pW) (parentsItem (turn "_ += _" pW)) :=
  bad parentsItem_only pW, ((ob 3), (ob 3)), { tape := [no, is 1, no, is 0, no, yes, is 1, ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 2)] }
/-- `_PathParents.__getitem__`: `_[_]` in place of `_ += _` -/
theorem parentsGetitem_wrong6 : Refuted (parentsItem_only pW) (parentsItem (swap "_ += _" "_[_]" pW)) :=
  bad parentsItem_only pW, ((ob 3), (ob 3)), { tape := [no, is 1, no, is 0, no, yes, is 1, ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 2)] }
/-- `_PathParents.__repr__`: `__name__` in place of `_path` -/
theorem parentsRepr_wrong1 : Refuted (parentsRepr_only pW) (parentsRepr (swap "_path" "__name__" pW)) :=
  bad parentsRepr_only pW, (ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `_PathParents.__repr__`: without `type(_)` -/
theorem parentsRepr_wrong2 : Refuted (parentsRepr_only pW) (parentsRepr (skip "type(_)" pW)) :=
  bad parentsRepr_only pW, (ob 3), { tape := [ok (ob 1), ok (ob 2), ok (ob 3), { t := [] }] }
/-- `_PathParents.__repr__`: the text '' in place of '<.parents>' -/
theorem parentsRepr_wrong3 : Refuted (parentsRepr_only pW) (parentsRepr (text' "<.parents>" "" pW)) :=
  bad parentsRepr_only pW, (ob 3), { tape := [ok (ob 1), ok (ob 2), ok (ob 3), { t := [] }] }
/-- `_PathParents.__repr__`: `_path` in place of `__name__` -/
theorem parentsRepr_wrong4 : Refuted (parentsRepr_only pW) (parentsRepr (swap "__name__" "_path" pW)) :=
  bad parentsRepr_only pW, (ob 3), { tape := [ok (ob 1), ok (ob 2), ok (ob 3), { t := [] }] }
/-- `PurePath.__new__`: the opposite of what `os.name == 'nt'` says -/
theorem purePathNew_wrong1 : Refuted (pureNew_only pW) (pureNew (deny "os.name == 'nt'" pW)) :=
  bad pureNew_only pW, (gl "PurePath"), { tape := [yes, ok (ob 5)] }
/-- `PurePath.__new__`: without `object.__new__(_)` -/
theorem purePathNew_wrong2 : Refuted (pureNew_only pW) (pureNew (skip "object.__new__(_)" pW)) :=
  bad pureNew_only pW, (ob 1), { tape := [ok (ob 5)] }
/-- `PurePath.__new__`: without `os.name == 'nt'` -/
theorem purePathNew_wrong3 : Refuted (pureNew_only pW) (pureNew (skip "os.name == 'nt'" pW)) :=
  bad pureNew_only pW, (gl "PurePath"), { tape := [yes, ok (ob 5)] }
/-- `PurePath.__new__`: None in place of its value -/
theorem purePathNew_wrong4 : Refuted (pureNew_only pW) (fun a => forget (pureNew pW a)) :=
  bad pureNew_only pW, (ob 1), { tape := [ok (ob 5)] }
/-- `PurePath.__init__`: `parser` in place of `__name__` -/
theorem purePathInit_wrong1 : Refuted (pureInit_only pW) (pureInit (swap "__name__" "parser" pW)) :=
  bad pureInit_only pW, ((ob 4), [(ob 1)]), { tape := [no, ok (ob 5), no, ok (ob 0), ok (ob 4), { t := [97] }] }
/-- `PurePath.__init__`: the opposite of what `isinstance(_, PurePath)` says -/
theorem purePathInit_wrong2 : Refuted (pureInit_only pW) (pureInit (deny "isinstance(_, PurePath)" pW)) :=
  bad pureInit_only pW, ((ob 5), [(ob 0)]), { tape := [no, ok (ob 0), yes, ok (ob 3)] }
/-- `PurePath.__init__`: without `type(_)` -/
theorem purePathInit_wrong3 : Refuted (pureInit_only pW) (pureInit (skip "type(_)" pW)) :=
  bad pureInit_only pW, ((ob 4), [(ob 1)]), { tape := [no, ok (ob 5), no, ok (ob 0), ok (ob 4), { t := [97] }] }
/-- `PurePath.__init__`: the text '' in place of 'argument should be a str or an os.PathLike object where __fspath__ returns a str, not a' -/
theorem purePathInit_wrong4 : Refuted (pureInit_only pW) (pureInit (text' "argument should be a str or an os.PathLike object where __fspath__ returns a str, not a" "" pW)) :=
  bad pureInit_only pW, ((ob 4), [(ob 1)]), { tape := [no, ok (ob 5), no, ok (ob 0), ok (ob 4), { t := [97] }] }
/-- `PurePath.__init__`: `_raw_paths` in place of `__name__` -/
theorem purePathInit_wrong5 : Refuted (pureInit_only pW) (pureInit (swap "__name__" "_raw_paths" pW)) :=
  bad pureInit_only pW, ((ob 4), [(ob 1)]), { tape := [no, ok (ob 5), no, ok (ob 0), ok (ob 4), { t := [97] }] }
/-- `PurePath.__init__`: without `_.as_posix()` -/
theorem purePathInit_wrong6 : Refuted (pureInit_only pW) (pureInit (skip "_.as_posix()" pW)) :=
  bad pureInit_only pW, ((ob 3), [(ob 3)]), { tape := [yes, ok (ob 3), ok (ob 1), ok (ob 3), ok (ob 5)] }
/-- `PurePath.with_segments`: `_.with_segments` in place of `type(_)` -/
theorem purePathWithSegments_wrong1 : Refuted (withSegments_only pW) (withSegments (swap "type(_)" "_.with_segments" pW)) :=
  bad withSegments_only pW, ((ob 1), []), { tape := [ok (ob 5), ok (ob 5)] }
/-- `PurePath.with_segments`: without `type(_)` -/
theorem purePathWithSegments_wrong2 : Refuted (withSegments_only pW) (withSegments (skip "type(_)" pW)) :=
  bad withSegments_only pW, ((ob 1), []), { tape := [ok (ob 5), ok (ob 5)] }
/-- `PurePath.with_segments`: `_()` in place of `type(_)` -/
theorem purePathWithSegments_wrong3 : Refuted (withSegments_only pW) (withSegments (swap "type(_)" "_()" pW)) :=
  bad withSegments_only pW, ((ob 1), []), { tape := [ok (ob 5), ok (ob 5)] }
/-- `PurePath.with_segments`: None in place of its value -/
theorem purePathWithSegments_wrong4 : Refuted (withSegments_only pW) (fun a => forget (withSegments pW a)) :=
  bad withSegments_only pW, ((ob 1), []), { tape := [ok (ob 5), ok (ob 5)] }
/-- `PurePath.joinpath`: `_.joinpath(*_)` in place of `_.with_segments(*_)` -/
theorem purePathJoinpath_wrong1 : Refuted (joinpath_only pW) (joinpath (swap "_.with_segments(*_)" "_.joinpath(*_)" pW)) :=
  bad joinpath_only pW, ((ob 2), []), { tape := [ok (ob 5)] }
/-- `PurePath.joinpath`: without `_.with_segments(*_)` -/
theorem purePathJoinpath_wrong2 : Refuted (joinpath_only pW) (joinpath (skip "_.with_segments(*_)" pW)) :=
  bad joinpath_only pW, ((ob 2), []), { tape := [ok (ob 5)] }
/-- `PurePath.joinpath`: the arguments of `_.with_segments(*_)` the other way round -/
theorem purePathJoinpath_wrong3 : Refuted (joinpath_only pW) (joinpath (turn "_.with_segments(*_)" pW)) :=
  bad joinpath_only pW, ((ob 3), [(ob 2)]), { tape := [ok (ob 2)] }
/-- `PurePath.joinpath`: None in place of its value -/
theorem purePathJoinpath_wrong4 : Refuted (joinpath_only pW) (fun a => forget (joinpath pW a)) :=
  bad joinpath_only pW, ((ob 2), []), { tape := [ok (ob 5)] }
/-- `PurePath.__truediv__`: `_.joinpath(_, _)` in place of `_.with_segments(_, _)` -/
theorem purePathTruediv_wrong1 : Refuted (truediv_only pW) (truediv (swap "_.with_segments(_, _)" "_.joinpath(_, _)" pW)) :=
  bad truediv_only pW, ((ob 2), (ob 2)), { tape := [ok (ob 5)] }
/-- `PurePath.__truediv__`: no `except TypeError` -/
theorem purePathTruediv_wrong2 : Refuted (truediv_only pW) (truediv (lose "TypeError" pW)) :=
  bad truediv_only pW, ((ob 5), (ob 3)), { tape := [{ raise := some (errV "TypeError" 2) }] }
/-- `PurePath.__truediv__`: without `_.with_segments(_, _)` -/
theorem purePathTruediv_wrong3 : Refuted (truediv_only pW) (truediv (skip "_.with_segments(_, _)" pW)) :=
  bad truediv_only pW, ((ob 2), (ob 2)), { tape := [ok (ob 5)] }
/-- `PurePath.__truediv__`: the arguments of `_.with_segments(_, _)` the other way round -/
theorem purePathTruediv_wrong4 : Refuted (truediv_only pW) (truediv (turn "_.with_segments(_, _)" pW)) :=
  bad truediv_only pW, ((ob 0), (ob 2)), { tape := [ok (ob 2)] }
/-- `PurePath.__rtruediv__`: `_.joinpath(_, _)` in place of `_.with_segments(_, _)` -/
theorem purePathRtruediv_wrong1 : Refuted (rtruediv_only pW) (rtruediv (swap "_.with_segments(_, _)" "_.joinpath(_, _)" pW)) :=
  bad rtruediv_only pW, ((ob 3), (ob 5)), { tape := [ok (ob 1)] }
/-- `PurePath.__rtruediv__`: no `except TypeError` -/
theorem purePathRtruediv_wrong2 : Refuted (rtruediv_only pW) (rtruediv (lose "TypeError" pW)) :=
  bad rtruediv_only pW, ((ob 1), (ob 5)), { tape := [{ raise := some (errV "TypeError" 2) }] }
/-- `PurePath.__rtruediv__`: without `_.with_segments(_, _)` -/
theorem purePathRtruediv_wrong3 : Refuted (rtruediv_only pW) (rtruediv (skip "_.with_segments(_, _)" pW)) :=
  bad rtruediv_only pW, ((ob 3), (ob 5)), { tape := [ok (ob 1)] }
/-- `PurePath.__rtruediv__`: None in place of its value -/
theorem purePathRtruediv_wrong4 : Refuted (rtruediv_only pW) (fun a => forget (rtruediv pW a)) :=
  bad rtruediv_only pW, ((ob 3), (ob 5)), { tape := [ok (ob 1)] }
/-- `PurePath.__reduce__`: `_raw_paths` in place of `__class__` -/
theorem purePathReduce_wrong1 : Refuted (reduce_only pW) (reduce (swap "__class__" "_raw_paths" pW)) :=
  bad reduce_only pW, (ob 2), { tape := [ok (ob 5), ok (lstV [])] }
/-- `PurePath.__reduce__`: `__class__` in place of `_raw_paths` -/
theorem purePathReduce_wrong2 : Refuted (reduce_only pW) (reduce (swap "_raw_paths" "__class__" pW)) :=
  bad reduce_only pW, (ob 2), { tape := [ok (ob 5), ok (lstV [])] }
/-- `PurePath.__reduce__`: None in place of its value -/
theorem purePathReduce_wrong3 : Refuted (reduce_only pW) (fun a => forget (reduce pW a)) :=
  bad reduce_only pW, (ob 2), { tape := [ok (ob 5), ok (lstV [])] }
/-- `PurePath.__reduce__`: gives None where it has to raise -/
theorem purePathReduce_wrong4 : Refuted (reduce_only pW) (fun a => mute (.at 0 []) (reduce pW a)) :=
  bad reduce_only pW, (ob 5), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `PurePath.__repr__`: `__name__` in place of `__class__` -/
theorem purePathRepr_wrong1 : Refuted (pureRepr_only pW) (pureRepr (swap "__class__" "__name__" pW)) :=
  bad pureRepr_only pW, (ob 3), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `PurePath.__repr__`: without `_.as_posix()` -/
theorem purePathRepr_wrong2 : Refuted (pureRepr_only pW) (pureRepr (skip "_.as_posix()" pW)) :=
  bad pureRepr_only pW, (ob 5), { tape := [ok (ob 0), ok (ob 2), ok (ob 0), { t := [] }, { t := [] }] }
/-- `PurePath.__repr__`: the text '' in place of '()' -/
theorem purePathRepr_wrong3 : Refuted (pureRepr_only pW) (pureRepr (text' "()" "" pW)) :=
  bad pureRepr_only pW, (ob 5), { tape := [ok (ob 0), ok (ob 2), ok (ob 0), { t := [] }, { t := [] }] }
/-- `PurePath.__repr__`: `__class__` in place of `__name__` -/
theorem purePathRepr_wrong4 : Refuted (pureRepr_only pW) (pureRepr (swap "__name__" "__class__" pW)) :=
  bad pureRepr_only pW, (ob 5), { tape := [ok (ob 0), ok (ob 2), ok (ob 0), { t := [] }, { t := [] }] }
/-- `PurePath.__bytes__`: `os.fspath(_)` in place of `os.fsencode(_)` -/
theorem purePathBytes_wrong1 : Refuted (pureBytes_only pW) (pureBytes (swap "os.fsencode(_)" "os.fspath(_)" pW)) :=
  bad pureBytes_only pW, (ob 5), { tape := [ok (ob 3)] }
/-- `PurePath.__bytes__`: without `os.fsencode(_)` -/
theorem purePathBytes_wrong2 : Refuted (pureBytes_only pW) (pureBytes (skip "os.fsencode(_)" pW)) :=
  bad pureBytes_only pW, (ob 5), { tape := [ok (ob 3)] }
/-- `PurePath.__bytes__`: None in place of its value -/
theorem purePathBytes_wrong3 : Refuted (pureBytes_only pW) (fun a => forget (pureBytes pW a)) :=
  bad pureBytes_only pW, (ob 5), { tape := [ok (ob 3)] }
/-- `PurePath.__bytes__`: gives None where it has to raise -/
theorem purePathBytes_wrong4 : Refuted (pureBytes_only pW) (fun a => mute (.at 0 []) (pureBytes pW a)) :=
  bad pureBytes_only pW, (ob 5), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `PurePath._str_normcase`: `parser` in place of `_str_normcase_cached` -/
theorem purePathStrNormcase_wrong1 : Refuted (strNormcase_only pW) (strNormcase (swap "_str_normcase_cached" "parser" pW)) :=
  bad strNormcase_only pW, (ob 2), { tape := [ok (ob 3)] }
/-- `PurePath._str_normcase`: no `except AttributeError` -/
theorem purePathStrNormcase_wrong2 : Refuted (strNormcase_only pW) (strNormcase (lose "AttributeError" pW)) :=
  bad strNormcase_only pW, (ob 3), { tape := [{ raise := some (errV "AttributeError" 1) }, { raise := some (errV "AttributeError" 1) }] }
/-- `PurePath._str_normcase`: without `str(_)` -/
theorem purePathStrNormcase_wrong3 : Refuted (strNormcase_only pW) (strNormcase (skip "str(_)" pW)) :=
  bad strNormcase_only pW, (ob 3), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 5), { raise := some (errV "AttributeError" 0) }] }
/-- `PurePath._str_normcase`: `_str_normcase_cached` in place of `parser` -/
theorem purePathStrNormcase_wrong4 : Refuted (strNormcase_only pW) (strNormcase (swap "parser" "_str_normcase_cached" pW)) :=
  bad strNormcase_only pW, (ob 3), { tape := [{ raise := some (errV "AttributeError" 1) }, { raise := some (errV "AttributeError" 1) }] }
/-- `PurePath.__hash__`: `_str_normcase` in place of `_hash` -/
theorem purePathHash_wrong1 : Refuted (pureHash_only pW) (pureHash (swap "_hash" "_str_normcase" pW)) :=
  bad pureHash_only pW, (ob 5), { tape := [ok (ob 5)] }
/-- `PurePath.__hash__`: no `except AttributeError` -/
theorem purePathHash_wrong2 : Refuted (pureHash_only pW) (pureHash (lose "AttributeError" pW)) :=
  bad pureHash_only pW, (ob 4), { tape := [{ raise := some (errV "AttributeError" 1) }, { raise := some (errV "ValueError" 1) }] }
/-- `PurePath.__hash__`: without `hash(_)` -/
theorem purePathHash_wrong3 : Refuted (pureHash_only pW) (pureHash (skip "hash(_)" pW)) :=
  bad pureHash_only pW, (ob 2), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 3), ok (ob 1), ok (ob 5), ok (ob 4)] }
/-- `PurePath.__hash__`: `_hash` in place of `_str_normcase` -/
theorem purePathHash_wrong4 : Refuted (pureHash_only pW) (pureHash (swap "_str_normcase" "_hash" pW)) :=
  bad pureHash_only pW, (ob 4), { tape := [{ raise := some (errV "AttributeError" 1) }, { raise := some (errV "ValueError" 1) }] }
/-- `PurePath.__eq__`: `parser` in place of `_str_normcase` -/
theorem purePathEq_wrong1 : Refuted (pureEq_only pW) (pureEq (swap "_str_normcase" "parser" pW)) :=
  bad pureEq_only pW, ((ob 2), (ob 4)), { tape := [yes, { raise := some (errV "OSError" 2) }] }
/-- `PurePath.__eq__`: the opposite of what `isinstance(_, PurePath)` says -/
theorem purePathEq_wrong2 : Refuted (pureEq_only pW) (pureEq (deny "isinstance(_, PurePath)" pW)) :=
  bad pureEq_only pW, ((ob 2), (ob 3)), { tape := [no] }
/-- `PurePath.__eq__`: without `isinstance(_, PurePath)` -/
theorem purePathEq_wrong3 : Refuted (pureEq_only pW) (pureEq (skip "isinstance(_, PurePath)" pW)) :=
  bad pureEq_only pW, ((ob 2), (ob 3)), { tape := [no] }
/-- `PurePath.__eq__`: the arguments of `_ == _` the other way round -/
theorem purePathEq_wrong4 : Refuted (pureEq_only pW) (pureEq (turn "_ == _" pW)) :=
  bad pureEq_only pW, ((ob 2), (ob 1)), { tape := [yes, ok (ob 2), ok (ob 0), ok (ob 2), no] }
/-- `PurePath._parts_normcase`: `_str_normcase` in place of `_parts_normcase_cached` -/
theorem purePathPartsNormcase_wrong1 : Refuted (partsNormcase_only pW) (partsNormcase (swap "_parts_normcase_cached" "_str_normcase" pW)) :=
  bad partsNormcase_only pW, (ob 2), { tape := [ok (ob 0)] }
/-- `PurePath._parts_normcase`: no `except AttributeError` -/
theorem purePathPartsNormcase_wrong2 : Refuted (partsNormcase_only pW) (partsNormcase (lose "AttributeError" pW)) :=
  bad partsNormcase_only pW, (ob 4), { tape := [{ raise := some (errV "AttributeError" 1) }, { raise := some (errV "AttributeError" 2) }] }
/-- `PurePath._parts_normcase`: without `_.split(_)` -/
theorem purePathPartsNormcase_wrong3 : Refuted (partsNormcase_only pW) (partsNormcase (skip "_.split(_)" pW)) :=
  bad partsNormcase_only pW, (ob 5), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 4), ok (ob 4), ok (ob 2), { raise := some (errV "AttributeError" 1) }] }
/-- `PurePath._parts_normcase`: the arguments of `_.split(_)` the other way round -/
theorem purePathPartsNormcase_wrong4 : Refuted (partsNormcase_only pW) (partsNormcase (turn "_.split(_)" pW)) :=
  bad partsNormcase_only pW, (ob 5), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 4), ok (ob 4), ok (ob 2), { raise := some (errV "AttributeError" 1) }] }
/-- `PurePath.__lt__`: `_ <= _` in place of `_ < _` -/
theorem purePathLt_wrong1 : Refuted (order_only pW "_ < _") (order (swap "_ < _" "_ <= _" pW) "_ < _") :=
  bad order_only pW "_ < _", ((ob 0), (ob 4)), { tape := [yes, ok (gl "posixpath"), ok (gl "posixpath"), ok (ob 2), ok (ob 1), ok (ob 1)] }
/-- `PurePath.__lt__`: the opposite of what `isinstance(_, PurePath)` says -/
theorem purePathLt_wrong2 : Refuted (order_only pW "_ < _") (order (deny "isinstance(_, PurePath)" pW) "_ < _") :=
  bad order_only pW "_ < _", ((ob 4), (ob 0)), { tape := [no] }
/-- `PurePath.__lt__`: without `isinstance(_, PurePath)` -/
theorem purePathLt_wrong3 : Refuted (order_only pW "_ < _") (order (skip "isinstance(_, PurePath)" pW) "_ < _") :=
  bad order_only pW "_ < _", ((ob 4), (ob 0)), { tape := [no] }
/-- `PurePath.__lt__`: the arguments of `_ < _` the other way round -/
theorem purePathLt_wrong4 : Refuted (order_only pW "_ < _") (order (turn "_ < _" pW) "_ < _") :=
  bad order_only pW "_ < _", ((ob 0), (ob 4)), { tape := [yes, ok (gl "posixpath"), ok (gl "posixpath"), ok (ob 2), ok (ob 1), ok (ob 1)] }
/-- `PurePath.__le__`: `_ < _` in place of `_ <= _` -/
theorem purePathLe_wrong1 : Refuted (order_only pW "_ <= _") (order (swap "_ <= _" "_ < _" pW) "_ <= _") :=
  bad order_only pW "_ <= _", ((ob 4), (ob 3)), { tape := [yes, ok (ob 5), ok (ob 5), ok (ob 1), ok (ob 2), ok (ob 3)] }
/-- `PurePath.__le__`: the opposite of what `isinstance(_, PurePath)` says -/
theorem purePathLe_wrong2 : Refuted (order_only pW "_ <= _") (order (deny "isinstance(_, PurePath)" pW) "_ <= _") :=
  bad order_only pW "_ <= _", ((ob 5), (ob 1)), { tape := [no] }
/-- `PurePath.__le__`: without `isinstance(_, PurePath)` -/
theorem purePathLe_wrong3 : Refuted (order_only pW "_ <= _") (order (skip "isinstance(_, PurePath)" pW) "_ <= _") :=
  bad order_only pW "_ <= _", ((ob 5), (ob 1)), { tape := [no] }
/-- `PurePath.__le__`: the arguments of `_ <= _` the other way round -/
theorem purePathLe_wrong4 : Refuted (order_only pW "_ <= _") (order (turn "_ <= _" pW) "_ <= _") :=
  bad order_only pW "_ <= _", ((ob 4), (ob 3)), { tape := [yes, ok (ob 5), ok (ob 5), ok (ob 1), ok (ob 2), ok (ob 3)] }
/-- `PurePath.__gt__`: `_ >= _` in place of `_ > _` -/
theorem purePathGt_wrong1 : Refuted (order_only pW "_ > _") (order (swap "_ > _" "_ >= _" pW) "_ > _") :=
  bad order_only pW "_ > _", ((ob 2), (ob 0)), { tape := [yes, ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 2), ok (ob 4)] }
/-- `PurePath.__gt__`: the opposite of what `isinstance(_, PurePath)` says -/
theorem purePathGt_wrong2 : Refuted (order_only pW "_ > _") (order (deny "isinstance(_, PurePath)" pW) "_ > _") :=
  bad order_only pW "_ > _", ((ob 5), (ob 2)), { tape := [no] }
/-- `PurePath.__gt__`: without `isinstance(_, PurePath)` -/
theorem purePathGt_wrong3 : Refuted (order_only pW "_ > _") (order (skip "isinstance(_, PurePath)" pW) "_ > _") :=
  bad order_only pW "_ > _", ((ob 5), (ob 2)), { tape := [no] }
/-- `PurePath.__gt__`: the arguments of `_ > _` the other way round -/
theorem purePathGt_wrong4 : Refuted (order_only pW "_ > _") (order (turn "_ > _" pW) "_ > _") :=
  bad order_only pW "_ > _", ((ob 5), (ob 5)), { tape := [yes, ok (ob 0), ok (ob 0), ok (ob 1), ok (ob 2), ok (ob 1)] }
/-- `PurePath.__ge__`: `_ > _` in place of `_ >= _` -/
theorem purePathGe_wrong1 : Refuted (order_only pW "_ >= _") (order (swap "_ >= _" "_ > _" pW) "_ >= _") :=
  bad order_only pW "_ >= _", ((ob 2), (ob 1)), { tape := [yes, ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 1), ok (ob 4)] }
/-- `PurePath.__ge__`: the opposite of what `isinstance(_, PurePath)` says -/
theorem purePathGe_wrong2 : Refuted (order_only pW "_ >= _") (order (deny "isinstance(_, PurePath)" pW) "_ >= _") :=
  bad order_only pW "_ >= _", ((ob 1), (ob 5)), { tape := [no] }
/-- `PurePath.__ge__`: without `isinstance(_, PurePath)` -/
theorem purePathGe_wrong3 : Refuted (order_only pW "_ >= _") (order (skip "isinstance(_, PurePath)" pW) "_ >= _") :=
  bad order_only pW "_ >= _", ((ob 1), (ob 5)), { tape := [no] }
/-- `PurePath.__ge__`: the arguments of `_ >= _` the other way round -/
theorem purePathGe_wrong4 : Refuted (order_only pW "_ >= _") (order (turn "_ >= _" pW) "_ >= _") :=
  bad order_only pW "_ >= _", ((ob 2), (ob 1)), { tape := [yes, ok (ob 1), ok (ob 1), ok (ob 4), ok (ob 1), ok (ob 4)] }
/-- `PurePath.__str__`: `drive` in place of `_str` -/
theorem purePathStr_wrong1 : Refuted (pureStr_only pW) (pureStr (swap "_str" "drive" pW)) :=
  bad pureStr_only pW, (ob 3), { tape := [ok (ob 5)] }
/-- `PurePath.__str__`: no `except AttributeError` -/
theorem purePathStr_wrong2 : Refuted (pureStr_only pW) (pureStr (lose "AttributeError" pW)) :=
  bad pureStr_only pW, (ob 2), { tape := [{ raise := some (errV "AttributeError" 2) }, { raise := some (errV "OSError" 2) }] }
/-- `PurePath.__str__`: without `_._format_parsed_parts(_, _, _)` -/
theorem purePathStr_wrong3 : Refuted (pureStr_only pW) (pureStr (skip "_._format_parsed_parts(_, _, _)" pW)) :=
  bad pureStr_only pW, (ob 5), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 0), { raise := some (errV "OSError" 2) }] }
/-- `PurePath.__str__`: the arguments of `_._format_parsed_parts(_, _, _)` the other way round -/
theorem purePathStr_wrong4 : Refuted (pureStr_only pW) (pureStr (turn "_._format_parsed_parts(_, _, _)" pW)) :=
  bad pureStr_only pW, (ob 5), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 0), { raise := some (errV "OSError" 2) }] }
/-- `PurePath._format_parsed_parts`: `_.join(_)` in place of `_.splitdrive(_)` -/
theorem purePathFormatParsedParts_wrong1 : Refuted (formatParts_only pW) (formatParts (swap "_.splitdrive(_)" "_.join(_)" pW)) :=
  bad formatParts_only pW, ((ob 1), (ob 3), (ob 5), (ob 2)), { tape := [no, no, yes, ok (ob 3), ok (ob 5), ok (ob 5), ok (ob 5), { raise := some (errV "OSError" 2) }] }
/-- `PurePath._format_parsed_parts`: without `_.splitdrive(_)` -/
theorem purePathFormatParsedParts_wrong2 : Refuted (formatParts_only pW) (formatParts (skip "_.splitdrive(_)" pW)) :=
  bad formatParts_only pW, ((ob 1), (ob 3), (ob 5), (ob 2)), { tape := [no, no, yes, ok (ob 3), ok (ob 5), ok (ob 5), ok (ob 5), { raise := some (errV "OSError" 2) }] }
/-- `PurePath._format_parsed_parts`: 1 in place of 0 -/
theorem purePathFormatParsedParts_wrong3 : Refuted (formatParts_only pW) (formatParts (int' (0) (1) pW)) :=
  bad formatParts_only pW, ((ob 2), (ob 0), (ob 5), (ob 4)), { tape := [no, no, yes, ok (ob 3), { raise := some (errV "KeyboardInterrupt" 0) }] }
/-- `PurePath._format_parsed_parts`: the arguments of `_.splitdrive(_)` the other way round -/
theorem purePathFormatParsedParts_wrong4 : Refuted (formatParts_only pW) (formatParts (turn "_.splitdrive(_)" pW)) :=
  bad formatParts_only pW, ((ob 1), (ob 3), (ob 5), (ob 2)), { tape := [no, no, yes, ok (ob 3), ok (ob 5), ok (ob 5), ok (ob 5), { raise := some (errV "OSError" 2) }] }
/-- `PurePath._format_parsed_parts`: the text '' in place of '.' -/
theorem purePathFormatParsedParts_wrong5 : Refuted (formatParts_only pW) (formatParts (text' "." "" pW)) :=
  bad formatParts_only pW, ((ob 4), (ob 4), (ob 5), (ob 0)), { tape := [no, no, yes, ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 2), yes, ok (ob 2), ok (ob 5), ok (ob 5), ok (ob 2)] }
/-- `PurePath._format_parsed_parts`: `_ + _` in place of `_.splitdrive(_)` -/
theorem purePathFormatParsedParts_wrong6 : Refuted (formatParts_only pW) (formatParts (swap "_.splitdrive(_)" "_ + _" pW)) :=
  bad formatParts_only pW, ((ob 1), (ob 3), (ob 5), (ob 2)), { tape := [no, no, yes, ok (ob 3), ok (ob 5), ok (ob 5), ok (ob 5), { raise := some (errV "OSError" 2) }] }
/-- `PurePath._from_parsed_parts`: `_root` in place of `_drv` -/
theorem purePathFromParsedParts_wrong1 : Refuted (fromParts_only pW) (fromParts (swap "_drv" "_root" pW)) :=
  bad fromParts_only pW, ((ob 2), (ob 5), (ob 1), (ob 2)), { tape := [ok (ob 1), ok (ob 5), ok (ob 0), ok (ob 3), ok (ob 2)] }
/-- `PurePath._from_parsed_parts`: without `_._format_parsed_parts(_, _, _)` -/
theorem purePathFromParsedParts_wrong2 : Refuted (fromParts_only pW) (fromParts (skip "_._format_parsed_parts(_, _, _)" pW)) :=
  bad fromParts_only pW, ((ob 3), (ob 3), (ob 2), (ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `PurePath._from_parsed_parts`: the arguments of `_._format_parsed_parts(_, _, _)` the other way round -/
theorem purePathFromParsedParts_wrong3 : Refuted (fromParts_only pW) (fromParts (turn "_._format_parsed_parts(_, _, _)" pW)) :=
  bad fromParts_only pW, ((ob 3), (ob 3), (ob 2), (ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `PurePath._from_parsed_parts`: `_tail_cached` in place of `_drv` -/
theorem purePathFromParsedParts_wrong4 : Refuted (fromParts_only pW) (fromParts (swap "_drv" "_tail_cached" pW)) :=
  bad fromParts_only pW, ((ob 2), (ob 5), (ob 1), (ob 2)), { tape := [ok (ob 1), ok (ob 5), ok (ob 0), ok (ob 3), ok (ob 2)] }
/-- `PurePath._from_parsed_string`: without `_.with_segments(_)` -/
theorem purePathFromParsedString_wrong1 : Refuted (fromString_only pW) (fromString (skip "_.with_segments(_)" pW)) :=
  bad fromString_only pW, ((ob 1), (ob 2)), { tape := [ok (ob 4), yes, ok (ob 0)] }
/-- `PurePath._from_parsed_string`: the arguments of `_.with_segments(_)` the other way round -/
theorem purePathFromParsedString_wrong2 : Refuted (fromString_only pW) (fromString (turn "_.with_segments(_)" pW)) :=
  bad fromString_only pW, ((ob 1), (ob 2)), { tape := [ok (ob 4), yes, ok (ob 0)] }
/-- `PurePath._from_parsed_string`: the text '' in place of '.' -/
theorem purePathFromParsedString_wrong3 : Refuted (fromString_only pW) (fromString (text' "." "" pW)) :=
  bad fromString_only pW, ((ob 5), (ob 2)), { tape := [ok (ob 4), no, ok (ob 0)] }
/-- `PurePath._from_parsed_string`: the opposite of every truth -/
theorem purePathFromParsedString_wrong4 : Refuted (fromString_only pW) (fromString (denyAll pW)) :=
  bad fromString_only pW, ((ob 1), (ob 2)), { tape := [ok (ob 4), yes, ok (ob 0)] }
/-- `PurePath._parse_path`: `_.splitroot(_)` in place of `_.startswith(_)` -/
theorem purePathParsePath_wrong1 : Refuted (parsePath_only pW) (parsePath (swap "_.startswith(_)" "_.splitroot(_)" pW)) :=
  bad parsePath_only pW, ((ob 2), (ob 3)), { tape := [yes, ok (ob 5), ok (ob 0), ok (ob 0), ok (ob 2), yes, ok (ob 2), ok (ob 5), ok (tupV [(ob 1), (ob 1), (ob 9)]), no, ok (ob 3), yes, ok (ob 5), yes, ok (lstV [])] }
/-- `PurePath._parse_path`: the opposite of what `_ != _` says -/
theorem purePathParsePath_wrong2 : Refuted (parsePath_only pW) (parsePath (deny "_ != _" pW)) :=
  bad parsePath_only pW, ((ob 2), (ob 2)), { tape := [yes, ok (ob 5), ok (ob 5), ok (ob 2), ok (ob 3), yes, ok (ob 0), ok (ob 2), ok (tupV [(ob 3), (ob 5), (ob 9)]), yes, ok (lstV [(ob 4)]), yes, yes] }
/-- `PurePath._parse_path`: without `len(_)` -/
theorem purePathParsePath_wrong3 : Refuted (parsePath_only pW) (parsePath (skip "len(_)" pW)) :=
  bad parsePath_only pW, ((ob 5), (ob 2)), { tape := [yes, ok (ob 1), ok (ob 5), ok (ob 0), ok (ob 5), no, ok (ob 5), ok (tupV [(ob 0), (ob 5), (ob 9)]), no, ok (ob 5), yes, ok (ob 1), no, ok (ob 3), is 2, is 1, ok (lstV [])] }
/-- `PurePath._parse_path`: the arguments of `_.startswith(_)` the other way round -/
theorem purePathParsePath_wrong4 : Refuted (parsePath_only pW) (parsePath (turn "_.startswith(_)" pW)) :=
  bad parsePath_only pW, ((ob 2), (ob 3)), { tape := [yes, ok (ob 5), ok (ob 0), ok (ob 0), ok (ob 2), yes, ok (ob 2), ok (ob 5), ok (tupV [(ob 1), (ob 1), (ob 9)]), no, ok (ob 3), yes, ok (ob 5), yes, ok (lstV [])] }
/-- `PurePath._parse_path`: the text '' in place of '.' -/
theorem purePathParsePath_wrong5 : Refuted (parsePath_only pW) (parsePath (text' "." "" pW)) :=
  bad parsePath_only pW, ((ob 2), (ob 2)), { tape := [yes, ok (ob 5), ok (ob 5), ok (ob 2), ok (ob 3), yes, ok (ob 0), ok (ob 2), ok (tupV [(ob 3), (ob 5), (ob 9)]), yes, ok (lstV [(ob 4)]), yes, yes] }
/-- `PurePath._parse_path`: `_.split(_)` in place of `_.startswith(_)` -/
theorem purePathParsePath_wrong6 : Refuted (parsePath_only pW) (parsePath (swap "_.startswith(_)" "_.split(_)" pW)) :=
  bad parsePath_only pW, ((ob 2), (ob 3)), { tape := [yes, ok (ob 5), ok (ob 0), ok (ob 0), ok (ob 2), yes, ok (ob 2), ok (ob 5), ok (tupV [(ob 1), (ob 1), (ob 9)]), no, ok (ob 3), yes, ok (ob 5), yes, ok (lstV [])] }
end PyLean.TextLibs.Pl
