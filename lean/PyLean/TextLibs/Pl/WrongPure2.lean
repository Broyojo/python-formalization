import PyLean.TextLibs.Pl.Tape

/-! Wrong functions: none of them fulfils the statement of the function that it is made of. -/

namespace PyLean.TextLibs.Pl
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
/-- `PurePath._parse_pattern`: `sep` in place of `parser` -/
theorem purePathParsePattern_wrong1 : Refuted (parsePattern_only pW) (parsePattern (swap "parser" "sep" pW)) :=
  bad parsePattern_only pW, ((ob 1), (ob 0)), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `PurePath._parse_pattern`: the opposite of what `_ != _` says -/
theorem purePathParsePattern_wrong2 : Refuted (parsePattern_only pW) (parsePattern (deny "_ != _" pW)) :=
  bad parsePattern_only pW, ((ob 4), (ob 4)), { tape := [ok (ob 5), ok (tupV [(ob 4), (ob 3), (ob 3)]), no, no, ok (ob 3), ok (ob 5), ok (ob 5), ok (ob 4), no, ok (lstV [(ob 3), (ob 2)]), no, yes, no, ok (ob 3), { t := [] }] }
/-- `PurePath._parse_pattern`: without `_.splitroot(_)` -/
theorem purePathParsePattern_wrong3 : Refuted (parsePattern_only pW) (parsePattern (skip "_.splitroot(_)" pW)) :=
  bad parsePattern_only pW, ((ob 1), (ob 5)), { tape := [ok (ob 0), { raise := some (errV "ValueError" 1) }] }
/-- `PurePath._parse_pattern`: the arguments of `_.splitroot(_)` the other way round -/
theorem purePathParsePattern_wrong4 : Refuted (parsePattern_only pW) (parsePattern (turn "_.splitroot(_)" pW)) :=
  bad parsePattern_only pW, ((ob 1), (ob 5)), { tape := [ok (ob 0), { raise := some (errV "ValueError" 1) }] }
/-- `PurePath.as_posix`: `sep` in place of `parser` -/
theorem purePathAsPosix_wrong1 : Refuted (asPosix_only pW) (asPosix (swap "parser" "sep" pW)) :=
  bad asPosix_only pW, (ob 3), { tape := [ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 5)] }
/-- `PurePath.as_posix`: without `str(_)` -/
theorem purePathAsPosix_wrong2 : Refuted (asPosix_only pW) (asPosix (skip "str(_)" pW)) :=
  bad asPosix_only pW, (ob 3), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `PurePath.as_posix`: the arguments of `_.replace(_, _)` the other way round -/
theorem purePathAsPosix_wrong3 : Refuted (asPosix_only pW) (asPosix (turn "_.replace(_, _)" pW)) :=
  bad asPosix_only pW, (ob 3), { tape := [ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 5)] }
/-- `PurePath.as_posix`: the text '\\' in place of '/' -/
theorem purePathAsPosix_wrong4 : Refuted (asPosix_only pW) (asPosix (text' "/" "\\" pW)) :=
  bad asPosix_only pW, (ob 3), { tape := [ok (ob 5), ok (ob 3), ok (ob 5), ok (ob 5)] }
/-- `PurePath._raw_path`: `parser` in place of `_raw_paths` -/
theorem purePathRawPath_wrong1 : Refuted (rawPath_only pW) (rawPath (swap "_raw_paths" "parser" pW)) :=
  bad rawPath_only pW, (ob 0), { tape := [ok (lstV [])] }
/-- `PurePath._raw_path`: without `_.join(*_)` -/
theorem purePathRawPath_wrong2 : Refuted (rawPath_only pW) (rawPath (skip "_.join(*_)" pW)) :=
  bad rawPath_only pW, (ob 5), { tape := [ok (lstV [(ob 4), (ob 3)]), ok (ob 4), ok (ob 4)] }
/-- `PurePath._raw_path`: the arguments of `_.join(*_)` the other way round -/
theorem purePathRawPath_wrong3 : Refuted (rawPath_only pW) (rawPath (turn "_.join(*_)" pW)) :=
  bad rawPath_only pW, (ob 5), { tape := [ok (lstV [(ob 4), (ob 3)]), ok (ob 4), ok (ob 4)] }
/-- `PurePath._raw_path`: the text '.' in place of '' -/
theorem purePathRawPath_wrong4 : Refuted (rawPath_only pW) (rawPath (text' "" "." pW)) :=
  bad rawPath_only pW, (ob 0), { tape := [ok (lstV [])] }
/-- `PurePath.drive`: `_raw_path` in place of `_drv` -/
theorem purePathDrive_wrong1 : Refuted (parsed_only pW "_drv") (parsed (swap "_drv" "_raw_path" pW) "_drv") :=
  bad parsed_only pW "_drv", (ob 2), { tape := [ok (ob 1)] }
/-- `PurePath.drive`: no `except AttributeError` -/
theorem purePathDrive_wrong2 : Refuted (parsed_only pW "_drv") (parsed (lose "AttributeError" pW) "_drv") :=
  bad parsed_only pW "_drv", (ob 0), { tape := [{ raise := some (errV "AttributeError" 2) }, { raise := some (errV "AttributeError" 0) }] }
/-- `PurePath.drive`: without `_._parse_path(_)` -/
theorem purePathDrive_wrong3 : Refuted (parsed_only pW "_drv") (parsed (skip "_._parse_path(_)" pW) "_drv") :=
  bad parsed_only pW "_drv", (ob 5), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 3), { raise := some (errV "AttributeError" 1) }] }
/-- `PurePath.drive`: the arguments of `_._parse_path(_)` the other way round -/
theorem purePathDrive_wrong4 : Refuted (parsed_only pW "_drv") (parsed (turn "_._parse_path(_)" pW) "_drv") :=
  bad parsed_only pW "_drv", (ob 5), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 3), { raise := some (errV "AttributeError" 1) }] }
/-- `PurePath.root`: `_raw_path` in place of `_root` -/
theorem purePathRoot_wrong1 : Refuted (parsed_only pW "_root") (parsed (swap "_root" "_raw_path" pW) "_root") :=
  bad parsed_only pW "_root", (ob 3), { tape := [ok (ob 4)] }
/-- `PurePath.root`: no `except AttributeError` -/
theorem purePathRoot_wrong2 : Refuted (parsed_only pW "_root") (parsed (lose "AttributeError" pW) "_root") :=
  bad parsed_only pW "_root", (ob 3), { tape := [{ raise := some (errV "AttributeError" 0) }, { raise := some (errV "AttributeError" 0) }] }
/-- `PurePath.root`: without `_._parse_path(_)` -/
theorem purePathRoot_wrong3 : Refuted (parsed_only pW "_root") (parsed (skip "_._parse_path(_)" pW) "_root") :=
  bad parsed_only pW "_root", (ob 4), { tape := [{ raise := some (errV "AttributeError" 1) }, ok (ob 5), ok (tupV [(ob 4), (ob 1), (ob 4)]), ok (ob 2), ok (ob 1), ok (ob 4), ok (ob 2)] }
/-- `PurePath.root`: the arguments of `_._parse_path(_)` the other way round -/
theorem purePathRoot_wrong4 : Refuted (parsed_only pW "_root") (parsed (turn "_._parse_path(_)" pW) "_root") :=
  bad parsed_only pW "_root", (ob 4), { tape := [{ raise := some (errV "AttributeError" 1) }, ok (ob 5), ok (tupV [(ob 4), (ob 1), (ob 4)]), ok (ob 2), ok (ob 1), ok (ob 4), ok (ob 2)] }
/-- `PurePath._tail`: `_raw_path` in place of `_tail_cached` -/
theorem purePathTail_wrong1 : Refuted (parsed_only pW "_tail_cached") (parsed (swap "_tail_cached" "_raw_path" pW) "_tail_cached") :=
  bad parsed_only pW "_tail_cached", (ob 2), { tape := [ok (ob 0)] }
/-- `PurePath._tail`: no `except AttributeError` -/
theorem purePathTail_wrong2 : Refuted (parsed_only pW "_tail_cached") (parsed (lose "AttributeError" pW) "_tail_cached") :=
  bad parsed_only pW "_tail_cached", (ob 3), { tape := [{ raise := some (errV "AttributeError" 0) }, { raise := some (errV "AttributeError" 0) }] }
/-- `PurePath._tail`: without `_._parse_path(_)` -/
theorem purePathTail_wrong3 : Refuted (parsed_only pW "_tail_cached") (parsed (skip "_._parse_path(_)" pW) "_tail_cached") :=
  bad parsed_only pW "_tail_cached", (ob 1), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 5), { raise := some (errV "AttributeError" 1) }] }
/-- `PurePath._tail`: the arguments of `_._parse_path(_)` the other way round -/
theorem purePathTail_wrong4 : Refuted (parsed_only pW "_tail_cached") (parsed (turn "_._parse_path(_)" pW) "_tail_cached") :=
  bad parsed_only pW "_tail_cached", (ob 1), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 5), { raise := some (errV "AttributeError" 1) }] }
/-- `PurePath.anchor`: `root` in place of `drive` -/
theorem purePathAnchor_wrong1 : Refuted (anchor_only pW) (anchor (swap "drive" "root" pW)) :=
  bad anchor_only pW, (ob 1), { tape := [ok (ob 2), ok (ob 3), ok (ob 2)] }
/-- `PurePath.anchor`: without `_ + _` -/
theorem purePathAnchor_wrong2 : Refuted (anchor_only pW) (anchor (skip "_ + _" pW)) :=
  bad anchor_only pW, (ob 1), { tape := [ok (ob 2), ok (ob 3), ok (ob 2)] }
/-- `PurePath.anchor`: the arguments of `_ + _` the other way round -/
theorem purePathAnchor_wrong3 : Refuted (anchor_only pW) (anchor (turn "_ + _" pW)) :=
  bad anchor_only pW, (ob 1), { tape := [ok (ob 2), ok (ob 3), ok (ob 2)] }
/-- `PurePath.anchor`: `drive` in place of `root` -/
theorem purePathAnchor_wrong4 : Refuted (anchor_only pW) (anchor (swap "root" "drive" pW)) :=
  bad anchor_only pW, (ob 1), { tape := [ok (ob 2), ok (ob 3), ok (ob 2)] }
/-- `PurePath.parts`: `root` in place of `drive` -/
theorem purePathParts_wrong1 : Refuted (parts_only pW) (parts (swap "drive" "root" pW)) :=
  bad parts_only pW, (ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `PurePath.parts`: without `_ + _` -/
theorem purePathParts_wrong2 : Refuted (parts_only pW) (parts (skip "_ + _" pW)) :=
  bad parts_only pW, (ob 2), { tape := [ok (ob 4), yes, ok (ob 2), ok (ob 0), ok (ob 1), ok (lstV [])] }
/-- `PurePath.parts`: the arguments of `_ + _` the other way round -/
theorem purePathParts_wrong3 : Refuted (parts_only pW) (parts (turn "_ + _" pW)) :=
  bad parts_only pW, (ob 2), { tape := [ok (ob 4), yes, ok (ob 2), ok (ob 0), ok (ob 1), ok (lstV [])] }
/-- `PurePath.parts`: `_tail` in place of `drive` -/
theorem purePathParts_wrong4 : Refuted (parts_only pW) (parts (swap "drive" "_tail" pW)) :=
  bad parts_only pW, (ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `PurePath.parent`: `root` in place of `drive` -/
theorem purePathParent_wrong1 : Refuted (parent_only pW) (parent (swap "drive" "root" pW)) :=
  bad parent_only pW, (ob 0), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `PurePath.parent`: without `_[:_]` -/
theorem purePathParent_wrong2 : Refuted (parent_only pW) (parent (skip "_[:_]" pW)) :=
  bad parent_only pW, (ob 5), { tape := [ok (ob 4), ok (ob 3), ok (ob 2), yes, ok (ob 0), ok (ob 2)] }
/-- `PurePath.parent`: 0 in place of -1 -/
theorem purePathParent_wrong3 : Refuted (parent_only pW) (parent (int' (-1) (0) pW)) :=
  bad parent_only pW, (ob 5), { tape := [ok (ob 4), ok (ob 3), ok (ob 2), yes, ok (ob 0), ok (ob 2)] }
/-- `PurePath.parent`: the arguments of `_[:_]` the other way round -/
theorem purePathParent_wrong4 : Refuted (parent_only pW) (parent (turn "_[:_]" pW)) :=
  bad parent_only pW, (ob 5), { tape := [ok (ob 4), ok (ob 3), ok (ob 2), yes, ok (ob 0), ok (ob 2)] }
/-- `PurePath.parents`: `_.parents()` in place of `_PathParents(_)` -/
theorem purePathParents_wrong1 : Refuted (parents_only pW) (parents (swap "_PathParents(_)" "_.parents()" pW)) :=
  bad parents_only pW, (ob 2), { tape := [ok (ob 3)] }
/-- `PurePath.parents`: without `_PathParents(_)` -/
theorem purePathParents_wrong2 : Refuted (parents_only pW) (parents (skip "_PathParents(_)" pW)) :=
  bad parents_only pW, (ob 2), { tape := [ok (ob 3)] }
/-- `PurePath.parents`: None in place of its value -/
theorem purePathParents_wrong3 : Refuted (parents_only pW) (fun a => forget (parents pW a)) :=
  bad parents_only pW, (ob 2), { tape := [ok (ob 3)] }
/-- `PurePath.parents`: gives None where it has to raise -/
theorem purePathParents_wrong4 : Refuted (parents_only pW) (fun a => mute (.at 0 []) (parents pW a)) :=
  bad parents_only pW, (ob 0), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `PurePath.name`: without `_[_]` -/
theorem purePathName_wrong1 : Refuted (name_only pW) (name (skip "_[_]" pW)) :=
  bad name_only pW, (ob 2), { tape := [ok (ob 1), yes, ok (ob 5)] }
/-- `PurePath.name`: 0 in place of -1 -/
theorem purePathName_wrong2 : Refuted (name_only pW) (name (int' (-1) (0) pW)) :=
  bad name_only pW, (ob 2), { tape := [ok (ob 1), yes, ok (ob 5)] }
/-- `PurePath.name`: the arguments of `_[_]` the other way round -/
theorem purePathName_wrong3 : Refuted (name_only pW) (name (turn "_[_]" pW)) :=
  bad name_only pW, (ob 2), { tape := [ok (ob 1), yes, ok (ob 5)] }
/-- `PurePath.name`: the text '.' in place of '' -/
theorem purePathName_wrong4 : Refuted (name_only pW) (name (text' "" "." pW)) :=
  bad name_only pW, (ob 1), { tape := [ok (ob 0), no] }
/-- `PurePath.with_name`: `parser` in place of `drive` -/
theorem purePathWithName_wrong1 : Refuted (withName_only pW) (withName (swap "drive" "parser" pW)) :=
  bad withName_only pW, ((ob 4), (ob 0)), { tape := [ok (ob 5), yes, ok (ob 1), no, ok (ob 3), yes, ok (ob 0), no, no, ok (ob 2), ok (ob 0), yes, ok (ob 5), ok (ob 3), ok (ob 2), ok (ob 5)] }
/-- `PurePath.with_name`: the opposite of what `_ == _` says -/
theorem purePathWithName_wrong2 : Refuted (withName_only pW) (withName (deny "_ == _" pW)) :=
  bad withName_only pW, ((ob 1), (ob 4)), { tape := [ok (ob 5), yes, ok (ob 4), no, ok (ob 1), no, yes, { t := [] }] }
/-- `PurePath.with_name`: without `_[_] = _` -/
theorem purePathWithName_wrong3 : Refuted (withName_only pW) (withName (skip "_[_] = _" pW)) :=
  bad withName_only pW, ((ob 4), (ob 0)), { tape := [ok (ob 5), yes, ok (ob 1), no, ok (ob 3), yes, ok (ob 0), no, no, ok (ob 2), ok (ob 0), yes, ok (ob 5), ok (ob 3), ok (ob 2), ok (ob 5)] }
/-- `PurePath.with_name`: 0 in place of -1 -/
theorem purePathWithName_wrong4 : Refuted (withName_only pW) (withName (int' (-1) (0) pW)) :=
  bad withName_only pW, ((ob 4), (ob 0)), { tape := [ok (ob 5), yes, ok (ob 1), no, ok (ob 3), yes, ok (ob 0), no, no, ok (ob 2), ok (ob 0), yes, ok (ob 5), ok (ob 3), ok (ob 2), ok (ob 5)] }
/-- `PurePath.with_name`: the arguments of `_._from_parsed_parts(_, _, _)` the other way round -/
theorem purePathWithName_wrong5 : Refuted (withName_only pW) (withName (turn "_._from_parsed_parts(_, _, _)" pW)) :=
  bad withName_only pW, ((ob 4), (ob 0)), { tape := [ok (ob 5), yes, ok (ob 1), no, ok (ob 3), yes, ok (ob 0), no, no, ok (ob 2), ok (ob 0), yes, ok (ob 5), ok (ob 3), ok (ob 2), ok (ob 5)] }
/-- `PurePath.with_name`: the text '' in place of 'a has an empty name' -/
theorem purePathWithName_wrong6 : Refuted (withName_only pW) (withName (text' "a has an empty name" "" pW)) :=
  bad withName_only pW, ((ob 2), (ob 4)), { tape := [ok (ob 4), yes, ok (ob 5), no, ok (ob 0), yes, ok (ob 4), no, no, ok (ob 4), ok (ob 5), no, { t := [97] }] }
/-- `PurePath.with_stem`: `_ + _` in place of `_.with_name(_)` -/
theorem purePathWithStem_wrong1 : Refuted (withStem_only pW) (withStem (swap "_.with_name(_)" "_ + _" pW)) :=
  bad withStem_only pW, ((ob 4), (ob 5)), { tape := [ok (ob 3), no, ok (ob 3)] }
/-- `PurePath.with_stem`: without `_.with_name(_)` -/
theorem purePathWithStem_wrong2 : Refuted (withStem_only pW) (withStem (skip "_.with_name(_)" pW)) :=
  bad withStem_only pW, ((ob 4), (ob 5)), { tape := [ok (ob 3), no, ok (ob 3)] }
/-- `PurePath.with_stem`: the arguments of `_.with_name(_)` the other way round -/
theorem purePathWithStem_wrong3 : Refuted (withStem_only pW) (withStem (turn "_.with_name(_)" pW)) :=
  bad withStem_only pW, ((ob 4), (ob 5)), { tape := [ok (ob 3), no, ok (ob 3)] }
/-- `PurePath.with_stem`: the text '' in place of ' has a non-empty suffix' -/
theorem purePathWithStem_wrong4 : Refuted (withStem_only pW) (withStem (text' " has a non-empty suffix" "" pW)) :=
  bad withStem_only pW, ((ob 4), (ob 2)), { tape := [ok (ob 5), yes, no, { t := [] }] }
/-- `PurePath.with_suffix`: `_.startswith(_)` in place of `_ + _` -/
theorem purePathWithSuffix_wrong1 : Refuted (withSuffix_only pW) (withSuffix (swap "_ + _" "_.startswith(_)" pW)) :=
  bad withSuffix_only pW, ((ob 1), (ob 1)), { tape := [ok (ob 2), yes, no, ok (ob 5), ok (ob 1)] }
/-- `PurePath.with_suffix`: without `_ + _` -/
theorem purePathWithSuffix_wrong2 : Refuted (withSuffix_only pW) (withSuffix (skip "_ + _" pW)) :=
  bad withSuffix_only pW, ((ob 1), (ob 1)), { tape := [ok (ob 2), yes, no, ok (ob 5), ok (ob 1)] }
/-- `PurePath.with_suffix`: the arguments of `_ + _` the other way round -/
theorem purePathWithSuffix_wrong3 : Refuted (withSuffix_only pW) (withSuffix (turn "_ + _" pW)) :=
  bad withSuffix_only pW, ((ob 1), (ob 1)), { tape := [ok (ob 2), yes, no, ok (ob 5), ok (ob 1)] }
/-- `PurePath.with_suffix`: the text '' in place of ' has an empty name' -/
theorem purePathWithSuffix_wrong4 : Refuted (withSuffix_only pW) (withSuffix (text' " has an empty name" "" pW)) :=
  bad withSuffix_only pW, ((ob 3), (ob 5)), { tape := [ok (ob 3), no, { t := [] }] }
/-- `PurePath.stem`: `_[:_]` in place of `_.rfind(_)` -/
theorem purePathStem_wrong1 : Refuted (stem_only pW) (stem (swap "_.rfind(_)" "_[:_]" pW)) :=
  bad stem_only pW, (ob 2), { tape := [ok (ob 1), is (-1)] }
/-- `PurePath.stem`: without `_.rfind(_)` -/
theorem purePathStem_wrong2 : Refuted (stem_only pW) (stem (skip "_.rfind(_)" pW)) :=
  bad stem_only pW, (ob 2), { tape := [ok (ob 1), is (-1)] }
/-- `PurePath.stem`: 2 in place of 1 -/
theorem purePathStem_wrong3 : Refuted (stem_only pW) (stem (int' (1) (2) pW)) :=
  bad stem_only pW, (ob 0), { tape := [ok (ob 1), is 1, ok (ob 3), ok (ob 0), yes] }
/-- `PurePath.stem`: the arguments of `_[:_]` the other way round -/
theorem purePathStem_wrong4 : Refuted (stem_only pW) (stem (turn "_[:_]" pW)) :=
  bad stem_only pW, (ob 0), { tape := [ok (ob 1), is 1, ok (ob 3), ok (ob 0), yes] }
/-- `PurePath.suffix`: `_.rfind(_)` in place of `_.lstrip(_)` -/
theorem purePathSuffix_wrong1 : Refuted (suffix_only pW) (suffix (swap "_.lstrip(_)" "_.rfind(_)" pW)) :=
  bad suffix_only pW, (ob 0), { tape := [ok (ob 0), ok (ob 4), is (-1)] }
/-- `PurePath.suffix`: without `_.lstrip(_)` -/
theorem purePathSuffix_wrong2 : Refuted (suffix_only pW) (suffix (skip "_.lstrip(_)" pW)) :=
  bad suffix_only pW, (ob 0), { tape := [ok (ob 0), ok (ob 4), is (-1)] }
/-- `PurePath.suffix`: 3 in place of 2 -/
theorem purePathSuffix_wrong3 : Refuted (suffix_only pW) (suffix (int' (2) (3) pW)) :=
  bad suffix_only pW, (ob 1), { tape := [ok (ob 1), ok (ob 1), is 2, ok (ob 2)] }
/-- `PurePath.suffix`: the arguments of `_.lstrip(_)` the other way round -/
theorem purePathSuffix_wrong4 : Refuted (suffix_only pW) (suffix (turn "_.lstrip(_)" pW)) :=
  bad suffix_only pW, (ob 0), { tape := [ok (ob 0), ok (ob 4), is (-1)] }
/-- `PurePath.suffixes`: `_.split(_)` in place of `_.lstrip(_)` -/
theorem purePathSuffixes_wrong1 : Refuted (suffixes_only pW) (suffixes (swap "_.lstrip(_)" "_.split(_)" pW)) :=
  bad suffixes_only pW, (ob 1), { tape := [ok (ob 1), { raise := some (errV "OSError" 0) }] }
/-- `PurePath.suffixes`: without `_.lstrip(_)` -/
theorem purePathSuffixes_wrong2 : Refuted (suffixes_only pW) (suffixes (skip "_.lstrip(_)" pW)) :=
  bad suffixes_only pW, (ob 1), { tape := [ok (ob 1), { raise := some (errV "OSError" 0) }] }
/-- `PurePath.suffixes`: 2 in place of 1 -/
theorem purePathSuffixes_wrong3 : Refuted (suffixes_only pW) (suffixes (int' (1) (2) pW)) :=
  bad suffixes_only pW, (ob 4), { tape := [ok (ob 4), ok (ob 1), ok (ob 0), ok (lstV [])] }
/-- `PurePath.suffixes`: the arguments of `_.lstrip(_)` the other way round -/
theorem purePathSuffixes_wrong4 : Refuted (suffixes_only pW) (suffixes (turn "_.lstrip(_)" pW)) :=
  bad suffixes_only pW, (ob 1), { tape := [ok (ob 1), { raise := some (errV "OSError" 0) }] }
/-- `PurePath.relative_to`: `parents` in place of `name` -/
theorem purePathRelativeTo_wrong1 : Refuted (relativeTo_only pW 10) (relativeTo (swap "name" "parents" pW) 10) :=
  bad relativeTo_only pW 10, ((ob 0), (ob 4), (some (.at 1 [1]))), { tape := [yes, ok (ob 2), ok (ob 4), { o := (ob 2), stop := false }, no, ok (ob 2), no, ok (ob 2), yes, ok (ob 3), { t := [] }] }
/-- `PurePath.relative_to`: the opposite of what `_ in _` says -/
theorem purePathRelativeTo_wrong2 : Refuted (relativeTo_only pW 10) (relativeTo (deny "_ in _" pW) 10) :=
  bad relativeTo_only pW 10, ((ob 5), (ob 1), none), { tape := [yes, ok (ob 1), ok (ob 2), { o := (ob 4), stop := false }, no, ok (ob 2), no, ok (ob 3), { t := [97] }, ok (ob 2), { t := [] }] }
/-- `PurePath.relative_to`: without `len(_)` -/
theorem purePathRelativeTo_wrong3 : Refuted (relativeTo_only pW 10) (relativeTo (skip "len(_)" pW) 10) :=
  bad relativeTo_only pW 10, ((ob 0), (ob 1), none), { tape := [yes, ok (ob 1), ok (ob 0), { o := (ob 4), stop := false }, yes, ok (ob 0), ok (ob 2), is 0, ok (lstV [(ob 4)]), ok (ob 5)] }
/-- `PurePath.relative_to`: 2 in place of 1 -/
theorem purePathRelativeTo_wrong4 : Refuted (relativeTo_only pW 10) (relativeTo (int' (1) (2) pW) 10) :=
  bad relativeTo_only pW 10, ((ob 5), (ob 0), none), { tape := [no, ok (ob 5), ok (ob 0), ok (ob 1), { o := (ob 5), stop := false }, no, ok (ob 2), yes, ok (ob 1), ok (ob 5), is 1, ok (lstV []), ok (ob 1)] }
/-- `PurePath.relative_to`: the arguments of `_[_:]` the other way round -/
theorem purePathRelativeTo_wrong5 : Refuted (relativeTo_only pW 10) (relativeTo (turn "_[_:]" pW) 10) :=
  bad relativeTo_only pW 10, ((ob 0), (ob 1), none), { tape := [yes, ok (ob 1), ok (ob 0), { o := (ob 4), stop := false }, yes, ok (ob 0), ok (ob 2), is 0, ok (lstV [(ob 4)]), ok (ob 5)] }
/-- `PurePath.relative_to`: the text '' in place of ' is not in the subpath of b/c' -/
theorem purePathRelativeTo_wrong6 : Refuted (relativeTo_only pW 10) (relativeTo (text' " is not in the subpath of b/c" "" pW) 10) :=
  bad relativeTo_only pW 10, ((ob 2), (ob 5), (some (ob 4))), { tape := [no, ok (ob 2), ok (ob 1), ok (ob 2), { o := (ob 2), stop := false }, no, ok (ob 5), no, no, ok (ob 3), { t := [] }, ok (ob 5), { t := [98, 47, 99] }] }
/-- `PurePath.is_relative_to`: `_.with_segments(_)` in place of `_ == _` -/
theorem purePathIsRelativeTo_wrong1 : Refuted (isRelativeTo_only pW) (isRelativeTo (swap "_ == _" "_.with_segments(_)" pW)) :=
  bad isRelativeTo_only pW, ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), yes] }
/-- `PurePath.is_relative_to`: the opposite of what `hasattr(_, 'with_segments')` says -/
theorem purePathIsRelativeTo_wrong2 : Refuted (isRelativeTo_only pW) (isRelativeTo (deny "hasattr(_, 'with_segments')" pW)) :=
  bad isRelativeTo_only pW, ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), yes] }
/-- `PurePath.is_relative_to`: without `hasattr(_, 'with_segments')` -/
theorem purePathIsRelativeTo_wrong3 : Refuted (isRelativeTo_only pW) (isRelativeTo (skip "hasattr(_, 'with_segments')" pW)) :=
  bad isRelativeTo_only pW, ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), yes] }
/-- `PurePath.is_relative_to`: the arguments of `_ == _` the other way round -/
theorem purePathIsRelativeTo_wrong4 : Refuted (isRelativeTo_only pW) (isRelativeTo (turn "_ == _" pW)) :=
  bad isRelativeTo_only pW, ((ob 2), (ob 1)), { tape := [yes, ok (ob 0), yes] }
/-- `PurePath.is_absolute`: `parser` in place of `_raw_paths` -/
theorem purePathIsAbsolute_wrong1 : Refuted (isAbsolute_only pW) (isAbsolute (swap "_raw_paths" "parser" pW)) :=
  bad isAbsolute_only pW, (ob 5), { tape := [ok (gl "posixpath"), ok (lstV [])] }
/-- `PurePath.is_absolute`: without `_.isabs(_)` -/
theorem purePathIsAbsolute_wrong2 : Refuted (isAbsolute_only pW) (isAbsolute (skip "_.isabs(_)" pW)) :=
  bad isAbsolute_only pW, (ob 4), { tape := [ok (ob 3), ok (ob 4), ok (ob 4)] }
/-- `PurePath.is_absolute`: the arguments of `_.isabs(_)` the other way round -/
theorem purePathIsAbsolute_wrong3 : Refuted (isAbsolute_only pW) (isAbsolute (turn "_.isabs(_)" pW)) :=
  bad isAbsolute_only pW, (ob 2), { tape := [ok (ob 2), ok (ob 4), ok (ob 0)] }
/-- `PurePath.is_absolute`: the text '\\' in place of '/' -/
theorem purePathIsAbsolute_wrong4 : Refuted (isAbsolute_only pW) (isAbsolute (text' "/" "\\" pW)) :=
  bad isAbsolute_only pW, (ob 5), { tape := [ok (gl "posixpath"), ok (lstV [(ob 5)]), ok (ob 3), yes] }
/-- `PurePath.as_uri`: `_ + _` in place of `_[_:]` -/
theorem purePathAsUri_wrong1 : Refuted (pureAsUri_only pW) (pureAsUri (swap "_[_:]" "_ + _" pW)) :=
  bad pureAsUri_only pW, (ob 1), { tape := [ok (ob 3), ok (ob 2), ok (ob 4), yes, ok (ob 4), is 2, ok (ob 5), yes, ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 2), ok (ob 2), ok (ob 5)] }
/-- `PurePath.as_uri`: the opposite of what `_ == _` says -/
theorem purePathAsUri_wrong2 : Refuted (pureAsUri_only pW) (pureAsUri (deny "_ == _" pW)) :=
  bad pureAsUri_only pW, (ob 1), { tape := [ok (ob 1), ok (ob 4), ok (ob 1), yes, ok (ob 1), is 2, ok (ob 1), no, { raise := some (errV "OSError" 2) }] }
/-- `PurePath.as_uri`: without `_[_:]` -/
theorem purePathAsUri_wrong3 : Refuted (pureAsUri_only pW) (pureAsUri (skip "_[_:]" pW)) :=
  bad pureAsUri_only pW, (ob 1), { tape := [ok (ob 3), ok (ob 2), ok (ob 4), yes, ok (ob 4), is 2, ok (ob 5), yes, ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 2), ok (ob 2), ok (ob 5)] }
/-- `PurePath.as_uri`: 3 in place of 2 -/
theorem purePathAsUri_wrong4 : Refuted (pureAsUri_only pW) (pureAsUri (int' (2) (3) pW)) :=
  bad pureAsUri_only pW, (ob 1), { tape := [ok (ob 3), ok (ob 2), ok (ob 4), yes, ok (ob 4), is 2, ok (ob 5), yes, ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 2), ok (ob 2), ok (ob 5)] }
/-- `PurePath.as_uri`: the arguments of `_[_:]` the other way round -/
theorem purePathAsUri_wrong5 : Refuted (pureAsUri_only pW) (pureAsUri (turn "_[_:]" pW)) :=
  bad pureAsUri_only pW, (ob 1), { tape := [ok (ob 3), ok (ob 2), ok (ob 4), yes, ok (ob 4), is 2, ok (ob 5), yes, ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 2), ok (ob 2), ok (ob 5)] }
/-- `PurePath.as_uri`: the text '' in place of 'file:///' -/
theorem purePathAsUri_wrong6 : Refuted (pureAsUri_only pW) (pureAsUri (text' "file:///" "" pW)) :=
  bad pureAsUri_only pW, (ob 1), { tape := [ok (ob 3), ok (ob 2), ok (ob 4), yes, ok (ob 4), is 2, ok (ob 5), yes, ok (ob 3), ok (ob 0), ok (ob 0), ok (ob 5), ok (ob 2), ok (ob 2), ok (ob 5)] }
/-- `PurePath.full_match`: `_.compile(_)` in place of `_.with_segments(_)` -/
theorem purePathFullMatch_wrong1 : Refuted (fullMatch_only pW) (fullMatch (swap "_.with_segments(_)" "_.compile(_)" pW)) :=
  bad fullMatch_only pW, ((ob 3), (ob 3), (some (.at 0 []))), { tape := [no, { raise := some (errV "OSError" 0) }] }
/-- `PurePath.full_match`: the opposite of what `hasattr(_, 'with_segments')` says -/
theorem purePathFullMatch_wrong2 : Refuted (fullMatch_only pW) (fullMatch (deny "hasattr(_, 'with_segments')" pW)) :=
  bad fullMatch_only pW, ((ob 3), (ob 3), (some (.at 0 []))), { tape := [no, { raise := some (errV "OSError" 0) }] }
/-- `PurePath.full_match`: without `hasattr(_, 'with_segments')` -/
theorem purePathFullMatch_wrong3 : Refuted (fullMatch_only pW) (fullMatch (skip "hasattr(_, 'with_segments')" pW)) :=
  bad fullMatch_only pW, ((ob 0), (ob 5), (some (.at 1 [0]))), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `PurePath.full_match`: the arguments of `_.with_segments(_)` the other way round -/
theorem purePathFullMatch_wrong4 : Refuted (fullMatch_only pW) (fullMatch (turn "_.with_segments(_)" pW)) :=
  bad fullMatch_only pW, ((ob 3), (ob 0), none), { tape := [no, { raise := some (errV "OSError" 2) }] }
/-- `PurePath.match`: `parts` in place of `sep` -/
theorem purePathMatch_wrong1 : Refuted (pureMatch_only pW) (pureMatch (swap "sep" "parts" pW)) :=
  bad pureMatch_only pW, ((ob 4), (ob 5), (some (.at 1 [0]))), { tape := [yes, ok (ob 4), ok (lstV [(ob 3)]), ok (ob 0), ok (lstV [(ob 2)]), ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 2), ok (.at 0 [])] }
/-- `PurePath.match`: the opposite of what `hasattr(_, 'with_segments')` says -/
theorem purePathMatch_wrong2 : Refuted (pureMatch_only pW) (pureMatch (deny "hasattr(_, 'with_segments')" pW)) :=
  bad pureMatch_only pW, ((ob 1), (ob 0), (some (.at 0 []))), { tape := [yes, { raise := some (errV "OSError" 0) }] }
/-- `PurePath.match`: without `_StringGlobber(_, _)` -/
theorem purePathMatch_wrong3 : Refuted (pureMatch_only pW) (pureMatch (skip "_StringGlobber(_, _)" pW)) :=
  bad pureMatch_only pW, ((ob 4), (ob 5), (some (.at 1 [0]))), { tape := [yes, ok (ob 4), ok (lstV [(ob 3)]), ok (ob 0), ok (lstV [(ob 2)]), ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 2), ok (.at 0 [])] }
/-- `PurePath.match`: the arguments of `_StringGlobber(_, _)` the other way round -/
theorem purePathMatch_wrong4 : Refuted (pureMatch_only pW) (pureMatch (turn "_StringGlobber(_, _)" pW)) :=
  bad pureMatch_only pW, ((ob 4), (ob 5), (some (.at 1 [0]))), { tape := [yes, ok (ob 4), ok (lstV [(ob 3)]), ok (ob 0), ok (lstV [(ob 2)]), ok (ob 3), ok (ob 1), ok (ob 4), ok (ob 2), ok (.at 0 [])] }
/-- `PurePath.match`: the text '' in place of 'empty pattern' -/
theorem purePathMatch_wrong5 : Refuted (pureMatch_only pW) (pureMatch (text' "empty pattern" "" pW)) :=
  bad pureMatch_only pW, ((ob 0), (ob 2), (some (.at 1 [0]))), { tape := [yes, ok (ob 5), ok (lstV []), ok (ob 3), ok (lstV [])] }
/-- `PurePath.match`: None is an object as any other -/
theorem purePathMatch_wrong6 : Refuted (pureMatch_only pW) (pureMatch (noNone pW)) :=
  bad pureMatch_only pW, ((ob 1), (ob 0), (some (.at 0 []))), { tape := [yes, { raise := some (errV "OSError" 0) }] }
end PyLean.TextLibs.Pl
