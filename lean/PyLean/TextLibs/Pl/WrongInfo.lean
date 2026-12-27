import PyLean.TextLibs.Pl.Tape

/-! Wrong functions: none of them fulfils the statement of the function that it is made of. -/

namespace PyLean.TextLibs.Pl
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
/-- `_Info.__init__`: `_entry` in place of `_path` -/
theorem infoOfInit_wrong1 : Refuted (infoInit_only pW) (infoInit (swap "_path" "_entry" pW)) :=
  bad infoInit_only pW, ((ob 3), (ob 4), (some (ob 5))), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `_Info.__init__`: without `_path` -/
theorem infoOfInit_wrong2 : Refuted (infoInit_only pW) (infoInit (skip "_path" pW)) :=
  bad infoInit_only pW, ((ob 3), (ob 4), (some (ob 5))), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `_Info.__init__`: `_stat_result` in place of `_path` -/
theorem infoOfInit_wrong3 : Refuted (infoInit_only pW) (infoInit (swap "_path" "_stat_result" pW)) :=
  bad infoInit_only pW, ((ob 3), (ob 4), (some (ob 5))), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `_Info.__init__`: without `_entry` -/
theorem infoOfInit_wrong4 : Refuted (infoInit_only pW) (infoInit (skip "_entry" pW)) :=
  bad infoInit_only pW, ((ob 3), (ob 0), none), { tape := [ok (ob 3), ok (ob 3), ok (ob 0), ok (ob 0)] }
/-- `_Info.__repr__`: the opposite of what `os.name == 'nt'` says -/
theorem infoOfRepr_wrong1 : Refuted (infoRepr_only pW) (infoRepr (deny "os.name == 'nt'" pW)) :=
  bad infoRepr_only pW, (ob 0), { tape := [yes] }
/-- `_Info.__repr__`: without `os.name == 'nt'` -/
theorem infoOfRepr_wrong2 : Refuted (infoRepr_only pW) (infoRepr (skip "os.name == 'nt'" pW)) :=
  bad infoRepr_only pW, (ob 0), { tape := [yes] }
/-- `_Info.__repr__`: the text '' in place of '<WindowsPath.info>' -/
theorem infoOfRepr_wrong3 : Refuted (infoRepr_only pW) (infoRepr (text' "<WindowsPath.info>" "" pW)) :=
  bad infoRepr_only pW, (ob 0), { tape := [yes] }
/-- `_Info.__repr__`: None in place of its value -/
theorem infoOfRepr_wrong4 : Refuted (infoRepr_only pW) (fun a => forget (infoRepr pW a)) :=
  bad infoRepr_only pW, (ob 0), { tape := [yes] }
/-- `_Info._stat`: `_entry` in place of `_path` -/
theorem infoOfStat_wrong1 : Refuted (infoStat_only pW) (infoStat (swap "_path" "_entry" pW)) :=
  bad infoStat_only pW, ((ob 2), none), { tape := [ok (.at 0 []), ok (.at 0 []), ok (ob 3), ok (ob 4), ok (ob 3), ok (.at 0 [])] }
/-- `_Info._stat`: no `except OSError` -/
theorem infoOfStat_wrong2 : Refuted (infoStat_only pW) (infoStat (lose "OSError" pW)) :=
  bad infoStat_only pW, ((ob 2), none), { tape := [ok (.at 0 []), ok (.at 0 []), { raise := some (errV "OSError" 1) }, ok (ob 3)] }
/-- `_Info._stat`: without `os.stat(_)` -/
theorem infoOfStat_wrong3 : Refuted (infoStat_only pW) (infoStat (skip "os.stat(_)" pW)) :=
  bad infoStat_only pW, ((ob 2), none), { tape := [ok (.at 0 []), ok (.at 0 []), ok (ob 3), ok (ob 4), ok (ob 3), ok (.at 0 [])] }
/-- `_Info._stat`: the arguments of `_.stat(follow_symlinks=_)` the other way round -/
theorem infoOfStat_wrong4 : Refuted (infoStat_only pW) (infoStat (turn "_.stat(follow_symlinks=_)" pW)) :=
  bad infoStat_only pW, ((ob 3), (some (.at 1 [0]))), { tape := [ok (ob 4), yes, ok (ob 4), ok (ob 3)] }
/-- `_Info._stat`: `_stat_result` in place of `_path` -/
theorem infoOfStat_wrong5 : Refuted (infoStat_only pW) (infoStat (swap "_path" "_stat_result" pW)) :=
  bad infoStat_only pW, ((ob 2), none), { tape := [ok (.at 0 []), ok (.at 0 []), ok (ob 3), ok (ob 4), ok (ob 3), ok (.at 0 [])] }
/-- `_Info._stat`: no `except ValueError` -/
theorem infoOfStat_wrong6 : Refuted (infoStat_only pW) (infoStat (lose "ValueError" pW)) :=
  bad infoStat_only pW, ((ob 1), none), { tape := [ok (.at 0 []), ok (.at 0 []), { raise := some (errV "ValueError" 1) }, ok (ob 3)] }
/-- `_Info.exists`: `_lstat_result` in place of `_entry` -/
theorem infoOfExists_wrong1 : Refuted (infoExists_only pW) (infoExists (swap "_entry" "_lstat_result" pW)) :=
  bad infoExists_only pW, ((ob 5), (some (.at 1 [0]))), { tape := [ok (ob 3), yes] }
/-- `_Info.exists`: no `except OSError` -/
theorem infoOfExists_wrong2 : Refuted (infoExists_only pW) (infoExists (lose "OSError" pW)) :=
  bad infoExists_only pW, ((ob 0), (some (.at 1 [0]))), { tape := [ok (.at 0 []), ok (.at 0 []), { raise := some (errV "OSError" 0) }] }
/-- `_Info.exists`: without `_._stat(follow_symlinks=_)` -/
theorem infoOfExists_wrong3 : Refuted (infoExists_only pW) (infoExists (skip "_._stat(follow_symlinks=_)" pW)) :=
  bad infoExists_only pW, ((ob 4), none), { tape := [ok (.at 0 []), ok (.at 0 []), ok (ob 0)] }
/-- `_Info.exists`: the arguments of `_._stat(follow_symlinks=_)` the other way round -/
theorem infoOfExists_wrong4 : Refuted (infoExists_only pW) (infoExists (turn "_._stat(follow_symlinks=_)" pW)) :=
  bad infoExists_only pW, ((ob 4), none), { tape := [ok (.at 0 []), ok (.at 0 []), ok (ob 0)] }
/-- `_Info.is_dir`: `_.is_file(follow_symlinks=_)` in place of `_.is_dir(follow_symlinks=_)` -/
theorem infoOfIsDir_wrong1 : Refuted (infoKind_only pW "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)") (infoKind (swap "_.is_dir(follow_symlinks=_)" "_.is_file(follow_symlinks=_)" pW) "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)") :=
  bad infoKind_only pW "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)", ((ob 1), (some (.at 1 [1]))), { tape := [ok (ob 0), yes, ok (ob 0), ok (ob 0)] }
/-- `_Info.is_dir`: no `except ValueError` -/
theorem infoOfIsDir_wrong2 : Refuted (infoKind_only pW "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)") (infoKind (lose "ValueError" pW) "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)") :=
  bad infoKind_only pW "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)", ((ob 3), (some (ob 1))), { tape := [ok (ob 3), no, no, ok (.at 0 []), { raise := some (errV "ValueError" 1) }] }
/-- `_Info.is_dir`: without `_.is_dir(follow_symlinks=_)` -/
theorem infoOfIsDir_wrong3 : Refuted (infoKind_only pW "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)") (infoKind (skip "_.is_dir(follow_symlinks=_)" pW) "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)") :=
  bad infoKind_only pW "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)", ((ob 1), (some (.at 1 [1]))), { tape := [ok (ob 0), yes, ok (ob 0), ok (ob 0)] }
/-- `_Info.is_dir`: the arguments of `_.is_dir(follow_symlinks=_)` the other way round -/
theorem infoOfIsDir_wrong4 : Refuted (infoKind_only pW "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)") (infoKind (turn "_.is_dir(follow_symlinks=_)" pW) "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)") :=
  bad infoKind_only pW "_.is_dir(follow_symlinks=_)" "S_ISDIR(_)", ((ob 1), (some (.at 1 [1]))), { tape := [ok (ob 0), yes, ok (ob 0), ok (ob 0)] }
/-- `_Info.is_file`: `_.is_dir(follow_symlinks=_)` in place of `_.is_file(follow_symlinks=_)` -/
theorem infoOfIsFile_wrong1 : Refuted (infoKind_only pW "_.is_file(follow_symlinks=_)" "S_ISREG(_)") (infoKind (swap "_.is_file(follow_symlinks=_)" "_.is_dir(follow_symlinks=_)" pW) "_.is_file(follow_symlinks=_)" "S_ISREG(_)") :=
  bad infoKind_only pW "_.is_file(follow_symlinks=_)" "S_ISREG(_)", ((ob 3), (some (ob 3))), { tape := [ok (ob 4), yes, ok (ob 4), ok (ob 3)] }
/-- `_Info.is_file`: no `except ValueError` -/
theorem infoOfIsFile_wrong2 : Refuted (infoKind_only pW "_.is_file(follow_symlinks=_)" "S_ISREG(_)") (infoKind (lose "ValueError" pW) "_.is_file(follow_symlinks=_)" "S_ISREG(_)") :=
  bad infoKind_only pW "_.is_file(follow_symlinks=_)" "S_ISREG(_)", ((ob 3), none), { tape := [ok (.at 0 []), ok (ob 3), { raise := some (errV "ValueError" 2) }] }
/-- `_Info.is_file`: without `_.is_file(follow_symlinks=_)` -/
theorem infoOfIsFile_wrong3 : Refuted (infoKind_only pW "_.is_file(follow_symlinks=_)" "S_ISREG(_)") (infoKind (skip "_.is_file(follow_symlinks=_)" pW) "_.is_file(follow_symlinks=_)" "S_ISREG(_)") :=
  bad infoKind_only pW "_.is_file(follow_symlinks=_)" "S_ISREG(_)", ((ob 3), (some (ob 3))), { tape := [ok (ob 4), yes, ok (ob 4), ok (ob 3)] }
/-- `_Info.is_file`: the arguments of `_.is_file(follow_symlinks=_)` the other way round -/
theorem infoOfIsFile_wrong4 : Refuted (infoKind_only pW "_.is_file(follow_symlinks=_)" "S_ISREG(_)") (infoKind (turn "_.is_file(follow_symlinks=_)" pW) "_.is_file(follow_symlinks=_)" "S_ISREG(_)") :=
  bad infoKind_only pW "_.is_file(follow_symlinks=_)" "S_ISREG(_)", ((ob 3), (some (ob 3))), { tape := [ok (ob 4), yes, ok (ob 4), ok (ob 3)] }
/-- `_Info.is_symlink`: `S_ISREG(_)` in place of `S_ISLNK(_)` -/
theorem infoOfIsSymlink_wrong1 : Refuted (infoSymlink_only pW) (infoSymlink (swap "S_ISLNK(_)" "S_ISREG(_)" pW)) :=
  bad infoSymlink_only pW, (ob 2), { tape := [ok (.at 0 []), ok (.at 0 []), ok (ob 1), ok (ob 3), ok (ob 4)] }
/-- `_Info.is_symlink`: no `except OSError` -/
theorem infoOfIsSymlink_wrong2 : Refuted (infoSymlink_only pW) (infoSymlink (lose "OSError" pW)) :=
  bad infoSymlink_only pW, (ob 4), { tape := [ok (ob 3), yes, { raise := some (errV "OSError" 0) }] }
/-- `_Info.is_symlink`: without `_.is_symlink()` -/
theorem infoOfIsSymlink_wrong3 : Refuted (infoSymlink_only pW) (infoSymlink (skip "_.is_symlink()" pW)) :=
  bad infoSymlink_only pW, (ob 2), { tape := [ok (ob 0), yes, ok (ob 0), ok (ob 4)] }
/-- `_Info.is_symlink`: the arguments of `_._stat(follow_symlinks=_)` the other way round -/
theorem infoOfIsSymlink_wrong4 : Refuted (infoSymlink_only pW) (infoSymlink (turn "_._stat(follow_symlinks=_)" pW)) :=
  bad infoSymlink_only pW, (ob 2), { tape := [ok (.at 0 []), ok (.at 0 []), ok (ob 1), ok (ob 3), ok (ob 4)] }
/-- `_Info._posix_permissions`: `S_IFMT(_)` in place of `S_IMODE(_)` -/
theorem infoOfPosixPermissions_wrong1 : Refuted (infoPermissions_only pW) (infoPermissions (swap "S_IMODE(_)" "S_IFMT(_)" pW)) :=
  bad infoPermissions_only pW, ((ob 2), none), { tape := [ok (ob 1), ok (ob 1), ok (ob 3)] }
/-- `_Info._posix_permissions`: without `_._stat(follow_symlinks=_)` -/
theorem infoOfPosixPermissions_wrong2 : Refuted (infoPermissions_only pW) (infoPermissions (skip "_._stat(follow_symlinks=_)" pW)) :=
  bad infoPermissions_only pW, ((ob 2), none), { tape := [ok (ob 1), ok (ob 1), ok (ob 3)] }
/-- `_Info._posix_permissions`: the arguments of `_._stat(follow_symlinks=_)` the other way round -/
theorem infoOfPosixPermissions_wrong3 : Refuted (infoPermissions_only pW) (infoPermissions (turn "_._stat(follow_symlinks=_)" pW)) :=
  bad infoPermissions_only pW, ((ob 2), none), { tape := [ok (ob 1), ok (ob 1), ok (ob 3)] }
/-- `_Info._posix_permissions`: `st_uid` in place of `st_mode` -/
theorem infoOfPosixPermissions_wrong4 : Refuted (infoPermissions_only pW) (infoPermissions (swap "st_mode" "st_uid" pW)) :=
  bad infoPermissions_only pW, ((ob 2), none), { tape := [ok (ob 1), ok (ob 1), ok (ob 3)] }
/-- `_Info._file_id`: `st_ino` in place of `st_dev` -/
theorem infoOfFileId_wrong1 : Refuted (infoFileId_only pW) (infoFileId (swap "st_dev" "st_ino" pW)) :=
  bad infoFileId_only pW, ((ob 0), none), { tape := [ok (ob 5), ok (ob 1), ok (ob 2)] }
/-- `_Info._file_id`: without `_._stat(follow_symlinks=_)` -/
theorem infoOfFileId_wrong2 : Refuted (infoFileId_only pW) (infoFileId (skip "_._stat(follow_symlinks=_)" pW)) :=
  bad infoFileId_only pW, ((ob 0), none), { tape := [ok (ob 5), ok (ob 1), ok (ob 2)] }
/-- `_Info._file_id`: the arguments of `_._stat(follow_symlinks=_)` the other way round -/
theorem infoOfFileId_wrong3 : Refuted (infoFileId_only pW) (infoFileId (turn "_._stat(follow_symlinks=_)" pW)) :=
  bad infoFileId_only pW, ((ob 0), none), { tape := [ok (ob 5), ok (ob 1), ok (ob 2)] }
/-- `_Info._file_id`: `st_dev` in place of `st_ino` -/
theorem infoOfFileId_wrong4 : Refuted (infoFileId_only pW) (infoFileId (swap "st_ino" "st_dev" pW)) :=
  bad infoFileId_only pW, ((ob 0), none), { tape := [ok (ob 5), ok (ob 1), ok (ob 2)] }
/-- `_Info._access_time_ns`: `st_mtime_ns` in place of `st_atime_ns` -/
theorem infoOfAccessTimeNs_wrong1 : Refuted (infoField_only pW "st_atime_ns") (infoField (swap "st_atime_ns" "st_mtime_ns" pW) "st_atime_ns") :=
  bad infoField_only pW "st_atime_ns", ((ob 1), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 2)] }
/-- `_Info._access_time_ns`: without `_._stat(follow_symlinks=_)` -/
theorem infoOfAccessTimeNs_wrong2 : Refuted (infoField_only pW "st_atime_ns") (infoField (skip "_._stat(follow_symlinks=_)" pW) "st_atime_ns") :=
  bad infoField_only pW "st_atime_ns", ((ob 1), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 2)] }
/-- `_Info._access_time_ns`: the arguments of `_._stat(follow_symlinks=_)` the other way round -/
theorem infoOfAccessTimeNs_wrong3 : Refuted (infoField_only pW "st_atime_ns") (infoField (turn "_._stat(follow_symlinks=_)" pW) "st_atime_ns") :=
  bad infoField_only pW "st_atime_ns", ((ob 1), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 2)] }
/-- `_Info._access_time_ns`: None in place of its value -/
theorem infoOfAccessTimeNs_wrong4 : Refuted (infoField_only pW "st_atime_ns") (fun a => forget (infoField pW "st_atime_ns" a)) :=
  bad infoField_only pW "st_atime_ns", ((ob 1), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 2)] }
/-- `_Info._mod_time_ns`: `st_ctime_ns` in place of `st_mtime_ns` -/
theorem infoOfModTimeNs_wrong1 : Refuted (infoField_only pW "st_mtime_ns") (infoField (swap "st_mtime_ns" "st_ctime_ns" pW) "st_mtime_ns") :=
  bad infoField_only pW "st_mtime_ns", ((ob 4), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 5)] }
/-- `_Info._mod_time_ns`: without `_._stat(follow_symlinks=_)` -/
theorem infoOfModTimeNs_wrong2 : Refuted (infoField_only pW "st_mtime_ns") (infoField (skip "_._stat(follow_symlinks=_)" pW) "st_mtime_ns") :=
  bad infoField_only pW "st_mtime_ns", ((ob 4), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 5)] }
/-- `_Info._mod_time_ns`: the arguments of `_._stat(follow_symlinks=_)` the other way round -/
theorem infoOfModTimeNs_wrong3 : Refuted (infoField_only pW "st_mtime_ns") (infoField (turn "_._stat(follow_symlinks=_)" pW) "st_mtime_ns") :=
  bad infoField_only pW "st_mtime_ns", ((ob 4), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 5)] }
/-- `_Info._mod_time_ns`: None in place of its value -/
theorem infoOfModTimeNs_wrong4 : Refuted (infoField_only pW "st_mtime_ns") (fun a => forget (infoField pW "st_mtime_ns" a)) :=
  bad infoField_only pW "st_mtime_ns", ((ob 4), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 5)] }
/-- `_Info._bsd_flags`: `st_mode` in place of `st_flags` -/
theorem infoOfBsdFlags_wrong1 : Refuted (infoField_only pW "st_flags") (infoField (swap "st_flags" "st_mode" pW) "st_flags") :=
  bad infoField_only pW "st_flags", ((ob 5), (some (.at 1 [0]))), { tape := [ok (ob 3), ok (ob 0)] }
/-- `_Info._bsd_flags`: without `_._stat(follow_symlinks=_)` -/
theorem infoOfBsdFlags_wrong2 : Refuted (infoField_only pW "st_flags") (infoField (skip "_._stat(follow_symlinks=_)" pW) "st_flags") :=
  bad infoField_only pW "st_flags", ((ob 5), (some (.at 1 [0]))), { tape := [ok (ob 3), ok (ob 0)] }
/-- `_Info._bsd_flags`: the arguments of `_._stat(follow_symlinks=_)` the other way round -/
theorem infoOfBsdFlags_wrong3 : Refuted (infoField_only pW "st_flags") (infoField (turn "_._stat(follow_symlinks=_)" pW) "st_flags") :=
  bad infoField_only pW "st_flags", ((ob 5), (some (.at 1 [0]))), { tape := [ok (ob 3), ok (ob 0)] }
/-- `_Info._bsd_flags`: None in place of its value -/
theorem infoOfBsdFlags_wrong4 : Refuted (infoField_only pW "st_flags") (fun a => forget (infoField pW "st_flags" a)) :=
  bad infoField_only pW "st_flags", ((ob 5), (some (.at 1 [0]))), { tape := [ok (ob 3), ok (ob 0)] }
/-- `_Info._xattrs`: `errno` in place of `_path` -/
theorem infoOfXattrs_wrong1 : Refuted (infoXattrs_only pW) (infoXattrs (swap "_path" "errno" pW)) :=
  bad infoXattrs_only pW, ((ob 3), (some (ob 4))), { tape := [ok (ob 0), ok (lstV [])] }
/-- `_Info._xattrs`: no `except OSError` -/
theorem infoOfXattrs_wrong2 : Refuted (infoXattrs_only pW) (infoXattrs (lose "OSError" pW)) :=
  bad infoXattrs_only pW, ((ob 5), (some (.at 1 [1]))), { tape := [{ raise := some (errV "OSError" 0) }, ok (.int 5)] }
/-- `_Info._xattrs`: without `os.listxattr(_, follow_symlinks=_)` -/
theorem infoOfXattrs_wrong3 : Refuted (infoXattrs_only pW) (infoXattrs (skip "os.listxattr(_, follow_symlinks=_)" pW)) :=
  bad infoXattrs_only pW, ((ob 3), (some (ob 4))), { tape := [ok (ob 0), ok (lstV [])] }
/-- `_Info._xattrs`: the arguments of `os.listxattr(_, follow_symlinks=_)` the other way round -/
theorem infoOfXattrs_wrong4 : Refuted (infoXattrs_only pW) (infoXattrs (turn "os.listxattr(_, follow_symlinks=_)" pW)) :=
  bad infoXattrs_only pW, ((ob 3), (some (ob 4))), { tape := [ok (ob 0), ok (lstV [])] }
/-- `_copy_info`: `hasattr(os, 'setxattr')` in place of `hasattr(os, 'chflags')` -/
theorem copyInfo_wrong1 : Refuted (copyInfo_only pW 10) (copyInfo (swap "hasattr(os, 'chflags')" "hasattr(os, 'setxattr')" pW) 10) :=
  bad copyInfo_only pW 10, ((ob 0), (ob 4), none), { tape := [yes, yes, ok (ob 2), ok (ob 3), ok (ob 3), no, no, yes, no] }
/-- `_copy_info`: the opposite of what `_ in os.supports_follow_symlinks` says -/
theorem copyInfo_wrong2 : Refuted (copyInfo_only pW 10) (copyInfo (deny "_ in os.supports_follow_symlinks" pW) 10) :=
  bad copyInfo_only pW 10, ((ob 5), (ob 0), (some (.at 1 [0]))), { tape := [yes, yes, no, yes, yes, no, yes, no, no] }
/-- `_copy_info`: without `os.setxattr(_, _, _, follow_symlinks=_)` -/
theorem copyInfo_wrong3 : Refuted (copyInfo_only pW 10) (copyInfo (skip "os.setxattr(_, _, _, follow_symlinks=_)" pW) 10) :=
  bad copyInfo_only pW 10, ((ob 3), (ob 5), (some (.at 1 [1]))), { tape := [no, yes, yes, ok (ob 3), { o := (tupV [(ob 1), (ob 4)]), stop := false }, ok (ob 5), {}, yes, ok (ob 2), ok (ob 0), yes, no] }
/-- `_copy_info`: the arguments of `os.setxattr(_, _, _, follow_symlinks=_)` the other way round -/
theorem copyInfo_wrong4 : Refuted (copyInfo_only pW 10) (copyInfo (turn "os.setxattr(_, _, _, follow_symlinks=_)" pW) 10) :=
  bad copyInfo_only pW 10, ((ob 3), (ob 5), (some (.at 1 [1]))), { tape := [no, yes, yes, ok (ob 3), { o := (tupV [(ob 1), (ob 4)]), stop := false }, ok (ob 5), {}, yes, ok (ob 2), ok (ob 0), yes, no] }
/-- `_copy_info`: `os.chflags(_, _, follow_symlinks=_)` in place of `os.utime(_, ns=_, follow_symlinks=_)` -/
theorem copyInfo_wrong5 : Refuted (copyInfo_only pW 10) (copyInfo (swap "os.utime(_, ns=_, follow_symlinks=_)" "os.chflags(_, _, follow_symlinks=_)" pW) 10) :=
  bad copyInfo_only pW 10, ((ob 0), (ob 4), none), { tape := [yes, yes, ok (ob 2), ok (ob 3), ok (ob 3), no, no, yes, no] }
/-- `_copy_info`: the opposite of every truth -/
theorem copyInfo_wrong6 : Refuted (copyInfo_only pW 10) (copyInfo (denyAll pW) 10) :=
  bad copyInfo_only pW 10, ((ob 1), (ob 5), (some (.at 1 [0]))), { tape := [yes, yes, { raise := some (errV "OSError" 0) }] }
end PyLean.TextLibs.Pl
