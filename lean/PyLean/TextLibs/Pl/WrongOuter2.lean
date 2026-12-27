import PyLean.TextLibs.Pl.Tape

/-! Wrong functions: none of them fulfils the statement of the function that it is made of. -/

namespace PyLean.TextLibs.Pl
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
/-- `Path.owner 2`: without `type(_)` -/
theorem pathOwnerOther_wrong1 : Refuted (unsupported_only pW ".owner()") (unsupported (skip "type(_)" pW) ".owner()") :=
  bad unsupported_only pW ".owner()", (ob 3), { tape := [ok (ob 3), ok (ob 4), { t := [] }] }
/-- `Path.owner 2`: the text '' in place of '.owner() is unsupported on this system' -/
theorem pathOwnerOther_wrong2 : Refuted (unsupported_only pW ".owner()") (unsupported (text' ".owner() is unsupported on this system" "" pW) ".owner()") :=
  bad unsupported_only pW ".owner()", (ob 3), { tape := [ok (ob 3), ok (ob 4), { t := [] }] }
/-- `Path.owner 2`: gives None where it has to raise -/
theorem pathOwnerOther_wrong3 : Refuted (unsupported_only pW ".owner()") (fun a => mute (.at 0 []) (unsupported pW ".owner()" a)) :=
  bad unsupported_only pW ".owner()", (ob 3), { tape := [ok (ob 3), ok (ob 4), { t := [] }] }
/-- `Path.owner 2`: the text '' in place of 'a.owner() is unsupported on this system' -/
theorem pathOwnerOther_wrong4 : Refuted (unsupported_only pW ".owner()") (unsupported (text' "a.owner() is unsupported on this system" "" pW) ".owner()") :=
  bad unsupported_only pW ".owner()", (ob 3), { tape := [ok (ob 0), ok (ob 0), { t := [97] }] }
/-- `Path.group`: `gr_mem` in place of `gr_name` -/
theorem pathGroup_wrong1 : Refuted (ownerOf_only pW "st_gid" "grp.getgrgid(_)" "gr_name") (ownerOf (swap "gr_name" "gr_mem" pW) "st_gid" "grp.getgrgid(_)" "gr_name") :=
  bad ownerOf_only pW "st_gid" "grp.getgrgid(_)" "gr_name", ((ob 0), (some (.at 1 [0]))), { tape := [ok (ob 3), ok (ob 2), ok (ob 4), ok (ob 2)] }
/-- `Path.group`: without `_.stat(follow_symlinks=_)` -/
theorem pathGroup_wrong2 : Refuted (ownerOf_only pW "st_gid" "grp.getgrgid(_)" "gr_name") (ownerOf (skip "_.stat(follow_symlinks=_)" pW) "st_gid" "grp.getgrgid(_)" "gr_name") :=
  bad ownerOf_only pW "st_gid" "grp.getgrgid(_)" "gr_name", ((ob 0), (some (.at 1 [1]))), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.group`: the arguments of `_.stat(follow_symlinks=_)` the other way round -/
theorem pathGroup_wrong3 : Refuted (ownerOf_only pW "st_gid" "grp.getgrgid(_)" "gr_name") (ownerOf (turn "_.stat(follow_symlinks=_)" pW) "st_gid" "grp.getgrgid(_)" "gr_name") :=
  bad ownerOf_only pW "st_gid" "grp.getgrgid(_)" "gr_name", ((ob 0), (some (.at 1 [1]))), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.group`: `st_uid` in place of `st_gid` -/
theorem pathGroup_wrong4 : Refuted (ownerOf_only pW "st_gid" "grp.getgrgid(_)" "gr_name") (ownerOf (swap "st_gid" "st_uid" pW) "st_gid" "grp.getgrgid(_)" "gr_name") :=
  bad ownerOf_only pW "st_gid" "grp.getgrgid(_)" "gr_name", ((ob 0), (some (.at 1 [0]))), { tape := [ok (ob 3), ok (ob 2), ok (ob 4), ok (ob 2)] }
/-- `Path.group 2`: without `type(_)` -/
theorem pathGroupOther_wrong1 : Refuted (unsupported_only pW ".group()") (unsupported (skip "type(_)" pW) ".group()") :=
  bad unsupported_only pW ".group()", (ob 2), { tape := [ok (ob 0), ok (ob 5), { t := [] }] }
/-- `Path.group 2`: the text '' in place of '.group() is unsupported on this system' -/
theorem pathGroupOther_wrong2 : Refuted (unsupported_only pW ".group()") (unsupported (text' ".group() is unsupported on this system" "" pW) ".group()") :=
  bad unsupported_only pW ".group()", (ob 2), { tape := [ok (ob 0), ok (ob 5), { t := [] }] }
/-- `Path.group 2`: gives None where it has to raise -/
theorem pathGroupOther_wrong3 : Refuted (unsupported_only pW ".group()") (fun a => mute (.at 0 []) (unsupported pW ".group()" a)) :=
  bad unsupported_only pW ".group()", (ob 2), { tape := [ok (ob 0), ok (ob 5), { t := [] }] }
/-- `Path.group 2`: the text '' in place of 'a.group() is unsupported on this system' -/
theorem pathGroupOther_wrong4 : Refuted (unsupported_only pW ".group()") (unsupported (text' "a.group() is unsupported on this system" "" pW) ".group()") :=
  bad unsupported_only pW ".group()", (ob 3), { tape := [ok (ob 5), ok (ob 0), { t := [97] }] }
/-- `Path.readlink`: without `os.readlink(_)` -/
theorem pathReadlink_wrong1 : Refuted (readlink_only pW) (readlink (skip "os.readlink(_)" pW)) :=
  bad readlink_only pW, (ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `Path.readlink`: the arguments of `_.with_segments(_)` the other way round -/
theorem pathReadlink_wrong2 : Refuted (readlink_only pW) (readlink (turn "_.with_segments(_)" pW)) :=
  bad readlink_only pW, (ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `Path.readlink`: without `_.with_segments(_)` -/
theorem pathReadlink_wrong3 : Refuted (readlink_only pW) (readlink (skip "_.with_segments(_)" pW)) :=
  bad readlink_only pW, (ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `Path.readlink`: None in place of its value -/
theorem pathReadlink_wrong4 : Refuted (readlink_only pW) (fun a => forget (readlink pW a)) :=
  bad readlink_only pW, (ob 4), { tape := [ok (ob 0), ok (ob 5)] }
/-- `Path.readlink 2`: without `type(_)` -/
theorem pathReadlinkOther_wrong1 : Refuted (unsupported_only pW ".readlink()") (unsupported (skip "type(_)" pW) ".readlink()") :=
  bad unsupported_only pW ".readlink()", (ob 4), { tape := [ok (ob 1), ok (ob 1), { t := [] }] }
/-- `Path.readlink 2`: the text '' in place of '.readlink() is unsupported on this system' -/
theorem pathReadlinkOther_wrong2 : Refuted (unsupported_only pW ".readlink()") (unsupported (text' ".readlink() is unsupported on this system" "" pW) ".readlink()") :=
  bad unsupported_only pW ".readlink()", (ob 4), { tape := [ok (ob 1), ok (ob 1), { t := [] }] }
/-- `Path.readlink 2`: gives None where it has to raise -/
theorem pathReadlinkOther_wrong3 : Refuted (unsupported_only pW ".readlink()") (fun a => mute (.at 0 []) (unsupported pW ".readlink()" a)) :=
  bad unsupported_only pW ".readlink()", (ob 4), { tape := [ok (ob 1), ok (ob 1), { t := [] }] }
/-- `Path.readlink 2`: the text '' in place of 'a.readlink() is unsupported on this system' -/
theorem pathReadlinkOther_wrong4 : Refuted (unsupported_only pW ".readlink()") (unsupported (text' "a.readlink() is unsupported on this system" "" pW) ".readlink()") :=
  bad unsupported_only pW ".readlink()", (ob 3), { tape := [ok (ob 3), ok (ob 2), { t := [97] }] }
/-- `Path.touch`: no `except OSError` -/
theorem pathTouch_wrong1 : Refuted (touch_only pW) (touch (lose "OSError" pW)) :=
  bad touch_only pW, ((ob 3), (some (ob 4)), none), { tape := [{ raise := some (errV "OSError" 1) }, ok (ob 3), ok (ob 4)] }
/-- `Path.touch`: without `os.open(_, _, _)` -/
theorem pathTouch_wrong2 : Refuted (touch_only pW) (touch (skip "os.open(_, _, _)" pW)) :=
  bad touch_only pW, ((ob 4), none, (some (.at 1 [0]))), { tape := [ok (ob 5), ok (ob 5)] }
/-- `Path.touch`: 439 in place of 438 -/
theorem pathTouch_wrong3 : Refuted (touch_only pW) (touch (int' (438) (439) pW)) :=
  bad touch_only pW, ((ob 4), none, (some (.at 1 [0]))), { tape := [ok (ob 5), ok (ob 5)] }
/-- `Path.touch`: the arguments of `os.open(_, _, _)` the other way round -/
theorem pathTouch_wrong4 : Refuted (touch_only pW) (touch (turn "os.open(_, _, _)" pW)) :=
  bad touch_only pW, ((ob 4), none, (some (.at 1 [0]))), { tape := [ok (ob 5), ok (ob 5)] }
/-- `Path.touch`: the opposite of every truth -/
theorem pathTouch_wrong5 : Refuted (touch_only pW) (touch (denyAll pW)) :=
  bad touch_only pW, ((ob 1), none, none), { tape := [ok (ob 4)] }
/-- `Path.touch`: without `os.close(_)` -/
theorem pathTouch_wrong6 : Refuted (touch_only pW) (touch (skip "os.close(_)" pW)) :=
  bad touch_only pW, ((ob 4), none, (some (.at 1 [0]))), { tape := [ok (ob 5), ok (ob 5)] }
/-- `Path.mkdir`: no `except OSError` -/
theorem pathMkdir_wrong1 : Refuted (mkdir_only pW) (mkdir (lose "OSError" pW)) :=
  bad mkdir_only pW, ((ob 1), none, (some (.at 1 [1])), (some (.at 1 [1])), (some (ob 3))), { tape := [{ raise := some (errV "FileExistsError" 0) }, ok (ob 2), yes] }
/-- `Path.mkdir`: the opposite of what `_ == _` says -/
theorem pathMkdir_wrong2 : Refuted (mkdir_only pW) (mkdir (deny "_ == _" pW)) :=
  bad mkdir_only pW, ((ob 5), (some (ob 4)), (some (.at 1 [1])), (some (.at 1 [0])), (some (.at 0 []))), { tape := [{ raise := some (errV "FileNotFoundError" 2) }, ok (ob 1), no, ok (ob 5), ok (ob 1), ok (ob 0)] }
/-- `Path.mkdir`: without `_.mkdir(parents=_, exist_ok=_)` -/
theorem pathMkdir_wrong3 : Refuted (mkdir_only pW) (mkdir (skip "_.mkdir(parents=_, exist_ok=_)" pW)) :=
  bad mkdir_only pW, ((ob 5), (some (ob 4)), (some (.at 1 [1])), (some (.at 1 [0])), (some (.at 0 []))), { tape := [{ raise := some (errV "FileNotFoundError" 2) }, ok (ob 1), no, ok (ob 5), ok (ob 1), ok (ob 0)] }
/-- `Path.mkdir`: 512 in place of 511 -/
theorem pathMkdir_wrong4 : Refuted (mkdir_only pW) (mkdir (int' (511) (512) pW)) :=
  bad mkdir_only pW, ((ob 4), none, none, (some (.at 1 [1])), (some (.at 0 []))), { tape := [ok (ob 4)] }
/-- `Path.mkdir`: the arguments of `_.mkdir(parents=_, exist_ok=_)` the other way round -/
theorem pathMkdir_wrong5 : Refuted (mkdir_only pW) (mkdir (turn "_.mkdir(parents=_, exist_ok=_)" pW)) :=
  bad mkdir_only pW, ((ob 5), (some (ob 4)), (some (.at 1 [1])), (some (.at 1 [0])), (some (.at 0 []))), { tape := [{ raise := some (errV "FileNotFoundError" 2) }, ok (ob 1), no, ok (ob 5), ok (ob 1), ok (ob 0)] }
/-- `Path.mkdir`: no `except FileNotFoundError` -/
theorem pathMkdir_wrong6 : Refuted (mkdir_only pW) (mkdir (lose "FileNotFoundError" pW)) :=
  bad mkdir_only pW, ((ob 2), (some (ob 0)), (some (.at 1 [1])), (some (.at 1 [1])), none), { tape := [{ raise := some (errV "FileNotFoundError" 1) }, ok (ob 0), { raise := some (errV "OSError" 2) }] }
/-- `Path.chmod`: `os.lchmod(_, _)` in place of `os.chmod(_, _, follow_symlinks=_)` -/
theorem pathChmod_wrong1 : Refuted (chmod_only pW) (chmod (swap "os.chmod(_, _, follow_symlinks=_)" "os.lchmod(_, _)" pW)) :=
  bad chmod_only pW, ((ob 0), (ob 3), none), { tape := [ok (ob 1)] }
/-- `Path.chmod`: without `os.chmod(_, _, follow_symlinks=_)` -/
theorem pathChmod_wrong2 : Refuted (chmod_only pW) (chmod (skip "os.chmod(_, _, follow_symlinks=_)" pW)) :=
  bad chmod_only pW, ((ob 0), (ob 3), none), { tape := [ok (ob 1)] }
/-- `Path.chmod`: the arguments of `os.chmod(_, _, follow_symlinks=_)` the other way round -/
theorem pathChmod_wrong3 : Refuted (chmod_only pW) (chmod (turn "os.chmod(_, _, follow_symlinks=_)" pW)) :=
  bad chmod_only pW, ((ob 0), (ob 3), none), { tape := [ok (ob 1)] }
/-- `Path.chmod`: gives None where it has to raise -/
theorem pathChmod_wrong4 : Refuted (chmod_only pW) (fun a => mute () (chmod pW a)) :=
  bad chmod_only pW, ((ob 1), (ob 4), (some (.at 1 [0]))), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.lchmod`: `os.lchmod(_, _)` in place of `_.chmod(_, follow_symlinks=_)` -/
theorem pathLchmod_wrong1 : Refuted (lchmod_only pW) (lchmod (swap "_.chmod(_, follow_symlinks=_)" "os.lchmod(_, _)" pW)) :=
  bad lchmod_only pW, ((ob 1), (ob 3)), { tape := [ok (ob 3)] }
/-- `Path.lchmod`: without `_.chmod(_, follow_symlinks=_)` -/
theorem pathLchmod_wrong2 : Refuted (lchmod_only pW) (lchmod (skip "_.chmod(_, follow_symlinks=_)" pW)) :=
  bad lchmod_only pW, ((ob 1), (ob 3)), { tape := [ok (ob 3)] }
/-- `Path.lchmod`: the arguments of `_.chmod(_, follow_symlinks=_)` the other way round -/
theorem pathLchmod_wrong3 : Refuted (lchmod_only pW) (lchmod (turn "_.chmod(_, follow_symlinks=_)" pW)) :=
  bad lchmod_only pW, ((ob 1), (ob 3)), { tape := [ok (ob 3)] }
/-- `Path.lchmod`: gives None where it has to raise -/
theorem pathLchmod_wrong4 : Refuted (lchmod_only pW) (fun a => mute () (lchmod pW a)) :=
  bad lchmod_only pW, ((ob 4), (ob 3)), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `Path.unlink`: `os.rmdir(_)` in place of `os.unlink(_)` -/
theorem pathUnlink_wrong1 : Refuted (unlink_only pW) (unlink (swap "os.unlink(_)" "os.rmdir(_)" pW)) :=
  bad unlink_only pW, ((ob 2), (some (.at 1 [1]))), { tape := [ok (ob 5)] }
/-- `Path.unlink`: no `except FileNotFoundError` -/
theorem pathUnlink_wrong2 : Refuted (unlink_only pW) (unlink (lose "FileNotFoundError" pW)) :=
  bad unlink_only pW, ((ob 3), (some (.at 1 [1]))), { tape := [{ raise := some (errV "FileNotFoundError" 0) }] }
/-- `Path.unlink`: without `os.unlink(_)` -/
theorem pathUnlink_wrong3 : Refuted (unlink_only pW) (unlink (skip "os.unlink(_)" pW)) :=
  bad unlink_only pW, ((ob 2), (some (.at 1 [1]))), { tape := [ok (ob 5)] }
/-- `Path.unlink`: the opposite of every truth -/
theorem pathUnlink_wrong4 : Refuted (unlink_only pW) (unlink (denyAll pW)) :=
  bad unlink_only pW, ((ob 2), (some (.at 1 [0]))), { tape := [{ raise := some (errV "FileNotFoundError" 1) }] }
/-- `Path.rmdir`: `os.unlink(_)` in place of `os.rmdir(_)` -/
theorem pathRmdir_wrong1 : Refuted (rmdir_only pW) (rmdir (swap "os.rmdir(_)" "os.unlink(_)" pW)) :=
  bad rmdir_only pW, (ob 4), { tape := [ok (ob 0)] }
/-- `Path.rmdir`: without `os.rmdir(_)` -/
theorem pathRmdir_wrong2 : Refuted (rmdir_only pW) (rmdir (skip "os.rmdir(_)" pW)) :=
  bad rmdir_only pW, (ob 4), { tape := [ok (ob 0)] }
/-- `Path.rmdir`: gives None where it has to raise -/
theorem pathRmdir_wrong3 : Refuted (rmdir_only pW) (fun a => mute () (rmdir pW a)) :=
  bad rmdir_only pW, (ob 3), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.rmdir`: does all of it twice -/
theorem pathRmdir_wrong4 : Refuted (rmdir_only pW) (fun a => again (rmdir pW a)) :=
  bad rmdir_only pW, (ob 4), { tape := [ok (ob 0)] }
/-- `Path._delete`: `_.is_junction()` in place of `_.is_symlink()` -/
theorem pathDelete_wrong1 : Refuted (delete_only pW) (delete (swap "_.is_symlink()" "_.is_junction()" pW)) :=
  bad delete_only pW, (ob 1), { tape := [ok (ob 3), yes, ok (ob 3)] }
/-- `Path._delete`: without `_.is_symlink()` -/
theorem pathDelete_wrong2 : Refuted (delete_only pW) (delete (skip "_.is_symlink()" pW)) :=
  bad delete_only pW, (ob 1), { tape := [ok (ob 3), yes, ok (ob 3)] }
/-- `Path._delete`: `_.unlink()` in place of `_.is_symlink()` -/
theorem pathDelete_wrong3 : Refuted (delete_only pW) (delete (swap "_.is_symlink()" "_.unlink()" pW)) :=
  bad delete_only pW, (ob 1), { tape := [ok (ob 3), yes, ok (ob 3)] }
/-- `Path._delete`: the opposite of every truth -/
theorem pathDelete_wrong4 : Refuted (delete_only pW) (delete (denyAll pW)) :=
  bad delete_only pW, (ob 1), { tape := [ok (ob 3), yes, ok (ob 3)] }
/-- `Path.rename`: `os.replace(_, _)` in place of `os.rename(_, _)` -/
theorem pathRename_wrong1 : Refuted (rename_only pW "os.rename(_, _)") (renameBy (swap "os.rename(_, _)" "os.replace(_, _)" pW) "os.rename(_, _)") :=
  bad rename_only pW "os.rename(_, _)", ((ob 1), (ob 3)), { tape := [ok (ob 1), yes] }
/-- `Path.rename`: the opposite of what `hasattr(_, 'with_segments')` says -/
theorem pathRename_wrong2 : Refuted (rename_only pW "os.rename(_, _)") (renameBy (deny "hasattr(_, 'with_segments')" pW) "os.rename(_, _)") :=
  bad rename_only pW "os.rename(_, _)", ((ob 1), (ob 3)), { tape := [ok (ob 1), yes] }
/-- `Path.rename`: without `os.rename(_, _)` -/
theorem pathRename_wrong3 : Refuted (rename_only pW "os.rename(_, _)") (renameBy (skip "os.rename(_, _)" pW) "os.rename(_, _)") :=
  bad rename_only pW "os.rename(_, _)", ((ob 1), (ob 3)), { tape := [ok (ob 1), yes] }
/-- `Path.rename`: the arguments of `os.rename(_, _)` the other way round -/
theorem pathRename_wrong4 : Refuted (rename_only pW "os.rename(_, _)") (renameBy (turn "os.rename(_, _)" pW) "os.rename(_, _)") :=
  bad rename_only pW "os.rename(_, _)", ((ob 1), (ob 3)), { tape := [ok (ob 1), yes] }
/-- `Path.replace`: `os.rename(_, _)` in place of `os.replace(_, _)` -/
theorem pathReplace_wrong1 : Refuted (rename_only pW "os.replace(_, _)") (renameBy (swap "os.replace(_, _)" "os.rename(_, _)" pW) "os.replace(_, _)") :=
  bad rename_only pW "os.replace(_, _)", ((ob 2), (ob 4)), { tape := [ok (ob 2), yes] }
/-- `Path.replace`: the opposite of what `hasattr(_, 'with_segments')` says -/
theorem pathReplace_wrong2 : Refuted (rename_only pW "os.replace(_, _)") (renameBy (deny "hasattr(_, 'with_segments')" pW) "os.replace(_, _)") :=
  bad rename_only pW "os.replace(_, _)", ((ob 2), (ob 4)), { tape := [ok (ob 2), yes] }
/-- `Path.replace`: without `os.replace(_, _)` -/
theorem pathReplace_wrong3 : Refuted (rename_only pW "os.replace(_, _)") (renameBy (skip "os.replace(_, _)" pW) "os.replace(_, _)") :=
  bad rename_only pW "os.replace(_, _)", ((ob 2), (ob 4)), { tape := [ok (ob 2), yes] }
/-- `Path.replace`: the arguments of `os.replace(_, _)` the other way round -/
theorem pathReplace_wrong4 : Refuted (rename_only pW "os.replace(_, _)") (renameBy (turn "os.replace(_, _)" pW) "os.replace(_, _)") :=
  bad rename_only pW "os.replace(_, _)", ((ob 2), (ob 4)), { tape := [ok (ob 2), yes] }
/-- `Path.copy`: `_.with_segments(_)` in place of `_._copy_from(_)` -/
theorem pathCopy_wrong1 : Refuted (copy_only pW) (copy (swap "_._copy_from(_)" "_.with_segments(_)" pW)) :=
  bad copy_only pW, ((ob 0), (ob 4), []), { tape := [yes, ok (ob 1), ok (ob 5), ok (ob 1)] }
/-- `Path.copy`: the opposite of what `hasattr(_, 'with_segments')` says -/
theorem pathCopy_wrong2 : Refuted (copy_only pW) (copy (deny "hasattr(_, 'with_segments')" pW)) :=
  bad copy_only pW, ((ob 0), (ob 4), []), { tape := [yes, ok (ob 1), ok (ob 5), ok (ob 1)] }
/-- `Path.copy`: without `hasattr(_, 'with_segments')` -/
theorem pathCopy_wrong3 : Refuted (copy_only pW) (copy (skip "hasattr(_, 'with_segments')" pW)) :=
  bad copy_only pW, ((ob 2), (ob 2), []), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.copy`: the arguments of `ensure_distinct_paths(_, _)` the other way round -/
theorem pathCopy_wrong4 : Refuted (copy_only pW) (copy (turn "ensure_distinct_paths(_, _)" pW)) :=
  bad copy_only pW, ((ob 0), (ob 4), []), { tape := [yes, ok (ob 1), ok (ob 5), ok (ob 1)] }
/-- `Path.copy_into`: `_ / _` in place of `_.copy(_)` -/
theorem pathCopyInto_wrong1 : Refuted (copyInto_only pW) (copyInto (swap "_.copy(_)" "_ / _" pW)) :=
  bad copyInto_only pW, ((ob 1), (ob 2), []), { tape := [ok (ob 2), yes, yes, ok (ob 4), ok (ob 4)] }
/-- `Path.copy_into`: the opposite of what `hasattr(_, 'with_segments')` says -/
theorem pathCopyInto_wrong2 : Refuted (copyInto_only pW) (copyInto (deny "hasattr(_, 'with_segments')" pW)) :=
  bad copyInto_only pW, ((ob 1), (ob 2), []), { tape := [ok (ob 2), yes, yes, ok (ob 4), ok (ob 4)] }
/-- `Path.copy_into`: without `hasattr(_, 'with_segments')` -/
theorem pathCopyInto_wrong3 : Refuted (copyInto_only pW) (copyInto (skip "hasattr(_, 'with_segments')" pW)) :=
  bad copyInto_only pW, ((ob 1), (ob 2), []), { tape := [ok (ob 2), yes, yes, ok (ob 4), ok (ob 4)] }
/-- `Path.copy_into`: the arguments of `_.copy(_)` the other way round -/
theorem pathCopyInto_wrong4 : Refuted (copyInto_only pW) (copyInto (turn "_.copy(_)" pW)) :=
  bad copyInto_only pW, ((ob 1), (ob 2), []), { tape := [ok (ob 2), yes, yes, ok (ob 4), ok (ob 4)] }
/-- `Path._copy_from`: `info` in place of `name` -/
theorem pathCopyFrom_wrong1 : Refuted (copyFrom_only pW 10) (copyFrom (swap "name" "info" pW) 10) :=
  bad copyFrom_only pW 10, ((ob 0), (ob 2), none, (some (.at 1 [0]))), { tape := [ok (ob 2), ok (ob 3), yes, ok (ob 5), ok (ob 1), { o := (ob 0), stop := false }, ok (ob 1), ok (ob 3), ok (ob 3), {}] }
/-- `Path._copy_from`: without `_.joinpath(_)` -/
theorem pathCopyFrom_wrong2 : Refuted (copyFrom_only pW 10) (copyFrom (skip "_.joinpath(_)" pW) 10) :=
  bad copyFrom_only pW 10, ((ob 0), (ob 2), none, (some (.at 1 [0]))), { tape := [ok (ob 2), ok (ob 3), yes, ok (ob 5), ok (ob 1), { o := (ob 0), stop := false }, ok (ob 1), ok (ob 3), ok (ob 3), {}] }
/-- `Path._copy_from`: the arguments of `_.joinpath(_)` the other way round -/
theorem pathCopyFrom_wrong3 : Refuted (copyFrom_only pW 10) (copyFrom (turn "_.joinpath(_)" pW) 10) :=
  bad copyFrom_only pW 10, ((ob 0), (ob 2), none, (some (.at 1 [0]))), { tape := [ok (ob 2), ok (ob 3), yes, ok (ob 5), ok (ob 1), { o := (ob 0), stop := false }, ok (ob 1), ok (ob 3), ok (ob 3), {}] }
/-- `Path._copy_from`: `_.is_symlink()` in place of `_.iterdir()` -/
theorem pathCopyFrom_wrong4 : Refuted (copyFrom_only pW 10) (copyFrom (swap "_.iterdir()" "_.is_symlink()" pW) 10) :=
  bad copyFrom_only pW 10, ((ob 1), (ob 4), (some (.at 1 [1])), none), { tape := [ok (ob 4), ok (ob 2), yes, ok (ob 2), ok (ob 5), {}] }
/-- `Path._copy_from`: the opposite of every truth -/
theorem pathCopyFrom_wrong5 : Refuted (copyFrom_only pW 10) (copyFrom (denyAll pW) 10) :=
  bad copyFrom_only pW 10, ((ob 4), (ob 0), (some (.at 1 [0])), (some (.at 1 [0]))), { tape := [ok (ob 0), ok (ob 5), yes, ok (ob 5)] }
/-- `Path._copy_from`: without `_._copy_from(_, _, _)` -/
theorem pathCopyFrom_wrong6 : Refuted (copyFrom_only pW 10) (copyFrom (skip "_._copy_from(_, _, _)" pW) 10) :=
  bad copyFrom_only pW 10, ((ob 0), (ob 2), none, (some (.at 1 [0]))), { tape := [ok (ob 2), ok (ob 3), yes, ok (ob 5), ok (ob 1), { o := (ob 0), stop := false }, ok (ob 1), ok (ob 3), ok (ob 3), {}] }
/-- `Path._copy_from_file`: `vfsopen(_, _)` in place of `ensure_different_files(_, _)` -/
theorem pathCopyFromFile_wrong1 : Refuted (copyFromFile_only pW) (copyFromFile (swap "ensure_different_files(_, _)" "vfsopen(_, _)" pW)) :=
  bad copyFromFile_only pW, ((ob 2), (ob 4), (some (ob 1))), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path._copy_from_file`: without `ensure_different_files(_, _)` -/
theorem pathCopyFromFile_wrong2 : Refuted (copyFromFile_only pW) (copyFromFile (skip "ensure_different_files(_, _)" pW)) :=
  bad copyFromFile_only pW, ((ob 2), (ob 4), (some (ob 1))), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path._copy_from_file`: the arguments of `ensure_different_files(_, _)` the other way round -/
theorem pathCopyFromFile_wrong3 : Refuted (copyFromFile_only pW) (copyFromFile (turn "ensure_different_files(_, _)" pW)) :=
  bad copyFromFile_only pW, ((ob 2), (ob 4), (some (ob 1))), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path._copy_from_file`: the text '' in place of 'rb' -/
theorem pathCopyFromFile_wrong4 : Refuted (copyFromFile_only pW) (copyFromFile (text' "rb" "" pW)) :=
  bad copyFromFile_only pW, ((ob 1), (ob 1), (some (ob 1))), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }] }
/-- `Path._copy_from_file 2`: `str(_)` in place of `os.fspath(_)` -/
theorem pathCopyFromFileOther_wrong1 : Refuted (copyFromFileNt_only pW) (copyFromFileNt (swap "os.fspath(_)" "str(_)" pW)) :=
  bad copyFromFileNt_only pW, ((ob 0), (ob 5), (some (ob 4))), { tape := [ok (ob 5), ok (ob 3), ok (ob 1)] }
/-- `Path._copy_from_file 2`: no `except TypeError` -/
theorem pathCopyFromFileOther_wrong2 : Refuted (copyFromFileNt_only pW) (copyFromFileNt (lose "TypeError" pW)) :=
  bad copyFromFileNt_only pW, ((ob 0), (ob 2), (some (ob 4))), { tape := [{ raise := some (errV "TypeError" 1) }, ok (ob 4)] }
/-- `Path._copy_from_file 2`: without `_._copy_from_file_fallback(_, _)` -/
theorem pathCopyFromFileOther_wrong3 : Refuted (copyFromFileNt_only pW) (copyFromFileNt (skip "_._copy_from_file_fallback(_, _)" pW)) :=
  bad copyFromFileNt_only pW, ((ob 0), (ob 2), (some (ob 4))), { tape := [{ raise := some (errV "TypeError" 1) }, ok (ob 4)] }
/-- `Path._copy_from_file 2`: the arguments of `_._copy_from_file_fallback(_, _)` the other way round -/
theorem pathCopyFromFileOther_wrong4 : Refuted (copyFromFileNt_only pW) (copyFromFileNt (turn "_._copy_from_file_fallback(_, _)" pW)) :=
  bad copyFromFileNt_only pW, ((ob 0), (ob 2), (some (ob 4))), { tape := [{ raise := some (errV "TypeError" 1) }, ok (ob 4)] }
/-- `Path._copy_from_symlink 2`: `vfspath(_)` in place of `_.readlink()` -/
theorem pathCopyFromSymlinkOther_wrong1 : Refuted (copyFromLink_only pW true) (copyFromLink (swap "_.readlink()" "vfspath(_)" pW) true) :=
  bad copyFromLink_only pW true, ((ob 1), (ob 3), (some (ob 1))), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path._copy_from_symlink 2`: without `_.readlink()` -/
theorem pathCopyFromSymlinkOther_wrong2 : Refuted (copyFromLink_only pW true) (copyFromLink (skip "_.readlink()" pW) true) :=
  bad copyFromLink_only pW true, ((ob 1), (ob 3), (some (ob 1))), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path._copy_from_symlink 2`: the arguments of `os.symlink(_, _, _)` the other way round -/
theorem pathCopyFromSymlinkOther_wrong3 : Refuted (copyFromLink_only pW true) (copyFromLink (turn "os.symlink(_, _, _)" pW) true) :=
  bad copyFromLink_only pW true, ((ob 0), (ob 4), (some (.at 1 [0]))), { tape := [ok (ob 1), ok (ob 1), ok (ob 5), ok (ob 3), ok (ob 2)] }
/-- `Path._copy_from_symlink 2`: `_.is_dir()` in place of `_.readlink()` -/
theorem pathCopyFromSymlinkOther_wrong4 : Refuted (copyFromLink_only pW true) (copyFromLink (swap "_.readlink()" "_.is_dir()" pW) true) :=
  bad copyFromLink_only pW true, ((ob 1), (ob 3), (some (ob 1))), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path._copy_from_symlink`: `vfspath(_)` in place of `_.readlink()` -/
theorem pathCopyFromSymlink_wrong1 : Refuted (copyFromLink_only pW false) (copyFromLink (swap "_.readlink()" "vfspath(_)" pW) false) :=
  bad copyFromLink_only pW false, ((ob 0), (ob 2), none), { tape := [ok (ob 2), ok (ob 1), ok (ob 5)] }
/-- `Path._copy_from_symlink`: without `_.readlink()` -/
theorem pathCopyFromSymlink_wrong2 : Refuted (copyFromLink_only pW false) (copyFromLink (skip "_.readlink()" pW) false) :=
  bad copyFromLink_only pW false, ((ob 0), (ob 2), none), { tape := [ok (ob 2), ok (ob 1), ok (ob 5)] }
/-- `Path._copy_from_symlink`: the arguments of `os.symlink(_, _)` the other way round -/
theorem pathCopyFromSymlink_wrong3 : Refuted (copyFromLink_only pW false) (copyFromLink (turn "os.symlink(_, _)" pW) false) :=
  bad copyFromLink_only pW false, ((ob 0), (ob 2), none), { tape := [ok (ob 2), ok (ob 1), ok (ob 5)] }
/-- `Path._copy_from_symlink`: `_.readlink()` in place of `vfspath(_)` -/
theorem pathCopyFromSymlink_wrong4 : Refuted (copyFromLink_only pW false) (copyFromLink (swap "vfspath(_)" "_.readlink()" pW) false) :=
  bad copyFromLink_only pW false, ((ob 0), (ob 2), none), { tape := [ok (ob 2), ok (ob 1), ok (ob 5)] }
/-- `Path.move`: `os.replace(_, _)` in place of `ensure_different_files(_, _)` -/
theorem pathMove_wrong1 : Refuted (move_only pW) (move (swap "ensure_different_files(_, _)" "os.replace(_, _)" pW)) :=
  bad move_only pW, ((ob 4), (ob 4)), { tape := [ok (ob 5), ok (ob 2), ok (ob 5), ok (ob 2)] }
/-- `Path.move`: no `except OSError` -/
theorem pathMove_wrong2 : Refuted (move_only pW) (move (lose "OSError" pW)) :=
  bad move_only pW, ((ob 0), (ob 3)), { tape := [ok (ob 0), ok (ob 2), { raise := some (errV "OSError" 1) }, ok (.int 18), ok (ob 5), ok (ob 0)] }
/-- `Path.move`: without `ensure_different_files(_, _)` -/
theorem pathMove_wrong3 : Refuted (move_only pW) (move (skip "ensure_different_files(_, _)" pW)) :=
  bad move_only pW, ((ob 4), (ob 4)), { tape := [ok (ob 5), ok (ob 2), ok (ob 5), ok (ob 2)] }
/-- `Path.move`: the arguments of `ensure_different_files(_, _)` the other way round -/
theorem pathMove_wrong4 : Refuted (move_only pW) (move (turn "ensure_different_files(_, _)" pW)) :=
  bad move_only pW, ((ob 4), (ob 4)), { tape := [ok (ob 5), ok (ob 2), ok (ob 5), ok (ob 2)] }
/-- `Path.move`: `ensure_different_files(_, _)` in place of `os.replace(_, _)` -/
theorem pathMove_wrong5 : Refuted (move_only pW) (move (swap "os.replace(_, _)" "ensure_different_files(_, _)" pW)) :=
  bad move_only pW, ((ob 4), (ob 4)), { tape := [ok (ob 5), ok (ob 2), ok (ob 5), ok (ob 2)] }
/-- `Path.move`: no `except TypeError` -/
theorem pathMove_wrong6 : Refuted (move_only pW) (move (lose "TypeError" pW)) :=
  bad move_only pW, ((ob 5), (ob 5)), { tape := [{ raise := some (errV "TypeError" 2) }, ok (ob 5), ok (ob 5)] }
/-- `Path.move_into`: `_.move(_)` in place of `_ / _` -/
theorem pathMoveInto_wrong1 : Refuted (moveInto_only pW) (moveInto (swap "_ / _" "_.move(_)" pW)) :=
  bad moveInto_only pW, ((ob 0), (ob 3)), { tape := [ok (ob 0), yes, yes, ok (ob 3), ok (ob 4)] }
/-- `Path.move_into`: the opposite of what `hasattr(_, 'with_segments')` says -/
theorem pathMoveInto_wrong2 : Refuted (moveInto_only pW) (moveInto (deny "hasattr(_, 'with_segments')" pW)) :=
  bad moveInto_only pW, ((ob 0), (ob 3)), { tape := [ok (ob 0), yes, yes, ok (ob 3), ok (ob 4)] }
/-- `Path.move_into`: without `hasattr(_, 'with_segments')` -/
theorem pathMoveInto_wrong3 : Refuted (moveInto_only pW) (moveInto (skip "hasattr(_, 'with_segments')" pW)) :=
  bad moveInto_only pW, ((ob 0), (ob 3)), { tape := [ok (ob 0), yes, yes, ok (ob 3), ok (ob 4)] }
/-- `Path.move_into`: the arguments of `_ / _` the other way round -/
theorem pathMoveInto_wrong4 : Refuted (moveInto_only pW) (moveInto (turn "_ / _" pW)) :=
  bad moveInto_only pW, ((ob 0), (ob 3)), { tape := [ok (ob 0), yes, yes, ok (ob 3), ok (ob 4)] }
/-- `Path.symlink_to`: `os.link(_, _)` in place of `os.symlink(_, _, _)` -/
theorem pathSymlinkTo_wrong1 : Refuted (symlinkTo_only pW) (symlinkTo (swap "os.symlink(_, _, _)" "os.link(_, _)" pW)) :=
  bad symlinkTo_only pW, ((ob 4), (ob 0), (some (.at 1 [0]))), { tape := [ok (ob 1)] }
/-- `Path.symlink_to`: without `os.symlink(_, _, _)` -/
theorem pathSymlinkTo_wrong2 : Refuted (symlinkTo_only pW) (symlinkTo (skip "os.symlink(_, _, _)" pW)) :=
  bad symlinkTo_only pW, ((ob 4), (ob 0), (some (.at 1 [0]))), { tape := [ok (ob 1)] }
/-- `Path.symlink_to`: the arguments of `os.symlink(_, _, _)` the other way round -/
theorem pathSymlinkTo_wrong3 : Refuted (symlinkTo_only pW) (symlinkTo (turn "os.symlink(_, _, _)" pW)) :=
  bad symlinkTo_only pW, ((ob 4), (ob 0), (some (.at 1 [0]))), { tape := [ok (ob 1)] }
/-- `Path.symlink_to`: gives None where it has to raise -/
theorem pathSymlinkTo_wrong4 : Refuted (symlinkTo_only pW) (fun a => mute () (symlinkTo pW a)) :=
  bad symlinkTo_only pW, ((ob 0), (ob 1), (some (.at 1 [1]))), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.symlink_to 2`: without `type(_)` -/
theorem pathSymlinkToOther_wrong1 : Refuted (unsupported_only pW ".symlink_to()") (unsupported (skip "type(_)" pW) ".symlink_to()") :=
  bad unsupported_only pW ".symlink_to()", (ob 1), { tape := [ok (ob 1), ok (ob 5), { t := [] }] }
/-- `Path.symlink_to 2`: the text '' in place of '.symlink_to() is unsupported on this system' -/
theorem pathSymlinkToOther_wrong2 : Refuted (unsupported_only pW ".symlink_to()") (unsupported (text' ".symlink_to() is unsupported on this system" "" pW) ".symlink_to()") :=
  bad unsupported_only pW ".symlink_to()", (ob 1), { tape := [ok (ob 1), ok (ob 5), { t := [] }] }
/-- `Path.symlink_to 2`: gives None where it has to raise -/
theorem pathSymlinkToOther_wrong3 : Refuted (unsupported_only pW ".symlink_to()") (fun a => mute (.at 0 []) (unsupported pW ".symlink_to()" a)) :=
  bad unsupported_only pW ".symlink_to()", (ob 1), { tape := [ok (ob 1), ok (ob 5), { t := [] }] }
/-- `Path.symlink_to 2`: the text '' in place of 'a.symlink_to() is unsupported on this system' -/
theorem pathSymlinkToOther_wrong4 : Refuted (unsupported_only pW ".symlink_to()") (unsupported (text' "a.symlink_to() is unsupported on this system" "" pW) ".symlink_to()") :=
  bad unsupported_only pW ".symlink_to()", (ob 0), { tape := [ok (ob 1), ok (ob 4), { t := [97] }] }
/-- `Path.hardlink_to`: `os.symlink(_, _)` in place of `os.link(_, _)` -/
theorem pathHardlinkTo_wrong1 : Refuted (hardlinkTo_only pW) (hardlinkTo (swap "os.link(_, _)" "os.symlink(_, _)" pW)) :=
  bad hardlinkTo_only pW, ((ob 1), (ob 5)), { tape := [ok (ob 3)] }
/-- `Path.hardlink_to`: without `os.link(_, _)` -/
theorem pathHardlinkTo_wrong2 : Refuted (hardlinkTo_only pW) (hardlinkTo (skip "os.link(_, _)" pW)) :=
  bad hardlinkTo_only pW, ((ob 1), (ob 5)), { tape := [ok (ob 3)] }
/-- `Path.hardlink_to`: the arguments of `os.link(_, _)` the other way round -/
theorem pathHardlinkTo_wrong3 : Refuted (hardlinkTo_only pW) (hardlinkTo (turn "os.link(_, _)" pW)) :=
  bad hardlinkTo_only pW, ((ob 1), (ob 5)), { tape := [ok (ob 3)] }
/-- `Path.hardlink_to`: gives None where it has to raise -/
theorem pathHardlinkTo_wrong4 : Refuted (hardlinkTo_only pW) (fun a => mute () (hardlinkTo pW a)) :=
  bad hardlinkTo_only pW, ((ob 3), (ob 2)), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.hardlink_to 2`: without `type(_)` -/
theorem pathHardlinkToOther_wrong1 : Refuted (unsupported_only pW ".hardlink_to()") (unsupported (skip "type(_)" pW) ".hardlink_to()") :=
  bad unsupported_only pW ".hardlink_to()", (ob 5), { tape := [ok (ob 0), ok (ob 4), { t := [] }] }
/-- `Path.hardlink_to 2`: the text '' in place of '.hardlink_to() is unsupported on this system' -/
theorem pathHardlinkToOther_wrong2 : Refuted (unsupported_only pW ".hardlink_to()") (unsupported (text' ".hardlink_to() is unsupported on this system" "" pW) ".hardlink_to()") :=
  bad unsupported_only pW ".hardlink_to()", (ob 5), { tape := [ok (ob 0), ok (ob 4), { t := [] }] }
/-- `Path.hardlink_to 2`: gives None where it has to raise -/
theorem pathHardlinkToOther_wrong3 : Refuted (unsupported_only pW ".hardlink_to()") (fun a => mute (.at 0 []) (unsupported pW ".hardlink_to()" a)) :=
  bad unsupported_only pW ".hardlink_to()", (ob 5), { tape := [ok (ob 0), ok (ob 4), { t := [] }] }
/-- `Path.hardlink_to 2`: the text '' in place of 'a.hardlink_to() is unsupported on this system' -/
theorem pathHardlinkToOther_wrong4 : Refuted (unsupported_only pW ".hardlink_to()") (unsupported (text' "a.hardlink_to() is unsupported on this system" "" pW) ".hardlink_to()") :=
  bad unsupported_only pW ".hardlink_to()", (ob 5), { tape := [ok (ob 0), ok (ob 5), { t := [97] }] }
/-- `Path.expanduser`: `_[_]` in place of `_._parse_path(_)` -/
theorem pathExpanduser_wrong1 : Refuted (expanduser_only pW) (expanduser (swap "_._parse_path(_)" "_[_]" pW)) :=
  bad expanduser_only pW, (ob 1), { tape := [ok (ob 5), no, ok (ob 0), no, ok (ob 2), yes, ok (ob 2), ok (ob 5), ok (ob 3), yes, ok (ob 1), ok (ob 4), ok (ob 1), ok (ob 2), no, ok (tupV [(ob 2), (ob 2), (ob 3)]), ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 0)] }
/-- `Path.expanduser`: the opposite of what `_ == _` says -/
theorem pathExpanduser_wrong2 : Refuted (expanduser_only pW) (expanduser (deny "_ == _" pW)) :=
  bad expanduser_only pW, (ob 4), { tape := [ok (ob 5), no, ok (ob 2), no, ok (ob 5), yes, ok (ob 0), ok (ob 5), ok (ob 2), no] }
/-- `Path.expanduser`: without `_._parse_path(_)` -/
theorem pathExpanduser_wrong3 : Refuted (expanduser_only pW) (expanduser (skip "_._parse_path(_)" pW)) :=
  bad expanduser_only pW, (ob 1), { tape := [ok (ob 5), no, ok (ob 0), no, ok (ob 2), yes, ok (ob 2), ok (ob 5), ok (ob 3), yes, ok (ob 1), ok (ob 4), ok (ob 1), ok (ob 2), no, ok (tupV [(ob 2), (ob 2), (ob 3)]), ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 0)] }
/-- `Path.expanduser`: 1 in place of 0 -/
theorem pathExpanduser_wrong4 : Refuted (expanduser_only pW) (expanduser (int' (0) (1) pW)) :=
  bad expanduser_only pW, (ob 4), { tape := [ok (ob 5), no, ok (ob 2), no, ok (ob 5), yes, ok (ob 0), ok (ob 5), ok (ob 2), no] }
/-- `Path.expanduser`: the arguments of `_[_:]` the other way round -/
theorem pathExpanduser_wrong5 : Refuted (expanduser_only pW) (expanduser (turn "_[_:]" pW)) :=
  bad expanduser_only pW, (ob 1), { tape := [ok (ob 5), no, ok (ob 0), no, ok (ob 2), yes, ok (ob 2), ok (ob 5), ok (ob 3), yes, ok (ob 1), ok (ob 4), ok (ob 1), ok (ob 2), no, ok (tupV [(ob 2), (ob 2), (ob 3)]), ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 0)] }
/-- `Path.expanduser`: the text '' in place of 'Could not determine home directory.' -/
theorem pathExpanduser_wrong6 : Refuted (expanduser_only pW) (expanduser (text' "Could not determine home directory." "" pW)) :=
  bad expanduser_only pW, (ob 0), { tape := [ok (ob 3), no, ok (ob 4), no, ok (ob 5), yes, ok (ob 3), ok (ob 4), ok (ob 0), yes, ok (ob 1), ok (ob 5), ok (ob 3), ok (ob 3), yes] }
/-- `Path.home`: `_(_)` in place of `_ == _` -/
theorem pathHome_wrong1 : Refuted (home_only pW) (home (swap "_ == _" "_(_)" pW)) :=
  bad home_only pW, (ob 0), { tape := [ok (ob 3), yes] }
/-- `Path.home`: the opposite of what `_ == _` says -/
theorem pathHome_wrong2 : Refuted (home_only pW) (home (deny "_ == _" pW)) :=
  bad home_only pW, (ob 0), { tape := [ok (ob 3), yes] }
/-- `Path.home`: without `os.path.expanduser(_)` -/
theorem pathHome_wrong3 : Refuted (home_only pW) (home (skip "os.path.expanduser(_)" pW)) :=
  bad home_only pW, (ob 0), { tape := [ok (ob 3), yes] }
/-- `Path.home`: the arguments of `_(_)` the other way round -/
theorem pathHome_wrong4 : Refuted (home_only pW) (home (turn "_(_)" pW)) :=
  bad home_only pW, (ob 0), { tape := [ok (ob 2), no, ok (ob 0)] }
/-- `Path.as_uri`: `str(_)` in place of `_.is_absolute()` -/
theorem pathAsUri_wrong1 : Refuted (asUri_only pW) (asUri (swap "_.is_absolute()" "str(_)" pW)) :=
  bad asUri_only pW, (ob 3), { tape := [ok (ob 4), no] }
/-- `Path.as_uri`: without `_.is_absolute()` -/
theorem pathAsUri_wrong2 : Refuted (asUri_only pW) (asUri (skip "_.is_absolute()" pW)) :=
  bad asUri_only pW, (ob 3), { tape := [ok (ob 4), no] }
/-- `Path.as_uri`: the arguments of `pathname2url(_, add_scheme=_)` the other way round -/
theorem pathAsUri_wrong3 : Refuted (asUri_only pW) (asUri (turn "pathname2url(_, add_scheme=_)" pW)) :=
  bad asUri_only pW, (ob 0), { tape := [ok (ob 4), yes, ok (ob 1), ok (ob 5), ok (ob 2)] }
/-- `Path.as_uri`: the text '' in place of "relative paths can't be expressed as file URIs" -/
theorem pathAsUri_wrong4 : Refuted (asUri_only pW) (asUri (text' "relative paths can't be expressed as file URIs" "" pW)) :=
  bad asUri_only pW, (ob 3), { tape := [ok (ob 4), no] }
/-- `Path.from_uri`: `from urllib.request import url2pathname` in place of `from urllib.error import URLError` -/
theorem pathFromUri_wrong1 : Refuted (fromUri_only pW) (fromUri (swap "from urllib.error import URLError" "from urllib.request import url2pathname" pW)) :=
  bad fromUri_only pW, ((ob 2), (ob 3)), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `Path.from_uri`: no `except URLError` -/
theorem pathFromUri_wrong2 : Refuted (fromUri_only pW) (fromUri (lose "URLError" pW)) :=
  bad fromUri_only pW, ((ob 2), (ob 1)), { tape := [ok (ob 0), ok (ob 2), { raise := some (errV "URLError" 2) }, ok (ob 4)] }
/-- `Path.from_uri`: without `from urllib.error import URLError` -/
theorem pathFromUri_wrong3 : Refuted (fromUri_only pW) (fromUri (skip "from urllib.error import URLError" pW)) :=
  bad fromUri_only pW, ((ob 2), (ob 3)), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `Path.from_uri`: the arguments of `url2pathname(_, require_scheme=_)` the other way round -/
theorem pathFromUri_wrong4 : Refuted (fromUri_only pW) (fromUri (turn "url2pathname(_, require_scheme=_)" pW)) :=
  bad fromUri_only pW, ((ob 5), (ob 4)), { tape := [ok (ob 5), ok (ob 2), ok (ob 4), ok (ob 5), ok (ob 4), yes] }
/-- `PosixPath.__new__`: the text '' in place of 'cannot instantiate  on your system' -/
theorem posixPathNew_wrong1 : Refuted (wrongSystem_only pW) (wrongSystem (text' "cannot instantiate  on your system" "" pW)) :=
  bad wrongSystem_only pW, (ob 3), { tape := [ok (ob 2), { t := [] }] }
/-- `PosixPath.__new__`: gives None where it has to raise -/
theorem posixPathNew_wrong2 : Refuted (wrongSystem_only pW) (fun a => mute (.at 0 []) (wrongSystem pW a)) :=
  bad wrongSystem_only pW, (ob 3), { tape := [ok (ob 2), { t := [] }] }
/-- `PosixPath.__new__`: the text '' in place of 'cannot instantiate a on your system' -/
theorem posixPathNew_wrong3 : Refuted (wrongSystem_only pW) (wrongSystem (text' "cannot instantiate a on your system" "" pW)) :=
  bad wrongSystem_only pW, (ob 4), { tape := [ok (ob 1), { t := [97] }] }
/-- `WindowsPath.__new__`: the text '' in place of 'cannot instantiate  on your system' -/
theorem windowsPathNew_wrong1 : Refuted (wrongSystem_only pW) (wrongSystem (text' "cannot instantiate  on your system" "" pW)) :=
  bad wrongSystem_only pW, (ob 1), { tape := [ok (ob 2), { t := [] }] }
/-- `WindowsPath.__new__`: gives None where it has to raise -/
theorem windowsPathNew_wrong2 : Refuted (wrongSystem_only pW) (fun a => mute (.at 0 []) (wrongSystem pW a)) :=
  bad wrongSystem_only pW, (ob 1), { tape := [ok (ob 2), { t := [] }] }
/-- `WindowsPath.__new__`: the text '' in place of 'cannot instantiate a on your system' -/
theorem windowsPathNew_wrong3 : Refuted (wrongSystem_only pW) (wrongSystem (text' "cannot instantiate a on your system" "" pW)) :=
  bad wrongSystem_only pW, (ob 2), { tape := [ok (ob 4), { t := [97] }] }
end PyLean.TextLibs.Pl
