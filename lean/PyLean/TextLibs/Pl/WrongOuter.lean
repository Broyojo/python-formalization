import PyLean.TextLibs.Pl.Tape

/-! Wrong functions: none of them fulfils the statement of the function that it is made of. -/

namespace PyLean.TextLibs.Pl
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (cs)
/-- `Path.__new__`: the opposite of what `os.name == 'nt'` says -/
theorem pathNew_wrong1 : Refuted (pathNew_only pW) (pathNew (deny "os.name == 'nt'" pW)) :=
  bad pathNew_only pW, (gl "Path"), { tape := [yes, ok (ob 4)] }
/-- `Path.__new__`: without `object.__new__(_)` -/
theorem pathNew_wrong2 : Refuted (pathNew_only pW) (pathNew (skip "object.__new__(_)" pW)) :=
  bad pathNew_only pW, (ob 4), { tape := [ok (ob 5)] }
/-- `Path.__new__`: without `os.name == 'nt'` -/
theorem pathNew_wrong3 : Refuted (pathNew_only pW) (pathNew (skip "os.name == 'nt'" pW)) :=
  bad pathNew_only pW, (gl "Path"), { tape := [yes, ok (ob 4)] }
/-- `Path.__new__`: None in place of its value -/
theorem pathNew_wrong4 : Refuted (pathNew_only pW) (fun a => forget (pathNew pW a)) :=
  bad pathNew_only pW, (ob 4), { tape := [ok (ob 5)] }
/-- `Path.info`: `_Info(_)` in place of `str(_)` -/
theorem pathInfo_wrong1 : Refuted (info_only pW) (info (swap "str(_)" "_Info(_)" pW)) :=
  bad info_only pW, (ob 3), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 1)] }
/-- `Path.info`: no `except AttributeError` -/
theorem pathInfo_wrong2 : Refuted (info_only pW) (info (lose "AttributeError" pW)) :=
  bad info_only pW, (ob 3), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 1)] }
/-- `Path.info`: without `str(_)` -/
theorem pathInfo_wrong3 : Refuted (info_only pW) (info (skip "str(_)" pW)) :=
  bad info_only pW, (ob 3), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 1)] }
/-- `Path.info`: `str(_)` in place of `_Info(_)` -/
theorem pathInfo_wrong4 : Refuted (info_only pW) (info (swap "_Info(_)" "str(_)" pW)) :=
  bad info_only pW, (ob 3), { tape := [{ raise := some (errV "AttributeError" 2) }, ok (ob 2), ok (ob 1), ok (ob 0), ok (ob 1)] }
/-- `Path.stat`: `os.lstat(_)` in place of `os.stat(_, follow_symlinks=_)` -/
theorem pathStat_wrong1 : Refuted (stat_only pW) (stat (swap "os.stat(_, follow_symlinks=_)" "os.lstat(_)" pW)) :=
  bad stat_only pW, ((ob 2), (some (.at 1 [0]))), { tape := [ok (ob 3)] }
/-- `Path.stat`: without `os.stat(_, follow_symlinks=_)` -/
theorem pathStat_wrong2 : Refuted (stat_only pW) (stat (skip "os.stat(_, follow_symlinks=_)" pW)) :=
  bad stat_only pW, ((ob 2), (some (.at 1 [0]))), { tape := [ok (ob 3)] }
/-- `Path.stat`: the arguments of `os.stat(_, follow_symlinks=_)` the other way round -/
theorem pathStat_wrong3 : Refuted (stat_only pW) (stat (turn "os.stat(_, follow_symlinks=_)" pW)) :=
  bad stat_only pW, ((ob 2), (some (.at 1 [0]))), { tape := [ok (ob 3)] }
/-- `Path.stat`: None in place of its value -/
theorem pathStat_wrong4 : Refuted (stat_only pW) (fun a => forget (stat pW a)) :=
  bad stat_only pW, ((ob 2), (some (.at 1 [0]))), { tape := [ok (ob 3)] }
/-- `Path.lstat`: `os.stat(_)` in place of `os.lstat(_)` -/
theorem pathLstat_wrong1 : Refuted (lstat_only pW) (lstat (swap "os.lstat(_)" "os.stat(_)" pW)) :=
  bad lstat_only pW, (ob 3), { tape := [ok (ob 4)] }
/-- `Path.lstat`: without `os.lstat(_)` -/
theorem pathLstat_wrong2 : Refuted (lstat_only pW) (lstat (skip "os.lstat(_)" pW)) :=
  bad lstat_only pW, (ob 3), { tape := [ok (ob 4)] }
/-- `Path.lstat`: None in place of its value -/
theorem pathLstat_wrong3 : Refuted (lstat_only pW) (fun a => forget (lstat pW a)) :=
  bad lstat_only pW, (ob 3), { tape := [ok (ob 4)] }
/-- `Path.lstat`: gives None where it has to raise -/
theorem pathLstat_wrong4 : Refuted (lstat_only pW) (fun a => mute (.at 0 []) (lstat pW a)) :=
  bad lstat_only pW, (ob 3), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.exists`: `os.path.lexists(_)` in place of `os.path.exists(_)` -/
theorem pathExists_wrong1 : Refuted (pathExists_only pW) (pathExists (swap "os.path.exists(_)" "os.path.lexists(_)" pW)) :=
  bad pathExists_only pW, ((ob 2), (some (.at 1 [1]))), { tape := [ok (ob 2)] }
/-- `Path.exists`: without `os.path.exists(_)` -/
theorem pathExists_wrong2 : Refuted (pathExists_only pW) (pathExists (skip "os.path.exists(_)" pW)) :=
  bad pathExists_only pW, ((ob 2), (some (.at 1 [1]))), { tape := [ok (ob 2)] }
/-- `Path.exists`: `os.path.exists(_)` in place of `os.path.lexists(_)` -/
theorem pathExists_wrong3 : Refuted (pathExists_only pW) (pathExists (swap "os.path.lexists(_)" "os.path.exists(_)" pW)) :=
  bad pathExists_only pW, ((ob 0), (some (.at 1 [0]))), { tape := [ok (ob 4)] }
/-- `Path.exists`: the opposite of every truth -/
theorem pathExists_wrong4 : Refuted (pathExists_only pW) (pathExists (denyAll pW)) :=
  bad pathExists_only pW, ((ob 2), (some (.at 1 [1]))), { tape := [ok (ob 2)] }
/-- `Path.is_dir`: `os.path.isfile(_)` in place of `os.path.isdir(_)` -/
theorem pathIsDir_wrong1 : Refuted (pathKind_only pW "os.path.isdir(_)" "S_ISDIR(_)") (pathKind (swap "os.path.isdir(_)" "os.path.isfile(_)" pW) "os.path.isdir(_)" "S_ISDIR(_)") :=
  bad pathKind_only pW "os.path.isdir(_)" "S_ISDIR(_)", ((ob 0), none), { tape := [ok (ob 3)] }
/-- `Path.is_dir`: no `except OSError` -/
theorem pathIsDir_wrong2 : Refuted (pathKind_only pW "os.path.isdir(_)" "S_ISDIR(_)") (pathKind (lose "OSError" pW) "os.path.isdir(_)" "S_ISDIR(_)") :=
  bad pathKind_only pW "os.path.isdir(_)" "S_ISDIR(_)", ((ob 5), (some (.at 1 [0]))), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.is_dir`: without `os.path.isdir(_)` -/
theorem pathIsDir_wrong3 : Refuted (pathKind_only pW "os.path.isdir(_)" "S_ISDIR(_)") (pathKind (skip "os.path.isdir(_)" pW) "os.path.isdir(_)" "S_ISDIR(_)") :=
  bad pathKind_only pW "os.path.isdir(_)" "S_ISDIR(_)", ((ob 0), none), { tape := [ok (ob 3)] }
/-- `Path.is_dir`: the arguments of `_.stat(follow_symlinks=_)` the other way round -/
theorem pathIsDir_wrong4 : Refuted (pathKind_only pW "os.path.isdir(_)" "S_ISDIR(_)") (pathKind (turn "_.stat(follow_symlinks=_)" pW) "os.path.isdir(_)" "S_ISDIR(_)") :=
  bad pathKind_only pW "os.path.isdir(_)" "S_ISDIR(_)", ((ob 0), (some (.at 1 [0]))), { tape := [ok (ob 4), ok (ob 5), ok (ob 4)] }
/-- `Path.is_file`: `os.path.isdir(_)` in place of `os.path.isfile(_)` -/
theorem pathIsFile_wrong1 : Refuted (pathKind_only pW "os.path.isfile(_)" "S_ISREG(_)") (pathKind (swap "os.path.isfile(_)" "os.path.isdir(_)" pW) "os.path.isfile(_)" "S_ISREG(_)") :=
  bad pathKind_only pW "os.path.isfile(_)" "S_ISREG(_)", ((ob 0), (some (.at 1 [1]))), { tape := [ok (ob 0)] }
/-- `Path.is_file`: no `except OSError` -/
theorem pathIsFile_wrong2 : Refuted (pathKind_only pW "os.path.isfile(_)" "S_ISREG(_)") (pathKind (lose "OSError" pW) "os.path.isfile(_)" "S_ISREG(_)") :=
  bad pathKind_only pW "os.path.isfile(_)" "S_ISREG(_)", ((ob 3), (some (.at 1 [0]))), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `Path.is_file`: without `os.path.isfile(_)` -/
theorem pathIsFile_wrong3 : Refuted (pathKind_only pW "os.path.isfile(_)" "S_ISREG(_)") (pathKind (skip "os.path.isfile(_)" pW) "os.path.isfile(_)" "S_ISREG(_)") :=
  bad pathKind_only pW "os.path.isfile(_)" "S_ISREG(_)", ((ob 0), (some (.at 1 [1]))), { tape := [ok (ob 0)] }
/-- `Path.is_file`: the arguments of `_.stat(follow_symlinks=_)` the other way round -/
theorem pathIsFile_wrong4 : Refuted (pathKind_only pW "os.path.isfile(_)" "S_ISREG(_)") (pathKind (turn "_.stat(follow_symlinks=_)" pW) "os.path.isfile(_)" "S_ISREG(_)") :=
  bad pathKind_only pW "os.path.isfile(_)" "S_ISREG(_)", ((ob 2), (some (.at 1 [0]))), { tape := [ok (ob 2), ok (ob 0), ok (ob 4)] }
/-- `Path.is_mount`: `os.path.isdir(_)` in place of `os.path.ismount(_)` -/
theorem pathIsMount_wrong1 : Refuted (isMount_only pW) (isMount (swap "os.path.ismount(_)" "os.path.isdir(_)" pW)) :=
  bad isMount_only pW, (ob 5), { tape := [ok (ob 2)] }
/-- `Path.is_mount`: without `os.path.ismount(_)` -/
theorem pathIsMount_wrong2 : Refuted (isMount_only pW) (isMount (skip "os.path.ismount(_)" pW)) :=
  bad isMount_only pW, (ob 5), { tape := [ok (ob 2)] }
/-- `Path.is_mount`: None in place of its value -/
theorem pathIsMount_wrong3 : Refuted (isMount_only pW) (fun a => forget (isMount pW a)) :=
  bad isMount_only pW, (ob 5), { tape := [ok (ob 2)] }
/-- `Path.is_mount`: gives None where it has to raise -/
theorem pathIsMount_wrong4 : Refuted (isMount_only pW) (fun a => mute (.at 0 []) (isMount pW a)) :=
  bad isMount_only pW, (ob 2), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.is_symlink`: `os.path.lexists(_)` in place of `os.path.islink(_)` -/
theorem pathIsSymlink_wrong1 : Refuted (isSymlink_only pW) (isSymlink (swap "os.path.islink(_)" "os.path.lexists(_)" pW)) :=
  bad isSymlink_only pW, (ob 5), { tape := [ok (ob 3)] }
/-- `Path.is_symlink`: without `os.path.islink(_)` -/
theorem pathIsSymlink_wrong2 : Refuted (isSymlink_only pW) (isSymlink (skip "os.path.islink(_)" pW)) :=
  bad isSymlink_only pW, (ob 5), { tape := [ok (ob 3)] }
/-- `Path.is_symlink`: None in place of its value -/
theorem pathIsSymlink_wrong3 : Refuted (isSymlink_only pW) (fun a => forget (isSymlink pW a)) :=
  bad isSymlink_only pW, (ob 5), { tape := [ok (ob 3)] }
/-- `Path.is_symlink`: gives None where it has to raise -/
theorem pathIsSymlink_wrong4 : Refuted (isSymlink_only pW) (fun a => mute (.at 0 []) (isSymlink pW a)) :=
  bad isSymlink_only pW, (ob 0), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.is_junction`: `os.path.islink(_)` in place of `os.path.isjunction(_)` -/
theorem pathIsJunction_wrong1 : Refuted (isJunction_only pW) (isJunction (swap "os.path.isjunction(_)" "os.path.islink(_)" pW)) :=
  bad isJunction_only pW, (ob 1), { tape := [ok (ob 3)] }
/-- `Path.is_junction`: without `os.path.isjunction(_)` -/
theorem pathIsJunction_wrong2 : Refuted (isJunction_only pW) (isJunction (skip "os.path.isjunction(_)" pW)) :=
  bad isJunction_only pW, (ob 1), { tape := [ok (ob 3)] }
/-- `Path.is_junction`: None in place of its value -/
theorem pathIsJunction_wrong3 : Refuted (isJunction_only pW) (fun a => forget (isJunction pW a)) :=
  bad isJunction_only pW, (ob 1), { tape := [ok (ob 3)] }
/-- `Path.is_junction`: gives None where it has to raise -/
theorem pathIsJunction_wrong4 : Refuted (isJunction_only pW) (fun a => mute (.at 0 []) (isJunction pW a)) :=
  bad isJunction_only pW, (ob 4), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.is_block_device`: `S_ISCHR(_)` in place of `S_ISBLK(_)` -/
theorem pathIsBlockDevice_wrong1 : Refuted (device_only pW "S_ISBLK(_)") (device (swap "S_ISBLK(_)" "S_ISCHR(_)" pW) "S_ISBLK(_)") :=
  bad device_only pW "S_ISBLK(_)", (ob 2), { tape := [ok (ob 2), ok (ob 2), ok (ob 3)] }
/-- `Path.is_block_device`: no `except OSError` -/
theorem pathIsBlockDevice_wrong2 : Refuted (device_only pW "S_ISBLK(_)") (device (lose "OSError" pW) "S_ISBLK(_)") :=
  bad device_only pW "S_ISBLK(_)", (ob 1), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.is_block_device`: without `_.stat()` -/
theorem pathIsBlockDevice_wrong3 : Refuted (device_only pW "S_ISBLK(_)") (device (skip "_.stat()" pW) "S_ISBLK(_)") :=
  bad device_only pW "S_ISBLK(_)", (ob 2), { tape := [ok (ob 2), ok (ob 2), ok (ob 3)] }
/-- `Path.is_block_device`: `S_ISBLK(_)` in place of `_.stat()` -/
theorem pathIsBlockDevice_wrong4 : Refuted (device_only pW "S_ISBLK(_)") (device (swap "_.stat()" "S_ISBLK(_)" pW) "S_ISBLK(_)") :=
  bad device_only pW "S_ISBLK(_)", (ob 2), { tape := [ok (ob 2), ok (ob 2), ok (ob 3)] }
/-- `Path.is_char_device`: `S_ISBLK(_)` in place of `S_ISCHR(_)` -/
theorem pathIsCharDevice_wrong1 : Refuted (device_only pW "S_ISCHR(_)") (device (swap "S_ISCHR(_)" "S_ISBLK(_)" pW) "S_ISCHR(_)") :=
  bad device_only pW "S_ISCHR(_)", (ob 0), { tape := [ok (ob 0), ok (ob 1), ok (ob 4)] }
/-- `Path.is_char_device`: no `except OSError` -/
theorem pathIsCharDevice_wrong2 : Refuted (device_only pW "S_ISCHR(_)") (device (lose "OSError" pW) "S_ISCHR(_)") :=
  bad device_only pW "S_ISCHR(_)", (ob 3), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `Path.is_char_device`: without `_.stat()` -/
theorem pathIsCharDevice_wrong3 : Refuted (device_only pW "S_ISCHR(_)") (device (skip "_.stat()" pW) "S_ISCHR(_)") :=
  bad device_only pW "S_ISCHR(_)", (ob 0), { tape := [ok (ob 0), ok (ob 1), ok (ob 4)] }
/-- `Path.is_char_device`: `S_ISCHR(_)` in place of `_.stat()` -/
theorem pathIsCharDevice_wrong4 : Refuted (device_only pW "S_ISCHR(_)") (device (swap "_.stat()" "S_ISCHR(_)" pW) "S_ISCHR(_)") :=
  bad device_only pW "S_ISCHR(_)", (ob 0), { tape := [ok (ob 0), ok (ob 1), ok (ob 4)] }
/-- `Path.is_fifo`: `S_ISSOCK(_)` in place of `S_ISFIFO(_)` -/
theorem pathIsFifo_wrong1 : Refuted (device_only pW "S_ISFIFO(_)") (device (swap "S_ISFIFO(_)" "S_ISSOCK(_)" pW) "S_ISFIFO(_)") :=
  bad device_only pW "S_ISFIFO(_)", (ob 0), { tape := [ok (ob 0), ok (ob 0), ok (ob 1)] }
/-- `Path.is_fifo`: no `except OSError` -/
theorem pathIsFifo_wrong2 : Refuted (device_only pW "S_ISFIFO(_)") (device (lose "OSError" pW) "S_ISFIFO(_)") :=
  bad device_only pW "S_ISFIFO(_)", (ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.is_fifo`: without `_.stat()` -/
theorem pathIsFifo_wrong3 : Refuted (device_only pW "S_ISFIFO(_)") (device (skip "_.stat()" pW) "S_ISFIFO(_)") :=
  bad device_only pW "S_ISFIFO(_)", (ob 0), { tape := [ok (ob 0), ok (ob 0), ok (ob 1)] }
/-- `Path.is_fifo`: `S_ISFIFO(_)` in place of `_.stat()` -/
theorem pathIsFifo_wrong4 : Refuted (device_only pW "S_ISFIFO(_)") (device (swap "_.stat()" "S_ISFIFO(_)" pW) "S_ISFIFO(_)") :=
  bad device_only pW "S_ISFIFO(_)", (ob 0), { tape := [ok (ob 0), ok (ob 0), ok (ob 1)] }
/-- `Path.is_socket`: `S_ISFIFO(_)` in place of `S_ISSOCK(_)` -/
theorem pathIsSocket_wrong1 : Refuted (device_only pW "S_ISSOCK(_)") (device (swap "S_ISSOCK(_)" "S_ISFIFO(_)" pW) "S_ISSOCK(_)") :=
  bad device_only pW "S_ISSOCK(_)", (ob 3), { tape := [ok (ob 1), ok (ob 2), ok (ob 0)] }
/-- `Path.is_socket`: no `except OSError` -/
theorem pathIsSocket_wrong2 : Refuted (device_only pW "S_ISSOCK(_)") (device (lose "OSError" pW) "S_ISSOCK(_)") :=
  bad device_only pW "S_ISSOCK(_)", (ob 1), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.is_socket`: without `_.stat()` -/
theorem pathIsSocket_wrong3 : Refuted (device_only pW "S_ISSOCK(_)") (device (skip "_.stat()" pW) "S_ISSOCK(_)") :=
  bad device_only pW "S_ISSOCK(_)", (ob 3), { tape := [ok (ob 1), ok (ob 2), ok (ob 0)] }
/-- `Path.is_socket`: `S_ISSOCK(_)` in place of `_.stat()` -/
theorem pathIsSocket_wrong4 : Refuted (device_only pW "S_ISSOCK(_)") (device (swap "_.stat()" "S_ISSOCK(_)" pW) "S_ISSOCK(_)") :=
  bad device_only pW "S_ISSOCK(_)", (ob 3), { tape := [ok (ob 1), ok (ob 2), ok (ob 0)] }
/-- `Path.samefile`: `_ == _` in place of `_.with_segments(_)` -/
theorem pathSamefile_wrong1 : Refuted (samefile_only pW) (samefile (swap "_.with_segments(_)" "_ == _" pW)) :=
  bad samefile_only pW, ((ob 2), (ob 2)), { tape := [ok (ob 4), { raise := some (errV "AttributeError" 2) }, { raise := some (errV "AttributeError" 0) }] }
/-- `Path.samefile`: no `except AttributeError` -/
theorem pathSamefile_wrong2 : Refuted (samefile_only pW) (samefile (lose "AttributeError" pW)) :=
  bad samefile_only pW, ((ob 2), (ob 2)), { tape := [ok (ob 4), { raise := some (errV "AttributeError" 2) }, { raise := some (errV "AttributeError" 0) }] }
/-- `Path.samefile`: without `_.stat()` -/
theorem pathSamefile_wrong3 : Refuted (samefile_only pW) (samefile (skip "_.stat()" pW)) :=
  bad samefile_only pW, ((ob 0), (ob 4)), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.samefile`: the arguments of `_.with_segments(_)` the other way round -/
theorem pathSamefile_wrong4 : Refuted (samefile_only pW) (samefile (turn "_.with_segments(_)" pW)) :=
  bad samefile_only pW, ((ob 1), (ob 4)), { tape := [ok (ob 3), { raise := some (errV "AttributeError" 2) }, { raise := some (errV "AttributeError" 2) }] }
/-- `Path.open`: the opposite of what `_ in _` says -/
theorem pathOpen_wrong1 : Refuted (pathOpen_only pW) (pathOpen (deny "_ in _" pW)) :=
  bad pathOpen_only pW, ((ob 2), (some (ob 1)), (some (ob 5)), none, (some (ob 0)), none), { tape := [yes, ok (ob 0)] }
/-- `Path.open`: without `io.open(_, _, _, _, _, _)` -/
theorem pathOpen_wrong2 : Refuted (pathOpen_only pW) (pathOpen (skip "io.open(_, _, _, _, _, _)" pW)) :=
  bad pathOpen_only pW, ((ob 2), (some (ob 1)), (some (ob 5)), none, (some (ob 0)), none), { tape := [yes, ok (ob 0)] }
/-- `Path.open`: 0 in place of -1 -/
theorem pathOpen_wrong3 : Refuted (pathOpen_only pW) (pathOpen (int' (-1) (0) pW)) :=
  bad pathOpen_only pW, ((ob 1), (some (ob 2)), none, none, (some (ob 1)), none), { tape := [yes, ok (ob 2)] }
/-- `Path.open`: the arguments of `io.open(_, _, _, _, _, _)` the other way round -/
theorem pathOpen_wrong4 : Refuted (pathOpen_only pW) (pathOpen (turn "io.open(_, _, _, _, _, _)" pW)) :=
  bad pathOpen_only pW, ((ob 2), (some (ob 1)), (some (ob 5)), none, (some (ob 0)), none), { tape := [yes, ok (ob 0)] }
/-- `Path.read_bytes`: `_.read()` in place of `_.__enter__()` -/
theorem pathReadBytes_wrong1 : Refuted (readBytes_only pW) (readBytes (swap "_.__enter__()" "_.read()" pW)) :=
  bad readBytes_only pW, (ob 4), { tape := [ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 1)] }
/-- `Path.read_bytes`: without `_.open(mode=_, buffering=_)` -/
theorem pathReadBytes_wrong2 : Refuted (readBytes_only pW) (readBytes (skip "_.open(mode=_, buffering=_)" pW)) :=
  bad readBytes_only pW, (ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.read_bytes`: 1 in place of 0 -/
theorem pathReadBytes_wrong3 : Refuted (readBytes_only pW) (readBytes (int' (0) (1) pW)) :=
  bad readBytes_only pW, (ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.read_bytes`: the arguments of `_.open(mode=_, buffering=_)` the other way round -/
theorem pathReadBytes_wrong4 : Refuted (readBytes_only pW) (readBytes (turn "_.open(mode=_, buffering=_)" pW)) :=
  bad readBytes_only pW, (ob 5), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.read_text`: `_.__enter__()` in place of `io.text_encoding(_)` -/
theorem pathReadText_wrong1 : Refuted (readText_only pW) (readText (swap "io.text_encoding(_)" "_.__enter__()" pW)) :=
  bad readText_only pW, ((ob 1), (some (ob 2)), (some (ob 3)), none), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.read_text`: without `io.text_encoding(_)` -/
theorem pathReadText_wrong2 : Refuted (readText_only pW) (readText (skip "io.text_encoding(_)" pW)) :=
  bad readText_only pW, ((ob 1), (some (ob 2)), (some (ob 3)), none), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.read_text`: the arguments of `_.open(mode=_, encoding=_, errors=_, newline=_)` the other way round -/
theorem pathReadText_wrong3 : Refuted (readText_only pW) (readText (turn "_.open(mode=_, encoding=_, errors=_, newline=_)" pW)) :=
  bad readText_only pW, ((ob 4), none, none, (some (ob 5))), { tape := [ok (ob 2), { raise := some (errV "OSError" 1) }] }
/-- `Path.read_text`: the text '' in place of 'r' -/
theorem pathReadText_wrong4 : Refuted (readText_only pW) (readText (text' "r" "" pW)) :=
  bad readText_only pW, ((ob 4), none, none, (some (ob 5))), { tape := [ok (ob 2), { raise := some (errV "OSError" 1) }] }
/-- `Path.write_bytes`: `_.__enter__()` in place of `memoryview(_)` -/
theorem pathWriteBytes_wrong1 : Refuted (writeBytes_only pW) (writeBytes (swap "memoryview(_)" "_.__enter__()" pW)) :=
  bad writeBytes_only pW, ((ob 5), (ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.write_bytes`: without `memoryview(_)` -/
theorem pathWriteBytes_wrong2 : Refuted (writeBytes_only pW) (writeBytes (skip "memoryview(_)" pW)) :=
  bad writeBytes_only pW, ((ob 5), (ob 1)), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.write_bytes`: the arguments of `_.open(mode=_)` the other way round -/
theorem pathWriteBytes_wrong3 : Refuted (writeBytes_only pW) (writeBytes (turn "_.open(mode=_)" pW)) :=
  bad writeBytes_only pW, ((ob 3), (ob 5)), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }] }
/-- `Path.write_bytes`: the text '' in place of 'wb' -/
theorem pathWriteBytes_wrong4 : Refuted (writeBytes_only pW) (writeBytes (text' "wb" "" pW)) :=
  bad writeBytes_only pW, ((ob 3), (ob 5)), { tape := [ok (ob 3), { raise := some (errV "OSError" 2) }] }
/-- `Path.write_text`: `_.__enter__()` in place of `io.text_encoding(_)` -/
theorem pathWriteText_wrong1 : Refuted (writeText_only pW) (writeText (swap "io.text_encoding(_)" "_.__enter__()" pW)) :=
  bad writeText_only pW, ((ob 5), (ob 5), none, none, none), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.write_text`: the opposite of what `isinstance(_, str)` says -/
theorem pathWriteText_wrong2 : Refuted (writeText_only pW) (writeText (deny "isinstance(_, str)" pW)) :=
  bad writeText_only pW, ((ob 1), (ob 3), none, (some (ob 3)), none), { tape := [ok (ob 3), no, ok (ob 1), ok (ob 3), { t := [] }] }
/-- `Path.write_text`: without `io.text_encoding(_)` -/
theorem pathWriteText_wrong3 : Refuted (writeText_only pW) (writeText (skip "io.text_encoding(_)" pW)) :=
  bad writeText_only pW, ((ob 5), (ob 5), none, none, none), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.write_text`: the arguments of `_.open(mode=_, encoding=_, errors=_, newline=_)` the other way round -/
theorem pathWriteText_wrong4 : Refuted (writeText_only pW) (writeText (turn "_.open(mode=_, encoding=_, errors=_, newline=_)" pW)) :=
  bad writeText_only pW, ((ob 3), (ob 3), none, none, none), { tape := [ok (ob 1), yes, { raise := some (errV "ValueError" 2) }] }
/-- `Path._filter_trailing_slash`: `sep` in place of `parser` -/
theorem pathFilterTrailingSlash_wrong1 : Refuted (filterSlash_only pW 10) (filterSlash (swap "parser" "sep" pW) 10) :=
  bad filterSlash_only pW 10, ((ob 0), (ob 5)), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `Path._filter_trailing_slash`: the opposite of what `_ == _` says -/
theorem pathFilterTrailingSlash_wrong2 : Refuted (filterSlash_only pW 10) (filterSlash (deny "_ == _" pW) 10) :=
  bad filterSlash_only pW 10, ((ob 5), (ob 2)), { tape := [ok (ob 2), ok (ob 4), ok (ob 2), is 0, { o := (ob 5), stop := false }, is 1, ok (ob 5), no, ok (ob 2), {}] }
/-- `Path._filter_trailing_slash`: without `len(_)` -/
theorem pathFilterTrailingSlash_wrong3 : Refuted (filterSlash_only pW 10) (filterSlash (skip "len(_)" pW) 10) :=
  bad filterSlash_only pW 10, ((ob 3), (ob 1)), { tape := [ok (ob 1), ok (ob 0), ok (ob 4), is 1, {}] }
/-- `Path._filter_trailing_slash`: 0 in place of -1 -/
theorem pathFilterTrailingSlash_wrong4 : Refuted (filterSlash_only pW 10) (filterSlash (int' (-1) (0) pW) 10) :=
  bad filterSlash_only pW 10, ((ob 5), (ob 2)), { tape := [ok (ob 2), ok (ob 4), ok (ob 2), is 0, { o := (ob 5), stop := false }, is 1, ok (ob 5), no, ok (ob 2), {}] }
/-- `Path._from_dir_entry`: `_info` in place of `_str` -/
theorem pathFromDirEntry_wrong1 : Refuted (fromEntry_only pW) (fromEntry (swap "_str" "_info" pW)) :=
  bad fromEntry_only pW, ((ob 4), (ob 4), (ob 4)), { tape := [ok (ob 3), { raise := some (errV "OSError" 1) }] }
/-- `Path._from_dir_entry`: without `_.with_segments(_)` -/
theorem pathFromDirEntry_wrong2 : Refuted (fromEntry_only pW) (fromEntry (skip "_.with_segments(_)" pW)) :=
  bad fromEntry_only pW, ((ob 3), (ob 2), (ob 0)), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path._from_dir_entry`: the arguments of `_.with_segments(_)` the other way round -/
theorem pathFromDirEntry_wrong3 : Refuted (fromEntry_only pW) (fromEntry (turn "_.with_segments(_)" pW)) :=
  bad fromEntry_only pW, ((ob 3), (ob 2), (ob 0)), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path._from_dir_entry`: `_str` in place of `_info` -/
theorem pathFromDirEntry_wrong4 : Refuted (fromEntry_only pW) (fromEntry (swap "_info" "_str" pW)) :=
  bad fromEntry_only pW, ((ob 1), (ob 2), (ob 4)), { tape := [ok (ob 2), ok (ob 5), ok (ob 0), ok (ob 2), ok (ob 5)] }
/-- `Path.iterdir`: `os.scandir(_)` in place of `str(_)` -/
theorem pathIterdir_wrong1 : Refuted (iterdir_only pW) (iterdir (swap "str(_)" "os.scandir(_)" pW)) :=
  bad iterdir_only pW, (ob 4), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.iterdir`: the opposite of what `_ == _` says -/
theorem pathIterdir_wrong2 : Refuted (iterdir_only pW) (iterdir (deny "_ == _" pW)) :=
  bad iterdir_only pW, (ob 2), { tape := [ok (ob 1), ok (ob 5), ok (ob 4), ok (lstV []), ok (ob 0), yes] }
/-- `Path.iterdir`: without `str(_)` -/
theorem pathIterdir_wrong3 : Refuted (iterdir_only pW) (iterdir (skip "str(_)" pW)) :=
  bad iterdir_only pW, (ob 4), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.iterdir`: the text '' in place of '.' -/
theorem pathIterdir_wrong4 : Refuted (iterdir_only pW) (iterdir (text' "." "" pW)) :=
  bad iterdir_only pW, (ob 2), { tape := [ok (ob 1), ok (ob 5), ok (ob 4), ok (lstV []), ok (ob 0), yes] }
/-- `entries by name`: without `_._from_dir_entry(_, _)` -/
theorem entriesByName_wrong1 : Refuted (entries_only pW "name" 10) (entries (skip "_._from_dir_entry(_, _)" pW) "name" 10) :=
  bad entries_only pW "name" 10, ((ob 5), (ob 1)), { tape := [{ o := (ob 3), stop := false }, ok (ob 4), ok (ob 2), ok (ob 4), {}] }
/-- `entries by name`: the arguments of `_._from_dir_entry(_, _)` the other way round -/
theorem entriesByName_wrong2 : Refuted (entries_only pW "name" 10) (entries (turn "_._from_dir_entry(_, _)" pW) "name" 10) :=
  bad entries_only pW "name" 10, ((ob 5), (ob 1)), { tape := [{ o := (ob 3), stop := false }, ok (ob 4), ok (ob 2), ok (ob 4), {}] }
/-- `entries by name`: without `yield` -/
theorem entriesByName_wrong3 : Refuted (entries_only pW "name" 10) (entries (skip "yield" pW) "name" 10) :=
  bad entries_only pW "name" 10, ((ob 5), (ob 1)), { tape := [{ o := (ob 3), stop := false }, ok (ob 4), ok (ob 2), ok (ob 4), {}] }
/-- `entries by name`: gives None where it has to raise -/
theorem entriesByName_wrong4 : Refuted (entries_only pW "name" 10) (fun a => mute () (entries pW "name" 10 a)) :=
  bad entries_only pW "name" 10, ((ob 2), (ob 1)), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `entries by path`: without `_._from_dir_entry(_, _)` -/
theorem entriesByPath_wrong1 : Refuted (entries_only pW "path" 10) (entries (skip "_._from_dir_entry(_, _)" pW) "path" 10) :=
  bad entries_only pW "path" 10, ((ob 0), (ob 3)), { tape := [{ o := (ob 3), stop := false }, ok (ob 5), ok (ob 0), ok (ob 1), {}] }
/-- `entries by path`: the arguments of `_._from_dir_entry(_, _)` the other way round -/
theorem entriesByPath_wrong2 : Refuted (entries_only pW "path" 10) (entries (turn "_._from_dir_entry(_, _)" pW) "path" 10) :=
  bad entries_only pW "path" 10, ((ob 0), (ob 3)), { tape := [{ o := (ob 3), stop := false }, ok (ob 5), ok (ob 0), ok (ob 1), {}] }
/-- `entries by path`: without `yield` -/
theorem entriesByPath_wrong3 : Refuted (entries_only pW "path" 10) (entries (skip "yield" pW) "path" 10) :=
  bad entries_only pW "path" 10, ((ob 0), (ob 3)), { tape := [{ o := (ob 3), stop := false }, ok (ob 5), ok (ob 0), ok (ob 1), {}] }
/-- `entries by path`: gives None where it has to raise -/
theorem entriesByPath_wrong4 : Refuted (entries_only pW "path" 10) (fun a => mute () (entries pW "path" 10 a)) :=
  bad entries_only pW "path" 10, ((ob 4), (ob 4)), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.glob`: `_._parse_pattern(_)` in place of `_._filter_trailing_slash(_)` -/
theorem pathGlob_wrong1 : Refuted (glob_only pW) (glob (swap "_._filter_trailing_slash(_)" "_._parse_pattern(_)" pW)) :=
  bad glob_only pW, ((ob 3), (ob 4), (some (.at 1 [0])), (some (.at 1 [1]))), { tape := [ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 5), ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 4), yes, ok (ob 0), ok (ob 0), ok (ob 4), no, ok (ob 0), yes, ok (ob 5), ok (ob 4), ok (ob 4)] }
/-- `Path.glob`: the opposite of what `_ == _` says -/
theorem pathGlob_wrong2 : Refuted (glob_only pW) (glob (deny "_ == _" pW)) :=
  bad glob_only pW, ((ob 2), (ob 2), (some (.at 1 [0])), (some (.at 1 [1]))), { tape := [ok (ob 2), ok (ob 4), ok (ob 5), ok (ob 0), ok (ob 5), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 3), ok (ob 1), no, ok (ob 0), no, ok (ob 1), no, ok (ob 5), ok (ob 5)] }
/-- `Path.glob`: without `_._filter_trailing_slash(_)` -/
theorem pathGlob_wrong3 : Refuted (glob_only pW) (glob (skip "_._filter_trailing_slash(_)" pW)) :=
  bad glob_only pW, ((ob 3), (ob 4), (some (.at 1 [0])), (some (.at 1 [1]))), { tape := [ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 5), ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 4), yes, ok (ob 0), ok (ob 0), ok (ob 4), no, ok (ob 0), yes, ok (ob 5), ok (ob 4), ok (ob 4)] }
/-- `Path.glob`: 0 in place of -1 -/
theorem pathGlob_wrong4 : Refuted (glob_only pW) (glob (int' (-1) (0) pW)) :=
  bad glob_only pW, ((ob 2), (ob 2), (some (.at 1 [0])), (some (.at 1 [1]))), { tape := [ok (ob 2), ok (ob 4), ok (ob 5), ok (ob 0), ok (ob 5), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 3), ok (ob 1), no, ok (ob 0), no, ok (ob 1), no, ok (ob 5), ok (ob 5)] }
/-- `Path.glob`: the arguments of `_._filter_trailing_slash(_)` the other way round -/
theorem pathGlob_wrong5 : Refuted (glob_only pW) (glob (turn "_._filter_trailing_slash(_)" pW)) :=
  bad glob_only pW, ((ob 3), (ob 4), (some (.at 1 [0])), (some (.at 1 [1]))), { tape := [ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 1), ok (ob 5), ok (ob 2), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 4), yes, ok (ob 0), ok (ob 0), ok (ob 4), no, ok (ob 0), yes, ok (ob 5), ok (ob 4), ok (ob 4)] }
/-- `Path.glob`: the text '' in place of '**' -/
theorem pathGlob_wrong6 : Refuted (glob_only pW) (glob (text' "**" "" pW)) :=
  bad glob_only pW, ((ob 2), (ob 2), (some (.at 1 [0])), (some (.at 1 [1]))), { tape := [ok (ob 2), ok (ob 4), ok (ob 5), ok (ob 0), ok (ob 5), ok (ob 1), ok (ob 3), ok (ob 3), ok (ob 4), ok (ob 3), ok (ob 1), no, ok (ob 0), no, ok (ob 1), no, ok (ob 5), ok (ob 5)] }
/-- `Path.rglob`: without `sys.audit(_, _, _)` -/
theorem pathRglob_wrong1 : Refuted (rglob_only pW) (rglob (skip "sys.audit(_, _, _)" pW)) :=
  bad rglob_only pW, ((ob 4), (ob 1), (some (.at 1 [1])), none), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.rglob`: the arguments of `sys.audit(_, _, _)` the other way round -/
theorem pathRglob_wrong2 : Refuted (rglob_only pW) (rglob (turn "sys.audit(_, _, _)" pW)) :=
  bad rglob_only pW, ((ob 4), (ob 1), (some (.at 1 [1])), none), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.rglob`: the text '' in place of 'pathlib.Path.rglob' -/
theorem pathRglob_wrong3 : Refuted (rglob_only pW) (rglob (text' "pathlib.Path.rglob" "" pW)) :=
  bad rglob_only pW, ((ob 4), (ob 1), (some (.at 1 [1])), none), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `Path.rglob`: None is an object as any other -/
theorem pathRglob_wrong4 : Refuted (rglob_only pW) (rglob (noNone pW)) :=
  bad rglob_only pW, ((ob 5), (ob 2), none, (some (.at 1 [1]))), { tape := [ok (ob 3), ok (ob 0), ok (ob 4), ok (ob 0)] }
/-- `Path.walk`: `_ == _` in place of `_[_:]` -/
theorem pathWalk_wrong1 : Refuted (walk_only pW 10) (walk (swap "_[_:]" "_ == _" pW) 10) :=
  bad walk_only pW 10, ((ob 0), (some (.at 1 [0])), (some (.at 0 [])), (some (.at 1 [1]))), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), { o := (tupV [(ob 5), (ob 5), (ob 2)]), stop := false }, yes, ok (ob 5), ok (ob 1), ok (ob 2), {}] }
/-- `Path.walk`: the opposite of what `_ == _` says -/
theorem pathWalk_wrong2 : Refuted (walk_only pW 10) (walk (deny "_ == _" pW) 10) :=
  bad walk_only pW 10, ((ob 3), (some (ob 0)), (some (.at 0 [])), none), { tape := [ok (ob 5), ok (ob 3), ok (ob 2), { o := (tupV [(ob 5), (ob 1), (ob 4)]), stop := false }, no, ok (ob 4), ok (ob 5), {}] }
/-- `Path.walk`: without `_[_:]` -/
theorem pathWalk_wrong3 : Refuted (walk_only pW 10) (walk (skip "_[_:]" pW) 10) :=
  bad walk_only pW 10, ((ob 0), (some (.at 1 [0])), (some (.at 0 [])), (some (.at 1 [1]))), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), { o := (tupV [(ob 5), (ob 5), (ob 2)]), stop := false }, yes, ok (ob 5), ok (ob 1), ok (ob 2), {}] }
/-- `Path.walk`: 3 in place of 2 -/
theorem pathWalk_wrong4 : Refuted (walk_only pW 10) (walk (int' (2) (3) pW) 10) :=
  bad walk_only pW 10, ((ob 0), (some (.at 1 [0])), (some (.at 0 [])), (some (.at 1 [1]))), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), { o := (tupV [(ob 5), (ob 5), (ob 2)]), stop := false }, yes, ok (ob 5), ok (ob 1), ok (ob 2), {}] }
/-- `Path.walk`: the arguments of `_[_:]` the other way round -/
theorem pathWalk_wrong5 : Refuted (walk_only pW 10) (walk (turn "_[_:]" pW) 10) :=
  bad walk_only pW 10, ((ob 0), (some (.at 1 [0])), (some (.at 0 [])), (some (.at 1 [1]))), { tape := [ok (ob 3), ok (ob 0), ok (ob 0), { o := (tupV [(ob 5), (ob 5), (ob 2)]), stop := false }, yes, ok (ob 5), ok (ob 1), ok (ob 2), {}] }
/-- `Path.walk`: the text '' in place of '.' -/
theorem pathWalk_wrong6 : Refuted (walk_only pW 10) (walk (text' "." "" pW) 10) :=
  bad walk_only pW 10, ((ob 3), (some (ob 0)), (some (.at 0 [])), none), { tape := [ok (ob 5), ok (ob 3), ok (ob 2), { o := (tupV [(ob 5), (ob 1), (ob 4)]), stop := false }, no, ok (ob 4), ok (ob 5), {}] }
/-- `Path.absolute`: `root` in place of `parser` -/
theorem pathAbsolute_wrong1 : Refuted (absolute_only pW) (absolute (swap "parser" "root" pW)) :=
  bad absolute_only pW, (ob 2), { tape := [ok (ob 2), no, ok (ob 4), no, ok (ob 5), no, ok (ob 5), ok (lstV [(ob 3)]), ok (tupV [(ob 5), (ob 0), (ob 5)]), yes, ok (ob 2), ok (ob 0), ok (lstV [(ob 4), (ob 0)]), ok (lstV [(ob 4), (ob 3)]), ok (ob 3)] }
/-- `Path.absolute`: without `_.split(_)` -/
theorem pathAbsolute_wrong2 : Refuted (absolute_only pW) (absolute (skip "_.split(_)" pW)) :=
  bad absolute_only pW, (ob 2), { tape := [ok (ob 2), no, ok (ob 4), no, ok (ob 5), no, ok (ob 5), ok (lstV [(ob 3)]), ok (tupV [(ob 5), (ob 0), (ob 5)]), yes, ok (ob 2), ok (ob 0), ok (lstV [(ob 4), (ob 0)]), ok (lstV [(ob 4), (ob 3)]), ok (ob 3)] }
/-- `Path.absolute`: the arguments of `_.split(_)` the other way round -/
theorem pathAbsolute_wrong3 : Refuted (absolute_only pW) (absolute (turn "_.split(_)" pW)) :=
  bad absolute_only pW, (ob 2), { tape := [ok (ob 2), no, ok (ob 4), no, ok (ob 5), no, ok (ob 5), ok (lstV [(ob 3)]), ok (tupV [(ob 5), (ob 0), (ob 5)]), yes, ok (ob 2), ok (ob 0), ok (lstV [(ob 4), (ob 0)]), ok (lstV [(ob 4), (ob 3)]), ok (ob 3)] }
/-- `Path.absolute`: `_tail` in place of `parser` -/
theorem pathAbsolute_wrong4 : Refuted (absolute_only pW) (absolute (swap "parser" "_tail" pW)) :=
  bad absolute_only pW, (ob 2), { tape := [ok (ob 2), no, ok (ob 4), no, ok (ob 5), no, ok (ob 5), ok (lstV [(ob 3)]), ok (tupV [(ob 5), (ob 0), (ob 5)]), yes, ok (ob 2), ok (ob 0), ok (lstV [(ob 4), (ob 0)]), ok (lstV [(ob 4), (ob 3)]), ok (ob 3)] }
/-- `Path.absolute`: the opposite of every truth -/
theorem pathAbsolute_wrong5 : Refuted (absolute_only pW) (absolute (denyAll pW)) :=
  bad absolute_only pW, (ob 4), { tape := [ok (ob 4), yes] }
/-- `Path.absolute`: without `os.path.abspath(_)` -/
theorem pathAbsolute_wrong6 : Refuted (absolute_only pW) (absolute (skip "os.path.abspath(_)" pW)) :=
  bad absolute_only pW, (ob 0), { tape := [ok (ob 4), no, ok (ob 5), no, ok (ob 1), yes, ok (ob 3), ok (ob 1), ok (lstV []), ok (ob 4)] }
/-- `Path.cwd`: without `os.getcwd()` -/
theorem pathCwd_wrong1 : Refuted (cwd_only pW) (cwd (skip "os.getcwd()" pW)) :=
  bad cwd_only pW, (ob 4), { tape := [ok (ob 2), ok (ob 5), ok (ob 5)] }
/-- `Path.cwd`: the arguments of `_(_)` the other way round -/
theorem pathCwd_wrong2 : Refuted (cwd_only pW) (cwd (turn "_(_)" pW)) :=
  bad cwd_only pW, (ob 4), { tape := [ok (ob 2), ok (ob 5), ok (ob 5)] }
/-- `Path.cwd`: without `_(_)` -/
theorem pathCwd_wrong3 : Refuted (cwd_only pW) (cwd (skip "_(_)" pW)) :=
  bad cwd_only pW, (ob 4), { tape := [ok (ob 2), ok (ob 5), ok (ob 5)] }
/-- `Path.cwd`: None in place of its value -/
theorem pathCwd_wrong4 : Refuted (cwd_only pW) (fun a => forget (cwd pW a)) :=
  bad cwd_only pW, (ob 4), { tape := [ok (ob 2), ok (ob 5), ok (ob 5)] }
/-- `Path.resolve`: `os.path.abspath(_)` in place of `os.path.realpath(_, strict=_)` -/
theorem pathResolve_wrong1 : Refuted (resolve_only pW) (resolve (swap "os.path.realpath(_, strict=_)" "os.path.abspath(_)" pW)) :=
  bad resolve_only pW, ((ob 5), (some (ob 2))), { tape := [ok (ob 4), ok (ob 2)] }
/-- `Path.resolve`: without `os.path.realpath(_, strict=_)` -/
theorem pathResolve_wrong2 : Refuted (resolve_only pW) (resolve (skip "os.path.realpath(_, strict=_)" pW)) :=
  bad resolve_only pW, ((ob 5), (some (ob 2))), { tape := [ok (ob 4), ok (ob 2)] }
/-- `Path.resolve`: the arguments of `os.path.realpath(_, strict=_)` the other way round -/
theorem pathResolve_wrong3 : Refuted (resolve_only pW) (resolve (turn "os.path.realpath(_, strict=_)" pW)) :=
  bad resolve_only pW, ((ob 5), (some (ob 2))), { tape := [ok (ob 4), ok (ob 2)] }
/-- `Path.resolve`: without `_.with_segments(_)` -/
theorem pathResolve_wrong4 : Refuted (resolve_only pW) (resolve (skip "_.with_segments(_)" pW)) :=
  bad resolve_only pW, ((ob 5), (some (ob 2))), { tape := [ok (ob 4), ok (ob 2)] }
/-- `Path.owner`: `pw_gecos` in place of `pw_name` -/
theorem pathOwner_wrong1 : Refuted (ownerOf_only pW "st_uid" "pwd.getpwuid(_)" "pw_name") (ownerOf (swap "pw_name" "pw_gecos" pW) "st_uid" "pwd.getpwuid(_)" "pw_name") :=
  bad ownerOf_only pW "st_uid" "pwd.getpwuid(_)" "pw_name", ((ob 5), none), { tape := [ok (ob 2), ok (ob 2), ok (ob 1), ok (ob 5)] }
/-- `Path.owner`: without `_.stat(follow_symlinks=_)` -/
theorem pathOwner_wrong2 : Refuted (ownerOf_only pW "st_uid" "pwd.getpwuid(_)" "pw_name") (ownerOf (skip "_.stat(follow_symlinks=_)" pW) "st_uid" "pwd.getpwuid(_)" "pw_name") :=
  bad ownerOf_only pW "st_uid" "pwd.getpwuid(_)" "pw_name", ((ob 0), (some (.at 1 [0]))), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.owner`: the arguments of `_.stat(follow_symlinks=_)` the other way round -/
theorem pathOwner_wrong3 : Refuted (ownerOf_only pW "st_uid" "pwd.getpwuid(_)" "pw_name") (ownerOf (turn "_.stat(follow_symlinks=_)" pW) "st_uid" "pwd.getpwuid(_)" "pw_name") :=
  bad ownerOf_only pW "st_uid" "pwd.getpwuid(_)" "pw_name", ((ob 0), (some (.at 1 [0]))), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `Path.owner`: `st_gid` in place of `st_uid` -/
theorem pathOwner_wrong4 : Refuted (ownerOf_only pW "st_uid" "pwd.getpwuid(_)" "pw_name") (ownerOf (swap "st_uid" "st_gid" pW) "st_uid" "pwd.getpwuid(_)" "pw_name") :=
  bad ownerOf_only pW "st_uid" "pwd.getpwuid(_)" "pw_name", ((ob 5), none), { tape := [ok (ob 2), ok (ob 2), ok (ob 1), ok (ob 5)] }
end PyLean.TextLibs.Pl
