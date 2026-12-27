import PyLean.TextLibs.Sh.Mutant
import PyLean.TextLibs.Sh.CopySpec

/-! Wrong functions: none of them fulfils the statement of CopySpec.lean. -/

namespace PyLean.TextLibs.Sh
/-- `_fastcopy_fcopyfile`: no `except OSError` -/
theorem fastcopyFcopyfile_wrong1 : Refuted (fcopyfile_only tW) (fun a => fcopyfile (lose "OSError" tW) a.1 a.2.1 a.2.2) :=
  bad fcopyfile_only tW, ((.at 3 [1]), (.at 3 [4]), (.at 3 [1])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { raise := some (errV "OSError" 1) }, { raise := some (errV "ValueError" 0) }] }
/-- `_fastcopy_fcopyfile`: 5 in place of 22 -/
theorem fastcopyFcopyfile_wrong2 : Refuted (fcopyfile_only tW) (fun a => fcopyfile (int' 22 5 tW) a.1 a.2.1 a.2.2) :=
  bad fcopyfile_only tW, ((.at 3 [4]), (.at 3 [4]), (.at 3 [4])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { raise := some (errV "OSError" 1) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.int 5) }] }
/-- `_fastcopy_fcopyfile`: without `filename2` -/
theorem fastcopyFcopyfile_wrong3 : Refuted (fcopyfile_only tW) (fun a => fcopyfile (skip "filename2" tW) a.1 a.2.1 a.2.2) :=
  bad fcopyfile_only tW, ((.at 3 [2]), (.at 3 [4]), (.at 3 [0])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { raise := some (errV "OSError" 1) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { o := (.int 95) }] }
/-- `_fastcopy_fcopyfile`: `except Exception` takes every exception -/
theorem fastcopyFcopyfile_wrong4 : Refuted (fcopyfile_only tW) (fun a => fcopyfile (grab "Exception" tW) a.1 a.2.1 a.2.2) :=
  bad fcopyfile_only tW, ((.at 3 [3]), (.at 3 [5]), (.at 3 [0])), { tape := [{ raise := some (errV "KeyboardInterrupt" 1) }] }
/-- `_determine_linux_fastcopy_blocksize`: no `except OSError` -/
theorem determineLinuxFastcopyBlocksize_wrong1 : Refuted (blocksize_only tW) (fun a => blocksize (lose "OSError" tW) a) :=
  bad blocksize_only tW, (.at 3 [2]), { tape := [{ raise := some (errV "OSError" 1) }, { i := 4294967295 }] }
/-- `_determine_linux_fastcopy_blocksize`: `except OSError` takes every exception -/
theorem determineLinuxFastcopyBlocksize_wrong2 : Refuted (blocksize_only tW) (fun a => blocksize (grab "OSError" tW) a) :=
  bad blocksize_only tW, (.at 3 [3]), { tape := [{ raise := some (errV "ValueError" 2) }] }
/-- `_determine_linux_fastcopy_blocksize`: without `_.st_size` -/
theorem determineLinuxFastcopyBlocksize_wrong3 : Refuted (blocksize_only tW) (fun a => blocksize (skip "_.st_size" tW) a) :=
  bad blocksize_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [2]) }, { i := 1 }, { i := 4294967295 }] }
/-- `_determine_linux_fastcopy_blocksize`: without `sys.maxsize` -/
theorem determineLinuxFastcopyBlocksize_wrong4 : Refuted (blocksize_only tW) (fun a => blocksize (skip "sys.maxsize" tW) a) :=
  bad blocksize_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [2]) }, { i := 1 }, { i := 4294967295 }] }
/-- `_fastcopy_copy_file_range`: no `except OSError` -/
theorem fastcopyCopyFileRange_wrong1 : Refuted (copyRange_only tW 10) (fun a => copyRange (lose "OSError" tW) 10 a.1 a.2) :=
  bad copyRange_only tW 10, ((.at 3 [5]), (.at 3 [4])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [0]) }, {}, { i := 1 }, { raise := some (errV "OSError" 0) }, { o := (.at 3 [4]) }, { raise := some (errV "OSError" 2) }] }
/-- `_fastcopy_copy_file_range`: 5 in place of 28 -/
theorem fastcopyCopyFileRange_wrong2 : Refuted (copyRange_only tW 10) (fun a => copyRange (int' 28 5 tW) 10 a.1 a.2) :=
  bad copyRange_only tW 10, ((.at 3 [2]), (.at 3 [3])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [2]) }, {}, { raise := some (errV "OSError" 1) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.int 5) }, { i := 3 }] }
/-- `_fastcopy_copy_file_range`: without `os.lseek(_, _, _)` -/
theorem fastcopyCopyFileRange_wrong3 : Refuted (copyRange_only tW 10) (fun a => copyRange (skip "os.lseek(_, _, _)" tW) 10 a.1 a.2) :=
  bad copyRange_only tW 10, ((.at 3 [2]), (.at 3 [3])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [2]) }, {}, { raise := some (errV "OSError" 1) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.int 5) }, { i := 3 }] }
/-- `_fastcopy_copy_file_range`: blocks of 0 bytes -/
theorem fastcopyCopyFileRange_wrong4 : Refuted (copyRange_only tW 10) (fun a => copyRange (skip "_determine_linux_fastcopy_blocksize(_)" tW) 10 a.1 a.2) :=
  bad copyRange_only tW 10, ((.at 3 [4]), (.at 3 [1])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { i := 1 }, {}] }
/-- `_fastcopy_sendfile`: no `except OSError` -/
theorem fastcopySendfile_wrong1 : Refuted (sendfile_only tW 10) (fun a => sendfile (lose "OSError" tW) 10 a.1 a.2) :=
  bad sendfile_only tW 10, ((.at 3 [2]), (.at 3 [5])), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [4]) }, {}, { raise := some (errV "OSError" 2) }, { raise := some (errV "KeyboardInterrupt" 0) }] }
/-- `_fastcopy_sendfile`: 22 in place of 88 -/
theorem fastcopySendfile_wrong2 : Refuted (sendfile_only tW 10) (fun a => sendfile (int' 88 22 tW) 10 a.1 a.2) :=
  bad sendfile_only tW 10, ((.at 3 [4]), (.at 3 [1])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { i := 2 }, { raise := some (errV "OSError" 0) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.int 88) }, {}] }
/-- `_fastcopy_sendfile`: without `_USE_CP_SENDFILE = False` -/
theorem fastcopySendfile_wrong3 : Refuted (sendfile_only tW 10) (fun a => sendfile (skip "_USE_CP_SENDFILE = False" tW) 10 a.1 a.2) :=
  bad sendfile_only tW 10, ((.at 3 [4]), (.at 3 [1])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { i := 2 }, { raise := some (errV "OSError" 0) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.int 88) }, {}] }
/-- `_fastcopy_sendfile`: without `os.lseek(_, _, _)` -/
theorem fastcopySendfile_wrong4 : Refuted (sendfile_only tW 10) (fun a => sendfile (skip "os.lseek(_, _, _)" tW) 10 a.1 a.2) :=
  bad sendfile_only tW 10, ((.at 3 [0]), (.at 3 [1])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [5]) }, {}, { raise := some (errV "OSError" 0) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.int 5) }, { o := (.int 5) }, { i := 3 }] }
/-- `_copyfileobj_readinto`: the opposite of `_ < _` -/
theorem copyfileobjReadinto_wrong1 : Refuted (readinto_only tW 10) (fun a => readintoCopy (deny "_ < _" tW) 10 a.1 a.2.1 a.2.2) :=
  bad readinto_only tW 10, ((.at 3 [4]), (.at 3 [0]), none), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { b := true }, {}, { o := (.int 0) }, { o := (.int 0) }, { o := (.at 3 [2]) }] }
/-- `_copyfileobj_readinto`: without `_.__exit__()` -/
theorem copyfileobjReadinto_wrong2 : Refuted (readinto_only tW 10) (fun a => readintoCopy (skip "_.__exit__()" tW) 10 a.1 a.2.1 a.2.2) :=
  bad readinto_only tW 10, ((.at 3 [1]), (.at 3 [4]), (some (.at 3 [1]))), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.int 0) }, { o := (.at 3 [3]) }] }
/-- `_copyfileobj_readinto`: 1024 in place of 262144 -/
theorem copyfileobjReadinto_wrong3 : Refuted (readinto_only tW 10) (fun a => readintoCopy (int' 262144 1024 tW) 10 a.1 a.2.1 a.2.2) :=
  bad readinto_only tW 10, ((.at 3 [0]), (.at 3 [5]), none), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { raise := some (errV "OSError" 1) }] }
/-- `_copyfileobj_readinto`: without `_[:_]` -/
theorem copyfileobjReadinto_wrong4 : Refuted (readinto_only tW 10) (fun a => readintoCopy (skip "_[:_]" tW) 10 a.1 a.2.1 a.2.2) :=
  bad readinto_only tW 10, ((.at 3 [3]), (.at 3 [5]), (some (.at 3 [2]))), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { b := true }, { b := true }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.int 0) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }] }
/-- `copyfileobj`: the opposite of every truth -/
theorem copyfileobj_wrong1 : Refuted (copyfileobj_only tW 10) (fun a => copyfileobj (denyAll tW) 10 a.1 a.2.1 a.2.2) :=
  bad copyfileobj_only tW 10, ((.at 3 [1]), (.at 3 [4]), (some (.int 7))), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, {}] }
/-- `copyfileobj`: 1024 in place of 262144 -/
theorem copyfileobj_wrong2 : Refuted (copyfileobj_only tW 10) (fun a => copyfileobj (int' 262144 1024 tW) 10 a.1 a.2.1 a.2.2) :=
  bad copyfileobj_only tW 10, ((.at 3 [3]), (.at 3 [2]), (some (.int 0))), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, {}] }
/-- `copyfileobj`: the arguments of `_(_)` the other way round -/
theorem copyfileobj_wrong3 : Refuted (copyfileobj_only tW 10) (fun a => copyfileobj (turn "_(_)" tW) 10 a.1 a.2.1 a.2.2) :=
  bad copyfileobj_only tW 10, ((.at 3 [1]), (.at 3 [4]), (some (.int 7))), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, {}] }
/-- `_samefile`: no `except OSError` -/
theorem samefile_wrong1 : Refuted (samefile_only tW) (fun a => samefile (lose "OSError" tW) a.1 a.2) :=
  bad samefile_only tW, ((.at 3 [1]), (.at 3 [2])), { tape := [{ b := true }, { b := true }, { raise := some (errV "OSError" 1) }] }
/-- `_samefile`: the opposite of `isinstance(_, os.DirEntry)` -/
theorem samefile_wrong2 : Refuted (samefile_only tW) (fun a => samefile (deny "isinstance(_, os.DirEntry)" tW) a.1 a.2) :=
  bad samefile_only tW, ((.at 3 [3]), (.at 3 [1])), { tape := [{}, { b := true }, { o := (.at 3 [5]) }] }
/-- `_samefile`: the arguments of `os.path.samefile(_, _)` the other way round -/
theorem samefile_wrong3 : Refuted (samefile_only tW) (fun a => samefile (turn "os.path.samefile(_, _)" tW) a.1 a.2) :=
  bad samefile_only tW, ((.at 3 [3]), (.at 3 [1])), { tape := [{}, { b := true }, { o := (.at 3 [5]) }] }
/-- `_samefile`: the opposite of `_ == _` -/
theorem samefile_wrong4 : Refuted (samefile_only tW) (fun a => samefile (deny "_ == _" tW) a.1 a.2) :=
  bad samefile_only tW, ((.at 3 [0]), (.at 3 [0])), { tape := [{}, {}, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { b := true }] }
/-- `_stat`: the opposite of `isinstance(_, os.DirEntry)` -/
theorem stat_wrong1 : Refuted (stat_only tW) (fun a => stat_ (deny "isinstance(_, os.DirEntry)" tW) a) :=
  bad stat_only tW, (.at 3 [0]), { tape := [{ b := true }, { o := (.at 3 [3]) }] }
/-- `_stat`: `os.lstat(_)` in place of `os.stat(_)` -/
theorem stat_wrong2 : Refuted (stat_only tW) (fun a => stat_ (swap "os.stat(_)" "os.lstat(_)" tW) a) :=
  bad stat_only tW, (.at 3 [2]), { tape := [{}, { o := (.at 3 [3]) }] }
/-- `_stat`: without `_.stat()` -/
theorem stat_wrong3 : Refuted (stat_only tW) (fun a => stat_ (skip "_.stat()" tW) a) :=
  bad stat_only tW, (.at 3 [0]), { tape := [{ b := true }, { o := (.at 3 [3]) }] }
/-- `_islink`: the opposite of `isinstance(_, os.DirEntry)` -/
theorem islink_wrong1 : Refuted (islink_only tW) (fun a => islink_ (deny "isinstance(_, os.DirEntry)" tW) a) :=
  bad islink_only tW, (.at 3 [3]), { tape := [{ b := true }, { o := (.at 3 [3]) }] }
/-- `_islink`: `os.path.exists(_)` in place of `os.path.islink(_)` -/
theorem islink_wrong2 : Refuted (islink_only tW) (fun a => islink_ (swap "os.path.islink(_)" "os.path.exists(_)" tW) a) :=
  bad islink_only tW, (.at 3 [2]), { tape := [{}, { o := (.at 3 [5]) }] }
/-- `_islink`: without `_.is_symlink()` -/
theorem islink_wrong3 : Refuted (islink_only tW) (fun a => islink_ (skip "_.is_symlink()" tW) a) :=
  bad islink_only tW, (.at 3 [3]), { tape := [{ b := true }, { o := (.at 3 [3]) }] }
/-- `copyfile`: no `except _GiveupOnFastCopy` -/
theorem copyfile_wrong1 : Refuted (copyfile_only tW) (fun a => copyfile (lose "_GiveupOnFastCopy" tW) a.1 a.2.1 a.2.2) :=
  bad copyfile_only tW, ((.at 3 [2]), (.at 3 [1]), none), { tape := [{ o := (.at 3 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, {}, {}, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, {}, {}, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { b := true }, { raise := some (errV "_GiveupOnFastCopy" 0) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }] }
/-- `copyfile`: does not see that both are the same file -/
theorem copyfile_wrong2 : Refuted (copyfile_only tW) (fun a => copyfile (skip "_samefile(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad copyfile_only tW, ((.at 3 [0]), (.at 3 [1]), (some (.at 1 [0]))), { tape := [{ o := (.at 3 [2]) }, { o := (.at 1 [1]) }, {}, {}] }
/-- `copyfile`: the opposite of `stat.S_ISFIFO(_)` -/
theorem copyfile_wrong3 : Refuted (copyfile_only tW) (fun a => copyfile (deny "stat.S_ISFIFO(_)" tW) a.1 a.2.1 a.2.2) :=
  bad copyfile_only tW, ((.at 3 [3]), (.at 3 [3]), (some (.at 1 [1]))), { tape := [{ o := (.at 3 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { b := true }, {}, { t := [98, 47, 99] }] }
/-- `copyfile`: no `except IsADirectoryError` -/
theorem copyfile_wrong4 : Refuted (copyfile_only tW) (fun a => copyfile (lose "IsADirectoryError" tW) a.1 a.2.1 a.2.2) :=
  bad copyfile_only tW, ((.at 3 [2]), (.at 3 [2]), (some (.at 1 [1]))), { tape := [{ o := (.at 3 [5]) }, { o := (.at 1 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, {}, {}, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, {}, {}, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { raise := some (errV "IsADirectoryError" 0) }, { o := (.at 1 [0]) }, {}, { o := (.at 3 [0]) }] }
/-- `copyfile`: leaves the files open -/
theorem copyfile_wrong5 : Refuted (copyfile_only tW) (fun a => copyfile (skip "_.__exit__()" tW) a.1 a.2.1 a.2.2) :=
  bad copyfile_only tW, ((.at 3 [4]), (.at 3 [3]), none), { tape := [{ o := (.at 3 [0]) }, { o := (.at 1 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, {}, {}, { raise := some (errV "OSError" 0) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `copyfile`: `ab` in place of the text `wb` -/
theorem copyfile_wrong6 : Refuted (copyfile_only tW) (fun a => copyfile (text' "wb" "ab" tW) a.1 a.2.1 a.2.2) :=
  bad copyfile_only tW, ((.at 3 [4]), (.at 3 [3]), none), { tape := [{ o := (.at 3 [0]) }, { o := (.at 1 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, {}, {}, { raise := some (errV "OSError" 0) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `copyfile`: the arguments of `os.symlink(_, _)` the other way round -/
theorem copyfile_wrong7 : Refuted (copyfile_only tW) (fun a => copyfile (turn "os.symlink(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad copyfile_only tW, ((.at 3 [1]), (.at 3 [4]), (some (.at 1 [0]))), { tape := [{ o := (.at 3 [3]) }, { o := (.at 1 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, {}, {}, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, {}, { b := true }, { o := (.at 1 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }] }
/-- `copyfile`: without `copyfileobj(_, _)` -/
theorem copyfile_wrong8 : Refuted (copyfile_only tW) (fun a => copyfile (skip "copyfileobj(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad copyfile_only tW, ((.at 3 [5]), (.at 3 [2]), none), { tape := [{ o := (.at 3 [3]) }, { o := (.at 1 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, {}, {}, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, {}, { b := true }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, {}, { b := true }, {}, {}, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }] }
/-- `copymode`: without `stat.S_IMODE(_)` -/
theorem copymode_wrong1 : Refuted (copymode_only tW) (fun a => copymode (skip "stat.S_IMODE(_)" tW) a.1 a.2.1 a.2.2) :=
  bad copymode_only tW, ((.at 3 [1]), (.at 3 [2]), none), { tape := [{ o := (.at 3 [4]) }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `copymode`: `_stat(_)` in place of `os.lstat(_)` -/
theorem copymode_wrong2 : Refuted (copymode_only tW) (fun a => copymode (swap "os.lstat(_)" "_stat(_)" tW) a.1 a.2.1 a.2.2) :=
  bad copymode_only tW, ((.at 3 [4]), (.at 3 [4]), (some (.at 1 [0]))), { tape := [{ o := (.at 3 [0]) }, { o := (.at 1 [1]) }, { o := (.at 1 [1]) }, { b := true }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }] }
/-- `copymode`: without `os.path.islink(_)` -/
theorem copymode_wrong3 : Refuted (copymode_only tW) (fun a => copymode (skip "os.path.islink(_)" tW) a.1 a.2.1 a.2.2) :=
  bad copymode_only tW, ((.at 3 [2]), (.at 3 [4]), (some (.at 1 [0]))), { tape := [{ o := (.at 3 [0]) }, { o := (.at 1 [1]) }, { o := (.at 1 [1]) }, {}] }
/-- `copymode`: the arguments of `os.chmod(_, _)` the other way round -/
theorem copymode_wrong4 : Refuted (copymode_only tW) (fun a => copymode (turn "os.chmod(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad copymode_only tW, ((.at 3 [1]), (.at 3 [2]), none), { tape := [{ o := (.at 3 [4]) }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }] }
/-- `_copyxattr`: no `except OSError` -/
theorem copyxattr_wrong1 : Refuted (copyxattr_only tW) (fun a => copyxattr (lose "OSError" tW) a.1 a.2.1 a.2.2) :=
  bad copyxattr_only tW, ((.at 3 [0]), (.at 3 [2]), none), { tape := [{ raise := some (errV "OSError" 1) }, { o := (.int 1) }] }
/-- `_copyxattr`: 5 in place of 13 -/
theorem copyxattr_wrong2 : Refuted (copyxattr_only tW) (fun a => copyxattr (int' 13 5 tW) a.1 a.2.1 a.2.2) :=
  bad copyxattr_only tW, ((.at 3 [0]), (.at 3 [3]), (some (.at 1 [0]))), { tape := [{ o := (lstV [(.at 3 [1])]) }, { raise := some (errV "OSError" 0) }, { o := (.int 5) }] }
/-- `_copyxattr`: 5 in place of 61 -/
theorem copyxattr_wrong3 : Refuted (copyxattr_only tW) (fun a => copyxattr (int' 61 5 tW) a.1 a.2.1 a.2.2) :=
  bad copyxattr_only tW, ((.at 3 [5]), (.at 3 [0]), (some (.at 3 [1]))), { tape := [{ raise := some (errV "OSError" 1) }, { o := (.int 61) }] }
/-- `_copyxattr`: the arguments of `os.setxattr(_, _, _, follow_symlinks=_)` the other way round -/
theorem copyxattr_wrong4 : Refuted (copyxattr_only tW) (fun a => copyxattr (turn "os.setxattr(_, _, _, follow_symlinks=_)" tW) a.1 a.2.1 a.2.2) :=
  bad copyxattr_only tW, ((.at 3 [2]), (.at 3 [4]), (some (.at 1 [1]))), { tape := [{ o := (lstV [(.at 3 [4])]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `copystat`: no `except NotImplementedError` -/
theorem copystat_wrong1 : Refuted (copystat_only tW) (fun a => copystat (lose "NotImplementedError" tW) a.1 a.2.1 a.2.2) :=
  bad copystat_only tW, ((.at 3 [0]), (.at 3 [0]), none), { tape := [{ o := (.at 3 [1]) }, { b := true }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { raise := some (errV "NotImplementedError" 1) }, { b := true }, { raise := some (errV "KeyboardInterrupt" 2) }] }
/-- `copystat`: the opposite of `_ in os.supports_follow_symlinks` -/
theorem copystat_wrong2 : Refuted (copystat_only tW) (fun a => copystat (deny "_ in os.supports_follow_symlinks" tW) a.1 a.2.1 a.2.2) :=
  bad copystat_only tW, ((.at 3 [5]), (.at 3 [1]), (some (.at 3 [4]))), { tape := [{ o := (.at 3 [4]) }, { b := true }, {}, {}, { o := (.at 3 [0]) }, {}] }
/-- `copystat`: without `_copyxattr(_, _, follow_symlinks=_)` -/
theorem copystat_wrong3 : Refuted (copystat_only tW) (fun a => copystat (skip "_copyxattr(_, _, follow_symlinks=_)" tW) a.1 a.2.1 a.2.2) :=
  bad copystat_only tW, ((.at 3 [3]), (.at 3 [1]), (some (.at 1 [1]))), { tape := [{ o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, {}] }
/-- `copystat`: 1 in place of 95 -/
theorem copystat_wrong4 : Refuted (copystat_only tW) (fun a => copystat (int' 95 1 tW) a.1 a.2.1 a.2.2) :=
  bad copystat_only tW, ((.at 3 [3]), (.at 3 [4]), none), { tape := [{ o := (.at 3 [1]) }, {}, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [3]) }, { b := true }, { o := (.at 3 [3]) }, { raise := some (errV "OSError" 1) }, { o := (.int 95) }] }
/-- `copystat`: the time of the last change for both times -/
theorem copystat_wrong5 : Refuted (copystat_only tW) (fun a => copystat (swap "st_atime_ns" "st_mtime_ns" tW) a.1 a.2.1 a.2.2) :=
  bad copystat_only tW, ((.at 3 [5]), (.at 3 [2]), (some (.at 1 [1]))), { tape := [{ o := (.at 3 [2]) }, { b := true }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { raise := some (errV "OSError" 1) }] }
/-- `copy`: without `copymode(_, _, follow_symlinks=_)` -/
theorem copy_wrong1 : Refuted (copy_only tW) (fun a => copy (skip "copymode(_, _, follow_symlinks=_)" tW) a.1 a.2.1 a.2.2) :=
  bad copy_only tW, ((.at 3 [4]), (.at 3 [1]), (some (.at 1 [0]))), { tape := [{ o := (.at 1 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }] }
/-- `copy`: `copystat(_, _, follow_symlinks=_)` in place of `copymode(_, _, follow_symlinks=_)` -/
theorem copy_wrong2 : Refuted (copy_only tW) (fun a => copy (swap "copymode(_, _, follow_symlinks=_)" "copystat(_, _, follow_symlinks=_)" tW) a.1 a.2.1 a.2.2) :=
  bad copy_only tW, ((.at 3 [4]), (.at 3 [1]), (some (.at 1 [0]))), { tape := [{ o := (.at 1 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }] }
/-- `copy`: the arguments of `os.path.join(_, _)` the other way round -/
theorem copy_wrong3 : Refuted (copy_only tW) (fun a => copy (turn "os.path.join(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad copy_only tW, ((.at 3 [0]), (.at 3 [5]), (some (.at 3 [0]))), { tape := [{ o := (.at 1 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }] }
/-- `copy2`: `copymode(_, _, follow_symlinks=_)` in place of `copystat(_, _, follow_symlinks=_)` -/
theorem copy2_wrong1 : Refuted (copy2_only tW) (fun a => copy2 (swap "copystat(_, _, follow_symlinks=_)" "copymode(_, _, follow_symlinks=_)" tW) a.1 a.2.1 a.2.2) :=
  bad copy2_only tW, ((.at 3 [3]), (.at 3 [5]), none), { tape := [{ o := (.at 1 [0]) }, {}, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `copy2`: no `except OSError` -/
theorem copy2_wrong2 : Refuted (copy2_only tW) (fun a => copy2 (lose "OSError" tW) a.1 a.2.1 a.2.2) :=
  bad copy2_only tW, ((.at 3 [2]), (.at 3 [2]), (some (.at 1 [1]))), { tape := [{ o := (.at 1 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { raise := some (errV "OSError" 1) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { b := true }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { b := true }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }] }
/-- `copy2`: without `copyfile(_, _, follow_symlinks=_)` -/
theorem copy2_wrong3 : Refuted (copy2_only tW) (fun a => copy2 (skip "copyfile(_, _, follow_symlinks=_)" tW) a.1 a.2.1 a.2.2) :=
  bad copy2_only tW, ((.at 3 [3]), (.at 3 [5]), none), { tape := [{ o := (.at 1 [0]) }, {}, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `copy2`: without `_ |= _` -/
theorem copy2_wrong4 : Refuted (copy2_only tW) (fun a => copy2 (skip "_ |= _" tW) a.1 a.2.1 a.2.2) :=
  bad copy2_only tW, ((.at 3 [0]), (.at 3 [0]), (some (.at 1 [0]))), { tape := [{ o := (.at 1 [0]) }, { b := true }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }] }
/-- `_ignore_patterns`: the arguments of `fnmatch.filter(_, _)` the other way round -/
theorem ignored_wrong1 : Refuted (ignored_only tW) (fun a => ignored (turn "fnmatch.filter(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad ignored_only tW, ([(.at 3 [5])], (.at 3 [1]), (.at 3 [1])), { tape := [{ o := (lstV []) }, { o := (.at 3 [0]) }] }
/-- `_ignore_patterns`: without `set(_)` -/
theorem ignored_wrong2 : Refuted (ignored_only tW) (fun a => ignored (skip "set(_)" tW) a.1 a.2.1 a.2.2) :=
  bad ignored_only tW, ([], (.at 3 [4]), (.at 3 [1])), { tape := [{ o := (.at 3 [0]) }] }
/-- `_ignore_patterns`: finds no names -/
theorem ignored_wrong3 : Refuted (ignored_only tW) (fun a => ignored (skip "fnmatch.filter(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad ignored_only tW, ([(.at 3 [5])], (.at 3 [1]), (.at 3 [1])), { tape := [{ o := (lstV []) }, { o := (.at 3 [0]) }] }
/-- `ignore_patterns`: `_ignore_names` in place of `_ignore_patterns` -/
theorem ignorePatterns_wrong1 : Refuted (patterns_only tW) (fun a => ignorePatterns (swap "_ignore_patterns" "_ignore_names" tW) a) :=
  bad patterns_only tW, [], { tape := [] }
/-- `ignore_patterns`: the patterns as a list -/
theorem ignorePatterns_wrong2 : Refuted (patterns_only tW) (fun a => ignorePatterns (skip "set(_)" { tW with tup := lstV }) a) :=
  bad patterns_only tW, [], { tape := [] }
/-- `ignore_patterns`: forgets the patterns -/
theorem ignorePatterns_wrong3 : Refuted (patterns_only tW) (fun a => ignorePatterns ({ tW with clo := fun n _ => .pr (.at 8 (PyLean.CoreLibs.Cli.cs n)) (.list []) }) a) :=
  bad patterns_only tW, [], { tape := [] }
end PyLean.TextLibs.Sh
