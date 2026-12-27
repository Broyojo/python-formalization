import PyLean.TextLibs.Sh.Mutant
import PyLean.TextLibs.Sh.TreeSpec

/-! Wrong functions: none of them fulfils the statement of TreeSpec.lean. -/

namespace PyLean.TextLibs.Sh
/-- `_copytree`: no `except Error` -/
theorem copytree__wrong1 : Refuted (copytree__only tW) (fun a => copytree_ (lose "Error" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad copytree__only tW, ([(.at 3 [3]), (.at 3 [4]), (.at 3 [3])], (.at 3 [4]), (.at 3 [3]), ⟨(.at 1 [1]), (.at 0 []), (.at 4 [99, 111, 112, 121, 50]), (.at 3 [5]), (.at 1 [0])⟩), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 1 [1]) }, {}, { raise := some (errV "Error" 2) }, { raise := some (errV "OSError" 1) }] }
/-- `_copytree`: no `except OSError` -/
theorem copytree__wrong2 : Refuted (copytree__only tW) (fun a => copytree_ (lose "OSError" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad copytree__only tW, ([], (.at 3 [5]), (.at 3 [1]), ⟨(.at 1 [0]), (.at 3 [3]), (.at 4 [99, 111, 112, 121]), (.at 1 [0]), (.at 1 [1])⟩), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { raise := some (errV "OSError" 2) }, { o := (.int 5) }] }
/-- `_copytree`: without `copystat(_, _)` -/
theorem copytree__wrong3 : Refuted (copytree__only tW) (fun a => copytree_ (skip "copystat(_, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad copytree__only tW, ([], (.at 3 [1]), (.at 3 [1]), ⟨(.at 1 [1]), (.at 0 []), (.at 3 [0]), (.at 1 [0]), (.at 1 [1])⟩), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [2]) }] }
/-- `_copytree`: without `os.path.exists(_)` -/
theorem copytree__wrong4 : Refuted (copytree__only tW) (fun a => copytree_ (skip "os.path.exists(_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad copytree__only tW, ([(.at 3 [0])], (.at 3 [1]), (.at 3 [5]), ⟨(.at 3 [4]), (.at 0 []), (.at 4 [99, 111, 112, 121, 50]), (.at 1 [1]), (.at 1 [1])⟩), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 1 [1]) }, {}, { o := (.at 3 [5]) }, {}, { o := (.at 1 [0]) }, { o := (.at 3 [5]) }] }
/-- `_copytree`: the opposite of `_ in _` -/
theorem copytree__wrong5 : Refuted (copytree__only tW) (fun a => copytree_ (deny "_ in _" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad copytree__only tW, ([(.at 3 [5])], (.at 3 [3]), (.at 3 [4]), ⟨(.at 3 [1]), (.at 3 [4]), (.at 3 [3]), (.at 1 [1]), (.at 1 [0])⟩), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { b := true }, { o := (.at 3 [1]) }] }
/-- `_copytree`: `copy3` in place of `copy2` -/
theorem copytree__wrong6 : Refuted (copytree__only tW) (fun a => copytree_ (swap "copy2" "copy3" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad copytree__only tW, ([(.at 3 [5])], (.at 3 [5]), (.at 3 [3]), ⟨(.at 3 [1]), (.at 0 []), (.at 4 [99, 111, 112, 121, 50]), (.at 1 [0]), (.at 1 [1])⟩), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 1 [0]) }, { o := (.at 1 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }] }
/-- `_copytree`: the arguments of `os.symlink(_, _)` the other way round -/
theorem copytree__wrong7 : Refuted (copytree__only tW) (fun a => copytree_ (turn "os.symlink(_, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad copytree__only tW, ([(.at 3 [2])], (.at 3 [3]), (.at 3 [3]), ⟨(.at 1 [1]), (.at 0 []), (.at 4 [99, 111, 112, 121]), (.at 3 [2]), (.at 1 [0])⟩), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 1 [1]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }] }
/-- `copytree`: leaves the directory open -/
theorem copytree_wrong1 : Refuted (copytree_only tW) (fun a => copytree (skip "_.__exit__()" tW) a.1 a.2.1 a.2.2) :=
  bad copytree_only tW, ((.at 3 [3]), (.at 3 [1]), ⟨(.at 1 [1]), .at 0 [], tW.glob "copy2", tW.bool false, tW.bool false⟩), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }] }
/-- `copytree`: without `list(_)` -/
theorem copytree_wrong2 : Refuted (copytree_only tW) (fun a => copytree (skip "list(_)" tW) a.1 a.2.1 a.2.2) :=
  bad copytree_only tW, ((.at 3 [3]), (.at 3 [1]), ⟨(.at 1 [1]), .at 0 [], tW.glob "copy2", tW.bool false, tW.bool false⟩), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }] }
/-- `copytree`: without `sys.audit(_, _, _)` -/
theorem copytree_wrong3 : Refuted (copytree_only tW) (fun a => copytree (skip "sys.audit(_, _, _)" tW) a.1 a.2.1 a.2.2) :=
  bad copytree_only tW, ((.at 3 [5]), (.at 3 [4]), ⟨(.at 1 [0]), .at 0 [], tW.glob "copy2", tW.bool false, tW.bool false⟩), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `_rmtree_islink0`: the opposite of every truth -/
theorem islinkNt_wrong1 : Refuted (islinkNt_only tW) (fun a => islinkNt (denyAll tW) a) :=
  bad islinkNt_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { b := true }] }
/-- `_rmtree_islink0`: without `_ & _` -/
theorem islinkNt_wrong2 : Refuted (islinkNt_only tW) (fun a => islinkNt (skip "_ & _" tW) a) :=
  bad islinkNt_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, {}] }
/-- `_rmtree_islink0`: the opposite of `_ == _` -/
theorem islinkNt_wrong3 : Refuted (islinkNt_only tW) (fun a => islinkNt (deny "_ == _" tW) a) :=
  bad islinkNt_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { b := true }] }
/-- `_rmtree_islink`: `stat.S_ISDIR(_)` in place of `stat.S_ISLNK(_)` -/
theorem islinkSt_wrong1 : Refuted (islinkSt_only tW) (fun a => islinkSt (swap "stat.S_ISLNK(_)" "stat.S_ISDIR(_)" tW) a) :=
  bad islinkSt_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `_rmtree_islink`: `st_ino` in place of `st_mode` -/
theorem islinkSt_wrong2 : Refuted (islinkSt_only tW) (fun a => islinkSt (swap "st_mode" "st_ino" tW) a) :=
  bad islinkSt_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `_rmtree_islink`: without `stat.S_ISLNK(_)` -/
theorem islinkSt_wrong3 : Refuted (islinkSt_only tW) (fun a => islinkSt (skip "stat.S_ISLNK(_)" tW) a) :=
  bad islinkSt_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [5]) }] }
/-- `onerror`: the opposite of `isinstance(_, FileNotFoundError)` -/
theorem onerror_wrong1 : Refuted (walkError_only tW) (fun a => walkError (deny "isinstance(_, FileNotFoundError)" tW) a.1 a.2) :=
  bad walkError_only tW, ((.at 3 [0]), (.at 3 [4])), { tape := [{ b := true }] }
/-- `onerror`: without `_(_, _, _)` -/
theorem onerror_wrong2 : Refuted (walkError_only tW) (fun a => walkError (skip "_(_, _, _)" tW) a.1 a.2) :=
  bad walkError_only tW, ((.at 3 [0]), (.at 3 [5])), { tape := [{}, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }] }
/-- `onerror`: `os.walk` in place of `os.scandir` -/
theorem onerror_wrong3 : Refuted (walkError_only tW) (fun a => walkError (swap "os.scandir" "os.walk" tW) a.1 a.2) :=
  bad walkError_only tW, ((.at 3 [0]), (.at 3 [5])), { tape := [{}, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }] }
/-- `_rmtree_unsafe`: no `except FileNotFoundError` -/
theorem rmtreeUnsafe_wrong1 : Refuted (unsafe_only tW 10) (fun a => rmtreeUnsafe (lose "FileNotFoundError" tW) 10 a.1 a.2.1 a.2.2) :=
  bad unsafe_only tW 10, ((.at 3 [1]), (.at 0 []), (.at 3 [2])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 1 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (tupV [(.at 3 [3]), (lstV [(.at 3 [1]), (.at 3 [4])]), (lstV [(.at 3 [3]), (.at 3 [4])])]), stop := false }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { raise := some (errV "FileNotFoundError" 2) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (tupV [(.at 3 [0]), (lstV [(.at 3 [0])]), (lstV [])]), stop := false }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { raise := some (errV "ValueError" 1) }] }
/-- `_rmtree_unsafe`: follows a link -/
theorem rmtreeUnsafe_wrong2 : Refuted (unsafe_only tW 10) (fun a => rmtreeUnsafe (skip "_rmtree_islink(_)" tW) 10 a.1 a.2.1 a.2.2) :=
  bad unsafe_only tW 10, ((.at 3 [3]), (.at 0 []), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 1 [1]) }, { o := (.at 3 [1]) }] }
/-- `_rmtree_unsafe`: without `os.rmdir(_)` -/
theorem rmtreeUnsafe_wrong3 : Refuted (unsafe_only tW 10) (fun a => rmtreeUnsafe (skip "os.rmdir(_)" tW) 10 a.1 a.2.1 a.2.2) :=
  bad unsafe_only tW 10, ((.at 3 [5]), (.at 0 []), (.at 3 [1])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 1 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, {}, { o := (.at 3 [1]) }] }
/-- `_rmtree_unsafe`: no `except OSError` -/
theorem rmtreeUnsafe_wrong4 : Refuted (unsafe_only tW 10) (fun a => rmtreeUnsafe (lose "OSError" tW) 10 a.1 a.2.1 a.2.2) :=
  bad unsafe_only tW 10, ((.at 3 [3]), (.at 0 []), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 1 [1]) }, { o := (.at 3 [1]) }] }
/-- `_rmtree_unsafe`: `os.rmdir(_)` in place of `os.unlink(_)` -/
theorem rmtreeUnsafe_wrong5 : Refuted (unsafe_only tW 10) (fun a => rmtreeUnsafe (swap "os.unlink(_)" "os.rmdir(_)" tW) 10 a.1 a.2.1 a.2.2) :=
  bad unsafe_only tW 10, ((.at 3 [4]), (.at 0 []), (.at 3 [3])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (tupV [(.at 3 [2]), (lstV []), (lstV [(.at 3 [1])])]), stop := false }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, {}, { o := (.at 3 [5]) }] }
/-- `_rmtree_unsafe`: None is an object as any other -/
theorem rmtreeUnsafe_wrong6 : Refuted (unsafe_only tW 10) (fun a => rmtreeUnsafe (noNone tW) 10 a.1 a.2.1 a.2.2) :=
  bad unsafe_only tW 10, ((.at 3 [3]), (.at 0 []), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 1 [1]) }, { o := (.at 3 [1]) }] }
/-- `_rmtree_safe_fd`: no `except FileNotFoundError` -/
theorem rmtreeSafeFd_wrong1 : Refuted (safe_only tW 20) (fun a => rmtreeSafe (lose "FileNotFoundError" tW) 20 a.1 a.2.1 a.2.2) :=
  bad safe_only tW 20, ((.at 3 [2]), (.at 3 [0]), (.at 3 [2])), { tape := [{ b := true }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 1 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (lstV [(.at 3 [0]), (.at 3 [3])]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 1 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 1 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { raise := some (errV "FileNotFoundError" 0) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { raise := some (errV "ValueError" 0) }, { o := (.at 3 [4]) }] }
/-- `_rmtree_safe_fd`: without `os.path.samestat(_, _)` -/
theorem rmtreeSafeFd_wrong2 : Refuted (safe_only tW 20) (fun a => rmtreeSafe (skip "os.path.samestat(_, _)" tW) 20 a.1 a.2.1 a.2.2) :=
  bad safe_only tW 20, ((.at 3 [2]), (.at 0 []), (.at 3 [2])), { tape := [{}, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `_rmtree_safe_fd`: leaves descriptors open -/
theorem rmtreeSafeFd_wrong3 : Refuted (safe_only tW 20) (fun a => rmtreeSafe (skip "os.close(_)" tW) 20 a.1 a.2.1 a.2.2) :=
  bad safe_only tW 20, ((.at 3 [3]), (.at 0 []), (.at 3 [4])), { tape := [{}, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { raise := some (errV "ValueError" 1) }, { o := (.at 3 [5]) }] }
/-- `_rmtree_safe_fd`: takes no entry for a directory -/
theorem rmtreeSafeFd_wrong4 : Refuted (safe_only tW 20) (fun a => rmtreeSafe (skip "_.is_dir(follow_symlinks=_)" tW) 20 a.1 a.2.1 a.2.2) :=
  bad safe_only tW 20, ((.at 3 [1]), (.at 0 []), (.at 3 [3])), { tape := [{}, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 1 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (lstV [(.at 3 [4])]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 1 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }] }
/-- `_rmtree_safe_fd`: without `os.rmdir(_, dir_fd=_)` -/
theorem rmtreeSafeFd_wrong5 : Refuted (safe_only tW 20) (fun a => rmtreeSafe (skip "os.rmdir(_, dir_fd=_)" tW) 20 a.1 a.2.1 a.2.2) :=
  bad safe_only tW 20, ((.at 3 [4]), (.at 0 []), (.at 3 [3])), { tape := [{}, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 1 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (lstV []) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }] }
/-- `_rmtree_safe_fd`: without `filename` -/
theorem rmtreeSafeFd_wrong6 : Refuted (safe_only tW 20) (fun a => rmtreeSafe (skip "filename" tW) 20 a.1 a.2.1 a.2.2) :=
  bad safe_only tW 20, ((.at 3 [5]), (.at 0 []), (.at 3 [2])), { tape := [{}, { raise := some (errV "OSError" 1) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }] }
/-- `step`: no `except OSError` -/
theorem step_wrong2 : Refuted (step_only tW) (fun a => step (lose "OSError" tW) a) :=
  bad step_only tW, (.at 3 [3]), ({ tape := [] }, [{ func := .lstat, fd := (.at 0 []), path := (.at 3 [4]), entry := none }], "")
/-- `step`: without `os.path.samestat(_, _)` -/
theorem step_wrong3 : Refuted (step_only tW) (fun a => step (skip "os.path.samestat(_, _)" tW) a) :=
  bad step_only tW, (.at 3 [3]), ({ tape := [] }, [{ func := .lstat, fd := (.at 0 []), path := (.at 3 [4]), entry := none }], "")
/-- `step`: without `os.unlink(_, dir_fd=_)` -/
theorem step_wrong4 : Refuted (step_only tW) (fun a => step (skip "os.unlink(_, dir_fd=_)" tW) a) :=
  bad step_only tW, (.at 3 [5]), ({ tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 1 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (lstV [(.at 3 [2])]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }] }, [{ func := .lstat, fd := (.at 0 []), path := (.at 3 [0]), entry := none }], "")
/-- `onexc: raise`: says that there is no exception -/
theorem onexcRaise_wrong1 : Refuted (raise_only tW) (fun (_ : Unit) => onexcRaise (skip "sys.exception()" tW)) :=
  bad raise_only tW, (), { tape := [{ o := (.at 0 []) }] }
/-- `onexc: raise`: `TypeError` in place of `RuntimeError` -/
theorem onexcRaise_wrong2 : Refuted (raise_only tW) (fun (_ : Unit) => onexcRaise (swap "RuntimeError" "TypeError" tW)) :=
  bad raise_only tW, (), { tape := [{ o := (.at 0 []) }] }
/-- `onexc: raise`: None is an object as any other -/
theorem onexcRaise_wrong3 : Refuted (raise_only tW) (fun (_ : Unit) => onexcRaise (noNone tW)) :=
  bad raise_only tW, (), { tape := [{ o := (.at 0 []) }] }
/-- `onexc: onerror`: without `_(_, _, _)` -/
theorem onexcOld_wrong1 : Refuted (old_only tW) (fun a => onexcOld (skip "_(_, _, _)" tW) a.1 a.2) :=
  bad old_only tW, ((.at 3 [1]), [(.at 0 []), (.at 0 []), (.at 0 [])]), { tape := [{ o := (.at 3 [3]) }] }
/-- `onexc: onerror`: `__context__` in place of `__traceback__` -/
theorem onexcOld_wrong2 : Refuted (old_only tW) (fun a => onexcOld (swap "__traceback__" "__context__" tW) a.1 a.2) :=
  bad old_only tW, ((.at 3 [4]), [(.at 0 []), (.at 0 []), (.at 3 [1])]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }] }
/-- `onexc: onerror`: None is an object as any other -/
theorem onexcOld_wrong3 : Refuted (old_only tW) (fun a => onexcOld (noNone tW) a.1 a.2) :=
  bad old_only tW, ((.at 3 [1]), [(.at 0 []), (.at 0 []), (.at 0 [])]), { tape := [{ o := (.at 3 [3]) }] }
/-- `onexc: onerror`: `TypeError` in place of `ValueError` -/
theorem onexcOld_wrong4 : Refuted (old_only tW) (fun a => onexcOld (swap "ValueError" "TypeError" tW) a.1 a.2) :=
  bad old_only tW, ((.at 3 [1]), []), { tape := [] }
/-- `onexc: onexc`: without `_(_, _, _)` -/
theorem onexcNew_wrong1 : Refuted (new_only tW) (fun a => onexcNew (skip "_(_, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad new_only tW, ((.at 3 [2]), (.at 3 [5]), (.at 3 [1]), (.at 3 [4]), []), { tape := [{ o := (.at 3 [1]) }] }
/-- `onexc: onexc`: the arguments of `_(_, _, _)` the other way round -/
theorem onexcNew_wrong2 : Refuted (new_only tW) (fun a => onexcNew (turn "_(_, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad new_only tW, ((.at 3 [2]), (.at 3 [5]), (.at 3 [1]), (.at 3 [4]), []), { tape := [{ o := (.at 3 [1]) }] }
/-- `onexc: onexc`: leaves out the exception -/
theorem onexcNew_wrong3 : Refuted (new_only tW) (fun a => onexcNew ({ tW with call := fun n a => tW.call n (a.take 3) }) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad new_only tW, ((.at 3 [2]), (.at 3 [5]), (.at 3 [1]), (.at 3 [4]), []), { tape := [{ o := (.at 3 [1]) }] }
/-- `rmtree`: the opposite of every truth -/
theorem rmtree_wrong1 : Refuted (rmtree_only tW) (fun a => rmtree (denyAll tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad rmtree_only tW, ((.at 3 [3]), (.at 1 [0]), (.at 0 []), (.at 0 []), (.at 0 []), (.at 3 [2])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [0]) }] }
/-- `rmtree`: None is an object as any other -/
theorem rmtree_wrong2 : Refuted (rmtree_only tW) (fun a => rmtree (noNone tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad rmtree_only tW, ((.at 3 [3]), (.at 1 [0]), (.at 0 []), (.at 0 []), (.at 0 []), (.at 3 [2])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [0]) }] }
/-- `rmtree`: `onexc: raise` in place of `onexc: pass` -/
theorem rmtree_wrong3 : Refuted (rmtree_only tW) (fun a => rmtree (swap "onexc: pass" "onexc: raise" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad rmtree_only tW, ((.at 3 [4]), (.at 1 [1]), (.at 0 []), (.at 0 []), (.at 0 []), (.at 1 [0])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }] }
/-- `rmtree`: `onexc: onerror` in place of `onexc: onexc` -/
theorem rmtree_wrong4 : Refuted (rmtree_only tW) (fun a => rmtree (swap "onexc: onexc" "onexc: onerror" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad rmtree_only tW, ((.at 3 [3]), (.at 1 [0]), (.at 0 []), (.at 3 [2]), (.at 0 []), (.at 1 [0])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }] }
/-- `rmtree`: without `_rmtree_impl(_, _, _)` -/
theorem rmtree_wrong5 : Refuted (rmtree_only tW) (fun a => rmtree (skip "_rmtree_impl(_, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad rmtree_only tW, ((.at 3 [3]), (.at 1 [0]), (.at 0 []), (.at 0 []), (.at 0 []), (.at 3 [2])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [0]) }] }
/-- `_basename`: keeps the separator at the end -/
theorem basename_wrong1 : Refuted (basename_only tW) (fun a => basename (skip1 "_.rstrip(_)" tW) a) :=
  bad basename_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 0 []) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `_basename`: the opposite of every truth -/
theorem basename_wrong2 : Refuted (basename_only tW) (fun a => basename (denyAll tW) a) :=
  bad basename_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 0 []) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `_basename`: `_.strip(_)` in place of `_.rstrip(_)` -/
theorem basename_wrong3 : Refuted (basename_only tW) (fun a => basename (swap "_.rstrip(_)" "_.strip(_)" tW) a) :=
  bad basename_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 0 []) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `move`: `except OSError` takes every exception -/
theorem move_wrong1 : Refuted (move_only tW) (fun a => move (grab "OSError" tW) a.1 a.2.1 a.2.2) :=
  bad move_only tW, ((.at 3 [4]), (.at 3 [1]), (some (.at 3 [1]))), { tape := [{ o := (.at 3 [3]) }, { o := (.at 1 [0]) }, { raise := some (errV "ValueError" 1) }] }
/-- `move`: no `except OSError` -/
theorem move_wrong2 : Refuted (move_only tW) (fun a => move (lose "OSError" tW) a.1 a.2.1 a.2.2) :=
  bad move_only tW, ((.at 3 [0]), (.at 3 [1]), none), { tape := [{ o := (.at 3 [3]) }, { o := (.at 1 [0]) }, { raise := some (errV "OSError" 1) }, { o := (.at 1 [0]) }, { o := (.at 1 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }] }
/-- `move`: without `_samefile(_, _)` -/
theorem move_wrong3 : Refuted (move_only tW) (fun a => move (skip "_samefile(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad move_only tW, ((.at 3 [2]), (.at 3 [5]), (some (.at 3 [5]))), { tape := [{ o := (.at 3 [1]) }, { o := (.at 1 [1]) }, { o := (.at 1 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [3]) }] }
/-- `move`: moves a directory into itself -/
theorem move_wrong4 : Refuted (move_only tW) (fun a => move (skip "_destinsrc(_, _)" tW) a.1 a.2.1 a.2.2) :=
  bad move_only tW, ((.at 3 [5]), (.at 3 [0]), none), { tape := [{ o := (.at 3 [4]) }, { o := (.at 1 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 1 [0]) }, { raise := some (errV "OSError" 0) }, { o := (.at 1 [0]) }, { o := (.at 1 [1]) }, { raise := some (errV "OSError" 1) }] }
/-- `move`: leaves the source -/
theorem move_wrong5 : Refuted (move_only tW) (fun a => move (skip "os.unlink(_)" tW) a.1 a.2.1 a.2.2) :=
  bad move_only tW, ((.at 3 [0]), (.at 3 [1]), none), { tape := [{ o := (.at 3 [3]) }, { o := (.at 1 [0]) }, { raise := some (errV "OSError" 1) }, { o := (.at 1 [0]) }, { o := (.at 1 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }] }
/-- `move`: without `os.path.exists(_)` -/
theorem move_wrong6 : Refuted (move_only tW) (fun a => move (skip "os.path.exists(_)" tW) a.1 a.2.1 a.2.2) :=
  bad move_only tW, ((.at 3 [4]), (.at 3 [1]), none), { tape := [{ o := (.at 3 [3]) }, { o := (.at 1 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 1 [1]) }, {}] }
/-- `move`: without `os.path.islink(_)` -/
theorem move_wrong7 : Refuted (move_only tW) (fun a => move (skip "os.path.islink(_)" tW) a.1 a.2.1 a.2.2) :=
  bad move_only tW, ((.at 3 [2]), (.at 3 [5]), (some (.at 3 [5]))), { tape := [{ o := (.at 3 [1]) }, { o := (.at 1 [1]) }, { o := (.at 1 [1]) }, { o := (.at 1 [0]) }, { o := (.at 3 [3]) }] }
/-- `move`: `os.unlink(_)` in place of `rmtree(_)` -/
theorem move_wrong8 : Refuted (move_only tW) (fun a => move (swap "rmtree(_)" "os.unlink(_)" tW) a.1 a.2.1 a.2.2) :=
  bad move_only tW, ((.at 3 [3]), (.at 3 [4]), none), { tape := [{ o := (.at 3 [4]) }, { o := (.at 1 [0]) }, { raise := some (errV "OSError" 1) }, { o := (.at 1 [0]) }, { o := (.at 1 [1]) }, { o := (.at 1 [0]) }, { o := (.at 1 [0]) }, { o := (.at 1 [1]) }, { o := (.at 3 [4]) }, { raise := some (errV "ValueError" 1) }] }
/-- `_destinsrc`: the arguments of `_.startswith(_)` the other way round -/
theorem destinsrc_wrong1 : Refuted (destinsrc_only tW) (fun a => destinsrc (turn "_.startswith(_)" tW) a.1 a.2) :=
  bad destinsrc_only tW, ((.at 3 [0]), (.at 3 [0])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { b := true }, { o := (.at 3 [2]) }] }
/-- `_destinsrc`: adds no separator -/
theorem destinsrc_wrong2 : Refuted (destinsrc_only tW) (fun a => destinsrc (skip1 "_ += _" tW) a.1 a.2) :=
  bad destinsrc_only tW, ((.at 3 [0]), (.at 3 [5])), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, {}, { o := (.at 3 [1]) }, { raise := some (errV "OSError" 1) }] }
/-- `_destinsrc`: takes the paths as they are -/
theorem destinsrc_wrong3 : Refuted (destinsrc_only tW) (fun a => destinsrc (skip1 "os.path.realpath(_)" tW) a.1 a.2) :=
  bad destinsrc_only tW, ((.at 3 [0]), (.at 3 [5])), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `_is_immutable`: the opposite of `hasattr(_, 'st_flags')` -/
theorem isImmutable_wrong1 : Refuted (immutable_only tW) (fun a => isImmutable (deny "hasattr(_, 'st_flags')" tW) a) :=
  bad immutable_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, {}] }
/-- `_is_immutable`: the opposite of `_ == _` -/
theorem isImmutable_wrong2 : Refuted (immutable_only tW) (fun a => isImmutable (deny "_ == _" tW) a) :=
  bad immutable_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { b := true }, { o := (.at 3 [4]) }, { b := true }] }
/-- `_is_immutable`: `stat.UF_IMMUTABLE` in place of `stat.SF_IMMUTABLE` -/
theorem isImmutable_wrong3 : Refuted (immutable_only tW) (fun a => isImmutable (swap "stat.SF_IMMUTABLE" "stat.UF_IMMUTABLE" tW) a) :=
  bad immutable_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, {}] }
end PyLean.TextLibs.Sh
