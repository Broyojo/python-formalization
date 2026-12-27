import PyLean.TextLibs.Sh.Mutant
import PyLean.TextLibs.Tf.NameSpec

/-! Wrong functions: none of them fulfils the statement of NameSpec.lean. -/

namespace PyLean.TextLibs.Tf
open PyLean.TextLibs.Sh
/-- `_exists`: no `except OSError` -/
theorem exists_wrong1 : Refuted (exists_only tW) (fun a => exists_ (lose "OSError" tW) a) :=
  bad exists_only tW, (.at 3 [3]), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `_exists`: `except OSError` takes every exception -/
theorem exists_wrong2 : Refuted (exists_only tW) (fun a => exists_ (grab "OSError" tW) a) :=
  bad exists_only tW, (.at 3 [3]), { tape := [{ raise := some (errV "ValueError" 2) }] }
/-- `_exists`: always True -/
theorem exists_wrong3 : Refuted (exists_only tW) (fun a => exists_ (skip "_os.lstat(_)" tW) a) :=
  bad exists_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [2]) }] }
/-- `_exists`: `_os.stat(_)` in place of `_os.lstat(_)` -/
theorem exists_wrong4 : Refuted (exists_only tW) (fun a => exists_ (swap "_os.lstat(_)" "_os.stat(_)" tW) a) :=
  bad exists_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [2]) }] }
/-- `_infer_return_type`: None is an object as any other -/
theorem inferReturnType_wrong1 : Refuted (infer_only tW) (fun a => infer (noNone tW) a) :=
  bad infer_only tW, [], { tape := [{ o := (.at 0 []) }] }
/-- `_infer_return_type`: the opposite of `isinstance(_, bytes)` -/
theorem inferReturnType_wrong2 : Refuted (infer_only tW) (fun a => infer (deny "isinstance(_, bytes)" tW) a) :=
  bad infer_only tW, [(.at 3 [2])], { tape := [{}, { b := true }] }
/-- `_infer_return_type`: the opposite of `isinstance(_, _os.PathLike)` -/
theorem inferReturnType_wrong3 : Refuted (infer_only tW) (fun a => infer (deny "isinstance(_, _os.PathLike)" tW) a) :=
  bad infer_only tW, [(.at 3 [2])], { tape := [{}, { b := true }] }
/-- `_infer_return_type`: without `_os.fspath(_)` -/
theorem inferReturnType_wrong4 : Refuted (infer_only tW) (fun a => infer (skip "_os.fspath(_)" tW) a) :=
  bad infer_only tW, [(.at 3 [5])], { tape := [{ b := true }, { o := (.at 3 [5]) }, { b := true }] }
/-- `_infer_return_type`: the opposite of `isinstance(_, str)` -/
theorem inferReturnType_wrong5 : Refuted (infer_only tW) (fun a => infer (deny "isinstance(_, str)" tW) a) :=
  bad infer_only tW, [], { tape := [{ o := (.at 3 [4]) }, { o := (.at 0 []) }, { b := true }] }
/-- `_infer_return_type`: `bytes` in place of `str` -/
theorem inferReturnType_wrong6 : Refuted (infer_only tW) (fun a => infer (swap "str" "bytes" tW) a) :=
  bad infer_only tW, [], { tape := [{ o := (.at 0 []) }] }
/-- `_sanitize_params`: None is an object as any other -/
theorem sanitizeParams_wrong1 : Refuted (sanitize_only tW) (fun a => sanitize (noNone tW) a.1 a.2.1 a.2.2) :=
  bad sanitize_only tW, ((.at 3 [1]), (.at 3 [3]), (.at 0 [])), { tape := [{ o := (.at 4 [115, 116, 114]) }, { o := (.at 3 [2]) }] }
/-- `_sanitize_params`: `gettempdir()` in place of `gettempdirb()` -/
theorem sanitizeParams_wrong2 : Refuted (sanitize_only tW) (fun a => sanitize (swap "gettempdirb()" "gettempdir()" tW) a.1 a.2.1 a.2.2) :=
  bad sanitize_only tW, ((.at 3 [4]), (.at 3 [4]), (.at 0 [])), { tape := [{ o := (.at 4 [98, 121, 116, 101, 115]) }, { o := (.at 3 [4]) }] }
/-- `_sanitize_params`: without `_os.fsencode(_)` -/
theorem sanitizeParams_wrong3 : Refuted (sanitize_only tW) (fun a => sanitize (skip "_os.fsencode(_)" tW) a.1 a.2.1 a.2.2) :=
  bad sanitize_only tW, ((.at 0 []), (.at 3 [0]), (.at 3 [4])), { tape := [{ o := (.at 4 [98, 121, 116, 101, 115]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }] }
/-- `_sanitize_params`: `_gettempdir()` in place of `gettempdir()` -/
theorem sanitizeParams_wrong4 : Refuted (sanitize_only tW) (fun a => sanitize (swap "gettempdir()" "_gettempdir()" tW) a.1 a.2.1 a.2.2) :=
  bad sanitize_only tW, ((.at 3 [1]), (.at 3 [3]), (.at 0 [])), { tape := [{ o := (.at 4 [115, 116, 114]) }, { o := (.at 3 [2]) }] }
/-- `_sanitize_params`: `_infer_return_type(_, _, _)` in place of `_()` -/
theorem sanitizeParams_wrong5 : Refuted (sanitize_only tW) (fun a => sanitize (swap "_()" "_infer_return_type(_, _, _)" tW) a.1 a.2.1 a.2.2) :=
  bad sanitize_only tW, ((.at 3 [0]), (.at 0 []), (.at 3 [3])), { tape := [{ o := (.at 4 [115, 116, 114]) }, { o := (.at 3 [5]) }] }
/-- `rng`: the opposite of `_ != _` -/
theorem rng_wrong1 : Refuted (rng_only tW) (fun a => rng (deny "_ != _" tW) a) :=
  bad rng_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [5]) }] }
/-- `rng`: the process is not kept -/
theorem rng_wrong2 : Refuted (rng_only tW) (fun a => rng (skip "_rng_pid" tW) a) :=
  bad rng_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { b := true }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }] }
/-- `rng`: the generator is not kept -/
theorem rng_wrong3 : Refuted (rng_only tW) (fun a => rng (skip "_rng" tW) a) :=
  bad rng_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { b := true }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }] }
/-- `rng`: a child keeps the generator of its parent -/
theorem rng_wrong4 : Refuted (rng_only tW) (fun a => rng (skip "_ != _" tW) a) :=
  bad rng_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [5]) }] }
/-- `seq.__next__`: 6 in place of 8 -/
theorem seqNext_wrong1 : Refuted (seqNext_only tW keyV) (fun a => seqNext (int' 8 6 tW) keyV a) :=
  bad seqNext_only tW keyV, (.at 3 [2]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (lstV []) }] }
/-- `seq.__next__`: `_rng` in place of `rng` -/
theorem seqNext_wrong2 : Refuted (seqNext_only tW keyV) (fun a => seqNext (swap "rng" "_rng" tW) keyV a) :=
  bad seqNext_only tW keyV, (.at 3 [2]), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `seq.__next__`: the arguments of `_.choices(_, k=_)` the other way round -/
theorem seqNext_wrong3 : Refuted (seqNext_only tW keyV) (fun a => seqNext (turn "_.choices(_, k=_)" tW) keyV a) :=
  bad seqNext_only tW keyV, (.at 3 [2]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (lstV []) }] }
/-- `seq.__next__`: `chars` in place of `characters` -/
theorem seqNext_wrong4 : Refuted (seqNext_only tW keyV) (fun a => seqNext (swap "characters" "chars" tW) keyV a) :=
  bad seqNext_only tW keyV, (.at 3 [2]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (lstV []) }] }
/-- `_candidate_tempdir_list`: the opposite of every truth -/
theorem candidateTempdirList_wrong1 : Refuted (candidates_only tW) (fun (_ : Unit) => candidates (denyAll tW)) :=
  bad candidates_only tW, (), { tape := [{ o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [2]) }, { b := true }, {}, { o := (.at 3 [5]) }] }
/-- `_candidate_tempdir_list`: the opposite of `_os.name == 'nt'` -/
theorem candidateTempdirList_wrong2 : Refuted (candidates_only tW) (fun (_ : Unit) => candidates (deny "_os.name == 'nt'" tW)) :=
  bad candidates_only tW, (), { tape := [{ o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [2]) }, { b := true }, {}, { o := (.at 3 [5]) }] }
/-- `_candidate_tempdir_list`: no `except OSError` -/
theorem candidateTempdirList_wrong3 : Refuted (candidates_only tW) (fun (_ : Unit) => candidates (lose "OSError" tW)) :=
  bad candidates_only tW, (), { tape := [{ o := (.at 3 [0]) }, { b := true }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [5]) }, { b := true }, { b := true }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { raise := some (errV "OSError" 0) }, { o := (.at 3 [1]) }] }
/-- `_candidate_tempdir_list`: no `except AttributeError` -/
theorem candidateTempdirList_wrong4 : Refuted (candidates_only tW) (fun (_ : Unit) => candidates (lose "AttributeError" tW)) :=
  bad candidates_only tW, (), { tape := [{ o := (.at 3 [5]) }, {}, { o := (.at 3 [1]) }, {}, { o := (.at 3 [2]) }, {}, { b := true }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { raise := some (errV "AttributeError" 2) }, { o := (.at 3 [5]) }] }
/-- `_candidate_tempdir_list`: `/var/tmp` in place of the text `/tmp` -/
theorem candidateTempdirList_wrong5 : Refuted (candidates_only tW) (fun (_ : Unit) => candidates (text' "/tmp" "/var/tmp" tW)) :=
  bad candidates_only tW, (), { tape := [{ o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [2]) }, { b := true }, {}, { o := (.at 3 [5]) }] }
/-- `_candidate_tempdir_list`: `TEMP` in place of the text `TMPDIR` -/
theorem candidateTempdirList_wrong6 : Refuted (candidates_only tW) (fun (_ : Unit) => candidates (text' "TMPDIR" "TEMP" tW)) :=
  bad candidates_only tW, (), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `_get_default_tempdir`: no `except FileExistsError` -/
theorem getDefaultTempdir_wrong1 : Refuted (default_only tW 3) (fun a => defaultDir (lose "FileExistsError" tW) 3 a) :=
  bad default_only tW 3, (.at 0 []), { tape := [{ o := (.at 3 [3]) }, { o := (lstV [(.at 3 [2]), (.at 3 [5])]) }, { o := (.at 3 [1]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { raise := some (errV "FileExistsError" 1) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }] }
/-- `_get_default_tempdir`: no `except PermissionError` -/
theorem getDefaultTempdir_wrong2 : Refuted (default_only tW 3) (fun a => defaultDir (lose "PermissionError" tW) 3 a) :=
  bad default_only tW 3, (lstV [(.at 3 [1]), (.at 3 [5]), (.at 3 [3])]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { raise := some (errV "KeyboardInterrupt" 1) }, { raise := some (errV "PermissionError" 0) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [1]) }, { raise := some (errV "PermissionError" 1) }] }
/-- `_get_default_tempdir`: no `except OSError` -/
theorem getDefaultTempdir_wrong3 : Refuted (default_only tW 3) (fun a => defaultDir (lose "OSError" tW) 3 a) :=
  bad default_only tW 3, (lstV [(.at 3 [4]), (.at 3 [3])]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [2]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { raise := some (errV "OSError" 0) }, { raise := some (errV "ValueError" 0) }] }
/-- `_get_default_tempdir`: without `_os.close(_)` -/
theorem getDefaultTempdir_wrong4 : Refuted (default_only tW 3) (fun a => defaultDir (skip "_os.close(_)" tW) 3 a) :=
  bad default_only tW 3, (lstV [(.at 3 [4])]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `_get_default_tempdir`: without `_os.unlink(_)` -/
theorem getDefaultTempdir_wrong5 : Refuted (default_only tW 3) (fun a => defaultDir (skip "_os.unlink(_)" tW) 3 a) :=
  bad default_only tW 3, (lstV [(.at 3 [4])]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `_get_default_tempdir`: the opposite of `_ != _` -/
theorem getDefaultTempdir_wrong6 : Refuted (default_only tW 3) (fun a => defaultDir (deny "_ != _" tW) 3 a) :=
  bad default_only tW 3, (lstV [(.at 3 [0])]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [4]) }, {}, { raise := some (errV "OSError" 1) }] }
/-- `_get_default_tempdir`: the opposite of `_os.name == 'nt'` -/
theorem getDefaultTempdir_wrong7 : Refuted (default_only tW 3) (fun a => defaultDir (deny "_os.name == 'nt'" tW) 3 a) :=
  bad default_only tW 3, (lstV [(.at 3 [1]), (.at 3 [5]), (.at 3 [3])]), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { raise := some (errV "KeyboardInterrupt" 1) }, { raise := some (errV "PermissionError" 0) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [1]) }, { raise := some (errV "PermissionError" 1) }] }
/-- `_get_default_tempdir`: 511 in place of 384 -/
theorem getDefaultTempdir_wrong8 : Refuted (default_only tW 3) (fun a => defaultDir (int' 384 511 tW) 3 a) :=
  bad default_only tW 3, (lstV [(.at 3 [4])]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
/-- `_get_candidate_names`: None is an object as any other -/
theorem getCandidateNames_wrong1 : Refuted (names_only tW) (fun (_ : Unit) => candidateNames (noNone tW)) :=
  bad names_only tW, (), { tape := [{ o := (.at 0 []) }, { raise := some (errV "OSError" 0) }] }
/-- `_get_candidate_names`: without `_once_lock.release()` -/
theorem getCandidateNames_wrong2 : Refuted (names_only tW) (fun (_ : Unit) => candidateNames (skip "_once_lock.release()" tW)) :=
  bad names_only tW, (), { tape := [{ o := (.at 0 []) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 0 []) }] }
/-- `_get_candidate_names`: without `_once_lock.acquire()` -/
theorem getCandidateNames_wrong3 : Refuted (names_only tW) (fun (_ : Unit) => candidateNames (skip "_once_lock.acquire()" tW)) :=
  bad names_only tW, (), { tape := [{ o := (.at 0 []) }, { raise := some (errV "OSError" 0) }] }
/-- `_get_candidate_names`: without `_name_sequence = _` -/
theorem getCandidateNames_wrong4 : Refuted (names_only tW) (fun (_ : Unit) => candidateNames (skip "_name_sequence = _" tW)) :=
  bad names_only tW, (), { tape := [{ o := (.at 0 []) }, { o := (.at 3 [1]) }, { o := (.at 0 []) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [0]) }, { o := (.at 0 []) }] }
/-- `_gettempdir`: None is an object as any other -/
theorem gettempdirInner_wrong1 : Refuted (tempdir_only tW) (fun (_ : Unit) => gettempdir_ (noNone tW)) :=
  bad tempdir_only tW, (), { tape := [{ o := (.at 0 []) }, { raise := some (errV "OSError" 1) }] }
/-- `_gettempdir`: without `_once_lock.release()` -/
theorem gettempdirInner_wrong2 : Refuted (tempdir_only tW) (fun (_ : Unit) => gettempdir_ (skip "_once_lock.release()" tW)) :=
  bad tempdir_only tW, (), { tape := [{ o := (.at 0 []) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 0 []) }] }
/-- `_gettempdir`: without `_once_lock.acquire()` -/
theorem gettempdirInner_wrong3 : Refuted (tempdir_only tW) (fun (_ : Unit) => gettempdir_ (skip "_once_lock.acquire()" tW)) :=
  bad tempdir_only tW, (), { tape := [{ o := (.at 0 []) }, { raise := some (errV "OSError" 1) }] }
/-- `_gettempdir`: without `tempdir = _` -/
theorem gettempdirInner_wrong4 : Refuted (tempdir_only tW) (fun (_ : Unit) => gettempdir_ (skip "tempdir = _" tW)) :=
  bad tempdir_only tW, (), { tape := [{ o := (.at 0 []) }, { o := (.at 3 [5]) }, { o := (.at 0 []) }, { o := (.at 3 [0]) }, {}, { o := (.at 3 [0]) }, { o := (.at 0 []) }] }
/-- `_mkstemp_inner`: no `except FileExistsError` -/
theorem mkstempInner_wrong1 : Refuted (stemp_only tW 3) (fun a => mkstempInner (lose "FileExistsError" tW) 3 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad stemp_only tW 3, ((.at 3 [3]), (.at 3 [0]), (.at 3 [1]), (.at 3 [5]), (.at 4 [98, 121, 116, 101, 115])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { raise := some (errV "FileExistsError" 2) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { raise := some (errV "PermissionError" 2) }, { b := true }, { o := (.at 1 [1]) }, { raise := some (errV "ValueError" 2) }] }
/-- `_mkstemp_inner`: no `except PermissionError` -/
theorem mkstempInner_wrong2 : Refuted (stemp_only tW 3) (fun a => mkstempInner (lose "PermissionError" tW) 3 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad stemp_only tW 3, ((.at 3 [1]), (.at 3 [5]), (.at 3 [0]), (.at 3 [4]), (.at 4 [115, 116, 114])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { raise := some (errV "PermissionError" 2) }, { b := true }, { o := (.at 1 [0]) }] }
/-- `_mkstemp_inner`: 438 in place of 384 -/
theorem mkstempInner_wrong3 : Refuted (stemp_only tW 3) (fun a => mkstempInner (int' 384 438 tW) 3 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad stemp_only tW 3, ((.at 3 [3]), (.at 3 [2]), (.at 3 [1]), (.at 3 [2]), (.at 4 [115, 116, 114])), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }] }
/-- `_mkstemp_inner`: without `_sys.audit(_, _)` -/
theorem mkstempInner_wrong4 : Refuted (stemp_only tW 3) (fun a => mkstempInner (skip "_sys.audit(_, _)" tW) 3 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad stemp_only tW 3, ((.at 3 [3]), (.at 3 [2]), (.at 3 [1]), (.at 3 [2]), (.at 4 [115, 116, 114])), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }] }
/-- `_mkstemp_inner`: the opposite of `_os.name == 'nt'` -/
theorem mkstempInner_wrong5 : Refuted (stemp_only tW 3) (fun a => mkstempInner (deny "_os.name == 'nt'" tW) 3 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad stemp_only tW 3, ((.at 3 [1]), (.at 3 [5]), (.at 3 [0]), (.at 3 [4]), (.at 4 [115, 116, 114])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }, { raise := some (errV "PermissionError" 2) }, { b := true }, { o := (.at 1 [0]) }] }
/-- `_mkstemp_inner`: the arguments of `_ + _` the other way round -/
theorem mkstempInner_wrong6 : Refuted (stemp_only tW 3) (fun a => mkstempInner (turn "_ + _" tW) 3 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad stemp_only tW 3, ((.at 3 [5]), (.at 3 [5]), (.at 3 [4]), (.at 3 [2]), (.at 4 [115, 116, 114])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { raise := some (errV "OSError" 1) }] }
/-- `_mkstemp_inner`: without `_os.path.abspath(_)` -/
theorem mkstempInner_wrong7 : Refuted (stemp_only tW 3) (fun a => mkstempInner (skip "_os.path.abspath(_)" tW) 3 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad stemp_only tW 3, ((.at 3 [1]), (.at 3 [3]), (.at 3 [0]), (.at 3 [5]), (.at 4 [115, 116, 114])), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `_mkstemp_inner`: `str` in place of `bytes` -/
theorem mkstempInner_wrong8 : Refuted (stemp_only tW 3) (fun a => mkstempInner (swap "bytes" "str" tW) 3 a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad stemp_only tW 3, ((.at 3 [1]), (.at 3 [2]), (.at 3 [5]), (.at 3 [0]), (.at 4 [115, 116, 114])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { raise := some (errV "OSError" 2) }] }
/-- `_dont_follow_symlinks`: the opposite of `_ in _os.supports_follow_symlinks` -/
theorem dontFollowSymlinks_wrong1 : Refuted (follow_only tW) (fun a => dontFollow (deny "_ in _os.supports_follow_symlinks" tW) a.1 a.2.1 a.2.2) :=
  bad follow_only tW, ((.at 3 [1]), (.at 3 [3]), []), { tape := [{ b := true }, { o := (.at 3 [0]) }] }
/-- `_dont_follow_symlinks`: without `_os.path.islink(_)` -/
theorem dontFollowSymlinks_wrong2 : Refuted (follow_only tW) (fun a => dontFollow (skip "_os.path.islink(_)" tW) a.1 a.2.1 a.2.2) :=
  bad follow_only tW, ((.at 3 [1]), (.at 3 [2]), []), { tape := [{}, { o := (.at 1 [1]) }] }
/-- `_dont_follow_symlinks`: `_os.path.exists(_)` in place of `_os.path.islink(_)` -/
theorem dontFollowSymlinks_wrong3 : Refuted (follow_only tW) (fun a => dontFollow (swap "_os.path.islink(_)" "_os.path.exists(_)" tW) a.1 a.2.1 a.2.2) :=
  bad follow_only tW, ((.at 3 [1]), (.at 3 [2]), []), { tape := [{}, { o := (.at 1 [1]) }] }
/-- `_dont_follow_symlinks`: the opposite of every truth -/
theorem dontFollowSymlinks_wrong4 : Refuted (follow_only tW) (fun a => dontFollow (denyAll tW) a.1 a.2.1 a.2.2) :=
  bad follow_only tW, ((.at 3 [1]), (.at 3 [2]), []), { tape := [{}, { o := (.at 1 [1]) }] }
/-- `_resetflags`: no `except AttributeError` -/
theorem resetflags_wrong1 : Refuted (flags_only tW) (fun a => resetflags (lose "AttributeError" tW) a) :=
  bad flags_only tW, (.at 3 [5]), { tape := [{ raise := some (errV "AttributeError" 0) }] }
/-- `_resetflags`: `except AttributeError` takes every exception -/
theorem resetflags_wrong2 : Refuted (flags_only tW) (fun a => resetflags (grab "AttributeError" tW) a) :=
  bad flags_only tW, (.at 3 [5]), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `_resetflags`: 1 in place of 0 -/
theorem resetflags_wrong3 : Refuted (flags_only tW) (fun a => resetflags (int' 0 1 tW) a) :=
  bad flags_only tW, (.at 3 [2]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `_resetflags`: without `_dont_follow_symlinks(_, _, _)` -/
theorem resetflags_wrong4 : Refuted (flags_only tW) (fun a => resetflags (skip "_dont_follow_symlinks(_, _, _)" tW) a) :=
  bad flags_only tW, (.at 3 [2]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `_resetperms`: 511 in place of 448 -/
theorem resetperms_wrong1 : Refuted (perms_only tW) (fun a => resetperms (int' 448 511 tW) a) :=
  bad perms_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `_resetperms`: without `_resetflags(_)` -/
theorem resetperms_wrong2 : Refuted (perms_only tW) (fun a => resetperms (skip "_resetflags(_)" tW) a) :=
  bad perms_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `_resetperms`: `_os.lchmod` in place of `_os.chmod` -/
theorem resetperms_wrong3 : Refuted (perms_only tW) (fun a => resetperms (swap "_os.chmod" "_os.lchmod" tW) a) :=
  bad perms_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `_resetperms_fd`: None is an object as any other -/
theorem resetpermsFd_wrong1 : Refuted (permsFd_only tW) (fun a => resetpermsFd (noNone tW) a.1 a.2) :=
  bad permsFd_only tW, ((.at 0 []), (.at 3 [0])), { tape := [{ o := (.at 3 [2]) }] }
/-- `_resetperms_fd`: 511 in place of 448 -/
theorem resetpermsFd_wrong2 : Refuted (permsFd_only tW) (fun a => resetpermsFd (int' 448 511 tW) a.1 a.2) :=
  bad permsFd_only tW, ((.at 3 [5]), (.at 3 [4])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [3]) }] }
/-- `_resetperms_fd`: without `_resetflags(_)` -/
theorem resetpermsFd_wrong3 : Refuted (permsFd_only tW) (fun a => resetpermsFd (skip "_resetflags(_)" tW) a.1 a.2) :=
  bad permsFd_only tW, ((.at 3 [5]), (.at 3 [4])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [3]) }] }
/-- `_resetperms_fd`: the arguments of `_os.chmod(_, _)` the other way round -/
theorem resetpermsFd_wrong4 : Refuted (permsFd_only tW) (fun a => resetpermsFd (turn "_os.chmod(_, _)" tW) a.1 a.2) :=
  bad permsFd_only tW, ((.at 3 [5]), (.at 3 [4])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [3]) }] }
/-- `_resetperms_at`: None is an object as any other -/
theorem resetpermsAt_wrong1 : Refuted (permsAt_only tW) (fun a => resetpermsAt (noNone tW) a.1 a.2.1 a.2.2) :=
  bad permsAt_only tW, ((.at 3 [0]), (.at 0 []), (.at 3 [2])), { tape := [{ o := (.at 3 [0]) }] }
/-- `_resetperms_at`: 511 in place of 448 -/
theorem resetpermsAt_wrong2 : Refuted (permsAt_only tW) (fun a => resetpermsAt (int' 448 511 tW) a.1 a.2.1 a.2.2) :=
  bad permsAt_only tW, ((.at 3 [3]), (.at 3 [3]), (.at 3 [2])), { tape := [{ o := (.at 3 [0]) }, { b := true }, { o := (.at 3 [0]) }] }
/-- `_resetperms_at`: without `_os.close(_)` -/
theorem resetpermsAt_wrong4 : Refuted (permsAt_only tW) (fun a => resetpermsAt (skip "_os.close(_)" tW) a.1 a.2.1 a.2.2) :=
  bad permsAt_only tW, ((.at 3 [0]), (.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [3]) }, {}, { o := (.at 3 [4]) }, { o := (.at 0 []) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `_resetperms_at`: through a link too -/
theorem resetpermsAt_wrong5 : Refuted (permsAt_only tW) (fun a => resetpermsAt (skip "_stat.S_ISLNK(_)" tW) a.1 a.2.1 a.2.2) :=
  bad permsAt_only tW, ((.at 3 [5]), (.at 3 [0]), (.at 3 [0])), { tape := [{ o := (.at 3 [5]) }, {}, { o := (.at 0 []) }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { o := (.at 1 [1]) }] }
/-- `_resetperms_at`: the opposite of `_ in _os.supports_follow_symlinks` -/
theorem resetpermsAt_wrong6 : Refuted (permsAt_only tW) (fun a => resetpermsAt (deny "_ in _os.supports_follow_symlinks" tW) a.1 a.2.1 a.2.2) :=
  bad permsAt_only tW, ((.at 3 [3]), (.at 3 [3]), (.at 3 [2])), { tape := [{ o := (.at 3 [0]) }, { b := true }, { o := (.at 3 [0]) }] }
/-- `gettempprefix`: without `_os.fsdecode(_)` -/
theorem gettempprefix_wrong1 : Refuted (prefix_only tW) (fun (_ : Unit) => coded (skip "_os.fsdecode(_)" tW) "_os.fsdecode(_)" "template") :=
  bad prefix_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `gettempprefix`: `_os.fsencode(_)` in place of `_os.fsdecode(_)` -/
theorem gettempprefix_wrong2 : Refuted (prefix_only tW) (fun (_ : Unit) => coded (swap "_os.fsdecode(_)" "_os.fsencode(_)" tW) "_os.fsdecode(_)" "template") :=
  bad prefix_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `gettempprefix`: `tempdir` in place of `template` -/
theorem gettempprefix_wrong3 : Refuted (prefix_only tW) (fun (_ : Unit) => coded (swap "template" "tempdir" tW) "_os.fsdecode(_)" "template") :=
  bad prefix_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `gettempprefix`: without `_os.fsdecode(_)` -/
theorem gettempprefix_wrong4 : Refuted (prefix_only tW) (fun (_ : Unit) => coded (skip1 "_os.fsdecode(_)" tW) "_os.fsdecode(_)" "template") :=
  bad prefix_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `gettempprefixb`: without `_os.fsencode(_)` -/
theorem gettempprefixb_wrong1 : Refuted (prefixb_only tW) (fun (_ : Unit) => coded (skip "_os.fsencode(_)" tW) "_os.fsencode(_)" "template") :=
  bad prefixb_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `gettempprefixb`: `_os.fsdecode(_)` in place of `_os.fsencode(_)` -/
theorem gettempprefixb_wrong2 : Refuted (prefixb_only tW) (fun (_ : Unit) => coded (swap "_os.fsencode(_)" "_os.fsdecode(_)" tW) "_os.fsencode(_)" "template") :=
  bad prefixb_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `gettempprefixb`: `tempdir` in place of `template` -/
theorem gettempprefixb_wrong3 : Refuted (prefixb_only tW) (fun (_ : Unit) => coded (swap "template" "tempdir" tW) "_os.fsencode(_)" "template") :=
  bad prefixb_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `gettempprefixb`: without `_os.fsencode(_)` -/
theorem gettempprefixb_wrong4 : Refuted (prefixb_only tW) (fun (_ : Unit) => coded (skip1 "_os.fsencode(_)" tW) "_os.fsencode(_)" "template") :=
  bad prefixb_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [4]) }] }
/-- `gettempdir`: without `_os.fsdecode(_)` -/
theorem gettempdir_wrong1 : Refuted (dir_only tW) (fun (_ : Unit) => coded (skip "_os.fsdecode(_)" tW) "_os.fsdecode(_)" "_gettempdir()") :=
  bad dir_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `gettempdir`: `_os.fsencode(_)` in place of `_os.fsdecode(_)` -/
theorem gettempdir_wrong2 : Refuted (dir_only tW) (fun (_ : Unit) => coded (swap "_os.fsdecode(_)" "_os.fsencode(_)" tW) "_os.fsdecode(_)" "_gettempdir()") :=
  bad dir_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `gettempdir`: `tempdir` in place of `_gettempdir()` -/
theorem gettempdir_wrong3 : Refuted (dir_only tW) (fun (_ : Unit) => coded (swap "_gettempdir()" "tempdir" tW) "_os.fsdecode(_)" "_gettempdir()") :=
  bad dir_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `gettempdir`: without `_os.fsdecode(_)` -/
theorem gettempdir_wrong4 : Refuted (dir_only tW) (fun (_ : Unit) => coded (skip1 "_os.fsdecode(_)" tW) "_os.fsdecode(_)" "_gettempdir()") :=
  bad dir_only tW, (), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [5]) }] }
/-- `gettempdirb`: without `_os.fsencode(_)` -/
theorem gettempdirb_wrong1 : Refuted (dirb_only tW) (fun (_ : Unit) => coded (skip "_os.fsencode(_)" tW) "_os.fsencode(_)" "_gettempdir()") :=
  bad dirb_only tW, (), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `gettempdirb`: `_os.fsdecode(_)` in place of `_os.fsencode(_)` -/
theorem gettempdirb_wrong2 : Refuted (dirb_only tW) (fun (_ : Unit) => coded (swap "_os.fsencode(_)" "_os.fsdecode(_)" tW) "_os.fsencode(_)" "_gettempdir()") :=
  bad dirb_only tW, (), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `gettempdirb`: `tempdir` in place of `_gettempdir()` -/
theorem gettempdirb_wrong3 : Refuted (dirb_only tW) (fun (_ : Unit) => coded (swap "_gettempdir()" "tempdir" tW) "_os.fsencode(_)" "_gettempdir()") :=
  bad dirb_only tW, (), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `gettempdirb`: without `_os.fsencode(_)` -/
theorem gettempdirb_wrong4 : Refuted (dirb_only tW) (fun (_ : Unit) => coded (skip1 "_os.fsencode(_)" tW) "_os.fsencode(_)" "_gettempdir()") :=
  bad dirb_only tW, (), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `mkstemp`: the opposite of every truth -/
theorem mkstemp_wrong1 : Refuted (mkstemp_only tW) (fun a => mkstemp (denyAll tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad mkstemp_only tW, ((.at 3 [1]), (.at 3 [5]), (.at 3 [0]), (.at 3 [3])), { tape := [{ o := (tupV [(.at 3 [4]), (.at 3 [0]), (.at 3 [3]), (.at 4 [115, 116, 114])]) }, { b := true }, { raise := some (errV "OSError" 2) }] }
/-- `mkstemp`: `_bin_openflags` in place of `_text_openflags` -/
theorem mkstemp_wrong2 : Refuted (mkstemp_only tW) (fun a => mkstemp (swap "_text_openflags" "_bin_openflags" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad mkstemp_only tW, ((.at 3 [1]), (.at 3 [5]), (.at 3 [0]), (.at 3 [3])), { tape := [{ o := (tupV [(.at 3 [4]), (.at 3 [0]), (.at 3 [3]), (.at 4 [115, 116, 114])]) }, { b := true }, { raise := some (errV "OSError" 2) }] }
/-- `mkstemp`: the arguments of `_sanitize_params(_, _, _)` the other way round -/
theorem mkstemp_wrong3 : Refuted (mkstemp_only tW) (fun a => mkstemp (turn "_sanitize_params(_, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad mkstemp_only tW, ((.at 3 [5]), (.at 3 [2]), (.at 3 [5]), (.at 3 [1])), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `mkstemp`: the arguments of `_mkstemp_inner(_, _, _, _, _)` the other way round -/
theorem mkstemp_wrong4 : Refuted (mkstemp_only tW) (fun a => mkstemp (turn "_mkstemp_inner(_, _, _, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad mkstemp_only tW, ((.at 3 [0]), (.at 3 [1]), (.at 3 [3]), (.at 3 [1])), { tape := [{ o := (tupV [(.at 3 [2]), (.at 3 [3]), (.at 3 [3]), (.at 4 [115, 116, 114])]) }, { b := true }, { o := (.at 3 [0]) }, { o := (tupV [(.at 3 [4]), (.at 3 [1])]) }] }
/-- `mkdtemp`: no `except FileExistsError` -/
theorem mkdtemp_wrong1 : Refuted (mkdtemp_only tW 3) (fun a => mkdtemp (lose "FileExistsError" tW) 3 a.1 a.2.1 a.2.2) :=
  bad mkdtemp_only tW 3, ((.at 3 [5]), (.at 3 [1]), (.at 3 [3])), { tape := [{ o := (tupV [(.at 3 [3]), (.at 3 [5]), (.at 3 [5]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { raise := some (errV "FileExistsError" 0) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }] }
/-- `mkdtemp`: no `except PermissionError` -/
theorem mkdtemp_wrong2 : Refuted (mkdtemp_only tW 3) (fun a => mkdtemp (lose "PermissionError" tW) 3 a.1 a.2.1 a.2.2) :=
  bad mkdtemp_only tW 3, ((.at 3 [0]), (.at 3 [5]), (.at 3 [2])), { tape := [{ o := (tupV [(.at 3 [2]), (.at 3 [4]), (.at 3 [5]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { raise := some (errV "PermissionError" 0) }, { b := true }, { o := (.at 1 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `mkdtemp`: 511 in place of 448 -/
theorem mkdtemp_wrong3 : Refuted (mkdtemp_only tW 3) (fun a => mkdtemp (int' 448 511 tW) 3 a.1 a.2.1 a.2.2) :=
  bad mkdtemp_only tW 3, ((.at 3 [2]), (.at 3 [5]), (.at 3 [3])), { tape := [{ o := (tupV [(.at 3 [2]), (.at 3 [4]), (.at 3 [4]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }] }
/-- `mkdtemp`: without `_sys.audit(_, _)` -/
theorem mkdtemp_wrong4 : Refuted (mkdtemp_only tW 3) (fun a => mkdtemp (skip "_sys.audit(_, _)" tW) 3 a.1 a.2.1 a.2.2) :=
  bad mkdtemp_only tW 3, ((.at 3 [2]), (.at 3 [5]), (.at 3 [3])), { tape := [{ o := (tupV [(.at 3 [2]), (.at 3 [4]), (.at 3 [4]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }] }
/-- `mkdtemp`: the opposite of `_os.name == 'nt'` -/
theorem mkdtemp_wrong5 : Refuted (mkdtemp_only tW 3) (fun a => mkdtemp (deny "_os.name == 'nt'" tW) 3 a.1 a.2.1 a.2.2) :=
  bad mkdtemp_only tW 3, ((.at 3 [0]), (.at 3 [5]), (.at 3 [2])), { tape := [{ o := (tupV [(.at 3 [2]), (.at 3 [4]), (.at 3 [5]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { raise := some (errV "PermissionError" 0) }, { b := true }, { o := (.at 1 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [4]) }] }
/-- `mkdtemp`: the arguments of `_ + _` the other way round -/
theorem mkdtemp_wrong6 : Refuted (mkdtemp_only tW 3) (fun a => mkdtemp (turn "_ + _" tW) 3 a.1 a.2.1 a.2.2) :=
  bad mkdtemp_only tW 3, ((.at 3 [2]), (.at 3 [5]), (.at 3 [2])), { tape := [{ o := (tupV [(.at 3 [3]), (.at 3 [1]), (.at 3 [5]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { raise := some (errV "OSError" 0) }] }
/-- `mkdtemp`: the path is not made absolute -/
theorem mkdtemp_wrong7 : Refuted (mkdtemp_only tW 3) (fun a => mkdtemp (skip1 "_os.path.abspath(_)" tW) 3 a.1 a.2.1 a.2.2) :=
  bad mkdtemp_only tW 3, ((.at 3 [2]), (.at 3 [5]), (.at 3 [3])), { tape := [{ o := (tupV [(.at 3 [2]), (.at 3 [4]), (.at 3 [4]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [3]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }] }
/-- `mkdtemp`: `str` in place of `bytes` -/
theorem mkdtemp_wrong8 : Refuted (mkdtemp_only tW 3) (fun a => mkdtemp (swap "bytes" "str" tW) 3 a.1 a.2.1 a.2.2) :=
  bad mkdtemp_only tW 3, ((.at 3 [5]), (.at 3 [2]), (.at 3 [3])), { tape := [{ o := (tupV [(.at 3 [5]), (.at 3 [5]), (.at 3 [5]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [1]) }, { raise := some (errV "OSError" 0) }] }
/-- `mktemp`: the opposite of every truth -/
theorem mktemp_wrong1 : Refuted (mktemp_only tW 3) (fun a => mktemp (denyAll tW) 3 a.1 a.2.1 a.2.2) :=
  bad mktemp_only tW 3, ((.at 3 [0]), (.at 3 [1]), (.at 3 [2])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 1 [0]) }] }
/-- `mktemp`: does not look whether the name is there -/
theorem mktemp_wrong2 : Refuted (mktemp_only tW 3) (fun a => mktemp (skip "_exists(_)" tW) 3 a.1 a.2.1 a.2.2) :=
  bad mktemp_only tW 3, ((.at 3 [0]), (.at 3 [1]), (.at 3 [2])), { tape := [{ o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [2]) }, { o := (.at 1 [0]) }] }
/-- `mktemp`: None is an object as any other -/
theorem mktemp_wrong3 : Refuted (mktemp_only tW 3) (fun a => mktemp (noNone tW) 3 a.1 a.2.1 a.2.2) :=
  bad mktemp_only tW 3, ((.at 3 [1]), (.at 3 [2]), (.at 0 [])), { tape := [{ raise := some (errV "OSError" 2) }] }
/-- `mktemp`: the arguments of `_ + _` the other way round -/
theorem mktemp_wrong4 : Refuted (mktemp_only tW 3) (fun a => mktemp (turn "_ + _" tW) 3 a.1 a.2.1 a.2.2) :=
  bad mktemp_only tW 3, ((.at 3 [4]), (.at 3 [5]), (.at 3 [5])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { raise := some (errV "OSError" 2) }] }
end PyLean.TextLibs.Tf
