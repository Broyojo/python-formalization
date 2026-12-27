import PyLean.TextLibs.Sh.Mutant
import PyLean.TextLibs.Tf.FileSpec

/-! Wrong functions: none of them fulfils the statement of FileSpec.lean. -/

namespace PyLean.TextLibs.Tf
open PyLean.TextLibs.Sh
/-- `closer.__init__`: without `file` -/
theorem closerInit_wrong1 : Refuted (closerInit_only tW) (fun a => closerInit (skip "file" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad closerInit_only tW, ((.at 3 [0]), (.at 3 [2]), (.at 3 [4]), (.at 3 [4]), (.at 3 [5]), (.at 3 [5])), { tape := [{ raise := some (errV "OSError" 1) }] }
/-- `closer.__init__`: `delete` in place of `delete_on_close` -/
theorem closerInit_wrong2 : Refuted (closerInit_only tW) (fun a => closerInit (swap "delete_on_close" "delete" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad closerInit_only tW, ((.at 3 [1]), (.at 3 [2]), (.at 3 [1]), (.at 3 [0]), (.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `closer.__init__`: without `warn_message` -/
theorem closerInit_wrong3 : Refuted (closerInit_only tW) (fun a => closerInit (skip "warn_message" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad closerInit_only tW, ((.at 3 [1]), (.at 3 [2]), (.at 3 [1]), (.at 3 [0]), (.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `closer.__init__`: without `delete` -/
theorem closerInit_wrong4 : Refuted (closerInit_only tW) (fun a => closerInit (skip "delete" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2) :=
  bad closerInit_only tW, ((.at 3 [1]), (.at 3 [2]), (.at 3 [1]), (.at 3 [0]), (.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [1]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }] }
/-- `closer.cleanup`: `except FileNotFoundError` takes every exception -/
theorem closerCleanup_wrong2 : Refuted (cleanup_only tW) (fun a => closerCleanup (grab "FileNotFoundError" tW) a.1 a.2.1 a.2.2) :=
  bad cleanup_only tW, ((.at 3 [2]), (.at 3 [3]), (.at 3 [4])), { tape := [{ o := (.at 3 [5]) }, {}, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { b := true }, { b := true }, { o := (.at 3 [1]) }, {}, { raise := some (errV "ValueError" 1) }] }
/-- `closer.cleanup`: setattr cleanup_called is left out -/
theorem closerCleanup_wrong3 : Refuted (cleanup_only tW) (fun a => closerCleanup (skip "cleanup_called" tW) a.1 a.2.1 a.2.2) :=
  bad cleanup_only tW, ((.at 3 [5]), (.at 3 [0]), (.at 3 [3])), { tape := [{ o := (.at 3 [5]) }, {}, { raise := some (errV "OSError" 0) }] }
/-- `closer.cleanup`: the file is not closed -/
theorem closerCleanup_wrong4 : Refuted (cleanup_only tW) (fun a => closerCleanup (skip "_.close()" tW) a.1 a.2.1 a.2.2) :=
  bad cleanup_only tW, ((.at 3 [0]), (.at 3 [2]), (.at 3 [2])), { tape := [{ o := (.at 3 [3]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, {}] }
/-- `closer.cleanup`: the file is not unlinked -/
theorem closerCleanup_wrong5 : Refuted (cleanup_only tW) (fun a => closerCleanup (skip "_(_)" tW) a.1 a.2.1 a.2.2) :=
  bad cleanup_only tW, ((.at 3 [0]), (.at 3 [1]), (.at 3 [1])), { tape := [{ o := (.at 3 [4]) }, {}, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [3]) }, { b := true }, {}, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `closer.cleanup`: the opposite of every truth -/
theorem closerCleanup_wrong6 : Refuted (cleanup_only tW) (fun a => closerCleanup (denyAll tW) a.1 a.2.1 a.2.2) :=
  bad cleanup_only tW, ((.at 3 [0]), (.at 3 [3]), (.at 3 [1])), { tape := [{ o := (.at 3 [2]) }, { b := true }] }
/-- `closer.close`: `close_called` is not set -/
theorem closerClose_wrong1 : Refuted (close_only tW) (fun a => closerClose (skip "close_called" tW) a) :=
  bad close_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [3]) }, {}, { raise := some (errV "OSError" 0) }] }
/-- `closer.close`: without `_.close()` -/
theorem closerClose_wrong2 : Refuted (close_only tW) (fun a => closerClose (skip "_.close()" tW) a) :=
  bad close_only tW, (.at 3 [5]), { tape := [{ o := (.at 3 [1]) }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [0]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, {}] }
/-- `closer.close`: without `_.cleanup()` -/
theorem closerClose_wrong3 : Refuted (close_only tW) (fun a => closerClose (skip "_.cleanup()" tW) a) :=
  bad close_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [4]) }, {}, { o := (.at 3 [0]) }, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { b := true }, { o := (.at 3 [0]) }, { b := true }, { o := (.at 3 [5]) }] }
/-- `closer.close`: the opposite of every truth -/
theorem closerClose_wrong4 : Refuted (close_only tW) (fun a => closerClose (denyAll tW) a) :=
  bad close_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [0]) }, { b := true }] }
/-- `closer.close`: `delete` in place of `delete_on_close` -/
theorem closerClose_wrong5 : Refuted (close_only tW) (fun a => closerClose (swap "delete_on_close" "delete" tW) a) :=
  bad close_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [5]) }, {}, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }, { o := (.at 3 [1]) }, { o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [3]) }, {}] }
/-- `closer.__del__`: the opposite of every truth -/
theorem closerDel_wrong1 : Refuted (del_only tW) (fun a => closerDel (denyAll tW) a) :=
  bad del_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [1]) }, { b := true }] }
/-- `closer.__del__`: without `_.cleanup()` -/
theorem closerDel_wrong2 : Refuted (del_only tW) (fun a => closerDel (skip "_.cleanup()" tW) a) :=
  bad del_only tW, (.at 3 [1]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [1]) }, { b := true }] }
/-- `closer.__del__`: without `_warnings.warn(_, _)` -/
theorem closerDel_wrong3 : Refuted (del_only tW) (fun a => closerDel (skip "_warnings.warn(_, _)" tW) a) :=
  bad del_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }] }
/-- `closer.__del__`: the arguments of `_warnings.warn(_, _)` the other way round -/
theorem closerDel_wrong4 : Refuted (del_only tW) (fun a => closerDel (turn "_warnings.warn(_, _)" tW) a) :=
  bad del_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [3]) }, {}, { o := (.at 3 [3]) }, { o := (.at 3 [2]) }] }
/-- `wrapper.__init__`: without `name` -/
theorem wrapperInit_wrong1 : Refuted (wrapInit_only tW) (fun a => wrapInit (skip "name" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad wrapInit_only tW, ((.at 3 [3]), (.at 3 [1]), (.at 3 [0]), (.at 3 [1]), (.at 3 [4])), { tape := [{ o := (.at 3 [5]) }, { raise := some (errV "OSError" 0) }] }
/-- `wrapper.__init__`: without `_closer` -/
theorem wrapperInit_wrong2 : Refuted (wrapInit_only tW) (fun a => wrapInit (skip "_closer" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad wrapInit_only tW, ((.at 3 [5]), (.at 3 [2]), (.at 3 [4]), (.at 3 [2]), (.at 3 [1])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }] }
/-- `wrapper.__init__`: the arguments of `_TemporaryFileCloser(_, _, _, _, warn_message=_)` the other way round -/
theorem wrapperInit_wrong3 : Refuted (wrapInit_only tW) (fun a => wrapInit (turn "_TemporaryFileCloser(_, _, _, _, warn_message=_)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad wrapInit_only tW, ((.at 3 [5]), (.at 3 [2]), (.at 3 [4]), (.at 3 [2]), (.at 3 [1])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [5]) }, {}, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }] }
/-- `wrapper.__init__`: without `file` -/
theorem wrapperInit_wrong4 : Refuted (wrapInit_only tW) (fun a => wrapInit (skip "file" tW) a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) :=
  bad wrapInit_only tW, ((.at 3 [5]), (.at 3 [2]), (.at 3 [2]), (.at 3 [1]), (.at 3 [3])), { tape := [{ raise := some (errV "OSError" 0) }] }
/-- `wrapper.__repr__`: `__qualname__` in place of `__name__` -/
theorem wrapperRepr_wrong1 : Refuted (wrapRepr_only tW) (fun a => wrapRepr (swap "__name__" "__qualname__" tW) a) :=
  bad wrapRepr_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, {}, {}] }
/-- `wrapper.__repr__`: `name` in place of the text `file` -/
theorem wrapperRepr_wrong2 : Refuted (wrapRepr_only tW) (fun a => wrapRepr (text' "file" "name" tW) a) :=
  bad wrapRepr_only tW, (.at 3 [0]), { tape := [{ o := (.at 3 [0]) }, { raise := some (errV "OSError" 1) }] }
/-- `wrapper.__repr__`: the name of the object, not of its class -/
theorem wrapperRepr_wrong3 : Refuted (wrapRepr_only tW) (fun a => wrapRepr (skip1 "type(_)" tW) a) :=
  bad wrapRepr_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [0]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, {}, {}] }
/-- `wrapper.__getattr__`: the opposite of `isinstance(_, int)` -/
theorem wrapperGetattr_wrong1 : Refuted (wrapGet_only tW) (fun a => wrapGetattr (deny "isinstance(_, int)" tW) a.1 a.2) :=
  bad wrapGet_only tW, ((.at 3 [3]), (.at 3 [4])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, {}, { b := true }] }
/-- `wrapper.__getattr__`: the opposite of `hasattr(_, '__call__')` -/
theorem wrapperGetattr_wrong2 : Refuted (wrapGet_only tW) (fun a => wrapGetattr (deny "hasattr(_, '__call__')" tW) a.1 a.2) :=
  bad wrapGet_only tW, ((.at 3 [3]), (.at 3 [4])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, {}, { b := true }] }
/-- `wrapper.__getattr__`: the function does not keep the closer -/
theorem wrapperGetattr_wrong3 : Refuted (wrapGet_only tW) (fun a => wrapGetattr (skip "_closer" tW) a.1 a.2) :=
  bad wrapGet_only tW, ((.at 3 [4]), (.at 3 [2])), { tape := [{ o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }, { b := true }, { o := (.at 3 [3]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { b := true }] }
/-- `wrapper.__getattr__`: without `setattr(_, _, _)` -/
theorem wrapperGetattr_wrong4 : Refuted (wrapGet_only tW) (fun a => wrapGetattr (skip "setattr(_, _, _)" tW) a.1 a.2) :=
  bad wrapGet_only tW, ((.at 3 [4]), (.at 3 [5])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [1]) }, { o := (.at 3 [1]) }, {}, {}, { o := (.at 3 [3]) }] }
/-- `wrapper.__getattr__`: the arguments of `getattr(_, _)` the other way round -/
theorem wrapperGetattr_wrong5 : Refuted (wrapGet_only tW) (fun a => wrapGetattr (turn "getattr(_, _)" tW) a.1 a.2) :=
  bad wrapGet_only tW, ((.at 3 [3]), (.at 3 [4])), { tape := [{ o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [0]) }, {}, { b := true }] }
/-- `func_wrapper`: without the arguments -/
theorem funcWrapper_wrong1 : Refuted (func_only tW) (fun a => funcWrapper ({ tW with callKw := fun f _ k => tW.callKw f [] k }) a.1 a.2.1 a.2.2) :=
  bad func_only tW, ((.at 3 [4]), [(.at 12 [])], []), { tape := [{ o := (.at 3 [1]) }] }
/-- `func_wrapper`: does not call the function -/
theorem funcWrapper_wrong2 : Refuted (func_only tW) (fun a => funcWrapper ({ tW with callKw := fun _ _ _ => return tW.none }) a.1 a.2.1 a.2.2) :=
  bad func_only tW, ((.at 3 [4]), [(.at 12 [])], []), { tape := [{ o := (.at 3 [1]) }] }
/-- `func_wrapper`: gives None -/
theorem funcWrapper_wrong3 : Refuted (func_only tW) (fun a => funcWrapper ({ tW with callKw := fun f a k => do let _ ← tW.callKw f a k; return tW.none }) a.1 a.2.1 a.2.2) :=
  bad func_only tW, ((.at 3 [4]), [(.at 12 [])], []), { tape := [{ o := (.at 3 [1]) }] }
/-- `wrapper.__enter__`: without `_.__enter__()` -/
theorem wrapperEnter_wrong1 : Refuted (wrapEnter_only tW) (fun a => wrapEnter (skip "_.__enter__()" tW) a) :=
  bad wrapEnter_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [3]) }] }
/-- `wrapper.__enter__`: `__enter__` of the wrapper -/
theorem wrapperEnter_wrong2 : Refuted (wrapEnter_only tW) (fun a => wrapEnter (skip1 "file" tW) a) :=
  bad wrapEnter_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [3]) }] }
/-- `wrapper.__enter__`: `_.__exit__()` in place of `_.__enter__()` -/
theorem wrapperEnter_wrong3 : Refuted (wrapEnter_only tW) (fun a => wrapEnter (swap "_.__enter__()" "_.__exit__()" tW) a) :=
  bad wrapEnter_only tW, (.at 3 [4]), { tape := [{ o := (.at 3 [0]) }, { o := (.at 3 [3]) }] }
/-- `wrapper.__exit__`: without `_.cleanup()` -/
theorem wrapperExit_wrong1 : Refuted (wrapExit_only tW) (fun a => wrapExit (skip "_.cleanup()" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad wrapExit_only tW, ((.at 3 [1]), (.at 3 [0]), (.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `wrapper.__exit__`: the file is not left -/
theorem wrapperExit_wrong2 : Refuted (wrapExit_only tW) (fun a => wrapExit (skip "_.__exit__(_, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad wrapExit_only tW, ((.at 3 [1]), (.at 3 [0]), (.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `wrapper.__exit__`: `_.close()` in place of `_.cleanup()` -/
theorem wrapperExit_wrong3 : Refuted (wrapExit_only tW) (fun a => wrapExit (swap "_.cleanup()" "_.close()" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad wrapExit_only tW, ((.at 3 [1]), (.at 3 [0]), (.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `wrapper.__exit__`: the arguments of `_.__exit__(_, _, _)` the other way round -/
theorem wrapperExit_wrong4 : Refuted (wrapExit_only tW) (fun a => wrapExit (turn "_.__exit__(_, _, _)" tW) a.1 a.2.1 a.2.2.1 a.2.2.2) :=
  bad wrapExit_only tW, ((.at 3 [1]), (.at 3 [0]), (.at 3 [5]), (.at 3 [1])), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }] }
/-- `wrapper.close`: without `_.close()` -/
theorem wrapperClose_wrong1 : Refuted (wrapClose_only tW) (fun a => wrapClose (skip "_.close()" tW) a) :=
  bad wrapClose_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `wrapper.close`: `file` in place of `_closer` -/
theorem wrapperClose_wrong2 : Refuted (wrapClose_only tW) (fun a => wrapClose (swap "_closer" "file" tW) a) :=
  bad wrapClose_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `wrapper.close`: `_.cleanup()` in place of `_.close()` -/
theorem wrapperClose_wrong3 : Refuted (wrapClose_only tW) (fun a => wrapClose (swap "_.close()" "_.cleanup()" tW) a) :=
  bad wrapClose_only tW, (.at 3 [3]), { tape := [{ o := (.at 3 [5]) }, { o := (.at 3 [2]) }] }
/-- `wrapper.__iter__`: without `iter(_)` -/
theorem wrapperIter_wrong1 : Refuted (wrapIter_only tW) (fun a => wrapIter (skip "iter(_)" tW) a.1 a.2) :=
  bad wrapIter_only tW, ((.at 3 [5]), none), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }, {}] }
/-- `wrapper.__iter__`: the object itself in place of `file` of it -/
theorem wrapperIter_wrong2 : Refuted (wrapIter_only tW) (fun a => wrapIter (skip1 "file" tW) a.1 a.2) :=
  bad wrapIter_only tW, ((.at 3 [5]), none), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }, {}] }
/-- `wrapper.__iter__`: every second line -/
theorem wrapperIter_wrong3 : Refuted (wrapIter_only tW) (fun a => wrapIter ({ tW with next := fun o => do let _ ← tW.next o; tW.next o }) a.1 a.2) :=
  bad wrapIter_only tW, ((.at 3 [5]), none), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }, {}] }
/-- `wrapper.__iter__`: does not ask for the iterator -/
theorem wrapperIter_wrong4 : Refuted (wrapIter_only tW) (fun a => wrapIter (skip1 "iter(_)" tW) a.1 a.2) :=
  bad wrapIter_only tW, ((.at 3 [5]), none), { tape := [{ o := (.at 3 [3]) }, { o := (.at 3 [5]) }, {}] }
/-- `NamedTemporaryFile`: the file stays after an exception -/
theorem NamedTemporaryFile_wrong1 : Refuted (named_only tW) (fun a => named (skip "_os.unlink(_)" tW) a.1 a.2.1 a.2.2) :=
  bad named_only tW, (⟨(.at 3 [3]), (.at 3 [3]), (.at 3 [2]), (.at 3 [1]), (.at 3 [1]), (.at 3 [4]), (.at 3 [1]), (.at 3 [2])⟩, (.at 3 [1]), (.at 3 [3])), { tape := [{ o := (tupV [(.at 3 [2]), (.at 3 [4]), (.at 3 [3]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [2]) }, {}, {}, { o := (.at 3 [2]) }, { b := true }, { o := (tupV [(.at 3 [0]), (.at 3 [0])]) }, { raise := some (errV "OSError" 1) }, {}, { raise := some (errV "OSError" 0) }] }
/-- `NamedTemporaryFile`: the file stays open after an exception -/
theorem NamedTemporaryFile_wrong2 : Refuted (named_only tW) (fun a => named (skip "_.close()" tW) a.1 a.2.1 a.2.2) :=
  bad named_only tW, (⟨(.at 3 [2]), (.at 3 [3]), (.at 3 [0]), (.at 3 [0]), (.at 3 [4]), (.at 3 [5]), (.at 3 [4]), (.at 3 [1])⟩, (.at 3 [5]), (.at 3 [2])), { tape := [{ o := (tupV [(.at 3 [4]), (.at 3 [5]), (.at 3 [3]), (.at 4 [98, 121, 116, 101, 115])]) }, { o := (.at 3 [0]) }, {}, { b := true }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { raise := some (errV "ValueError" 0) }, { o := (.at 3 [0]) }] }
/-- `NamedTemporaryFile`: the opposite of `_os.name == 'nt'` -/
theorem NamedTemporaryFile_wrong3 : Refuted (named_only tW) (fun a => named (deny "_os.name == 'nt'" tW) a.1 a.2.1 a.2.2) :=
  bad named_only tW, (⟨(.at 3 [2]), (.at 3 [5]), (.at 3 [2]), (.at 3 [2]), (.at 3 [4]), (.at 3 [1]), (.at 3 [0]), (.at 3 [5])⟩, (.at 3 [1]), (.at 3 [5])), { tape := [{ o := (tupV [(.at 3 [0]), (.at 3 [2]), (.at 3 [3]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [2]) }, { b := true }, { raise := some (errV "OSError" 2) }] }
/-- `NamedTemporaryFile`: `getattr(_, 'buffer', _)` in place of `getattr(_, 'raw', _)` -/
theorem NamedTemporaryFile_wrong4 : Refuted (named_only tW) (fun a => named (swap "getattr(_, 'raw', _)" "getattr(_, 'buffer', _)" tW) a.1 a.2.1 a.2.2) :=
  bad named_only tW, (⟨(.at 3 [4]), (.at 3 [1]), (.at 3 [2]), (.at 3 [4]), (.at 3 [3]), (.at 3 [4]), (.at 3 [1]), (.at 3 [2])⟩, (.at 3 [0]), (.at 3 [0])), { tape := [{ o := (tupV [(.at 3 [1]), (.at 3 [5]), (.at 3 [4]), (.at 4 [98, 121, 116, 101, 115])]) }, { o := (.at 3 [2]) }, {}, { b := true }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }] }
/-- `NamedTemporaryFile`: the opposite of `_ in _` -/
theorem NamedTemporaryFile_wrong5 : Refuted (named_only tW) (fun a => named (deny "_ in _" tW) a.1 a.2.1 a.2.2) :=
  bad named_only tW, (⟨(.at 3 [3]), (.at 3 [5]), (.at 3 [0]), (.at 3 [2]), (.at 3 [3]), (.at 3 [4]), (.at 3 [0]), (.at 3 [3])⟩, (.at 3 [0]), (.at 3 [4])), { tape := [{ o := (tupV [(.at 3 [1]), (.at 3 [1]), (.at 3 [1]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [5]) }, {}, {}, { raise := some (errV "OSError" 0) }] }
/-- `NamedTemporaryFile`: the raw file does not get the name -/
theorem NamedTemporaryFile_wrong6 : Refuted (named_only tW) (fun a => named (skip "name" tW) a.1 a.2.1 a.2.2) :=
  bad named_only tW, (⟨(.at 3 [4]), (.at 3 [1]), (.at 3 [2]), (.at 3 [4]), (.at 3 [3]), (.at 3 [4]), (.at 3 [1]), (.at 3 [2])⟩, (.at 3 [0]), (.at 3 [0])), { tape := [{ o := (tupV [(.at 3 [1]), (.at 3 [5]), (.at 3 [4]), (.at 4 [98, 121, 116, 101, 115])]) }, { o := (.at 3 [2]) }, {}, { b := true }, {}, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [0]) }, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }] }
/-- `NamedTemporaryFile`: None is an object as any other -/
theorem NamedTemporaryFile_wrong7 : Refuted (named_only tW) (fun a => named (noNone tW) a.1 a.2.1 a.2.2) :=
  bad named_only tW, (⟨(.at 3 [4]), (.at 3 [2]), (.at 3 [5]), (.at 3 [3]), (.at 3 [0]), (.at 3 [5]), (.at 3 [2]), (.at 3 [4])⟩, (.at 3 [0]), (.at 3 [3])), { tape := [{ o := (tupV [(.at 3 [4]), (.at 3 [1]), (.at 3 [5]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [3]) }, {}, { b := true }, {}, { raise := some (errV "ValueError" 0) }] }
/-- `NamedTemporaryFile`: `_os.O_TMPFILE` in place of `_os.O_TEMPORARY` -/
theorem NamedTemporaryFile_wrong8 : Refuted (named_only tW) (fun a => named (swap "_os.O_TEMPORARY" "_os.O_TMPFILE" tW) a.1 a.2.1 a.2.2) :=
  bad named_only tW, (⟨(.at 3 [5]), (.at 3 [1]), (.at 3 [0]), (.at 3 [1]), (.at 3 [1]), (.at 3 [2]), (.at 3 [4]), (.at 3 [2])⟩, (.at 3 [4]), (.at 3 [1])), { tape := [{ o := (tupV [(.at 3 [5]), (.at 3 [1]), (.at 3 [3]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [1]) }, { b := true }, { b := true }, { b := true }, { raise := some (errV "OSError" 0) }] }
/-- `TemporaryFile`: no `except IsADirectoryError` -/
theorem TemporaryFile_wrong1 : Refuted (temp_only tW) (fun a => temporaryFile (lose "IsADirectoryError" tW) a) :=
  bad temp_only tW, ⟨(.at 3 [3]), (.at 3 [5]), (.at 3 [1]), (.at 3 [0]), (.at 3 [1]), (.at 3 [5]), (.at 3 [3]), (.at 3 [4])⟩, { tape := [{ b := true }, { o := (tupV [(.at 3 [4]), (.at 3 [4]), (.at 3 [5]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [3]) }, { o := (.at 1 [1]) }, { b := true }, { raise := some (errV "IsADirectoryError" 0) }, {}, { b := true }, { raise := some (errV "OSError" 2) }] }
/-- `TemporaryFile`: no `except OSError` -/
theorem TemporaryFile_wrong2 : Refuted (temp_only tW) (fun a => temporaryFile (lose "OSError" tW) a) :=
  bad temp_only tW, ⟨(.at 3 [3]), (.at 3 [4]), (.at 3 [3]), (.at 3 [4]), (.at 3 [0]), (.at 3 [0]), (.at 3 [1]), (.at 3 [4])⟩, { tape := [{ b := true }, { o := (tupV [(.at 3 [0]), (.at 3 [1]), (.at 3 [4]), (.at 4 [98, 121, 116, 101, 115])]) }, { o := (.at 3 [1]) }, { o := (.at 1 [1]) }, { raise := some (errV "OSError" 2) }, { raise := some (errV "KeyboardInterrupt" 0) }] }
/-- `TemporaryFile`: without `_O_TMPFILE_WORKS = False` -/
theorem TemporaryFile_wrong3 : Refuted (temp_only tW) (fun a => temporaryFile (skip "_O_TMPFILE_WORKS = False" tW) a) :=
  bad temp_only tW, ⟨(.at 3 [3]), (.at 3 [5]), (.at 3 [1]), (.at 3 [0]), (.at 3 [1]), (.at 3 [5]), (.at 3 [3]), (.at 3 [4])⟩, { tape := [{ b := true }, { o := (tupV [(.at 3 [4]), (.at 3 [4]), (.at 3 [5]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [3]) }, { o := (.at 1 [1]) }, { b := true }, { raise := some (errV "IsADirectoryError" 0) }, {}, { b := true }, { raise := some (errV "OSError" 2) }] }
/-- `TemporaryFile`: the file keeps its name -/
theorem TemporaryFile_wrong4 : Refuted (temp_only tW) (fun a => temporaryFile (skip "_os.unlink(_)" tW) a) :=
  bad temp_only tW, ⟨(.at 3 [0]), (.at 3 [3]), (.at 3 [2]), (.at 3 [2]), (.at 3 [1]), (.at 3 [1]), (.at 3 [4]), (.at 3 [1])⟩, { tape := [{ b := true }, { o := (tupV [(.at 3 [4]), (.at 3 [4]), (.at 3 [1]), (.at 4 [98, 121, 116, 101, 115])]) }, { o := (.at 3 [2]) }, { o := (.at 1 [0]) }, { b := true }, { o := (tupV [(.at 3 [5]), (.at 3 [3])]) }, { raise := some (errV "OSError" 2) }, { o := (.at 3 [0]) }] }
/-- `TemporaryFile`: the descriptor stays open -/
theorem TemporaryFile_wrong5 : Refuted (temp_only tW) (fun a => temporaryFile (skip "_os.close(_)" tW) a) :=
  bad temp_only tW, ⟨(.at 3 [0]), (.at 3 [3]), (.at 3 [2]), (.at 3 [2]), (.at 3 [1]), (.at 3 [1]), (.at 3 [4]), (.at 3 [1])⟩, { tape := [{ b := true }, { o := (tupV [(.at 3 [4]), (.at 3 [4]), (.at 3 [1]), (.at 4 [98, 121, 116, 101, 115])]) }, { o := (.at 3 [2]) }, { o := (.at 1 [0]) }, { b := true }, { o := (tupV [(.at 3 [5]), (.at 3 [3])]) }, { raise := some (errV "OSError" 2) }, { o := (.at 3 [0]) }] }
/-- `TemporaryFile`: the opposite of every truth -/
theorem TemporaryFile_wrong6 : Refuted (temp_only tW) (fun a => temporaryFile (denyAll tW) a) :=
  bad temp_only tW, ⟨(.at 3 [3]), (.at 3 [1]), (.at 3 [4]), (.at 3 [1]), (.at 3 [5]), (.at 3 [5]), (.at 3 [1]), (.at 3 [4])⟩, { tape := [{}, { o := (.at 3 [3]) }, { o := (tupV [(.at 3 [3]), (.at 3 [1]), (.at 3 [5]), (.at 4 [98, 121, 116, 101, 115])]) }, { o := (.at 3 [2]) }, { o := (.at 1 [0]) }, { raise := some (errV "OSError" 2) }] }
/-- `TemporaryFile`: the raw file does not get the descriptor -/
theorem TemporaryFile_wrong7 : Refuted (temp_only tW) (fun a => temporaryFile (skip "name" tW) a) :=
  bad temp_only tW, ⟨(.at 3 [0]), (.at 3 [0]), (.at 3 [5]), (.at 3 [3]), (.at 3 [1]), (.at 3 [5]), (.at 3 [0]), (.at 3 [5])⟩, { tape := [{ b := true }, { o := (tupV [(.at 3 [3]), (.at 3 [4]), (.at 3 [5]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [4]) }, { o := (.at 1 [0]) }, {}, { o := (.at 3 [2]) }, { o := (.at 3 [4]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }] }
/-- `TemporaryFile`: 438 in place of 384 -/
theorem TemporaryFile_wrong8 : Refuted (temp_only tW) (fun a => temporaryFile (int' 384 438 tW) a) :=
  bad temp_only tW, ⟨(.at 3 [1]), (.at 3 [0]), (.at 3 [2]), (.at 3 [4]), (.at 3 [5]), (.at 3 [1]), (.at 3 [4]), (.at 3 [3])⟩, { tape := [{ b := true }, { o := (tupV [(.at 3 [1]), (.at 3 [2]), (.at 3 [0]), (.at 4 [115, 116, 114])]) }, { o := (.at 3 [3]) }, { o := (.at 1 [1]) }, { b := true }, { o := (.at 3 [1]) }, { o := (.at 3 [3]) }, { o := (.at 3 [4]) }, { o := (.at 3 [4]) }, { o := (.at 3 [1]) }, { o := (.at 3 [0]) }, { o := (.at 3 [5]) }, { o := (.at 3 [3]) }, { o := (.at 3 [5]) }, { o := (.at 3 [5]) }, { o := (.at 3 [4]) }, { o := (.at 3 [2]) }, { o := (.at 3 [5]) }] }
end PyLean.TextLibs.Tf
