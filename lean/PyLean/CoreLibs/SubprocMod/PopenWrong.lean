import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.PopenSpec
import PyLean.CoreLibs.SubprocMod.PopenWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `Popen.__repr__` that cuts the text at 80 characters -/
theorem popenRepr_wrong1 : Refuted (popenRepr_only pW) (popenRepr_w1 pW) :=
  bad (popenRepr_only pW), (ob 4), { tape := [ok (ob 1), ok (ob 4), txt "bbbbbbbbbbbbbbbbbbbb", ok (ob 1), txt "bbbbbbbbbbbbbbbbbbbb", ok (ob 2), txt "bbbbbbbbbbbbbbbbbbbb"] }
/-- A `Popen.__repr__` that forgets the end of a long text -/
theorem popenRepr_wrong2 : Refuted (popenRepr_only pW) (popenRepr_w2 pW) :=
  bad (popenRepr_only pW), (ob 4), { tape := [ok (ob 1), ok (ob 4), txt "bbbbbbbbbbbbbbbbbbbb", ok (ob 1), txt "bbbbbbbbbbbbbbbbbbbb", ok (ob 2), txt "bbbbbbbbbbbbbbbbbbbb"] }
/-- A `Popen.__repr__` that writes the text of the arguments -/
theorem popenRepr_wrong3 : Refuted (popenRepr_only pW) (popenRepr_w3 pW) :=
  bad (popenRepr_only pW), (ob 1), { tape := [ok (ob 2), ok (ob 1), txt "", ok (ob 0), txt "", ok (ob 2), txt ""] }
/-- A `Popen.__repr__` that does not read the attribute `returncode`, as if the object itself were it -/
theorem popenRepr_wrong4 : Refuted (popenRepr_only pW) (popenRepr (skip1 "returncode" pW)) :=
  bad (popenRepr_only pW), (ob 1), { tape := [ok (ob 2), ok (ob 1), txt "", ok (ob 0), txt "", ok (ob 2), txt ""] }
/-- A `Popen.universal_newlines` that gives an attribute of its own name, which nobody sets -/
theorem universalNewlines_wrong1 : Refuted (universalNewlines_only pW) (universalNewlines_w1 pW) :=
  bad (universalNewlines_only pW), (ob 0), { tape := [ok (ob 4)] }
/-- A `Popen.universal_newlines` that gives `encoding` -/
theorem universalNewlines_wrong2 : Refuted (universalNewlines_only pW) (universalNewlines_w2 pW) :=
  bad (universalNewlines_only pW), (ob 0), { tape := [ok (ob 4)] }
/-- A `Popen.universal_newlines` that does not read the attribute `text_mode`, as if the object itself were it -/
theorem universalNewlines_wrong3 : Refuted (universalNewlines_only pW) (universalNewlines (skip1 "text_mode" pW)) :=
  bad (universalNewlines_only pW), (ob 0), { tape := [ok (ob 4)] }
/-- A `Popen.universal_newlines=` that stores the value itself -/
theorem universalNewlinesSet_wrong1 : Refuted (universalNewlinesSet_only pW) (universalNewlinesSet_w1 pW) :=
  bad (universalNewlinesSet_only pW), ((ob 5), (.int 0)), { tape := [ok (ob 1)] }
/-- A `Popen.universal_newlines=` that stores the opposite -/
theorem universalNewlinesSet_wrong2 : Refuted (universalNewlinesSet_only pW) (universalNewlinesSet_w2 pW) :=
  bad (universalNewlinesSet_only pW), ((ob 5), (.int 0)), { tape := [ok (ob 1)] }
/-- A `Popen.universal_newlines=` that does not have the step `text_mode`, as if it gave None, no or 0 -/
theorem universalNewlinesSet_wrong3 : Refuted (universalNewlinesSet_only pW) (universalNewlinesSet (skip "text_mode" pW)) :=
  bad (universalNewlinesSet_only pW), ((ob 5), (.int 0)), { tape := [ok (ob 1)] }
/-- A `Popen._translate_newlines` that calls itself -/
theorem popenTranslate_wrong1 : Refuted (popenTranslate_only pW) (popenTranslate_w1 pW) :=
  bad (popenTranslate_only pW), ((ob 4), (ob 2), (ob 1), (ob 2)), { tape := [ok (ob 0)] }
/-- A `Popen._translate_newlines` that exchanges the encoding and the errors -/
theorem popenTranslate_wrong2 : Refuted (popenTranslate_only pW) (popenTranslate_w2 pW) :=
  bad (popenTranslate_only pW), ((ob 4), (ob 2), (ob 1), (ob 2)), { tape := [ok (ob 0)] }
/-- A `Popen._translate_newlines` that does not have the step `_translate_newlines(_, _, _)`, as if it gave None, no or 0 -/
theorem popenTranslate_wrong3 : Refuted (popenTranslate_only pW) (popenTranslate (skip "_translate_newlines(_, _, _)" pW)) :=
  bad (popenTranslate_only pW), ((ob 4), (ob 2), (ob 1), (ob 2)), { tape := [ok (ob 0)] }
/-- A `Popen.__enter__` that gives None -/
theorem popenEnter_wrong1 : Refuted (popenEnter_only pW) (popenEnter_w1 pW) :=
  bad (popenEnter_only pW), (ob 1), { tape := [] }
/-- A `Popen.__exit__` that waits without an end after a KeyboardInterrupt too -/
theorem popenExit_wrong1 : Refuted (popenExit_only pW) (popenExit_w1 pW) :=
  bad (popenExit_only pW), ((ob 3), (.at 0 []), (ob 2), (ob 1)), { tape := [ok (ob 3), no, ok (ob 1), no, ok (ob 1), no, no, ok (ob 2)] }
/-- A `Popen.__exit__` that waits before it closes `stdin`, so that a child that reads it never ends -/
theorem popenExit_wrong2 : Refuted (popenExit_only pW) (popenExit_w2 pW) :=
  bad (popenExit_only pW), ((ob 3), (.at 0 []), (ob 2), (ob 1)), { tape := [ok (ob 3), no, ok (ob 1), no, ok (ob 1), no, no, ok (ob 2)] }
/-- A `Popen.__exit__` that leaves `stderr` open -/
theorem popenExit_wrong3 : Refuted (popenExit_only pW) (popenExit_w3 pW) :=
  bad (popenExit_only pW), ((ob 1), (.at 0 []), (ob 5), (ob 2)), { tape := [ok (ob 0), no, err "OSError" 0] }
/-- A `Popen.__exit__` that does not set the time to 0 -/
theorem popenExit_wrong4 : Refuted (popenExit_only pW) (popenExit_w4 pW) :=
  bad (popenExit_only pW), ((ob 3), (.at 0 []), (ob 4), (ob 0)), { tape := [ok (ob 2), no, ok (ob 4), no, ok (ob 1), no, yes, ok (.int 0), ok (ob 3)] }
/-- A `Popen.__exit__` that does not read the attribute `stdout`, as if the object itself were it -/
theorem popenExit_wrong5 : Refuted (popenExit_only pW) (popenExit (skip1 "stdout" pW)) :=
  bad (popenExit_only pW), ((ob 2), (.at 0 []), (ob 1), (ob 5)), { tape := [err "OSError" 2] }
/-- A `Popen.__del__` that does not ask again whether the child has ended, so that one that has is kept -/
theorem popenDel_wrong1 : Refuted (popenDel_only pW) (popenDel_w1 pW) :=
  bad (popenDel_only pW), ((ob 3), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 3), yes, ok (.int 0), ok (ob 5), ok (.int 0)] }
/-- A `Popen.__del__` that forgets a child that still runs -/
theorem popenDel_wrong2 : Refuted (popenDel_only pW) (popenDel_w2 pW) :=
  bad (popenDel_only pW), ((ob 5), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 0), yes, ok (.int 0), ok (ob 3), ok (.at 0 []), ok (ob 1), ok (ob 3)] }
/-- A `Popen.__del__` that warns also about a child that has ended -/
theorem popenDel_wrong3 : Refuted (popenDel_only pW) (popenDel_w3 pW) :=
  bad (popenDel_only pW), ((ob 3), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 3), yes, ok (.int 0), ok (ob 5), ok (.int 0)] }
/-- A `Popen.__del__` that does not have the step `_._internal_poll(_deadstate=_)`, as if it gave None, no or 0 -/
theorem popenDel_wrong4 : Refuted (popenDel_only pW) (popenDel (skip "_._internal_poll(_deadstate=_)" pW)) :=
  bad (popenDel_only pW), ((ob 3), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 3), yes, ok (.int 0), ok (ob 5), ok (.int 0)] }
/-- A `Popen._get_devnull` that opens it each time, so that the first one is never closed -/
theorem getDevnull_wrong1 : Refuted (getDevnull_only pW) (getDevnull_w1 pW) :=
  bad (getDevnull_only pW), (ob 4), { tape := [yes, ok (ob 0)] }
/-- A `Popen._get_devnull` that opens it only for reading, so that the child cannot write to it -/
theorem getDevnull_wrong2 : Refuted (getDevnull_only pW) (getDevnull_w2 pW) :=
  bad (getDevnull_only pW), (ob 4), { tape := [no, ok (ob 1), ok (ob 5), ok (ob 2)] }
/-- A `Popen._get_devnull` that does not have the step `hasattr(_, '_devnull')`, as if it gave None, no or 0 -/
theorem getDevnull_wrong3 : Refuted (getDevnull_only pW) (getDevnull (skip "hasattr(_, '_devnull')" pW)) :=
  bad (getDevnull_only pW), (ob 4), { tape := [yes, ok (ob 0)] }
/-- A `Popen._stdin_write` that lets the BrokenPipeError of a child that does not read go on -/
theorem stdinWrite_wrong1 : Refuted (stdinWrite_only pW) (stdinWrite_w1 pW) :=
  bad (stdinWrite_only pW), ((ob 0), (ob 5)), { tape := [no, err "BrokenPipeError" 1] }
/-- A `Popen._stdin_write` that leaves the pipe open, so that the child waits for more -/
theorem stdinWrite_wrong2 : Refuted (stdinWrite_only pW) (stdinWrite_w2 pW) :=
  bad (stdinWrite_only pW), ((ob 4), (ob 3)), { tape := [no, ok (ob 1), ok (ob 3)] }
/-- A `Popen._stdin_write` that ignores every OSError -/
theorem stdinWrite_wrong3 : Refuted (stdinWrite_only pW) (stdinWrite_w3 pW) :=
  bad (stdinWrite_only pW), ((ob 0), (ob 5)), { tape := [yes, err "OSError" 0, ok (ob 5), no] }
/-- A `Popen._stdin_write` that does not have the step `_.write(_)`, as if it gave None, no or 0 -/
theorem stdinWrite_wrong4 : Refuted (stdinWrite_only pW) (stdinWrite (skip "_.write(_)" pW)) :=
  bad (stdinWrite_only pW), ((ob 0), (ob 2)), { tape := [yes, ok (ob 3), ok (ob 0), ok (ob 1), ok (ob 3)] }
/-- A `Popen.communicate` that waits for the child without the timeout after the pipes are closed -/
theorem popenCommunicate_wrong1 : Refuted (popenCommunicate_only pW) (popenCommunicate_w1 pW) :=
  bad (popenCommunicate_only pW), ((ob 2), (some (.at 0 [])), (some (.int 5))), { tape := [ok (.at 1 [1]), ok (.int 3), ok (tupV [(ob 4), (ob 3)]), ok (ob 4), ok (ob 2), ok (ob 4)] }
/-- A `Popen.communicate` that notes only a communication without an exception as started -/
theorem popenCommunicate_wrong2 : Refuted (popenCommunicate_only pW) (popenCommunicate_w2 pW) :=
  bad (popenCommunicate_only pW), ((ob 3), (some (ob 0)), (some (.int 5))), { tape := [ok (.at 1 [0]), ok (.int 3), ok (ob 5), ok (tupV [(ob 2)]), ok (ob 3)] }
/-- A `Popen.communicate` that reads one pipe to its end although there are two -/
theorem popenCommunicate_wrong3 : Refuted (popenCommunicate_only pW) (popenCommunicate_w3 pW) :=
  bad (popenCommunicate_only pW), ((ob 3), (some (tx "a")), (some (.at 0 []))), { tape := [ok (.at 1 [0]), ok (.at 1 [0]), ok (.at 0 []), ok (ob 3), ok (ob 3), no, no, ok (ob 3), ok (tupV [(ob 5)]), ok (ob 3)] }
/-- A `Popen.communicate` that reports what remained as the timeout -/
theorem popenCommunicate_wrong4 : Refuted (popenCommunicate_only pW) (popenCommunicate_w4 pW) :=
  bad (popenCommunicate_only pW), ((ob 5), (some (ob 4)), (some (.int 5))), { tape := [ok (.at 1 [0]), ok (.int 3), ok (tupV [(ob 4), (ob 1)]), ok (ob 0), err "TimeoutExpired" 2, ok (ob 3)] }
/-- A `Popen.communicate` that goes on with new input after a timeout -/
theorem popenCommunicate_wrong5 : Refuted (popenCommunicate_only pW) (popenCommunicate_w5 pW) :=
  bad (popenCommunicate_only pW), ((ob 0), (some (tx "a")), (some (.int 5))), { tape := [ok (.at 1 [1])] }
/-- A `Popen.communicate` that does not have the step `_.wait()`, as if it gave None, no or 0 -/
theorem popenCommunicate_wrong6 : Refuted (popenCommunicate_only pW) (popenCommunicate (skip "_.wait()" pW)) :=
  bad (popenCommunicate_only pW), ((ob 5), (some (tx "")), (some (.at 0 []))), { tape := [ok (.at 1 [0]), ok (.at 1 [0]), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (ob 1), yes, ok (ob 3), ok (ob 2)] }
/-- A `Popen.poll` that gives `returncode` without asking -/
theorem popenPoll_wrong1 : Refuted (popenPoll_only pW) (popenPoll_w1 pW) :=
  bad (popenPoll_only pW), (ob 1), { tape := [ok (.int 0)] }
/-- A `Popen.poll` that gives the status `None` as 0 -/
theorem popenPoll_wrong2 : Refuted (popenPoll_only pW) (popenPoll_w2 pW) :=
  bad (popenPoll_only pW), (ob 2), { tape := [ok (.at 0 [])] }
/-- A `Popen.poll` that does not have the step `_._internal_poll()`, as if it gave None, no or 0 -/
theorem popenPoll_wrong3 : Refuted (popenPoll_only pW) (popenPoll (skip "_._internal_poll()" pW)) :=
  bad (popenPoll_only pW), (ob 1), { tape := [ok (.int 0)] }
/-- A `Popen._check_timeout` that loses the output that was read before the timeout -/
theorem checkTimeout_wrong1 : Refuted (checkTimeout_only pW) (checkTimeout_w1 pW) :=
  bad (checkTimeout_only pW), ((ob 1), (.int 5), (.at 0 []), (ob 4), (.at 0 []), (some (.at 1 [1]))), { tape := [ok (ob 5), yes, ok (ob 3)] }
/-- A `Popen._check_timeout` that names the end time in place of the timeout -/
theorem checkTimeout_wrong2 : Refuted (checkTimeout_only pW) (checkTimeout_w2 pW) :=
  bad (checkTimeout_only pW), ((ob 2), (.int 5), (.at 0 []), (.at 0 []), (.at 0 []), (some (.at 1 [1]))), { tape := [ok (ob 2)] }
/-- A `Popen._check_timeout` that looks at the clock although it is told not to -/
theorem checkTimeout_wrong3 : Refuted (checkTimeout_only pW) (checkTimeout_w3 pW) :=
  bad (checkTimeout_only pW), ((ob 2), (.int 5), (.at 0 []), (.at 0 []), (.at 0 []), (some (.at 1 [1]))), { tape := [ok (ob 2)] }
/-- A `Popen._check_timeout` that does not have the step `_time()`, as if it gave None, no or 0 -/
theorem checkTimeout_wrong4 : Refuted (checkTimeout_only pW) (checkTimeout (skip "_time()" pW)) :=
  bad (checkTimeout_only pW), ((ob 5), (.int 5), (.at 0 []), (.at 0 []), (.at 0 []), (some (.at 1 [0]))), { tape := [ok (.int 5)] }
/-- A `Popen.wait` that gives the status after a KeyboardInterrupt as if nothing had been -/
theorem popenWait_wrong1 : Refuted (popenWait_only pW) (popenWait_w1 pW) :=
  bad (popenWait_only pW), ((ob 0), (some (.at 0 []))), { tape := [err "KeyboardInterrupt" 2, ok (ob 0), ok (ob 0), ok (ob 1)] }
/-- A `Popen.wait` that does not wait again -/
theorem popenWait_wrong2 : Refuted (popenWait_only pW) (popenWait_w2 pW) :=
  bad (popenWait_only pW), ((ob 0), (some (.at 0 []))), { tape := [err "KeyboardInterrupt" 2, ok (ob 0), ok (ob 0), ok (ob 1)] }
/-- A `Popen.wait` that waits as often as there is a KeyboardInterrupt, as `_sigint_wait_secs` stays -/
theorem popenWait_wrong3 : Refuted (popenWait_only pW) (popenWait_w3 pW) :=
  bad (popenWait_only pW), ((ob 0), (some (.at 0 []))), { tape := [err "KeyboardInterrupt" 2, ok (ob 0), ok (ob 0), ok (ob 1)] }
/-- A `Popen.wait` that does not have the step `_._wait(timeout=_)`, as if it gave None, no or 0 -/
theorem popenWait_wrong4 : Refuted (popenWait_only pW) (popenWait (skip "_._wait(timeout=_)" pW)) :=
  bad (popenWait_only pW), ((ob 0), (some (.at 0 []))), { tape := [ok (ob 5)] }
/-- A `Popen._close_pipe_fds` that closes `_devnull` twice, if it is the child's end of a pipe -/
theorem closePipeFds_wrong1 : Refuted (closePipeFds_only pW) (closePipeFds_w1 pW) :=
  bad (closePipeFds_only pW), ((ob 4), (.int 4), (.int (-1)), (.int 3), (.int 5), (.int (-1)), (.int 5)), { tape := [ok (.at 0 []), ok (ob 3), ok (ob 2), no, ok (ob 5), ok (ob 1)] }
/-- A `Popen._close_pipe_fds` that closes a descriptor that was given to it -/
theorem closePipeFds_wrong2 : Refuted (closePipeFds_only pW) (closePipeFds_w2 pW) :=
  bad (closePipeFds_only pW), ((ob 2), (.int 4), (.int (-1)), (.int 5), (.int (-1)), (.int 5), (.int (-1))), { tape := [ok (.at 0 []), ok (ob 0), ok (ob 2), ok (ob 0), ok (ob 3)] }
/-- A `Popen._close_pipe_fds` that does not note that they are closed -/
theorem closePipeFds_wrong3 : Refuted (closePipeFds_only pW) (closePipeFds_w3 pW) :=
  bad (closePipeFds_only pW), ((ob 2), (.int 4), (.int (-1)), (.int 5), (.int (-1)), (.int 5), (.int (-1))), { tape := [ok (.at 0 []), ok (ob 0), ok (ob 2), ok (ob 0), ok (ob 3)] }
/-- A `Popen._close_pipe_fds` that closes the own ends of the outputs -/
theorem closePipeFds_wrong4 : Refuted (closePipeFds_only pW) (closePipeFds_w4 pW) :=
  bad (closePipeFds_only pW), ((ob 4), (.int (-1)), (.int 3), (ob 4), (.int (-1)), (.int (-1)), (.int 5)), { tape := [ok (.at 0 []), ok (ob 3), ok (ob 5), ok (ob 3), ok (ob 4)] }
/-- A `Popen._close_pipe_fds` that does not have the step `getattr(_, '_devnull', _)`, as if it gave None, no or 0 -/
theorem closePipeFds_wrong5 : Refuted (closePipeFds_only pW) (closePipeFds (skip "getattr(_, '_devnull', _)" pW)) :=
  bad (closePipeFds_only pW), ((ob 2), (.int 4), (.int (-1)), (.int 3), (.int 3), (.int 3), (.int 5)), { tape := [err "OSError" 1] }
/-- A `Popen._on_error_fd_closer` that stops at the first descriptor that cannot be closed -/
theorem onErrorCloser_wrong1 : Refuted (onErrorCloser_only pW 9) (onErrorCloser_w1 pW 9) :=
  bad (onErrorCloser_only pW 9), (ob 2), { tape := [ok (ob 2), err "OSError" 2, no, ok (ob 4), item (ob 3), err "OSError" 0, item (ob 5), ok (ob 0), {}] }
/-- A `Popen._on_error_fd_closer` that keeps the attribute `_devnull`, so that `__init__` closes it again -/
theorem onErrorCloser_wrong2 : Refuted (onErrorCloser_only pW 9) (onErrorCloser_w2 pW 9) :=
  bad (onErrorCloser_only pW 9), (ob 5), { tape := [ok (ob 2), err "OSError" 0, yes, ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 0), {}] }
/-- A `Popen._on_error_fd_closer` that swallows the exception -/
theorem onErrorCloser_wrong3 : Refuted (onErrorCloser_only pW 9) (onErrorCloser_w3 pW 9) :=
  bad (onErrorCloser_only pW 9), (ob 5), { tape := [ok (ob 1), err "OSError" 2, no, ok (ob 5), {}] }
/-- A `Popen._on_error_fd_closer` that does not have the step `[]`, as if it gave None, no or 0 -/
theorem onErrorCloser_wrong4 : Refuted (onErrorCloser_only pW 9) (onErrorCloser (skip "[]" pW) 9) :=
  bad (onErrorCloser_only pW 9), (ob 1), { tape := [ok (ob 3), ok (ob 5)] }
end PyLean.CoreLibs.SubprocMod
