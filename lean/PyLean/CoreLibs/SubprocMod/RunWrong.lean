import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.RunSpec
import PyLean.CoreLibs.SubprocMod.RunWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `CalledProcessError.__init__` that stores the output as `stdout`, which the setter would take, too -/
theorem errInit_wrong1 : Refuted (errInit_only pW) (errInit_w1 pW) :=
  bad (errInit_only pW), ((ob 2), (ob 4), (ob 4), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 2), ok (ob 5), ok (ob 3), ok (ob 5)] }
/-- A `CalledProcessError.__init__` that exchanges output and stderr -/
theorem errInit_wrong2 : Refuted (errInit_only pW) (errInit_w2 pW) :=
  bad (errInit_only pW), ((ob 1), (ob 0), (ob 2), (some (ob 0)), (some (.at 0 []))), { tape := [ok (ob 3), ok (ob 4), ok (ob 3), ok (ob 1)] }
/-- A `CalledProcessError.__init__` that does not have the step `returncode`, as if it gave None, no or 0 -/
theorem errInit_wrong3 : Refuted (errInit_only pW) (errInit (skip "returncode" pW)) :=
  bad (errInit_only pW), ((ob 2), (ob 2), (ob 1), (some (.at 0 [])), (some (ob 4))), { tape := [err "OSError" 0] }
/-- A `CalledProcessError.__str__` that takes an exit status of 0 for a signal too -/
theorem errStr_wrong1 : Refuted (errStr_only pW) (errStr_w1 pW) :=
  bad (errStr_only pW), (ob 3), { tape := [ok (.int 1), yes, ok (.int 0), ok (ob 2), txt "", ok (.int 0)] }
/-- A `CalledProcessError.__str__` that lets the ValueError of an unknown signal go on -/
theorem errStr_wrong2 : Refuted (errStr_only pW) (errStr_w2 pW) :=
  bad (errStr_only pW), (ob 0), { tape := [ok (.int (-15)), yes, ok (.int (-9)), err "ValueError" 0, ok (ob 2), ok (.int 0), txt "it's"] }
/-- A `CalledProcessError.__str__` that writes the number with its sign -/
theorem errStr_wrong3 : Refuted (errStr_only pW) (errStr_w3 pW) :=
  bad (errStr_only pW), (ob 3), { tape := [ok (.int (-9)), yes, ok (ob 4), yes, ok (ob 5), err "ValueError" 0, ok (ob 4), ok (.int (-15)), txt "a"] }
/-- A `CalledProcessError.__str__` that does not have the step `-_`, as if it gave None, no or 0 -/
theorem errStr_wrong4 : Refuted (errStr_only pW) (errStr (skip "-_" pW)) :=
  bad (errStr_only pW), (ob 1), { tape := [ok (.int 0), yes, ok (.int (-9)), ok (ob 4), txt "", ok (.int 1), ok (ob 4), txt "a"] }
/-- A `CalledProcessError.stdout` that gives `stderr` -/
theorem errStdout_wrong1 : Refuted (errStdout_only pW) (errStdout_w1 pW) :=
  bad (errStdout_only pW), (ob 5), { tape := [ok (ob 2)] }
/-- A `CalledProcessError.stdout` that looks for an attribute `_stdout` -/
theorem errStdout_wrong2 : Refuted (errStdout_only pW) (errStdout_w2 pW) :=
  bad (errStdout_only pW), (ob 5), { tape := [ok (ob 2)] }
/-- A `CalledProcessError.stdout` that does not read the attribute `output`, as if the object itself were it -/
theorem errStdout_wrong3 : Refuted (errStdout_only pW) (errStdout (skip1 "output" pW)) :=
  bad (errStdout_only pW), (ob 5), { tape := [ok (ob 2)] }
/-- A `CalledProcessError.stdout=` that stores it as `stderr` -/
theorem errStdoutSet_wrong1 : Refuted (errStdoutSet_only pW) (errStdoutSet_w1 pW) :=
  bad (errStdoutSet_only pW), ((ob 5), (ob 1)), { tape := [ok (ob 3)] }
/-- A `CalledProcessError.stdout=` that sets the output to None -/
theorem errStdoutSet_wrong2 : Refuted (errStdoutSet_only pW) (errStdoutSet_w2 pW) :=
  bad (errStdoutSet_only pW), ((ob 5), (ob 1)), { tape := [ok (ob 3)] }
/-- A `CalledProcessError.stdout=` that does not have the step `output`, as if it gave None, no or 0 -/
theorem errStdoutSet_wrong3 : Refuted (errStdoutSet_only pW) (errStdoutSet (skip "output" pW)) :=
  bad (errStdoutSet_only pW), ((ob 5), (ob 1)), { tape := [ok (ob 3)] }
/-- A `TimeoutExpired.__init__` that exchanges cmd and timeout -/
theorem timeInit_wrong1 : Refuted (timeInit_only pW) (timeInit_w1 pW) :=
  bad (timeInit_only pW), ((ob 0), (ob 4), (ob 5), (some (.at 0 [])), (some (.at 0 []))), { tape := [err "OSError" 0] }
/-- A `TimeoutExpired.__init__` that drops the error output -/
theorem timeInit_wrong2 : Refuted (timeInit_only pW) (timeInit_w2 pW) :=
  bad (timeInit_only pW), ((ob 5), (ob 5), (ob 4), (some (.at 0 [])), (some (ob 1))), { tape := [ok (ob 4), ok (ob 2), ok (ob 5), ok (ob 5)] }
/-- A `TimeoutExpired.__init__` that does not have the step `cmd`, as if it gave None, no or 0 -/
theorem timeInit_wrong3 : Refuted (timeInit_only pW) (timeInit (skip "cmd" pW)) :=
  bad (timeInit_only pW), ((ob 0), (ob 4), (ob 5), (some (.at 0 [])), (some (.at 0 []))), { tape := [err "OSError" 0] }
/-- A `TimeoutExpired.__str__` that writes the repr of the command -/
theorem timeStr_wrong1 : Refuted (timeStr_only pW) (timeStr_w1 pW) :=
  bad (timeStr_only pW), (ob 1), { tape := [ok (ob 4), txt "", ok (.int 0)] }
/-- A `TimeoutExpired.__str__` that names the output in place of the timeout -/
theorem timeStr_wrong2 : Refuted (timeStr_only pW) (timeStr_w2 pW) :=
  bad (timeStr_only pW), (ob 1), { tape := [ok (ob 4), txt "", ok (.int 0)] }
/-- A `TimeoutExpired.__str__` that does not read the attribute `cmd`, as if the object itself were it -/
theorem timeStr_wrong3 : Refuted (timeStr_only pW) (timeStr (skip1 "cmd" pW)) :=
  bad (timeStr_only pW), (ob 1), { tape := [ok (ob 4), txt "", ok (.int 0)] }
/-- A `TimeoutExpired.stdout` that gives `stderr` -/
theorem timeStdout_wrong1 : Refuted (timeStdout_only pW) (timeStdout_w1 pW) :=
  bad (timeStdout_only pW), (ob 3), { tape := [ok (ob 1)] }
/-- A `TimeoutExpired.stdout` that looks for an attribute `_stdout` -/
theorem timeStdout_wrong2 : Refuted (timeStdout_only pW) (timeStdout_w2 pW) :=
  bad (timeStdout_only pW), (ob 3), { tape := [ok (ob 1)] }
/-- A `TimeoutExpired.stdout` that does not read the attribute `output`, as if the object itself were it -/
theorem timeStdout_wrong3 : Refuted (timeStdout_only pW) (timeStdout (skip1 "output" pW)) :=
  bad (timeStdout_only pW), (ob 3), { tape := [ok (ob 1)] }
/-- A `TimeoutExpired.stdout=` that stores it as `stderr` -/
theorem timeStdoutSet_wrong1 : Refuted (timeStdoutSet_only pW) (timeStdoutSet_w1 pW) :=
  bad (timeStdoutSet_only pW), ((ob 1), (ob 1)), { tape := [ok (ob 4)] }
/-- A `TimeoutExpired.stdout=` that sets the output to None -/
theorem timeStdoutSet_wrong2 : Refuted (timeStdoutSet_only pW) (timeStdoutSet_w2 pW) :=
  bad (timeStdoutSet_only pW), ((ob 1), (ob 1)), { tape := [ok (ob 4)] }
/-- A `TimeoutExpired.stdout=` that does not have the step `output`, as if it gave None, no or 0 -/
theorem timeStdoutSet_wrong3 : Refuted (timeStdoutSet_only pW) (timeStdoutSet (skip "output" pW)) :=
  bad (timeStdoutSet_only pW), ((ob 1), (ob 1)), { tape := [ok (ob 4)] }
/-- A `_cleanup` that goes over the list itself, so that a removal skips the next item -/
theorem cleanupActive_wrong1 : Refuted (cleanupActive_only pW 9) (cleanupActive_w1 pW 9) :=
  bad (cleanupActive_only pW 9), (), { tape := [ok (ob 0), ok (.at 0 []), ok (ob 5), ok (ob 4), {}] }
/-- A `_cleanup` that removes those that are still running -/
theorem cleanupActive_wrong2 : Refuted (cleanupActive_only pW 9) (cleanupActive_w2 pW 9) :=
  bad (cleanupActive_only pW 9), (), { tape := [ok (ob 5), ok (.at 0 []), ok (ob 1), ok (ob 3), item (ob 1), ok (.at 0 []), {}] }
/-- A `_cleanup` that lets the ValueError go on when another thread was faster -/
theorem cleanupActive_wrong3 : Refuted (cleanupActive_only pW 9) (cleanupActive_w3 pW 9) :=
  bad (cleanupActive_only pW 9), (), { tape := [ok (ob 2), ok (ob 5), ok (ob 0), ok (ob 0), item (ob 1), ok (ob 1), err "ValueError" 2, err "KeyboardInterrupt" 1] }
/-- A `_cleanup` that does not have the step `_active`, as if it gave None, no or 0 -/
theorem cleanupActive_wrong4 : Refuted (cleanupActive_only pW 9) (cleanupActive (skip "_active" pW) 9) :=
  bad (cleanupActive_only pW 9), (), { tape := [ok (.at 0 [])] }
/-- A `_deadline_remaining` that gives the time since the end -/
theorem deadlineRemaining_wrong1 : Refuted (deadlineRemaining_only pW) (deadlineRemaining_w1 pW) :=
  bad (deadlineRemaining_only pW), (.int 0), { tape := [ok (.int 3)] }
/-- A `_deadline_remaining` that takes no deadline for the time 0 -/
theorem deadlineRemaining_wrong2 : Refuted (deadlineRemaining_only pW) (deadlineRemaining_w2 pW) :=
  bad (deadlineRemaining_only pW), (.at 0 []), { tape := [] }
/-- A `_deadline_remaining` that does not have the step `_time()`, as if it gave None, no or 0 -/
theorem deadlineRemaining_wrong3 : Refuted (deadlineRemaining_only pW) (deadlineRemaining (skip "_time()" pW)) :=
  bad (deadlineRemaining_only pW), (.int 0), { tape := [ok (.int 3)] }
/-- A `_flush_stdin` that ignores every ValueError -/
theorem flushStdin_wrong1 : Refuted (flushStdin_only pW) (flushStdin_w1 pW) :=
  bad (flushStdin_only pW), (ob 0), { tape := [err "ValueError" 1, ok (.at 1 [0])] }
/-- A `_flush_stdin` that lets the BrokenPipeError go on -/
theorem flushStdin_wrong2 : Refuted (flushStdin_only pW) (flushStdin_w2 pW) :=
  bad (flushStdin_only pW), (ob 1), { tape := [err "BrokenPipeError" 0] }
/-- A `_flush_stdin` that does not have the step `_.flush()`, as if it gave None, no or 0 -/
theorem flushStdin_wrong3 : Refuted (flushStdin_only pW) (flushStdin (skip "_.flush()" pW)) :=
  bad (flushStdin_only pW), (ob 4), { tape := [ok (ob 3)] }
/-- A `_make_input_view` that keeps a memoryview as it is, so that its length counts elements -/
theorem makeInputView_wrong1 : Refuted (makeInputView_only pW) (makeInputView_w1 pW) :=
  bad (makeInputView_only pW), (tx "a"), { tape := [yes, ok (ob 4)] }
/-- A `_make_input_view` that makes an empty view of empty data -/
theorem makeInputView_wrong2 : Refuted (makeInputView_only pW) (makeInputView_w2 pW) :=
  bad (makeInputView_only pW), (tx ""), { tape := [] }
/-- A `_make_input_view` that does not have the step `isinstance(_, memoryview)`, as if it gave None, no or 0 -/
theorem makeInputView_wrong3 : Refuted (makeInputView_only pW) (makeInputView (skip "isinstance(_, memoryview)" pW)) :=
  bad (makeInputView_only pW), (tx "a"), { tape := [yes, ok (ob 4)] }
/-- A `_translate_newlines` that replaces `\r` first, so that `\r\n` becomes two lines -/
theorem translate_wrong1 : Refuted (translate_only pW) (translate_w1 pW) :=
  bad (translate_only pW), ((ob 1), (ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 4), ok (ob 5)] }
/-- A `_translate_newlines` that leaves a single `\r` -/
theorem translate_wrong2 : Refuted (translate_only pW) (translate_w2 pW) :=
  bad (translate_only pW), ((ob 1), (ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 4), ok (ob 5)] }
/-- A `_translate_newlines` that does not have the step `_.decode(_, _)`, as if it gave None, no or 0 -/
theorem translate_wrong3 : Refuted (translate_only pW) (translate (skip "_.decode(_, _)" pW)) :=
  bad (translate_only pW), ((ob 1), (ob 2), (ob 1)), { tape := [ok (ob 3), ok (ob 4), ok (ob 5)] }
/-- A `getstatusoutput` that keeps the line feed -/
theorem getStatusOutput_wrong1 : Refuted (getStatusOutput_only pW) (getStatusOutput_w1 pW) :=
  bad (getStatusOutput_only pW), ((ob 2), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 1), ok (tx "\n"), ok (ob 4)] }
/-- A `getstatusoutput` that gives the status 1 for each failure -/
theorem getStatusOutput_wrong2 : Refuted (getStatusOutput_only pW) (getStatusOutput_w2 pW) :=
  bad (getStatusOutput_only pW), ((ob 4), (some (.at 0 [])), (some (.at 0 []))), { tape := [err "CalledProcessError" 1, ok (ob 2), ok (ob 0), ok (tx "")] }
/-- A `getstatusoutput` that does not catch the failure -/
theorem getStatusOutput_wrong3 : Refuted (getStatusOutput_only pW) (getStatusOutput_w3 pW) :=
  bad (getStatusOutput_only pW), ((ob 0), (some (.at 0 [])), (some (.at 0 []))), { tape := [err "TimeoutExpired" 2] }
/-- A `getstatusoutput` that has the error output apart -/
theorem getStatusOutput_wrong4 : Refuted (getStatusOutput_only pW) (getStatusOutput_w4 pW) :=
  bad (getStatusOutput_only pW), ((ob 3), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 4), ok (tx "")] }
/-- A `getstatusoutput` that does not have the step `_[_:]`, as if it gave None, no or 0 -/
theorem getStatusOutput_wrong5 : Refuted (getStatusOutput_only pW) (getStatusOutput (skip "_[_:]" pW)) :=
  bad (getStatusOutput_only pW), ((ob 3), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 4), ok (tx "")] }
/-- A `getoutput` that gives the status -/
theorem getOutput_wrong1 : Refuted (getOutput_only pW) (getOutput_w1 pW) :=
  bad (getOutput_only pW), ((ob 3), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 0), ok (ob 1)] }
/-- A `getoutput` that loses the encoding -/
theorem getOutput_wrong2 : Refuted (getOutput_only pW) (getOutput_w2 pW) :=
  bad (getOutput_only pW), ((ob 0), (some (ob 1)), (some (.at 0 []))), { tape := [ok (ob 0), ok (ob 0)] }
/-- A `getoutput` that does not have the step `getstatusoutput(_, encoding=_, errors=_)`, as if it gave None, no or 0 -/
theorem getOutput_wrong3 : Refuted (getOutput_only pW) (getOutput (skip "getstatusoutput(_, encoding=_, errors=_)" pW)) :=
  bad (getOutput_only pW), ((ob 3), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 0), ok (ob 1)] }
/-- A `call` that does not kill the child after a timeout -/
theorem callIt_wrong1 : Refuted (callIt_only pW) (callIt_w1 pW) :=
  bad (callIt_only pW), ([(ob 5)], (some (.at 0 [])), []), { tape := [ok (ob 3), ok (ob 0), err "ValueError" 0, ok (ob 3), ok (ob 1)] }
/-- A `call` that waits without the timeout -/
theorem callIt_wrong2 : Refuted (callIt_only pW) (callIt_w2 pW) :=
  bad (callIt_only pW), ([], (some (.at 0 [])), []), { tape := [ok (ob 4), ok (ob 4), ok (ob 4), ok (ob 2)] }
/-- A `call` that kills only after a timeout, and not after a KeyboardInterrupt -/
theorem callIt_wrong3 : Refuted (callIt_only pW) (callIt_w3 pW) :=
  bad (callIt_only pW), ([(ob 5)], (some (.at 0 [])), []), { tape := [ok (ob 3), ok (ob 0), err "ValueError" 0, ok (ob 3), ok (ob 1)] }
/-- A `call` that does not have the step `Popen(*_, **_)`, as if it gave None, no or 0 -/
theorem callIt_wrong4 : Refuted (callIt_only pW) (callIt (skip "Popen(*_, **_)" pW)) :=
  bad (callIt_only pW), ([], (some (ob 2)), []), { tape := [err "OSError" 2] }
/-- A `check_call` that gives the status in place of an exception -/
theorem checkCall_wrong1 : Refuted (checkCall_only pW) (checkCall_w1 pW) :=
  bad (checkCall_only pW), ([(ob 1)], []), { tape := [ok (.int 1)] }
/-- A `check_call` that names all arguments as the command -/
theorem checkCall_wrong2 : Refuted (checkCall_only pW) (checkCall_w2 pW) :=
  bad (checkCall_only pW), ([(ob 1)], []), { tape := [ok (.int 1)] }
/-- A `check_call` that does not look at the keyword `args` -/
theorem checkCall_wrong3 : Refuted (checkCall_only pW) (checkCall_w3 pW) :=
  bad (checkCall_only pW), ([], [("args", (.int 1))]), { tape := [ok (.int (-9))] }
/-- A `check_call` that does not have the step `call(*_, **_)`, as if it gave None, no or 0 -/
theorem checkCall_wrong4 : Refuted (checkCall_only pW) (checkCall (skip "call(*_, **_)" pW)) :=
  bad (checkCall_only pW), ([], []), { tape := [ok (.int 0)] }
/-- A `check_output` that does not check the status -/
theorem checkOutput_wrong1 : Refuted (checkOutput_only pW) (checkOutput_w1 pW) :=
  bad (checkOutput_only pW), ([], (some (.at 0 [])), []), { tape := [ok (ob 4), ok (ob 3)] }
/-- A `check_output` that passes `input=None` on, so that the child reads from the terminal -/
theorem checkOutput_wrong2 : Refuted (checkOutput_only pW) (checkOutput_w2 pW) :=
  bad (checkOutput_only pW), ([], (some (.at 0 [])), [("input", (.at 0 []))]), { tape := [ok (ob 2), ok (ob 1)] }
/-- A `check_output` that gives the empty bytes in text mode too -/
theorem checkOutput_wrong3 : Refuted (checkOutput_only pW) (checkOutput_w3 pW) :=
  bad (checkOutput_only pW), ([], (some (.at 0 [])), [("errors", (tx "a")), ("input", (.at 0 []))]), { tape := [ok (ob 3), ok (ob 0)] }
/-- A `check_output` that does not read the attribute `stdout`, as if the object itself were it -/
theorem checkOutput_wrong4 : Refuted (checkOutput_only pW) (checkOutput (skip1 "stdout" pW)) :=
  bad (checkOutput_only pW), ([], (some (.at 0 [])), []), { tape := [ok (ob 4), ok (ob 3)] }
/-- A `CompletedProcess.__init__` that exchanges the two outputs -/
theorem doneInit_wrong1 : Refuted (doneInit_only pW) (doneInit_w1 pW) :=
  bad (doneInit_only pW), ((ob 4), (ob 5), (ob 2), (some (ob 2)), (some (.at 0 []))), { tape := [ok (ob 5), ok (ob 5), ok (ob 2), ok (ob 3)] }
/-- A `CompletedProcess.__init__` that stores the output as `output` -/
theorem doneInit_wrong2 : Refuted (doneInit_only pW) (doneInit_w2 pW) :=
  bad (doneInit_only pW), ((ob 4), (ob 5), (ob 1), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (ob 3), ok (ob 2), ok (ob 2), ok (ob 0)] }
/-- A `CompletedProcess.__init__` that does not have the step `args`, as if it gave None, no or 0 -/
theorem doneInit_wrong3 : Refuted (doneInit_only pW) (doneInit (skip "args" pW)) :=
  bad (doneInit_only pW), ((ob 2), (ob 5), (ob 5), (some (.at 0 [])), (some (.at 0 []))), { tape := [err "OSError" 2] }
/-- A `CompletedProcess.__repr__` that leaves out the error output -/
theorem doneRepr_wrong1 : Refuted (doneRepr_only pW) (doneRepr_w1 pW) :=
  bad (doneRepr_only pW), (ob 0), { tape := [ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 0), ok (.at 0 []), err "OSError" 1] }
/-- A `CompletedProcess.__repr__` that writes `stdout=None` too -/
theorem doneRepr_wrong2 : Refuted (doneRepr_only pW) (doneRepr_w2 pW) :=
  bad (doneRepr_only pW), (ob 0), { tape := [ok (ob 0), ok (ob 1), ok (ob 0), ok (ob 0), ok (.at 0 []), err "OSError" 1] }
/-- A `CompletedProcess.__repr__` that does not have the step `_.format(_)`, as if it gave None, no or 0 -/
theorem doneRepr_wrong3 : Refuted (doneRepr_only pW) (doneRepr (skip "_.format(_)" pW)) :=
  bad (doneRepr_only pW), (ob 1), { tape := [ok (ob 3), err "OSError" 2] }
/-- A `CompletedProcess.check_returncode` that takes only a positive status for a failure -/
theorem checkReturncode_wrong1 : Refuted (checkReturncode_only pW) (checkReturncode_w1 pW) :=
  bad (checkReturncode_only pW), (ob 0), { tape := [ok (.at 0 [])] }
/-- A `CompletedProcess.check_returncode` that leaves the outputs out of the exception -/
theorem checkReturncode_wrong2 : Refuted (checkReturncode_only pW) (checkReturncode_w2 pW) :=
  bad (checkReturncode_only pW), (ob 2), { tape := [ok (.int 1), ok (.int 2), ok (ob 1), ok (ob 5), ok (ob 1)] }
/-- A `CompletedProcess.check_returncode` that exchanges the outputs -/
theorem checkReturncode_wrong3 : Refuted (checkReturncode_only pW) (checkReturncode_w3 pW) :=
  bad (checkReturncode_only pW), (ob 2), { tape := [ok (.int 1), ok (.int 2), ok (ob 1), ok (ob 5), ok (ob 1)] }
/-- A `CompletedProcess.check_returncode` that does not read the attribute `returncode`, as if the object itself were it -/
theorem checkReturncode_wrong4 : Refuted (checkReturncode_only pW) (checkReturncode (skip1 "returncode" pW)) :=
  bad (checkReturncode_only pW), (ob 2), { tape := [ok (.int 0)] }
/-- A `run` that checks the status always -/
theorem runIt_wrong1 : Refuted (runIt_only pW) (runIt_w1 pW) :=
  bad (runIt_only pW), ([], (some (.at 0 [])), (some (.at 1 [1])), none, (some (ob 4)), []), { tape := [ok (ob 1), ok (ob 3), ok (tupV [(ob 3), (ob 1)]), ok (.int (-9)), yes, ok (ob 1), ok (ob 1)] }
/-- A `run` that leaves the output out of the exception -/
theorem runIt_wrong2 : Refuted (runIt_only pW) (runIt_w2 pW) :=
  bad (runIt_only pW), ([], (some (.at 0 [])), (some (.at 1 [1])), none, (some (ob 4)), []), { tape := [ok (ob 1), ok (ob 3), ok (tupV [(ob 3), (ob 1)]), ok (.int (-9)), yes, ok (ob 1), ok (ob 1)] }
/-- A `run` that does not wait after the timeout, so that `__exit__` waits for the pipes -/
theorem runIt_wrong3 : Refuted (runIt_only pW) (runIt_w3 pW) :=
  bad (runIt_only pW), ([(ob 4)], (some (tx "")), (some (ob 3)), none, none, [("stderr", (tx ""))]), { tape := [no, ok (ob 3), ok (ob 3), err "TimeoutExpired" 2, ok (ob 2), ok (ob 0), ok (ob 1)] }
/-- A `run` that takes `stdin` and `input` together -/
theorem runIt_wrong4 : Refuted (runIt_only pW) (runIt_w4 pW) :=
  bad (runIt_only pW), ([], (some (tx "")), (some (ob 2)), (some (.at 0 [])), (some (ob 3)), [("stdin", (.int 1))]), { tape := [] }
/-- A `run` that asks the child whether it has ended in place of killing it, when it is interrupted -/
theorem runIt_wrong5 : Refuted (runIt_only pW) (runIt_w5 pW) :=
  bad (runIt_only pW), ([], (some (tx "")), (some (.at 1 [0])), (some (.at 0 [])), (some (.at 1 [1])), []), { tape := [ok (ob 4), ok (ob 5), ok (tupV [(ob 1)]), ok (ob 3), ok (ob 4)] }
/-- A `run` that exchanges the two outputs in the result -/
theorem runIt_wrong6 : Refuted (runIt_only pW) (runIt_w6 pW) :=
  bad (runIt_only pW), ([], (some (tx "")), (some (.at 1 [1])), (some (.at 0 [])), (some (.at 1 [1])), []), { tape := [ok (ob 0), ok (ob 3), ok (tupV [(ob 2), (ob 5)]), ok (.int 0), ok (ob 0), ok (ob 1), ok (ob 1)] }
/-- A `run` that does not have the step `Popen(*_, **_)`, as if it gave None, no or 0 -/
theorem runIt_wrong7 : Refuted (runIt_only pW) (runIt (skip "Popen(*_, **_)" pW)) :=
  bad (runIt_only pW), ([(ob 3), (ob 0)], none, none, none, (some (.at 1 [0])), []), { tape := [err "ValueError" 1] }
end PyLean.CoreLibs.SubprocMod
