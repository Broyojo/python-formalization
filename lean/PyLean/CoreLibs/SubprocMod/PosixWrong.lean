import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.PosixSpec
import PyLean.CoreLibs.SubprocMod.PosixWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `Popen._get_handles` that does not note a new pipe for the closer -/
theorem getHandles_wrong1 : Refuted (getHandles_only pW) (getHandles_w1 pW) :=
  bad (getHandles_only pW), ((ob 4), (.at 0 []), (.int (-1)), (.int (-2))), { tape := [ok (ob 2), ok (ob 0), ok (tupV [(.int 7), (.int 8)]), ok (ob 4), ok (.int (-1)), ok (ob 4)] }
/-- A `Popen._get_handles` that gives both ends of the pipe for `stdin` the other way round -/
theorem getHandles_wrong2 : Refuted (getHandles_only pW) (getHandles_w2 pW) :=
  bad (getHandles_only pW), ((ob 3), (.int 5), (.at 0 []), (.at 0 [])), { tape := [ok (ob 3), ok (ob 2), yes, ok (ob 5)] }
/-- A `Popen._get_handles` that takes the parent's `stdout` for STDOUT always -/
theorem getHandles_wrong3 : Refuted (getHandles_only pW) (getHandles_w3 pW) :=
  bad (getHandles_only pW), ((ob 0), (.at 0 []), (.int 5), (.int (-2))), { tape := [ok (ob 1), ok (ob 3), yes, ok (ob 0)] }
/-- A `Popen._get_handles` that sets the size of the end for reading -/
theorem getHandles_wrong4 : Refuted (getHandles_only pW) (getHandles_w4 pW) :=
  bad (getHandles_only pW), ((ob 4), (.at 0 []), (.int (-1)), (.int (-2))), { tape := [ok (ob 4), ok (ob 4), ok (tupV [(.int 7), (.int 8)]), ok (ob 0), ok (.int 4096), yes, ok (.int 4096), ok (ob 4), ok (ob 5)] }
/-- A `Popen._get_handles` that does not have the step `_._on_error_fd_closer()`, as if it gave None, no or 0 -/
theorem getHandles_wrong5 : Refuted (getHandles_only pW) (getHandles (skip "_._on_error_fd_closer()" pW)) :=
  bad (getHandles_only pW), ((ob 2), (.int (-1)), (.int (-1)), (.int 5)), { tape := [err "OSError" 0] }
/-- A `Popen._posix_spawn` that leaves the own ends open in the child, so that it waits for itself -/
theorem posixSpawn_wrong1 : Refuted (posixSpawn_only pW) (posixSpawn_w1 pW) :=
  bad (posixSpawn_only pW), ((ob 2), (ob 1), (ob 4), (ob 5), (.at 1 [0]), (.at 1 [0]), (.int 4), (.int 5), (.int 5), (.int (-1)), (.int 5), (.int 4)), { tape := [ok (ob 3), err "OSError" 1] }
/-- A `Popen._posix_spawn` that exchanges the two outputs -/
theorem posixSpawn_wrong2 : Refuted (posixSpawn_only pW) (posixSpawn_w2 pW) :=
  bad (posixSpawn_only pW), ((ob 2), (ob 1), (ob 4), (ob 5), (.at 1 [0]), (.at 1 [0]), (.int 4), (.int 5), (.int 5), (.int (-1)), (.int 5), (.int 4)), { tape := [ok (ob 3), err "OSError" 1] }
/-- A `Popen._posix_spawn` that does not close the child's ends in the parent -/
theorem posixSpawn_wrong3 : Refuted (posixSpawn_only pW) (posixSpawn_w3 pW) :=
  bad (posixSpawn_only pW), ((ob 1), (ob 4), (ob 5), (ob 4), (.at 1 [0]), (.at 1 [0]), (.int 5), (.int 3), (.int 3), (.int 3), (.int 3), (.int 5)), { tape := [ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 2), ok (ob 3)] }
/-- A `Popen._posix_spawn` that does not have the step `{}`, as if it gave None, no or 0 -/
theorem posixSpawn_wrong4 : Refuted (posixSpawn_only pW) (posixSpawn (skip "{}" pW)) :=
  bad (posixSpawn_only pW), ((ob 1), (ob 5), (ob 5), (ob 5), (.at 1 [1]), (ob 1), (.int 3), (.int (-1)), (.int 5), (.int 3), (.int 4), (.int 5)), { tape := [err "OSError" 2] }
/-- A `Popen._handle_exitstatus` that gives the signal without its sign -/
theorem handleExit_wrong1 : Refuted (handleExit_only pW) (handleExit_w1 pW) :=
  bad (handleExit_only pW), ((ob 2), (ob 2), (some (.at 0 []))), { tape := [ok (.at 1 [1]), ok (.int 5), ok (ob 4)] }
/-- A `Popen._handle_exitstatus` that stores the status as it is -/
theorem handleExit_wrong2 : Refuted (handleExit_only pW) (handleExit_w2 pW) :=
  bad (handleExit_only pW), ((ob 2), (ob 1), (some (.at 0 []))), { tape := [ok (.at 1 [0]), ok (.int 0), ok (ob 4)] }
/-- A `Popen._handle_exitstatus` that does not have the step `_.WIFSTOPPED(_)`, as if it gave None, no or 0 -/
theorem handleExit_wrong3 : Refuted (handleExit_only pW) (handleExit (skip "_.WIFSTOPPED(_)" pW)) :=
  bad (handleExit_only pW), ((ob 2), (ob 2), (some (.at 0 []))), { tape := [ok (.at 1 [1]), ok (.int 5), ok (ob 4)] }
/-- A `Popen._internal_poll` that does not look at `returncode` again under the lock, so that the status of a reaped child is lost -/
theorem internalPoll_wrong1 : Refuted (internalPoll_only pW) (internalPoll_w1 pW) :=
  bad (internalPoll_only pW), ((ob 2), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (.at 0 []), ok (ob 0), ok (.at 1 [1]), ok (.int 0), ok (.int (-9)), ok (ob 3), ok (ob 5)] }
/-- A `Popen._internal_poll` that keeps the lock -/
theorem internalPoll_wrong2 : Refuted (internalPoll_only pW) (internalPoll_w2 pW) :=
  bad (internalPoll_only pW), ((ob 2), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (.at 0 []), ok (ob 0), ok (.at 1 [1]), ok (.int 0), ok (.int (-9)), ok (ob 3), ok (ob 5)] }
/-- A `Popen._internal_poll` that takes each error for the end of the child -/
theorem internalPoll_wrong3 : Refuted (internalPoll_only pW) (internalPoll_w3 pW) :=
  bad (internalPoll_only pW), ((ob 1), none, (some (ob 0))), { tape := [ok (.at 0 []), ok (ob 4), ok (.at 1 [1]), err "OSError" 1, ok (ob 1), ok (ob 2), no, ok (ob 0), ok (ob 2), ok (.int (-9))] }
/-- A `Popen._internal_poll` that does not have the step `_.acquire(_)`, as if it gave None, no or 0 -/
theorem internalPoll_wrong4 : Refuted (internalPoll_only pW) (internalPoll (skip "_.acquire(_)" pW)) :=
  bad (internalPoll_only pW), ((ob 3), (some (.at 0 [])), (some (.at 0 []))), { tape := [ok (.at 0 []), ok (ob 2), ok (.at 1 [0])] }
/-- A `Popen._try_wait` that lets the ChildProcessError go on -/
theorem tryWait_wrong1 : Refuted (tryWait_only pW) (tryWait_w1 pW) :=
  bad (tryWait_only pW), ((ob 2), (ob 4)), { tape := [err "ProcessLookupError" 1] }
/-- A `Popen._try_wait` that gives 0 as the pid, so that one waits for ever -/
theorem tryWait_wrong2 : Refuted (tryWait_only pW) (tryWait_w2 pW) :=
  bad (tryWait_only pW), ((ob 3), (ob 4)), { tape := [err "ChildProcessError" 0, ok (ob 1)] }
/-- A `Popen._try_wait` that does not have the step `os.waitpid(_, _)`, as if it gave None, no or 0 -/
theorem tryWait_wrong3 : Refuted (tryWait_only pW) (tryWait (skip "os.waitpid(_, _)" pW)) :=
  bad (tryWait_only pW), ((ob 4), (ob 0)), { tape := [ok (ob 5), ok (tupV [(ob 2), (ob 0)])] }
/-- A `Popen._wait_pidfd` that leaves the descriptor open -/
theorem waitPidfd_wrong1 : Refuted (waitPidfd_only pW 9) (waitPidfd_w1 pW 9) :=
  bad (waitPidfd_only pW 9), ((ob 3), (.int 5)), { tape := [ok (.at 1 [1]), ok (ob 1), ok (ob 1), err "OSError" 1, ok (ob 5)] }
/-- A `Popen._wait_pidfd` that gives False in place of the TimeoutExpired -/
theorem waitPidfd_wrong2 : Refuted (waitPidfd_only pW 9) (waitPidfd_w2 pW 9) :=
  bad (waitPidfd_only pW 9), ((ob 4), (.int 5)), { tape := [ok (.at 1 [1]), ok (ob 2), ok (ob 5), ok (ob 1), ok (ob 0), ok (.int 1), ok (.int 2), ok (.int 0), ok (.int 2), ok (ob 1), no, ok (.int 0), ok (ob 1), ok (ob 1)] }
/-- A `Popen._wait_pidfd` that waits seconds as milliseconds -/
theorem waitPidfd_wrong3 : Refuted (waitPidfd_only pW 9) (waitPidfd_w3 pW 9) :=
  bad (waitPidfd_only pW 9), ((ob 5), (.int 5)), { tape := [ok (.at 1 [1]), ok (ob 5), ok (ob 3), ok (ob 4), ok (ob 4), ok (.int 1), ok (.int 3), ok (.int 2), ok (.int 1), ok (ob 3), yes, ok (ob 2)] }
/-- A `Popen._wait_pidfd` that does not have the step `_CAN_USE_PIDFD_OPEN`, as if it gave None, no or 0 -/
theorem waitPidfd_wrong4 : Refuted (waitPidfd_only pW 9) (waitPidfd (skip "_CAN_USE_PIDFD_OPEN" pW) 9) :=
  bad (waitPidfd_only pW 9), ((ob 3), (.int 5)), { tape := [ok (.at 1 [0])] }
/-- A `Popen._wait_kqueue` that leaves the queue open -/
theorem waitKqueue_wrong1 : Refuted (waitKqueue_only pW 9) (waitKqueue_w1 pW 9) :=
  bad (waitKqueue_only pW 9), ((ob 3), (.int 5)), { tape := [ok (.at 1 [1]), ok (ob 5), err "OSError" 2, ok (ob 3)] }
/-- A `Popen._wait_kqueue` that adds the event again with each slice -/
theorem waitKqueue_wrong2 : Refuted (waitKqueue_only pW 9) (waitKqueue_w2 pW 9) :=
  bad (waitKqueue_only pW 9), ((ob 4), (.int 5)), { tape := [ok (.at 1 [1]), ok (ob 0), ok (ob 0), ok (ob 3), ok (ob 3), ok (.int 2), ok (.int 3), ok (.int 1), ok (.int 2), ok (ob 0), no, ok (.int 1), ok (.int 3), ok (.int 0), ok (.int 1), ok (ob 0), yes, ok (ob 5)] }
/-- A `Popen._wait_kqueue` that takes an error of `control` for the end of the process -/
theorem waitKqueue_wrong3 : Refuted (waitKqueue_only pW 9) (waitKqueue_w3 pW 9) :=
  bad (waitKqueue_only pW 9), ((ob 2), (.int 5)), { tape := [ok (.at 1 [1]), ok (ob 4), ok (ob 2), ok (ob 5), ok (ob 3), ok (.int 1), ok (.int 1), ok (.int 1), err "OSError" 1, ok (ob 5)] }
/-- A `Popen._wait_kqueue` that does not have the step `_CAN_USE_KQUEUE`, as if it gave None, no or 0 -/
theorem waitKqueue_wrong4 : Refuted (waitKqueue_only pW 9) (waitKqueue (skip "_CAN_USE_KQUEUE" pW) 9) :=
  bad (waitKqueue_only pW 9), ((ob 3), (.int 5)), { tape := [ok (.at 1 [0])] }
/-- A `Popen._wait` that blames a stopped clock: never raises the TimeoutExpired -/
theorem waitInner_wrong1 : Refuted (waitInner_only pW 9) (waitInner_w1 pW 9) :=
  bad (waitInner_only pW 9), ((ob 1), (.int 5)), { tape := [ok (.at 0 []), ok (.int 2), ok (.at 1 [0]), ok (.at 1 [0]), ok (ob 4), ok (.at 1 [0]), ok (.int 0), ok (ob 5)] }
/-- A `Popen._wait` that waits without WNOHANG although there is a timeout -/
theorem waitInner_wrong2 : Refuted (waitInner_only pW 9) (waitInner_w2 pW 9) :=
  bad (waitInner_only pW 9), ((ob 4), (.int 5)), { tape := [ok (.at 0 []), ok (.int 2), ok (ob 5), yes, ok (ob 3), ok (ob 2), ok (.at 0 []), ok (ob 3), ok (tupV [(ob 2)]), ok (ob 1)] }
/-- A `Popen._wait` that does not look at `returncode` again under the lock, and reaps a child that another thread has reaped -/
theorem waitInner_wrong3 : Refuted (waitInner_only pW 9) (waitInner_w3 pW 9) :=
  bad (waitInner_only pW 9), ((ob 4), (.int 5)), { tape := [ok (.at 0 []), ok (.int 2), ok (.at 1 [0]), ok (.at 1 [0]), ok (ob 2), ok (.at 1 [1]), ok (.int 0), ok (ob 4), ok (ob 1), ok (.int 0)] }
/-- A `Popen._wait` that keeps the lock after a try -/
theorem waitInner_wrong4 : Refuted (waitInner_only pW 9) (waitInner_w4 pW 9) :=
  bad (waitInner_only pW 9), ((ob 4), (.int 5)), { tape := [ok (.at 0 []), ok (.int 2), ok (.at 1 [0]), ok (.at 1 [0]), ok (ob 2), ok (.at 1 [1]), ok (.int 0), ok (ob 4), ok (ob 1), ok (.int 0)] }
/-- A `Popen._wait` that does not have the step `_ < _`, as if it gave None, no or 0 -/
theorem waitInner_wrong5 : Refuted (waitInner_only pW 9) (waitInner (skip "_ < _" pW) 9) :=
  bad (waitInner_only pW 9), ((ob 0), (.int (-1))), { tape := [ok (.at 0 []), ok (ob 0)] }
/-- A `Popen._communicate` that begins with new lists at each call, so that a second call loses what the first has read -/
theorem popenTalk_wrong1 : Refuted (popenTalk_only pW) (popenTalk_w1 pW) :=
  bad (popenTalk_only pW), ((ob 5), (.at 0 []), (.at 0 []), (.at 0 [])), { tape := [ok (.at 0 []), err "OSError" 2] }
/-- A `Popen._communicate` that sends the input from its beginning after a timeout -/
theorem popenTalk_wrong2 : Refuted (popenTalk_only pW) (popenTalk_w2 pW) :=
  bad (popenTalk_only pW), ((ob 4), (ob 2), (ob 4), (.at 0 [])), { tape := [ok (.at 0 []), ok (.at 1 [1]), ok (.at 0 []), ok (.at 0 []), ok (ob 5), ok (ob 2), ok (ob 0), ok (ob 5), yes, err "OSError" 2] }
/-- A `Popen._communicate` that does not keep the offset -/
theorem popenTalk_wrong3 : Refuted (popenTalk_only pW) (popenTalk_w3 pW) :=
  bad (popenTalk_only pW), ((ob 2), (ob 2), (.at 0 []), (ob 1)), { tape := [ok (ob 5), no, ok (.at 1 [1]), ok (.at 0 []), ok (.at 0 []), ok (ob 4), ok (.at 0 []), ok (ob 3), ok (tx ""), ok (ob 5), ok (ob 4), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (ob 0), ok (tupV [(ob 5), (ob 3)]), ok (ob 2), yes, ok (ob 5), ok (ob 0), no, ok (ob 0)] }
/-- A `Popen._communicate` that gives what it has as if it were all when the time is over -/
theorem popenTalk_wrong4 : Refuted (popenTalk_only pW) (popenTalk_w4 pW) :=
  bad (popenTalk_only pW), ((ob 2), (tx ""), (.at 0 []), (ob 0)), { tape := [ok (.at 0 []), ok (.at 1 [1]), ok (.at 0 []), ok (.at 0 []), ok (ob 4), ok (ob 5), ok (ob 2), ok (tx ""), ok (ob 5), ok (ob 5), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (ob 4), ok (tupV [(.int 5), (.at 1 [0])]), ok (tx ""), ok (ob 0), ok (ob 1)] }
/-- A `Popen._communicate` that closes `stdin` before the input is sent -/
theorem popenTalk_wrong5 : Refuted (popenTalk_only pW) (popenTalk_w5 pW) :=
  bad (popenTalk_only pW), ((ob 1), (ob 5), (ob 1), (ob 4)), { tape := [ok (ob 4), yes, ok (.at 1 [0]), ok (.at 0 []), ok (ob 3), err "OSError" 0] }
/-- A `Popen._communicate` that does not read the attribute `stdout`, as if the object itself were it -/
theorem popenTalk_wrong6 : Refuted (popenTalk_only pW) (popenTalk (skip1 "stdout" pW)) :=
  bad (popenTalk_only pW), ((ob 5), (tx ""), (.at 0 []), (ob 2)), { tape := [ok (.at 0 []), ok (.at 1 [1]), err "OSError" 2] }
/-- A `Popen._save_input` that takes the input of a second call -/
theorem saveInput_wrong1 : Refuted (saveInput_only pW) (saveInput_w1 pW) :=
  bad (saveInput_only pW), ((ob 1), (tx "")), { tape := [ok (ob 0), yes, ok (ob 1)] }
/-- A `Popen._save_input` that keeps the text as it is -/
theorem saveInput_wrong2 : Refuted (saveInput_only pW) (saveInput_w2 pW) :=
  bad (saveInput_only pW), ((ob 0), (tx "")), { tape := [ok (ob 4), yes, ok (.at 0 []), ok (ob 5), ok (ob 0), ok (ob 4), yes, ok (.at 0 []), ok (ob 3), ok (ob 4), ok (ob 4), ok (ob 2), ok (ob 0), ok (ob 3)] }
/-- A `Popen._save_input` that encodes with the text mode's name for the errors only -/
theorem saveInput_wrong3 : Refuted (saveInput_only pW) (saveInput_w3 pW) :=
  bad (saveInput_only pW), ((ob 0), (tx "")), { tape := [ok (ob 4), yes, ok (.at 0 []), ok (ob 5), ok (ob 0), ok (ob 4), yes, ok (.at 0 []), ok (ob 3), ok (ob 4), ok (ob 4), ok (ob 2), ok (ob 0), ok (ob 3)] }
/-- A `Popen._save_input` that does not have the step `_.encode(_, _)`, as if it gave None, no or 0 -/
theorem saveInput_wrong4 : Refuted (saveInput_only pW) (saveInput (skip "_.encode(_, _)" pW)) :=
  bad (saveInput_only pW), ((ob 0), (tx "")), { tape := [ok (ob 4), yes, ok (.at 0 []), ok (ob 5), ok (ob 0), ok (ob 4), yes, ok (.at 0 []), ok (ob 3), ok (ob 4), ok (ob 4), ok (ob 2), ok (ob 0), ok (ob 3)] }
/-- A `Popen.send_signal` that signals without asking whether the child has ended -/
theorem sendSignal_wrong1 : Refuted (sendSignal_only pW) (sendSignal_w1 pW) :=
  bad (sendSignal_only pW), ((ob 0), (ob 4)), { tape := [ok (ob 5), ok (.int 0)] }
/-- A `Popen.send_signal` that signals a pid that may be that of another process by now -/
theorem sendSignal_wrong2 : Refuted (sendSignal_only pW) (sendSignal_w2 pW) :=
  bad (sendSignal_only pW), ((ob 0), (ob 4)), { tape := [ok (ob 5), ok (.int 0)] }
/-- A `Popen.send_signal` that lets the ProcessLookupError go on -/
theorem sendSignal_wrong3 : Refuted (sendSignal_only pW) (sendSignal_w3 pW) :=
  bad (sendSignal_only pW), ((ob 5), (ob 0)), { tape := [ok (ob 0), ok (.at 0 []), err "ProcessLookupError" 1] }
/-- A `Popen.send_signal` that does not have the step `_.poll()`, as if it gave None, no or 0 -/
theorem sendSignal_wrong4 : Refuted (sendSignal_only pW) (sendSignal (skip "_.poll()" pW)) :=
  bad (sendSignal_only pW), ((ob 0), (ob 4)), { tape := [ok (ob 5), ok (.int 0)] }
/-- A `Popen.terminate` that kills it -/
theorem terminate_wrong1 : Refuted (terminate_only pW) (terminate_w1 pW) :=
  bad (terminate_only pW), (ob 0), { tape := [ok (ob 0)] }
/-- A `Popen.terminate` that does not poll first -/
theorem terminate_wrong2 : Refuted (terminate_only pW) (terminate_w2 pW) :=
  bad (terminate_only pW), (ob 0), { tape := [ok (ob 0)] }
/-- A `Popen.terminate` that does not have the step `_.send_signal(_)`, as if it gave None, no or 0 -/
theorem terminate_wrong3 : Refuted (terminate_only pW) (terminate (skip "_.send_signal(_)" pW)) :=
  bad (terminate_only pW), (ob 0), { tape := [ok (ob 0)] }
/-- A `Popen.kill` that asks it to end -/
theorem killIt_wrong1 : Refuted (killIt_only pW) (killIt_w1 pW) :=
  bad (killIt_only pW), (ob 1), { tape := [ok (ob 1)] }
/-- A `Popen.kill` that does not poll first -/
theorem killIt_wrong2 : Refuted (killIt_only pW) (killIt_w2 pW) :=
  bad (killIt_only pW), (ob 1), { tape := [ok (ob 1)] }
/-- A `Popen.kill` that does not have the step `_.send_signal(_)`, as if it gave None, no or 0 -/
theorem killIt_wrong3 : Refuted (killIt_only pW) (killIt (skip "_.send_signal(_)" pW)) :=
  bad (killIt_only pW), (ob 1), { tape := [ok (ob 1)] }
end PyLean.CoreLibs.SubprocMod
