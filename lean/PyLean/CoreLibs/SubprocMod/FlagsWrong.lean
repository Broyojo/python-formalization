import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.FlagsSpec
import PyLean.CoreLibs.SubprocMod.FlagsWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `_communicate_io_posix` that counts all of the part as written, also if the pipe took less of it -/
theorem communicateIo_wrong1 : Refuted (communicateIo_only pW 9) (communicateIo_w1 pW 9) :=
  bad (communicateIo_only pW 9), ((ob 5), (.at 0 []), (ob 3), (.int 0), (ob 5), (.at 0 []), (some (ob 5))), { tape := [ok (ob 5), yes, ok (.at 0 []), ok (ob 2), ok (ob 0), item (tupV [(ob 0), (ob 2)]), ok (.int 3), yes, ok (ob 2), ok (ob 1), ok (.int 3), ok (.int 0), is 1, {}, ok (ob 2), yes, ok (.int 0)] }
/-- A `_communicate_io_posix` that reads what is ready although the time is over, so that `select` that ends too late loses nothing -/
theorem communicateIo_wrong2 : Refuted (communicateIo_only pW 9) (communicateIo_w2 pW 9) :=
  bad (communicateIo_only pW 9), ((ob 1), (.at 0 []), (ob 1), (.int 5), (ob 1), (ob 5), none), { tape := [ok (ob 0), yes, ok (.int 2), ok (ob 0), ok (ob 4), yes] }
/-- A `_communicate_io_posix` that does not end when the time is over -/
theorem communicateIo_wrong3 : Refuted (communicateIo_only pW 9) (communicateIo_w3 pW 9) :=
  bad (communicateIo_only pW 9), ((ob 1), (.at 0 []), (ob 0), (.int 5), (ob 5), (.at 0 []), (some (.at 1 [0]))), { tape := [ok (ob 0), yes, ok (.int 0)] }
/-- A `_communicate_io_posix` that goes on writing to a broken pipe -/
theorem communicateIo_wrong4 : Refuted (communicateIo_only pW 9) (communicateIo_w4 pW 9) :=
  bad (communicateIo_only pW 9), ((ob 4), (ob 3), (ob 2), (.int 0), (ob 4), (.at 0 []), (some (.at 1 [1]))), { tape := [yes, ok (.int 3), ok (ob 4), yes, ok (ob 2), no, ok (ob 4), ok (ob 2), item (tupV [(ob 1), (ob 2)]), ok (ob 3), yes, ok (ob 4), ok (ob 0), err "BrokenPipeError" 2, ok (ob 0), err "BrokenPipeError" 1] }
/-- A `_communicate_io_posix` that leaves the output open at its end -/
theorem communicateIo_wrong5 : Refuted (communicateIo_only pW 9) (communicateIo_w5 pW 9) :=
  bad (communicateIo_only pW 9), ((ob 5), (ob 4), (ob 0), (.int 0), (ob 1), (.at 0 []), (some (.at 1 [1]))), { tape := [yes, ok (.int 3), ok (ob 5), yes, ok (.int 1), ok (ob 1), ok (ob 1), item (tupV [(ob 2), (ob 5)]), ok (.int 5), ok (ob 2), yes, ok (.int 4), ok (ob 2), no, ok (ob 0), ok (ob 3), ok (ob 5), ok (ob 3), {}, ok (ob 5), yes, ok (.int (-1))] }
/-- A `_communicate_io_posix` that does not have the step `_.fileno()`, as if it gave None, no or 0 -/
theorem communicateIo_wrong6 : Refuted (communicateIo_only pW 9) (communicateIo (skip "_.fileno()" pW) 9) :=
  bad (communicateIo_only pW 9), ((ob 0), (ob 0), (ob 0), (.int 5), (ob 3), (.at 0 []), (some (.at 1 [1]))), { tape := [yes, ok (.int 4), ok (ob 5), no] }
/-- A `_optim_args_from_interpreter_flags` that gives `-O` once for each level -/
theorem optimArgs_wrong1 : Refuted (optimArgs_only pW) (optimArgs_w1 pW) :=
  bad (optimArgs_only pW), (), { tape := [ok (.int 2)] }
/-- A `_optim_args_from_interpreter_flags` that gives an argument for the level 0 too -/
theorem optimArgs_wrong2 : Refuted (optimArgs_only pW) (optimArgs_w2 pW) :=
  bad (optimArgs_only pW), (), { tape := [ok (.int 0)] }
/-- A `_optim_args_from_interpreter_flags` that does not have the step `sys.flags.optimize`, as if it gave None, no or 0 -/
theorem optimArgs_wrong3 : Refuted (optimArgs_only pW) (optimArgs (skip "sys.flags.optimize" pW)) :=
  bad (optimArgs_only pW), (), { tape := [ok (.int 2)] }
/-- A `_args_from_interpreter_flags` that gives `-X dev` twice -/
theorem interpreterArgs_wrong1 : Refuted (interpreterArgs_only pW 9) (interpreterArgs_w1 pW 9) :=
  bad (interpreterArgs_only pW 9), (), { tape := [ok (ob 2), ok (.int 0), ok (ob 1), no, ok (.int 2), ok (ob 3), ok (.int 1), ok (ob 1), ok (.int 1), ok (ob 2), ok (.int 0), ok (.at 1 [1]), ok (ob 2), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 4), ok (.int 0), ok (.at 1 [0]), ok (ob 3), {}, ok (ob 4), ok (ob 2), item (tx "dev"), {}] }
/-- A `_args_from_interpreter_flags` that writes `=True` after an option without a value -/
theorem interpreterArgs_wrong2 : Refuted (interpreterArgs_only pW 9) (interpreterArgs_w2 pW 9) :=
  bad (interpreterArgs_only pW 9), (), { tape := [ok (ob 4), ok (.int 1), ok (ob 5), ok (.int 0), ok (.int 0), ok (ob 0), no, ok (.int 0), ok (.int 1), ok (ob 2), ok (.at 1 [1]), ok (ob 1), ok (ob 1), ok (ob 5), ok (ob 5), ok (ob 3), ok (.int 0), ok (.at 1 [0]), ok (ob 0), {}, ok (ob 1), ok (ob 5), item (tx "a"), ok (.at 1 [1]), ok (ob 1), {}] }
/-- A `_args_from_interpreter_flags` that leaves the warning of the flag `-b` in the list -/
theorem interpreterArgs_wrong3 : Refuted (interpreterArgs_only pW 9) (interpreterArgs_w3 pW 9) :=
  bad (interpreterArgs_only pW 9), (), { tape := [ok (ob 5), ok (.int 0), ok (.int 0), ok (.int 1), ok (ob 3), ok (.int 0), ok (.int 0), ok (.int 0), ok (.at 1 [1]), ok (ob 1), ok (ob 4), ok (ob 5), ok (ob 5), ok (ob 1), ok (.int 1), ok (.at 1 [0]), ok (ob 4), ok (ob 3), {}, ok (ob 4), ok (ob 1), {}] }
/-- A `_args_from_interpreter_flags` that does not know `-P`, so that the other interpreter puts the directory in its path -/
theorem interpreterArgs_wrong4 : Refuted (interpreterArgs_only pW 9) (interpreterArgs_w4 pW 9) :=
  bad (interpreterArgs_only pW 9), (), { tape := [ok (ob 1), ok (ob 1), no, ok (.int 0), ok (.int 0), ok (.int 1), ok (ob 2), ok (ob 1), no, ok (.int 0), ok (ob 1), no, ok (ob 3), no, ok (ob 4), no, err "OSError" 2] }
/-- A `_args_from_interpreter_flags` that does not have the step `_optim_args_from_interpreter_flags()`, as if it gave None, no or 0 -/
theorem interpreterArgs_wrong5 : Refuted (interpreterArgs_only pW 9) (interpreterArgs (skip "_optim_args_from_interpreter_flags()" pW) 9) :=
  bad (interpreterArgs_only pW 9), (), { tape := [err "OSError" 1] }
/-- A `_text_encoding` that blames its own caller, a line of subprocess.py -/
theorem textEncoding_wrong1 : Refuted (textEncoding_only pW 9) (textEncoding_w1 pW 9) :=
  bad (textEncoding_only pW 9), (), { tape := [ok (ob 4), yes, ok (ob 3), ok (ob 1), ok (tx "b"), ok (ob 3), yes, ok (ob 5), ok (tx "b"), ok (ob 0), no, ok (ob 5), ok (ob 1), yes] }
/-- A `_text_encoding` that counts from 1 -/
theorem textEncoding_wrong2 : Refuted (textEncoding_only pW 9) (textEncoding_w2 pW 9) :=
  bad (textEncoding_only pW 9), (), { tape := [ok (ob 3), yes, ok (ob 3), ok (ob 3), ok (ob 3), ok (ob 3), no, ok (ob 3), ok (ob 1), yes] }
/-- A `_text_encoding` that does not look at the UTF-8 mode -/
theorem textEncoding_wrong3 : Refuted (textEncoding_only pW 9) (textEncoding_w3 pW 9) :=
  bad (textEncoding_only pW 9), (), { tape := [ok (ob 4), no, ok (ob 0), yes] }
/-- A `_text_encoding` that does not have the step `sys.flags.warn_default_encoding`, as if it gave None, no or 0 -/
theorem textEncoding_wrong4 : Refuted (textEncoding_only pW 9) (textEncoding (skip "sys.flags.warn_default_encoding" pW) 9) :=
  bad (textEncoding_only pW 9), (), { tape := [err "OSError" 2] }
/-- A `list2cmdline` that does not put quotation marks round an empty text, so that it is lost -/
theorem listToCmdline_wrong1 : Refuted (listToCmdline_only pW 9) (listToCmdline_w1 pW 9) :=
  bad (listToCmdline_only pW 9), (ob 3), { tape := [ok (ob 5), item (ob 5), ok (tx ""), {}] }
/-- A `list2cmdline` that goes from the last to the first -/
theorem listToCmdline_wrong2 : Refuted (listToCmdline_only pW 9) (listToCmdline_w2 pW 9) :=
  bad (listToCmdline_only pW 9), (ob 2), { tape := [ok (ob 3), item (ob 4), ok (tx ""), item (ob 4), ok (tx "\t"), {}] }
/-- A `list2cmdline` that does not double a backslash before a quotation mark -/
theorem listToCmdline_wrong3 : Refuted (listToCmdline_only pW 9) (listToCmdline_w3 pW 9) :=
  bad (listToCmdline_only pW 9), (ob 3), { tape := [ok (ob 5), item (ob 5), ok (tx ""), {}] }
/-- A `list2cmdline` that does not have the step `os.fsdecode(_)`, as if it gave None, no or 0 -/
theorem listToCmdline_wrong4 : Refuted (listToCmdline_only pW 9) (listToCmdline (skip "os.fsdecode(_)" pW) 9) :=
  bad (listToCmdline_only pW 9), (ob 3), { tape := [ok (ob 5), item (ob 5), ok (tx ""), {}] }
/-- A `_use_posix_spawn` that takes the variable `0` for yes -/
theorem usePosixSpawn_wrong1 : Refuted (usePosixSpawn_only pW 9) (usePosixSpawn_w1 pW 9) :=
  bad (usePosixSpawn_only pW 9), (), { tape := [yes, ok (tx "0"), ok (.int 0)] }
/-- A `_use_posix_spawn` that lets the error of an unknown format go on -/
theorem usePosixSpawn_wrong2 : Refuted (usePosixSpawn_only pW 9) (usePosixSpawn_w2 pW 9) :=
  bad (usePosixSpawn_only pW 9), (), { tape := [yes, ok (tx ""), ok (tx "win32"), ok (ob 2), ok (ob 4), is 1] }
/-- A `_use_posix_spawn` that takes each glibc for good -/
theorem usePosixSpawn_wrong3 : Refuted (usePosixSpawn_only pW 9) (usePosixSpawn_w3 pW 9) :=
  bad (usePosixSpawn_only pW 9), (), { tape := [yes, ok (tx ""), ok (tx "linux"), ok (ob 1), ok (ob 5), is 2, ok (ob 5), ok (ob 3), ok (ob 3), ok (ob 5), {}, ok (tx "linux"), yes, no] }
/-- A `_use_posix_spawn` that does not have the step `hasattr(_, 'posix_spawn')`, as if it gave None, no or 0 -/
theorem usePosixSpawn_wrong4 : Refuted (usePosixSpawn_only pW 9) (usePosixSpawn (skip "hasattr(_, 'posix_spawn')" pW) 9) :=
  bad (usePosixSpawn_only pW 9), (), { tape := [no] }
/-- A `_can_use_pidfd_open` that leaves the descriptor open -/
theorem canPidfd_wrong1 : Refuted (canPidfd_only pW) (canPidfd_w1 pW) :=
  bad (canPidfd_only pW), (), { tape := [yes, ok (ob 5), ok (ob 3), ok (ob 1)] }
/-- A `_can_use_pidfd_open` that gives False too when there are only too many open files -/
theorem canPidfd_wrong2 : Refuted (canPidfd_only pW) (canPidfd_w2 pW) :=
  bad (canPidfd_only pW), (), { tape := [yes, err "OSError" 2, ok (ob 0), yes] }
/-- A `_can_use_pidfd_open` that gives True after each error -/
theorem canPidfd_wrong3 : Refuted (canPidfd_only pW) (canPidfd_w3 pW) :=
  bad (canPidfd_only pW), (), { tape := [yes, err "OSError" 1, ok (ob 1), no] }
/-- A `_can_use_pidfd_open` that does not have the step `hasattr(_, 'pidfd_open')`, as if it gave None, no or 0 -/
theorem canPidfd_wrong4 : Refuted (canPidfd_only pW) (canPidfd (skip "hasattr(_, 'pidfd_open')" pW)) :=
  bad (canPidfd_only pW), (), { tape := [no] }
/-- A `_can_use_kqueue` that leaves the queue open -/
theorem canKqueue_wrong1 : Refuted (canKqueue_only pW) (canKqueue_w1 pW) :=
  bad (canKqueue_only pW), (), { tape := [yes, yes, yes, yes, yes, ok (ob 5), err "ValueError" 0, ok (ob 1)] }
/-- A `_can_use_kqueue` that gives True after each error of `control` -/
theorem canKqueue_wrong2 : Refuted (canKqueue_only pW) (canKqueue_w2 pW) :=
  bad (canKqueue_only pW), (), { tape := [yes, yes, yes, yes, yes, ok (.at 0 []), err "OSError" 2, ok (ob 0), yes] }
/-- A `_can_use_kqueue` that asks only for `kqueue` -/
theorem canKqueue_wrong3 : Refuted (canKqueue_only pW) (canKqueue_w3 pW) :=
  bad (canKqueue_only pW), (), { tape := [yes, no] }
/-- A `_can_use_kqueue` that does not have the step `hasattr(_, _)`, as if it gave None, no or 0 -/
theorem canKqueue_wrong4 : Refuted (canKqueue_only pW) (canKqueue (skip "hasattr(_, _)" pW)) :=
  bad (canKqueue_only pW), (), { tape := [no] }
end PyLean.CoreLibs.SubprocMod
