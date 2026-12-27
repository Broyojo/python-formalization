import PyLean.TextLibs.Sh.Mutant
import PyLean.CoreLibs.SubprocMod.Tape0
import PyLean.CoreLibs.SubprocMod.StartSpec
import PyLean.CoreLibs.SubprocMod.StartWrongDefs

/-! Wrong functions: none of them fulfils the statement of the function that it is named after. -/

set_option maxRecDepth 20000

namespace PyLean.CoreLibs.SubprocMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.EmailMod
open PyLean.CoreLibs.Cli (cs)

/-- A `Popen._execute_child` that leaves the child that could not start as a zombie -/
theorem executeChild_wrong1 : Refuted (executeChild_only pW 9) (executeChild_w1 pW 9) :=
  bad (executeChild_only pW 9), ((ob 3), (ob 4), (.at 0 []), (.at 0 []), (.at 1 [1]), (tupV []), (ob 2), (.at 0 []), (ob 2), (ob 2), (.at 1 [0]), (.int 4), (.int (-1)), (.int (-1)), (ob 5), (ob 0), (.int (-1)), (.at 1 [1]), (.int 5), (.at 0 []), (.at 0 []), (.int (-1)), (.at 1 [0]), (.int (-1))), { tape := [yes, ok (ob 5), ok (.at 1 [0]), ok (tupV [(.int 8), (.int 9)]), ok (ob 1), ok (ob 1), yes, ok (ob 0), ok (ob 1), ok (ob 1), ok (ob 3), ok (ob 2), ok (ob 1), ok (ob 5), ok (ob 3), ok (ob 4), ok (ob 5), ok (ob 4), ok (ob 3), ok (ob 3), no, ok (ob 5), yes, ok (ob 5), err "ValueError" 1] }
/-- A `Popen._execute_child` that does not note that a program without a directory needs the search in the path, and spawns it -/
theorem executeChild_wrong2 : Refuted (executeChild_only pW 9) (executeChild_w2 pW 9) :=
  bad (executeChild_only pW 9), ((ob 4), (ob 1), (tx ""), (.at 0 []), (.at 1 [0]), (tupV []), (.at 0 []), (.at 0 []), (ob 5), (ob 4), (.at 1 [0]), (.int 5), (.int 5), (.int 4), (.int 5), (.int (-1)), (.int (-1)), (ob 1), (.at 0 []), (.at 0 []), (.at 0 []), (.int (-1)), (.at 1 [0]), (.int (-1))), { tape := [yes, ok (ob 0), ok (.at 1 [1]), ok (ob 4), yes, ok (ob 5)] }
/-- A `Popen._execute_child` that keeps its copy of the end for writing, so that the read never ends -/
theorem executeChild_wrong3 : Refuted (executeChild_only pW 9) (executeChild_w3 pW 9) :=
  bad (executeChild_only pW 9), ((ob 2), (ob 4), (tx ""), (.at 0 []), (.at 1 [0]), (tupV []), (.at 0 []), (ob 5), (ob 5), (ob 1), (.at 1 [0]), (.int (-1)), (.int 5), (.int 4), (ob 1), (.int 3), (ob 4), (.at 1 [0]), (.at 0 []), (lstV [(.int 1)]), (.at 0 []), (.int (-1)), (.at 1 [0]), (.int (-1))), { tape := [yes, ok (ob 3), ok (.at 1 [0]), ok (tupV [(.int 8), (.int 9)]), err "OSError" 0, ok (ob 3), ok (ob 4)] }
/-- A `Popen._execute_child` that names the program as the file also when the directory was missing -/
theorem executeChild_wrong4 : Refuted (executeChild_only pW 9) (executeChild_w4 pW 9) :=
  bad (executeChild_only pW 9), ((ob 2), (ob 3), (ob 5), (ob 5), (.at 1 [0]), (tupV []), (.at 0 []), (.at 0 []), (ob 1), (ob 5), (.at 1 [0]), (.int (-1)), (.int 3), (.int 3), (.int (-1)), (.int 5), (.int 5), (.at 1 [1]), (.at 0 []), (.at 0 []), (.int 5), (ob 2), (.at 1 [0]), (.int (-1))), { tape := [yes, ok (ob 2), ok (.at 1 [1]), ok (ob 5), yes, ok (tupV [(.int 8), (.int 9)]), ok (ob 2), ok (ob 0), yes, ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 0), ok (ob 0), ok (ob 2), ok (ob 5), ok (ob 0), ok (ob 5), ok (ob 5), ok (ob 1), ok (ob 5), ok (ob 0), yes, is 50001, ok (ob 4), yes, ok (ob 0), ok (tupV [(ob 0), (ob 2)]), ok (ob 4), yes, ok (ob 3), ok (tupV [(ob 2)]), ok (ob 4), ok (ob 0), ok (ob 1), ok (ob 5), yes, ok (.int 0), yes, ok (errV "OSError" 0)] }
/-- A `Popen._execute_child` that takes the name with a `=` into the environment -/
theorem executeChild_wrong5 : Refuted (executeChild_only pW 9) (executeChild_w5 pW 9) :=
  bad (executeChild_only pW 9), ((ob 3), (ob 0), (tx ""), (ob 4), (ob 1), (tupV []), (ob 5), (ob 5), (ob 2), (ob 1), (.at 1 [0]), (.int 3), (.int (-1)), (.int (-1)), (.int (-1)), (.int 5), (.int 5), (ob 1), (.int 5), (.at 0 []), (.int 5), (.int 18), (.at 1 [0]), (.int (-1))), { tape := [no, yes, ok (ob 2), ok (.at 1 [0]), ok (tupV [(.int 8), (.int 9)]), ok (ob 3), ok (ob 5), item (tupV [(ob 3), (ob 5)]), ok (ob 5), yes, ok (ob 2), ok (ob 2)] }
/-- A `Popen._execute_child` that reads only one piece -/
theorem executeChild_wrong6 : Refuted (executeChild_only pW 9) (executeChild_w6 pW 9) :=
  bad (executeChild_only pW 9), ((ob 2), (ob 2), (tx ""), (.at 0 []), (ob 1), (tupV []), (.at 0 []), (.at 0 []), (ob 1), (ob 3), (.at 1 [0]), (.int (-1)), (.int 3), (.int (-1)), (.int 5), (.int 5), (.int 5), (.at 1 [0]), (.at 0 []), (lstV [(.int 1)]), (.int 5), (.int (-1)), (.at 1 [0]), (.int (-1))), { tape := [no, yes, ok (ob 1), ok (.at 1 [0]), ok (tupV [(.int 8), (.int 9)]), ok (ob 1), ok (ob 2), yes, ok (ob 1), ok (ob 4), ok (ob 5), ok (ob 2), ok (ob 2), ok (ob 4), ok (ob 1), ok (ob 5), ok (ob 0), ok (ob 4), ok (ob 1), ok (ob 0), ok (ob 1), yes, is 5, err "ValueError" 0, ok (ob 4)] }
/-- A `Popen._execute_child` that does not have the step `_[_]`, as if it gave None, no or 0 -/
theorem executeChild_wrong7 : Refuted (executeChild_only pW 9) (executeChild (skip "_[_]" pW) 9) :=
  bad (executeChild_only pW 9), ((ob 5), (ob 3), (.at 0 []), (.at 0 []), (ob 1), (tupV []), (ob 2), (.at 0 []), (ob 2), (ob 0), (.at 1 [0]), (.int 3), (.int 4), (.int 3), (ob 2), (.int 5), (.int (-1)), (.at 1 [0]), (.int 5), (.at 0 []), (.at 0 []), (.int (-1)), (.at 1 [0]), (.int (-1))), { tape := [yes, err "OSError" 2] }
/-- A `Popen.__init__` that closes descriptors that were given to it as `stdin` after a failed start -/
theorem popenInit_wrong1 : Refuted (popenInit_only pW 9) (popenInit_w1 pW 9) :=
  bad (popenInit_only pW 9), ((ob 2), (ob 2), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none), { tape := [ok (.at 1 [1]), ok (ob 1), ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 4), yes, yes, ok (ob 4), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 2), ok (ob 3), ok (ob 5), ok (ob 4), ok (.at 1 [1]), ok (ob 2), ok (ob 5), ok (ob 2), ok (ob 3), ok (ob 5), no, ok (tupV [(.int 4), (ob 0), (.int 4), (.int (-1)), (.int (-1)), (.int 3)]), yes, ok (ob 0), ok (ob 5), ok (.at 1 [1]), ok (ob 1), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (.at 1 [0]), no, no, no, no] }
/-- A `Popen.__init__` that closes the child's ends a second time -/
theorem popenInit_wrong2 : Refuted (popenInit_only pW 9) (popenInit_w2 pW 9) :=
  bad (popenInit_only pW 9), ((ob 0), (ob 4), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none), { tape := [ok (.at 1 [1]), ok (ob 4), ok (ob 5), ok (ob 1), ok (ob 4), ok (ob 1), yes, yes, ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 2), ok (ob 4), ok (.at 1 [0]), ok (ob 3), ok (ob 0), ok (.at 1 [0]), ok (tupV [(.int 3), (.int 5), (.int (-1)), (.int (-1)), (.int (-1)), (.int 5)]), ok (ob 3), ok (ob 5), ok (tx "utf-8"), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (.at 1 [1])] }
/-- A `Popen.__init__` that leaves the files open after a failed start -/
theorem popenInit_wrong3 : Refuted (popenInit_only pW 9) (popenInit_w3 pW 9) :=
  bad (popenInit_only pW 9), ((ob 0), (ob 4), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none), { tape := [ok (.at 1 [1]), ok (ob 4), ok (ob 5), ok (ob 1), ok (ob 4), ok (ob 1), yes, yes, ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 4), ok (ob 3), ok (ob 5), ok (ob 1), ok (ob 0), ok (ob 2), ok (ob 4), ok (.at 1 [0]), ok (ob 3), ok (ob 0), ok (.at 1 [0]), ok (tupV [(.int 3), (.int 5), (.int (-1)), (.int (-1)), (.int (-1)), (.int 5)]), ok (ob 3), ok (ob 5), ok (tx "utf-8"), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (.at 0 []), ok (.at 1 [1])] }
/-- A `Popen.__init__` that gives the file with line buffering a buffer of one byte -/
theorem popenInit_wrong4 : Refuted (popenInit_only pW 9) (popenInit_w4 pW 9) :=
  bad (popenInit_only pW 9), ((ob 3), (ob 5), (some (.int 1)), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none), { tape := [ok (.at 1 [1]), ok (ob 4), ok (ob 0), ok (ob 0), ok (ob 4), ok (ob 3), yes, yes, ok (ob 4), ok (ob 2), ok (ob 1), ok (ob 4), ok (ob 0), ok (ob 2), ok (ob 2), ok (ob 3), ok (ob 0), ok (ob 3), ok (.at 1 [1]), ok (ob 4), ok (ob 5), ok (ob 0), ok (ob 3), ok (ob 4), yes, ok (tupV [(.int 5), (.int 4), (.int (-1)), (.int (-1)), (.int (-1)), (.int (-1))]), ok (ob 1), ok (ob 2), ok (ob 2), no, ok (ob 5)] }
/-- A `Popen.__init__` that takes a negative id of the user -/
theorem popenInit_wrong5 : Refuted (popenInit_only pW 9) (popenInit_w5 pW 9) :=
  bad (popenInit_only pW 9), ((ob 0), (ob 0), (some (.int (-1))), (some (ob 1)), (some (.int (-1))), (some (.int 5)), (some (.int (-2))), (some (ob 2)), (some (.at 1 [1])), (some (.at 1 [0])), (some (ob 4)), (some (.at 0 [])), (some (.at 0 [])), (some (.at 0 [])), (some (.int 0)), (some (.at 1 [0])), (some (.at 1 [0])), (some (tupV [])), (some (.int (-1))), (some (.at 0 [])), (some (.at 0 [])), (some (.at 0 [])), (some (.at 0 [])), (some (.at 1 [0])), (some (.int (-1))), (some (.int 4096)), (some (.int 0))), { tape := [ok (.at 1 [1]), ok (ob 0), ok (ob 4), ok (ob 4), ok (ob 1), ok (ob 3), yes, yes, ok (ob 2), ok (ob 2), ok (ob 3), ok (ob 5), ok (ob 4), ok (ob 4), ok (ob 4), ok (ob 5), ok (ob 1), ok (ob 4), ok (ob 1), no, ok (ob 2), ok (ob 5), ok (.at 1 [1]), yes, no, yes] }
/-- A `Popen.__init__` that has `text` before `encoding` as the text mode -/
theorem popenInit_wrong6 : Refuted (popenInit_only pW 9) (popenInit_w6 pW 9) :=
  bad (popenInit_only pW 9), ((ob 2), (ob 2), (some (.int (-1))), (some (.at 0 [])), (some (.int (-1))), (some (.int (-1))), (some (.int 5)), (some (ob 0)), (some (.at 1 [1])), (some (ob 3)), (some (ob 4)), (some (.at 0 [])), (some (tx "")), (some (.at 0 [])), (some (.int 0)), (some (ob 1)), (some (.at 1 [0])), (some (tupV [])), (some (.at 0 [])), (some (.at 0 [])), (some (.at 0 [])), (some (ob 1)), (some (.at 0 [])), (some (ob 3)), (some (.int (-1))), (some (.int (-1))), (some (.at 0 []))), { tape := [ok (.at 1 [1]), ok (ob 4), ok (ob 0), ok (ob 5), ok (ob 3), ok (ob 2), yes, yes, ok (ob 0), ok (ob 5), ok (ob 4), ok (ob 5), ok (ob 5), ok (ob 4), ok (ob 2), ok (ob 0), ok (ob 2), no, yes, err "OSError" 2] }
/-- A `Popen.__init__` that does not have the step `_can_fork_exec`, as if it gave None, no or 0 -/
theorem popenInit_wrong7 : Refuted (popenInit_only pW 9) (popenInit (skip "_can_fork_exec" pW) 9) :=
  bad (popenInit_only pW 9), ((ob 3), (ob 0), none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none, none), { tape := [ok (.at 1 [0]), ok (ob 0), txt ""] }
end PyLean.CoreLibs.SubprocMod
