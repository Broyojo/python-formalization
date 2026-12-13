import PyLean.AsyncioFut.TaskG8World

/-! # `tasks.py` group 8: concrete runs on `w8` (`TaskG8World.lean`) and the default-stream refutation -/

namespace PyLean.AsyncioFut.H

/-! ## `repr(task)` -/

/-- `Task.__repr__` on `w8`: a running coroutine shows its frame's line; a cancelling task on a
finished coroutine shows `cancelling`, then `coro=<... done, defined at ...>` before `wait_for=`; a
coroutine with no code and no name shows `<C8 without __name__>() running` (`gi_running`); a
non-coroutine fails the `assert`; a tuple name raises the `%` `TypeError` (after `repr` of its first
item); a task waiting for itself shows `wait_for=...` (`recursive_repr`). -/
def TaskReprC8 : Prop :=
  res8 (P8.repr (.afut 0) w8) = some "<Task pending name='T' coro=<co() running at f.py:7>>" ∧
  res8 (P8.repr (.afut 1) w8) =
    some "<Task cancelling name='T' coro=<co() done, defined at f.py:3> wait_for=CB(1)>" ∧
  res8 (P8.repr (.afut 2) w8) = some "<Task pending name='T' coro=<<C8 without __name__>() running>>" ∧
  err8 (P8.repr (.afut 3) w8) = some (.assertion, []) ∧
  err8 (P8.repr (.afut 4) w8) =
    some (.typeE, [.str "not all arguments converted during string formatting (required 1, got 2)"]) ∧
  res8 (P8.repr (.afut 5) w8) = some "<Task pending name='T' wait_for=...>"

theorem taskReprC8_proven : TaskReprC8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## `get_stack` -/

/-- The items of the list a run returned. -/
def lst8 (r : CW × Except V V) : Option (List V) :=
  match r.2 with
  | .ok (.lst l) => some (r.1.lists l)
  | _ => none

/-- `Task.get_stack` on `w8`: the frames oldest first; a limit keeps the newest frames of a stack
(`1`, and the `float` `0.5`, keep only the newest), `0` none; with no coroutine frame the exception's
traceback is walked and a limit keeps its oldest frames; a `str` limit raises the comparison's
`TypeError`; no frame and no exception give `[]`. -/
def TaskGetStackC8 : Prop :=
  lst8 (P8.meth (.afut 0) .getStack [.none] w8) = some [.o8 3 false, .o8 2 false] ∧
  lst8 (P8.meth (.afut 0) .getStack [.int 1] w8) = some [.o8 2 false] ∧
  lst8 (P8.meth (.afut 0) .getStack [.int 0] w8) = some [] ∧
  lst8 (P8.meth (.afut 0) .getStack [.flt (PyLean.Binary64.F64.ofBits 0x3fe0000000000000)] w8) = some [.o8 2 false] ∧
  lst8 (P8.meth (.afut 6) .getStack [.none] w8) = some [.o8 3 false, .o8 2 false] ∧
  lst8 (P8.meth (.afut 6) .getStack [.int 1] w8) = some [.o8 3 false] ∧
  err8 (P8.meth (.afut 0) .getStack [.str "1"] w8) =
    some (.typeE, [.str "'<=' not supported between instances of 'str' and 'int'"]) ∧
  lst8 (P8.meth (.afut 7) .getStack [.none] w8) = some []

theorem taskGetStackC8_proven : TaskGetStackC8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## `print_stack` -/

/-- The strings written by a run, with the file each went to, and the `linecache` calls. -/
def out8 (r : CW × Except V V) : List (Nat × String) × List (List V) := (r.1.wlog, r.1.lclog)

/-- `Task.print_stack` on `w8`. With `file=None` the header goes to `sys.stdout` (`FileW(0)`) and the
frames to `sys.stderr` (`FileW(1)`), each `print` writing its text and then its `end`; `linecache`
is asked `checkcache('f.py')` once and `getline` once per frame (oldest first) with the frame's
globals; a non-blank line is shown stripped and indented by four spaces. A failed task prints
`Traceback for ...`, its traceback's frames and `RuntimeError: boom`. No frames and no exception:
only `No stack for ...`. Five frames at one line: three, then `[Previous line repeated 2 more
times]`. A file whose `write` fails propagates the exception before anything is written. -/
def TaskPrintStackC8 : Prop :=
  out8 (taskPrintStack P8 (g8c P8) 0 .none .none w8) =
    ([(0, "Stack for <Task pending name='T' coro=<co() running at f.py:7>> (most recent call last):"),
      (0, "\n"), (1, "  File \"f.py\", line 5, in co\n    x = 1\n"), (1, ""),
      (1, "  File \"f.py\", line 7, in co\n"), (1, "")],
     [[.str "f.py"], [.str "f.py", .int 5, .none], [.str "f.py", .int 7, .none]]) ∧
  (taskPrintStack P8 (g8c P8) 6 .none (.fobj 2) w8).1.wlog =
    [(2, "Traceback for <Task finished name='T' exception=RuntimeError('boom')> (most recent call last):"),
     (2, "\n"), (2, "  File \"f.py\", line 5, in co\n    x = 1\n"), (2, ""),
     (2, "  File \"f.py\", line 7, in co\n"), (2, ""), (2, "RuntimeError: boom\n"), (2, "")] ∧
  out8 (taskPrintStack P8 (g8c P8) 7 .none .none w8) =
    ([(0, "No stack for <Task pending name='T'>"), (0, "\n")], []) ∧
  (taskPrintStack P8 (g8c P8) 8 .none (.fobj 2) w8).1.wlog =
    [(2, "Stack for <Task pending name='T' coro=<co() running at f.py:9>> (most recent call last):"),
     (2, "\n"), (2, "  File \"f.py\", line 9, in co\n"), (2, ""), (2, "  File \"f.py\", line 9, in co\n"),
     (2, ""), (2, "  File \"f.py\", line 9, in co\n"), (2, ""),
     (2, "  [Previous line repeated 2 more times]\n"), (2, "")] ∧
  (let r := taskPrintStack P8 (g8c P8) 0 .none .none { w8 with wfail := fun _ => some (0, .valueE) }
   (err8 r, r.1.wlog)) = (some (.valueE, []), [])

theorem taskPrintStackC8_proven : TaskPrintStackC8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## The rows: generic whole-body clauses plus the concrete runs -/

/-- `Task.__repr__` (`tasks.py:137-138`): the generic clauses of `_task_repr`, `_task_repr_info`,
`_format_coroutine` and its helpers, and the concrete runs. -/
def TaskReprFullG8 : Prop := TaskReprRowG8 ∧ TaskReprC8

theorem taskReprFullG8_proven : TaskReprFullG8 := ⟨taskReprRowG8_proven, taskReprC8_proven⟩

/-- `Task.get_stack` (`tasks.py:158-179`): the generic clauses of `_task_get_stack` and the concrete
runs. -/
def TaskGetStackFullG8 : Prop := TaskGetStackRowG8 ∧ TaskGetStackC8

theorem taskGetStackFullG8_proven : TaskGetStackFullG8 :=
  ⟨taskGetStackRowG8_proven, taskGetStackC8_proven⟩

/-- `Task.print_stack` (`tasks.py:181-190`): the generic clauses of `_task_print_stack` and the
concrete runs (with the difftest's `traceback.print_list` / `format_exception_only` mirror). -/
def TaskPrintStackFullG8 : Prop := TaskPrintStackRowG8 ∧ TaskPrintStackC8

theorem taskPrintStackFullG8_proven : TaskPrintStackFullG8 :=
  ⟨taskPrintStackRowG8_proven, taskPrintStackC8_proven⟩

/-! ## The default stream of `print_stack` -/

/-- **Refuted.** `print_stack()` with no `file` writes all its output to one stream: the docstring
says "by default output is written to sys.stderr" (`tasks.py:181-189`), the documentation says
`sys.stdout` (`Doc/library/asyncio-task.rst:1361-1362`). Either reading needs every write of a run
to go to the same file. -/
def PrintStackOneStream : Prop :=
  ∀ (n : Nat) (w : CW) (i : Nat) (limit : V),
    ∀ a ∈ (taskPrintStack (opsG8 n) (g8c (opsG8 n)) i limit .none w).1.wlog,
    ∀ b ∈ (taskPrintStack (opsG8 n) (g8c (opsG8 n)) i limit .none w).1.wlog, a.1 = b.1

theorem printStackOneStream_refuted : ¬ PrintStackOneStream := by
  intro h
  have hw := congrArg Prod.fst taskPrintStackC8_proven.1
  simp only [out8] at hw
  have := h 6 w8 0 .none (0, "\n") (by rw [hw]; simp) (1, "") (by rw [hw]; simp)
  simp at this

end PyLean.AsyncioFut.H
