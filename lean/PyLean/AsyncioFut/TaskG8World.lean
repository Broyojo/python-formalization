import PyLean.AsyncioFut.TaskG8Spec2

/-!
# `tasks.py` group 8: concrete runs on the difftest's classes (`opsG8`, `g8c`)

Exact results and effects, in primitive terms, of `repr(task)`, `task.get_stack(limit=...)` and
`task.print_stack(limit=..., file=...)` on one world `w8` (tasks of class `T8`, coroutine stand-ins,
code objects, frames and tracebacks given by attribute tables). Each run was checked on CPython
3.15.2 with the same objects (`O8`/`C8`/`FileW` of `difftest/asynciofut_diff.py`, `linecache`
replaced by the same table). They pin what the generic theorems leave to the operations, and tell
the bodies from plausible wrong ones (newest frame first, limit counted from the wrong end, header
and frames on the same stream, the `wait_for`/`coro` order, the `cancelling` state when done, ...).
-/

namespace PyLean.AsyncioFut.H

/-- The value of a run, or `none` when it raised. -/
def res8 {α : Type} (r : CW × Except V α) : Option α :=
  match r.2 with
  | .ok a => some a
  | .error _ => none

/-- The class and arguments of the exception a run raised (`none` when it returned). -/
def err8 {α : Type} (r : CW × Except V α) : Option (ECls × List V) :=
  match r.2 with
  | .ok _ => none
  | .error (.exc j) => some ((r.1.ex j).cls, (r.1.ex j).args)
  | .error _ => none

/-- A frame object: `f_lineno`, `f_back`, `f_code`, `f_globals` (real frames run no code). -/
def fr8 (ln : Int) (back : V) : O8 :=
  O8.mk "frame" false ([("f_lineno", [.val (.int ln)]), ("f_back", [.val back]), ("f_code", [.val (.o8 1 false)]),
      ("f_globals", [.val .none])])

/-- The objects of `w8`: `0` a coroutine running in frame `2` (whose `f_back` is frame `3`); `1` its
code object (`f.py`, first line 3, name `co`); `4` a finished coroutine (code, no frame); `5` a
coroutine with no code and no name whose `gi_running` is `True`; `6` an object that is not a
coroutine; `7`, `8` a traceback `7 -> 8` over frames `3`, `2`; `10`-`14` five frames at the same
line (`14 -> 13 -> ... -> 10`). -/
def o8w : Nat → O8
  | 0 => O8.mk "C8" false ([("cr_code", [.val (.o8 1 false)]), ("__qualname__", [.val (.str "co")]),
        ("cr_frame", [.val (.o8 2 false)])])
  | 1 => O8.mk "code" false ([("co_filename", [.val (.str "f.py")]), ("co_firstlineno", [.val (.int 3)]),
        ("co_name", [.val (.str "co")])])
  | 2 => fr8 7 (.o8 3 false)
  | 3 => fr8 5 .none
  | 4 => O8.mk "C8" false ([("cr_code", [.val (.o8 1 false)]), ("__qualname__", [.val (.str "co")])])
  | 5 => O8.mk "C8" false ([("gi_running", [.val (.bool true)])])
  | 6 => O8.mk "O8" false []
  | 7 => O8.mk "traceback" false ([("tb_frame", [.val (.o8 3 false)]), ("tb_next", [.val (.o8 8 false)])])
  | 8 => O8.mk "traceback" false ([("tb_frame", [.val (.o8 2 false)]), ("tb_next", [.val .none])])
  | 10 => fr8 9 .none
  | 11 => fr8 9 (.o8 10 false)
  | 12 => fr8 9 (.o8 11 false)
  | 13 => fr8 9 (.o8 12 false)
  | 14 => fr8 9 (.o8 13 false)
  | 15 => O8.mk "C8" false ([("cr_code", [.val (.o8 1 false)]), ("__qualname__", [.val (.str "co")]),
        ("cr_frame", [.val (.o8 14 false)])])
  | _ => {}

/-- A pending `T8` task named `T` with no callbacks, whose `_coro` is `coro`. -/
def tk8 (coro : V) : TK := { isTask := true, py8 := true, logDestroy := false, name := .str "T", coro }

/-- The world: task `0` runs coroutine `0`; `1` is cancelling (one request) on the finished coroutine
`4` and waits for `CB(1)`; `2` has a nameless coroutine; `3` has a non-coroutine; `4` is named by a
tuple; `5` waits for itself and has no coroutine; `6` has no coroutine and failed with
`RuntimeError('boom')` whose traceback is `7 -> 8`; `7` has no coroutine and no exception; `8` runs
coroutine `15` (five frames at one line). `sys.stdout` is `FileW(0)`, `sys.stderr` `FileW(1)`;
`linecache.getline('f.py', 5, None)` is `'  x = 1\n'` (every other line `''`). -/
def w8 : CW :=
  { af := fun i => if i = 6 then { name := "Task", cbs := some i, st := .finished, exc := .exc 0 }
      else { name := "Task", cbs := some i }
    naf := 9, ncbl := 9
    ex := fun _ => { cls := .runtime, args := [.str "boom"], tb := .o8 7 false }
    nex := 1
    tk := fun i => match i with
      | 0 => tk8 (.o8 0 true)
      | 1 => { tk8 (.o8 4 true) with ncancel := 1, waiter := .ucb 1 }
      | 2 => tk8 (.o8 5 true)
      | 3 => tk8 (.o8 6 false)
      | 4 => { tk8 .none with name := .tup2 (.str "a") (.int 1) }
      | 5 => { tk8 .none with waiter := .afut 5 }
      | 8 => tk8 (.o8 15 true)
      | _ => tk8 .none
    o8 := o8w
    sout := .fobj 0
    serr := .fobj 1
    lcGet := fun fn ln _ => if fn = .str "f.py" ∧ ln = .int 5 then .ok "  x = 1\n" else .ok "" }

/-- The concrete dispatch used below. -/
abbrev P8 : Ops := opsG8 6

end PyLean.AsyncioFut.H
