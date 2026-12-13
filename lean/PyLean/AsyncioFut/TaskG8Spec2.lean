import PyLean.AsyncioFut.TaskG8Spec1

/-!
# `tasks.py` group 8: `Task.get_stack` and `Task.print_stack`, whole bodies for every `Ops`/`G8`
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H

/-! ## `get_stack` -/

/-- One step of a `while` loop of `_task_get_stack` (`base_tasks.py:49-55, 59-65`), for every `G8`,
cursor, limit and world: a `None` cursor ends the loop; otherwise, when `limit` is not `None`,
`limit <= 0` (its exception propagates) ends it when true, else `limit - 1` becomes the limit; then
`item(cursor)` (the frame itself, or `tb.tb_frame`) is appended to the list and `next(cursor)`
(`f.f_back`, or `tb.tb_next`) is the new cursor. -/
def GsWalkG8 : Prop :=
  ∀ (G : G8) (item next : V → M V) (l n : Nat) (c limit : V) (w : CW),
    gsWalk G item next l (n + 1) c limit w =
      if c = .none then (w, .ok ()) else
      bindR (if limit ≠ .none then
          bindR (G.le0 limit w) fun b w1 =>
          if b then (w1, .ok none) else bindR (G.sub1 limit w1) fun l' w2 => (w2, .ok (some l'))
        else (w, .ok (some limit))) fun lim w1 =>
      match lim with
      | none => (w1, .ok ())
      | some limit' =>
        bindR (item c w1) fun x w2 =>
        let w3 := { w2 with lists := upd w2.lists l (w2.lists l ++ [x]) }
        bindR (next c w3) fun c' w4 => gsWalk G item next l n c' limit' w4

theorem gsWalkG8_proven : GsWalkG8 := by
  intro G item next l n c limit w
  simp only [gsWalk, lstPush, modW_run, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, bindR_assoc, bindR_ite', Bool.true_eq_false]

/-- The frame of `_task_get_stack` (`base_tasks.py:36-47`): `task._coro.cr_frame` when the coroutine
has one, else `.gi_frame`, else `.ag_frame`, else `None`; `task._coro` is read again at every use
(a lookup may rebind it). -/
def frameSel (G : G8) (i : Nat) (w : CW) : CW × Except V V :=
  bindR (hasattr8 G (w.tk i).coro "cr_frame" w) fun a w1 =>
  if a then G.ga (w1.tk i).coro "cr_frame" w1 else
  bindR (hasattr8 G (w1.tk i).coro "gi_frame" w1) fun b w2 =>
  if b then G.ga (w2.tk i).coro "gi_frame" w2 else
  bindR (hasattr8 G (w2.tk i).coro "ag_frame" w2) fun c w3 =>
  if c then G.ga (w3.tk i).coro "ag_frame" w3 else (w3, .ok .none)

/-- **`Task.get_stack(limit=limit)`** (`tasks.py:158-179`; `base_tasks._task_get_stack`,
`base_tasks.py:34-66`), whole body for every `G8`, world, task and limit: a new list object
`frames` (the next list index) first; the frame (`frameSel`); a frame not `None`: the `f_back` walk
(`GsWalkG8`, items the frames themselves), then the list reversed in place; else
`task._exception` (read now) not `None`: its `__traceback__`, then the `tb_next` walk appending
each `tb_frame`; else nothing. The list object is returned; an exception of any lookup, comparison
or subtraction propagates, the list left allocated. -/
def TaskGetStackG8 : Prop :=
  ∀ (G : G8) (w : CW) (i : Nat) (limit : V),
    taskGetStack G i limit w =
      let l := w.nlists
      let w0 : CW := { w with lists := upd w.lists l [], nlists := l + 1 }
      bindR (frameSel G i w0) fun f w1 =>
      if f ≠ .none then
        bindR (gsWalk G pure (fun f => G.ga f "f_back") l fuel8 f limit w1) fun _ w2 =>
        ({ w2 with lists := upd w2.lists l (w2.lists l).reverse }, .ok (.lst l))
      else if (w1.af i).exc ≠ .none then
        bindR (G.ga (w1.af i).exc "__traceback__" w1) fun tb w2 =>
        bindR (gsWalk G (fun tb => G.ga tb "tb_frame") (fun tb => G.ga tb "tb_next") l fuel8 tb limit w2)
          fun _ w3 => (w3, .ok (.lst l))
      else (w1, .ok (.lst l))


theorem taskGetStackG8_proven : TaskGetStackG8 := by
  intro G w i limit
  simp only [taskGetStack, frameSel, newLstN, getTK, getAF, modW_run, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, bindR_assoc, bindR_ite', Bool.true_eq_false]

/-- Row `Task.get_stack`. -/
def TaskGetStackRowG8 : Prop := TaskGetStackG8 ∧ GsWalkG8 ∧ HasattrG8

theorem taskGetStackRowG8_proven : TaskGetStackRowG8 :=
  ⟨taskGetStackG8_proven, gsWalkG8_proven, hasattrG8_proven⟩

/-! ## `print_stack` -/

/-- `print(s, file=file, end=e)`: `file` `None` means `sys.stdout` read now; a `None` stream writes
nothing; else `write(s)` then `write(e)`, an exception of the first skipping the second. -/
def PyPrintG8 : Prop :=
  ∀ (G : G8) (w : CW) (s : String) (file : V) (e : String),
    pyPrint G s file e w =
      let f := if file = .none then w.sout else file
      if f = .none then (w, .ok ()) else
      bindR (G.write f s w) fun _ w1 => G.write f e w1

theorem pyPrintG8_proven : PyPrintG8 := by
  intro G w s file e
  simp only [pyPrint, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, bindR_assoc, bindR_ite', Bool.true_eq_false]
  by_cases hf : file = .none <;> simp [hf] <;> rfl

/-- The `for` body of `_task_print_stack` (`base_tasks.py:73-81`) for frame `f`: `f.f_lineno`,
`f.f_code`, `co.co_filename`, `co.co_name` in that order; `filename not in checked` (hash; an
unhashable filename raises `TypeError`): add it, then `linecache.checkcache(filename)`; then
`f.f_globals` and `linecache.getline(filename, lineno, f_globals)`; the tuple
`(filename, lineno, name, line)` is appended. -/
def PsItemG8 : Prop :=
  ∀ (G : G8) (w : CW) (ex : List (V × V × V × String)) (checked : List V) (f : V),
    psItem G (ex, checked) f w =
      bindR (G.ga f "f_lineno" w) fun lineno w1 =>
      bindR (G.ga f "f_code" w1) fun co w2 =>
      bindR (G.ga co "co_filename" w2) fun filename w3 =>
      bindR (G.ga co "co_name" w3) fun name w4 =>
      bindR (if !hashable8 filename then
          raisedNew w4 .typeE [.str s!"unhashable type: '{typeName w4 filename}'"]
        else if !checked.any (fun y => pyIs w4 y filename || pyEqV w4 y filename) then
          bindR (G.checkcache filename w4) fun _ w5 => (w5, .ok (checked ++ [filename]))
        else (w4, .ok checked)) fun ch w5 =>
      bindR (G.ga f "f_globals" w5) fun g w6 =>
      bindR (G.getline filename lineno g w6) fun line w7 =>
      (w7, .ok (ex ++ [(filename, lineno, name, line)], ch))

theorem psItemG8_proven : PsItemG8 := by
  intro G w ex checked f
  simp only [psItem, setHas, raiseNew_run, bindR_raisedNew, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, bindR_assoc, bindR_ite', Bool.true_eq_false]

/-- The `for f in frames` loop over a list object (`list_iterator`): item `j` of the list as it is
when the iterator reaches it; past the end the loop ends. -/
def PsLoopLG8 : Prop :=
  ∀ (G : G8) (w : CW) (l n j : Nat) (acc : List (V × V × V × String) × List V),
    psLoopL G l (n + 1) j acc w =
      match (w.lists l)[j]? with
      | none => (w, .ok acc)
      | some f => bindR (psItem G acc f w) fun acc' w1 => psLoopL G l n (j + 1) acc' w1

theorem psLoopLG8_proven : PsLoopLG8 := by
  intro G w l n j acc
  simp only [psLoopL, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true]
  cases (w.lists l)[j]? <;> rfl

/-- The final loop: `print(line, file=file, end='')` for each line. -/
def printEach (G : G8) (file : V) : List String → CW → CW × Except V Unit
  | [], w => (w, .ok ())
  | x :: xs, w => bindR (pyPrint G x file "" w) fun _ w1 => printEach G file xs w1

/-- **`Task.print_stack(limit=limit, file=file)`** (`tasks.py:181-190`;
`base_tasks._task_print_stack`, `base_tasks.py:69-94`), whole body for every `Ops`, `G8`, world,
task, limit and file: `task.get_stack(limit=limit)` (through the task's class); the loop
(`PsLoopLG8`/`PsItemG8` over a list object, else over `Ops.iterL`); then `task._exception` read
now; the header (`No stack for <repr>` when nothing was extracted, else `Traceback for <repr> (most
recent call last):` with an exception, else `Stack for ...`; `repr(task)` taken in the branch)
printed to `file` (`None`: `sys.stdout`); then
`traceback.print_list(extracted_list, file=file)` with `file` as given (its own `None` means
`sys.stderr`); then with an exception, `traceback.format_exception_only(exc.__class__, exc)` and
each line printed with `end=''` to `file`. Returns `None`; every exception propagates at once. -/
def TaskPrintStackG8 : Prop :=
  ∀ (P : Ops) (G : G8) (w : CW) (i : Nat) (limit file : V),
    taskPrintStack P G i limit file w =
      bindR (P.meth (.afut i) .getStack [limit] w) fun s w1 =>
      bindR (match s with
        | .lst l => psLoopL G l fuel8 0 ([], []) w1
        | s => bindR (P.iterL s w1) fun xs w2 => psLoopIt G xs ([], []) w2) fun acc w2 =>
      let exc := (w2.af i).exc
      bindR (if acc.1.isEmpty then
          bindR (P.repr (.afut i) w2) fun r w3 => pyPrint G s!"No stack for {r}" file "\n" w3
        else if exc ≠ .none then
          bindR (P.repr (.afut i) w2) fun r w3 =>
            pyPrint G s!"Traceback for {r} (most recent call last):" file "\n" w3
        else
          bindR (P.repr (.afut i) w2) fun r w3 =>
            pyPrint G s!"Stack for {r} (most recent call last):" file "\n" w3) fun _ w4 =>
      bindR (G.printList acc.1 file w4) fun _ w5 =>
      if exc ≠ .none then
        bindR (G.fmtExcOnly exc w5) fun lines w6 =>
        bindR (printEach G file lines w6) fun _ w7 => (w7, .ok .none)
      else (w5, .ok .none)

theorem forM_print (G : G8) (file : V) (lines : List String) (w : CW) :
    (lines.forM fun line => pyPrint G line file "" : M Unit) w = printEach G file lines w := by
  induction lines generalizing w with
  | nil => rfl
  | cons x xs ih =>
    show bindR (pyPrint G x file "" w) (fun _ w1 => (xs.forM fun line => pyPrint G line file "" : M Unit) w1) = _
    simp only [printEach]
    rcases pyPrint G x file "" w with ⟨w1, e | u⟩
    · rfl
    · simp only [bindR_ok, ih]

theorem taskPrintStackG8_proven : TaskPrintStackG8 := by
  intro P G w i limit file
  simp only [taskPrintStack, getAF, forM_print, run_bind, run_ite, getW_run, H.M.pure_run, bindR_ok, ↓reduceIte, Bool.false_eq_true, Bool.not_false, Bool.not_true, bindR_assoc, bindR_ite', Bool.true_eq_false]
  cases (P.meth (.afut i) .getStack [limit] w) with
  | mk w1 r => cases r with
    | error e => rfl
    | ok s => cases s <;> rfl

/-- Row `Task.print_stack`. -/
def TaskPrintStackRowG8 : Prop :=
  TaskPrintStackG8 ∧ PsLoopLG8 ∧ PsItemG8 ∧ PyPrintG8

theorem taskPrintStackRowG8_proven : TaskPrintStackRowG8 :=
  ⟨taskPrintStackG8_proven, psLoopLG8_proven, psItemG8_proven, pyPrintG8_proven⟩

end PyLean.AsyncioFut.H
