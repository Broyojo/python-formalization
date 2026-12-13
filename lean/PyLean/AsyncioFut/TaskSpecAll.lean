import PyLean.AsyncioFut.TaskSpec2

/-!
# `all_tasks` (`Lib/asyncio/tasks.py:44-53`) over the sets' iteration orders

`list(_eager_tasks)` and the `WeakSet`'s iteration over a copy of its `set` of references visit the
members in hash-table order, which the model takes from the world (`CW.irank`, one stamp per
iteration, `iterOrder`); the result set is built with `set.add` (`SetAddSpec`, `SetAddRevisit`). Every concrete
clause was run on CPython 3.15.2 first.
-/

set_option linter.unusedSimpArgs false

namespace PyLean.AsyncioFut.H


theorem allTasks_run (P : Ops) (w : CW) (loop : V) :
    allTasks P loop w =
      bindR (if loop = .none then
          (if w.running = .none then raisedNew w .runtime [.str "no running event loop"]
           else (w, .ok w.running))
        else (w, .ok loop)) fun l w1 =>
      bindR (allLoop P l w1.nset (iterOrder w1 (w1.nit + 1) w1.sched ++ iterOrder w1 w1.nit w1.eager)
        { w1 with nit := w1.nit + 2, sets := upd w1.sets w1.nset [], nset := w1.nset + 1 }) fun _ w2 =>
      (w2, .ok (.set w1.nset)) := by
  simp only [allTasks, getRunningLoop, run_bind, run_ite, getW_run, bindR_ok, modW_run, allocSet]
  split
  · split
    · rfl
    · simp only [M.pure_run, bindR_ok]; rfl
  · simp only [M.pure_run, bindR_ok]; rfl

@[simp] theorem allLoop_nil (P : Ops) (loop : V) (j : Nat) (w : CW) :
    allLoop P loop j [] w = (w, .ok ()) := rfl

theorem allLoop_cons (P : Ops) (loop : V) (j : Nat) (t : V) (ts : List V) (w : CW) :
    allLoop P loop j (t :: ts) w =
      bindR (getLoopH P t w) fun l w1 =>
      bindR (if l = loop then
          bindR (P.meth t .done [] w1) fun d w2 => bindR (P.truth d w2) fun b w3 => (w3, .ok !b)
        else (w1, .ok false)) fun keep w4 =>
      bindR (if keep then
          bindR (setAdd P .res (w4.sets j) t w4) fun r w5 => match r with
            | some xs => ({ w5 with sets := upd w5.sets j xs, lay := w5.lay + 1 }, .ok ())
            | none => (w5, .ok ())
        else (w4, .ok ())) fun _ w6 => allLoop P loop j ts w6 := by
  simp only [allLoop, run_bind, run_ite, bindR_ok, bindR_ite, M.pure_run, getW_run]
  congr 1; funext l w1
  split
  · simp only [run_bind, bindR_assoc]
    rcases P.meth t .done [] w1 with ⟨w2, e | d⟩
    · rfl
    · simp only [bindR_ok]
      rcases P.truth d w2 with ⟨w3, e | b⟩
      · rfl
      · cases b
        · simp only [bindR_ok, Bool.not_false, ite_true, run_bind, getW_run]
          congr 1; funext r w5; cases r <;> rfl
        · simp [bindR]
  · simp

theorem getLoopH_int (n : Nat) (w : CW) (k : Int) :
    getLoopH (opsT n) (.int k) w =
      raisedNew (w.withExc { cls := .attribute, args := [.str (attrMsg "int" "get_loop")] }) .attribute
        [.str (attrMsg "int" "_loop")] := by
  simp [getLoopH, capture, getA0, attrErr, isAttrErr, raisedNew, CW.withExc, upd, typeName, Attr.pyName,
    bind, pure, getW, raiseNew, newExc, raise]

theorem getLoopH_str (n : Nat) (w : CW) (s : String) :
    getLoopH (opsT n) (.str s) w =
      raisedNew (w.withExc { cls := .attribute, args := [.str (attrMsg "str" "get_loop")] }) .attribute
        [.str (attrMsg "str" "_loop")] := by
  simp [getLoopH, capture, getA0, attrErr, isAttrErr, raisedNew, CW.withExc, upd, typeName, Attr.pyName,
    bind, pure, getW, raiseNew, newExc, raise]

theorem at_order (n : Nat) (w : CW) (l : Nat) (he : w.eager = [.int 3, .str "x"]) (hs : w.sched = []) :
    (allTasks (opsT (n + 2)) (.loop l) w).2 = .error (.exc (w.nex + 1)) ∧
    (allTasks (opsT (n + 2)) (.loop l) w).1.ex (w.nex + 1) =
      { cls := .attribute, args := [.str (attrMsg
        (if w.irank w.nit (.int 3) ≤ w.irank w.nit (.str "x") then "int" else "str") "_loop")] } := by
  rw [allTasks_run]
  simp only [reduceCtorEq, ite_false, bindR_ok, iterOrder, hs, he, sortBy_nil, sortBy_two, List.nil_append]
  split <;> simp [allLoop_cons, getLoopH_int, getLoopH_str, bindR, raisedNew, CW.withExc, upd]

theorem methT_done_afut (n : Nat) (w : CW) (i : Nat) (ht : (w.tk i).isTask = true) :
    methT (opsT n) (.afut i) .done [] w = (w, .ok (.bool ((w.af i).st ≠ .pending))) := by
  simp [methT, ht, meth0, afDone, getAF, getW, bind, pure]

theorem at_two (n : Nat) (w : CW) (a b l : Nat) (hab : a ≠ b) (ha : (w.tk a).isTask = true)
    (hb : (w.tk b).isTask = true) (hla : (w.af a).loop = .loop l) (hlb : (w.af b).loop = .loop l)
    (hsa : (w.af a).st = .pending) (hsb : (w.af b).st = .pending)
    (hs : w.sched = [.afut a, .afut b]) (he : w.eager = []) :
    allTasks (opsT (n + 3)) (.loop l) w =
      ({ w with nit := w.nit + 2, sets := upd w.sets w.nset (iterOrder w (w.nit + 1) [.afut a, .afut b]), nset := w.nset + 1, lay := w.lay + 2 }, .ok (.set w.nset)) := by
  have hba : b ≠ a := fun h => hab h.symm
  rw [allTasks_run]
  simp only [reduceCtorEq, ite_false, bindR_ok, iterOrder, hs, he, sortBy_nil, sortBy_two, List.append_nil]
  rw [show n + 3 = (n + 1) + 2 from rfl]
  split <;>
    simp [allLoop_cons, getLoopH_afut, hla, hlb, opsT_meth, methT_done_afut, ha, hb, hsa, hsb, truth0,
      setAdd_afut, upd_upd, hab, hba, bindR, Nat.add_assoc]

theorem at_filter (n : Nat) (w : CW) (a b c l m : Nat) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hml : m ≠ l) (ha : (w.tk a).isTask = true) (hb : (w.tk b).isTask = true) (hla : (w.af a).loop = .loop l) (hlb : (w.af b).loop = .loop l) (hlc : (w.af c).loop = .loop m)
    (hsa : (w.af a).st = .pending) (hsb : (w.af b).st ≠ .pending)
    (hs : w.sched = [.afut a, .afut c]) (he : w.eager = [.afut a, .afut b]) :
    allTasks (opsT (n + 3)) (.loop l) w =
      ({ w with nit := w.nit + 2, sets := upd w.sets w.nset [.afut a], nset := w.nset + 1, lay := w.lay + 1 }, .ok (.set w.nset)) := by
  have hba : b ≠ a := fun h => hab h.symm
  have hca : c ≠ a := fun h => hac h.symm
  have hcb : c ≠ b := fun h => hbc h.symm
  rw [allTasks_run]
  simp only [reduceCtorEq, ite_false, bindR_ok, iterOrder, hs, he, sortBy_two]
  rw [show n + 3 = (n + 1) + 2 from rfl]
  split <;> split <;>
    simp [allLoop_cons, getLoopH_afut, hla, hlb, hlc, opsT_meth, methT_done_afut, ha, hb, hsa, hsb, truth0,
      setAdd_afut, upd_upd, hab, hba, hac, hca, hbc, hcb, hml, bindR, Nat.add_assoc]


/-- **`all_tasks(loop=None)`** (`tasks.py:44-53`, the pure-Python `_py_all_tasks`). For every
`Ops`, world and argument: `loop` `None` becomes the running loop (`RuntimeError('no running event
loop')` without one); `list(_eager_tasks)` is taken in the set's iteration order (stamp `nit`); a
new `set` is built; the `WeakSet` iterates a copy of its references in that copy's order (stamp
`nit + 1`); for each of those, then each of the list, `futures._get_loop(t)` runs (its exception
propagates) and only when it is `loop` itself `t.done()` and its truth; a task that is not done is
added with `set.add` (`SetAddSpec`: hash, then identity and `==` at every visit of the world's
probe sequence, which may visit a member more than once; `SetAddRevisit`: a member visited twice
whose comparison is `False` and then `True` is found, so nothing is added).

For every world (so for every iteration order, hash and probe sequence), checked on 3.15.2: with
`_eager_tasks = {3, 'x'}` and no scheduled task, the `AttributeError` raised is `'int' object has
no attribute '_loop'` exactly when the int comes first in the iteration order, else the str's
(after the `get_loop` lookup failed with its own `AttributeError`); two pending scheduled tasks of
the loop are added to the new set in the copy's iteration order; with `_scheduled_tasks = [a, c]`
and `_eager_tasks = [a, b]`, `a` pending on the loop, `b` done on it and `c` on another loop, the
result is `{a}` (added once) for every order. -/
def AllTasksT : Prop :=
  (∀ (P : Ops) (w : CW) (loop : V),
    allTasks P loop w =
      bindR (if loop = .none then
          (if w.running = .none then raisedNew w .runtime [.str "no running event loop"]
           else (w, .ok w.running))
        else (w, .ok loop)) fun l w1 =>
      bindR (allLoop P l w1.nset (iterOrder w1 (w1.nit + 1) w1.sched ++ iterOrder w1 w1.nit w1.eager)
        { w1 with nit := w1.nit + 2, sets := upd w1.sets w1.nset [], nset := w1.nset + 1 }) fun _ w2 =>
      (w2, .ok (.set w1.nset))) ∧
  (∀ (P : Ops) (loop : V) (j : Nat) (w : CW), allLoop P loop j [] w = (w, .ok ())) ∧
  (∀ (P : Ops) (loop : V) (j : Nat) (t : V) (ts : List V) (w : CW),
    allLoop P loop j (t :: ts) w =
      bindR (getLoopH P t w) fun l w1 =>
      bindR (if l = loop then
          bindR (P.meth t .done [] w1) fun d w2 => bindR (P.truth d w2) fun b w3 => (w3, .ok !b)
        else (w1, .ok false)) fun keep w4 =>
      bindR (if keep then
          bindR (setAdd P .res (w4.sets j) t w4) fun r w5 => match r with
            | some xs => ({ w5 with sets := upd w5.sets j xs, lay := w5.lay + 1 }, .ok ())
            | none => (w5, .ok ())
        else (w4, .ok ())) fun _ w6 => allLoop P loop j ts w6) ∧
  SetAddSpec ∧ SetAddRevisit ∧ CmpSpec ∧
  (∀ (n : Nat) (w : CW) (l : Nat), w.eager = [.int 3, .str "x"] → w.sched = [] →
    (allTasks (opsT (n + 2)) (.loop l) w).2 = .error (.exc (w.nex + 1)) ∧
    (allTasks (opsT (n + 2)) (.loop l) w).1.ex (w.nex + 1) =
      { cls := .attribute, args := [.str (attrMsg
        (if w.irank w.nit (.int 3) ≤ w.irank w.nit (.str "x") then "int" else "str") "_loop")] }) ∧
  (∀ (n : Nat) (w : CW) (a b l : Nat), a ≠ b → (w.tk a).isTask = true → (w.tk b).isTask = true →
    (w.af a).loop = .loop l → (w.af b).loop = .loop l → (w.af a).st = .pending → (w.af b).st = .pending →
    w.sched = [.afut a, .afut b] → w.eager = [] →
    allTasks (opsT (n + 3)) (.loop l) w =
      ({ w with nit := w.nit + 2, sets := upd w.sets w.nset (iterOrder w (w.nit + 1) [.afut a, .afut b]), nset := w.nset + 1, lay := w.lay + 2 }, .ok (.set w.nset))) ∧
  (∀ (n : Nat) (w : CW) (a b c l m : Nat), a ≠ b → a ≠ c → b ≠ c → m ≠ l →
    (w.tk a).isTask = true → (w.tk b).isTask = true →
    (w.af a).loop = .loop l → (w.af b).loop = .loop l → (w.af c).loop = .loop m →
    (w.af a).st = .pending → (w.af b).st ≠ .pending →
    w.sched = [.afut a, .afut c] → w.eager = [.afut a, .afut b] →
    allTasks (opsT (n + 3)) (.loop l) w =
      ({ w with nit := w.nit + 2, sets := upd w.sets w.nset [.afut a], nset := w.nset + 1, lay := w.lay + 1 }, .ok (.set w.nset)))

theorem allTasksT_proven : AllTasksT :=
  ⟨allTasks_run, allLoop_nil, allLoop_cons, setAddSpec_proven, setAddRevisit_proven, cmpSpec_proven, at_order,
    at_two, at_filter⟩

end PyLean.AsyncioFut.H
