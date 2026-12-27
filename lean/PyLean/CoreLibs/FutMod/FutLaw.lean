import PyLean.CoreLibs.ThreadMod.EventLaw
import PyLean.CoreLibs.FutMod.FutureWrongDefs

/-! The law of `Future` for all schedules of threads that call `set_result`, `set_exception`, `cancel`, `set_running_or_notify_cancel` and `result` on one future: its statement, and the bodies as a machine. The frame is that of ThreadMod/Sched.lean. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run tryX finallyX Tries tries_congr cs)
open PyLean.CoreLibs.SubprocMod (isExcP)

abbrev sP : V := .at 2 (cs "PENDING")
abbrev sR : V := .at 2 (cs "RUNNING")
abbrev sC : V := .at 2 (cs "CANCELLED")
abbrev sN : V := .at 2 (cs "CANCELLED_AND_NOTIFIED")
abbrev sF : V := .at 2 (cs "FINISHED")
/-- `_state`, `_result`, `_exception`; who has the lock of `_condition`; `q`, the threads that wait and that nobody has woken, and `w`, those that `notify_all` has woken and that do not have the lock again. `_waiters` is empty: nobody is in `wait` or `as_completed`. -/
structure FS where
  st : V := sP
  res : V := noneV
  exc : V := noneV
  lock : Option Nat := none
  q : List Nat := []
  w : List Nat := []
  deriving DecidableEq
/-- `set b v`: `set_exception(v)` if `b`, else `set_result(v)`; `result limit`: None, or the timeout -/
inductive FCall where
  | set (b : Bool) (v : V) | cancel | run | result (limit : Option Int)
  deriving DecidableEq
/-- `Condition.wait` in the steps that others can see: the thread frees the lock and waits; when it is woken, or when its time ends, if there is one, it takes the lock again. A thread that was woken may be told either answer if it has a timeout. -/
def fwait (t : Nat) (limit : Option V) (s : FS) : List (Option Ans × FS) :=
  if t ∈ s.w then (if s.lock = none then
      [(some (.ok (boolV true)), { s with lock := some t, w := s.w.filter (· ≠ t) })] ++ (if limit ≠ some noneV then [(some (.ok (boolV false)), { s with lock := some t, w := s.w.filter (· ≠ t) })] else []) else [])
  else if t ∈ s.q then (if s.lock = none ∧ limit ≠ some noneV then [(some (.ok (boolV false)), { s with lock := some t, q := s.q.filter (· ≠ t) })] else [])
  else [(none, { s with lock := none, q := s.q ++ [t] })]
def fexec (t : Nat) (r : Req) (s : FS) : List (Option Ans × FS) := match r with
  | .attr n _ => [(some (.ok (if n = "_state" then s.st else if n = "_result" then s.res else if n = "_exception" then s.exc else if n = "_waiters" then lstV [] else condV)), s)]
  | .set n _ v => [(some (.ok noneV), if n = "_state" then { s with st := v } else if n = "_result" then { s with res := v } else { s with exc := v })]
  | .call n a => if n = "_.__enter__()" then (if s.lock = none then [(some (.ok (boolV true)), { s with lock := some t })] else [])
    else if n = "_.__exit__(_)" then [(some (.ok noneV), { s with lock := none })]
    else if n = "_.notify_all()" then [(some (.ok noneV), { s with q := [], w := s.w ++ s.q })]
    else if n = "_.notify()" then [(some (.ok noneV), { s with q := s.q.drop 1, w := s.w ++ s.q.take 1 })]
    else if n = "_.wait(_)" then fwait t a[1]? s
    else [(some (.ok noneV), s)]
def doneV (v : V) : Bool := v = sC ∨ v = sN ∨ v = sF
def textOf : V → T | .at 2 t => t | _ => []
def reprF : T := cs "<Future>"
/-- The world of thread `t`: `__get_result` is its mirrored body, a list of waiters has no item, and the text of the future in the InvalidStateError is not computed. -/
def FW (t : Nat) : World Rec V := { RW [] t with
  next := fun _ => pure none
  text := fun v => pure (textOf v)
  repr := fun _ => pure reprF
  test := fun n a => if n = "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}" then pure (doneV (a.headD noneV))
    else if n = "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED'}" then pure (decide (a.headD noneV = sC ∨ a.headD noneV = sN)) else (RW [] t).test n a
  call := fun n a => if n = "_.__get_result()" then futureGetResult (RW [] t) (a.headD noneV) else (RW [] t).call n a }
/-- The bodies: `set_result` and `set_exception`, `cancel`, `result` -/
structure Bodies where
  res : Nat → World Rec V → V × V → M Rec V V := fun n W => futureSetResult W n
  exc : Nat → World Rec V → V × V → M Rec V V := fun n W => futureSetException W n
  cancel : World Rec V → V → M Rec V V := fun W => futureCancel W
  result : World Rec V → V × Option V → M Rec V V := fun W => futureResult W
def fbody (B : Bodies) (n t : Nat) : FCall → M Rec V V
  | .set false v => B.res n (FW t) (selfV, v)
  | .set true v => B.exc n (FW t) (selfV, v)
  | .cancel => B.cancel (FW t) selfV
  | .run => futureSetRunningOrNotifyCancel (FW t) n selfV
  | .result l => B.result (FW t) (selfV, some (limitV l))
def fsys (B : Bodies) : Sys FS FCall := ⟨fbody B, fexec⟩

/-! ### The law -/

inductive Fin where
  | cancelled | value (v : V) | raised (e : V)
  deriving DecidableEq
/-- The outcome that a future in this state has -/
def finOf (s : FS) : Option Fin := if s.st = sC ∨ s.st = sN then some .cancelled else if s.st = sF then (if s.exc = noneV then some (.value s.res) else some (.raised s.exc)) else none
/-- What a call of `set_exception(v)` or `set_result(v)` makes the outcome: an exception of None is no exception -/
def target (b : Bool) (v : V) : Fin := if b = true then (if v = noneV then .value noneV else .raised v) else .value v
def cancelErr : V := excV "CancelledError" []
def timeErr : V := excV "TimeoutError" []
def stateErr (v : V) : V := excV "InvalidStateError" [.at 2 (textOf v ++ cs ": " ++ reprF)]
def runErr : V := excV "RuntimeError" [.at 2 (cs "Future in unexpected state")]
/-- What `raise v` raises -/
def raiseV (v : V) : V := if isExcP "BaseException" v = true then v else excV "TypeError" [.at 2 (cs "exceptions must derive from BaseException")]
/-- The answer `o` of a call that has ended belongs to the outcome `F` of the future. -/
def Fits (F : Option Fin) : FCall → Ans → Prop
  | .set b v, o => o = .ok noneV ∧ F = some (target b v) ∨ F ≠ none ∧ ∃ s, o = .error (stateErr s)
  | .cancel, o => o = .ok (boolV true) ∧ F = some .cancelled ∨ o = .ok (boolV false)
  | .run, o => o = .ok (boolV true) ∨ o = .ok (boolV false) ∧ F = some .cancelled ∨ o = .error runErr
  | .result l, o => F = some .cancelled ∧ o = .error cancelErr ∨ (∃ v, F = some (.value v) ∧ o = .ok v) ∨ (∃ e, F = some (.raised e) ∧ o = .error (raiseV e)) ∨ l ≠ none ∧ o = .error timeErr
def isSet : FCall → Bool | .set _ _ => true | _ => false
/-- The calls of `set_result` and `set_exception` that raised nothing -/
def wins (l : List (Nat × FCall × Ans)) : List (Nat × FCall × Ans) := l.filter fun x => isSet x.2.1 && decide (x.2.2 = .ok noneV)
def FutureLawOf (B : Bodies) : Prop := ∀ g : G FS FCall, Reach (fsys B) {} g →
  (∀ x ∈ g.log, Fits (finOf g.s) x.2.1 x.2.2) ∧ (wins g.log).length ≤ 1 ∧ (g.s.lock = none → finOf g.s ≠ none → g.s.q = [])
def FutureLaw : Prop := FutureLawOf {}

/-! ### The machine -/

inductive FPc where
  | s0 (b : Bool) (v : V) | s1 (b : Bool) (v k : V) | s2 (b : Bool) (v k : V) | sx (k : V) | s3 (b : Bool) (v k : V) | s4 (k : V) | s5 (k : V) | s6 (k w : V) | s7 (k : V) | s8 (k k2 : V)
  | c0 | c1 (k : V) | c2 (k : V) | c3 (k : V) | c4 (k : V) | c5 (k : V) | c6 (k k2 : V)
  | r0 | r1 (k : V) | r2 (k : V) | r3 (k : V) | r4 (k : V) | r5 (k w : V) | r6 (k : V) | r7 (k : V) | r8 (k : V) | r9 (k i : V) | r10 (k i v : V)
  /-- `a`: after `wait` -/
  | g0 (l : V) | g1 (l k : V) | g2 (l k : V) (a : Bool) | g3 (l k : V) (a : Bool) | g4 (k : V) | g5 (k : V) | g6 (k : V) | g7 (l k : V) | g8 (l k k2 : V)
  /-- `__exit__` after a value or an exception, or before `_invoke_callbacks` -/
  | x (k r : V) | xe (k e : V) | xi (k r : V) | i (r : V)
  | done (o : Ans)
def finit (_ : Nat) : FCall → FPc | .set b v => .s0 b v | .cancel => .c0 | .run => .r0 | .result l => .g0 (limitV l)
def fview : FPc → Req ⊕ Ans
  | .s0 _ _ => .inl (.attr "_condition" selfV)
  | .s1 _ _ k => .inl (.call "_.__enter__()" [k])
  | .s2 _ _ _ => .inl (.attr "_state" selfV)
  | .sx _ => .inl (.attr "_state" selfV)
  | .s3 b v _ => .inl (.set (if b = true then "_exception" else "_result") selfV v)
  | .s4 _ => .inl (.set "_state" selfV sF)
  | .s5 _ => .inl (.attr "_waiters" selfV)
  | .s6 _ w => .inl (.call "iter(_)" [w])
  | .s7 _ => .inl (.attr "_condition" selfV)
  | .s8 _ k2 => .inl (.call "_.notify_all()" [k2])
  | .c0 => .inl (.attr "_condition" selfV)
  | .c1 k => .inl (.call "_.__enter__()" [k])
  | .c2 _ => .inl (.attr "_state" selfV)
  | .c3 _ => .inl (.attr "_state" selfV)
  | .c4 _ => .inl (.set "_state" selfV sC)
  | .c5 _ => .inl (.attr "_condition" selfV)
  | .c6 _ k2 => .inl (.call "_.notify_all()" [k2])
  | .r0 => .inl (.attr "_condition" selfV)
  | .r1 k => .inl (.call "_.__enter__()" [k])
  | .r2 _ => .inl (.attr "_state" selfV)
  | .r3 _ => .inl (.set "_state" selfV sN)
  | .r4 _ => .inl (.attr "_waiters" selfV)
  | .r5 _ w => .inl (.call "iter(_)" [w])
  | .r6 _ => .inl (.attr "_state" selfV)
  | .r7 _ => .inl (.set "_state" selfV sR)
  | .r8 _ => .inl (.call "id(_)" [selfV])
  | .r9 _ _ => .inl (.attr "_state" selfV)
  | .r10 _ i v => .inl (.call "LOGGER.critical(_, _, _)" [.at 2 (cs "Future %s in unexpected state: %s"), i, v])
  | .g0 _ => .inl (.attr "_condition" selfV)
  | .g1 _ k => .inl (.call "_.__enter__()" [k])
  | .g2 _ _ _ => .inl (.attr "_state" selfV)
  | .g3 _ _ _ => .inl (.attr "_state" selfV)
  | .g4 _ => .inl (.attr "_exception" selfV)
  | .g5 _ => .inl (.attr "_exception" selfV)
  | .g6 _ => .inl (.attr "_result" selfV)
  | .g7 _ _ => .inl (.attr "_condition" selfV)
  | .g8 l _ k2 => .inl (.call "_.wait(_)" [k2, l])
  | .x k _ => .inl (.call "_.__exit__(_)" [k, noneV])
  | .xe k e => .inl (.call "_.__exit__(_)" [k, e])
  | .xi k _ => .inl (.call "_.__exit__(_)" [k, noneV])
  | .i _ => .inl (.call "_._invoke_callbacks()" [selfV])
  | .done o => .inr o
def fnext (_ : Nat) : FPc → V → FPc
  | .s0 b v, k => .s1 b v k
  | .s1 b v k, _ => .s2 b v k
  | .s2 b v k, st => if doneV st = true then .sx k else .s3 b v k
  | .sx k, st => .xe k (stateErr st)
  | .s3 _ _ k, _ => .s4 k
  | .s4 k, _ => .s5 k
  | .s5 k, w => .s6 k w
  | .s6 k _, _ => .s7 k
  | .s7 k, k2 => .s8 k k2
  | .s8 k _, _ => .xi k noneV
  | .c0, k => .c1 k
  | .c1 k, _ => .c2 k
  | .c2 k, st => if st = sR then .x k (boolV false) else if st = sF then .x k (boolV false) else .c3 k
  | .c3 k, st => if st = sC then .x k (boolV true) else if st = sN then .x k (boolV true) else .c4 k
  | .c4 k, _ => .c5 k
  | .c5 k, k2 => .c6 k k2
  | .c6 k _, _ => .xi k (boolV true)
  | .r0, k => .r1 k
  | .r1 k, _ => .r2 k
  | .r2 k, st => if st = sC then .r3 k else .r6 k
  | .r3 k, _ => .r4 k
  | .r4 k, w => .r5 k w
  | .r5 k _, _ => .x k (boolV false)
  | .r6 k, st => if st = sP then .r7 k else .r8 k
  | .r7 k, _ => .x k (boolV true)
  | .r8 k, i => .r9 k i
  | .r9 k i, v => .r10 k i v
  | .r10 k _ _, _ => .xe k runErr
  | .g0 l, k => .g1 l k
  | .g1 l k, _ => .g2 l k false
  | .g2 l k a, st => if st = sC then .xe k cancelErr else if st = sN then .xe k cancelErr else .g3 l k a
  | .g3 l k a, st => if st = sF then .g4 k else if a = true then .xe k timeErr else .g7 l k
  | .g4 k, e => if (e == noneV) = false then .g5 k else .g6 k
  | .g5 k, e => if isExcP "BaseException" e = true then .xe k e else .xe k (excV "TypeError" [.at 2 (cs "exceptions must derive from BaseException")])
  | .g6 k, v => .x k v
  | .g7 l k, k2 => .g8 l k k2
  | .g8 l k _, _ => .g2 l k true
  | .x _ r, _ => .done (.ok r)
  | .xe _ e, _ => .done (.error e)
  | .xi _ r, _ => .i r
  | .i r, _ => .done (.ok r)
  | .done o, _ => .done o
def fmach : Mach FCall FPc := ⟨finit, fview, fnext⟩
theorem fdone (t : Nat) (o : Ans) (h : List V) : h.foldl (fnext t) (.done o) = .done o := by
  induction h with | nil => rfl | cons _ _ ih => exact ih

/-! ### The machine is the bodies -/
section
variable {t : Nat} {n : String} {o v : V} {a : List V} {u : Rec} {e : V → Rec → Prop}
theorem fw_attr {k : V → Rec → Prop} : Tries ((FW t).attr n o u) k e ↔ Tries (asksFor (.attr n o) u) k e := Iff.rfl
theorem fw_set {k : Unit → Rec → Prop} : Tries ((FW t).setattr n o v u) k e ↔ Tries (asksFor (.set n o v) u) (fun _ u => k () u) e := tr_set (out := []) (t := t)
theorem fw_get {k : V → Rec → Prop} : Tries ((FW t).call "_.__get_result()" [o] u) k e ↔ Tries (futureGetResult (RW [] t) o u) k e := Iff.rfl
theorem fw_call {k : V → Rec → Prop} (h : n ≠ "_.__get_result()") : Tries ((FW t).call n a u) k e ↔ Tries ((RW [] t).call n a u) k e := by
  show Tries ((if n = "_.__get_result()" then _ else _ : M Rec V V) u) k e ↔ _; rw [if_neg h]
theorem fw_in {k : Bool → Rec → Prop} : Tries ((FW t).test "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}" [o] u) k e ↔ k (doneV o) u := tries_pure
theorem fw_test {k : Bool → Rec → Prop} (h : n ≠ "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED', 'FINISHED'}") (h' : n ≠ "_ in {'CANCELLED', 'CANCELLED_AND_NOTIFIED'}") : Tries ((FW t).test n a u) k e ↔ Tries ((RW [] t).test n a u) k e := by
  show Tries ((if n = _ then _ else if n = _ then _ else _ : M Rec V Bool) u) k e ↔ _; rw [ite_eq_right h, ite_eq_right h']
theorem fw_next {k : Option V → Rec → Prop} : Tries ((FW t).next o u) k e ↔ k none u := tries_pure
theorem fw_text {k : T → Rec → Prop} : Tries ((FW t).text o u) k e ↔ k (textOf o) u := tries_pure
theorem fw_repr {k : T → Rec → Prop} : Tries ((FW t).repr o u) k e ↔ k reprF u := tries_pure
theorem fw_none : (FW t).none = .at 0 [] := rfl
theorem fw_bool {b : Bool} : (FW t).bool b = boolV b := rfl
theorem fw_str {l : T} : (FW t).str l = .at 2 l := rfl
theorem fw_s {l : String} : (FW t).s l = .at 2 (cs l) := rfl
theorem rw_s {l : String} : (RW [] t).s l = .at 2 (cs l) := rfl
theorem fw_exc {l : List V} : (FW t).exc n l = excV n l := rfl
/-- A loop over the waiters, of which there is none -/
theorem fw_over {β : Type} {n : Nat} {b : β} {body : β → V → M Rec V β} : PyLean.TextLibs.Op.over (FW t) (n + 1) o b body = (do let _ ← (FW t).call "iter(_)" [o]; return b) := by
  funext u; unfold PyLean.TextLibs.Op.over forX; rw [bind_run, bind_run]
  rcases (FW t).call "iter(_)" [o] u with ⟨e | a, s1⟩ <;> rfl
end
end PyLean.CoreLibs.FutMod
