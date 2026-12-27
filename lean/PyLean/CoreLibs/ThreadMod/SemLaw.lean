import PyLean.CoreLibs.ThreadMod.RlockLaw
import PyLean.CoreLibs.ThreadMod.SyncWrongDefs

/-! The law of `Semaphore` and `BoundedSemaphore` for all schedules, over a condition that follows `Condition` of 3.15 -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg (orV onAll tries_onAll while_is)
open PyLean.CoreLibs.SubprocMod (withE_is WithE tries_onOr)
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run tryX finallyX Tries tries_congr cs)

/-- `_value` and `_initial_value`; who has the lock of `_cond`; `q`, its deque `_waiters`, and `w`, those that `notify` has taken out of it and that do not have the lock again. A thread stands there with True when its time is over. `times` is what the clock will answer, `k` how often it was asked. -/
structure SS where
  value : V
  init : V
  lock : Option Nat := none
  q : List (Nat × Bool) := []
  w : List (Nat × Bool) := []
  times : Nat → Int
  k : Nat := 0
inductive SCall where
  /-- `forever`: `acquire()`, `try_`: `acquire(False)`, `within n`: `acquire(True, n)` -/
  | acquire (w : Wait)
  | release (n : Int)
  deriving DecidableEq
def Wait.limit : Wait → V | .within n => .int n | _ => .at 0 []
def condV : V := .at 4 (cs "cond")
def noneV : V := .at 0 []
def isIn (t : Nat) (l : List (Nat × Bool)) : Option Bool := (l.find? (·.1 = t)).map (·.2)
def out (t : Nat) (l : List (Nat × Bool)) : List (Nat × Bool) := l.filter (·.1 ≠ t)
/-- `Condition.wait` in the three steps that others can see: the thread joins the deque and frees the lock; its time ends, if there is one and no `notify` came; it takes the lock again (and leaves the deque if it is still there). It gives False exactly if its time has ended. -/
def waitE (t : Nat) (limit : Option V) (s : SS) : List (Option Ans × SS) := match isIn t s.q, isIn t s.w with
  | some g, _ => (if g = false ∧ limit ≠ some noneV then [(none, { s with q := s.q.map fun x => if x.1 = t then (t, true) else x })] else []) ++
      if g = true ∧ s.lock = none then [(some (.ok (boolV false)), { s with lock := some t, q := out t s.q })] else []
  | none, some g => if s.lock = none then [(some (.ok (boolV (!g))), { s with lock := some t, w := out t s.w })] else []
  | none, none => [(none, { s with lock := none, q := s.q ++ [(t, false)] })]
def sexec (t : Nat) (r : Req) (s : SS) : List (Option Ans × SS) := match r with
  | .attr n _ => [(some (.ok (if n = "_value" then s.value else if n = "_initial_value" then s.init else condV)), s)]
  | .set _ _ v => [(some (.ok noneV), { s with value := v })]
  | .call n a => if n = "_.__enter__()" then (if s.lock = none then [(some (.ok (boolV true)), { s with lock := some t })] else [])
    else if n = "_.__exit__(_)" then [(some (.ok noneV), { s with lock := none })]
    else if n = "_time()" then [(some (.ok (.int (s.times s.k))), { s with k := s.k + 1 })]
    else if n = "_.notify()" then [(some (.ok noneV), { s with q := s.q.drop 1, w := s.w ++ s.q.take 1 })]
    else if n = "_.notify(_)" then (match a with
      | [_, .int n] => [(some (.ok noneV), { s with q := s.q.drop n.toNat, w := s.w ++ s.q.take n.toNat })]
      | _ => [])
    else waitE t a[1]? s
abbrev AcqB := Nat → World Rec V → V × Option V × Option V → M Rec V V
abbrev RelB := World Rec V → V × Option V → M Rec V V
def sbody (acq : AcqB) (rel : RelB) (k t : Nat) : SCall → M Rec V V
  | .acquire w => acq k (RW [] t) (selfV, some w.blocking, some w.limit)
  | .release n => rel (RW [] t) (selfV, some (.int n))
def ssys (acq : AcqB) (rel : RelB) : Sys SS SCall := ⟨sbody acq rel, sexec⟩
/-- `Semaphore.release` or `BoundedSemaphore.release` -/
def srel (bd : Bool) : RelB := fun W => if bd = true then boundedSemaphoreRelease W else semaphoreRelease W

/-! ### The program counters -/

inductive SPc where
  | a0 (b tm : V) | a1 (b tm k : V)
  /-- the head of the loop, with `timeout` and `endtime` -/
  | l (b k : V) (st : V × V)
  | t1 (b k tm : V) | t2 (b k et : V) | c (b k : V) (st : V × V) | w (b k k2 : V) (st : V × V)
  | v1 (k : V) | v2 (k c : V)
  /-- `__exit__` after a value or an exception -/
  | x (k r : V) | xe (k e : V)
  | r0 (n : V) | r1 (n k : V) | b2 (n k : V) | b3 (n k v : V) | r2 (n k : V) | r3 (n k c : V) | r4 (n k : V) | r5 (n k k2 : V)
  | done (o : Ans)
def few : V := excV "ValueError" [tx "n must be one or more"]
def many : V := excV "ValueError" [tx "Semaphore released too many times"]
def sinit (_ : Nat) : SCall → SPc
  | .acquire w => .a0 w.blocking w.limit
  | .release n => if n < 1 then .done (.error few) else .r0 (.int n)
def sview : SPc → Req ⊕ Ans
  | .a0 _ _ => .inl (.attr "_cond" selfV)
  | .a1 _ _ k => .inl (.call "_.__enter__()" [k])
  | .l _ _ _ => .inl (.attr "_value" selfV)
  | .t1 _ _ _ => .inl (.call "_time()" [])
  | .t2 _ _ _ => .inl (.call "_time()" [])
  | .c _ _ _ => .inl (.attr "_cond" selfV)
  | .w _ _ k2 st => .inl (.call "_.wait(_)" [k2, st.1])
  | .v1 _ => .inl (.attr "_value" selfV)
  | .v2 _ c => .inl (.set "_value" selfV c)
  | .x k _ => .inl (.call "_.__exit__(_)" [k, noneV])
  | .xe k e => .inl (.call "_.__exit__(_)" [k, e])
  | .r0 _ => .inl (.attr "_cond" selfV)
  | .r1 _ k => .inl (.call "_.__enter__()" [k])
  | .b2 _ _ => .inl (.attr "_value" selfV)
  | .b3 _ _ _ => .inl (.attr "_initial_value" selfV)
  | .r2 _ _ => .inl (.attr "_value" selfV)
  | .r3 _ _ c => .inl (.set "_value" selfV c)
  | .r4 _ _ => .inl (.attr "_cond" selfV)
  | .r5 n _ k2 => .inl (.call "_.notify(_)" [k2, n])
  | .done o => .inr o
def orE (k : V) (r : Ans) (f : V → SPc) : SPc := match r with | .ok v => f v | .error e => .xe k e
def snext (bd : Bool) (_ : Nat) : SPc → V → SPc
  | .a0 b tm, k => .a1 b tm k
  | .a1 b tm k, _ => .l b k (tm, noneV)
  | .l b k st, v => if v = .int 0 then (if truthV b = false then .x k (boolV false) else if (st.1 == noneV) = false then (if (st.2 == noneV) = true then .t1 b k st.1 else .t2 b k st.2) else .c b k st) else .v1 k
  | .t1 b k tm, v => orE k (addV v tm) fun e => .c b k (tm, e)
  | .t2 b k et, v => orE k (subV et v) fun d => orE k (leV d (.int 0)) fun y => if truthV y = true then .x k (boolV false) else .c b k (d, et)
  | .c b k st, k2 => .w b k k2 st
  | .w b k _ st, _ => .l b k st
  | .v1 k, v => orE k (subV v (.int 1)) fun c => .v2 k c
  | .v2 k _, _ => .x k (boolV true)
  | .x _ r, _ => .done (.ok r)
  | .xe _ e, _ => .done (.error e)
  | .r0 n, k => .r1 n k
  | .r1 n k, _ => if bd = true then .b2 n k else .r2 n k
  | .b2 n k, v => orE k (addV v n) fun c => .b3 n k c
  | .b3 n k c, i => orE k (ltV i c) fun y => if truthV y = true then .xe k many else .r2 n k
  | .r2 n k, v => orE k (addV v n) fun c => .r3 n k c
  | .r3 n k _, _ => .r4 n k
  | .r4 n k, k2 => .r5 n k k2
  | .r5 _ k _, _ => .x k noneV
  | .done o, _ => .done o
def smach (bd : Bool) : Mach SCall SPc := ⟨sinit, sview, snext bd⟩
theorem sdone (bd : Bool) (t : Nat) (o : Ans) (h : List V) : h.foldl (snext bd t) (.done o) = .done o := by
  induction h with | nil => rfl | cons _ _ ih => exact ih

theorem int_none (n : Int) : (V.int n == V.at 0 []) = false := rfl
theorem none_none : (V.at 0 [] == V.at 0 []) = true := rfl
set_option maxHeartbeats 1000000 in
theorem slink (bd : Bool) : (smach bd).Is (ssys (fun k W => semaphoreAcquire W k) (srel bd)) := by
  intro t c h; revert h
  cases c with
  | acquire w =>
    cases w <;> simp only [replay_iff, ssys, sbody, semaphoreAcquire, Mach.at, smach, sinit] <;> dsimp +instances only [w_isNone]
    all_goals far [snext.eq_1, snext.eq_2, snext.eq_3, snext.eq_4, snext.eq_5, snext.eq_6, snext.eq_7, snext.eq_8, snext.eq_9, snext.eq_10, snext.eq_11, snext.eq_12, snext.eq_13, snext.eq_14, snext.eq_15, snext.eq_16, snext.eq_17, snext.eq_18, snext.eq_19, snext.eq_20, sview.eq_1, sview.eq_2, sview.eq_3, sview.eq_4, sview.eq_5, sview.eq_6, sview.eq_7, sview.eq_8, sview.eq_9, sview.eq_10, sview.eq_11, sview.eq_12, sview.eq_13, sview.eq_14, sview.eq_15, sview.eq_16, sview.eq_17, sview.eq_18, sview.eq_19, sview.eq_20, sdone, orE, decide_eq_true_eq, few, many, noneV, tx, Wait.blocking, Wait.limit, int_none, none_none, Bool.not_true, Bool.not_false]
    all_goals refine all_h ?_ ?_ <;> (try intro v) <;> far [snext.eq_1, snext.eq_2, snext.eq_3, snext.eq_4, snext.eq_5, snext.eq_6, snext.eq_7, snext.eq_8, snext.eq_9, snext.eq_10, snext.eq_11, snext.eq_12, snext.eq_13, snext.eq_14, snext.eq_15, snext.eq_16, snext.eq_17, snext.eq_18, snext.eq_19, snext.eq_20, sview.eq_1, sview.eq_2, sview.eq_3, sview.eq_4, sview.eq_5, sview.eq_6, sview.eq_7, sview.eq_8, sview.eq_9, sview.eq_10, sview.eq_11, sview.eq_12, sview.eq_13, sview.eq_14, sview.eq_15, sview.eq_16, sview.eq_17, sview.eq_18, sview.eq_19, sview.eq_20, sdone, orE, decide_eq_true_eq, few, many, noneV, tx, Wait.blocking, Wait.limit, int_none, none_none, Bool.not_true, Bool.not_false]
    all_goals refine all_h ?_ ?_ <;> (try intro v) <;> far [snext.eq_1, snext.eq_2, snext.eq_3, snext.eq_4, snext.eq_5, snext.eq_6, snext.eq_7, snext.eq_8, snext.eq_9, snext.eq_10, snext.eq_11, snext.eq_12, snext.eq_13, snext.eq_14, snext.eq_15, snext.eq_16, snext.eq_17, snext.eq_18, snext.eq_19, snext.eq_20, sview.eq_1, sview.eq_2, sview.eq_3, sview.eq_4, sview.eq_5, sview.eq_6, sview.eq_7, sview.eq_8, sview.eq_9, sview.eq_10, sview.eq_11, sview.eq_12, sview.eq_13, sview.eq_14, sview.eq_15, sview.eq_16, sview.eq_17, sview.eq_18, sview.eq_19, sview.eq_20, sdone, orE, decide_eq_true_eq, few, many, noneV, tx, Wait.blocking, Wait.limit, int_none, none_none, Bool.not_true, Bool.not_false]
    all_goals
      intro h
      generalize hx : sview _ = x
      generalize hs : (_, V.at 0 []) = st at hx ⊢
      generalize hn : (List.length _ + 1) = n
      have lt : h.length < n := by simp only [List.length_cons] at hn; omega
      clear hs hn
      induction n generalizing h st x with
      | zero => omega
      | succ n ih =>
        rw [While.eq_2]
        cases h1 : (st.1 == V.at 0 []) <;> cases h2 : (st.2 == V.at 0 [])
        all_goals loop_m h hx ih lt [h1, h2, snext.eq_1, snext.eq_2, snext.eq_3, snext.eq_4, snext.eq_5, snext.eq_6, snext.eq_7, snext.eq_8, snext.eq_9, snext.eq_10, snext.eq_11, snext.eq_12, snext.eq_13, snext.eq_14, snext.eq_15, snext.eq_16, snext.eq_17, snext.eq_18, snext.eq_19, snext.eq_20, sview.eq_1, sview.eq_2, sview.eq_3, sview.eq_4, sview.eq_5, sview.eq_6, sview.eq_7, sview.eq_8, sview.eq_9, sview.eq_10, sview.eq_11, sview.eq_12, sview.eq_13, sview.eq_14, sview.eq_15, sview.eq_16, sview.eq_17, sview.eq_18, sview.eq_19, sview.eq_20, sdone, orE, decide_eq_true_eq, few, many, noneV, tx, Wait.blocking, Wait.limit, int_none, none_none, Bool.not_true, Bool.not_false]
  | release n =>
    simp only [replay_iff, ssys, sbody, srel, Mach.at, smach, sinit]
    cases bd <;> simp only [semaphoreRelease, boundedSemaphoreRelease, ite_true, reduceCtorEq, ite_false] <;> by_cases hn : n < 1
    all_goals same_m [hn, snext.eq_1, snext.eq_2, snext.eq_3, snext.eq_4, snext.eq_5, snext.eq_6, snext.eq_7, snext.eq_8, snext.eq_9, snext.eq_10, snext.eq_11, snext.eq_12, snext.eq_13, snext.eq_14, snext.eq_15, snext.eq_16, snext.eq_17, snext.eq_18, snext.eq_19, snext.eq_20, sview.eq_1, sview.eq_2, sview.eq_3, sview.eq_4, sview.eq_5, sview.eq_6, sview.eq_7, sview.eq_8, sview.eq_9, sview.eq_10, sview.eq_11, sview.eq_12, sview.eq_13, sview.eq_14, sview.eq_15, sview.eq_16, sview.eq_17, sview.eq_18, sview.eq_19, sview.eq_20, sdone, orE, decide_eq_true_eq, few, many, noneV, tx]
end PyLean.CoreLibs.ThreadMod
