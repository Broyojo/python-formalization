import PyLean.CoreLibs.ThreadMod.CondSys

/-! What the bodies of `Condition` ask for after each list of answers that they can get -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.SubprocMod (isExcP)
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run tryX finallyX Tries tries_congr cs)

variable {t i : Nat} {o l : V}
theorem stopVal : isExcP "ValueError" stopV = false := by decide
theorem stopRun : isExcP "RuntimeError" stopV = false := by decide
/-- None or a whole number -/
def IsLim (l : V) : Prop := l = noneV ∨ ∃ n : Int, l = .int n
theorem wait_8 (h : IsLim l) (r : V) : replay (waitM t o l) (waitH i r 8) = .inl (blockQ l i) := by
  rcases h with rfl | ⟨n, rfl⟩
  · simp only [waitH, waitM, blockQ]; shape [none_none]
  · by_cases hn : n ≤ 0 <;> simp only [waitH, waitM, blockQ] <;> shape [int_none, hn, decide_true, decide_false, Except.ok.injEq]
    all_goals simp [boolV]
theorem wait_9 (h : IsLim l) (b : Bool) (k : Nat) (hk : k = 9 ∨ k = 10) (nb : l = noneV → b = true) : replay (waitM t o l) (waitH i (boolV b) k) = .inl (waitQ o l i k) := by
  rcases h with rfl | ⟨n, rfl⟩
  · rw [nb rfl]; rcases hk with rfl | rfl <;> simp only [waitH, waitQ, waitM] <;> shape [none_none]
  · by_cases hn : n ≤ 0 <;> rcases hk with rfl | rfl <;> simp only [waitH, waitQ, waitM] <;> shape [int_none, hn, decide_true, decide_false]
theorem wait_true (h : IsLim l) : replay (waitM t o l) (waitH i (boolV true) 11) = .inr (.ok (boolV true)) := by
  rcases h with rfl | ⟨n, rfl⟩
  · simp only [waitH, waitM]; shape [none_none]
  · by_cases hn : n ≤ 0 <;> simp only [waitH, waitM] <;> shape [int_none, hn, decide_true, decide_false]
theorem wait_late {n : Int} (k : Nat) (hk : k = 11 ∨ k = 12) : replay (waitM t o (.int n)) (waitH i (boolV false) k) = .inl (waitQ o (.int n) i k) := by
  by_cases hn : n ≤ 0 <;> rcases hk with rfl | rfl <;> simp only [waitH, waitQ, waitM] <;> shape [int_none, hn, decide_true, decide_false, stopVal]
theorem vErr : isExcP "ValueError" notThere = true := by decide
theorem wait_false {n : Int} {a : Ans} (h : a = .ok noneV ∨ a = .error notThere) : replay (waitM t o (.int n)) (waitH i (boolV false) 12 ++ [a]) = .inr (.ok (boolV false)) := by
  rcases h with rfl | rfl <;> by_cases hn : n ≤ 0 <;> simp only [waitH, waitM, List.cons_append, List.nil_append] <;> shape [int_none, hn, decide_true, decide_false, vErr]

theorem enter_0   : replay (conditionEnter (RW [] t) o) [] = .inl (.attr "_lock" o) := by shape []
theorem enter_1   : replay (conditionEnter (RW [] t) o) [.ok lockV] = .inl (.call "_.__enter__()" [lockV]) := by shape []
theorem enter_2 {v : V} : replay (conditionEnter (RW [] t) o) [.ok lockV, .ok v] = .inr (.ok v) := by shape []
theorem exit_0 {e : V} : replay (conditionExit (RW [] t) (o, e)) [] = .inl (.attr "_lock" o) := by shape []
theorem exit_1 {e : V} : replay (conditionExit (RW [] t) (o, e)) [.ok lockV] = .inl (.call "_.__exit__(*_)" [lockV, e]) := by shape []
theorem exit_2 {e v : V} : replay (conditionExit (RW [] t) (o, e)) [.ok lockV, .ok v] = .inr (.ok v) := by shape []

/-! ### `notify` -/

abbrev notifyM (t k : Nat) (o m : V) : M Rec V V := conditionNotify (CW0 {} t) k (o, some m)
def ntPre : List Ans := [.ok lockV, .ok (boolV false), .ok dequeV]
def ntBlock (i : Nat) : List Ans := [.ok (boolV true), .ok (wV i), .ok noneV, .ok noneV]
theorem nt_0 {k : Nat} {m : V} : replay (notifyM t k o m) [] = .inl (.attr "_lock" o) := by simp only [notifyM]; shape []
theorem nt_1 {k : Nat} {m : V} : replay (notifyM t k o m) [.ok lockV] = .inl (.call "_.acquire(_)" [lockV, boolV false]) := by simp only [notifyM]; shape []
theorem nt_2 {k : Nat} {m : V} : replay (notifyM t k o m) [.ok lockV, .ok (boolV false)] = .inl (.attr "_waiters" o) := by simp only [notifyM]; shape []
theorem ends_iff {a b : Req ⊕ Ans} (h : ∀ x, a = x ↔ b = x) : a = b := (h b).2 rfl
/-- A pass that wakes one -/
theorem nt_pass {k : Nat} {m : Int} (h : 0 < m) (r : List Ans) : replay (notifyM t (k + 1) o (.int m)) (ntPre ++ (ntBlock i ++ r)) = replay (notifyM t k o (.int (m - 1))) (ntPre ++ r) := by
  refine ends_iff fun x => ?_
  simp only [notifyM, ntPre, ntBlock, List.cons_append, List.nil_append]
  shape [stopVal, stopRun, While.eq_2, h, decide_true]
theorem nt_bool {k : Nat} {m : Int} : replay (notifyM t (k + 1) o (.int m)) (ntPre ++ []) = .inl (.call "bool(_)" [dequeV]) := by
  simp only [notifyM, ntPre, List.append_nil]; shape [stopVal, stopRun, While.eq_2]
theorem nt_empty {k : Nat} {m : Int} : replay (notifyM t (k + 1) o (.int m)) (ntPre ++ [.ok (boolV false)]) = .inr (.ok noneV) := by
  simp only [notifyM, ntPre, List.cons_append, List.nil_append]; shape [stopVal, stopRun, While.eq_2]
theorem nt_enough {k : Nat} {m : Int} (h : m ≤ 0) : replay (notifyM t (k + 1) o (.int m)) (ntPre ++ [.ok (boolV true)]) = .inr (.ok noneV) := by
  have : ¬ 0 < m := by omega
  simp only [notifyM, ntPre, List.cons_append, List.nil_append]; shape [stopVal, stopRun, While.eq_2, this, decide_false]
theorem nt_first {k : Nat} {m : Int} (h : 0 < m) : replay (notifyM t (k + 1) o (.int m)) (ntPre ++ [.ok (boolV true)]) = .inl (.call "_[_]" [dequeV, .int 0]) := by
  simp only [notifyM, ntPre, List.cons_append, List.nil_append]; shape [stopVal, stopRun, While.eq_2, h, decide_true]
theorem nt_free {k : Nat} {m : Int} (h : 0 < m) : replay (notifyM t (k + 1) o (.int m)) (ntPre ++ [.ok (boolV true), .ok (wV i)]) = .inl (.call "_.release()" [wV i]) := by
  simp only [notifyM, ntPre, List.cons_append, List.nil_append]; shape [stopVal, stopRun, While.eq_2, h, decide_true]
theorem nt_remove {k : Nat} {m : Int} (h : 0 < m) : replay (notifyM t (k + 1) o (.int m)) (ntPre ++ [.ok (boolV true), .ok (wV i), .ok noneV]) = .inl (.call "_.remove(_)" [dequeV, wV i]) := by
  simp only [notifyM, ntPre, List.cons_append, List.nil_append]; shape [stopVal, stopRun, While.eq_2, h, decide_true]
/-- After `ws` were woken -/
theorem nt_skip : ∀ (ws : List Nat) {k : Nat} {m : Int} (r : List Ans), ws.length < k → (ws.length : Int) ≤ m → replay (notifyM t k o (.int m)) (ntPre ++ (ws.flatMap ntBlock ++ r)) = replay (notifyM t (k - ws.length) o (.int (m - ws.length))) (ntPre ++ r)
  | [], k, m, r, _, _ => by simp
  | w :: ws, k + 1, m, r, h, h' => by
    simp only [List.length_cons] at h h'
    rw [List.flatMap_cons, List.append_assoc, nt_pass (by omega), nt_skip ws r (by omega) (by omega)]
    rw [show k + 1 - (w :: ws).length = k - ws.length from by simp only [List.length_cons]; omega, show m - ((w :: ws).length : Int) = m - 1 - ws.length from by simp only [List.length_cons]; omega]
abbrev allM (t k : Nat) (o : V) : M Rec V V := conditionNotifyAll (CW {} k t) o
section
variable {k : Nat} {n : String} {v : V} {a : List V} {u : Rec} {e : V → Rec → Prop}
theorem aw_attr {f : V → Rec → Prop} : Tries ((CW {} k t).attr n o u) f e ↔ Tries (asksFor (.attr n o) u) f e := Iff.rfl
theorem aw_num {f : Int → Rec → Prop} : Tries ((CW {} k t).num n a u) f e ↔ Tries (asksFor (.call n a) u) (fun v u => f (intV v) u) e := tr_num (out := []) (t := t)
theorem aw_notify {f : V → Rec → Prop} : Tries ((CW {} k t).call "_.notify(_)" [o, v] u) f e ↔ Tries (conditionNotify (CW0 {} t) k (o, some v) u) f e := Iff.rfl
theorem aw_none : (CW {} k t).none = .at 0 [] := rfl
theorem aw_int {i : Int} : (CW {} k t).int i = .int i := rfl
end
theorem all_0 {k : Nat} : replay (allM t k o) [] = .inl (.attr "_waiters" o) := by
  simp only [allM, replay_iff, conditionNotifyAll]; far [aw_attr]
theorem all_1 {k : Nat} : replay (allM t k o) [.ok dequeV] = .inl (.call "len(_)" [dequeV]) := by
  simp only [allM, replay_iff, conditionNotifyAll]; far [aw_attr, aw_num]
theorem intV_int {m : Int} : intV (.int m) = m := rfl
theorem all_rest {k : Nat} {m : Int} (r : List Ans) : replay (allM t k o) (.ok dequeV :: .ok (.int m) :: r) = replay (notifyM t k o (.int m)) r := by
  refine ends_iff fun x => ?_
  simp only [allM, notifyM, replay_iff, conditionNotifyAll]
  far [aw_attr, aw_num, aw_notify, aw_int, aw_none, intV_int]
  simp only [conditionNotify]
  far [cw_attr, cw_num, cw_test, cw_deque, cw_truth, cw_owned, cw_save', cw_restore, cw_call, cw_none, cw_bool, cw_int, cw_s, cw_exc, cw_isNone, cw_isExc, conditionIsOwned, ne_eq, noneV]
end PyLean.CoreLibs.ThreadMod
