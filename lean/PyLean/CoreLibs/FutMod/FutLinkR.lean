import PyLean.CoreLibs.FutMod.FutLaw
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace PyLean.CoreLibs.FutMod
open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run tryX finallyX Tries tries_congr cs)
open PyLean.CoreLibs.SubprocMod (isExcP)

set_option maxRecDepth 20000
/-- The body of `__get_result`, with the tests of this world written out -/
theorem fw_gr {t : Nat} {o : V} {u : Rec} {k e : V → Rec → Prop} : Tries (futureGetResult (RW [] t) o u) k e ↔
    Tries ((RW [] t).attr "_exception" o u) (fun a s => if a = .at 0 [] then Tries ((RW [] t).attr "_result" o s) k e
      else Tries ((RW [] t).attr "_exception" o s) (fun b s => if isExcP "BaseException" b = true then e b s
        else e (excV "TypeError" [.at 2 (cs "exceptions must derive from BaseException")]) s) e) e := by
  unfold futureGetResult
  rw [tries_bind]
  refine iff_of_eq (congrArg (fun f => Tries _ f e) ?_)
  funext a s
  by_cases h : a = .at 0 []
  · subst h; rfl
  · have : ((RW [] t).isNone a) = false := by simpa [RW] using h
    simp only [this, h, ite_true, ite_false]
    rw [tries_bind]
    refine congrArg (fun f => Tries _ f e) ?_
    funext b s
    by_cases h : isExcP "BaseException" b = true
    · have h' : (RW [] t).isExc "BaseException" b = true := h
      simp only [h, h', ite_true]; exact propext tries_raise
    · have h' : ¬ (RW [] t).isExc "BaseException" b = true := h
      rw [ite_eq_right h', ite_eq_right h]; exact propext tries_raise
/-- The end of a branch, one more answer of the world, or a branch of the body: `hx` is the machine's side -/
macro "gstep" h:ident hx:ident v:ident : tactic => `(tactic| first
  | exact $hx
  | (subst $hx; first | rfl | trivial)
  -- a condition of the body
  | (split <;> (rename_i hq; try simp only [hq, ite_true, ite_false] at $hx:ident; try far [fw_attr, fw_set, fw_get, fw_in, fw_next, fw_text, fw_repr, fw_none, fw_bool, fw_str, fw_s, rw_s, fw_exc, List.headD, decide_eq_true_eq, fdone, noneV, runErr, stateErr, cancelErr, timeErr, fnext.eq_1, fnext.eq_2, fnext.eq_3, fnext.eq_4, fnext.eq_5, fnext.eq_6, fnext.eq_7, fnext.eq_8, fnext.eq_9, fnext.eq_10, fnext.eq_11, fnext.eq_12, fnext.eq_13, fnext.eq_14, fnext.eq_15, fnext.eq_16, fnext.eq_17, fnext.eq_18, fnext.eq_19, fnext.eq_20, fnext.eq_21, fnext.eq_22, fnext.eq_23, fnext.eq_24, fnext.eq_25, fnext.eq_26, fnext.eq_27, fnext.eq_28, fnext.eq_29, fnext.eq_30, fnext.eq_31, fnext.eq_32, fnext.eq_33, fnext.eq_34, fnext.eq_35, fnext.eq_36, fnext.eq_37, fnext.eq_38, fnext.eq_39, fnext.eq_40, fnext.eq_41, fnext.eq_42, fview.eq_1, fview.eq_2, fview.eq_3, fview.eq_4, fview.eq_5, fview.eq_6, fview.eq_7, fview.eq_8, fview.eq_9, fview.eq_10, fview.eq_11, fview.eq_12, fview.eq_13, fview.eq_14, fview.eq_15, fview.eq_16, fview.eq_17, fview.eq_18, fview.eq_19, fview.eq_20, fview.eq_21, fview.eq_22, fview.eq_23, fview.eq_24, fview.eq_25, fview.eq_26, fview.eq_27, fview.eq_28, fview.eq_29, fview.eq_30, fview.eq_31, fview.eq_32, fview.eq_33, fview.eq_34, fview.eq_35, fview.eq_36, fview.eq_37, fview.eq_38, fview.eq_39, fview.eq_40, fview.eq_41, fview.eq_42, fw_call, fw_test, ne_eq, sP, sR, sC, sN, sF, fw_gr, beq_eq_false_iff_ne, ne_eq] at $hx:ident ⊢))
  | (revert $hx:ident; revert $h:ident; refine all_h ?_ ?_ <;> first
      | (intro $v:ident $h:ident $hx:ident; try far [fw_attr, fw_set, fw_get, fw_in, fw_next, fw_text, fw_repr, fw_none, fw_bool, fw_str, fw_s, rw_s, fw_exc, List.headD, decide_eq_true_eq, fdone, noneV, runErr, stateErr, cancelErr, timeErr, fnext.eq_1, fnext.eq_2, fnext.eq_3, fnext.eq_4, fnext.eq_5, fnext.eq_6, fnext.eq_7, fnext.eq_8, fnext.eq_9, fnext.eq_10, fnext.eq_11, fnext.eq_12, fnext.eq_13, fnext.eq_14, fnext.eq_15, fnext.eq_16, fnext.eq_17, fnext.eq_18, fnext.eq_19, fnext.eq_20, fnext.eq_21, fnext.eq_22, fnext.eq_23, fnext.eq_24, fnext.eq_25, fnext.eq_26, fnext.eq_27, fnext.eq_28, fnext.eq_29, fnext.eq_30, fnext.eq_31, fnext.eq_32, fnext.eq_33, fnext.eq_34, fnext.eq_35, fnext.eq_36, fnext.eq_37, fnext.eq_38, fnext.eq_39, fnext.eq_40, fnext.eq_41, fnext.eq_42, fview.eq_1, fview.eq_2, fview.eq_3, fview.eq_4, fview.eq_5, fview.eq_6, fview.eq_7, fview.eq_8, fview.eq_9, fview.eq_10, fview.eq_11, fview.eq_12, fview.eq_13, fview.eq_14, fview.eq_15, fview.eq_16, fview.eq_17, fview.eq_18, fview.eq_19, fview.eq_20, fview.eq_21, fview.eq_22, fview.eq_23, fview.eq_24, fview.eq_25, fview.eq_26, fview.eq_27, fview.eq_28, fview.eq_29, fview.eq_30, fview.eq_31, fview.eq_32, fview.eq_33, fview.eq_34, fview.eq_35, fview.eq_36, fview.eq_37, fview.eq_38, fview.eq_39, fview.eq_40, fview.eq_41, fview.eq_42, fw_call, fw_test, ne_eq, sP, sR, sC, sN, sF, fw_gr, beq_eq_false_iff_ne, ne_eq] at $hx:ident ⊢)
      | (intro $hx:ident; try far [fw_attr, fw_set, fw_get, fw_in, fw_next, fw_text, fw_repr, fw_none, fw_bool, fw_str, fw_s, rw_s, fw_exc, List.headD, decide_eq_true_eq, fdone, noneV, runErr, stateErr, cancelErr, timeErr, fnext.eq_1, fnext.eq_2, fnext.eq_3, fnext.eq_4, fnext.eq_5, fnext.eq_6, fnext.eq_7, fnext.eq_8, fnext.eq_9, fnext.eq_10, fnext.eq_11, fnext.eq_12, fnext.eq_13, fnext.eq_14, fnext.eq_15, fnext.eq_16, fnext.eq_17, fnext.eq_18, fnext.eq_19, fnext.eq_20, fnext.eq_21, fnext.eq_22, fnext.eq_23, fnext.eq_24, fnext.eq_25, fnext.eq_26, fnext.eq_27, fnext.eq_28, fnext.eq_29, fnext.eq_30, fnext.eq_31, fnext.eq_32, fnext.eq_33, fnext.eq_34, fnext.eq_35, fnext.eq_36, fnext.eq_37, fnext.eq_38, fnext.eq_39, fnext.eq_40, fnext.eq_41, fnext.eq_42, fview.eq_1, fview.eq_2, fview.eq_3, fview.eq_4, fview.eq_5, fview.eq_6, fview.eq_7, fview.eq_8, fview.eq_9, fview.eq_10, fview.eq_11, fview.eq_12, fview.eq_13, fview.eq_14, fview.eq_15, fview.eq_16, fview.eq_17, fview.eq_18, fview.eq_19, fview.eq_20, fview.eq_21, fview.eq_22, fview.eq_23, fview.eq_24, fview.eq_25, fview.eq_26, fview.eq_27, fview.eq_28, fview.eq_29, fview.eq_30, fview.eq_31, fview.eq_32, fview.eq_33, fview.eq_34, fview.eq_35, fview.eq_36, fview.eq_37, fview.eq_38, fview.eq_39, fview.eq_40, fview.eq_41, fview.eq_42, fw_call, fw_test, ne_eq, sP, sR, sC, sN, sF, fw_gr, beq_eq_false_iff_ne, ne_eq] at $hx:ident ⊢)))

set_option maxHeartbeats 4000000 in
theorem link_result (t : Nat) (w : V) (h : List V) : replay (futureResult (FW t) (selfV, some w)) (h.map .ok) = fview (h.foldl (fnext t) (.g0 w)) := by
  revert h
  simp only [replay_iff, futureResult, fw_over]
  far [fw_attr, fw_set, fw_get, fw_in, fw_next, fw_text, fw_repr, fw_none, fw_bool, fw_str, fw_s, rw_s, fw_exc, List.headD, decide_eq_true_eq, fdone, noneV, runErr, stateErr, cancelErr, timeErr, fnext.eq_1, fnext.eq_2, fnext.eq_3, fnext.eq_4, fnext.eq_5, fnext.eq_6, fnext.eq_7, fnext.eq_8, fnext.eq_9, fnext.eq_10, fnext.eq_11, fnext.eq_12, fnext.eq_13, fnext.eq_14, fnext.eq_15, fnext.eq_16, fnext.eq_17, fnext.eq_18, fnext.eq_19, fnext.eq_20, fnext.eq_21, fnext.eq_22, fnext.eq_23, fnext.eq_24, fnext.eq_25, fnext.eq_26, fnext.eq_27, fnext.eq_28, fnext.eq_29, fnext.eq_30, fnext.eq_31, fnext.eq_32, fnext.eq_33, fnext.eq_34, fnext.eq_35, fnext.eq_36, fnext.eq_37, fnext.eq_38, fnext.eq_39, fnext.eq_40, fnext.eq_41, fnext.eq_42, fview.eq_1, fview.eq_2, fview.eq_3, fview.eq_4, fview.eq_5, fview.eq_6, fview.eq_7, fview.eq_8, fview.eq_9, fview.eq_10, fview.eq_11, fview.eq_12, fview.eq_13, fview.eq_14, fview.eq_15, fview.eq_16, fview.eq_17, fview.eq_18, fview.eq_19, fview.eq_20, fview.eq_21, fview.eq_22, fview.eq_23, fview.eq_24, fview.eq_25, fview.eq_26, fview.eq_27, fview.eq_28, fview.eq_29, fview.eq_30, fview.eq_31, fview.eq_32, fview.eq_33, fview.eq_34, fview.eq_35, fview.eq_36, fview.eq_37, fview.eq_38, fview.eq_39, fview.eq_40, fview.eq_41, fview.eq_42, fw_call, fw_test, ne_eq, sP, sR, sC, sN, sF, fw_gr, beq_eq_false_iff_ne, ne_eq]
  intro h
  generalize hx : fview _ = x
  repeat' gstep h hx v
end PyLean.CoreLibs.FutMod
