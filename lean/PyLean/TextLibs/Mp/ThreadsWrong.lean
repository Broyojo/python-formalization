import PyLean.TextLibs.Mp.Wrong
import PyLean.TextLibs.Mp.TaskWrong
import PyLean.TextLibs.Mp.Threads

/-! The laws of Mp/Threads.lean for the thread of the workers, for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Bw (newList NewList newList_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (sysA SysA sysA_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw (errG ob yes_ no_ thenKeep)

def WaitUpdatesLaw (p : Nat → V → V → O → M V) : Prop := ∀ (a : V) (b : V) (c : O) w s, Usual w s → (∀ n, WaitUpdatesAt n a b c w s (p n a b c w s)) ∧ Settled fun n => p n a b c
theorem waitUpdatesLaw : WaitUpdatesLaw waitUpdates := fun a b c _ _ _ => ⟨fun _ => waitUpdates_iff.2 rfl, waitUpdates_settled a b c⟩
theorem waitUpdates_wrong {p : Nat → V → V → O → M V} (a : V) (b : V) (c : O) (w : World) (s : S) (dif : look nsw (p 9 a b c w s) ≠ look nsw (waitUpdates 9 a b c w s)) (u : Usual w s := by usual) : ¬WaitUpdatesLaw p := fun L => law_wrong (fun _ _ _ => waitUpdates_iff) nsw w s dif ((L a b c w s u).1 9)
/-- The time is lost. -/
theorem waitUpdates_wrong1 : ¬WaitUpdatesLaw (fun n a b _ => waitUpdates n a b none) := waitUpdates_wrong (.obj 1) (.obj 2) (some (.int 5)) (tell [okN, yes_]) (w0) (by decide +kernel)
/-- No waiting when no time is given -/
theorem waitUpdates_wrong2 : ¬WaitUpdatesLaw (fun n a b c => waitUpdates n a b (some (c.getD (.int 0)))) := waitUpdates_wrong (.obj 1) (.obj 2) none (tell [okN, yes_]) (w0) (by decide +kernel)
/-- What is in the notifier stays there. -/
theorem waitUpdates_wrong3 : ¬WaitUpdatesLaw (fun n a b c => without "get" (waitUpdates n a b c)) := waitUpdates_wrong (.obj 1) (.obj 2) none (tell [okN, no_, okN, yes_]) (w0) (by decide +kernel)
/-- One is taken in any case. -/
theorem waitUpdates_wrong4 : ¬WaitUpdatesLaw (fun n a b c => do let r ← waitUpdates n a b c; let _ ← method "get" b []; return r) := waitUpdates_wrong (.obj 1) (.obj 2) none (tell [okN, yes_]) (w0) (by decide +kernel)
/-- An error of wait() is passed over. -/
theorem waitUpdates_wrong5 : ¬WaitUpdatesLaw (fun n a b c => calm "OSError" .none (waitUpdates n a b c)) := waitUpdates_wrong (.obj 1) (.obj 2) none (tell [errG "OSError"]) (w0) (by decide +kernel)
def TpWaitLaw (p : V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) w s, Usual w s → TpWaitAt a b c w s (p a b c w s)
theorem tpWaitLaw : TpWaitLaw tpWait := fun _ _ _ _ _ _ => tpWait_iff.2 rfl
theorem tpWait_wrong {p : V → V → V → M V} (a : V) (b : V) (c : V) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (tpWait a b c w s)) (u : Usual w s := by usual) : ¬TpWaitLaw p := fun L => law_wrong (fun _ _ _ => tpWait_iff) nsw w s dif (L a b c w s u)
/-- It waits for the sentinels. -/
theorem tpWait_wrong1 : ¬TpWaitLaw (fun a b c => waitUpdates 9 a b (some c)) := tpWait_wrong (.obj 1) (.obj 2) (.int 5) (tell [okN, yes_]) (w0) (by decide +kernel)
/-- The time is lost. -/
theorem tpWait_wrong2 : ¬TpWaitLaw (fun a b _ => tpWait a b .none) := tpWait_wrong (.obj 1) (.obj 2) (.int 5) (tell []) (w0) (by decide +kernel)
/-- The answer of sleep() -/
theorem tpWait_wrong3 : ¬TpWaitLaw (fun _ _ c => call "time.sleep" [c]) := tpWait_wrong (.obj 1) (.obj 2) (.int 5) (tell [okI 1]) (w0) (by decide +kernel)
/-- An error of sleep() is passed over. -/
theorem tpWait_wrong4 : ¬TpWaitLaw (fun a b c => calm "ValueError" .none (tpWait a b c)) := tpWait_wrong (.obj 1) (.obj 2) (.int (-1)) (tell [errG "ValueError"]) (w0) (by decide +kernel)
def HandleWorkersLaw (p : Nat → V → V → V → V → V → V → V → V → V → V → V → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (g : V) (h : V) (i : V) (j : V) (k : V) (l : V) (m : V) (o : V) w s, Usual w s → (∀ n, HandleWorkersAt n a b c d e f g h i j k l m o w s (p n a b c d e f g h i j k l m o w s)) ∧ Settled fun n => p n a b c d e f g h i j k l m o
theorem handleWorkersLaw : HandleWorkersLaw handleWorkers := fun a b c d e f g h i j k l m o _ _ _ => ⟨fun _ => handleWorkers_iff.2 rfl, handleWorkers_settled a b c d e f g h i j k l m o⟩
theorem handleWorkers_wrong {p : Nat → V → V → V → V → V → V → V → V → V → V → V → V → V → V → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (g : V) (h : V) (i : V) (j : V) (k : V) (l : V) (m : V) (o : V) (w : World) (s : S) (dif : look nsw (p 9 a b c d e f g h i j k l m o w s) ≠ look nsw (handleWorkers 9 a b c d e f g h i j k l m o w s)) (u : Usual w s := by usual) : ¬HandleWorkersLaw p := fun L => law_wrong (fun _ _ _ => handleWorkers_iff) nsw w s dif ((L a b c d e f g h i j k l m o w s u).1 9)
/-- The thread of the tasks gets no sentinel. -/
theorem handleWorkers_wrong1 : ¬HandleWorkersLaw (fun n a b c d e f g h i j k l m o => without "put" (handleWorkers n a b c d e f g h i j k l m o)) := handleWorkers_wrong (.obj 1) (.obj 2) (.obj 3) (.obj 4) (.int 2) (.obj 6) (.obj 7) (.obj 8) .none (tup []) (.int 5) (.bool true) (V.list [.obj 9]) (.obj 10) (tell [ob 40, okS "RUN", okN, okV (V.list [.obj 41]), okN, okS "TERMINATE", yes_, okS "TERMINATE", okN, okN]) (w0) (by decide +kernel)
/-- The cache is not looked at. -/
theorem handleWorkers_wrong2 : ¬HandleWorkersLaw (fun n a b c d e f g h i j k l m o => handleWorkers n (dictV []) b c d e f g h i j k l m o) := handleWorkers_wrong (.obj 1) (.obj 2) (.obj 3) (.obj 4) (.int 2) (.obj 6) (.obj 7) (.obj 8) .none (tup []) (.int 5) (.bool true) (V.list [.obj 9]) (.obj 10) (tell [ob 40, okS "CLOSE", yes_, okS "CLOSE", okN, okV (V.list []), okN, okS "TERMINATE", yes_, okS "TERMINATE", okN, okN]) (w0) (by decide +kernel)
/-- maxtasks is lost. -/
theorem handleWorkers_wrong3 : ¬HandleWorkersLaw (fun n a b c d e f g h i j k l m o => handleWorkers n a b c d e f g h i j .none l m o) := handleWorkers_wrong (.obj 1) (.obj 2) (.obj 3) (.obj 4) (.int 2) (.obj 6) (.obj 7) (.obj 8) .none (tup []) (.int 5) (.bool true) (V.list [.obj 9]) (.obj 10) (tell [ob 40, okS "RUN", okN, okV (V.list [.obj 41]), okN, okS "TERMINATE", yes_, okS "TERMINATE", okN, okN]) (w0) (by decide +kernel)
/-- The given sentinels are lost. -/
theorem handleWorkers_wrong4 : ¬HandleWorkersLaw (fun n a b c d e f g h i j k l m o => handleWorkers n a b c d e f g h i j k l (V.list []) o) := handleWorkers_wrong (.obj 1) (.obj 2) (.obj 3) (.obj 4) (.int 2) (.obj 6) (.obj 7) (.obj 8) .none (tup []) (.int 5) (.bool true) (V.list [.obj 9]) (.obj 10) (tell [ob 40, okS "RUN", okN, okV (V.list [.obj 41]), okN, okS "TERMINATE", yes_, okS "TERMINATE", okN, okN]) (w0) (by decide +kernel)
/-- An error of a start is passed over. -/
theorem handleWorkers_wrong5 : ¬HandleWorkersLaw (fun n a b c d e f g h i j k l m o => calm "OSError" .none (handleWorkers n a b c d e f g h i j k l m o)) := handleWorkers_wrong (.obj 1) (.obj 2) (.obj 3) (.obj 4) (.int 2) (.obj 6) (.obj 7) (.obj 8) .none (tup []) (.int 5) (.bool true) (V.list [.obj 9]) (.obj 10) (tell [ob 40, okS "RUN", errG "OSError"]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:501-525, 956-957 -/
def UpdatesHere : Prop := WaitUpdatesLaw waitUpdates ∧ TpWaitLaw tpWait ∧ HandleWorkersLaw handleWorkers
theorem updatesHere : UpdatesHere := ⟨waitUpdatesLaw, tpWaitLaw, handleWorkersLaw⟩

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
