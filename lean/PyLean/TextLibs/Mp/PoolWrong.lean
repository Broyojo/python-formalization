import PyLean.TextLibs.Mp.Wrong
import PyLean.TextLibs.Mp.TaskWrong
import PyLean.TextLibs.Mp.Pool

/-! The laws of Mp/Pool.lean for any function, and wrong functions that they refute -/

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

/-! ### The queues -/
def SetupQueuesLaw (p : M V) : Prop := ∀ w s, Usual w s → SetupQueuesAt w s (p w s)
theorem setupQueuesLaw : SetupQueuesLaw setupQueues := fun _ _ _ => setupQueues_iff.2 rfl
theorem setupQueues_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (setupQueues w s)) (u : Usual w s := by usual) : ¬SetupQueuesLaw p := fun L => law_wrong (fun _ _ _ => setupQueues_iff) nsw w s dif (L w s u)
/-- One queue for both ways -/
theorem setupQueues_wrong1 : ¬SetupQueuesLaw (thenKeep [("self._outqueue", .obj 3)] setupQueues) := setupQueues_wrong  (tell [ob 3, ob 4, ob 5, ob 6, ob 7, ob 8]) (w0) (by decide +kernel)
/-- The put of the queue -/
theorem setupQueues_wrong2 : ¬SetupQueuesLaw (thenKeep [("self._quick_put", .meth (cs "put"))] setupQueues) := setupQueues_wrong  (tell [ob 3, ob 4, ob 5, ob 6, ob 7, ob 8]) (w0) (by decide +kernel)
/-- There is no _quick_get. -/
theorem setupQueues_wrong3 : ¬SetupQueuesLaw (unsaved "self._quick_get" setupQueues) := setupQueues_wrong  (tell [ob 3, ob 4, ob 5, ob 6, ob 7, ob 8]) (w0) (by decide +kernel)
/-- Those of a ThreadPool -/
theorem setupQueues_wrong4 : ¬SetupQueuesLaw (tpSetupQueues) := setupQueues_wrong  (tell [ob 3, ob 4, ob 5, ob 6, ob 7, ob 8]) (w0) (by decide +kernel)
/-- Without a context nothing is done. -/
theorem setupQueues_wrong5 : ¬SetupQueuesLaw (calm "AttributeError" .none setupQueues) := setupQueues_wrong  (tell []) (bare) (by decide +kernel)
def TpSetupQueuesLaw (p : M V) : Prop := ∀ w s, Usual w s → TpSetupQueuesAt w s (p w s)
theorem tpSetupQueuesLaw : TpSetupQueuesLaw tpSetupQueues := fun _ _ _ => tpSetupQueues_iff.2 rfl
theorem tpSetupQueues_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (tpSetupQueues w s)) (u : Usual w s := by usual) : ¬TpSetupQueuesLaw p := fun L => law_wrong (fun _ _ _ => tpSetupQueues_iff) nsw w s dif (L w s u)
/-- One queue for both ways -/
theorem tpSetupQueues_wrong1 : ¬TpSetupQueuesLaw (thenKeep [("self._outqueue", .obj 3)] tpSetupQueues) := tpSetupQueues_wrong  (tell [ob 3, ob 4, ob 5, ob 6]) (w0) (by decide +kernel)
/-- There is no _quick_get. -/
theorem tpSetupQueues_wrong2 : ¬TpSetupQueuesLaw (unsaved "self._quick_get" tpSetupQueues) := tpSetupQueues_wrong  (tell [ob 3, ob 4, ob 5, ob 6]) (w0) (by decide +kernel)
/-- Those of a Pool -/
theorem tpSetupQueues_wrong3 : ¬TpSetupQueuesLaw (setupQueues) := tpSetupQueues_wrong  (tell [ob 3, ob 4, ob 5, ob 6, ob 7, ob 8]) (w0) (by decide +kernel)
/-- An error of the queue is passed over. -/
theorem tpSetupQueues_wrong4 : ¬TpSetupQueuesLaw (calm "ValueError" .none tpSetupQueues) := tpSetupQueues_wrong  (tell [errG "ValueError"]) (w0) (by decide +kernel)
def CheckRunningLaw (p : M V) : Prop := ∀ w s, Usual w s → CheckRunningAt w s (p w s)
theorem checkRunningLaw : CheckRunningLaw checkRunning := fun _ _ _ => checkRunning_iff.2 rfl
theorem checkRunning_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (checkRunning w s)) (u : Usual w s := by usual) : ¬CheckRunningLaw p := fun L => law_wrong (fun _ _ _ => checkRunning_iff) nsw w s dif (L w s u)
/-- Any pool will do. -/
theorem checkRunning_wrong1 : ¬CheckRunningLaw (calm "ValueError" .none checkRunning) := checkRunning_wrong  (tell []) (wS [("self._state", st "CLOSE")]) (by decide +kernel)
/-- A closed pool is told by another text. -/
theorem checkRunning_wrong2 : ¬CheckRunningLaw (says "ValueError" "Pool is closed" checkRunning) := checkRunning_wrong  (tell []) (wS [("self._state", st "CLOSE")]) (by decide +kernel)
/-- Only a terminated pool is refused. -/
theorem checkRunning_wrong3 : ¬CheckRunningLaw (do let v ← ownA "self._state" "Pool"; if v = st "CLOSE" then return .none else checkRunning) := checkRunning_wrong  (tell []) (wS [("self._state", st "CLOSE")]) (by decide +kernel)
/-- True is the answer. -/
theorem checkRunning_wrong4 : ¬CheckRunningLaw (thenGive (fun _ => .bool true) checkRunning) := checkRunning_wrong  (tell []) (w0) (by decide +kernel)
def PoolReduceLaw (p : M V) : Prop := ∀ w s, Usual w s → PoolReduceAt w s (p w s)
theorem poolReduceLaw : PoolReduceLaw poolReduce := fun _ _ _ => poolReduce_iff.2 rfl
theorem poolReduce_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (poolReduce w s)) (u : Usual w s := by usual) : ¬PoolReduceLaw p := fun L => law_wrong (fun _ _ _ => poolReduce_iff) nsw w s dif (L w s u)
/-- None -/
theorem poolReduce_wrong1 : ¬PoolReduceLaw (return .none) := poolReduce_wrong  (tell []) (w0) (by decide +kernel)
/-- A TypeError -/
theorem poolReduce_wrong2 : ¬PoolReduceLaw (raise (typeX (cs "pool objects cannot be passed between processes or pickled"))) := poolReduce_wrong  (tell []) (w0) (by decide +kernel)
/-- Another text -/
theorem poolReduce_wrong3 : ¬PoolReduceLaw (says "NotImplementedError" "" poolReduce) := poolReduce_wrong  (tell []) (w0) (by decide +kernel)
/-- The state is looked at first. -/
theorem poolReduce_wrong4 : ¬PoolReduceLaw (do let _ ← checkRunning; poolReduce) := poolReduce_wrong  (tell []) (bare) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:345-353, 642-645, 932-936 -/
def QueuesHere : Prop := SetupQueuesLaw setupQueues ∧ TpSetupQueuesLaw tpSetupQueues ∧ CheckRunningLaw checkRunning ∧ PoolReduceLaw poolReduce
theorem queuesHere : QueuesHere := ⟨setupQueuesLaw, tpSetupQueuesLaw, checkRunningLaw, poolReduceLaw⟩
/-! ### __init__ -/
def PoolInitLaw (p : Nat → O → O → O → O → O → M V) : Prop := ∀ (a : O) (b : O) (c : O) (d : O) (e : O) w s, Usual w s → (∀ n, PoolInitAt n a b c d e w s (p n a b c d e w s)) ∧ Settled fun n => p n a b c d e
theorem poolInitLaw : PoolInitLaw poolInit := fun a b c d e _ _ _ => ⟨fun _ => poolInit_iff.2 rfl, poolInit_settled a b c d e⟩
theorem poolInit_wrong {p : Nat → O → O → O → O → O → M V} (a : O) (b : O) (c : O) (d : O) (e : O) (w : World) (s : S) (dif : look nsw (p 9 a b c d e w s) ≠ look nsw (poolInit 9 a b c d e w s)) (u : Usual w s := by usual) : ¬PoolInitLaw p := fun L => law_wrong (fun _ _ _ => poolInit_iff) nsw w s dif ((L a b c d e w s u).1 9)
/-- One process when no number is given -/
theorem poolInit_wrong1 : ¬PoolInitLaw (fun n a b c d e => poolInit n (some (a.getD (.int 1))) b c d e) := poolInit_wrong none none none none (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, okI 4, okN, ob 44, ob 45, okN, okN, okN, ob 46, okN, okN, okN, ob 47, okN, okN, okN, ob 48]) (w0) (by decide +kernel)
/-- 0 processes are one. -/
theorem poolInit_wrong2 : ¬PoolInitLaw (fun n a b c d e => poolInit n (if a = some (.int 0) then some (.int 1) else a) b c d e) := poolInit_wrong (some (.int 0)) none none none (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, okN, ob 44, ob 45, okN, okN, okN, ob 46, okN, okN, okN, ob 47, okN, okN, okN, ob 48]) (w0) (by decide +kernel)
/-- initargs is lost. -/
theorem poolInit_wrong3 : ¬PoolInitLaw (fun n a b _ d e => poolInit n a b none d e) := poolInit_wrong (some (.int 2)) none (some (tup [.int 1])) none (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, okN, ob 44, ob 45, okN, okN, okN, ob 46, okN, okN, okN, ob 47, okN, okN, okN, ob 48]) (w0) (by decide +kernel)
/-- maxtasksperchild is lost. -/
theorem poolInit_wrong4 : ¬PoolInitLaw (fun n a b c _ e => poolInit n a b c none e) := poolInit_wrong (some (.int 2)) none none (some (.int 3)) (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, okN, ob 44, ob 45, okN, okN, okN, ob 46, okN, okN, okN, ob 47, okN, okN, okN, ob 48]) (w0) (by decide +kernel)
/-- The context is lost. -/
theorem poolInit_wrong5 : ¬PoolInitLaw (fun n a b c d _ => poolInit n a b c d none) := poolInit_wrong (some (.int 2)) none none none (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, okN, ob 44, ob 45, okN, okN, okN, ob 46, okN, okN, okN, ob 47, okN, okN, okN, ob 48]) (w0) (by decide +kernel)
/-- The finalizer has no priority. -/
theorem poolInit_wrong6 : ¬PoolInitLaw (fun n a b c d e => noKw "util.Finalize" (poolInit n a b c d e)) := poolInit_wrong (some (.int 2)) none none none (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, okN, ob 44, ob 45, okN, okN, okN, ob 46, okN, okN, okN, ob 47, okN, okN, okN, ob 48]) (w0) (by decide +kernel)
/-- The threads are not started. -/
theorem poolInit_wrong7 : ¬PoolInitLaw (fun n a b c d e => without "start" (poolInit n a b c d e)) := poolInit_wrong (some (.int 2)) none none none (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, okN, ob 44, ob 45, okN, okN, okN, ob 46, okN, okN, okN, ob 47, okN, okN, okN, ob 48]) (w0) (by decide +kernel)
/-- The state stays INIT. -/
theorem poolInit_wrong8 : ¬PoolInitLaw (fun n a b c d e => thenKeep [("self._state", st "INIT")] (poolInit n a b c d e)) := poolInit_wrong (some (.int 2)) none none none (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, okN, ob 44, ob 45, okN, okN, okN, ob 46, okN, okN, okN, ob 47, okN, okN, okN, ob 48]) (w0) (by decide +kernel)
/-- A start error is passed over. -/
theorem poolInit_wrong9 : ¬PoolInitLaw (fun n a b c d e => calm "OSError" .none (poolInit n a b c d e)) := poolInit_wrong (some (.int 2)) none none none (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, errG "OSError"]) (w0) (by decide +kernel)
/-- What cannot be called is taken. -/
theorem poolInit_wrong10 : ¬PoolInitLaw (fun n a b c d e => poolInit n a (if b = some (.int 5) then none else b) c d e) := poolInit_wrong (some (.int 2)) (some (.int 5)) none none (some (.obj 40)) (tell [yes_, okN, ob 41, ob 42, ob 43, okN, ob 44, ob 45, okN, okN, okN, ob 46, okN, okN, okN, ob 47, okN, okN, okN, ob 48]) (w0) (by decide +kernel)
def TpInitLaw (p : O → O → O → M V) : Prop := ∀ (a : O) (b : O) (c : O) w s, Usual w s → TpInitAt a b c w s (p a b c w s)
theorem tpInitLaw : TpInitLaw tpInit := fun _ _ _ _ _ _ => tpInit_iff.2 rfl
theorem tpInit_wrong {p : O → O → O → M V} (a : O) (b : O) (c : O) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (tpInit a b c w s)) (u : Usual w s := by usual) : ¬TpInitLaw p := fun L => law_wrong (fun _ _ _ => tpInit_iff) nsw w s dif (L a b c w s u)
/-- initargs is lost. -/
theorem tpInit_wrong1 : ¬TpInitLaw (fun a b _ => tpInit a b none) := tpInit_wrong none none (some (tup [.int 1])) (tell []) (w0) (by decide +kernel)
/-- The initializer is lost. -/
theorem tpInit_wrong2 : ¬TpInitLaw (fun a _ c => tpInit a none c) := tpInit_wrong none (some (.obj 1)) none (tell []) (w0) (by decide +kernel)
/-- One process when no number is given -/
theorem tpInit_wrong3 : ¬TpInitLaw (fun a b c => tpInit (some (a.getD (.int 1))) b c) := tpInit_wrong none none none (tell []) (w0) (by decide +kernel)
/-- initargs is None when it is left out. -/
theorem tpInit_wrong4 : ¬TpInitLaw (fun a b c => tpInit a b (some (c.getD .none))) := tpInit_wrong none none none (tell []) (w0) (by decide +kernel)
/-- An error is passed over. -/
theorem tpInit_wrong5 : ¬TpInitLaw (fun a b c => calm "ValueError" .none (tpInit a b c)) := tpInit_wrong none none none (tell [errG "ValueError"]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:183-262, 929-930 -/
def InitHere : Prop := PoolInitLaw poolInit ∧ TpInitLaw tpInit
theorem initHere : InitHere := ⟨poolInitLaw, tpInitLaw⟩
/-! ### The state of a pool -/
def PoolDelLaw (p : O → O → M V) : Prop := ∀ (a : O) (b : O) w s, Usual w s → PoolDelAt a b w s (p a b w s)
theorem poolDelLaw : PoolDelLaw poolDel := fun _ _ _ _ _ => poolDel_iff.2 rfl
theorem poolDel_wrong {p : O → O → M V} (a : O) (b : O) (w : World) (s : S) (dif : look nsw (p a b w s) ≠ look nsw (poolDel a b w s)) (u : Usual w s := by usual) : ¬PoolDelLaw p := fun L => law_wrong (fun _ _ _ => poolDel_iff) nsw w s dif (L a b w s u)
/-- Nobody is warned. -/
theorem poolDel_wrong1 : ¬PoolDelLaw (fun a b => without "call" (poolDel a b)) := poolDel_wrong none none (tell [okS "<p>"]) (w0) (by decide +kernel)
/-- The warning has no source. -/
theorem poolDel_wrong2 : ¬PoolDelLaw (fun a b => noKw "call" (poolDel a b)) := poolDel_wrong none none (tell [okS "<p>"]) (w0) (by decide +kernel)
/-- The thread is not woken. -/
theorem poolDel_wrong3 : ¬PoolDelLaw (fun a b => without "put" (poolDel a b)) := poolDel_wrong none none (tell [okS "<p>"]) (w0) (by decide +kernel)
/-- A closed pool is warned of when nothing is said. -/
theorem poolDel_wrong4 : ¬PoolDelLaw (fun a b => poolDel a (some (b.getD (st "CLOSE")))) := poolDel_wrong none none (tell [okS "<p>"]) (wS [("self._state", st "CLOSE")]) (by decide +kernel)
/-- Another class of warning -/
theorem poolDel_wrong5 : ¬PoolDelLaw (fun a b => withArgs "call" (fun l => l.take 2 ++ [cls "UserWarning"]) (poolDel a b)) := poolDel_wrong none none (tell [okS "<p>"]) (w0) (by decide +kernel)
/-- A warning that is an error is passed over. -/
theorem poolDel_wrong6 : ¬PoolDelLaw (fun a b => calm "ResourceWarning" .none (poolDel a b)) := poolDel_wrong none none (tell [okS "<p>", errG "ResourceWarning"]) (w0) (by decide +kernel)
def PoolReprLaw (p : M V) : Prop := ∀ w s, Usual w s → PoolReprAt w s (p w s)
theorem poolReprLaw : PoolReprLaw poolRepr := fun _ _ _ => poolRepr_iff.2 rfl
theorem poolRepr_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (poolRepr w s)) (u : Usual w s := by usual) : ¬PoolReprLaw p := fun L => law_wrong (fun _ _ _ => poolRepr_iff) nsw w s dif (L w s u)
/-- RUN in any case -/
theorem poolRepr_wrong1 : ¬PoolReprLaw (seen "self._state" (st "RUN") poolRepr) := poolRepr_wrong  (tell []) (wS [("self._state", st "CLOSE")]) (by decide +kernel)
/-- A size of 0 -/
theorem poolRepr_wrong2 : ¬PoolReprLaw (seen "self._pool" (V.list []) poolRepr) := poolRepr_wrong  (tell []) (w0) (by decide +kernel)
/-- The number that was asked for -/
theorem poolRepr_wrong3 : ¬PoolReprLaw (do let n ← ownA "self._processes" "Pool"; seen "self._pool" (V.list (List.replicate ((numOf n).getD 0).toNat .none)) poolRepr) := poolRepr_wrong  (tell []) (wS [("self._processes", .int 4)]) (by decide +kernel)
/-- The short name of the class -/
theorem poolRepr_wrong4 : ¬PoolReprLaw (seen "self.__class__.__qualname__" (st "Sub") poolRepr) := poolRepr_wrong  (tell []) (w0) (by decide +kernel)
/-- A text for one without attributes -/
theorem poolRepr_wrong5 : ¬PoolReprLaw (calm "AttributeError" (st "<Pool>") poolRepr) := poolRepr_wrong  (tell []) (have_ [("self.__class__.__qualname__", st "P"), ("self.__class__.__module__", st "m")]) (by decide +kernel)
def PoolCloseLaw (p : M V) : Prop := ∀ w s, Usual w s → PoolCloseAt w s (p w s)
theorem poolCloseLaw : PoolCloseLaw poolClose := fun _ _ _ => poolClose_iff.2 rfl
theorem poolClose_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (poolClose w s)) (u : Usual w s := by usual) : ¬PoolCloseLaw p := fun L => law_wrong (fun _ _ _ => poolClose_iff) nsw w s dif (L w s u)
/-- The thread is not woken. -/
theorem poolClose_wrong1 : ¬PoolCloseLaw (without "put" poolClose) := poolClose_wrong  (tell []) (w0) (by decide +kernel)
/-- The thread is not told. -/
theorem poolClose_wrong2 : ¬PoolCloseLaw (without "setattr" poolClose) := poolClose_wrong  (tell []) (w0) (by decide +kernel)
/-- The state stays. -/
theorem poolClose_wrong3 : ¬PoolCloseLaw (unsaved "self._state" poolClose) := poolClose_wrong  (tell []) (w0) (by decide +kernel)
/-- A terminated pool is closed too. -/
theorem poolClose_wrong4 : ¬PoolCloseLaw (thenKeep [("self._state", st "CLOSE")] poolClose) := poolClose_wrong  (tell []) (wS [("self._state", st "TERMINATE")]) (by decide +kernel)
/-- An error of the queue is passed over. -/
theorem poolClose_wrong5 : ¬PoolCloseLaw (calm "ValueError" .none poolClose) := poolClose_wrong  (tell [okN, okN, errG "ValueError"]) (w0) (by decide +kernel)
def PoolTerminateLaw (p : M V) : Prop := ∀ w s, Usual w s → PoolTerminateAt w s (p w s)
theorem poolTerminateLaw : PoolTerminateLaw poolTerminate := fun _ _ _ => poolTerminate_iff.2 rfl
theorem poolTerminate_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (poolTerminate w s)) (u : Usual w s := by usual) : ¬PoolTerminateLaw p := fun L => law_wrong (fun _ _ _ => poolTerminate_iff) nsw w s dif (L w s u)
/-- The finalizer is not called. -/
theorem poolTerminate_wrong1 : ¬PoolTerminateLaw (without "call" poolTerminate) := poolTerminate_wrong  (tell []) (w0) (by decide +kernel)
/-- The state stays. -/
theorem poolTerminate_wrong2 : ¬PoolTerminateLaw (unsaved "self._state" poolTerminate) := poolTerminate_wrong  (tell []) (w0) (by decide +kernel)
/-- Only a pool that runs -/
theorem poolTerminate_wrong3 : ¬PoolTerminateLaw (do let v ← ownA "self._state" "Pool"; if v = st "RUN" then poolTerminate else return .none) := poolTerminate_wrong  (tell []) (wS [("self._state", st "CLOSE")]) (by decide +kernel)
/-- An error of the finalizer is passed over. -/
theorem poolTerminate_wrong4 : ¬PoolTerminateLaw (calm "ValueError" .none poolTerminate) := poolTerminate_wrong  (tell [okN, errG "ValueError"]) (w0) (by decide +kernel)
def PoolJoinLaw (p : Nat → M V) : Prop := ∀ w s, Usual w s → (∀ n, PoolJoinAt n w s (p n w s)) ∧ Settled fun n => p n
theorem poolJoinLaw : PoolJoinLaw poolJoin := fun _ _ _ => ⟨fun _ => poolJoin_iff.2 rfl, poolJoin_settled⟩
theorem poolJoin_wrong {p : Nat → M V} (w : World) (s : S) (dif : look nsw (p 9 w s) ≠ look nsw (poolJoin 9 w s)) (u : Usual w s := by usual) : ¬PoolJoinLaw p := fun L => law_wrong (fun _ _ _ => poolJoin_iff) nsw w s dif ((L w s u).1 9)
/-- A pool that runs is let through. -/
theorem poolJoin_wrong1 : ¬PoolJoinLaw (fun n => calm "ValueError" .none (poolJoin n)) := poolJoin_wrong  (tell []) (w0) (by decide +kernel)
/-- The processes are not joined. -/
theorem poolJoin_wrong2 : ¬PoolJoinLaw (fun n => seen "self._pool" (V.list []) (poolJoin n)) := poolJoin_wrong  (tell []) (wS [("self._state", st "CLOSE")]) (by decide +kernel)
/-- Nobody is joined. -/
theorem poolJoin_wrong3 : ¬PoolJoinLaw (fun n => without "join" (poolJoin n)) := poolJoin_wrong  (tell []) (wS [("self._state", st "CLOSE")]) (by decide +kernel)
/-- One text for both errors -/
theorem poolJoin_wrong4 : ¬PoolJoinLaw (fun n => says "ValueError" "Pool is still running" (poolJoin n)) := poolJoin_wrong  (tell []) (wS [("self._state", st "INIT")]) (by decide +kernel)
/-- A closed pool is refused. -/
theorem poolJoin_wrong5 : ¬PoolJoinLaw (fun n => do let v ← ownA "self._state" "Pool"; if v = st "CLOSE" then raise (builtinX "ValueError" [] (cs "In unknown state")) else poolJoin n) := poolJoin_wrong  (tell []) (wS [("self._state", st "CLOSE")]) (by decide +kernel)
def PoolEnterLaw (p : M V) : Prop := ∀ w s, Usual w s → PoolEnterAt w s (p w s)
theorem poolEnterLaw : PoolEnterLaw poolEnter := fun _ _ _ => poolEnter_iff.2 rfl
theorem poolEnter_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (poolEnter w s)) (u : Usual w s := by usual) : ¬PoolEnterLaw p := fun L => law_wrong (fun _ _ _ => poolEnter_iff) nsw w s dif (L w s u)
/-- None is the answer. -/
theorem poolEnter_wrong1 : ¬PoolEnterLaw (thenGive (fun _ => .none) poolEnter) := poolEnter_wrong  (tell []) (w0) (by decide +kernel)
/-- Nothing is asked. -/
theorem poolEnter_wrong2 : ¬PoolEnterLaw (return cls "self") := poolEnter_wrong  (tell []) (w0) (by decide +kernel)
/-- Any pool will do. -/
theorem poolEnter_wrong3 : ¬PoolEnterLaw (calm "ValueError" (cls "self") poolEnter) := poolEnter_wrong  (tell [errG "ValueError"]) (w0) (by decide +kernel)
def PoolExitLaw (p : V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) w s, Usual w s → PoolExitAt a b c w s (p a b c w s)
theorem poolExitLaw : PoolExitLaw poolExit := fun _ _ _ _ _ _ => poolExit_iff.2 rfl
theorem poolExit_wrong {p : V → V → V → M V} (a : V) (b : V) (c : V) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (poolExit a b c w s)) (u : Usual w s := by usual) : ¬PoolExitLaw p := fun L => law_wrong (fun _ _ _ => poolExit_iff) nsw w s dif (L a b c w s u)
/-- close() -/
theorem poolExit_wrong1 : ¬PoolExitLaw (fun _ _ _ => do let _ ← call "self.close"; return .none) := poolExit_wrong .none .none .none (tell []) (w0) (by decide +kernel)
/-- The exception ends here. -/
theorem poolExit_wrong2 : ¬PoolExitLaw (fun a b c => thenGive (fun _ => .bool true) (poolExit a b c)) := poolExit_wrong .none .none .none (tell []) (w0) (by decide +kernel)
/-- Only behind an exception -/
theorem poolExit_wrong3 : ¬PoolExitLaw (fun a b c => if a = .none then return .none else poolExit a b c) := poolExit_wrong .none .none .none (tell []) (w0) (by decide +kernel)
/-- The answer of terminate() -/
theorem poolExit_wrong4 : ¬PoolExitLaw (fun _ _ _ => call "self.terminate") := poolExit_wrong .none .none .none (tell [okI 5]) (w0) (by decide +kernel)
/-- An error of terminate() is passed over. -/
theorem poolExit_wrong5 : ¬PoolExitLaw (fun a b c => calm "ValueError" .none (poolExit a b c)) := poolExit_wrong .none .none .none (tell [errG "ValueError"]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:266-277, 647-669, 734-739 -/
def StateHere : Prop := PoolDelLaw poolDel ∧ PoolReprLaw poolRepr ∧ PoolCloseLaw poolClose ∧ PoolTerminateLaw poolTerminate ∧ PoolJoinLaw poolJoin ∧ PoolEnterLaw poolEnter ∧ PoolExitLaw poolExit
theorem stateHere : StateHere := ⟨poolDelLaw, poolReprLaw, poolCloseLaw, poolTerminateLaw, poolJoinLaw, poolEnterLaw, poolExitLaw⟩

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
