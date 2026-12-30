import PyLean.TextLibs.Mp.Wrong
import PyLean.TextLibs.Mp.TaskWrong
import PyLean.TextLibs.Mp.Work

/-! The laws of Mp/Work.lean for any function, and wrong functions that they refute -/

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

/-! ### worker -/
def WorkLaw (p : Nat → V → V → O → O → O → O → M V) : Prop := ∀ (a : V) (b : V) (c : O) (d : O) (e : O) (f : O) w s, Usual w s → (∀ n, WorkAt n a b c d e f w s (p n a b c d e f w s)) ∧ Settled fun n => p n a b c d e f
theorem workLaw : WorkLaw work := fun a b c d e f _ _ _ => ⟨fun _ => work_iff.2 rfl, work_settled a b c d e f⟩
theorem work_wrong {p : Nat → V → V → O → O → O → O → M V} (a : V) (b : V) (c : O) (d : O) (e : O) (f : O) (w : World) (s : S) (dif : look nsw (p 9 a b c d e f w s) ≠ look nsw (work 9 a b c d e f w s)) (u : Usual w s := by usual) : ¬WorkLaw p := fun L => law_wrong (fun _ _ _ => work_iff) nsw w s dif ((L a b c d e f w s u).1 9)
/-- An exception is wrapped when nothing is said about it. -/
theorem work_wrong1 : ¬WorkLaw (fun n a b c d e f => work n a b c d e (some (f.getD (.bool true)))) := work_wrong (.obj 1) (.obj 2) none none none none (tell [ob 3, ob 4, no_, okV (tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]), errG "ValueError", okN, okN]) (w0) (by decide +kernel)
/-- One task when no number is given -/
theorem work_wrong2 : ¬WorkLaw (fun n a b c d e f => work n a b c d (some (e.getD (.int 1))) f) := work_wrong (.obj 1) (.obj 2) none none none none (tell [ob 3, ob 4, no_, okV (tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]), okI 7, okN, okN]) (w0) (by decide +kernel)
/-- maxtasks is lost. -/
theorem work_wrong3 : ¬WorkLaw (fun n a b c d _ f => work n a b c d none f) := work_wrong (.obj 1) (.obj 2) none none (some (.int 1)) none (tell [ob 3, ob 4, no_, okV (tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]), okI 7, okN, okN]) (w0) (by decide +kernel)
/-- 0 tasks are as many as there are. -/
theorem work_wrong4 : ¬WorkLaw (fun n a b c d e f => work n a b c d (if e = some (.int 0) then none else e) f) := work_wrong (.obj 1) (.obj 2) none none (some (.int 0)) none (tell [ob 3, ob 4, no_, okN]) (w0) (by decide +kernel)
/-- The initializer gets no arguments. -/
theorem work_wrong5 : ¬WorkLaw (fun n a b c _ e f => work n a b c none e f) := work_wrong (.obj 1) (.obj 2) (some (.obj 6)) (some (tup [.int 1])) none none (tell [ob 3, ob 4, no_, okN, okN]) (w0) (by decide +kernel)
/-- The other ends of the pipes stay open. -/
theorem work_wrong6 : ¬WorkLaw (fun n a b c d e f => without "close" (work n a b c d e f)) := work_wrong (.obj 1) (.obj 2) none none none none (tell [ob 3, ob 4, yes_, ob 5, okN, ob 6, okN, okN]) (w0) (by decide +kernel)
/-- Nobody is told of what cannot be sent. -/
theorem work_wrong7 : ¬WorkLaw (fun n a b c d e f => without "MaybeEncodingError" (work n a b c d e f)) := work_wrong (.obj 1) (.obj 2) none none none none (tell [ob 3, ob 4, no_, okV (tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]), okI 7, errG "ValueError", ob 8, okS "x", okN, okN, okN]) (w0) (by decide +kernel)
/-- The result goes without its number. -/
theorem work_wrong8 : ¬WorkLaw (fun n a b c d e f => withArgs "call" (fun l => if l.length = 2 ∧ l.headD .none = .obj 3 then [.obj 3, tup ((mem (l.getD 1 .none)).drop 2)] else l) (work n a b c d e f)) := work_wrong (.obj 1) (.obj 2) none none none none (tell [ob 3, ob 4, no_, okV (tup [.int 5, .int 0, .obj 9, tup [.int 1], dictV []]), okI 7, okN, okN]) (w0) (by decide +kernel)
/-- An exception of the initializer is passed over. -/
theorem work_wrong9 : ¬WorkLaw (fun n a b c d e f => calm "ValueError" .none (work n a b c d e f)) := work_wrong (.obj 1) (.obj 2) (some (.obj 6)) none none none (tell [ob 3, ob 4, no_, errG "ValueError"]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:97-140 -/
def WorkerHere : Prop := WorkLaw work
theorem workerHere : WorkerHere := workLaw
/-! ### _PoolCache -/
def PcInitLaw (p : List V → List (T × V) → O → M V) : Prop := ∀ (a : List V) (b : List (T × V)) (c : O) w s, Usual w s → PcInitAt a b c w s (p a b c w s)
theorem pcInitLaw : PcInitLaw pcInit := fun _ _ _ _ _ _ => pcInit_iff.2 rfl
theorem pcInit_wrong {p : List V → List (T × V) → O → M V} (a : List V) (b : List (T × V)) (c : O) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (pcInit a b c w s)) (u : Usual w s := by usual) : ¬PcInitLaw p := fun L => law_wrong (fun _ _ _ => pcInit_iff) nsw w s dif (L a b c w s u)
/-- The notifier goes to the dict too. -/
theorem pcInit_wrong1 : ¬PcInitLaw (fun a k n => pcInit a (k ++ [(cs "notifier", n.getD .none)]) n) := pcInit_wrong [] [] (some (.obj 3)) (tell []) (w0) (by decide +kernel)
/-- The items are lost. -/
theorem pcInit_wrong2 : ¬PcInitLaw (fun _ k n => pcInit [] k n) := pcInit_wrong [.obj 4] [] none (tell []) (w0) (by decide +kernel)
/-- The names are lost. -/
theorem pcInit_wrong3 : ¬PcInitLaw (fun a _ n => pcInit a [] n) := pcInit_wrong [] [(cs "a", .int 1)] none (tell []) (w0) (by decide +kernel)
/-- The notifier is not kept. -/
theorem pcInit_wrong4 : ¬PcInitLaw (fun a k n => unsaved "self.notifier" (pcInit a k n)) := pcInit_wrong [] [] (some (.obj 3)) (tell []) (w0) (by decide +kernel)
/-- False when none is given -/
theorem pcInit_wrong5 : ¬PcInitLaw (fun a k n => pcInit a k (some (n.getD (.bool false)))) := pcInit_wrong [] [] none (tell []) (w0) (by decide +kernel)
def PcDelLaw (p : V → M V) : Prop := ∀ (a : V) w s, Usual w s → PcDelAt a w s (p a w s)
theorem pcDelLaw : PcDelLaw pcDel := fun _ _ _ _ => pcDel_iff.2 rfl
theorem pcDel_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsw (p a w s) ≠ look nsw (pcDel a w s)) (u : Usual w s := by usual) : ¬PcDelLaw p := fun L => law_wrong (fun _ _ _ => pcDel_iff) nsw w s dif (L a w s u)
/-- Each key is told. -/
theorem pcDel_wrong1 : ¬PcDelLaw (fun a => do let _ ← pcDel a; let q ← ownA "self.notifier" "_PoolCache"; let _ ← method "put" q [.none]; return .none) := pcDel_wrong (.int 1) (tell []) (wS [("object 1", dictV [(.int 1, .obj 5), (.int 2, .obj 6)])]) (by decide +kernel)
/-- Nobody is told. -/
theorem pcDel_wrong2 : ¬PcDelLaw (fun a => without "put" (pcDel a)) := pcDel_wrong (.int 1) (tell []) (w0) (by decide +kernel)
/-- A missing key is passed over. -/
theorem pcDel_wrong3 : ¬PcDelLaw (fun a => calm "KeyError" .none (pcDel a)) := pcDel_wrong (.int 3) (tell []) (w0) (by decide +kernel)
/-- The key goes into the queue. -/
theorem pcDel_wrong4 : ¬PcDelLaw (fun a => withArgs "put" (fun l => l.take 1 ++ [a]) (pcDel a)) := pcDel_wrong (.int 1) (tell []) (w0) (by decide +kernel)
/-- The item stays. -/
theorem pcDel_wrong5 : ¬PcDelLaw (fun a => unsaved "object 1" (pcDel a)) := pcDel_wrong (.int 1) (tell []) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:157-171 -/
def CacheHere : Prop := PcInitLaw pcInit ∧ PcDelLaw pcDel
theorem cacheHere : CacheHere := ⟨pcInitLaw, pcDelLaw⟩
/-! ### The processes of a pool -/
def PoolProcessLaw (p : V → List V → List (T × V) → M V) : Prop := ∀ (a : V) (b : List V) (c : List (T × V)) w s, Usual w s → PoolProcessAt a b c w s (p a b c w s)
theorem poolProcessLaw : PoolProcessLaw poolProcess := fun _ _ _ _ _ _ => poolProcess_iff.2 rfl
theorem poolProcess_wrong {p : V → List V → List (T × V) → M V} (a : V) (b : List V) (c : List (T × V)) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (poolProcess a b c w s)) (u : Usual w s := by usual) : ¬PoolProcessLaw p := fun L => law_wrong (fun _ _ _ => poolProcess_iff) nsw w s dif (L a b c w s u)
/-- The arguments are lost. -/
theorem poolProcess_wrong1 : ¬PoolProcessLaw (fun c _ k => poolProcess c [] k) := poolProcess_wrong (.obj 1) [.int 5] [] (tell [ob 3]) (w0) (by decide +kernel)
/-- The names are lost. -/
theorem poolProcess_wrong2 : ¬PoolProcessLaw (fun c a _ => poolProcess c a []) := poolProcess_wrong (.obj 1) [] [(cs "target", .obj 4)] (tell [ob 3]) (w0) (by decide +kernel)
/-- The context is an argument. -/
theorem poolProcess_wrong3 : ¬PoolProcessLaw (fun c a k => poolProcess c (c :: a) k) := poolProcess_wrong (.obj 1) [] [] (tell [ob 3]) (w0) (by decide +kernel)
/-- None is the answer. -/
theorem poolProcess_wrong4 : ¬PoolProcessLaw (fun c a k => thenGive (fun _ => .none) (poolProcess c a k)) := poolProcess_wrong (.obj 1) [] [] (tell [ob 3]) (w0) (by decide +kernel)
/-- A thread -/
theorem poolProcess_wrong5 : ¬PoolProcessLaw (threadProcess) := poolProcess_wrong (.obj 1) [] [] (tell [ob 3, ob 4]) (w0) (by decide +kernel)
def ThreadProcessLaw (p : V → List V → List (T × V) → M V) : Prop := ∀ (a : V) (b : List V) (c : List (T × V)) w s, Usual w s → ThreadProcessAt a b c w s (p a b c w s)
theorem threadProcessLaw : ThreadProcessLaw threadProcess := fun _ _ _ _ _ _ => threadProcess_iff.2 rfl
theorem threadProcess_wrong {p : V → List V → List (T × V) → M V} (a : V) (b : List V) (c : List (T × V)) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (threadProcess a b c w s)) (u : Usual w s := by usual) : ¬ThreadProcessLaw p := fun L => law_wrong (fun _ _ _ => threadProcess_iff) nsw w s dif (L a b c w s u)
/-- The arguments are lost. -/
theorem threadProcess_wrong1 : ¬ThreadProcessLaw (fun c _ k => threadProcess c [] k) := threadProcess_wrong (.obj 1) [.int 5] [] (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- The names are lost. -/
theorem threadProcess_wrong2 : ¬ThreadProcessLaw (fun c a _ => threadProcess c a []) := threadProcess_wrong (.obj 1) [] [(cs "target", .obj 4)] (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- The context is an argument. -/
theorem threadProcess_wrong3 : ¬ThreadProcessLaw (fun c a k => threadProcess c (c :: a) k) := threadProcess_wrong (.obj 1) [] [] (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- A process of the context -/
theorem threadProcess_wrong4 : ¬ThreadProcessLaw (poolProcess) := threadProcess_wrong (.obj 1) [] [] (tell [ob 3, ob 4]) (w0) (by decide +kernel)
def GetSentinelsLaw (p : M V) : Prop := ∀ w s, Usual w s → GetSentinelsAt w s (p w s)
theorem getSentinelsLaw : GetSentinelsLaw getSentinels := fun _ _ _ => getSentinels_iff.2 rfl
theorem getSentinels_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (getSentinels w s)) (u : Usual w s := by usual) : ¬GetSentinelsLaw p := fun L => law_wrong (fun _ _ _ => getSentinels_iff) nsw w s dif (L w s u)
/-- Only the one of the results -/
theorem getSentinels_wrong1 : ¬GetSentinelsLaw (thenGive (fun r => V.list ((mem r).take 1)) getSentinels) := getSentinels_wrong  (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- The other way round -/
theorem getSentinels_wrong2 : ¬GetSentinelsLaw (thenGive (fun r => V.list (mem r).reverse) getSentinels) := getSentinels_wrong  (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- A tuple -/
theorem getSentinels_wrong3 : ¬GetSentinelsLaw (thenGive (fun r => tup (mem r)) getSentinels) := getSentinels_wrong  (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- Only the notifier -/
theorem getSentinels_wrong4 : ¬GetSentinelsLaw (tpSentinels) := getSentinels_wrong  (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- An empty list for a missing queue -/
theorem getSentinels_wrong5 : ¬GetSentinelsLaw (calm "AttributeError" (V.list []) getSentinels) := getSentinels_wrong  (tell []) (bare) (by decide +kernel)
def TpSentinelsLaw (p : M V) : Prop := ∀ w s, Usual w s → TpSentinelsAt w s (p w s)
theorem tpSentinelsLaw : TpSentinelsLaw tpSentinels := fun _ _ _ => tpSentinels_iff.2 rfl
theorem tpSentinels_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (tpSentinels w s)) (u : Usual w s := by usual) : ¬TpSentinelsLaw p := fun L => law_wrong (fun _ _ _ => tpSentinels_iff) nsw w s dif (L w s u)
/-- Both -/
theorem tpSentinels_wrong1 : ¬TpSentinelsLaw (getSentinels) := tpSentinels_wrong  (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- None of them -/
theorem tpSentinels_wrong2 : ¬TpSentinelsLaw (return V.list []) := tpSentinels_wrong  (tell [ob 3]) (w0) (by decide +kernel)
/-- The queue itself -/
theorem tpSentinels_wrong3 : ¬TpSentinelsLaw (do let b ← ownA "self._change_notifier" "ThreadPool"; return V.list [b]) := tpSentinels_wrong  (tell [ob 3]) (w0) (by decide +kernel)
/-- An empty list for a missing queue -/
theorem tpSentinels_wrong4 : ¬TpSentinelsLaw (calm "AttributeError" (V.list []) tpSentinels) := tpSentinels_wrong  (tell []) (bare) (by decide +kernel)
def WorkerSentinelsLaw (p : Nat → V → M V) : Prop := ∀ (a : V) w s, Usual w s → (∀ n, WorkerSentinelsAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem workerSentinelsLaw : WorkerSentinelsLaw workerSentinels := fun a _ _ _ => ⟨fun _ => workerSentinels_iff.2 rfl, workerSentinels_settled a⟩
theorem workerSentinels_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nsw (p 9 a w s) ≠ look nsw (workerSentinels 9 a w s)) (u : Usual w s := by usual) : ¬WorkerSentinelsLaw p := fun L => law_wrong (fun _ _ _ => workerSentinels_iff) nsw w s dif ((L a w s u).1 9)
/-- None of them -/
theorem workerSentinels_wrong1 : ¬WorkerSentinelsLaw (fun _ _ => return V.list []) := workerSentinels_wrong (V.list [.obj 1]) (tell [yes_, ob 3]) (w0) (by decide +kernel)
/-- The workers themselves -/
theorem workerSentinels_wrong2 : ¬WorkerSentinelsLaw (fun _ v => return V.list (mem v)) := workerSentinels_wrong (V.list [.obj 1]) (tell [yes_, ob 3]) (w0) (by decide +kernel)
/-- None for a worker without one -/
theorem workerSentinels_wrong3 : ¬WorkerSentinelsLaw (fun n v => thenGive (fun r => V.list (if mem r = [] then [.none] else mem r)) (workerSentinels n v)) := workerSentinels_wrong (V.list [.obj 1]) (tell [no_]) (w0) (by decide +kernel)
/-- An exception ends the list. -/
theorem workerSentinels_wrong4 : ¬WorkerSentinelsLaw (fun n v => calm "ValueError" (V.list []) (workerSentinels n v)) := workerSentinels_wrong (V.list [.obj 1]) (tell [yes_, errG "ValueError"]) (w0) (by decide +kernel)
def TpWorkerSentinelsLaw (p : V → M V) : Prop := ∀ (a : V) w s, Usual w s → TpWorkerSentinelsAt a w s (p a w s)
theorem tpWorkerSentinelsLaw : TpWorkerSentinelsLaw tpWorkerSentinels := fun _ _ _ _ => tpWorkerSentinels_iff.2 rfl
theorem tpWorkerSentinels_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsw (p a w s) ≠ look nsw (tpWorkerSentinels a w s)) (u : Usual w s := by usual) : ¬TpWorkerSentinelsLaw p := fun L => law_wrong (fun _ _ _ => tpWorkerSentinels_iff) nsw w s dif (L a w s u)
/-- The workers -/
theorem tpWorkerSentinels_wrong1 : ¬TpWorkerSentinelsLaw (fun v => return v) := tpWorkerSentinels_wrong (V.list [.obj 1]) (tell []) (w0) (by decide +kernel)
/-- None -/
theorem tpWorkerSentinels_wrong2 : ¬TpWorkerSentinelsLaw (fun _ => return .none) := tpWorkerSentinels_wrong (V.list [.obj 1]) (tell []) (w0) (by decide +kernel)
/-- Those of processes -/
theorem tpWorkerSentinels_wrong3 : ¬TpWorkerSentinelsLaw (workerSentinels 9) := tpWorkerSentinels_wrong (V.list [.obj 1]) (tell [yes_, ob 3]) (w0) (by decide +kernel)
def JoinExitedLaw (p : V → M V) : Prop := ∀ (a : V) w s, Usual w s → JoinExitedAt a w s (p a w s)
theorem joinExitedLaw : JoinExitedLaw joinExited := fun _ _ _ _ => joinExited_iff.2 rfl
theorem joinExited_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsw (p a w s) ≠ look nsw (joinExited a w s)) (u : Usual w s := by usual) : ¬JoinExitedLaw p := fun L => law_wrong (fun _ _ _ => joinExited_iff) nsw w s dif (L a w s u)
/-- True in any case -/
theorem joinExited_wrong1 : ¬JoinExitedLaw (fun v => thenGive (fun _ => .bool true) (joinExited v)) := joinExited_wrong (refV 0) (tell [okN, okN]) (w0) (by decide +kernel)
/-- The worker stays in the list. -/
theorem joinExited_wrong2 : ¬JoinExitedLaw (fun v => unsaved "object 0" (joinExited v)) := joinExited_wrong (refV 0) (tell [okI 0, okN, okN, okN]) (w0) (by decide +kernel)
/-- It is not joined. -/
theorem joinExited_wrong3 : ¬JoinExitedLaw (fun v => without "join" (joinExited v)) := joinExited_wrong (refV 0) (tell [okI 0, okN, okN, okN]) (w0) (by decide +kernel)
/-- None in any case -/
theorem joinExited_wrong4 : ¬JoinExitedLaw (fun v => thenGive (fun _ => .none) (joinExited v)) := joinExited_wrong (refV 0) (tell [okI 0, okN, okN, okN]) (w0) (by decide +kernel)
/-- An error of the join is passed over. -/
theorem joinExited_wrong5 : ¬JoinExitedLaw (fun v => tryX (joinExited v) ["ValueError"] fun _ => return .bool false) := joinExited_wrong (refV 0) (tell [okI 0, okN, errG "ValueError"]) (w0) (by decide +kernel)
def RepopulateLaw (p : M V) : Prop := ∀ w s, Usual w s → RepopulateAt w s (p w s)
theorem repopulateLaw : RepopulateLaw repopulate := fun _ _ _ => repopulate_iff.2 rfl
theorem repopulate_wrong {p : M V} (w : World) (s : S) (dif : look nsw (p w s) ≠ look nsw (repopulate w s)) (u : Usual w s := by usual) : ¬RepopulateLaw p := fun L => law_wrong (fun _ _ _ => repopulate_iff) nsw w s dif (L w s u)
/-- wrap_exception is lost. -/
theorem repopulate_wrong1 : ¬RepopulateLaw (withArgs "self._repopulate_pool_static" (fun l => l.take 9) repopulate) := repopulate_wrong  (tell []) (w0) (by decide +kernel)
/-- The queues change places. -/
theorem repopulate_wrong2 : ¬RepopulateLaw (withArgs "self._repopulate_pool_static" (fun l => l.take 4 ++ [l.getD 5 .none, l.getD 4 .none] ++ l.drop 6) repopulate) := repopulate_wrong  (tell []) (w0) (by decide +kernel)
/-- None is the answer. -/
theorem repopulate_wrong3 : ¬RepopulateLaw (thenGive (fun _ => .none) repopulate) := repopulate_wrong  (tell [ob 3]) (w0) (by decide +kernel)
/-- Nothing for a missing attribute -/
theorem repopulate_wrong4 : ¬RepopulateLaw (calm "AttributeError" .none repopulate) := repopulate_wrong  (tell []) (bare) (by decide +kernel)
def RepopStaticLaw (p : V → V → V → V → V → V → V → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (g : V) (h : V) (i : V) (j : V) w s, Usual w s → RepopStaticAt a b c d e f g h i j w s (p a b c d e f g h i j w s)
theorem repopStaticLaw : RepopStaticLaw repopStatic := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => repopStatic_iff.2 rfl
theorem repopStatic_wrong {p : V → V → V → V → V → V → V → V → V → V → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (g : V) (h : V) (i : V) (j : V) (w : World) (s : S) (dif : look nsw (p a b c d e f g h i j w s) ≠ look nsw (repopStatic a b c d e f g h i j w s)) (u : Usual w s := by usual) : ¬RepopStaticLaw p := fun L => law_wrong (fun _ _ _ => repopStatic_iff) nsw w s dif (L a b c d e f g h i j w s u)
/-- One too many -/
theorem repopStatic_wrong1 : ¬RepopStaticLaw (fun a b c d e f g h i j => repopStatic a b (inc 1 c) d e f g h i j) := repopStatic_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [ob 3, okS "Process-1", okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- maxtasks is lost. -/
theorem repopStatic_wrong2 : ¬RepopStaticLaw (fun a b c d e f g h _ j => repopStatic a b c d e f g h .none j) := repopStatic_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [ob 3, okS "Process-1", okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- It is not started. -/
theorem repopStatic_wrong3 : ¬RepopStaticLaw (fun a b c d e f g h i j => without "start" (repopStatic a b c d e f g h i j)) := repopStatic_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [ob 3, okS "Process-1", okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- No daemon and no name -/
theorem repopStatic_wrong4 : ¬RepopStaticLaw (fun a b c d e f g h i j => without "setattr" (repopStatic a b c d e f g h i j)) := repopStatic_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [ob 3, okS "Process-1", okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- It is not in the pool. -/
theorem repopStatic_wrong5 : ¬RepopStaticLaw (fun a b c d e f g h i j => unsaved "object 0" (repopStatic a b c d e f g h i j)) := repopStatic_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [ob 3, okS "Process-1", okN, okN, okN, okN]) (w0) (by decide +kernel)
/-- One that does not start is passed over. -/
theorem repopStatic_wrong6 : ¬RepopStaticLaw (fun a b c d e f g h i j => calm "OSError" .none (repopStatic a b c d e f g h i j)) := repopStatic_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [ob 3, okS "Process-1", okN, okN, errG "OSError"]) (w0) (by decide +kernel)
def MaintainLaw (p : V → V → V → V → V → V → V → V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (g : V) (h : V) (i : V) (j : V) w s, Usual w s → MaintainAt a b c d e f g h i j w s (p a b c d e f g h i j w s)
theorem maintainLaw : MaintainLaw maintain := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => maintain_iff.2 rfl
theorem maintain_wrong {p : V → V → V → V → V → V → V → V → V → V → M V} (a : V) (b : V) (c : V) (d : V) (e : V) (f : V) (g : V) (h : V) (i : V) (j : V) (w : World) (s : S) (dif : look nsw (p a b c d e f g h i j w s) ≠ look nsw (maintain a b c d e f g h i j w s)) (u : Usual w s := by usual) : ¬MaintainLaw p := fun L => law_wrong (fun _ _ _ => maintain_iff) nsw w s dif (L a b c d e f g h i j w s u)
/-- New workers in any case -/
theorem maintain_wrong1 : ¬MaintainLaw (fun a b c d e f g h i j => do let r ← maintain a b c d e f g h i j; let _ ← call "Pool._repopulate_pool_static" [a, b, c, d, e, f, g, h, i, j]; return r) := maintain_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [no_]) (w0) (by decide +kernel)
/-- No new workers -/
theorem maintain_wrong2 : ¬MaintainLaw (fun a b c d e f g h i j => without "Pool._repopulate_pool_static" (maintain a b c d e f g h i j)) := maintain_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [yes_]) (w0) (by decide +kernel)
/-- maxtasks is lost. -/
theorem maintain_wrong3 : ¬MaintainLaw (fun a b c d e f g h _ j => maintain a b c d e f g h .none j) := maintain_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [yes_]) (w0) (by decide +kernel)
/-- A start error is passed over. -/
theorem maintain_wrong4 : ¬MaintainLaw (fun a b c d e f g h i j => calm "OSError" .none (maintain a b c d e f g h i j)) := maintain_wrong (.obj 1) (.obj 2) (.int 3) (refV 0) (.obj 4) (.obj 5) .none (tup []) (.int 8) (.bool true) (tell [yes_, errG "OSError"]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:180-181, 279-343, 925-927, 938-943 -/
def ProcessHere : Prop := PoolProcessLaw poolProcess ∧ ThreadProcessLaw threadProcess ∧ GetSentinelsLaw getSentinels ∧ TpSentinelsLaw tpSentinels ∧ WorkerSentinelsLaw workerSentinels ∧ TpWorkerSentinelsLaw tpWorkerSentinels ∧ JoinExitedLaw joinExited ∧ RepopulateLaw repopulate ∧ RepopStaticLaw repopStatic ∧ MaintainLaw maintain
theorem processHere : ProcessHere := ⟨poolProcessLaw, threadProcessLaw, getSentinelsLaw, tpSentinelsLaw, workerSentinelsLaw, tpWorkerSentinelsLaw, joinExitedLaw, repopulateLaw, repopStaticLaw, maintainLaw⟩

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
