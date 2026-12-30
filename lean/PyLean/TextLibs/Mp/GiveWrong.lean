import PyLean.TextLibs.Mp.Wrong
import PyLean.TextLibs.Mp.TaskWrong
import PyLean.TextLibs.Mp.Give

/-! The laws of Mp/Give.lean for any function, and wrong functions that they refute -/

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

def PoolApplyLaw (p : V → O → O → M V) : Prop := ∀ (a : V) (b : O) (c : O) w s, Usual w s → PoolApplyAt a b c w s (p a b c w s)
theorem poolApplyLaw : PoolApplyLaw poolApply := fun _ _ _ _ _ _ => poolApply_iff.2 rfl
theorem poolApply_wrong {p : V → O → O → M V} (a : V) (b : O) (c : O) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (poolApply a b c w s)) (u : Usual w s := by usual) : ¬PoolApplyLaw p := fun L => law_wrong (fun _ _ _ => poolApply_iff) nsw w s dif (L a b c w s u)
/-- It does not wait. -/
theorem poolApply_wrong1 : ¬PoolApplyLaw (fun a b c => call "self.apply_async" [a, b.getD (tup []), c.getD (dictV [])]) := poolApply_wrong (.obj 1) none none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- The arguments are lost. -/
theorem poolApply_wrong2 : ¬PoolApplyLaw (fun a _ c => poolApply a none c) := poolApply_wrong (.obj 1) (some (tup [.int 1])) none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- The names are lost. -/
theorem poolApply_wrong3 : ¬PoolApplyLaw (fun a b _ => poolApply a b none) := poolApply_wrong (.obj 1) none (some (dictV [(st "a", .int 1)])) (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- None for the names when they are left out -/
theorem poolApply_wrong4 : ¬PoolApplyLaw (fun a b c => poolApply a b (some (c.getD .none))) := poolApply_wrong (.obj 1) none none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- An error of the task gives None. -/
theorem poolApply_wrong5 : ¬PoolApplyLaw (fun a b c => calm "ValueError" .none (poolApply a b c)) := poolApply_wrong (.obj 1) none none (tell [ob 3, errG "ValueError"]) (w0) (by decide +kernel)
def PoolMapLaw (p : V → V → O → M V) : Prop := ∀ (a : V) (b : V) (c : O) w s, Usual w s → PoolMapAt a b c w s (p a b c w s)
theorem poolMapLaw : PoolMapLaw poolMap := fun _ _ _ _ _ _ => poolMap_iff.2 rfl
theorem poolMap_wrong {p : V → V → O → M V} (a : V) (b : V) (c : O) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (poolMap a b c w s)) (u : Usual w s := by usual) : ¬PoolMapLaw p := fun L => law_wrong (fun _ _ _ => poolMap_iff) nsw w s dif (L a b c w s u)
/-- The chunksize is lost. -/
theorem poolMap_wrong1 : ¬PoolMapLaw (fun a b _ => poolMap a b none) := poolMap_wrong (.obj 1) (.obj 2) (some (.int 3)) (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- Pieces of 1 when no size is given -/
theorem poolMap_wrong2 : ¬PoolMapLaw (fun a b c => poolMap a b (some (c.getD (.int 1)))) := poolMap_wrong (.obj 1) (.obj 2) none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- The other way to call the function -/
theorem poolMap_wrong3 : ¬PoolMapLaw (poolStarmap) := poolMap_wrong (.obj 1) (.obj 2) none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- It does not wait. -/
theorem poolMap_wrong4 : ¬PoolMapLaw (fun a b c => call "self._map_async" [a, b, cls "mapstar", c.getD .none]) := poolMap_wrong (.obj 1) (.obj 2) none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- An error of a task gives None. -/
theorem poolMap_wrong5 : ¬PoolMapLaw (fun a b c => calm "ValueError" .none (poolMap a b c)) := poolMap_wrong (.obj 1) (.obj 2) none (tell [ob 3, errG "ValueError"]) (w0) (by decide +kernel)
def PoolStarmapLaw (p : V → V → O → M V) : Prop := ∀ (a : V) (b : V) (c : O) w s, Usual w s → PoolStarmapAt a b c w s (p a b c w s)
theorem poolStarmapLaw : PoolStarmapLaw poolStarmap := fun _ _ _ _ _ _ => poolStarmap_iff.2 rfl
theorem poolStarmap_wrong {p : V → V → O → M V} (a : V) (b : V) (c : O) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (poolStarmap a b c w s)) (u : Usual w s := by usual) : ¬PoolStarmapLaw p := fun L => law_wrong (fun _ _ _ => poolStarmap_iff) nsw w s dif (L a b c w s u)
/-- The chunksize is lost. -/
theorem poolStarmap_wrong1 : ¬PoolStarmapLaw (fun a b _ => poolStarmap a b none) := poolStarmap_wrong (.obj 1) (.obj 2) (some (.int 3)) (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- Pieces of 1 when no size is given -/
theorem poolStarmap_wrong2 : ¬PoolStarmapLaw (fun a b c => poolStarmap a b (some (c.getD (.int 1)))) := poolStarmap_wrong (.obj 1) (.obj 2) none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- The other way to call the function -/
theorem poolStarmap_wrong3 : ¬PoolStarmapLaw (poolMap) := poolStarmap_wrong (.obj 1) (.obj 2) none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- It does not wait. -/
theorem poolStarmap_wrong4 : ¬PoolStarmapLaw (fun a b c => call "self._map_async" [a, b, cls "starmapstar", c.getD .none]) := poolStarmap_wrong (.obj 1) (.obj 2) none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
/-- An error of a task gives None. -/
theorem poolStarmap_wrong5 : ¬PoolStarmapLaw (fun a b c => calm "ValueError" .none (poolStarmap a b c)) := poolStarmap_wrong (.obj 1) (.obj 2) none (tell [ob 3, errG "ValueError"]) (w0) (by decide +kernel)
def StarmapAsyncLaw (p : V → V → O → O → O → M V) : Prop := ∀ (a : V) (b : V) (c : O) (d : O) (e : O) w s, Usual w s → StarmapAsyncAt a b c d e w s (p a b c d e w s)
theorem starmapAsyncLaw : StarmapAsyncLaw starmapAsync := fun _ _ _ _ _ _ _ _ => starmapAsync_iff.2 rfl
theorem starmapAsync_wrong {p : V → V → O → O → O → M V} (a : V) (b : V) (c : O) (d : O) (e : O) (w : World) (s : S) (dif : look nsw (p a b c d e w s) ≠ look nsw (starmapAsync a b c d e w s)) (u : Usual w s := by usual) : ¬StarmapAsyncLaw p := fun L => law_wrong (fun _ _ _ => starmapAsync_iff) nsw w s dif (L a b c d e w s u)
/-- The callbacks change places. -/
theorem starmapAsync_wrong1 : ¬StarmapAsyncLaw (fun a b c d e => starmapAsync a b c e d) := starmapAsync_wrong (.obj 1) (.obj 2) none (some (.obj 5)) none (tell [ob 3]) (w0) (by decide +kernel)
/-- The callback for errors is lost. -/
theorem starmapAsync_wrong2 : ¬StarmapAsyncLaw (fun a b c d _ => starmapAsync a b c d none) := starmapAsync_wrong (.obj 1) (.obj 2) none none (some (.obj 5)) (tell [ob 3]) (w0) (by decide +kernel)
/-- Pieces of 1 when no size is given -/
theorem starmapAsync_wrong3 : ¬StarmapAsyncLaw (fun a b c d e => starmapAsync a b (some (c.getD (.int 1))) d e) := starmapAsync_wrong (.obj 1) (.obj 2) none none none (tell [ob 3]) (w0) (by decide +kernel)
/-- The other way to call the function -/
theorem starmapAsync_wrong4 : ¬StarmapAsyncLaw (mapAsync) := starmapAsync_wrong (.obj 1) (.obj 2) none none none (tell [ob 3]) (w0) (by decide +kernel)
/-- It waits. -/
theorem starmapAsync_wrong5 : ¬StarmapAsyncLaw (fun a b c d e => do let r ← starmapAsync a b c d e; method "get" r []) := starmapAsync_wrong (.obj 1) (.obj 2) none none none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
def MapAsyncLaw (p : V → V → O → O → O → M V) : Prop := ∀ (a : V) (b : V) (c : O) (d : O) (e : O) w s, Usual w s → MapAsyncAt a b c d e w s (p a b c d e w s)
theorem mapAsyncLaw : MapAsyncLaw mapAsync := fun _ _ _ _ _ _ _ _ => mapAsync_iff.2 rfl
theorem mapAsync_wrong {p : V → V → O → O → O → M V} (a : V) (b : V) (c : O) (d : O) (e : O) (w : World) (s : S) (dif : look nsw (p a b c d e w s) ≠ look nsw (mapAsync a b c d e w s)) (u : Usual w s := by usual) : ¬MapAsyncLaw p := fun L => law_wrong (fun _ _ _ => mapAsync_iff) nsw w s dif (L a b c d e w s u)
/-- The callbacks change places. -/
theorem mapAsync_wrong1 : ¬MapAsyncLaw (fun a b c d e => mapAsync a b c e d) := mapAsync_wrong (.obj 1) (.obj 2) none (some (.obj 5)) none (tell [ob 3]) (w0) (by decide +kernel)
/-- The callback for errors is lost. -/
theorem mapAsync_wrong2 : ¬MapAsyncLaw (fun a b c d _ => mapAsync a b c d none) := mapAsync_wrong (.obj 1) (.obj 2) none none (some (.obj 5)) (tell [ob 3]) (w0) (by decide +kernel)
/-- Pieces of 1 when no size is given -/
theorem mapAsync_wrong3 : ¬MapAsyncLaw (fun a b c d e => mapAsync a b (some (c.getD (.int 1))) d e) := mapAsync_wrong (.obj 1) (.obj 2) none none none (tell [ob 3]) (w0) (by decide +kernel)
/-- The other way to call the function -/
theorem mapAsync_wrong4 : ¬MapAsyncLaw (starmapAsync) := mapAsync_wrong (.obj 1) (.obj 2) none none none (tell [ob 3]) (w0) (by decide +kernel)
/-- It waits. -/
theorem mapAsync_wrong5 : ¬MapAsyncLaw (fun a b c d e => do let r ← mapAsync a b c d e; method "get" r []) := mapAsync_wrong (.obj 1) (.obj 2) none none none (tell [ob 3, ob 4]) (w0) (by decide +kernel)
def ApplyAsyncLaw (p : V → O → O → O → O → M V) : Prop := ∀ (a : V) (b : O) (c : O) (d : O) (e : O) w s, Usual w s → ApplyAsyncAt a b c d e w s (p a b c d e w s)
theorem applyAsyncLaw : ApplyAsyncLaw applyAsync := fun _ _ _ _ _ _ _ _ => applyAsync_iff.2 rfl
theorem applyAsync_wrong {p : V → O → O → O → O → M V} (a : V) (b : O) (c : O) (d : O) (e : O) (w : World) (s : S) (dif : look nsw (p a b c d e w s) ≠ look nsw (applyAsync a b c d e w s)) (u : Usual w s := by usual) : ¬ApplyAsyncLaw p := fun L => law_wrong (fun _ _ _ => applyAsync_iff) nsw w s dif (L a b c d e w s u)
/-- The callbacks change places. -/
theorem applyAsync_wrong1 : ¬ApplyAsyncLaw (fun a b c d e => applyAsync a b c e d) := applyAsync_wrong (.obj 1) none none (some (.obj 5)) none (tell [okN, ob 3, okI 5, okN]) (w0) (by decide +kernel)
/-- The names are lost. -/
theorem applyAsync_wrong2 : ¬ApplyAsyncLaw (fun a b _ d e => applyAsync a b none d e) := applyAsync_wrong (.obj 1) none (some (dictV [(st "a", .int 1)])) none none (tell [okN, ob 3, okI 5, okN]) (w0) (by decide +kernel)
/-- Nobody asks whether the pool runs. -/
theorem applyAsync_wrong3 : ¬ApplyAsyncLaw (fun a b c d e => without "self._check_running" (applyAsync a b c d e)) := applyAsync_wrong (.obj 1) none none none none (tell [okN, ob 3, okI 5, okN]) (w0) (by decide +kernel)
/-- The task alone, not in a list -/
theorem applyAsync_wrong4 : ¬ApplyAsyncLaw (fun a b c d e => withArgs "put" (fun l => l.take 1 ++ [tup [(mem ((mem (l.getD 1 .none)).headD .none)).headD .none, .none]]) (applyAsync a b c d e)) := applyAsync_wrong (.obj 1) none none none none (tell [okN, ob 3, okI 5, okN]) (w0) (by decide +kernel)
/-- None for the arguments when they are left out -/
theorem applyAsync_wrong5 : ¬ApplyAsyncLaw (fun a b c d e => applyAsync a (some (b.getD .none)) c d e) := applyAsync_wrong (.obj 1) none none none none (tell [okN, ob 3, okI 5, okN]) (w0) (by decide +kernel)
/-- None is the answer for a closed pool. -/
theorem applyAsync_wrong6 : ¬ApplyAsyncLaw (fun a b c d e => calm "ValueError" .none (applyAsync a b c d e)) := applyAsync_wrong (.obj 1) none none none none (tell [errG "ValueError"]) (w0) (by decide +kernel)
def MapAsyncAllLaw (p : Nat → V → V → V → O → O → O → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : O) (e : O) (f : O) w s, Usual w s → (∀ n, MapAsyncAllAt n a b c d e f w s (p n a b c d e f w s)) ∧ Settled fun n => p n a b c d e f
theorem mapAsyncAllLaw : MapAsyncAllLaw mapAsyncAll := fun a b c d e f _ _ _ => ⟨fun _ => mapAsyncAll_iff.2 rfl, mapAsyncAll_settled a b c d e f⟩
theorem mapAsyncAll_wrong {p : Nat → V → V → V → O → O → O → M V} (a : V) (b : V) (c : V) (d : O) (e : O) (f : O) (w : World) (s : S) (dif : look nsw (p 9 a b c d e f w s) ≠ look nsw (mapAsyncAll 9 a b c d e f w s)) (u : Usual w s := by usual) : ¬MapAsyncAllLaw p := fun L => law_wrong (fun _ _ _ => mapAsyncAll_iff) nsw w s dif ((L a b c d e f w s u).1 9)
/-- Pieces of 1 when no size is given -/
theorem mapAsyncAll_wrong1 : ¬MapAsyncAllLaw (fun n a b m c d e => mapAsyncAll n a b m (some (c.getD (.int 1))) d e) := mapAsyncAll_wrong (.obj 1) (V.list [.int 1, .int 2, .int 3, .int 4, .int 5, .int 6, .int 7, .int 8, .int 9]) (cls "mapstar") none none none (tell [okN, ob 41, ob 42, okI 5, ob 43, okN]) (w0) (by decide +kernel)
/-- The rest has no piece of its own: 9 // 8 -/
theorem mapAsyncAll_wrong2 : ¬MapAsyncAllLaw (fun n a b m c d e => withArgs "Pool._get_tasks" (fun l => l.take 2 ++ [inc (-1) (l.getD 2 .none)]) (mapAsyncAll n a b m c d e)) := mapAsyncAll_wrong (.obj 1) (V.list [.int 1, .int 2, .int 3, .int 4, .int 5, .int 6, .int 7, .int 8, .int 9]) (cls "mapstar") none none none (tell [okN, ob 41, ob 42, okI 5, ob 43, okN]) (w0) (by decide +kernel)
/-- The callbacks change places. -/
theorem mapAsyncAll_wrong3 : ¬MapAsyncAllLaw (fun n a b m c d e => mapAsyncAll n a b m c e d) := mapAsyncAll_wrong (.obj 1) (V.list [.int 1, .int 2, .int 3, .int 4, .int 5, .int 6, .int 7, .int 8, .int 9]) (cls "mapstar") none (some (.obj 5)) none (tell [okN, ob 41, ob 42, okI 5, ob 43, okN]) (w0) (by decide +kernel)
/-- mapstar in any case -/
theorem mapAsyncAll_wrong4 : ¬MapAsyncAllLaw (fun n a b _ c d e => mapAsyncAll n a b (cls "mapstar") c d e) := mapAsyncAll_wrong (.obj 1) (V.list [.int 1, .int 2, .int 3, .int 4, .int 5, .int 6, .int 7, .int 8, .int 9]) (cls "starmapstar") none none none (tell [okN, ob 41, ob 42, okI 5, ob 43, okN]) (w0) (by decide +kernel)
/-- The size that is given counts for no task too. -/
theorem mapAsyncAll_wrong5 : ¬MapAsyncAllLaw (fun n a b m c d e => withArgs "MapResult" (fun l => l.take 1 ++ [c.getD .none] ++ l.drop 2) (mapAsyncAll n a b m c d e)) := mapAsyncAll_wrong (.obj 1) (V.list []) (cls "mapstar") (some (.int 3)) none none (tell [okN, ob 41, ob 42, okI 5, ob 43, okN]) (w0) (by decide +kernel)
/-- Nobody asks whether the pool runs. -/
theorem mapAsyncAll_wrong6 : ¬MapAsyncAllLaw (fun n a b m c d e => without "self._check_running" (mapAsyncAll n a b m c d e)) := mapAsyncAll_wrong (.obj 1) (V.list [.int 1, .int 2, .int 3, .int 4, .int 5, .int 6, .int 7, .int 8, .int 9]) (cls "mapstar") none none none (tell [okN, ob 41, ob 42, okI 5, ob 43, okN]) (w0) (by decide +kernel)
/-- What is not iterable is passed over. -/
theorem mapAsyncAll_wrong7 : ¬MapAsyncAllLaw (fun n a b m c d e => calm "TypeError" .none (mapAsyncAll n a b m c d e)) := mapAsyncAll_wrong (.obj 1) (.int 5) (cls "mapstar") none none none (tell [okN, ob 41, ob 42, okI 5, ob 43, okN]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:355-383, 453-498 -/
def GiveHere : Prop := PoolApplyLaw poolApply ∧ PoolMapLaw poolMap ∧ PoolStarmapLaw poolStarmap ∧ StarmapAsyncLaw starmapAsync ∧ MapAsyncLaw mapAsync ∧ ApplyAsyncLaw applyAsync ∧ MapAsyncAllLaw mapAsyncAll
theorem giveHere : GiveHere := ⟨poolApplyLaw, poolMapLaw, poolStarmapLaw, starmapAsyncLaw, mapAsyncLaw, applyAsyncLaw, mapAsyncAllLaw⟩
/-- A wrong step of a generator: e makes a value of what it gives, so that it can be compared. -/
theorem step_wrong {A : Type} {At : R A → Prop} {m p : M A} {w s} (h : ∀ {y}, At y ↔ y = m w s) (e : A → V) (dif : look nsw (Then (p w s) fun a s => (.ok (e a), s)) ≠ look nsw (Then (m w s) fun a s => (.ok (e a), s))) : ¬At (p w s) := fun k => dif (by rw [h.1 k])
/-- The answer, and where the generator stands: how much is before it, or -1 at its end -/
def ofGuard : Option V × Guard → V | (o, g) => V.list [o.getD (st "end"), match g with | .start => st "start" | .behind _ i => .int i | .over => .int (-1)]
def leftOf : Src → V | .left l => V.list l | .from v => v
def ofTasks : Option V × Tasks → V | (o, g) => V.list [o.getD (st "end"), match g with | .start => st "start" | .behind q => leftOf q | .over => .int (-1)]
def ofItems : Option V × Items → V | (o, g) => V.list [o.getD (st "end"), match g with | .outer => st "outer" | .inner q => leftOf q | .over => .int (-1)]
/-! ### _guarded_task_generation -/
def GuardLaw (p : V → V → V → Guard → M (Option V × Guard)) : Prop := ∀ j f i g w s, Usual w s → GuardNext j f i w s (p j f i g w s) g
theorem guardLaw : GuardLaw guardNext := fun _ _ _ _ _ _ _ => guardNext_iff.2 rfl
theorem guard_wrong {p : V → V → V → Guard → M (Option V × Guard)} (j f i : V) (g : Guard) (w : World) (s : S) (dif : look nsw (Then (p j f i g w s) fun a s => (.ok (ofGuard a), s)) ≠ look nsw (Then (guardNext j f i g w s) fun a s => (.ok (ofGuard a), s))) (u : Usual w s := by usual) : ¬GuardLaw p := fun L => step_wrong guardNext_iff ofGuard dif (L j f i g w s u)
/-- An exception of the iterable is lost: the tasks end. -/
theorem guard_wrong1 : ¬GuardLaw (fun j f i g => do let r ← guardNext j f i g; match r with | (some _, .over) => return (none, .over) | r => return r) := guard_wrong (.int 1) (.obj 2) (.obj 3) .start (tell [ob 4, errG "ValueError"]) w0 (by decide +kernel)
/-- The numbers begin with 1. -/
theorem guard_wrong2 : ¬GuardLaw (fun j f i g => match g with | .start => do let q ← openS i; guardFrom j f q 1 | g => guardNext j f i g) := guard_wrong (.int 1) (.obj 2) (V.list [.int 7]) .start (tell []) w0 (by decide +kernel)
/-- The number of the job is lost. -/
theorem guard_wrong3 : ¬GuardLaw (fun _ f i g => guardNext (.int 0) f i g) := guard_wrong (.int 1) (.obj 2) (V.list [.int 7]) .start (tell []) w0 (by decide +kernel)
/-- An exception in the middle has the number of the task before. -/
theorem guard_wrong4 : ¬GuardLaw (fun j f i g => match g with | .behind q (k + 1) => tryK (takeS q) ["Exception"] (fun e => return (some (failTask j k e), .over)) fun _ => guardNext j f i g | g => guardNext j f i g) := guard_wrong (.int 1) (.obj 2) (.obj 3) (.behind (.from (.obj 4)) 1) (tell [errG "ValueError"]) w0 (by decide +kernel)
/-- An iterable that has none goes out as an exception. -/
theorem guard_wrong5 : ¬GuardLaw (fun j f i g => match g with | .start => do let q ← openS i; guardFrom j f q 0 | g => guardNext j f i g) := guard_wrong (.int 1) (.obj 2) (.int 5) .start (tell []) w0 (by decide +kernel)
/-! ### _get_tasks -/
def TasksLaw (p : Nat → V → V → V → Tasks → M (Option V × Tasks)) : Prop := ∀ f i k g, (∀ n w s, Usual w s → TasksNext n f i k g w s (p n f i k g w s)) ∧ Settled fun n => p n f i k g
theorem tasksLaw : TasksLaw tasksNext := fun _ _ _ _ => ⟨fun _ _ _ _ => tasksNext_iff.2 rfl, tasksNext_settled _ _ _ _⟩
theorem tasks_wrong {p : Nat → V → V → V → Tasks → M (Option V × Tasks)} (f i k : V) (g : Tasks) (w : World) (s : S) (dif : look nsw (Then (p 9 f i k g w s) fun a s => (.ok (ofTasks a), s)) ≠ look nsw (Then (tasksNext 9 f i k g w s) fun a s => (.ok (ofTasks a), s))) (u : Usual w s := by usual) : ¬TasksLaw p := fun L => step_wrong tasksNext_iff ofTasks dif ((L f i k g).1 9 w s u)
def three : V := V.list [.int 1, .int 2, .int 3]
/-- A last piece that is not full is lost. -/
theorem tasks_wrong1 : ¬TasksLaw (fun n f i k g => do let r ← tasksNext n f i k g; if (mem ((mem (r.1.getD .none)).getD 1 .none)).length = 1 then return (none, .over) else return r) := tasks_wrong (.obj 1) three (.int 2) (.behind (.left [.int 3])) (tell []) w0 (by decide +kernel)
/-- The function is lost. -/
theorem tasks_wrong2 : ¬TasksLaw (fun n _ i k g => tasksNext n .none i k g) := tasks_wrong (.obj 1) three (.int 2) .start (tell []) w0 (by decide +kernel)
/-- One piece for all -/
theorem tasks_wrong3 : ¬TasksLaw (fun n f i _ g => tasksNext n f i .none g) := tasks_wrong (.obj 1) three (.int 2) .start (tell []) w0 (by decide +kernel)
/-- A size that islice does not take ends the tasks. -/
theorem tasks_wrong4 : ¬TasksLaw (fun n f i k g => tryX (tasksNext n f i k g) ["ValueError"] fun _ => return (none, .over)) := tasks_wrong (.obj 1) three (.int (-1)) .start (tell []) w0 (by decide +kernel)
/-- One text for each size that islice does not take -/
theorem tasks_wrong6 : ¬TasksLaw (fun n f i k g => tryX (tasksNext n f i k g) ["ValueError"] fun e => raise { e with text := cs "Stop argument for islice() must be None or an integer: 0 <= x <= sys.maxsize." }) := tasks_wrong (.obj 1) three (.int (-5)) .start (tell []) w0 (by decide +kernel)
/-- The text for -5 also for -1 -/
theorem tasks_wrong7 : ¬TasksLaw (fun n f i k g => tryX (tasksNext n f i k g) ["ValueError"] fun e => raise { e with text := cs "Indices for islice() must be None or an integer: 0 <= x <= sys.maxsize." }) := tasks_wrong (.obj 1) three (.int (-1)) .start (tell []) w0 (by decide +kernel)
/-- One member too many is read behind a full piece. -/
theorem tasks_wrong5 : ¬TasksLaw (fun n f i k g => do let r ← tasksNext n f i k g; match r.2 with | .behind (.from v) => do let _ ← call "next" [v]; return r | _ => return r) := tasks_wrong (.obj 1) (.obj 2) (.int 1) .start (tell [ob 3, ob 3, okI 7, okI 8]) w0 (by decide +kernel)
/-! ### The generator that imap and imap_unordered give for pieces -/
def ItemsLaw (p : Nat → V → Items → M (Option V × Items)) : Prop := ∀ i g, (∀ n w s, Usual w s → ItemsNext n i g w s (p n i g w s)) ∧ Settled fun n => p n i g
theorem itemsLaw : ItemsLaw itemsNext := fun _ _ => ⟨fun _ _ _ _ => itemsNext_iff.2 rfl, itemsNext_settled _ _⟩
theorem items_wrong {p : Nat → V → Items → M (Option V × Items)} (i : V) (g : Items) (w : World) (s : S) (dif : look nsw (Then (p 9 i g w s) fun a s => (.ok (ofItems a), s)) ≠ look nsw (Then (itemsNext 9 i g w s) fun a s => (.ok (ofItems a), s))) (u : Usual w s := by usual) : ¬ItemsLaw p := fun L => step_wrong itemsNext_iff ofItems dif ((L i g).1 9 w s u)
/-- The pieces themselves -/
theorem items_wrong1 : ¬ItemsLaw (fun _ i _ => do let r ← takeS (.from i); return (r.map (·.1), .outer)) := items_wrong (.obj 1) .outer (tell [okV three]) w0 (by decide +kernel)
/-- It ends behind the first piece. -/
theorem items_wrong2 : ¬ItemsLaw (fun n i g => match g with | .inner (.left []) => return (none, .over) | g => itemsNext n i g) := items_wrong (.obj 1) (.inner (.left [])) (tell [okV three]) w0 (by decide +kernel)
/-- An error of a piece ends it. -/
theorem items_wrong3 : ¬ItemsLaw (fun n i g => tryX (itemsNext n i g) ["ValueError"] fun _ => return (none, .over)) := items_wrong (.obj 1) .outer (tell [errG "ValueError"]) w0 (by decide +kernel)
/-- An empty piece ends it. -/
theorem items_wrong4 : ¬ItemsLaw (fun n i g => match g with | .outer => (do let r ← takeS (.from i); (match r.map (·.1) with | some v => (if v = V.list [] then return (none, .over) else do let q ← openS v; itemsNext n i (.inner q)) | none => return (none, .over))) | g => itemsNext n i g) := items_wrong (.obj 1) .outer (tell [okV (V.list []), okV three]) w0 (by decide +kernel)
/-! ### imap and imap_unordered -/
def ImapMLaw (p : V → V → O → M V) : Prop := ∀ (a : V) (b : V) (c : O) w s, Usual w s → ImapMAt a b c w s (p a b c w s)
theorem imapMLaw : ImapMLaw imapM := fun _ _ _ _ _ _ => imapM_iff.2 rfl
theorem imapM_wrong {p : V → V → O → M V} (a : V) (b : V) (c : O) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (imapM a b c w s)) (u : Usual w s := by usual) : ¬ImapMLaw p := fun L => law_wrong (fun _ _ _ => imapM_iff) nsw w s dif (L a b c w s u)
/-- Pieces of 2 when no size is given -/
theorem imapM_wrong1 : ¬ImapMLaw (fun a b c => imapM a b (some (c.getD (.int 2)))) := imapM_wrong (.obj 1) (.obj 2) none (tell [okN, ob 3, okI 5, ob 4, ob 5, okN]) (w0) (by decide +kernel)
/-- The size is lost. -/
theorem imapM_wrong2 : ¬ImapMLaw (fun a b _ => imapM a b none) := imapM_wrong (.obj 1) (.obj 2) (some (.int 3)) (tell [okN, ob 3, ob 4, okI 5, ob 5, ob 6, okN, ob 7]) (w0) (by decide +kernel)
/-- The other order of the results -/
theorem imapM_wrong3 : ¬ImapMLaw (imapU) := imapM_wrong (.obj 1) (.obj 2) none (tell [okN, ob 3, okI 5, ob 4, ob 5, okN]) (w0) (by decide +kernel)
/-- A size below 1 is passed over. -/
theorem imapM_wrong4 : ¬ImapMLaw (fun a b c => calm "ValueError" .none (imapM a b c)) := imapM_wrong (.obj 1) (.obj 2) (some (.int 0)) (tell [okN]) (w0) (by decide +kernel)
/-- The pieces are not taken apart. -/
theorem imapM_wrong5 : ¬ImapMLaw (fun a b c => thenGive (fun r => (r.members.getD []).getD 1 r) (imapM a b c)) := imapM_wrong (.obj 1) (.obj 2) (some (.int 3)) (tell [okN, ob 3, ob 4, okI 5, ob 5, ob 6, okN, ob 7]) (w0) (by decide +kernel)
/-- The number of the tasks is not told. -/
theorem imapM_wrong6 : ¬ImapMLaw (fun a b c => withArgs "put" (fun l => l.take 1 ++ [tup [(mem (l.getD 1 .none)).headD .none, .none]]) (imapM a b c)) := imapM_wrong (.obj 1) (.obj 2) none (tell [okN, ob 3, okI 5, ob 4, ob 5, okN]) (w0) (by decide +kernel)
def ImapULaw (p : V → V → O → M V) : Prop := ∀ (a : V) (b : V) (c : O) w s, Usual w s → ImapUAt a b c w s (p a b c w s)
theorem imapULaw : ImapULaw imapU := fun _ _ _ _ _ _ => imapU_iff.2 rfl
theorem imapU_wrong {p : V → V → O → M V} (a : V) (b : V) (c : O) (w : World) (s : S) (dif : look nsw (p a b c w s) ≠ look nsw (imapU a b c w s)) (u : Usual w s := by usual) : ¬ImapULaw p := fun L => law_wrong (fun _ _ _ => imapU_iff) nsw w s dif (L a b c w s u)
/-- Pieces of 2 when no size is given -/
theorem imapU_wrong1 : ¬ImapULaw (fun a b c => imapU a b (some (c.getD (.int 2)))) := imapU_wrong (.obj 1) (.obj 2) none (tell [okN, ob 3, okI 5, ob 4, ob 5, okN]) (w0) (by decide +kernel)
/-- The size is lost. -/
theorem imapU_wrong2 : ¬ImapULaw (fun a b _ => imapU a b none) := imapU_wrong (.obj 1) (.obj 2) (some (.int 3)) (tell [okN, ob 3, ob 4, okI 5, ob 5, ob 6, okN, ob 7]) (w0) (by decide +kernel)
/-- The other order of the results -/
theorem imapU_wrong3 : ¬ImapULaw (imapM) := imapU_wrong (.obj 1) (.obj 2) none (tell [okN, ob 3, okI 5, ob 4, ob 5, okN]) (w0) (by decide +kernel)
/-- A size below 1 is passed over. -/
theorem imapU_wrong4 : ¬ImapULaw (fun a b c => calm "ValueError" .none (imapU a b c)) := imapU_wrong (.obj 1) (.obj 2) (some (.int 0)) (tell [okN]) (w0) (by decide +kernel)
/-- The pieces are not taken apart. -/
theorem imapU_wrong5 : ¬ImapULaw (fun a b c => thenGive (fun r => (r.members.getD []).getD 1 r) (imapU a b c)) := imapU_wrong (.obj 1) (.obj 2) (some (.int 3)) (tell [okN, ob 3, ob 4, okI 5, ob 5, ob 6, okN, ob 7]) (w0) (by decide +kernel)
/-- The number of the tasks is not told. -/
theorem imapU_wrong6 : ¬ImapULaw (fun a b c => withArgs "put" (fun l => l.take 1 ++ [tup [(mem (l.getD 1 .none)).headD .none, .none]]) (imapU a b c)) := imapU_wrong (.obj 1) (.obj 2) none (tell [okN, ob 3, okI 5, ob 4, ob 5, okN]) (w0) (by decide +kernel)
/-- Lib/multiprocessing/pool.py:385-451, 634-640 -/
def LazyHere : Prop := GuardLaw guardNext ∧ TasksLaw tasksNext ∧ ImapMLaw imapM ∧ ImapULaw imapU ∧ ItemsLaw itemsNext
theorem lazyHere : LazyHere := ⟨guardLaw, tasksLaw, imapMLaw, imapULaw, itemsLaw⟩

end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
