import PyLean.TextLibs.Mp.Pool

/-! Lib/multiprocessing/pool.py: the calls that give tasks to a Pool, and the generators of the tasks -/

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
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (neV NeV neV_iff)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn (toIndex ToIndex toIndex_iff zeroDiv)

/-! ### apply, map, starmap, starmap_async, map_async, apply_async (:355-383, :453-469) -/
/-- The get() of what apply_async gives -/
def poolApply (f : V) (args0 : O) (kwds0 : O) : M (V) := do
  let args := dflt args0 (tup [])
  let kwds := dflt kwds0 (dictV [])
  let r ← call "self.apply_async" [f, args, kwds]
  method "get" r []
def PoolApplyAt (f : V) (args0 : O) (kwds0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ args : V, Arg args0 (tup []) args → ∀ kwds : V, Arg kwds0 (dictV []) kwds → On (w.ask "self.apply_async" [f, args, kwds] s) y fun r s =>
  Method "get" r [] [] w s y
theorem poolApply_iff {f : V} {args0 : O} {kwds0 : O} {w s y} : PoolApplyAt f args0 kwds0 w s y ↔ y = poolApply f args0 kwds0 w s := by
  unfold PoolApplyAt poolApply; simp only [arg_all]; mq

/-- The get() of what _map_async gives for mapstar -/
def poolMap (f : V) (it : V) (chunk0 : O) : M (V) := do
  let chunk := dflt chunk0 V.none
  let r ← call "self._map_async" [f, it, cls "mapstar", chunk]
  method "get" r []
def PoolMapAt (f : V) (it : V) (chunk0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ chunk : V, Arg chunk0 V.none chunk → On (w.ask "self._map_async" [f, it, cls "mapstar", chunk] s) y fun r s =>
  Method "get" r [] [] w s y
theorem poolMap_iff {f : V} {it : V} {chunk0 : O} {w s y} : PoolMapAt f it chunk0 w s y ↔ y = poolMap f it chunk0 w s := by
  unfold PoolMapAt poolMap; simp only [arg_all]; mq

/-- The get() of what _map_async gives for starmapstar -/
def poolStarmap (f : V) (it : V) (chunk0 : O) : M (V) := do
  let chunk := dflt chunk0 V.none
  let r ← call "self._map_async" [f, it, cls "starmapstar", chunk]
  method "get" r []
def PoolStarmapAt (f : V) (it : V) (chunk0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ chunk : V, Arg chunk0 V.none chunk → On (w.ask "self._map_async" [f, it, cls "starmapstar", chunk] s) y fun r s =>
  Method "get" r [] [] w s y
theorem poolStarmap_iff {f : V} {it : V} {chunk0 : O} {w s y} : PoolStarmapAt f it chunk0 w s y ↔ y = poolStarmap f it chunk0 w s := by
  unfold PoolStarmapAt poolStarmap; simp only [arg_all]; mq

/-- What _map_async gives for starmapstar -/
def starmapAsync (f : V) (it : V) (chunk0 : O) (cb0 : O) (eb0 : O) : M (V) := do
  let chunk := dflt chunk0 V.none
  let cb := dflt cb0 V.none
  let eb := dflt eb0 V.none
  call "self._map_async" [f, it, cls "starmapstar", chunk, cb, eb]
def StarmapAsyncAt (f : V) (it : V) (chunk0 : O) (cb0 : O) (eb0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ chunk : V, Arg chunk0 V.none chunk → ∀ cb : V, Arg cb0 V.none cb → ∀ eb : V, Arg eb0 V.none eb → y = w.ask "self._map_async" [f, it, cls "starmapstar", chunk, cb, eb] s
theorem starmapAsync_iff {f : V} {it : V} {chunk0 : O} {cb0 : O} {eb0 : O} {w s y} : StarmapAsyncAt f it chunk0 cb0 eb0 w s y ↔ y = starmapAsync f it chunk0 cb0 eb0 w s := by
  unfold StarmapAsyncAt starmapAsync; simp only [arg_all]; mq

/-- What _map_async gives for mapstar -/
def mapAsync (f : V) (it : V) (chunk0 : O) (cb0 : O) (eb0 : O) : M (V) := do
  let chunk := dflt chunk0 V.none
  let cb := dflt cb0 V.none
  let eb := dflt eb0 V.none
  call "self._map_async" [f, it, cls "mapstar", chunk, cb, eb]
def MapAsyncAt (f : V) (it : V) (chunk0 : O) (cb0 : O) (eb0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ chunk : V, Arg chunk0 V.none chunk → ∀ cb : V, Arg cb0 V.none cb → ∀ eb : V, Arg eb0 V.none eb → y = w.ask "self._map_async" [f, it, cls "mapstar", chunk, cb, eb] s
theorem mapAsync_iff {f : V} {it : V} {chunk0 : O} {cb0 : O} {eb0 : O} {w s y} : MapAsyncAt f it chunk0 cb0 eb0 w s y ↔ y = mapAsync f it chunk0 cb0 eb0 w s := by
  unfold MapAsyncAt mapAsync; simp only [arg_all]; mq

/-- One task with the number 0 in a new list, and None for set_length; the answer is the new ApplyResult. -/
def applyAsync (f : V) (args0 : O) (kwds0 : O) (cb0 : O) (eb0 : O) : M (V) := do
  let args := dflt args0 (tup [])
  let kwds := dflt kwds0 (dictV [])
  let cb := dflt cb0 V.none
  let eb := dflt eb0 V.none
  let _ ← call "self._check_running" []
  let r ← call "ApplyResult" [cls "self", cb, eb]
  let q ← ownA "self._taskqueue" "Pool"
  let _ ← (attrFirst q "put" (do let j ← method "._job" r []; method "put" q [tup [V.list [tup [j, .int 0, f, args, kwds]], .none]]))
  return r
def ApplyAsyncAt (f : V) (args0 : O) (kwds0 : O) (cb0 : O) (eb0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ args : V, Arg args0 (tup []) args → ∀ kwds : V, Arg kwds0 (dictV []) kwds → ∀ cb : V, Arg cb0 V.none cb → ∀ eb : V, Arg eb0 V.none eb → On (w.ask "self._check_running" [] s) y fun _ s =>
  On (w.ask "ApplyResult" [cls "self", cb, eb] s) y fun r s =>
  Own s "self._taskqueue" "Pool" y fun q =>
  Got (fun z0 => AttrFirst q "put" s z0 (Got (Method "._job" r [] [] w s) z0 fun j s =>
  Method "put" q [tup [V.list [tup [j, .int 0, f, args, kwds]], .none]] [] w s z0)) y fun _ s =>
  y = (.ok r, s)
theorem applyAsync_iff {f : V} {args0 : O} {kwds0 : O} {cb0 : O} {eb0 : O} {w s y} : ApplyAsyncAt f args0 kwds0 cb0 eb0 w s y ↔ y = applyAsync f args0 kwds0 cb0 eb0 w s := by
  unfold ApplyAsyncAt applyAsync; simp only [arg_all]; mq

/-! ### _map_async (:471-498) -/
/-- `hasattr(v, '__len__')` -/
def hasLen (v : V) : M V := if (seqOf v).isSome = true then return .bool true else hasN v "__len__"
def HasLen (v : V) (w : World) (s : S) (y : R V) : Prop := ((seqOf v).isSome = true → y = (.ok (.bool true), s)) ∧ (¬(seqOf v).isSome = true → HasN v "__len__" w s y)
theorem hasLen_iff {v w s y} : HasLen v w s y ↔ y = hasLen v w s := by unfold hasLen; rw [ite_run]; exact if_iff Iff.rfl hasN_iff
/-- `chunksize, extra = divmod(a, k * 4)`, and one more for an extra -/
def fourths (a k : V) : M V := onSome (numOf k) (fun k => if k = 0 then raise zeroDiv else pieces a (.int (k * 4))) (raise badShape)
def Fourths (a k : V) (w : World) (s : S) (y : R V) : Prop := OnSome (numOf k) (fun k => (k = 0 → y = (.error zeroDiv, s)) ∧ (¬k = 0 → Pieces a (.int (k * 4)) w s y)) (y = (.error badShape, s))
theorem fourths_iff {a k w s y} : Fourths a k w s y ↔ y = fourths a k w s := onSome_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl pieces_iff) Iff.rfl
/-- `list(v)`: a new list -/
def listOfAll (n : Nat) (v : V) : M V := do let l ← gather (noIter v) n v; return V.list l
def ListOfAll (n : Nat) (v : V) (w : World) (s : S) (y : R V) : Prop := Got (Gathered (noIter v) n v w s) y fun l s => y = (.ok (V.list l), s)
theorem listOfAll_iff {n v w s y} : ListOfAll n v w s y ↔ y = listOfAll n v w s := by unfold listOfAll; rw [bind_run]; exact got_iff (fun _ => gathered_iff) fun _ _ => Iff.rfl
/-- `self._taskqueue.put((self._guarded_task_generation(result._job, f, it), last))` -/
def giveTasks (r : V) (f : V) (it : V) (last : Bool) : M (V) := do
  let q ← ownA "self._taskqueue" "Pool"
  attrFirst q "put" (do let j ← method "._job" r []; let g ← call "self._guarded_task_generation" [j, f, it]; let l ← (if last = true then (method "._set_length" r []) else (return V.none)); method "put" q [tup [g, l]])
def GiveTasksAt (r : V) (f : V) (it : V) (last : Bool) (w : World) (s : S) (y : R (V)) : Prop := Own s "self._taskqueue" "Pool" y fun q =>
  AttrFirst q "put" s y (Got (Method "._job" r [] [] w s) y fun j s =>
  On (w.ask "self._guarded_task_generation" [j, f, it] s) y fun g s =>
  Got (fun z0 => (last = true → Method "._set_length" r [] [] w s z0) ∧ (¬(last = true) → z0 = (.ok V.none, s))) y fun l s =>
  Method "put" q [tup [g, l]] [] w s y)
theorem giveTasks_iff {r : V} {f : V} {it : V} {last : Bool} {w s y} : GiveTasksAt r f it last w s y ↔ y = giveTasks r f it last w s := by
  unfold GiveTasksAt giveTasks; mq

/-- The iterable becomes a list when it has no len; without a chunksize there are four pieces for each process, and for no task the chunksize is 0. len is asked anew each time. -/
def mapAsyncAll (n : Nat) (f : V) (it : V) (mapper : V) (chunk0 : O) (cb0 : O) (eb0 : O) : M (V) := do
  let chunk := dflt chunk0 V.none
  let cb := dflt cb0 V.none
  let eb := dflt eb0 V.none
  let _ ← call "self._check_running" []
  let b ← hasLen it
  let it ← (ifV b (return it) (listOfAll n it))
  let c ← (if chunk = .none then (do let a ← lenM it; let l ← ownA "self._pool" "Pool"; let k ← sizeOf' l; fourths a k) else (return chunk))
  let a ← lenM it
  let b ← eqV a (.int 0)
  let c ← (ifV b (return (.int 0)) (return c))
  let g ← call "Pool._get_tasks" [f, it, c]
  let a ← lenM it
  let r ← call "MapResult" [cls "self", c, a, cb] [(cs "error_callback", eb)]
  let _ ← giveTasks r mapper g false
  return r
def MapAsyncAllAt (n : Nat) (f : V) (it : V) (mapper : V) (chunk0 : O) (cb0 : O) (eb0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ chunk : V, Arg chunk0 V.none chunk → ∀ cb : V, Arg cb0 V.none cb → ∀ eb : V, Arg eb0 V.none eb → On (w.ask "self._check_running" [] s) y fun _ s =>
  Got (HasLen it w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => z0 = (.ok it, s)) fun s => ListOfAll n it w s z0) y fun it s =>
  Got (fun z0 => (chunk = .none → Got (LenAt it w s) z0 fun a s =>
  Own s "self._pool" "Pool" z0 fun l =>
  Got (SizeOf' l w s) z0 fun k s =>
  Fourths a k w s z0) ∧ (¬(chunk = .none) → z0 = (.ok chunk, s))) y fun c s =>
  Got (LenAt it w s) y fun a s =>
  Got (Wb.EqV a (.int 0) w s) y fun b s =>
  Got (fun z0 => IfV b w s z0 (fun s => z0 = (.ok (.int 0), s)) fun s => z0 = (.ok c, s)) y fun c s =>
  On (w.ask "Pool._get_tasks" [f, it, c] s) y fun g s =>
  Got (LenAt it w s) y fun a s =>
  On (w.ask "MapResult" [cls "self", c, a, cb] s [(cs "error_callback", eb)]) y fun r s =>
  Got (GiveTasksAt r mapper g false w s) y fun _ s =>
  y = (.ok r, s)
theorem mapAsyncAll_iff {n : Nat} {f : V} {it : V} {mapper : V} {chunk0 : O} {cb0 : O} {eb0 : O} {w s y} : MapAsyncAllAt n f it mapper chunk0 cb0 eb0 w s y ↔ y = mapAsyncAll n f it mapper chunk0 cb0 eb0 w s := by
  unfold MapAsyncAllAt mapAsyncAll; simp only [arg_all]; mq

theorem mapAsyncAll_settled (f it m : V) (a b c : O) : Settled fun n => mapAsyncAll n f it m a b c := settled fun n => by
  unfold mapAsyncAll listOfAll
  more
/-! ### _guarded_task_generation (:385-394): what each next() of the generator gives -/
/-- Where the generator stands: before its first step, behind i tasks of the source q, or at its end -/
inductive Guard | start | behind (q : Src) (i : Nat) | over
/-- The task that raises e where it is run -/
def failTask (job : V) (i : Nat) (e : X) : V := tup [job, .int i, cls "_helper_reraises_exception", tup [excV e], dictV []]
def guardFrom (job f : V) (q : Src) (i : Nat) : M (Option V × Guard) := tryK (takeS q) ["Exception"] (fun e => return (some (failTask job i e), .over)) fun r =>
  onSome r (fun p => return (some (tup [job, .int i, f, tup [p.1], dictV []]), .behind p.2 (i + 1))) (return (none, .over))
def GuardFrom (job f : V) (q : Src) (i : Nat) (w : World) (s : S) (y : R (Option V × Guard)) : Prop := Tried (fun z => TakeS w s z q) ["Exception"] y (fun e s => y = (.ok (some (failTask job i e), .over), s)) fun r s =>
  OnSome r (fun p => y = (.ok (some (tup [job, .int i, f, tup [p.1], dictV []]), .behind p.2 (i + 1)), s)) (y = (.ok (none, .over), s))
theorem guardFrom_iff {job f q i w s y} : GuardFrom job f q i w s y ↔ y = guardFrom job f q i w s := by
  unfold guardFrom; rw [tryK_run]; exact tried_iff (fun _ => takeS_iff) (fun _ _ => Iff.rfl) fun _ _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl
/-- One task for each member of the iterable; an Exception of it is one more task, that raises it, and the last one. None is the end. -/
def guardNext (job f it : V) : Guard → M (Option V × Guard)
  | .start => tryK (openS it) ["Exception"] (fun e => return (some (failTask job 0 e), .over)) fun q => guardFrom job f q 0
  | .behind q i => guardFrom job f q i
  | .over => return (none, .over)
def GuardNext (job f it : V) (w : World) (s : S) (y : R (Option V × Guard)) : Guard → Prop
  | .start => Tried (fun z => OpenS it w s z) ["Exception"] y (fun e s => y = (.ok (some (failTask job 0 e), .over), s)) fun q s => GuardFrom job f q 0 w s y
  | .behind q i => GuardFrom job f q i w s y
  | .over => y = (.ok (none, .over), s)
theorem guardNext_iff {job f it w s y} : ∀ {g}, GuardNext job f it w s y g ↔ y = guardNext job f it g w s
  | .start => by unfold GuardNext guardNext; dsimp only; rw [tryK_run]; exact tried_iff (fun _ => openS_iff) (fun _ _ => Iff.rfl) fun _ _ => guardFrom_iff
  | .behind _ _ => guardFrom_iff
  | .over => Iff.rfl

/-! ### _get_tasks (:634-640) -/
inductive Tasks | start | behind (q : Src) | over
def stopX : X := builtinX "ValueError" [] (cs "Stop argument for islice() must be None or an integer: 0 <= x <= sys.maxsize.")
/-- The text for a size from -2**63 to -2: islice makes a second check (itertoolsmodule.c:1658-1663) behind the one of :1618-1627, which finds -1 and what is no index. -/
def indicesX : X := builtinX "ValueError" [] (cs "Indices for islice() must be None or an integer: 0 <= x <= sys.maxsize.")
/-- The size of a piece, as islice takes it: None for no end; any exception of the __index__ of an object is lost (Modules/itertoolsmodule.c, islice_new). -/
def pieceSize (v : V) : M (Option Nat) := if v = .none then return none else do
  let i ← onSome (numOf v) (fun i => return .int i) (if known v = true then raise stopX else tryX (call "index" [v]) ["BaseException"] fun _ => raise stopX)
  onSome (numOf i) (fun i => if 0 ≤ i ∧ i < 2 ^ 63 then return some i.toNat else if -2 ^ 63 ≤ i ∧ i < -1 then raise indicesX else raise stopX) (raise badShape)
def PieceSize (v : V) (w : World) (s : S) (y : R (Option Nat)) : Prop := (v = .none → y = (.ok none, s)) ∧ (¬v = .none →
  Got (fun z : R V => OnSome (numOf v) (fun i => z = (.ok (.int i), s)) ((known v = true → z = (.error stopX, s)) ∧ (¬known v = true → Tried (fun x : R V => x = w.ask "index" [v] s) ["BaseException"] z (fun _ s => z = (.error stopX, s)) fun i s => z = (.ok i, s)))) y fun i s =>
  OnSome (numOf i) (fun i => (0 ≤ i ∧ i < 2 ^ 63 → y = (.ok (some i.toNat), s)) ∧ (¬(0 ≤ i ∧ i < 2 ^ 63) → (-2 ^ 63 ≤ i ∧ i < -1 → y = (.error indicesX, s)) ∧ (¬(-2 ^ 63 ≤ i ∧ i < -1) → y = (.error stopX, s)))) (y = (.error badShape, s)))
theorem pieceSize_iff {v w s y} : PieceSize v w s y ↔ y = pieceSize v w s := by
  unfold pieceSize; rw [ite_run]
  refine if_iff Iff.rfl ?_
  rw [bind_run]
  exact got_iff (fun _ => onSome_iff (fun _ => Iff.rfl) (by rw [ite_run]; exact if_iff Iff.rfl (by rw [try_run]; exact tried_iff (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl))) fun _ _ => onSome_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)) Iff.rfl
/-- `iter(it)` of islice for an iterator: that of an object is asked anew for each piece. -/
def again : Src → M Src | .left l => return .left l | .from it => do let v ← call "iter" [it]; return .from v
def Again (w : World) (s : S) (y : R Src) : Src → Prop | .left l => y = (.ok (.left l), s) | .from it => On (w.ask "iter" [it] s) y fun v s => y = (.ok (.from v), s)
theorem again_iff {w s y} : ∀ {q}, Again w s y q ↔ y = again q w s
  | .left _ => Iff.rfl
  | .from _ => by unfold Again again; dsimp only; rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- At most m members, or all for none; behind the last one that is wanted the source is not asked. -/
def cutOff (m : Option Nat) : Nat → Src → List V → M (List V × Src)
  | 0, _, _ => raise fuelX
  | n + 1, q, a => if m = some a.length then return (a, q) else do let r ← takeS q; onSome r (fun p => cutOff m n p.2 (a ++ [p.1])) (return (a, q))
def CutOff (m : Option Nat) (w : World) (y : R (List V × Src)) : Nat → Src → List V → S → Prop
  | 0, _, _, s => y = (.error fuelX, s)
  | n + 1, q, a, s => (m = some a.length → y = (.ok (a, q), s)) ∧ (¬m = some a.length → Got (fun z => TakeS w s z q) y fun r s => OnSome r (fun p => CutOff m w y n p.2 (a ++ [p.1]) s) (y = (.ok (a, q), s)))
theorem cutOff_iff {m w y} : ∀ n q a s, CutOff m w y n q a s ↔ y = cutOff m n q a w s
  | 0, _, _, _ => Iff.rfl
  | n + 1, q, a, s => by unfold CutOff cutOff; rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact got_iff (fun _ => takeS_iff) fun _ _ => onSome_iff (fun _ => cutOff_iff n _ _ _) Iff.rfl)
theorem cutOff_le {m} : ∀ n q a, Le (cutOff m n q a) (cutOff m (n + 1) q a)
  | 0, _, _ => le_none _
  | n + 1, _, _ => le_ite (le_refl _) (le_bind (le_refl _) fun _ => le_onSome (fun _ => cutOff_le n _ _) (le_refl _))
/-- What the generator keeps: the members that are left, or its own iterator -/
def Src.rest (old new : Src) : Src := match old with | .left _ => new | .from it => .from it
/-- One piece: the size is looked at first, then the source is asked. -/
def pieceFrom (n : Nat) (f size : V) (q : Src) : M (Option V × Tasks) := do
  let m ← pieceSize size
  let i ← again q
  let r ← cutOff m n i []
  if r.1 = [] then return (none, .over) else return (some (tup [f, tup r.1]), .behind (q.rest r.2))
def PieceFrom (n : Nat) (f size : V) (q : Src) (w : World) (s : S) (y : R (Option V × Tasks)) : Prop := Got (PieceSize size w s) y fun m s => Got (fun z => Again w s z q) y fun i s => Got (fun z => CutOff m w z n i [] s) y fun r s =>
  (r.1 = [] → y = (.ok (none, .over), s)) ∧ (¬r.1 = [] → y = (.ok (some (tup [f, tup r.1]), .behind (q.rest r.2)), s))
theorem pieceFrom_iff {n f size q w s y} : PieceFrom n f size q w s y ↔ y = pieceFrom n f size q w s := by
  unfold pieceFrom; simp only [bind_run]
  exact got_iff (fun _ => pieceSize_iff) fun _ _ => got_iff (fun _ => again_iff) fun _ _ => got_iff (fun _ => cutOff_iff _ _ _ _) fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- A StopIteration that leaves the body of a generator -/
def genX : X := builtinX "RuntimeError" [] (cs "generator raised StopIteration")
/-- `(func, x)` with the next size members of it in a tuple, until there is none -/
def tasksNext (n : Nat) (f it size : V) (g : Tasks) : M (Option V × Tasks) := tryX (match g with
  | .start => do let q ← openS it; pieceFrom n f size q
  | .behind q => pieceFrom n f size q
  | .over => return (none, .over)) ["StopIteration"] fun _ => raise genX
def TasksNext (n : Nat) (f it size : V) (g : Tasks) (w : World) (s : S) (y : R (Option V × Tasks)) : Prop := Tried (fun z => match g with
  | .start => Got (OpenS it w s) z fun q s => PieceFrom n f size q w s z
  | .behind q => PieceFrom n f size q w s z
  | .over => z = (.ok (none, .over), s)) ["StopIteration"] y (fun _ s => y = (.error genX, s)) fun v s => y = (.ok v, s)
theorem tasksNext_iff {n f it size g w s y} : TasksNext n f it size g w s y ↔ y = tasksNext n f it size g w s := by
  unfold tasksNext; rw [try_run]
  refine tried_iff (fun _ => ?_) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
  cases g with
  | start => dsimp only; rw [bind_run]; exact got_iff (fun _ => openS_iff) fun _ _ => pieceFrom_iff
  | behind q => exact pieceFrom_iff
  | over => exact Iff.rfl
theorem tasksNext_settled (f it size : V) (g : Tasks) : Settled fun n => tasksNext n f it size g := settled fun n => by
  have h : ∀ q, Le (pieceFrom n f size q) (pieceFrom (n + 1) f size q) := fun q => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (cutOff_le _ _ _) fun _ => le_refl _
  refine le_try (by decide) ?_ fun _ => le_refl _
  cases g with
  | start => exact le_bind (le_refl _) fun _ => h _
  | behind q => exact h q
  | over => exact le_refl _

/-! ### imap (:396-423), imap_unordered (:425-451) -/
/-- The text of a chunksize below 1: `format(v, "n")` for plain = true, and repr(v) for false -/
def sizeText (plain : Bool) (v : V) : M T := onSome (Dt.Ut.fltOf v) (fun x => onSome (if plain = true then (Binary64.PyOS_double_to_string x 103 6 {}).map (fun r => Binary64.render r.1) else Binary64.float_repr x) (fun t => return t) (raise badShape))
  (if plain = true then onSome (numOf v) (fun i => strN (.int i)) (do let t ← call "format" [v, st "n"]; text t) else reprV v)
def SizeText (plain : Bool) (v : V) (w : World) (s : S) (y : R T) : Prop := OnSome (Dt.Ut.fltOf v) (fun x => OnSome (if plain = true then (Binary64.PyOS_double_to_string x 103 6 {}).map (fun r => Binary64.render r.1) else Binary64.float_repr x) (fun t => y = (.ok t, s)) (y = (.error badShape, s)))
  ((plain = true → OnSome (numOf v) (fun i => StrN (.int i) w s y fun t s => y = (.ok t, s)) (On (w.ask "format" [v, st "n"] s) y fun t s => IsText t s y fun t => y = (.ok t, s))) ∧ (¬plain = true → ReprV w y v s fun t s => y = (.ok t, s)))
theorem endT {m : R T} : (Then m fun t s => ((.ok t, s) : R T)) = m := by rcases m with ⟨_ | _, _⟩ <;> rfl
theorem sizeText_iff {p v w s y} : SizeText p v w s y ↔ y = sizeText p v w s := onSome_iff (fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl) (by
  rw [ite_run]
  refine if_iff (onSome_iff (fun i => ?_) (by rw [bind_run]; exact on_iff fun t s => (isText_iff (w := w) (k := fun t s => (.ok t, s)) fun _ => Iff.rfl).trans (by rw [endT]))) ?_
  · exact (strN_iff (k := fun t s => (.ok t, s)) fun _ _ => Iff.rfl).trans (by rw [endT])
  · exact (reprV_iff _ _ _ (fun t s => (.ok t, s)) fun _ _ => Iff.rfl).trans (by rw [endT]))
/-- A new IMapIterator for a chunksize of 1, and else a generator over the members of the pieces that it gives -/
def imapM (f : V) (it : V) (chunk0 : O) : M (V) := do
  let chunk := dflt chunk0 (.int 1)
  let _ ← call "self._check_running" []
  let b ← eqV chunk (.int 1)
  ifV b (do let r ← call "IMapIterator" [cls "self"]; let _ ← giveTasks r f it true; return r) (do let b ← cmpM .lt chunk (.int 1); ifV b (do let t ← sizeText true chunk; raise (builtinX "ValueError" [] (cs "Chunksize must be 1+, not " ++ t))) (do let g ← call "Pool._get_tasks" [f, it, chunk]; let r ← call "IMapIterator" [cls "self"]; let _ ← giveTasks r (cls "mapstar") g true; let i ← call "iter" [r]; return (madeV "generator" [i])))
def ImapMAt (f : V) (it : V) (chunk0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ chunk : V, Arg chunk0 (.int 1) chunk → On (w.ask "self._check_running" [] s) y fun _ s =>
  Got (Wb.EqV chunk (.int 1) w s) y fun b s =>
  IfV b w s y (fun s => On (w.ask "IMapIterator" [cls "self"] s) y fun r s =>
  Got (GiveTasksAt r f it true w s) y fun _ s =>
  y = (.ok r, s)) fun s => Got (CmpAt .lt chunk (.int 1) w s) y fun b s =>
  IfV b w s y (fun s => Got (SizeText true chunk w s) y fun t s =>
  y = (.error (builtinX "ValueError" [] (cs "Chunksize must be 1+, not " ++ t)), s)) fun s => On (w.ask "Pool._get_tasks" [f, it, chunk] s) y fun g s =>
  On (w.ask "IMapIterator" [cls "self"] s) y fun r s =>
  Got (GiveTasksAt r (cls "mapstar") g true w s) y fun _ s =>
  On (w.ask "iter" [r] s) y fun i s =>
  y = (.ok (madeV "generator" [i]), s)
theorem imapM_iff {f : V} {it : V} {chunk0 : O} {w s y} : ImapMAt f it chunk0 w s y ↔ y = imapM f it chunk0 w s := by
  unfold ImapMAt imapM; simp only [arg_all]; mq

/-- The same with an IMapUnorderedIterator -/
def imapU (f : V) (it : V) (chunk0 : O) : M (V) := do
  let chunk := dflt chunk0 (.int 1)
  let _ ← call "self._check_running" []
  let b ← eqV chunk (.int 1)
  ifV b (do let r ← call "IMapUnorderedIterator" [cls "self"]; let _ ← giveTasks r f it true; return r) (do let b ← cmpM .lt chunk (.int 1); ifV b (do let t ← sizeText false chunk; raise (builtinX "ValueError" [] (cs "Chunksize must be 1+, not " ++ t))) (do let g ← call "Pool._get_tasks" [f, it, chunk]; let r ← call "IMapUnorderedIterator" [cls "self"]; let _ ← giveTasks r (cls "mapstar") g true; let i ← call "iter" [r]; return (madeV "generator" [i])))
def ImapUAt (f : V) (it : V) (chunk0 : O) (w : World) (s : S) (y : R (V)) : Prop := ∀ chunk : V, Arg chunk0 (.int 1) chunk → On (w.ask "self._check_running" [] s) y fun _ s =>
  Got (Wb.EqV chunk (.int 1) w s) y fun b s =>
  IfV b w s y (fun s => On (w.ask "IMapUnorderedIterator" [cls "self"] s) y fun r s =>
  Got (GiveTasksAt r f it true w s) y fun _ s =>
  y = (.ok r, s)) fun s => Got (CmpAt .lt chunk (.int 1) w s) y fun b s =>
  IfV b w s y (fun s => Got (SizeText false chunk w s) y fun t s =>
  y = (.error (builtinX "ValueError" [] (cs "Chunksize must be 1+, not " ++ t)), s)) fun s => On (w.ask "Pool._get_tasks" [f, it, chunk] s) y fun g s =>
  On (w.ask "IMapUnorderedIterator" [cls "self"] s) y fun r s =>
  Got (GiveTasksAt r (cls "mapstar") g true w s) y fun _ s =>
  On (w.ask "iter" [r] s) y fun i s =>
  y = (.ok (madeV "generator" [i]), s)
theorem imapU_iff {f : V} {it : V} {chunk0 : O} {w s y} : ImapUAt f it chunk0 w s y ↔ y = imapU f it chunk0 w s := by
  unfold ImapUAt imapU; simp only [arg_all]; mq

/-- Where the generator `(item for chunk in result for item in chunk)` stands -/
inductive Items | outer | inner (q : Src) | over
/-- One step of it: a member, the end, or the next piece -/
def itemStep (it : V) : Items → M (Items ⊕ (Option V × Items))
  | .outer => do let r ← takeS (.from it); onSome r (fun p => do let q ← openS p.1; return Sum.inl (.inner q)) (return Sum.inr (none, .over))
  | .inner q => do let r ← takeS q; onSome r (fun p => return Sum.inr (some p.1, .inner p.2)) (return Sum.inl .outer)
  | .over => return Sum.inr (none, .over)
def ItemStep (it : V) (w : World) (s : S) (y : R (Items ⊕ (Option V × Items))) : Items → Prop
  | .outer => Got (fun z => TakeS w s z (.from it)) y fun r s => OnSome r (fun p => Got (OpenS p.1 w s) y fun q s => y = (.ok (Sum.inl (.inner q)), s)) (y = (.ok (Sum.inr (none, .over)), s))
  | .inner q => Got (fun z => TakeS w s z q) y fun r s => OnSome r (fun p => y = (.ok (Sum.inr (some p.1, .inner p.2)), s)) (y = (.ok (Sum.inl .outer), s))
  | .over => y = (.ok (Sum.inr (none, .over)), s)
theorem itemStep_iff {it w s y} : ∀ {g}, ItemStep it w s y g ↔ y = itemStep it g w s
  | .outer => by unfold ItemStep itemStep; dsimp only; rw [bind_run]; exact got_iff (fun _ => takeS_iff) fun _ _ => onSome_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => openS_iff) fun _ _ => Iff.rfl) Iff.rfl
  | .inner _ => by unfold ItemStep itemStep; dsimp only; rw [bind_run]; exact got_iff (fun _ => takeS_iff) fun _ _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl
  | .over => Iff.rfl
/-- What next() of it gives: the members of each piece in turn -/
def itemsNext (n : Nat) (it : V) (g : Items) : M (Option V × Items) := tryX (loopW (itemStep it) n g) ["StopIteration"] fun _ => raise genX
def ItemsNext (n : Nat) (it : V) (g : Items) (w : World) (s : S) (y : R (Option V × Items)) : Prop := Tried (fun z => LoopW (fun g s x => ItemStep it w s x g) z n g s) ["StopIteration"] y (fun _ s => y = (.error genX, s)) fun v s => y = (.ok v, s)
theorem itemsNext_iff {n it g w s y} : ItemsNext n it g w s y ↔ y = itemsNext n it g w s := by
  unfold itemsNext; rw [try_run]; exact tried_iff (fun _ => loopW_iff (fun g s x => itemStep_iff (it := it) (w := w) (g := g) (s := s) (y := x)) _ _ _) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
theorem itemsNext_settled (it : V) (g : Items) : Settled fun n => itemsNext n it g := settled fun _ => le_try (by decide) (loopW_le (fun _ => le_refl _) _ _) fun _ => le_refl _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
