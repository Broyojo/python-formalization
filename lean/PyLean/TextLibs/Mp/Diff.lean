import PyLean.TextLibs.Pm.Diff
import PyLean.TextLibs.Mp.Result
import PyLean.TextLibs.Mp.Threads
import PyLean.TextLibs.Mgr.Base

/-! `mp.` difftest cases, see difftest/textlibs_mppool.py; as Gw/Diff.lean. The op is the name of the function in Lib/multiprocessing/pool.py. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T ri ro rl rn rb jo jl ji jn)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
def pop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "ApplyResult.__init__", [a, b, c], _ => return arInit a b c
  | "ApplyResult.ready", _, _ => return arReady
  | "ApplyResult.successful", _, _ => return arSuccessful
  | "ApplyResult.wait", _, [a] => return arWait a
  | "ApplyResult.get", _, [a] => return arGet a
  | "ApplyResult._set", [a, b], _ => return arSet a b
  | "MapResult.__init__", [a, b, c, d, e], _ => return mrInit a b c d e
  | "MapResult._set", [a, b], _ => return mrSet a b
  | "IMapIterator.__init__", [a], _ => return imInit a
  | "IMapIterator.__iter__", _, _ => return imIter
  | "IMapIterator.next", _, [a] => return imNext a
  | "IMapIterator._set", [a, b], _ => return imSet 2000 a b
  | "IMapIterator._set_length", [a], _ => return imLen a
  | "IMapUnorderedIterator._set", [a, b], _ => return iuSet a b
  | _, _, _ => throw s
/-- next() again and again: `(v,)` for an answer v, None for the end -/
def drive {G : Type} (step : G → M (Option V × G)) : Nat → G → List V → M V
  | 0, _, a => return V.list a
  | k + 1, g, a => do let r ← step g; drive step k r.2 (a ++ [match r.1 with | some v => tup [v] | none => .none])
def keysOf (v : V) : Except String (List (T × V)) := match v with
  | .dict m => match (m.members.getD []).mapM (fun p => match p.members with | some [.str k, x] => some (k, x) | _ => none) with | some l => .ok l | none => .error "keys"
  | _ => .error "dict"
def limit : Nat := 20000
def wop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  let ten (f : V → V → V → V → V → V → V → V → V → V → M V) : Except String (M V) := match args with | [a, b, c, d, e, g, h, i, k, m] => .ok (f a b c d e g h i k m) | _ => .error s
  match s, args, l with
  | "mapstar", [a], _ => return mapStar limit a
  | "starmapstar", [a], _ => return starMapStar limit a
  | "RemoteTraceback.__init__", [a], _ => return rtInit a
  | "RemoteTraceback.__str__", _, _ => return rtStr
  | "ExceptionWithTraceback.__init__", [a, b], _ => return ewInit a b
  | "ExceptionWithTraceback.__reduce__", _, _ => return ewReduce
  | "rebuild_exc", [a, b], _ => return rebuildExc a b
  | "MaybeEncodingError.__init__", [a, b], _ => return meInit a b
  | "MaybeEncodingError.__str__", _, _ => return meStr
  | "MaybeEncodingError.__repr__", _, _ => return meRepr
  | "_helper_reraises_exception", [a], _ => return reraise a
  | "worker", [a, b], [c, d, e, f] => return work limit a b c d e f
  | "_PoolCache.__init__", [a, b], [c] => return pcInit (a.members.getD []) (← keysOf b) c
  | "_PoolCache.__delitem__", [a], _ => return pcDel a
  | "Process", [a, b, c], _ => return poolProcess a (b.members.getD []) (← keysOf c)
  | "ThreadPool.Process", [a, b, c], _ => return threadProcess a (b.members.getD []) (← keysOf c)
  | "__init__", _, [a, b, c, d, e] => return poolInit limit a b c d e
  | "ThreadPool.__init__", _, [a, b, c] => return tpInit a b c
  | "__del__", _, [a, b] => return poolDel a b
  | "__repr__", _, _ => return poolRepr
  | "_get_sentinels", _, _ => return getSentinels
  | "ThreadPool._get_sentinels", _, _ => return tpSentinels
  | "_get_worker_sentinels", [a], _ => return workerSentinels limit a
  | "ThreadPool._get_worker_sentinels", [a], _ => return tpWorkerSentinels a
  | "_join_exited_workers", [a], _ => return joinExited a
  | "_repopulate_pool", _, _ => return repopulate
  | "_repopulate_pool_static", _, _ => ten repopStatic
  | "_maintain_pool", _, _ => ten maintain
  | "_setup_queues", _, _ => return setupQueues
  | "ThreadPool._setup_queues", _, _ => return tpSetupQueues
  | "_check_running", _, _ => return checkRunning
  | "apply", [a], [b, c] => return poolApply a b c
  | "map", [a, b], [c] => return poolMap a b c
  | "starmap", [a, b], [c] => return poolStarmap a b c
  | "starmap_async", [a, b], [c, d, e] => return starmapAsync a b c d e
  | "map_async", [a, b], [c, d, e] => return mapAsync a b c d e
  | "apply_async", [a], [b, c, d, e] => return applyAsync a b c d e
  | "_map_async", [a, b, f], [c, d, e] => return mapAsyncAll limit a b f c d e
  | "_guarded_task_generation", [a, b, c, .int k], _ => return drive (guardNext a b c) k.toNat .start []
  | "_get_tasks", [a, b, c, .int k], _ => return drive (tasksNext limit a b c) k.toNat .start []
  | "items", [a, .int k], _ => return drive (itemsNext limit a) k.toNat .outer []
  | "imap", [a, b], [c] => return imapM a b c
  | "imap_unordered", [a, b], [c] => return imapU a b c
  | "_wait_for_updates", [a, b], [c] => return waitUpdates limit a b c
  | "ThreadPool._wait_for_updates", [a, b, c], _ => return tpWait a b c
  | "_handle_workers", [a, b, c, d, e, f, g, h, i, k, m, n, o, p], _ => return handleWorkers limit a b c d e f g h i k m n o p
  | "_handle_tasks", [a, b, c, d, e], _ => return handleTasks limit a b c d e
  | "_handle_results", [a, b, c], _ => return handleResults limit a b c
  | "__reduce__", _, _ => return poolReduce
  | "close", _, _ => return poolClose
  | "terminate", _, _ => return poolTerminate
  | "join", _, _ => return poolJoin limit
  | "_help_stuff_finish", [a, b, c], _ => return helpFinish limit a b c
  | "ThreadPool._help_stuff_finish", [a, b, c], _ => return tpHelpFinish limit a b c
  | "_terminate_pool", [a, b, c, d, e, f, g, h, i], _ => return terminatePool limit a b c d e f g h i
  | "__enter__", _, _ => return poolEnter
  | "__exit__", [a, b, c], _ => return poolExit a b c
  | _, _, _ => throw s
/-- Lib/multiprocessing/managers.py, see difftest/textlibs_mpmanagers.py -/
def gop (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let l ← left j
  match s, args, l with
  | "reduce_array", [a], _ => return Mgr.reduceArray a
  | "rebuild_as_list", [a], _ => return Mgr.rebuildAsList limit a
  | "Token.__init__", [a, b, c], _ => return Mgr.tokInit a b c
  | "Token.__getstate__", _, _ => return Mgr.tokGet
  | "Token.__setstate__", [a], _ => return Mgr.tokSet a
  | "Token.__repr__", _, _ => return Mgr.tokRepr
  | "dispatch", [a, b, c], [d, e] => return Mgr.dispatchM a b c d e
  | "convert_to_error", [a, b], _ => return Mgr.convertToError a b
  | "RemoteError.__str__", _, _ => return Mgr.remoteStr
  | "all_methods", [a], _ => return Mgr.allMethods limit a
  | "public_methods", [a], _ => return Mgr.publicMethods limit a
  | _, _, _ => throw s
def run (fn : String) (j : Json) : Except String Json := do
  let attrs ← rl rat (← Diff.field j "attrs")
  let script ← rl rans (← Diff.field j "script")
  let op ← (if fn = "mp.work" then wop else if fn = "mp.mgr" then gop else pop) j (← (← Diff.field j "op").getStr?) (← rl rv (← Diff.field j "args"))
  let (r, s) := op (world script.toArray []) { attrs := fun n => attrs.lookup n }
  let names ← rl rt (← Diff.field j "names")
  return Json.mkObj [("ok", jl [match r with | .ok v => jl [toJson "ok", jv v] | .error e => jxs e, jl (s.log.map jcall), jl (names.map fun n => jo (fun v => jl [jv v]) (s.attrs n))])]
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Mp
