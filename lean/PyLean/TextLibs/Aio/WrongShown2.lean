import PyLean.TextLibs.Aio.WrongShown

/-! Lib/asyncio, the small modules: wrong functions that the laws refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### coroutines.py -/
def dbW (dev ign env : A) : World := mW [("get", [env])] [("flags", o 3), ("dev_mode", dev), ("ignore_environment", ign), ("environ", o 4)] [("bool", [yes])]
/-- PYTHONASYNCIODEBUG counts with -E too. -/
theorem debugMode_wrong1 : ¬Law DebugModeAt (fun a => seeA "ignore_environment" no (debugMode a)) := refutedBy debugMode_iff () (dbW no yes (.ok (st "1")))
/-- The variable is not looked at. -/
theorem debugMode_wrong2 : ¬Law DebugModeAt (fun a => hear "get" nn (debugMode a)) := refutedBy debugMode_iff () (dbW no no (.ok (st "1")))
/-- The dev mode is not looked at. -/
theorem debugMode_wrong3 : ¬Law DebugModeAt (fun a => seeA "dev_mode" no (debugMode a)) := refutedBy debugMode_iff () (dbW yes no nn)
theorem oldIsCoro_wrong1 : ¬Law OldIsCoroAt (fun a => sk "warnings._deprecated" (oldIsCoro a)) := refutedBy oldIsCoro_iff me1 w0
theorem oldIsCoro_wrong2 : ¬Law OldIsCoroAt (fun a => nk "warnings._deprecated" (oldIsCoro a)) := refutedBy oldIsCoro_iff me1 w0
theorem oldIsCoro_wrong3 : ¬Law OldIsCoroAt (fun a => hear "_iscoroutinefunction" no (oldIsCoro a)) := refutedBy oldIsCoro_iff me1 (slW [] [("_iscoroutinefunction", [yes])])
/-- The old mark is forgotten. -/
theorem isCoroFn_wrong1 : ¬Law IsCoroFnAt (fun a => fn "inspect.iscoroutinefunction" [a]) := refutedBy isCoroFn_iff me1 (slW [("_is_coroutine", .ok (.meth (cs "_is_coroutine")))] [("inspect.iscoroutinefunction", [no])])
/-- Each true mark counts. -/
theorem isCoroFn_wrong2 : ¬Law IsCoroFnAt (fun a => seeA "_is_coroutine" (.ok (.meth (cs "_is_coroutine"))) (isCoroFn a)) := refutedBy isCoroFn_iff me1 (slW [("_is_coroutine", yes)] [("inspect.iscoroutinefunction", [no])])
theorem isCoroFn_wrong3 : ¬Law IsCoroFnAt (fun a => hear "inspect.iscoroutinefunction" no (isCoroFn a)) := refutedBy isCoroFn_iff me1 (slW [("_is_coroutine", nn)] [("inspect.iscoroutinefunction", [yes])])
def icW (i : A := no) (n : A := int 3) (s : A := yes) : World := mW [("add", [ok])] [] [("type", [o 5]), ("in", [i]), ("isinstance", [s]), ("len", [n])]
/-- The type is not kept. -/
theorem isCoro_wrong1 : ¬Law IsCoroAt (fun a => sk "add" (isCoro a)) := refutedBy isCoro_iff me1 icW
/-- The table has no limit. -/
theorem isCoro_wrong2 : ¬Law IsCoroAt (fun a => hear "len" (int 0) (isCoro a)) := refutedBy isCoro_iff me1 (icW (n := int 100))
/-- What is no coroutine is one. -/
theorem isCoro_wrong3 : ¬Law IsCoroAt (fun a => hear "isinstance" yes (isCoro a)) := refutedBy isCoro_iff me1 (icW (s := no))
/-- The table is not asked. -/
theorem isCoro_wrong4 : ¬Law IsCoroAt (fun a => hear "in" no (isCoro a)) := refutedBy isCoro_iff me1 (icW (i := yes))
/-- The limit is 99. -/
theorem isCoro_wrong5 : ¬Law IsCoroAt (fun a => hear "len" (int 100) (isCoro a)) := refutedBy isCoro_iff me1 (icW (n := int 99))

def coW (cc : A := o 3) (cf : A := o 4) (gf : A := noA) (q : A := .ok (st "C.f")) (f : A := .ok (st "f.py")) (r : A := yes) : World :=
  slW [("cr_code", cc), ("gi_code", noA), ("cr_frame", cf), ("gi_frame", gf), ("__qualname__", q), ("__name__", noA), ("co_filename", f), ("f_lineno", int 7), ("co_firstlineno", int 2), ("cr_running", noA), ("gi_running", r)] [("iscoroutine", [yes]), ("bool", [yes]), ("type", [o 8])]
theorem coName_wrong1 : ¬Law CoNameAt (fun a => seeA "__qualname__" noA (coName a)) := refutedBy coName_iff me1 coW
/-- An empty name is a name. -/
theorem coName_wrong2 : ¬Law CoNameAt (fun _ => return .str (cs "()")) := refutedBy coName_iff me1 (coW (q := .ok (st "")))
/-- An object without a name is an AttributeError. -/
theorem coName_wrong3 : ¬Law CoNameAt (fun a => do let v ← rd a "__name__"; let t ← lift (fmtA v); return .str (t ++ cs "()")) := refutedBy coName_iff me1 (coW (q := noA))
/-- Generators are not asked. -/
theorem coRuns_wrong1 : ¬Law CoRunsAt (fun a => seeA "gi_running" noA (coRuns a)) := refutedBy coRuns_iff me1 coW
/-- Without both attributes an AttributeError -/
theorem coRuns_wrong2 : ¬Law CoRunsAt (fun a => rd a "gi_running") := refutedBy coRuns_iff me1 (coW (r := noA))
theorem coRuns_wrong3 : ¬Law CoRunsAt (fun a => passL "OSError" (coRuns a)) := refutedBy coRuns_iff me1 (coW (r := ose))
/-- The line of the definition for one that runs -/
theorem coShown_wrong1 : ¬Law CoShownAt (fun a => asA "f_lineno" "co_firstlineno" (coShown a)) := refutedBy coShown_iff me1 coW
/-- One that is done is told to run. -/
theorem coShown_wrong2 : ¬Law CoShownAt (fun a => seeA "cr_frame" (o 4) (coShown a)) := refutedBy coShown_iff me1 (coW (cf := nn))
/-- An empty file name stays empty. -/
theorem coShown_wrong3 : ¬Law CoShownAt (fun a => seeA "co_filename" (.ok (st "?")) (coShown a)) := refutedBy coShown_iff me1 (coW (f := .ok (st "")))
/-- Without a code object an error -/
theorem coShown_wrong4 : ¬Law CoShownAt (fun a => do let _ ← rd a "gi_code"; coShown a) := refutedBy coShown_iff me1 (coW (cc := noA))
/-- The AssertionError is left out. -/
theorem coShown_wrong5 : ¬Law CoShownAt (fun a => hear "iscoroutine" yes (coShown a)) := refutedBy coShown_iff me1 (slW [("cr_code", noA), ("gi_code", noA)] [("iscoroutine", [no])])
/-- cr_frame is asked before gi_frame. -/
theorem coShown_wrong6 : ¬Law CoShownAt (fun a => seeA "gi_frame" noA (coShown a)) := refutedBy coShown_iff me1 (coW (gf := o 6))

/-! ### base_futures.py -/
/-- The mark of the object itself is enough. -/
theorem isFuture_wrong1 : ¬Law IsFutureAt (fun a => do let v ← rd a "_asyncio_future_blocking"; return .bool (decide (v ≠ .none))) := refutedBy isFuture_iff me1 (slW [("__class__", o 2), ("_asyncio_future_blocking", yes)])
/-- None counts too. -/
theorem isFuture_wrong2 : ¬Law IsFutureAt (fun a => seeA "_asyncio_future_blocking" yes (isFuture a)) := refutedBy isFuture_iff me1 (slW [("__class__", o 2), ("_asyncio_future_blocking", nn)])
/-- False does not count. -/
theorem isFuture_wrong3 : ¬Law IsFutureAt (fun a => seeA "_asyncio_future_blocking" nn (isFuture a)) := refutedBy isFuture_iff me1 (slW [("__class__", o 2), ("_asyncio_future_blocking", no)])
theorem isFuture_wrong4 : ¬Law IsFutureAt (fun a => passL "OSError" (isFuture a)) := refutedBy isFuture_iff me1 (slW [("__class__", ose)])
def cbL (n : Nat) : V := V.list ((List.range n).map fun i => V.list [.obj (10 + i), .none])
def cwW : World := slW [] [("format_helpers._format_callback_source", [.ok (st "a"), .ok (st "b")])]
/-- With three callbacks all are shown. -/
theorem cbsShown_wrong1 : ¬Law CbsShownAt (fun a => do let v ← cbsShown a; let _ ← fn "format_helpers._format_callback_source" [.obj 11, V.list []]; return v) := refutedBy cbsShown_iff (cbL 3) cwW
/-- The number of the ones in between is that of all. -/
theorem cbsShown_wrong2 : ¬Law CbsShownAt (fun a => andV (st "cb=[a, <3 more>, b]") (cbsShown a)) := refutedBy cbsShown_iff (cbL 3) cwW
/-- Without callbacks an empty text -/
theorem cbsShown_wrong3 : ¬Law CbsShownAt (fun a => if a = V.list [] then return .str [] else cbsShown a) := refutedBy cbsShown_iff (cbL 0) cwW
/-- The last one is the first one. -/
theorem cbsShown_wrong4 : ¬Law CbsShownAt (fun a => argF "format_helpers._format_callback_source" (fun l => [.obj 10, nthV l 1]) (cbsShown a)) := refutedBy cbsShown_iff (cbL 2) cwW
def fuInW (state : A := .ok (st "FINISHED")) (e : A := nn) (c : A := no) (t : A := nn) : World := slW [("_state", state), ("_exception", e), ("_result", int 5), ("_callbacks", c), ("_source_traceback", t)] [("reprlib.repr", [.ok (st "5")]), ("_format_callbacks", [.ok (st "cb=[]")]), ("repr", [.ok (st "E()")])]
/-- The result is told as the exception. -/
theorem futInfo_wrong1 : ¬Law FutInfoAt (fun a => seeA "_exception" (o 6) (futInfo a)) := refutedBy futInfo_iff me1 fuInW
theorem futInfo_wrong2 : ¬Law FutInfoAt (fun a => seeA "_exception" nn (futInfo a)) := refutedBy futInfo_iff me1 (fuInW (e := o 6))
/-- repr() without a limit -/
theorem futInfo_wrong3 : ¬Law FutInfoAt (fun a => sk "reprlib.repr" (futInfo a)) := refutedBy futInfo_iff me1 fuInW
/-- The callbacks are not told. -/
theorem futInfo_wrong4 : ¬Law FutInfoAt (fun a => seeA "_callbacks" no (futInfo a)) := refutedBy futInfo_iff me1 (fuInW (.ok (st "PENDING")) (c := o 7))
/-- A cancelled one is told as finished. -/
theorem futInfo_wrong5 : ¬Law FutInfoAt (fun a => seeA "_state" (.ok (st "FINISHED")) (futInfo a)) := refutedBy futInfo_iff me1 (fuInW (.ok (st "CANCELLED")))
def soW (n : String) : World := slW [] [(n, [tuple [st "pending", st "name='a'"]]), ("type", [o 4])]
/-- A repr() inside of itself has no end. -/
theorem futRepr_wrong1 : ¬Law (ShownObjAt "_future_repr_info") (fun a => shownObj "_future_repr_info" (a.1, false)) := refutedBy shownObj_iff (me1, true) (soW "_future_repr_info")
/-- The name of the class is fixed. -/
theorem futRepr_wrong2 : ¬Law (ShownObjAt "_future_repr_info") (fun a => andV (st "<Future pending name='a'>") (shownObj "_future_repr_info" a)) := refutedBy shownObj_iff (me1, false) (soW "_future_repr_info")
theorem futRepr_wrong3 : ¬Law (ShownObjAt "_future_repr_info") (shownObj "_task_repr_info") := refutedBy shownObj_iff (me1, false) (soW "_future_repr_info")
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
