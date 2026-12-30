import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/timeouts.py: wrong functions that the laws refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### Timeout -/
theorem tmInit_wrong1 : ¬Law TmInitAt (fun a => setTo "_state" (stT "ENTERED") (tmInit a)) := refutedBy tmInit_iff (me1, .int 5) w0
theorem tmInit_wrong2 : ¬Law TmInitAt (fun a => setTo "_when" .none (tmInit a)) := refutedBy tmInit_iff (me1, .int 5) w0
theorem tmInit_wrong3 : ¬Law TmInitAt (fun a => ns "_task" (tmInit a)) := refutedBy tmInit_iff (me1, .int 5) w0
def mvW (st : A := sA "ENTERED") (h : A := nn) (now : A := int 5) : World := mW [("cancel", [ok]), ("time", [now]), ("call_soon", [o 8]), ("call_at", [o 9])] [("_state", st), ("_timeout_handler", h)] [("events.get_running_loop", [o 3])]
/-- The old timer is not cancelled. -/
theorem tmMove_wrong1 : ¬Law TmMoveAt (fun a => sk "cancel" (tmMove a)) := refutedBy tmMove_iff (me1, .int 9) (mvW (h := o 4))
/-- A deadline that is now is not yet over: < for <=. -/
theorem tmMove_wrong2 : ¬Law TmMoveAt (fun a => hear "time" (int 4) (tmMove a)) := refutedBy tmMove_iff (me1, .int 5) mvW
/-- The state is not looked at. -/
theorem tmMove_wrong3 : ¬Law TmMoveAt (fun a => seeA "_state" (sA "ENTERED") (tmMove a)) := refutedBy tmMove_iff (me1, .int 9) (mvW (sA "EXPIRED"))
/-- A timeout that has not begun has the text of the other states. -/
theorem tmMove_wrong4 : ¬Law TmMoveAt (fun a => do if (← rd a.1 "_state") = stT "ENTERED" then tmMove a else do let v ← rd a.1 "_state"; let t ← valueL v; fail (rtX (cs "Cannot change state of " ++ (t ++ cs " Timeout")))) := refutedBy tmMove_iff (me1, .int 9) (mvW (sA "CREATED"))
/-- The new deadline is not kept. -/
theorem tmMove_wrong5 : ¬Law TmMoveAt (fun a => ns "_when" (tmMove a)) := refutedBy tmMove_iff (me1, .int 9) mvW
/-- A new timer for None too -/
theorem tmMove_wrong6 : ¬Law TmMoveAt (fun a => tmMove (a.1, if a.2 = .none then .int 0 else a.2)) := refutedBy tmMove_iff (me1, .none) mvW
theorem tmMove_wrong7 : ¬Law TmMoveAt (fun a => passL "OSError" (tmMove a)) := refutedBy tmMove_iff (me1, .int 9) (mvW (now := ose))
theorem tmExpired_wrong1 : ¬Law TmExpiredAt (fun a => do let v ← rd a "_state"; return .bool (decide (v = stT "EXPIRED"))) := refutedBy tmExpired_iff me1 (mvW (sA "EXPIRING"))
theorem tmExpired_wrong2 : ¬Law TmExpiredAt (fun a => do let v ← rd a "_state"; return .bool (decide (v = stT "EXPIRING"))) := refutedBy tmExpired_iff me1 (mvW (sA "EXPIRED"))
theorem tmExpired_wrong3 : ¬Law TmExpiredAt (fun a => andV (.bool true) (tmExpired a)) := refutedBy tmExpired_iff me1 (mvW (sA "EXITED"))
def shW (st : A := sA "ENTERED") (t : A := int 5) : World := slW [("_state", st), ("_when", t)] [("round", [int 7])]
theorem tmRepr_wrong1 : ¬Law TmReprAt (fun a => argF "round" (fun l => [nthV l 0]) (tmRepr a)) := refutedBy tmRepr_iff me1 shW
/-- The deadline is told in each state. -/
theorem tmRepr_wrong2 : ¬Law TmReprAt (fun a => do let t ← rd a "_when"; let r ← fn "round" [t, .int 3]; let u ← lift (fmtA r); tmShow a (cs " when=" ++ u)) := refutedBy tmRepr_iff me1 (shW (sA "EXITED"))
theorem tmRepr_wrong3 : ¬Law TmReprAt (fun a => tmShow a []) := refutedBy tmRepr_iff me1 (shW (t := nn))
theorem tmRepr_wrong4 : ¬Law TmReprAt (fun a => passL "TypeError" (tmRepr a)) := refutedBy tmRepr_iff me1 (slW [("_state", sA "ENTERED")] [("round", [err "TypeError"])])
def enW (st : A := sA "CREATED") (t : A := o 5) (r : A := ok) : World := mW [("cancelling", [int 2]), ("reschedule", [r])] [("_state", st), ("_task", t), ("_when", int 9)] [("tasks.current_task", [t])]
/-- A timeout is used twice. -/
theorem tmEnter_wrong1 : ¬Law TmEnterC (fun a => seeA "_state" (sA "CREATED") (tmEnterC a)) := refutedBy tmEnterC_iff (me1, true) (enW (sA "EXITED"))
/-- No task is no error. -/
theorem tmEnter_wrong2 : ¬Law TmEnterC (fun a => hear "tasks.current_task" (o 5) (tmEnterC a)) := refutedBy tmEnterC_iff (me1, true) (enW (t := nn))
/-- The count of the cancellations before is taken for 0. -/
theorem tmEnter_wrong3 : ¬Law TmEnterC (fun a => setTo "_cancelling" (.int 0) (tmEnterC a)) := refutedBy tmEnterC_iff (me1, true) enW
theorem tmEnter_wrong4 : ¬Law TmEnterC (fun a => sk "reschedule" (tmEnterC a)) := refutedBy tmEnterC_iff (me1, true) enW
/-- The body runs without an await. -/
theorem tmEnter_wrong5 : ¬Law TmEnterC (fun a => tmEnterC (a.1, true)) := refutedBy tmEnterC_iff (me1, false) enW
theorem tmEnter_wrong6 : ¬Law TmEnterC (fun a => passL "OSError" (tmEnterC a)) := refutedBy tmEnterC_iff (me1, true) (enW (r := ose))
def outW (st : A := sA "EXPIRING") (n : A := int 1) (sub : A := yes) (h : A := nn) (grp : A := no) : World := mW [("uncancel", [n]), ("cancel", [ok]), ("_insert_timeout_error", [ok])] [("_state", st), ("_task", o 5), ("_cancelling", int 1), ("_timeout_handler", h), ("exceptions", tuple [.obj 7, .obj 8])] [("issubclass", [sub]), ("isinstance", [grp])]
/-- A cancellation from outside that comes at the same time is swallowed: uncancel() is not compared with the count at the start. -/
theorem tmExit_wrong1 : ¬Law TmExitC (fun a => hear "uncancel" (int 0) (tmExitC a)) := refutedBy tmExitC_iff exT (outW (n := int 2))
/-- < for <= -/
theorem tmExit_wrong2 : ¬Law TmExitC (fun a => hear "uncancel" (int 2) (tmExitC a)) := refutedBy tmExitC_iff exT outW
/-- The TimeoutError comes for each CancelledError. -/
theorem tmExit_wrong3 : ¬Law TmExitC (fun a => seeA "_state" (sA "EXPIRING") (tmExitC a)) := refutedBy tmExitC_iff exT (outW (sA "ENTERED"))
/-- ... and for each exception -/
theorem tmExit_wrong4 : ¬Law TmExitC (fun a => hear "issubclass" yes (tmExitC a)) := refutedBy tmExitC_iff (exT (k := "OSError")) (outW (sub := no))
theorem tmExit_wrong5 : ¬Law TmExitC (fun a => sk "cancel" (tmExitC a)) := refutedBy tmExitC_iff exT (outW (h := o 4))
theorem tmExit_wrong6 : ¬Law TmExitC (fun a => sk "uncancel" (tmExitC a)) := refutedBy tmExitC_iff exT outW
/-- The members of a group are not looked at. -/
theorem tmExit_wrong7 : ¬Law TmExitC (fun a => hear "isinstance" no (tmExitC a)) := refutedBy tmExitC_iff (exT (k := "ExceptionGroup")) (outW (sub := no) (grp := yes))
/-- `raise TimeoutError` without its cause -/
theorem tmExit_wrong8 : ¬Law TmExitC (fun a => argF "raise from" (fun l => [nthV l 0, .none]) (tmExitC a)) := refutedBy tmExitC_iff exT outW
/-- The TimeoutError is swallowed. -/
theorem tmExit_wrong9 : ¬Law TmExitC (fun a => passL "TimeoutError" (tmExitC a)) := refutedBy tmExitC_iff exT outW
/-- True: each exception is swallowed. -/
theorem tmExit_wrong10 : ¬Law TmExitC (fun a => andV (.bool true) (tmExitC a)) := refutedBy tmExitC_iff (exT (k := "OSError")) (outW (sA "ENTERED"))
theorem tmExit_wrong11 : ¬Law TmExitC (fun a => setTo "_state" (stT "EXPIRED") (tmExitC a)) := refutedBy tmExitC_iff exT (outW (sA "ENTERED"))
theorem tmFire_wrong1 : ¬Law TmFireAt (fun a => sk "cancel" (tmFire a)) := refutedBy tmFire_iff me1 mvW
theorem tmFire_wrong2 : ¬Law TmFireAt (fun a => setTo "_state" (stT "EXPIRED") (tmFire a)) := refutedBy tmFire_iff me1 mvW
theorem tmFire_wrong3 : ¬Law TmFireAt (fun a => seeA "_state" (sA "ENTERED") (tmFire a)) := refutedBy tmFire_iff me1 (mvW (sA "EXITED"))
theorem tmFire_wrong4 : ¬Law TmFireAt (fun a => ns "_timeout_handler" (tmFire a)) := refutedBy tmFire_iff me1 mvW
def chW (c : A := o 5) (i : List A := [no, yes]) : World := slW [("__context__", c)] [("isinstance", i), ("TimeoutError", [o 9])]
/-- Only the first context is looked at. -/
theorem tmChain_wrong1 : ¬Law TmChainAt (fun a => do let _ ← chainTurn a; return .none) := refutedBy tmChain_iff (.obj 3) chW
theorem tmChain_wrong2 : ¬Law TmChainAt (fun a => ns "__cause__" (tmChain a)) := refutedBy tmChain_iff (.obj 3) chW
/-- Each context counts as a cancellation. -/
theorem tmChain_wrong3 : ¬Law TmChainAt (fun a => hear "isinstance" yes (tmChain a)) := refutedBy tmChain_iff (.obj 3) chW
theorem tmChain_wrong4 : ¬Law TmChainAt (fun a => argF "isinstance" (fun l => [nthV l 0, cls "Exception"]) (tmChain a)) := refutedBy tmChain_iff (.obj 3) chW
def afW : World := mW [("time", [int 5])] [] [("events.get_running_loop", [o 3]), ("Timeout", [o 4])]
/-- timeout(0) is timeout(None). -/
theorem tmAfter_wrong1 : ¬Law TmAfterAt (fun a => tmAfter (if a = .int 0 then .none else a)) := refutedBy tmAfter_iff (.int 0) afW
/-- The delay is the deadline. -/
theorem tmAfter_wrong2 : ¬Law TmAfterAt (fun a => argF "Timeout" (fun _ => [a]) (tmAfter a)) := refutedBy tmAfter_iff (.int 3) afW
/-- No loop is wanted for None. -/
theorem tmAfter_wrong3 : ¬Law TmAfterAt (fun a => if a = .none then tmAt .none else tmAfter a) := refutedBy tmAfter_iff .none afW
theorem tmAt_wrong1 : ¬Law TmAtAt tmAfter := refutedBy tmAt_iff (.int 3) afW
theorem tmAt_wrong2 : ¬Law TmAtAt (fun a => return a) := refutedBy tmAt_iff (.int 3) afW
theorem tmAt_wrong3 : ¬Law TmAtAt (fun _ => tmAt .none) := refutedBy tmAt_iff (.int 3) afW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
