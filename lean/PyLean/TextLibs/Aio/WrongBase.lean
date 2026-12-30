import PyLean.TextLibs.Aio.BeSched
import PyLean.TextLibs.Aio.BeState
import PyLean.TextLibs.Aio.ScopeWorlds

/-! Lib/asyncio/base_events.py: wrong functions that the laws of Aio/BeSched.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-! ### The checks -/
theorem beClosed_wrong1 : ¬Law BeClosed (fun a => seeA "_closed" no (beClosed a)) := refutedBy beClosed_iff me1 (slW [("_closed", yes)])
theorem beClosed_wrong2 : ¬Law BeClosed (fun a => passL "RuntimeError" (beClosed a)) := refutedBy beClosed_iff me1 (slW [("_closed", yes)])
theorem beClosed_wrong3 : ¬Law BeClosed (fun a => do let _ ← (beClosed a); fail (rtX (cs "Event loop is closed"))) := refutedBy beClosed_iff me1 (slW [("_closed", no)])
def zbCbW (c : A := no) (f : A := no) (k : A := yes) : World := slW [] [("coroutines.iscoroutine", [c]), ("coroutines._iscoroutinefunction", [f]), ("callable", [k]), ("repr", [.ok (st "<x>")])]
theorem beCallback_wrong1 : ¬Law BeCallback (fun a => hear "coroutines.iscoroutine" no (beCallback a)) := refutedBy beCallback_iff (me1, .obj 2, st "call_at") (zbCbW yes)
/-- An `async def` is taken for a callback. -/
theorem beCallback_wrong2 : ¬Law BeCallback (fun a => hear "coroutines._iscoroutinefunction" no (beCallback a)) := refutedBy beCallback_iff (me1, .obj 2, st "call_at") (zbCbW no yes)
theorem beCallback_wrong3 : ¬Law BeCallback (fun a => hear "callable" yes (beCallback a)) := refutedBy beCallback_iff (me1, .obj 2, st "call_at") (zbCbW no no no)
/-- The text names another method. -/
theorem beCallback_wrong4 : ¬Law BeCallback (fun a => beCallback (a.1, a.2.1, st "call_soon")) := refutedBy beCallback_iff (me1, .obj 2, st "call_at") (zbCbW no no no)
theorem beCallback_wrong5 : ¬Law BeCallback (fun a => passL "TypeError" (beCallback a)) := refutedBy beCallback_iff (me1, .obj 2, st "call_at") (zbCbW no no no)
def zbThW (t : A := int 5) (i : A := int 6) : World := slW [("_thread_id", t)] [("threading.get_ident", [i])]
theorem beThread_wrong1 : ¬Law BeThread (fun a => hear "threading.get_ident" (int 5) (beThread a)) := refutedBy beThread_iff me1 zbThW
theorem beThread_wrong2 : ¬Law BeThread (fun a => passL "RuntimeError" (beThread a)) := refutedBy beThread_iff me1 zbThW
/-- A loop that does not run is refused too. -/
theorem beThread_wrong3 : ¬Law BeThread (fun a => do let _ ← (beThread a); fail (rtX (cs "Non-thread-safe operation invoked on an event loop other than the current one"))) := refutedBy beThread_iff me1 (zbThW nn)

/-! ### call_soon() and the others -/
def zbPutW (h : A := o 7) (t : A := nn) (b : List A := [yes]) : World := mW [("append", [ok]), ("_call_soon", [h]), ("_check_closed", [ok]), ("_check_thread", [ok]), ("_check_callback", [ok]), ("_write_to_self", [ok]), ("time", [int 10]), ("call_at", [h])] [("_source_traceback", t), ("_ready", o 8), ("_debug", yes), ("_scheduled", o 6)]
  [("events.Handle", [h]), ("events._ThreadSafeHandle", [h]), ("events.TimerHandle", [h]), ("bool", b)]
theorem bePut_wrong1 : ¬Law BePut (fun a => sk "append" (bePut a)) := refutedBy bePut_iff ⟨me1, .obj 2, .obj 3, .obj 4⟩ zbPutW
/-- The frame of the loop stays in the traceback of the handle. -/
theorem bePut_wrong2 : ¬Law BePut (fun a => sk "del []" (bePut a)) := refutedBy bePut_iff ⟨me1, .obj 2, .obj 3, .obj 4⟩ (zbPutW (t := o 9))
/-- The context is left out. -/
theorem bePut_wrong3 : ¬Law BePut (fun a => argF "events.Handle" (·.take 3) (bePut a)) := refutedBy bePut_iff ⟨me1, .obj 2, .obj 3, .obj 4⟩ zbPutW
theorem bePut_wrong4 : ¬Law BePut (fun a => andV .none (bePut a)) := refutedBy bePut_iff ⟨me1, .obj 2, .obj 3, .obj 4⟩ zbPutW
/-- The newest callback is the first. -/
theorem bePut_wrong5 : ¬Law BePut (fun a => asA "append" "appendleft" (bePut a)) := refutedBy bePut_iff ⟨me1, .obj 2, .obj 3, .obj 4⟩ zbPutW
theorem bePut_wrong6 : ¬Law BePut (fun a => passL "OSError" (bePut a)) := refutedBy bePut_iff ⟨me1, .obj 2, .obj 3, .obj 4⟩ (zbPutW ose)
def zbSoonA : CallBy := ⟨me1, .obj 2, [.obj 3], none⟩
theorem beSoon_wrong1 : ¬Law BeSoon (fun a => sk "_check_closed" (beSoon a)) := refutedBy beSoon_iff zbSoonA zbPutW
theorem beSoon_wrong2 : ¬Law BeSoon (fun a => sk "_check_thread" (beSoon a)) := refutedBy beSoon_iff zbSoonA zbPutW
theorem beSoon_wrong3 : ¬Law BeSoon (fun a => argM "_check_callback" (fun l => [nthV l 0, st "call_at"]) (beSoon a)) := refutedBy beSoon_iff zbSoonA zbPutW
/-- The arguments are dropped. -/
theorem beSoon_wrong4 : ¬Law BeSoon (fun a => beSoon { a with args := [] }) := refutedBy beSoon_iff zbSoonA zbPutW
/-- Another default for the context -/
theorem beSoon_wrong5 : ¬Law BeSoon (fun a => beSoon { a with context := some (dflt a.context (.obj 9)) }) := refutedBy beSoon_iff zbSoonA zbPutW
/-- The checks are made in each mode. -/
theorem beSoon_wrong6 : ¬Law BeSoon (fun a => seeA "_debug" yes (beSoon a)) := refutedBy beSoon_iff zbSoonA (mW [("_call_soon", [o 7])] [("_debug", no), ("_source_traceback", nn)])
theorem beSoon_wrong7 : ¬Law BeSoon (fun a => passL "OSError" (beSoon a)) := refutedBy beSoon_iff zbSoonA (zbPutW ose)
/-- A loop that waits in select() is not woken up. -/
theorem beSafe_wrong1 : ¬Law BeSafe (fun a => sk "_write_to_self" (beSafe a)) := refutedBy beSafe_iff zbSoonA zbPutW
theorem beSafe_wrong2 : ¬Law BeSafe (fun a => beSafe { a with context := none }) := refutedBy beSafe_iff ⟨me1, .obj 2, [], some (.obj 9)⟩ zbPutW
theorem beSafe_wrong3 : ¬Law BeSafe (fun a => sk "_check_callback" (beSafe a)) := refutedBy beSafe_iff zbSoonA zbPutW
theorem beSafe_wrong4 : ¬Law BeSafe (fun a => hear "events._ThreadSafeHandle" (o 5) (beSafe a)) := refutedBy beSafe_iff zbSoonA zbPutW
/-- It is refused from another thread. -/
theorem beSafe_wrong5 : ¬Law BeSafe (fun a => do let _ ← me a.self "_check_thread"; (beSafe a)) := refutedBy beSafe_iff zbSoonA zbPutW
theorem beSafe_wrong6 : ¬Law BeSafe (fun a => sk "append" (beSafe a)) := refutedBy beSafe_iff zbSoonA zbPutW
theorem beSafe_wrong7 : ¬Law BeSafe (fun a => passL "OSError" (beSafe a)) := refutedBy beSafe_iff zbSoonA (zbPutW ose)
theorem beSafe_wrong8 : ¬Law BeSafe (fun a => do let h ← me a.self "call_soon" (a.callback :: a.args) [(cs "context", dflt a.context .none)]; let _ ← me a.self "_write_to_self"; return h) := refutedBy beSafe_iff zbSoonA zbPutW
theorem beAt_wrong1 : ¬Law BeAt (fun a => sk "heapq.heappush" (beAt a)) := refutedBy beAt_iff (.int 20, zbSoonA) zbPutW
/-- The timer does not know that it is in the heap, so that its cancel() is not counted. -/
theorem beAt_wrong2 : ¬Law BeAt (fun a => ns "_scheduled" (beAt a)) := refutedBy beAt_iff (.int 20, zbSoonA) zbPutW
theorem beAt_wrong3 : ¬Law BeAt (fun a => beAt (if a.1 = .none then .int 0 else a.1, a.2)) := refutedBy beAt_iff (.none, zbSoonA) zbPutW
theorem beAt_wrong4 : ¬Law BeAt (fun a => argM "_check_callback" (fun l => [nthV l 0, st "call_later"]) (beAt a)) := refutedBy beAt_iff (.int 20, zbSoonA) zbPutW
theorem beAt_wrong5 : ¬Law BeAt (fun a => beAt (a.1, { a.2 with context := some (dflt a.2.context (.obj 9)) })) := refutedBy beAt_iff (.int 20, zbSoonA) zbPutW
theorem beAt_wrong6 : ¬Law BeAt (fun a => sk "_check_closed" (beAt a)) := refutedBy beAt_iff (.int 20, zbSoonA) zbPutW
theorem beAt_wrong7 : ¬Law BeAt (fun a => passL "OSError" (beAt a)) := refutedBy beAt_iff (.int 20, zbSoonA) (zbPutW ose)
/-- The delay is taken for a time. -/
theorem beLater_wrong1 : ¬Law BeLater (fun a => hear "time" (int 0) (beLater a)) := refutedBy beLater_iff (.int 20, zbSoonA) zbPutW
theorem beLater_wrong2 : ¬Law BeLater (fun a => beLater (if a.1 = .none then .int 0 else a.1, a.2)) := refutedBy beLater_iff (.none, zbSoonA) zbPutW
/-- The context is not handed on. -/
theorem beLater_wrong3 : ¬Law BeLater (fun a => nk "call_at" (beLater a)) := refutedBy beLater_iff (.int 20, zbSoonA) zbPutW
theorem beLater_wrong4 : ¬Law BeLater (fun a => beLater (a.1, { a.2 with args := [] })) := refutedBy beLater_iff (.int 20, zbSoonA) zbPutW
theorem beLater_wrong5 : ¬Law BeLater (fun a => sk "del []" (beLater a)) := refutedBy beLater_iff (.int 20, zbSoonA) (zbPutW (t := o 9))
theorem beLater_wrong6 : ¬Law BeLater (fun a => passL "OSError" (beLater a)) := refutedBy beLater_iff (.int 20, zbSoonA) (zbPutW ose)
def zbAdW (c : A := no) (e : A := ok) : World := mW [("append", [e]), ("_add_callback", [e]), ("_write_to_self", [ok])] [("_cancelled", c), ("_scheduled", c), ("_ready", o 8), ("_timer_cancelled_count", int 3)]
theorem beAdd_wrong1 : ¬Law BeAdd (fun a => seeA "_cancelled" no (beAdd a)) := refutedBy beAdd_iff (me1, .obj 2) (zbAdW yes)
theorem beAdd_wrong2 : ¬Law BeAdd (fun a => sk "append" (beAdd a)) := refutedBy beAdd_iff (me1, .obj 2) zbAdW
theorem beAdd_wrong3 : ¬Law BeAdd (fun a => passL "OSError" (beAdd a)) := refutedBy beAdd_iff (me1, .obj 2) (zbAdW no ose)
theorem beAddSig_wrong1 : ¬Law BeAddSig (fun a => sk "_write_to_self" (beAddSig a)) := refutedBy beAddSig_iff (me1, .obj 2) zbAdW
theorem beAddSig_wrong2 : ¬Law BeAddSig (fun a => sk "_add_callback" (beAddSig a)) := refutedBy beAddSig_iff (me1, .obj 2) zbAdW
theorem beAddSig_wrong3 : ¬Law BeAddSig (fun a => do let _ ← me a.1 "_write_to_self"; me a.1 "_add_callback" [a.2]) := refutedBy beAddSig_iff (me1, .obj 2) zbAdW
theorem beAddSig_wrong4 : ¬Law BeAddSig (fun a => passL "OSError" (beAddSig a)) := refutedBy beAddSig_iff (me1, .obj 2) (zbAdW no ose)
theorem beTimerGone_wrong1 : ¬Law BeTimerGone (fun a => setTo "_timer_cancelled_count" (.int 2) (beTimerGone a)) := refutedBy beTimerGone_iff (me1, .obj 2) (zbAdW yes)
theorem beTimerGone_wrong2 : ¬Law BeTimerGone (fun a => ns "_timer_cancelled_count" (beTimerGone a)) := refutedBy beTimerGone_iff (me1, .obj 2) (zbAdW yes)
/-- A timer that has left the heap is counted. -/
theorem beTimerGone_wrong3 : ¬Law BeTimerGone (fun a => seeA "_scheduled" yes (beTimerGone a)) := refutedBy beTimerGone_iff (me1, .obj 2) (zbAdW no)
theorem beTime_wrong1 : ¬Law BeTime (fun a => fn "time.time" [] []) := refutedBy beTime_iff me1 (slW [] [("time.monotonic", [int 5])])
theorem beTime_wrong2 : ¬Law BeTime (fun a => andV .none (beTime a)) := refutedBy beTime_iff me1 (slW [] [("time.monotonic", [int 5])])
theorem beTime_wrong3 : ¬Law BeTime (fun a => andV (.int 0) (beTime a)) := refutedBy beTime_iff me1 (slW [] [("time.monotonic", [int 5])])

/-! ### _run_once() -/
/-- bs: the truth of the heap (.obj 2) and of the queue (.obj 3), one look after the other; n is the length of the heap, k that of the queue; the first timer is .obj 5, with the time t; the clock tells 100. -/
def zbOnW (bs : List A) (n k : A) (t : A := int 200) (c : A := no) (d : A := no) (run : A := ok) (cnt : A := int 0) (res : A := int 1) (stop : A := no) : World :=
  mW [("time", [int 100]), ("popleft", [o 6, o 7]), ("append", [ok]), ("_run", [run]), ("select", [o 4]), ("_process_events", [ok])]
    [("_scheduled", o 2), ("_ready", o 3), ("_when", t), ("_cancelled", c), ("_debug", d), ("_timer_cancelled_count", cnt), ("_clock_resolution", res), ("_stopping", stop), ("_selector", o 9), ("slow_callback_duration", int 0)]
    [("bool", bs), ("len", [n, k]), ("[]", [o 5]), ("heapq.heappop", [o 5]), ("math.ulp", [int 0]), ("_format_handle", [.ok (st "h")]), ("iter", [.ok (V.list [])])]
/-- Nothing in the heap, two callbacks in the queue -/
abbrev zbOnQ : World := zbOnW [no, yes, no] (int 0) (int 2)
/-- One timer in the heap, which is over at t; the queue is empty before. -/
abbrev zbOnT (t : A) (res : A := int 1) (cnt : A := int 0) : World := zbOnW [yes, no, yes, yes, no] (int 1) (int 1) t (cnt := cnt) (res := res)
/-- The newest callback is run first. -/
theorem beOnce_wrong1 : ¬Law BeOnce (fun a => asA "popleft" "pop" (beOnce a)) := refutedBy beOnce_iff me1 zbOnQ
/-- A handle that was cancelled is run. -/
theorem beOnce_wrong2 : ¬Law BeOnce (fun a => seeA "_cancelled" no (beOnce a)) := refutedBy beOnce_iff me1 (zbOnW [no, yes, no] (int 0) (int 2) (c := yes))
/-- Only one callback is run in a round. -/
theorem beOnce_wrong3 : ¬Law BeOnce (fun a => hear "len" (int 1) (beOnce a)) := refutedBy beOnce_iff me1 zbOnQ
/-- The callback that was added by another one is run in the same round. -/
theorem beOnce_wrong4 : ¬Law BeOnce (fun a => hear "len" (int 3) (beOnce a)) := refutedBy beOnce_iff me1 zbOnQ
/-- The resolution of the clock is left out. -/
theorem beOnce_wrong5 : ¬Law BeOnce (fun a => seeA "_clock_resolution" (int 0) (beOnce a)) := refutedBy beOnce_iff me1 (zbOnT (int 101) (int 2))
/-- A timer is run before its time. -/
theorem beOnce_wrong6 : ¬Law BeOnce (fun a => hear "time" (int 300) (beOnce a)) := refutedBy beOnce_iff me1 (zbOnT (int 200))
/-- The loop waits with callbacks in the queue. -/
theorem beOnce_wrong7 : ¬Law BeOnce (fun a => argM "select" (fun _ => [.none]) (beOnce a)) := refutedBy beOnce_iff me1 zbOnQ
/-- It never waits. -/
theorem beOnce_wrong8 : ¬Law BeOnce (fun a => argM "select" (fun _ => [.int 0]) (beOnce a)) := refutedBy beOnce_iff me1 (zbOnT (int 200))
/-- It waits for longer than a day. -/
theorem beOnce_wrong9 : ¬Law BeOnce (fun a => argM "select" (fun _ => [.int 99900]) (beOnce a)) := refutedBy beOnce_iff me1 (zbOnT (int 100000))
/-- The time to wait is below 0. -/
theorem beOnce_wrong10 : ¬Law BeOnce (fun a => argM "select" (fun _ => [.int (-50)]) (beOnce a)) := refutedBy beOnce_iff me1 (zbOnT (int 50))
theorem beOnce_wrong11 : ¬Law BeOnce (fun a => sk "_process_events" (beOnce a)) := refutedBy beOnce_iff me1 zbOnQ
theorem beOnce_wrong12 : ¬Law BeOnce (fun a => passL "OSError" (beOnce a)) := refutedBy beOnce_iff me1 (zbOnW [no, yes, no] (int 0) (int 2) (run := ose))
theorem beOnce_wrong13 : ¬Law BeOnce (fun a => seeA "_debug" no (beOnce a)) := refutedBy beOnce_iff me1 (zbOnW [no, yes, no] (int 0) (int 1) (d := yes))
theorem beOnce_wrong14 : ¬Law BeOnce (fun a => sk "logger.warning" (beOnce a)) := refutedBy beOnce_iff me1 (zbOnW [no, yes, no] (int 0) (int 1) (d := yes))
theorem beOnce_wrong15 : ¬Law BeOnce (fun a => ns "_current_handle" (beOnce a)) := refutedBy beOnce_iff me1 (zbOnW [no, yes, no] (int 0) (int 1) (d := yes))
theorem beOnce_wrong16 : ¬Law BeOnce (fun a => ns "_scheduled" (beOnce a)) := refutedBy beOnce_iff me1 (zbOnT (int 50))
/-- The cancelled timers are never swept out. -/
theorem beOnce_wrong17 : ¬Law BeOnce (fun a => hear "len" (int 0) (beOnce a)) := refutedBy beOnce_iff me1 (zbOnW [no, yes, no] (int 101) (int 0) (cnt := int 51))
/-- Half of them is enough. -/
theorem beOnce_wrong18 : ¬Law BeOnce (fun a => seeA "_timer_cancelled_count" (int 52) (beOnce a)) := refutedBy beOnce_iff me1 (zbOnW [no, yes, no] (int 102) (int 0) (cnt := int 51))
/-- A loop that is to stop waits for events. -/
theorem beOnce_wrong19 : ¬Law BeOnce (fun a => seeA "_stopping" no (beOnce a)) := refutedBy beOnce_iff me1 (zbOnW [no, no, yes, no] (int 0) (int 0) (stop := yes))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
