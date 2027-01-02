import PyLean.TextLibs.Ciq.WrongCiq

/-! Lib/concurrent/interpreters/_queues.py: wrong functions that the laws of Ciq/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

theorem ciqSize_wrong2 : ¬Law (CiqSize) (fun a => passL "AttributeError" (rd a "_maxsize")) := refutedBy ciqSize_iff (.obj 5) (ciqW [] (ciqNo "_maxsize"))
/-- It is asked each time. -/
theorem ciqSize_wrong3 : ¬Law (CiqSize) (fun a => (do let _ ← ciqSize a; fn "_queues.get_maxsize" [.int 3])) := refutedBy ciqSize_iff (.obj 5) ciqW
theorem ciqEmpty_wrong1 : ¬Law (CiqEmpty) (fun a => (do let _ ← ciqEmpty a; return .bool false)) := refutedBy ciqEmpty_iff (.obj 5) ciqW
theorem ciqEmpty_wrong2 : ¬Law (CiqEmpty) (fun a => (do let _ ← ciqEmpty a; return .bool true)) := refutedBy ciqEmpty_iff (.obj 5) (ciqW [("qsize", [.ok (.int 2)])])
theorem ciqEmpty_wrong3 : ¬Law (CiqEmpty) (fun a => (do let _ ← ciqEmpty a; return .int 0)) := refutedBy ciqEmpty_iff (.obj 5) ciqW
theorem ciqFull_wrong1 : ¬Law (CiqFull) (fun a => argF "_queues.is_full" (fun _ => [.obj 5]) (ciqFull a)) := refutedBy ciqFull_iff (.obj 5) ciqW
theorem ciqFull_wrong2 : ¬Law (CiqFull) (fun a => (do let _ ← ciqFull a; return .bool false)) := refutedBy ciqFull_iff (.obj 5) ciqW
theorem ciqFull_wrong3 : ¬Law (CiqFull) (fun a => (do let _ ← ciqFull a; return .none)) := refutedBy ciqFull_iff (.obj 5) ciqW
theorem ciqCount_wrong1 : ¬Law (CiqCount) (fun a => argF "_queues.get_count" (fun _ => [.obj 5]) (ciqCount a)) := refutedBy ciqCount_iff (.obj 5) ciqW
theorem ciqCount_wrong2 : ¬Law (CiqCount) (fun a => (do let _ ← ciqCount a; return .int 0)) := refutedBy ciqCount_iff (.obj 5) ciqW
theorem ciqCount_wrong3 : ¬Law (CiqCount) (fun a => (do let _ ← ciqCount a; return .bool true)) := refutedBy ciqCount_iff (.obj 5) ciqW
/-- Another default of block -/
theorem ciqPut_wrong1 : ¬Law (fun a => CiqPut a (.obj 6) {}) (fun a => ciqPut a (.obj 6) { block := some (.bool false) }) := refutedBy ciqPut_iff (.obj 5) ciqW
/-- Another default of timeout -/
theorem ciqPut_wrong2 : ¬Law (fun a => CiqPut a (.obj 6) {}) (fun a => ciqPut a (.obj 6) { timeout := some (.int 0) }) := refutedBy ciqPut_iff (.obj 5) ciqW
/-- Another default of unbounditems -/
theorem ciqPut_wrong3 : ¬Law (fun a => CiqPut a (.obj 6) {}) (fun a => ciqPut a (.obj 6) { items := some ciqOwn }) := refutedBy ciqPut_iff (.obj 5) ciqW
/-- Another default of _delay -/
theorem ciqPut_wrong4 : ¬Law (fun a => CiqPut a (.obj 6) {}) (fun a => ciqPut a (.obj 6) { delay := some (.int 1) }) := refutedBy ciqPut_iff (.obj 5) (ciqW [("_queues.put", [ciqOver, ok])])
/-- It does not rest between two attempts. -/
theorem ciqPut_wrong5 : ¬Law (fun a => CiqPut a (.obj 6) {}) (fun a => sk "time.sleep" (ciqPut a (.obj 6) {})) := refutedBy ciqPut_iff (.obj 5) (ciqW [("_queues.put", [ciqOver, ok])])
/-- The item is lost when the queue is full. -/
theorem ciqPut_wrong6 : ¬Law (fun a => CiqPut a (.obj 6) {}) (fun a => passL "QueueFull" (do let _ ← fn "_queues.put" [.int 3, .obj 6, .int (-1)]; return .none)) := refutedBy ciqPut_iff (.obj 5) (ciqW [("_queues.put", [ciqOver, ok])])
theorem ciqPut_wrong7 : ¬Law (fun a => CiqPut a (.obj 6) {}) (fun a => passL "ValueError" (ciqPut a (.obj 6) {})) := refutedBy ciqPut_iff (.obj 5) (ciqW [("_queues.put", [oops "ValueError" ["Exception"]])])
/-- It waits longer. -/
theorem ciqPut_wrong8 : ¬Law (fun a => CiqPut a (.obj 6) { timeout := some (.int 2) }) (fun a => ciqPut a (.obj 6) { timeout := some (.int 3) }) := refutedBy ciqPut_iff (.obj 5) (ciqW [("_queues.put", [ciqOver])])
/-- It waits less. -/
theorem ciqPut_wrong9 : ¬Law (fun a => CiqPut a (.obj 6) { timeout := some (.int 2) }) (fun a => ciqPut a (.obj 6) { timeout := some (.int 1) }) := refutedBy ciqPut_iff (.obj 5) (ciqW [("_queues.put", [ciqOver]), ("time.monotonic", [.ok (.int 10), .ok (.int 11), .ok (.int 15)])])
/-- Nobody hears that the time is over. -/
theorem ciqPut_wrong10 : ¬Law (fun a => CiqPut a (.obj 6) { timeout := some (.int 2) }) (fun a => passL "QueueFull" (ciqPut a (.obj 6) { timeout := some (.int 2) })) := refutedBy ciqPut_iff (.obj 5) (ciqW [("_queues.put", [ciqOver])])
theorem ciqPut_wrong11 : ¬Law (fun a => CiqPut a (.obj 6) { timeout := some (.int 2) }) (fun a => sk "time.monotonic" (ciqPut a (.obj 6) { timeout := some (.int 2) })) := refutedBy ciqPut_iff (.obj 5) ciqW
/-- Half a second is refused. -/
theorem ciqPut_wrong12 : ¬Law (fun a => CiqPut a (.obj 6) { timeout := some (fltV (F64.ofBits 0x3FE0000000000000)) }) (fun a => fail (valueX (cs "timeout value must be non-negative"))) := refutedBy ciqPut_iff (.obj 5) ciqW
/-- Half a second is no limit. -/
theorem ciqPut_wrong13 : ¬Law (fun a => CiqPut a (.obj 6) { timeout := some (fltV (F64.ofBits 0x3FE0000000000000)) }) (fun a => ciqPut a (.obj 6) { block := none }) := refutedBy ciqPut_iff (.obj 5) ciqW
/-- The timeout is looked at without block too. -/
theorem ciqPut_wrong14 : ¬Law (fun a => CiqPut a (.obj 6) { block := some (.int 0), timeout := some (.int (-5)) }) (fun a => fail (valueX (cs "timeout value must be non-negative"))) := refutedBy ciqPut_iff (.obj 5) ciqW
theorem ciqPut_wrong15 : ¬Law (fun a => CiqPut a (.obj 6) { block := some (.int 0), timeout := some (.int (-5)) }) (fun a => argK "put_nowait" (fun _ => []) (ciqPut a (.obj 6) { block := some (.int 0), timeout := some (.int (-5)) })) := refutedBy ciqPut_iff (.obj 5) ciqW
theorem ciqPut_wrong16 : ¬Law (fun a => CiqPut a (.obj 6) { block := some (.int 0), timeout := some (.int (-5)) }) (fun a => (do let _ ← ciqPut a (.obj 6) { block := some (.int 0) }; return .none)) := refutedBy ciqPut_iff (.obj 5) ciqW
/-- Another default -/
theorem ciqPutNow_wrong1 : ¬Law (fun a => CiqPutNow a (.obj 6) none) (fun a => ciqPutNow a (.obj 6) (some ciqOwn)) := refutedBy ciqPutNow_iff (.obj 5) ciqW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
