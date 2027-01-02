import PyLean.TextLibs.Ciq.WrongCiq

/-! Lib/concurrent/interpreters/_queues.py: wrong functions that the laws of Ciq/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

theorem ciqPutNow_wrong2 : ¬Law (fun a => CiqPutNow a (.obj 6) none) (fun a => (do let _ ← ciqPutNow a (.obj 6) none; return .int 3)) := refutedBy ciqPutNow_iff (.obj 5) ciqW
theorem ciqPutNow_wrong3 : ¬Law (fun a => CiqPutNow a (.obj 6) none) (fun a => passL "QueueFull" (ciqPutNow a (.obj 6) none)) := refutedBy ciqPutNow_iff (.obj 5) (ciqW [("_queues.put", [ciqOver])])
/-- It waits. -/
theorem ciqPutNow_wrong4 : ¬Law (fun a => CiqPutNow a (.obj 6) none) (fun a => ciqPut a (.obj 6) { block := none }) := refutedBy ciqPutNow_iff (.obj 5) (ciqW [("_queues.put", [ciqOver, ok])])
theorem ciqGet_wrong1 : ¬Law (fun a => CiqGet a {}) (fun a => ciqGet a { block := some (.bool false) }) := refutedBy ciqGet_iff (.obj 5) ciqW
theorem ciqGet_wrong2 : ¬Law (fun a => CiqGet a {}) (fun a => ciqGet a { timeout := some (.int 0) }) := refutedBy ciqGet_iff (.obj 5) ciqW
theorem ciqGet_wrong3 : ¬Law (fun a => CiqGet a {}) (fun a => ciqGet a { delay := some (.int 1) }) := refutedBy ciqGet_iff (.obj 5) (ciqW [("_queues.get", [ciqBare, .ok (V.list [.int 7, .none])])])
theorem ciqGet_wrong4 : ¬Law (fun a => CiqGet a {}) (fun a => sk "time.sleep" (ciqGet a {})) := refutedBy ciqGet_iff (.obj 5) (ciqW [("_queues.get", [ciqBare, .ok (V.list [.int 7, .none])])])
/-- The number is given too. -/
theorem ciqGet_wrong5 : ¬Law (fun a => CiqGet a {}) (fun a => (do let _ ← ciqGet a { block := none }; return V.list [.int 7, .none])) := refutedBy ciqGet_iff (.obj 5) ciqW
/-- A lost item is None. -/
theorem ciqGet_wrong6 : ¬Law (fun a => CiqGet a {}) (fun a => (do let _ ← ciqTake a; return .none)) := refutedBy ciqGet_iff (.obj 5) (ciqW [("_queues.get", [.ok (V.list [.none, .int 3])])])
/-- An item with a number is not refused. -/
theorem ciqGet_wrong7 : ¬Law (fun a => CiqGet a {}) (fun a => (do let _ ← ciqTake a; return ciqOwn)) := refutedBy ciqGet_iff (.obj 5) (ciqW [("_queues.get", [.ok (V.list [.int 7, .int 3])])])
/-- It waits longer. -/
theorem ciqGet_wrong8 : ¬Law (fun a => CiqGet a { timeout := some (.int 2) }) (fun a => ciqGet a { timeout := some (.int 3) }) := refutedBy ciqGet_iff (.obj 5) (ciqW [("_queues.get", [ciqBare])])
/-- None is given when the time is over. -/
theorem ciqGet_wrong9 : ¬Law (fun a => CiqGet a { timeout := some (.int 2) }) (fun a => passL "QueueEmpty" (ciqGet a { timeout := some (.int 2) })) := refutedBy ciqGet_iff (.obj 5) (ciqW [("_queues.get", [ciqBare])])
theorem ciqGet_wrong10 : ¬Law (fun a => CiqGet a { timeout := some (.int 2) }) (fun a => ciqGet a { timeout := some (.int (-1)) }) := refutedBy ciqGet_iff (.obj 5) (ciqW [("_queues.get", [ciqBare])])
theorem ciqGetNow_wrong1 : ¬Law (CiqGetNow) (fun a => (do let _ ← ciqGetNow a; return V.list [.int 7, .none])) := refutedBy ciqGetNow_iff (.obj 5) ciqW
theorem ciqGetNow_wrong2 : ¬Law (CiqGetNow) (fun a => passL "QueueEmpty" (ciqGetNow a)) := refutedBy ciqGetNow_iff (.obj 5) (ciqW [("_queues.get", [ciqBare])])
/-- It waits. -/
theorem ciqGetNow_wrong3 : ¬Law (CiqGetNow) (fun a => ciqGet a { block := none }) := refutedBy ciqGetNow_iff (.obj 5) (ciqW [("_queues.get", [ciqBare, .ok (V.list [.int 7, .none])])])
theorem ciqGetNow_wrong4 : ¬Law (CiqGetNow) (fun a => (do let _ ← ciqTake a; return .none)) := refutedBy ciqGetNow_iff (.obj 5) (ciqW [("_queues.get", [.ok (V.list [.none, .int 3])])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
