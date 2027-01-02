import PyLean.TextLibs.Ciq.WrongCiq

/-! Lib/concurrent/interpreters/_queues.py: wrong functions that the laws of Ciq/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

theorem ciqNew_wrong8 : ¬Law (fun a => CiqNew a (st "3")) (fun a => fail (typeX (cs "id must be an int, got str"))) := refutedBy ciqNew_iff (.obj 5) ciqW
theorem ciqDel_wrong1 : ¬Law (CiqDel) (fun a => sk "_queues.release" (ciqDel a)) := refutedBy ciqDel_iff (.obj 5) ciqW
/-- The queue stays known. -/
theorem ciqDel_wrong2 : ¬Law (CiqDel) (fun a => sk "_known_queues.__delitem__" (ciqDel a)) := refutedBy ciqDel_iff (.obj 5) ciqW
/-- The table is not looked at when the queue is gone. -/
theorem ciqDel_wrong3 : ¬Law (CiqDel) (fun a => (do let _ ← rd a "_id"; let _ ← fn "_queues.release" [.int 3]; return .none)) := refutedBy ciqDel_iff (.obj 5) (ciqW [("_queues.release", [ciqLost])])
/-- A queue that is not known is an error. -/
theorem ciqDel_wrong4 : ¬Law (CiqDel) (fun a => (do let _ ← ciqFree a; let _ ← rd a "_id"; let _ ← fn "_known_queues.__delitem__" [.int 3]; return .none)) := refutedBy ciqDel_iff (.obj 5) (ciqW [("_known_queues.__delitem__", [ciqKey])])
theorem ciqDel_wrong5 : ¬Law (CiqDel) (fun a => passL "ValueError" (ciqDel a)) := refutedBy ciqDel_iff (.obj 5) (ciqW [("_queues.release", [oops "ValueError" ["Exception"]])])
/-- The name of a subclass is not used. -/
theorem ciqRepr_wrong1 : ¬Law (CiqRepr) (fun a => (do let _ ← ciqRepr a; return st "Queue(3)")) := refutedBy ciqRepr_iff (.obj 5) ciqW
theorem ciqRepr_wrong2 : ¬Law (CiqRepr) (fun a => (do let _ ← ciqRepr a; return st "E(id=3)")) := refutedBy ciqRepr_iff (.obj 5) ciqW
theorem ciqRepr_wrong3 : ¬Law (CiqRepr) (fun a => (do let _ ← ciqRepr a; return st "<E 3>")) := refutedBy ciqRepr_iff (.obj 5) ciqW
/-- An int is its own hash. -/
theorem ciqHash_wrong1 : ¬Law (CiqHash) (fun a => (do let _ ← ciqHash a; return .int (2 ^ 61))) := refutedBy ciqHash_iff (.obj 5) (ciqW [] [("_id", .ok (.int (2 ^ 61)))])
theorem ciqHash_wrong2 : ¬Law (CiqHash) (fun a => (do let _ ← ciqHash a; return .int 5)) := refutedBy ciqHash_iff (.obj 5) ciqW
theorem ciqHash_wrong3 : ¬Law (CiqHash) (fun a => (do let _ ← ciqHash a; return .none)) := refutedBy ciqHash_iff (.obj 5) ciqW
theorem ciqReduce_wrong1 : ¬Law (CiqReduce) (fun a => (do let _ ← ciqReduce a; return V.list [.obj 35, .int 3])) := refutedBy ciqReduce_iff (.obj 5) ciqW
/-- The class of a subclass is lost. -/
theorem ciqReduce_wrong2 : ¬Law (CiqReduce) (fun a => (do let _ ← ciqReduce a; return V.list [cls "Queue", V.list [.int 3]])) := refutedBy ciqReduce_iff (.obj 5) ciqW
theorem ciqReduce_wrong3 : ¬Law (CiqReduce) (fun a => (do let _ ← ciqReduce a; return V.list [.obj 35, V.list [.int 3, .obj 20]])) := refutedBy ciqReduce_iff (.obj 5) ciqW
theorem ciqSet_wrong1 : ¬Law (fun a => CiqSet a (.int 3) none) (fun a => ns "_unbound" (ciqSet a (.int 3) none)) := refutedBy ciqSet_iff (.obj 5) (ciqW [] (ciqNo "_unbound"))
theorem ciqSet_wrong2 : ¬Law (fun a => CiqSet a (.int 3) none) (fun a => (do let _ ← ciqSet a (.int 3) none; return .none)) := refutedBy ciqSet_iff (.obj 5) (ciqW [] (ciqNo "_unbound"))
/-- None is kept as the default. -/
theorem ciqSet_wrong3 : ¬Law (fun a => CiqSet a (.int 3) none) (fun a => (do let _ ← rd a "_unbound"; let _ ← sets a "_unbound" (V.list [.int 3, .none]); return V.list [.int 3, .none])) := refutedBy ciqSet_iff (.obj 5) (ciqW [] (ciqNo "_unbound"))
/-- A second default takes the place of the first. -/
theorem ciqSet_wrong4 : ¬Law (fun a => CiqSet a (.int 3) none) (fun a => (do let _ ← rd a "_unbound"; let _ ← sets a "_unbound" (V.list [.int 3, ciqOwn]); return V.list [.int 3, ciqOwn])) := refutedBy ciqSet_iff (.obj 5) ciqW
theorem ciqIdOf_wrong1 : ¬Law (CiqIdOf) (fun a => rd a "id") := refutedBy ciqIdOf_iff (.obj 5) ciqW
theorem ciqIdOf_wrong2 : ¬Law (CiqIdOf) (fun a => (do let _ ← rd a "_id"; return st "3")) := refutedBy ciqIdOf_iff (.obj 5) ciqW
/-- The id is not read. -/
theorem ciqIdOf_wrong3 : ¬Law (CiqIdOf) (fun a => return .int 3) := refutedBy ciqIdOf_iff (.obj 5) ciqW
/-- The number is given. -/
theorem ciqUnbound_wrong1 : ¬Law (CiqUnbound) (fun a => (do let _ ← ciqUnbound a; return .int 3)) := refutedBy ciqUnbound_iff (.obj 5) ciqW
theorem ciqUnbound_wrong2 : ¬Law (CiqUnbound) (fun a => (do let _ ← ciqUnbound a; return .none)) := refutedBy ciqUnbound_iff (.obj 5) ciqW
theorem ciqUnbound_wrong3 : ¬Law (CiqUnbound) (fun a => passL "AttributeError" (rd a "_unbound")) := refutedBy ciqUnbound_iff (.obj 5) (ciqW [] (ciqNo "_unbound"))
/-- It is asked for each time. -/
theorem ciqUnbound_wrong4 : ¬Law (CiqUnbound) (fun a => sk "_set_unbound" (ciqUnbound a)) := refutedBy ciqUnbound_iff (.obj 5) (ciqW [] (ciqNo "_unbound"))
/-- The other number is taken. -/
theorem ciqUnbound_wrong5 : ¬Law (CiqUnbound) (fun a => argM "_set_unbound" (fun _ => [.int 0]) (ciqUnbound a)) := refutedBy ciqUnbound_iff (.obj 5) (ciqW [] (ciqNo "_unbound"))
/-- The answer is not kept. -/
theorem ciqSize_wrong1 : ¬Law (CiqSize) (fun a => ns "_maxsize" (ciqSize a)) := refutedBy ciqSize_iff (.obj 5) (ciqW [] (ciqNo "_maxsize"))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
