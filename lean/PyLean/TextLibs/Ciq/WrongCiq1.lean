import PyLean.TextLibs.Ciq.WrongCiq

/-! Lib/concurrent/interpreters/_queues.py: wrong functions that the laws of Ciq/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- UNBOUND of this module is not known. -/
theorem ciqFlag_wrong1 : ¬Law (CiqFlag) (fun a => cipFlag a) := refutedBy ciqFlag_iff ciqOwn ciqW
theorem ciqFlag_wrong2 : ¬Law (CiqFlag) (fun a => return .int 3) := refutedBy ciqFlag_iff ciqOwn ciqW
theorem ciqFlag_wrong3 : ¬Law (CiqFlag) (fun a => return V.list [.int 3]) := refutedBy ciqFlag_iff (cls "UNBOUND_REMOVE") ciqW
/-- None counts as UNBOUND. -/
theorem ciqFlag_wrong4 : ¬Law (CiqFlag) (fun a => return V.list [.int 3]) := refutedBy ciqFlag_iff .none ciqW
/-- The UNBOUND of the other module -/
theorem ciqBack_wrong1 : ¬Law (CiqBack) (fun a => return cls "UNBOUND") := refutedBy ciqBack_iff (.int 3) ciqW
theorem ciqBack_wrong2 : ¬Law (CiqBack) (fun a => return .none) := refutedBy ciqBack_iff (.int 3) ciqW
/-- A lost item is given as UNBOUND. -/
theorem ciqBack_wrong3 : ¬Law (CiqBack) (fun a => return ciqOwn) := refutedBy ciqBack_iff (.int 2) ciqW
/-- An unknown number counts as UNBOUND. -/
theorem ciqBack_wrong4 : ¬Law (CiqBack) (fun a => return ciqOwn) := refutedBy ciqBack_iff (.int 9) ciqW
/-- The exception is no QueueError. -/
theorem ciqBack_wrong5 : ¬Law (CiqBack) (fun a => cipBack a (cls "_crossinterp.ItemInterpreterDestroyed")) := refutedBy ciqBack_iff (.int 2) ciqW
/-- Another default of maxsize -/
theorem ciqCreate_wrong1 : ¬Law (CiqCreate) (fun a => ciqCreate { a with size := some (.int 1) }) := refutedBy ciqCreate_iff ({} : CiqMake) ciqW
/-- Another default of unbounditems -/
theorem ciqCreate_wrong2 : ¬Law (CiqCreate) (fun a => ciqCreate { a with items := some (cls "UNBOUND_ERROR") }) := refutedBy ciqCreate_iff ({} : CiqMake) ciqW
theorem ciqCreate_wrong3 : ¬Law (CiqCreate) (fun a => argF "_queues.create" (fun l => l.take 2) (ciqCreate a)) := refutedBy ciqCreate_iff ({} : CiqMake) ciqW
/-- The queue does not know its default. -/
theorem ciqCreate_wrong4 : ¬Law (CiqCreate) (fun a => sk "_set_unbound" (ciqCreate a)) := refutedBy ciqCreate_iff ({} : CiqMake) ciqW
/-- The default is found out again. -/
theorem ciqCreate_wrong5 : ¬Law (CiqCreate) (fun a => argM "_set_unbound" (fun l => l.take 1) (ciqCreate a)) := refutedBy ciqCreate_iff ({} : CiqMake) ciqW
theorem ciqCreate_wrong6 : ¬Law (CiqCreate) (fun a => (do let _ ← ciqCreate a; return .none)) := refutedBy ciqCreate_iff ({} : CiqMake) ciqW
/-- An odd default is taken. -/
theorem ciqCreate_wrong7 : ¬Law (CiqCreate) (fun a => (do let q ← fn "_queues.create" [.int 0, .int 3, .int (-1)]; fn "Queue" [q])) := refutedBy ciqCreate_iff ⟨none, some (.int 5)⟩ ciqW
/-- A queue that is new here does not know its default. -/
theorem ciqList_wrong1 : ¬Law (CiqList) (fun a => sk "_set_unbound" (ciqList a)) := refutedBy ciqList_iff () (ciqW [] (ciqNo "_unbound"))
theorem ciqList_wrong2 : ¬Law (CiqList) (fun a => argM "_set_unbound" (fun _ => []) (ciqList a)) := refutedBy ciqList_iff () (ciqW [] (ciqNo "_unbound"))
theorem ciqList_wrong3 : ¬Law (CiqList) (fun a => (do let _ ← ciqList a; lift (newOf [.obj 31, .obj 30]))) := refutedBy ciqList_iff () (ciqW [] (ciqNo "_unbound"))
theorem ciqList_wrong4 : ¬Law (CiqList) (fun a => (do let _ ← ciqList a; lift (newOf [.obj 30]))) := refutedBy ciqList_iff () (ciqW [] (ciqNo "_unbound"))
theorem ciqList_wrong5 : ¬Law (CiqList) (fun a => passL "AssertionError" (ciqList a)) := refutedBy ciqList_iff () (ciqW [] [("_unbound", .ok (V.list [.int 2, .none]))])
theorem ciqNew_wrong1 : ¬Law (fun a => CiqNew a (.int 3)) (fun a => ns "_id" (ciqNew a (.int 3))) := refutedBy ciqNew_iff (.obj 5) (ciqW [("_known_queues.__getitem__", [ciqKey])])
/-- The queue may go away. -/
theorem ciqNew_wrong2 : ¬Law (fun a => CiqNew a (.int 3)) (fun a => sk "_queues.bind" (ciqNew a (.int 3))) := refutedBy ciqNew_iff (.obj 5) (ciqW [("_known_queues.__getitem__", [ciqKey])])
theorem ciqNew_wrong3 : ¬Law (fun a => CiqNew a (.int 3)) (fun a => sk "_known_queues.__setitem__" (ciqNew a (.int 3))) := refutedBy ciqNew_iff (.obj 5) (ciqW [("_known_queues.__getitem__", [ciqKey])])
theorem ciqNew_wrong4 : ¬Law (fun a => CiqNew a (.int 3)) (fun a => ciqNew a (.int 4)) := refutedBy ciqNew_iff (.obj 5) (ciqW [("_known_queues.__getitem__", [ciqKey])])
/-- A second object is made for the same id. -/
theorem ciqNew_wrong5 : ¬Law (fun a => CiqNew a (.int 3)) (fun a => return .obj 34) := refutedBy ciqNew_iff (.obj 5) ciqW
/-- An id without a queue is taken. -/
theorem ciqNew_wrong6 : ¬Law (fun a => CiqNew a (.int 3)) (fun a => passL "QueueNotFoundError" (ciqNew a (.int 3))) := refutedBy ciqNew_iff (.obj 5) (ciqW [("_known_queues.__getitem__", [ciqKey]), ("_queues.bind", [ciqLost])])
theorem ciqNew_wrong7 : ¬Law (fun a => CiqNew a (st "3")) (fun a => return .obj 33) := refutedBy ciqNew_iff (.obj 5) ciqW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
