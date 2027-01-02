import PyLean.TextLibs.Cs.WrongProxy

/-! Lib/multiprocessing/managers.py: wrong functions that the laws of Cs/Kinds.lean and Cs/Shared.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs

open PyLean PyLean.CoreLibs.Cli Cn
open PyLean.TextLibs.Bd (T)

/-! ### Namespace, Value, Array -/
def siN : V × Names := (me1, [(cs "a", .int 1)])
def nsW (u : A := ok) : World := slW [("__dict__", o 41)] [("update", [u])]
theorem spaceInit_wrong1 : ¬Law SpaceInitAt (fun a => spaceInit (a.1, [])) := refutedBy spaceInit_iff siN nsW
theorem spaceInit_wrong2 : ¬Law SpaceInitAt (fun a => sk "update" (spaceInit a)) := refutedBy spaceInit_iff siN nsW
theorem spaceInit_wrong3 : ¬Law SpaceInitAt (fun a => passL "TypeError" (spaceInit a)) := refutedBy spaceInit_iff siN (nsW (err "TypeError"))
def nrW : World := slW [("__dict__", .ok (.dict (V.list [V.list [st "b", .int 1], V.list [st "_c", .int 2], V.list [st "a", st "x"]]))), ("__class__", o 5), ("__name__", txt "Namespace")] []
/-- The names that begin with '_' are shown. -/
theorem spaceRepr_wrong1 : ¬Law SpaceReprAt (fun a => andV (st "Namespace(_c=2, a='x', b=1)") (spaceRepr a)) := refutedBy spaceRepr_iff me1 nrW
/-- The names are not sorted. -/
theorem spaceRepr_wrong2 : ¬Law SpaceReprAt (fun a => andV (st "Namespace(b=1, a='x')") (spaceRepr a)) := refutedBy spaceRepr_iff me1 nrW
/-- str() of the values -/
theorem spaceRepr_wrong3 : ¬Law SpaceReprAt (fun a => andV (st "Namespace(a=x, b=1)") (spaceRepr a)) := refutedBy spaceRepr_iff me1 nrW
/-- A failing length of the items is passed over. -/
theorem spaceRepr_wrong4 : ¬Law SpaceReprAt (fun a => hear "len" (int 0) (spaceRepr a)) := refutedBy spaceRepr_iff me1 (slW [("__dict__", o 7)] [("items", [o 8]), ("len", [err "ValueError"]), ("iter", [o 9]), ("next", [oops "StopIteration"])])
def viN : V × V × V × Option V := (me1, st "i", .int 5, none)
theorem valueInit_wrong1 : ¬Law ValueInitAt (fun a => ns "_typecode" (valueInit a)) := refutedBy valueInit_iff viN w0
theorem valueInit_wrong2 : ¬Law ValueInitAt (fun a => setTo "_value" (.int 0) (valueInit a)) := refutedBy valueInit_iff viN w0
/-- A lock is made. -/
theorem valueInit_wrong3 : ¬Law ValueInitAt (fun a => do let l ← fn "threading.Lock"; let _ ← sets a.1 "_lock" l; valueInit a) := refutedBy valueInit_iff viN w0
def vaW : World := slW [("_value", int 5), ("_typecode", txt "i"), ("__name__", txt "Value")] [("type", [o 5])]
theorem valueGet_wrong1 : ¬Law ValueGetAt (fun a => asA "_value" "_typecode" (valueGet a)) := refutedBy valueGet_iff me1 vaW
theorem valueGet_wrong2 : ¬Law ValueGetAt (fun a => andV .none (valueGet a)) := refutedBy valueGet_iff me1 vaW
theorem valueGet_wrong3 : ¬Law ValueGetAt (fun a => passL "AttributeError" (valueGet a)) := refutedBy valueGet_iff me1 (slW [("_value", err "AttributeError")])
theorem valueSet_wrong1 : ¬Law ValueSetAt (fun a => ns "_value" (valueSet a)) := refutedBy valueSet_iff (me1, .int 5) w0
theorem valueSet_wrong2 : ¬Law ValueSetAt (fun a => andV a.2 (valueSet a)) := refutedBy valueSet_iff (me1, .int 5) w0
theorem valueSet_wrong3 : ¬Law ValueSetAt (fun a => setTo "_value" .none (valueSet a)) := refutedBy valueSet_iff (me1, .int 5) w0
theorem valueRepr_wrong1 : ¬Law ValueReprAt (fun a => andV (st "Value(i, 5)") (valueRepr a)) := refutedBy valueRepr_iff me1 vaW
theorem valueRepr_wrong2 : ¬Law ValueReprAt (fun a => andV (st "Value(5)") (valueRepr a)) := refutedBy valueRepr_iff me1 vaW
theorem valueRepr_wrong3 : ¬Law ValueReprAt (fun a => seeA "__name__" (txt "int") (valueRepr a)) := refutedBy valueRepr_iff me1 vaW
def arN : V × V × Option V := (st "i", V.list [.int 1], some (.bool false))
def arW (r : A := o 5) : World := slW [] [("array.array", [r])]
theorem arrayP_wrong1 : ¬Law ArrayPAt (fun a => argF "array.array" (·.take 1) (arrayP a)) := refutedBy arrayP_iff arN arW
theorem arrayP_wrong2 : ¬Law ArrayPAt (fun a => andV a.2.1 (arrayP a)) := refutedBy arrayP_iff arN arW
theorem arrayP_wrong3 : ¬Law ArrayPAt (fun a => passL "TypeError" (arrayP a)) := refutedBy arrayP_iff arN (arW (err "TypeError"))

/-! ### The methods of the proxies. For every name of a method: another name, a lost answer, a failure that is kept quiet -/
def cmW (r : A := int 5) : World := slW [("_callmethod", .ok (mth "_callmethod"))] [("_callmethod", [r])]
/-- What is given to _callmethod() is changed: f is the change. -/
def told (f : List V → List V) (m : L V) : L V := argM "_callmethod" f m
theorem release_wrong1 : ¬Law (AskPAt "release") (askP "acquire") := refutedBy askP_iff me1 cmW
theorem release_wrong2 : ¬Law (AskPAt "release") (fun a => andV .none (askP "release" a)) := refutedBy askP_iff me1 cmW
theorem release_wrong3 : ¬Law (AskPAt "release") (fun a => passL "OSError" (askP "release" a)) := refutedBy askP_iff me1 (cmW ose)
theorem locked_wrong1 : ¬Law (AskPAt "locked") (askP "acquire") := refutedBy askP_iff me1 cmW
theorem locked_wrong2 : ¬Law (AskPAt "locked") (fun a => andV (.bool true) (askP "locked" a)) := refutedBy askP_iff me1 cmW
theorem locked_wrong3 : ¬Law (AskPAt "locked") (fun a => passL "OSError" (askP "locked" a)) := refutedBy askP_iff me1 (cmW ose)
theorem enterA_wrong1 : ¬Law (AskPAt "acquire") (askP "release") := refutedBy askP_iff me1 cmW
/-- The proxy itself is the answer, as with a file. -/
theorem enterA_wrong2 : ¬Law (AskPAt "acquire") (fun a => andV a (askP "acquire" a)) := refutedBy askP_iff me1 cmW
theorem enterA_wrong3 : ¬Law (AskPAt "acquire") (fun a => passL "OSError" (askP "acquire" a)) := refutedBy askP_iff me1 (cmW ose)
theorem notifyAll_wrong1 : ¬Law (AskPAt "notify_all") (askP "notify") := refutedBy askP_iff me1 cmW
theorem notifyAll_wrong2 : ¬Law (AskPAt "notify_all") (fun a => andV .none (askP "notify_all" a)) := refutedBy askP_iff me1 cmW
theorem notifyAll_wrong3 : ¬Law (AskPAt "notify_all") (fun a => passL "OSError" (askP "notify_all" a)) := refutedBy askP_iff me1 (cmW ose)
theorem isSet_wrong1 : ¬Law (AskPAt "is_set") (askP "set") := refutedBy askP_iff me1 cmW
theorem isSet_wrong2 : ¬Law (AskPAt "is_set") (fun a => andV (.bool true) (askP "is_set" a)) := refutedBy askP_iff me1 cmW
theorem isSet_wrong3 : ¬Law (AskPAt "is_set") (fun a => passL "OSError" (askP "is_set" a)) := refutedBy askP_iff me1 (cmW ose)
theorem setE_wrong1 : ¬Law (AskPAt "set") (askP "clear") := refutedBy askP_iff me1 cmW
theorem setE_wrong2 : ¬Law (AskPAt "set") (fun a => andV .none (askP "set" a)) := refutedBy askP_iff me1 cmW
theorem setE_wrong3 : ¬Law (AskPAt "set") (fun a => passL "OSError" (askP "set" a)) := refutedBy askP_iff me1 (cmW ose)
theorem clearE_wrong1 : ¬Law (AskPAt "clear") (askP "set") := refutedBy askP_iff me1 cmW
theorem clearE_wrong2 : ¬Law (AskPAt "clear") (fun a => andV .none (askP "clear" a)) := refutedBy askP_iff me1 cmW
theorem clearE_wrong3 : ¬Law (AskPAt "clear") (fun a => passL "OSError" (askP "clear" a)) := refutedBy askP_iff me1 (cmW ose)
theorem abortB_wrong1 : ¬Law (AskPAt "abort") (askP "reset") := refutedBy askP_iff me1 cmW
theorem abortB_wrong2 : ¬Law (AskPAt "abort") (fun a => andV .none (askP "abort" a)) := refutedBy askP_iff me1 cmW
theorem abortB_wrong3 : ¬Law (AskPAt "abort") (fun a => passL "OSError" (askP "abort" a)) := refutedBy askP_iff me1 (cmW ose)
theorem resetB_wrong1 : ¬Law (AskPAt "reset") (askP "abort") := refutedBy askP_iff me1 cmW
theorem resetB_wrong2 : ¬Law (AskPAt "reset") (fun a => andV .none (askP "reset" a)) := refutedBy askP_iff me1 cmW
theorem resetB_wrong3 : ¬Law (AskPAt "reset") (fun a => passL "OSError" (askP "reset" a)) := refutedBy askP_iff me1 (cmW ose)
theorem getV_wrong1 : ¬Law (AskPAt "get") (askP "#GETVALUE") := refutedBy askP_iff me1 cmW
theorem getV_wrong2 : ¬Law (AskPAt "get") (fun a => andV .none (askP "get" a)) := refutedBy askP_iff me1 cmW
theorem getV_wrong3 : ¬Law (AskPAt "get") (fun a => passL "OSError" (askP "get" a)) := refutedBy askP_iff me1 (cmW ose)
def seA : V × List V := (me1, [.int 7])
theorem next_wrong1 : ¬Law (SendPAt "__next__") (sendP "send") := refutedBy sendP_iff seA cmW
theorem next_wrong2 : ¬Law (SendPAt "__next__") (fun a => sendP "__next__" (a.1, [])) := refutedBy sendP_iff seA cmW
/-- The end of the iterator is None. -/
theorem next_wrong3 : ¬Law (SendPAt "__next__") (fun a => passL "StopIteration" (sendP "__next__" a)) := refutedBy sendP_iff seA (cmW (err "StopIteration"))
theorem send_wrong1 : ¬Law (SendPAt "send") (sendP "__next__") := refutedBy sendP_iff seA cmW
theorem send_wrong2 : ¬Law (SendPAt "send") (fun a => sendP "send" (a.1, [])) := refutedBy sendP_iff seA cmW
theorem send_wrong3 : ¬Law (SendPAt "send") (fun a => andV .none (sendP "send" a)) := refutedBy sendP_iff seA cmW
theorem throw_wrong1 : ¬Law (SendPAt "throw") (sendP "send") := refutedBy sendP_iff seA cmW
theorem throw_wrong2 : ¬Law (SendPAt "throw") (fun a => sendP "throw" (a.1, [])) := refutedBy sendP_iff seA cmW
theorem throw_wrong3 : ¬Law (SendPAt "throw") (fun a => andV .none (sendP "throw" a)) := refutedBy sendP_iff seA cmW
theorem close_wrong1 : ¬Law (SendPAt "close") (sendP "throw") := refutedBy sendP_iff seA cmW
theorem close_wrong2 : ¬Law (SendPAt "close") (fun a => sendP "close" (a.1, [])) := refutedBy sendP_iff seA cmW
theorem close_wrong3 : ¬Law (SendPAt "close") (fun a => andV .none (sendP "close" a)) := refutedBy sendP_iff seA cmW
def opA (t : Option V := none) : V × Option V := (me1, t)
/-- The time limit is 0 when it is left out. -/
theorem waitP_wrong1 : ¬Law (OptPAt "wait" .none) (optP "wait" (.int 0)) := refutedBy optP_iff opA cmW
theorem waitP_wrong2 : ¬Law (OptPAt "wait" .none) (fun a => optP "wait" .none (a.1, none)) := refutedBy optP_iff (opA (some (.int 5))) cmW
theorem waitP_wrong3 : ¬Law (OptPAt "wait" .none) (fun a => told (·.take 1) (optP "wait" .none a)) := refutedBy optP_iff opA cmW
theorem waitP_wrong4 : ¬Law (OptPAt "wait" .none) (fun a => andV .none (optP "wait" .none a)) := refutedBy optP_iff opA cmW
theorem notifyP_wrong1 : ¬Law (OptPAt "notify" (.int 1)) (optP "notify" .none) := refutedBy optP_iff opA cmW
theorem notifyP_wrong2 : ¬Law (OptPAt "notify" (.int 1)) (fun a => optP "notify" (.int 1) (a.1, none)) := refutedBy optP_iff (opA (some (.int 5))) cmW
theorem notifyP_wrong3 : ¬Law (OptPAt "notify" (.int 1)) (optP "wait" (.int 1)) := refutedBy optP_iff opA cmW
theorem parties_wrong1 : ¬Law (ReadPxAt "parties") (readPx "n_waiting") := refutedBy readPx_iff me1 cmW
theorem parties_wrong2 : ¬Law (ReadPxAt "parties") (askP "parties") := refutedBy readPx_iff me1 cmW
theorem parties_wrong3 : ¬Law (ReadPxAt "parties") (fun a => passL "OSError" (readPx "parties" a)) := refutedBy readPx_iff me1 (cmW ose)
theorem nWaiting_wrong1 : ¬Law (ReadPxAt "n_waiting") (readPx "parties") := refutedBy readPx_iff me1 cmW
theorem nWaiting_wrong2 : ¬Law (ReadPxAt "n_waiting") (askP "n_waiting") := refutedBy readPx_iff me1 cmW
theorem nWaiting_wrong3 : ¬Law (ReadPxAt "n_waiting") (fun a => passL "OSError" (readPx "n_waiting" a)) := refutedBy readPx_iff me1 (cmW ose)
theorem broken_wrong1 : ¬Law (ReadPxAt "broken") (readPx "parties") := refutedBy readPx_iff me1 cmW
theorem broken_wrong2 : ¬Law (ReadPxAt "broken") (askP "broken") := refutedBy readPx_iff me1 cmW
theorem broken_wrong3 : ¬Law (ReadPxAt "broken") (fun a => andV (.bool false) (readPx "broken" a)) := refutedBy readPx_iff me1 cmW
def ipA : V × V := (me1, .obj 2)
theorem iaddL_wrong1 : ¬Law (InPlaceAt "extend") (inPlace "append") := refutedBy inPlace_iff ipA cmW
/-- The answer of the server is given, so that the name would stand for it then. -/
theorem iaddL_wrong2 : ¬Law (InPlaceAt "extend") (fun a => sendP "extend" (a.1, [a.2])) := refutedBy inPlace_iff ipA cmW
theorem iaddL_wrong3 : ¬Law (InPlaceAt "extend") (fun a => passL "TypeError" (inPlace "extend" a)) := refutedBy inPlace_iff ipA (cmW (err "TypeError"))
theorem imulL_wrong1 : ¬Law (InPlaceAt "__imul__") (inPlace "__mul__") := refutedBy inPlace_iff ipA cmW
theorem imulL_wrong2 : ¬Law (InPlaceAt "__imul__") (fun a => sendP "__imul__" (a.1, [a.2])) := refutedBy inPlace_iff ipA cmW
theorem imulL_wrong3 : ¬Law (InPlaceAt "__imul__") (fun a => passL "TypeError" (inPlace "__imul__" a)) := refutedBy inPlace_iff ipA (cmW (err "TypeError"))
theorem ior_wrong1 : ¬Law (InPlaceAt "__ior__") (inPlace "__or__") := refutedBy inPlace_iff ipA cmW
theorem ior_wrong2 : ¬Law (InPlaceAt "__ior__") (fun a => sendP "__ior__" (a.1, [a.2])) := refutedBy inPlace_iff ipA cmW
theorem ior_wrong3 : ¬Law (InPlaceAt "__ior__") (fun a => passL "TypeError" (inPlace "__ior__" a)) := refutedBy inPlace_iff ipA (cmW (err "TypeError"))
theorem iand_wrong1 : ¬Law (InPlaceAt "__iand__") (inPlace "__ior__") := refutedBy inPlace_iff ipA cmW
theorem iand_wrong2 : ¬Law (InPlaceAt "__iand__") (fun a => sendP "__iand__" (a.1, [a.2])) := refutedBy inPlace_iff ipA cmW
theorem iand_wrong3 : ¬Law (InPlaceAt "__iand__") (fun a => passL "TypeError" (inPlace "__iand__" a)) := refutedBy inPlace_iff ipA (cmW (err "TypeError"))
theorem ixor_wrong1 : ¬Law (InPlaceAt "__ixor__") (inPlace "__ior__") := refutedBy inPlace_iff ipA cmW
theorem ixor_wrong2 : ¬Law (InPlaceAt "__ixor__") (fun a => sendP "__ixor__" (a.1, [a.2])) := refutedBy inPlace_iff ipA cmW
theorem ixor_wrong3 : ¬Law (InPlaceAt "__ixor__") (fun a => passL "TypeError" (inPlace "__ixor__" a)) := refutedBy inPlace_iff ipA (cmW (err "TypeError"))
theorem isub_wrong1 : ¬Law (InPlaceAt "__isub__") (inPlace "__sub__") := refutedBy inPlace_iff ipA cmW
theorem isub_wrong2 : ¬Law (InPlaceAt "__isub__") (fun a => sendP "__isub__" (a.1, [a.2])) := refutedBy inPlace_iff ipA cmW
theorem isub_wrong3 : ¬Law (InPlaceAt "__isub__") (fun a => passL "TypeError" (inPlace "__isub__" a)) := refutedBy inPlace_iff ipA (cmW (err "TypeError"))
theorem setVP_wrong1 : ¬Law SetVPAt (fun a => told (·.take 1) (setVP a)) := refutedBy setVP_iff ipA cmW
theorem setVP_wrong2 : ¬Law SetVPAt (fun a => andV .none (setVP a)) := refutedBy setVP_iff ipA cmW
theorem setVP_wrong3 : ¬Law SetVPAt (fun a => passL "OSError" (setVP a)) := refutedBy setVP_iff ipA (cmW ose)
theorem selfP_wrong1 : ¬Law SelfPAt (fun _ => return .none) := refutedBy selfP_iff me1 cmW
/-- The server is asked for an iterator. -/
theorem selfP_wrong2 : ¬Law SelfPAt (askP "__iter__") := refutedBy selfP_iff me1 cmW
theorem selfP_wrong3 : ¬Law SelfPAt (fun a => do let v ← fn "copy" [a]; return v) := refutedBy selfP_iff me1 cmW
def aqA (b t : Option V := none) : V × Option V × Option V := (me1, b, t)
theorem acquireP_wrong1 : ¬Law AcquirePAt (fun a => acquireP (a.1, some (a.2.1.getD (.bool false)), a.2.2)) := refutedBy acquireP_iff aqA cmW
theorem acquireP_wrong2 : ¬Law AcquirePAt (fun a => acquireP (a.1, a.2.1, none)) := refutedBy acquireP_iff (aqA none (some (.int 5))) cmW
/-- A None goes along, which a Semaphore would take and a Lock not. -/
theorem acquireP_wrong3 : ¬Law AcquirePAt (fun a => sendP "acquire" (a.1, [a.2.1.getD (.bool true), a.2.2.getD .none])) := refutedBy acquireP_iff aqA cmW
theorem acquireP_wrong4 : ¬Law AcquirePAt (fun a => acquireP (a.1, none, a.2.2)) := refutedBy acquireP_iff (aqA (some (.bool false))) cmW
theorem leaveP_wrong1 : ¬Law LeavePAt (fun a => askP "acquire" a.1) := refutedBy leaveP_iff exA cmW
/-- The three arguments go along. -/
theorem leaveP_wrong2 : ¬Law LeavePAt (fun a => sendP "release" (a.1, [a.2.1, a.2.2.1, a.2.2.2])) := refutedBy leaveP_iff exA cmW
theorem leaveP_wrong3 : ¬Law LeavePAt (fun a => andV .none (leaveP a)) := refutedBy leaveP_iff exA cmW
def lpW (r : A := int 5) : World := slW [] [("terminate", [r]), ("close", [r])]
theorem leavePool_wrong1 : ¬Law LeavePoolAt (fun a => do let _ ← me a.1 "close"; return .none) := refutedBy leavePool_iff exA lpW
theorem leavePool_wrong2 : ¬Law LeavePoolAt (fun a => me a.1 "terminate") := refutedBy leavePool_iff exA lpW
theorem leavePool_wrong3 : ¬Law LeavePoolAt (fun a => passL "OSError" (leavePool a)) := refutedBy leavePool_iff exA (lpW ose)
def wfA (t : Option V := none) : V × V × Option V := (me1, mth "pred", t)
def wfW (p : List A := [no, int 7]) (c : List A := [int 10, int 12]) : World := slW [] [("pred", p), ("time.monotonic", c)]
/-- The answer is True and not what the predicate gives. -/
theorem waitForP_wrong1 : ¬Law WaitForPAt (fun a => andV (.bool true) (waitForP a)) := refutedBy waitForP_iff wfA wfW
theorem waitForP_wrong2 : ¬Law WaitForPAt (fun a => waitForP (a.1, a.2.1, none)) := refutedBy waitForP_iff (wfA (some (.int 5))) wfW
/-- The whole time is waited again in each turn. -/
theorem waitForP_wrong3 : ¬Law WaitForPAt (fun a => argM "wait" (fun _ => [.int 5]) (waitForP a)) := refutedBy waitForP_iff (wfA (some (.int 5))) wfW
/-- The predicate is asked once. -/
theorem waitForP_wrong4 : ¬Law WaitForPAt (fun a => app a.2.1) := refutedBy waitForP_iff wfA wfW
theorem waitForP_wrong5 : ¬Law WaitForPAt (fun a => hear "time.monotonic" (int 10) (waitForP a)) := refutedBy waitForP_iff (wfA (some (.int 5))) (wfW [no, no, yes] [int 10, int 15])
def sgA (k : String) : V × V := (me1, st k)
def sgW : World := slW [] [("object.__getattribute__", [.ok (mth "cm")]), ("cm", [int 5])]
/-- Every name is asked of the server. -/
theorem spaceGet_wrong1 : ¬Law SpaceGetAt (fun a => do let m ← fn "object.__getattribute__" [a.1, st "_callmethod"]; app m [st "__getattribute__", V.list [a.2]]) := refutedBy spaceGet_iff (sgA "_id") sgW
theorem spaceGet_wrong2 : ¬Law SpaceGetAt (fun a => fn "object.__getattribute__" [a.1, a.2]) := refutedBy spaceGet_iff (sgA "x") sgW
theorem spaceGet_wrong3 : ¬Law SpaceGetAt (fun a => andV .none (spaceGet a)) := refutedBy spaceGet_iff (sgA "x") sgW
def ssA (k : String) : V × V × V := (me1, st k, .int 7)
theorem spaceSet_wrong1 : ¬Law SpaceSetAt (fun a => do let m ← fn "object.__getattribute__" [a.1, st "_callmethod"]; app m [st "__setattr__", V.list [a.2.1, a.2.2]]) := refutedBy spaceSet_iff (ssA "_id") sgW
theorem spaceSet_wrong2 : ¬Law SpaceSetAt (fun a => fn "object.__setattr__" [a.1, a.2.1, a.2.2]) := refutedBy spaceSet_iff (ssA "x") sgW
theorem spaceSet_wrong3 : ¬Law SpaceSetAt (fun a => spaceSet (a.1, a.2.1, .none)) := refutedBy spaceSet_iff (ssA "x") sgW
theorem spaceDel_wrong1 : ¬Law SpaceDelAt (fun a => do let m ← fn "object.__getattribute__" [a.1, st "_callmethod"]; app m [st "__delattr__", V.list [a.2]]) := refutedBy spaceDel_iff (sgA "_id") sgW
theorem spaceDel_wrong2 : ¬Law SpaceDelAt (fun a => fn "object.__delattr__" [a.1, a.2]) := refutedBy spaceDel_iff (sgA "x") sgW
theorem spaceDel_wrong3 : ¬Law SpaceDelAt spaceGet := refutedBy spaceDel_iff (sgA "x") sgW

/-! ### _SharedMemoryTracker -/
def tkA (l : Option V := none) : V × V × Option V := (me1, st "shm_1", l)
def tkW (l : A := o 41) (d : A := ok) : World := slW [("segment_names", l), ("shared_memory_context_name", txt "shm_1"), ("__class__", o 5), ("__name__", txt "T")] [("getpid", [int 7]), ("shared_memory.SharedMemory", [o 9]), ("remove", [d]), ("[]", [tuple [st "a", st "b"]]), ("destroy_segment", [d]), ("unlink", [d])]
/-- All trackers share one list. -/
theorem trackInit_wrong1 : ¬Law TrackInitAt (fun a => trackInit (a.1, a.2.1, some (a.2.2.getD (cls "segment_names")))) := refutedBy trackInit_iff tkA w0
theorem trackInit_wrong2 : ¬Law TrackInitAt (fun a => trackInit (a.1, a.2.1, none)) := refutedBy trackInit_iff (tkA (some (V.list [st "a"]))) w0
theorem trackInit_wrong3 : ¬Law TrackInitAt (fun a => ns "shared_memory_context_name" (trackInit a)) := refutedBy trackInit_iff tkA w0
theorem trackAdd_wrong1 : ¬Law TrackAddAt (fun a => sk "append" (trackAdd a)) := refutedBy trackAdd_iff (sgA "psm") tkW
theorem trackAdd_wrong2 : ¬Law TrackAddAt (fun a => sk "util.debug" (trackAdd a)) := refutedBy trackAdd_iff (sgA "psm") tkW
/-- The name stands without quotes. -/
theorem trackAdd_wrong3 : ¬Law TrackAddAt (fun a => argF "util.debug" (fun _ => [st "Register segment psm in pid 7"]) (trackAdd a)) := refutedBy trackAdd_iff (sgA "psm") tkW
theorem trackDrop_wrong1 : ¬Law TrackDropAt (fun a => sk "close" (trackDrop a)) := refutedBy trackDrop_iff (sgA "psm") tkW
theorem trackDrop_wrong2 : ¬Law TrackDropAt (fun a => sk "unlink" (trackDrop a)) := refutedBy trackDrop_iff (sgA "psm") tkW
/-- A name that is not in the list is passed over. -/
theorem trackDrop_wrong3 : ¬Law TrackDropAt (fun a => hear "remove" ok (trackDrop a)) := refutedBy trackDrop_iff (sgA "psm") (tkW (d := err "ValueError"))
/-- The list itself is gone through while it gets shorter. -/
theorem trackAll_wrong1 : ¬Law TrackAllAt (fun a => sk "[]" (trackAll a)) := refutedBy trackAll_iff me1 tkW
theorem trackAll_wrong2 : ¬Law TrackAllAt (fun a => hear "destroy_segment" ok (trackAll a)) := refutedBy trackAll_iff me1 (tkW (d := ose))
/-- Only the first block -/
theorem trackAll_wrong3 : ¬Law TrackAllAt (fun a => hear "[]" (tuple [st "a"]) (trackAll a)) := refutedBy trackAll_iff me1 tkW
theorem trackDel_wrong1 : ¬Law TrackDelAt (fun a => sk "unlink" (trackDel a)) := refutedBy trackDel_iff me1 tkW
theorem trackDel_wrong2 : ¬Law TrackDelAt (fun a => passL "OSError" (trackDel a)) := refutedBy trackDel_iff me1 (tkW (d := ose))
theorem trackDel_wrong3 : ¬Law TrackDelAt (fun a => argF "util.debug" (fun _ => [st "Call T.__del__ by pid 7"]) (trackDel a)) := refutedBy trackDel_iff me1 tkW
theorem trackGet_wrong1 : ¬Law TrackGetAt (fun a => do let l ← rd a "segment_names"; let n ← rd a "shared_memory_context_name"; return V.list [l, n]) := refutedBy trackGet_iff me1 tkW
theorem trackGet_wrong2 : ¬Law TrackGetAt (fun a => rd a "segment_names") := refutedBy trackGet_iff me1 tkW
theorem trackGet_wrong3 : ¬Law TrackGetAt (fun a => rd a "__dict__") := refutedBy trackGet_iff me1 tkW
def tsA (v : V := V.list [st "shm_1", V.list []]) : V × V := (me1, v)
def tsW : World := slW [("__init__", .ok (mth "ini"))] []
/-- The state is one argument. -/
theorem trackSet_wrong1 : ¬Law TrackSetAt (fun a => do let f ← rd a.1 "__init__"; let _ ← app f [a.2]; return .none) := refutedBy trackSet_iff tsA tsW
theorem trackSet_wrong2 : ¬Law TrackSetAt (fun a => sk "ini" (trackSet a)) := refutedBy trackSet_iff tsA tsW
theorem trackSet_wrong3 : ¬Law TrackSetAt (fun a => passL "TypeError" (trackSet a)) := refutedBy trackSet_iff (tsA .none) tsW

/-! ### SharedMemoryServer -/
def inA : InitArgs := ⟨me1, [.int 7], [(cs "k", .int 8)]⟩
def srvW (d : A := txt "h") (n : A := txt "posix") : World := slW [("address", d), ("name", n), ("__class__", o 5), ("__name__", txt "M")] [("getpid", [int 7, int 7]), ("os.fsdecode", [txt "@x"]), ("_SharedMemoryTracker", [o 9])]
theorem sharedInit_wrong1 : ¬Law SharedInitAt (fun a => sharedInit { a with kwds := [] }) := refutedBy sharedInit_iff inA srvW
/-- The bytes of the address stand in the name as b'...'. -/
theorem sharedInit_wrong2 : ¬Law SharedInitAt (fun a => sk "os.fsdecode" (sharedInit a)) := refutedBy sharedInit_iff inA (srvW (.ok (bytesV [0, 97])))
theorem sharedInit_wrong3 : ¬Law SharedInitAt (fun a => ns "shared_memory_context" (sharedInit a)) := refutedBy sharedInit_iff inA srvW
theorem sharedInit_wrong4 : ¬Law SharedInitAt (fun a => argF "_SharedMemoryTracker" (fun _ => [st "shm_h"]) (sharedInit a)) := refutedBy sharedInit_iff inA srvW
def scA (k : Names := []) : Create := ⟨me1, .obj 2, st "list", [.int 7], k⟩
def shW2 (p : A := yes) : World := slW [("_shared_memory_proxy", p), ("shared_memory_context", o 9), ("registry", o 41)] [("[]", [tuple [.none, .obj 30]]), ("Server.create", [int 5])]
/-- Every object gets the tracker. -/
theorem sharedCreate_wrong1 : ¬Law SharedCreateAt (fun a => seeA "_shared_memory_proxy" yes (sharedCreate a)) := refutedBy sharedCreate_iff scA (shW2 (err "AttributeError"))
theorem sharedCreate_wrong2 : ¬Law SharedCreateAt (fun a => seeA "_shared_memory_proxy" (err "AttributeError") (sharedCreate a)) := refutedBy sharedCreate_iff scA shW2
theorem sharedCreate_wrong3 : ¬Law SharedCreateAt (fun a => sharedCreate { a with args := [] }) := refutedBy sharedCreate_iff scA shW2
theorem sharedCreate_wrong4 : ¬Law SharedCreateAt (fun a => andV .none (sharedCreate a)) := refutedBy sharedCreate_iff scA shW2
def smW (d : A := ok) : World := slW [("shared_memory_context", o 9), ("segment_names", o 41)] [("unlink", [d]), ("Server.shutdown", [int 5]), ("register_segment", [d]), ("destroy_segment", [d])]
theorem sharedShut_wrong1 : ¬Law SharedShutAt (fun a => sk "unlink" (sharedShut a)) := refutedBy sharedShut_iff ipA smW
theorem sharedShut_wrong2 : ¬Law SharedShutAt (fun a => sk "Server.shutdown" (sharedShut a)) := refutedBy sharedShut_iff ipA smW
/-- The server ends though unlink() failed. -/
theorem sharedShut_wrong3 : ¬Law SharedShutAt (fun a => hear "unlink" ok (sharedShut a)) := refutedBy sharedShut_iff ipA (smW ose)
theorem trackIt_wrong1 : ¬Law TrackItAt releaseIt := refutedBy trackIt_iff gmA smW
/-- The connection takes the place of the name. -/
theorem trackIt_wrong2 : ¬Law TrackItAt (fun a => argM "register_segment" (fun _ => [a.2.1]) (trackIt a)) := refutedBy trackIt_iff gmA smW
theorem trackIt_wrong3 : ¬Law TrackItAt (fun a => passL "OSError" (trackIt a)) := refutedBy trackIt_iff gmA (smW ose)
theorem releaseIt_wrong1 : ¬Law ReleaseItAt trackIt := refutedBy releaseIt_iff gmA smW
theorem releaseIt_wrong2 : ¬Law ReleaseItAt (fun a => argM "destroy_segment" (fun _ => [a.2.1]) (releaseIt a)) := refutedBy releaseIt_iff gmA smW
theorem releaseIt_wrong3 : ¬Law ReleaseItAt (fun a => passL "OSError" (releaseIt a)) := refutedBy releaseIt_iff gmA (smW ose)
theorem listThem_wrong1 : ¬Law ListThemAt (fun a => rd a.1 "shared_memory_context") := refutedBy listThem_iff ipA smW
/-- A copy of the list -/
theorem listThem_wrong2 : ¬Law ListThemAt (fun a => do let x ← rd a.1 "shared_memory_context"; let l ← rd x "segment_names"; fn "list" [l]) := refutedBy listThem_iff ipA smW
theorem listThem_wrong3 : ¬Law ListThemAt (fun a => andV (V.list []) (listThem a)) := refutedBy listThem_iff ipA smW

/-! ### SharedMemoryManager -/
theorem sharedMgrInit_wrong1 : ¬Law SharedMgrInitAt (fun a => sk "resource_tracker.ensure_running" (sharedMgrInit a)) := refutedBy sharedMgrInit_iff inA srvW
/-- The tracker is started on every system. -/
theorem sharedMgrInit_wrong2 : ¬Law SharedMgrInitAt (fun a => do let _ ← fn "import" [st "resource_tracker"]; let _ ← fn "resource_tracker.ensure_running"; sharedMgrEnd a) := refutedBy sharedMgrInit_iff inA (srvW (n := txt "nt"))
theorem sharedMgrInit_wrong3 : ¬Law SharedMgrInitAt (fun a => sharedMgrInit { a with kwds := [] }) := refutedBy sharedMgrInit_iff inA srvW
theorem sharedMgrInit_wrong4 : ¬Law SharedMgrInitAt (fun a => sk "util.debug" (sharedMgrInit a)) := refutedBy sharedMgrInit_iff inA srvW
theorem sharedMgrDel_wrong1 : ¬Law SharedMgrDelAt (fun a => do let _ ← me a "shutdown"; sharedMgrDel a) := refutedBy sharedMgrDel_iff me1 srvW
theorem sharedMgrDel_wrong2 : ¬Law SharedMgrDelAt (fun a => sk "util.debug" (sharedMgrDel a)) := refutedBy sharedMgrDel_iff me1 srvW
theorem sharedMgrDel_wrong3 : ¬Law SharedMgrDelAt (fun a => argF "util.debug" (fun _ => [st "Call M.__del__ in 7"]) (sharedMgrDel a)) := refutedBy sharedMgrDel_iff me1 srvW
/-- The texts of BaseManager -/
theorem sharedServer_wrong1 : ¬Law SharedServerAt getServer := refutedBy sharedServer_iff me1 (stW (int 1))
theorem sharedServer_wrong2 : ¬Law SharedServerAt (fun a => seeA "value" (int 0) (sharedServer a)) := refutedBy sharedServer_iff me1 (stW (int 2))
/-- The same function as the first, for a manager that is not started: the class Server and not the _Server of the manager -/
theorem sharedServer_wrong3 : ¬Law SharedServerAt getServer := refutedBy sharedServer_iff me1 (stW (int 0))
theorem sharedServer_wrong4 : ¬Law SharedServerAt (fun a => argM "_Server" (·.take 3) (sharedServer a)) := refutedBy sharedServer_iff me1 (stW (int 0))
def sbW (d : A := ok) : World := slW [("_Client", .ok (mth "Cl")), ("name", txt "psm"), ("shm", o 32)] [("Cl", [o 20]), ("with", [o 20]), ("shared_memory.SharedMemory", [o 31]), ("shared_memory.ShareableList", [o 31]), ("dispatch", [d])]
def sbA : V × V := (me1, .int 128)
theorem sharedBlock_wrong1 : ¬Law SharedBlockAt (fun a => sk "dispatch" (sharedBlock a)) := refutedBy sharedBlock_iff sbA sbW
/-- A block that the manager does not know of stays behind. -/
theorem sharedBlock_wrong2 : ¬Law SharedBlockAt (fun a => sk "unlink" (sharedBlock a)) := refutedBy sharedBlock_iff sbA (sbW (err "OSError" ["Exception", "BaseException"]))
theorem sharedBlock_wrong3 : ¬Law SharedBlockAt (fun a => nk "shared_memory.SharedMemory" (sharedBlock a)) := refutedBy sharedBlock_iff sbA sbW
theorem sharedBlock_wrong4 : ¬Law SharedBlockAt (fun a => sk "with end" (sharedBlock a)) := refutedBy sharedBlock_iff sbA sbW
theorem sharedList_wrong1 : ¬Law SharedListAt (fun a => sk "dispatch" (sharedList a)) := refutedBy sharedList_iff sbA sbW
theorem sharedList_wrong2 : ¬Law SharedListAt (fun a => sk "unlink" (sharedList a)) := refutedBy sharedList_iff sbA (sbW (err "OSError" ["Exception", "BaseException"]))
/-- The attribute format of the list in the place of shm -/
theorem sharedList_wrong3 : ¬Law SharedListAt (fun a => asA "shm" "format" (sharedList a)) := refutedBy sharedList_iff sbA sbW
theorem sharedList_wrong4 : ¬Law SharedListAt sharedBlock := refutedBy sharedList_iff sbA sbW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs
