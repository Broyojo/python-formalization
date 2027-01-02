import PyLean.TextLibs.Rd.Share
import PyLean.TextLibs.Rd.Reduce
import PyLean.TextLibs.Rs.Rows

/-! The statements of the entries for Lib/multiprocessing/resource_sharer.py and reduction.py, and wrong functions for each row -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs
open PyLean.TextLibs.Bd (T)

def DupLaws : Prop := Law DupInitAt dupInit ∧ Law DupSendAt dupSend ∧ Law DupCloseAt dupClose ∧ Law DupDetachAt dupDetach
theorem dupLaws : DupLaws := ⟨fun _ _ _ _ => dupInit_iff, fun _ _ _ _ => dupSend_iff, fun _ _ _ _ => dupClose_iff, fun _ _ _ _ => dupDetach_iff⟩
def SharerLaws : Prop := Law SharerInitAt sharerInit ∧ Law SharerRegisterAt sharerRegister ∧ Law GetConnectionAt getConnection ∧ Law SharerStopAt sharerStop ∧ Law SharerAfterforkAt sharerAfterfork ∧ Law SharerStartAt sharerStart
theorem sharerLaws : SharerLaws := ⟨fun _ _ _ _ => sharerInit_iff, fun _ _ _ _ => sharerRegister_iff, fun _ _ _ _ => getConnection_iff, fun _ _ _ _ => sharerStop_iff, fun _ _ _ _ => sharerAfterfork_iff, fun _ _ _ _ => sharerStart_iff⟩
def ServeLaw : Prop := Law SharerServeAt sharerServe
theorem serveLaw : ServeLaw := fun _ _ _ _ => sharerServe_iff
def PicklerLaws : Prop := Law PickInitAt pickInit ∧ Law PickRegisterAt pickRegister ∧ Law PickDumpsAt pickDumps ∧ Law DumpFAt dumpF ∧ Law AbstractInitAt abstractInit
theorem picklerLaws : PicklerLaws := ⟨fun _ _ _ _ => pickInit_iff, fun _ _ _ _ => pickRegister_iff, fun _ _ _ _ => pickDumps_iff, fun _ _ _ _ => dumpF_iff, fun _ _ _ _ => abstractInit_iff⟩
def FdLaws : Prop := Law SendfdsAt sendfds ∧ Law RecvfdsAt recvfds ∧ Law SendHandleAt sendHandle ∧ Law RecvHandleAt recvHandle ∧ Law DupFdAt dupFd ∧
  (∀ l : List Int, (∀ i ∈ l, -2147483648 ≤ i ∧ i < 2147483648) → fdsIn (l.flatMap intB) = l) ∧ ∀ t : T, (fdsIn t).length = t.length / 4
theorem fdLaws : FdLaws := ⟨fun _ _ _ _ => sendfds_iff, fun _ _ _ _ => recvfds_iff, fun _ _ _ _ => sendHandle_iff, fun _ _ _ _ => recvHandle_iff, fun _ _ _ _ => dupFd_iff, fun _ => fds_back, fun _ => fds_length⟩
def ReduceLaws : Prop := Law ReduceMethodAt reduceMethod ∧ Law CFAt cF ∧ Law ReduceDescriptorAt reduceDescriptor ∧ Law ReducePartialAt reducePartial ∧ Law RebuildPartialAt rebuildPartial ∧ Law ReduceSocketAt reduceSocket ∧ Law RebuildSocketAt rebuildSocket
theorem reduceLaws : ReduceLaws := ⟨fun _ _ _ _ => reduceMethod_iff, fun _ _ _ _ => cF_iff, fun _ _ _ _ => reduceDescriptor_iff, fun _ _ _ _ => reducePartial_iff, fun _ _ _ _ => rebuildPartial_iff, fun _ _ _ _ => reduceSocket_iff, fun _ _ _ _ => rebuildSocket_iff⟩

/-! ### resource_sharer.py -/
def diW : World := slW [("_id", o 4)] [("os.dup", [int 9]), ("register", [o 6]), ("get_connection", [o 5]), ("with", [o 8]), ("reduction.recv_handle", [int 7])]
/-- The old descriptor is kept. -/
theorem dupInit_wrong1 : ¬Law DupInitAt (fun a => sk "os.dup" (dupInit a)) := refutedBy dupInit_iff (me1, .int 3) diW
/-- The functions change places. -/
theorem dupInit_wrong2 : ¬Law DupInitAt (fun a => argM "register" List.reverse (dupInit a)) := refutedBy dupInit_iff (me1, .int 3) diW
theorem dupInit_wrong3 : ¬Law DupInitAt (fun a => ns "_id" (dupInit a)) := refutedBy dupInit_iff (me1, .int 3) diW
theorem dupInit_wrong4 : ¬Law DupInitAt (fun a => argM "register" (fun _ => [V.list [cls "DupFd.send", a.2], V.list [cls "DupFd.close", a.2]]) (dupInit a)) := refutedBy dupInit_iff (me1, .int 3) diW
theorem dupSend_wrong1 : ¬Law DupSendAt (fun a => dupSend (a.2.1, a.1, a.2.2)) := refutedBy dupSend_iff (.int 9, .obj 2, .int 77) diW
theorem dupSend_wrong2 : ¬Law DupSendAt (fun a => fn "reduction.send_handle" [a.2.1, a.1, a.2.2]) := refutedBy dupSend_iff (.int 9, .obj 2, .int 77) (slW [] [("reduction.send_handle", [int 1])])
theorem dupSend_wrong3 : ¬Law DupSendAt (fun a => argF "reduction.send_handle" (·.take 2) (dupSend a)) := refutedBy dupSend_iff (.int 9, .obj 2, .int 77) diW
theorem dupClose_wrong1 : ¬Law DupCloseAt (fun a => sk "os.close" (dupClose a)) := refutedBy dupClose_iff (.int 9) diW
theorem dupClose_wrong2 : ¬Law DupCloseAt (fun a => passL "OSError" (dupClose a)) := refutedBy dupClose_iff (.int 9) (slW [] [("os.close", [ose])])
theorem dupClose_wrong3 : ¬Law DupCloseAt (fun a => fn "os.close" [a]) := refutedBy dupClose_iff (.int 9) (slW [] [("os.close", [int 1])])
/-- The connection stays open. -/
theorem dupDetach_wrong1 : ¬Law DupDetachAt (fun a => sk "with end" (dupDetach a)) := refutedBy dupDetach_iff me1 diW
/-- What get_connection() gave is read, not what its __enter__() gave. -/
theorem dupDetach_wrong2 : ¬Law DupDetachAt (fun a => argF "reduction.recv_handle" (fun _ => [.obj 5]) (dupDetach a)) := refutedBy dupDetach_iff me1 diW
theorem dupDetach_wrong3 : ¬Law DupDetachAt (fun a => andV .none (dupDetach a)) := refutedBy dupDetach_iff me1 diW

theorem sharerInit_wrong1 : ¬Law SharerInitAt (fun a => setTo "_key" (.int 1) (sharerInit a)) := refutedBy sharerInit_iff me1 (slW [])
/-- A dict that is there before -/
theorem sharerInit_wrong2 : ¬Law SharerInitAt (fun a => setTo "_cache" (.dict .nil) (sharerInit a)) := refutedBy sharerInit_iff me1 (slW [])
theorem sharerInit_wrong3 : ¬Law SharerInitAt (fun a => sk "util.register_after_fork" (sharerInit a)) := refutedBy sharerInit_iff me1 (slW [])
theorem sharerInit_wrong4 : ¬Law SharerInitAt (fun a => ns "_thread" (sharerInit a)) := refutedBy sharerInit_iff me1 (slW [])
def shW (d : A := .ok .none) (b : A := no) (e : A := ok) (l : A := o 7) : World := slW [("_address", d), ("_key", int 4), ("_cache", o 3), ("_listener", l), ("_thread", o 6), ("_lock", o 2)] [("items", [tuple [V.list [.int 1, V.list [mth "s", mth "c"]]]]), ("is_alive", [b]), ("c", [e]), ("process.current_process", [o 11]), ("Client", [o 12])]
def rgV : V × V × V := (.obj 1, mth "s", mth "c")
/-- The thread is not started. -/
theorem sharerRegister_wrong1 : ¬Law SharerRegisterAt (fun a => sk "_start" (sharerRegister a)) := refutedBy sharerRegister_iff rgV shW
theorem sharerRegister_wrong2 : ¬Law SharerRegisterAt (fun a => sharerRegister (a.1, a.2.2, a.2.1)) := refutedBy sharerRegister_iff rgV shW
theorem sharerRegister_wrong3 : ¬Law SharerRegisterAt (fun a => ns "_key" (sharerRegister a)) := refutedBy sharerRegister_iff rgV shW
theorem sharerRegister_wrong4 : ¬Law SharerRegisterAt (fun a => do let v ← sharerRegister a; return V.list [nthV (v.members.getD []) 1, nthV (v.members.getD []) 0]) := refutedBy sharerRegister_iff rgV shW
def idV : V := V.list [st "/a", .int 5]
/-- Without the key of authentication -/
theorem getConnection_wrong1 : ¬Law GetConnectionAt (fun a => post (noKw "Client") (getConnection a)) := refutedBy getConnection_iff idV shW
theorem getConnection_wrong2 : ¬Law GetConnectionAt (fun a => sk "send" (getConnection a)) := refutedBy getConnection_iff idV shW
theorem getConnection_wrong3 : ¬Law GetConnectionAt (fun a => argM "send" (fun _ => [.int 5]) (getConnection a)) := refutedBy getConnection_iff idV shW
theorem getConnection_wrong4 : ¬Law GetConnectionAt (fun a => andV .none (getConnection a)) := refutedBy getConnection_iff idV shW
def spA : V × Option V := (.obj 1, some (.int 5))
def spW (b : A := no) (e : A := ok) : World := shW (txt "/a") b e
/-- The thread is waited for without a limit. -/
theorem sharerStop_wrong1 : ¬Law SharerStopAt (fun a => sharerStop (a.1, none)) := refutedBy sharerStop_iff spA spW
/-- The functions `close` are not called. -/
theorem sharerStop_wrong2 : ¬Law SharerStopAt (fun a => sk "c" (sharerStop a)) := refutedBy sharerStop_iff spA spW
/-- The function `send` is called in their place. -/
theorem sharerStop_wrong3 : ¬Law SharerStopAt (fun a => post (reArg "()" fun l => if l = [mth "c"] then [mth "s"] else l) (sharerStop a)) := refutedBy sharerStop_iff spA spW
theorem sharerStop_wrong4 : ¬Law SharerStopAt (fun a => ns "_address" (sharerStop a)) := refutedBy sharerStop_iff spA spW
/-- A thread that is still alive is not warned about. -/
theorem sharerStop_wrong5 : ¬Law SharerStopAt (fun a => sk "util.sub_warning" (sharerStop a)) := refutedBy sharerStop_iff spA (spW yes)
/-- Without an address there is a connection too. -/
theorem sharerStop_wrong6 : ¬Law SharerStopAt (fun a => seeA "_address" (txt "/a") (sharerStop a)) := refutedBy sharerStop_iff spA shW
theorem sharerAfterfork_wrong1 : ¬Law SharerAfterforkAt (fun a => sk "_at_fork_reinit" (sharerAfterfork a)) := refutedBy sharerAfterfork_iff me1 spW
theorem sharerAfterfork_wrong2 : ¬Law SharerAfterforkAt (fun a => sk "clear" (sharerAfterfork a)) := refutedBy sharerAfterfork_iff me1 spW
/-- close() of None -/
theorem sharerAfterfork_wrong3 : ¬Law SharerAfterforkAt (fun a => seeA "_listener" (o 7) (sharerAfterfork a)) := refutedBy sharerAfterfork_iff me1 (shW (l := .ok .none))
/-- An OSError of a close() is dropped. -/
theorem sharerAfterfork_wrong4 : ¬Law SharerAfterforkAt (fun a => passL "OSError" (sharerAfterfork a)) := refutedBy sharerAfterfork_iff me1 (spW no ose)
/-- A world where the listener is None at first and then the object 7 -/
def srW (l : A := .ok .none) : World := ⟨fun c s => if isAttr "_listener" c = true ∧ c.fn = cs "getattr" ∧ s.log ≠ [] then (.ok (.obj 7), s.attrs) else (slW [("_listener", l), ("authkey", txt "k"), ("address", txt "/a"), ("_serve", .ok (mth "_serve"))] [("Listener", [o 7]), ("threading.Thread", [o 8]), ("process.current_process", [o 11])]).run c s, fun _ _ => ([], none)⟩
/-- A second listener is made. -/
theorem sharerStart_wrong1 : ¬Law SharerStartAt (fun a => seeA "_listener" (.ok .none) (sharerStart a)) := refutedBy sharerStart_iff me1 (srW (o 5))
/-- The thread keeps the process alive. -/
theorem sharerStart_wrong2 : ¬Law SharerStartAt (fun a => ns "daemon" (sharerStart a)) := refutedBy sharerStart_iff me1 srW
theorem sharerStart_wrong3 : ¬Law SharerStartAt (fun a => sk "start" (sharerStart a)) := refutedBy sharerStart_iff me1 srW
/-- With the backlog 1 -/
theorem sharerStart_wrong4 : ¬Law SharerStartAt (fun a => post (altered fun c => if c.fn = cs "Listener" then { c with kw := c.kw.map fun p => if p.1 = cs "backlog" then (p.1, .int 1) else p } else c) (sharerStart a)) := refutedBy sharerStart_iff me1 srW
def svA : Bool × V := (true, .obj 1)
def svW (m : List A := [.ok .none]) (f : A := ok) (x : A := no) (g : A := ok) : World := slW [("_listener", o 7), ("_cache", o 3)] [("accept", [o 5]), ("with", [o 6]), ("recv", m), ("pop", [tuple [mth "s", mth "c"]]), ("s", [f]), ("c", [g]), ("util.is_exiting", [x])]
def msg1 : List A := [tuple [.int 1, .int 77], .ok .none]
theorem sharerServe_wrong1 : ¬Law SharerServeAt (fun a => sharerServe (false, a.2)) := refutedBy sharerServe_iff svA svW
/-- One connection is served, not all. -/
theorem sharerServe_wrong2 : ¬Law SharerServeAt (fun a => hear "recv" (.ok .none) (sharerServe a)) := refutedBy sharerServe_iff svA (svW msg1)
/-- The function `close` is not called behind an exception of `send`. -/
theorem sharerServe_wrong3 : ¬Law SharerServeAt (fun a => sk "c" (sharerServe a)) := refutedBy sharerServe_iff svA (svW msg1 ose)
/-- An exception ends the thread. -/
theorem sharerServe_wrong4 : ¬Law SharerServeAt (fun a => do let _ ← hear "s" ok (sharerServe a); fail (builtinX "OSError" [] (cs "x"))) := refutedBy sharerServe_iff svA (svW msg1 ose)
/-- An exception is reported while the interpreter ends, too. -/
theorem sharerServe_wrong5 : ¬Law SharerServeAt (fun a => hear "util.is_exiting" no (sharerServe a)) := refutedBy sharerServe_iff svA (svW msg1 ose yes)
/-- The function stays in the cache. -/
theorem sharerServe_wrong6 : ¬Law SharerServeAt (fun a => asA "pop" "get" (sharerServe a)) := refutedBy sharerServe_iff svA (svW msg1)

/-! ### ForkingPickler, dump, AbstractReducer -/
def piW : World := slW [("_copyreg_dispatch_table", o 5), ("dispatch_table", o 6), ("_extra_reducers", o 7)] [("copy", [o 8]), ("io.BytesIO", [o 9]), ("getbuffer", [o 10]), ("ForkingPickler", [o 12]), ("K", [o 13])]
def piA : V × List V := (.obj 1, [.obj 2, .int 5])
/-- The table of copyreg itself is changed. -/
theorem pickInit_wrong1 : ¬Law PickInitAt (fun a => sk "copy" (pickInit a)) := refutedBy pickInit_iff piA piW
theorem pickInit_wrong2 : ¬Law PickInitAt (fun a => pickInit (a.1, a.2.take 1)) := refutedBy pickInit_iff piA piW
theorem pickInit_wrong3 : ¬Law PickInitAt (fun a => sk "update" (pickInit a)) := refutedBy pickInit_iff piA piW
theorem pickRegister_wrong1 : ¬Law PickRegisterAt (fun a => pickRegister (a.1, a.2.2, a.2.1)) := refutedBy pickRegister_iff (.obj 1, .obj 2, .obj 3) piW
theorem pickRegister_wrong2 : ¬Law PickRegisterAt (fun a => asA "_extra_reducers" "dispatch_table" (pickRegister a)) := refutedBy pickRegister_iff (.obj 1, .obj 2, .obj 3) piW
theorem pickRegister_wrong3 : ¬Law PickRegisterAt (fun a => do let _ ← pickRegister a; return a.2.2) := refutedBy pickRegister_iff (.obj 1, .obj 2, .obj 3) piW
def pdA (p : Option V := none) : V × V × Option V := (mth "K", .obj 2, p)
theorem pickDumps_wrong1 : ¬Law PickDumpsAt (fun a => pickDumps (a.1, a.2.1, none)) := refutedBy pickDumps_iff (pdA (some (.int 2))) piW
/-- The newest protocol by default -/
theorem pickDumps_wrong2 : ¬Law PickDumpsAt (fun a => pickDumps (a.1, a.2.1, some (a.2.2.getD (.int 5)))) := refutedBy pickDumps_iff pdA piW
/-- What is dumped as bytes, no memoryview -/
theorem pickDumps_wrong3 : ¬Law PickDumpsAt (fun a => asA "getbuffer" "getvalue" (pickDumps a)) := refutedBy pickDumps_iff pdA piW
theorem dumpF_wrong1 : ¬Law DumpFAt (fun a => dumpF (a.1, a.2.1, none)) := refutedBy dumpF_iff (.obj 1, .obj 2, some (.int 2)) piW
theorem dumpF_wrong2 : ¬Law DumpFAt (fun a => dumpF (a.1, a.2.1, some (a.2.2.getD (.int 5)))) := refutedBy dumpF_iff (.obj 1, .obj 2, none) piW
theorem dumpF_wrong3 : ¬Law DumpFAt (fun a => dumpF (a.2.1, a.1, a.2.2)) := refutedBy dumpF_iff (.obj 1, .obj 2, none) piW
theorem abstractInit_wrong1 : ¬Law AbstractInitAt (fun _ => return .none) := refutedBy abstractInit_iff piA piW
/-- The two kinds of descriptors are reduced as methods. -/
theorem abstractInit_wrong2 : ¬Law AbstractInitAt (fun a => argF "register" (fun l => if nthV l 1 = cls "_reduce_method_descriptor" then [nthV l 0, cls "_reduce_method"] else l) (abstractInit a)) := refutedBy abstractInit_iff piA piW
theorem abstractInit_wrong3 : ¬Law AbstractInitAt (fun a => passL "TypeError" (abstractInit a)) := refutedBy abstractInit_iff piA (slW [] [("register", [err "TypeError"])])

/-! ### Descriptors over a socket -/
def b8 (l : List Int) : V := bytesV (l.flatMap intB)
def anc (t : V) (k : Int := 1) : V := V.list [V.list [.int 1, .int k, t]]
def sfW (r : A := .ok (bytesV [65])) (n : Int := 2) : World := slW [] [("array.array", [o 5]), ("len", [int n]), ("recv", [r])]
def sfA : V × V := (.obj 1, V.list [.int 3, .int 4])
/-- The answer is not looked at. -/
theorem sendfds_wrong1 : ¬Law SendfdsAt (fun a => hear "recv" (.ok (bytesV [65])) (sendfds a)) := refutedBy sendfds_iff sfA (sfW (.ok (bytesV [])))
/-- The number of the descriptors is not sent. -/
theorem sendfds_wrong2 : ¬Law SendfdsAt (fun a => hear "len" (int 0) (sendfds a)) := refutedBy sendfds_iff sfA sfW
/-- An array of shorts -/
theorem sendfds_wrong3 : ¬Law SendfdsAt (fun a => argF "array.array" (fun l => [st "h", nthV l 1]) (sendfds a)) := refutedBy sendfds_iff sfA sfW
/-- The number itself is the byte: ValueError for 256 descriptors -/
theorem sendfds_wrong4 : ¬Law SendfdsAt (fun a => do let _ ← sendfds a; fail (builtinX "ValueError" [] (cs "bytes must be in range(0, 256)"))) := refutedBy sendfds_iff sfA (sfW (n := 256))
def rvW (m : V) (l : V) (sd : A := ok) : World := slW [] [("socket.CMSG_SPACE", [int 24]), ("recvmsg", [tuple [m, l, .int 0, .none]]), ("send", [sd])]
def rvA : V × V := (.obj 1, .int 2)
def twoW (sd : A := ok) : World := rvW (bytesV [2]) (anc (b8 [3, 4])) sd
/-- One descriptor of two -/
theorem recvfds_wrong1 : ¬Law RecvfdsAt (fun a => do let v ← recvfds a; return V.list ((v.members.getD []).take 1)) := refutedBy recvfds_iff rvA twoW
/-- There is no answer to the sender. -/
theorem recvfds_wrong2 : ¬Law RecvfdsAt (fun a => sk "send" (recvfds a)) := refutedBy recvfds_iff rvA twoW
/-- The space for one byte each -/
theorem recvfds_wrong3 : ¬Law RecvfdsAt (fun a => argF "socket.CMSG_SPACE" (fun _ => [a.2]) (recvfds a)) := refutedBy recvfds_iff rvA twoW
/-- The end of the stream gives an empty list. -/
theorem recvfds_wrong4 : ¬Law RecvfdsAt (fun a => do match ← tryL (recvfds a) ["EOFError"] with | .inl _ => return V.list [] | .inr v => return v) := refutedBy recvfds_iff rvA (rvW (bytesV []) (V.list []))
/-- Extra data of another kind are taken for descriptors. -/
theorem recvfds_wrong5 : ¬Law RecvfdsAt (fun a => hear "recvmsg" (tuple [bytesV [1], anc (b8 [3]), .int 0, .none]) (recvfds a)) := refutedBy recvfds_iff rvA (rvW (bytesV [1]) (anc (b8 [3]) 2))
/-- A wrong number of descriptors is not seen. -/
theorem recvfds_wrong6 : ¬Law RecvfdsAt (fun a => andV (V.list [.int 3]) (passL "AssertionError" (recvfds a))) := refutedBy recvfds_iff rvA (rvW (bytesV [2]) (anc (b8 [3])))
/-- The ValueError of a length that is no multiple of 4 goes on. -/
theorem recvfds_wrong7 : ¬Law RecvfdsAt (fun a => do match ← tryL (recvfds a) ["RuntimeError"] with | .inl _ => fail (builtinX "ValueError" [] []) | .inr v => return v) := refutedBy recvfds_iff rvA (rvW (bytesV [1]) (anc (bytesV [1, 2, 3])))
def hdW : World := slW [] [("fileno", [int 5]), ("socket.fromfd", [o 6]), ("with", [o 8]), ("recvfds", [tuple [.int 9, .int 10]])]
def hdA : V × V × V := (.obj 1, .int 3, .int 77)
theorem sendHandle_wrong1 : ¬Law SendHandleAt (fun a => argF "sendfds" (fun l => [nthV l 0, a.2.1]) (sendHandle a)) := refutedBy sendHandle_iff hdA hdW
/-- The process is sent, not the descriptor. -/
theorem sendHandle_wrong2 : ¬Law SendHandleAt (fun a => sendHandle (a.1, a.2.2, a.2.1)) := refutedBy sendHandle_iff hdA hdW
theorem sendHandle_wrong3 : ¬Law SendHandleAt (fun a => sk "with end" (sendHandle a)) := refutedBy sendHandle_iff hdA hdW
/-- The list, not its first member -/
theorem recvHandle_wrong1 : ¬Law RecvHandleAt (fun a => andV (V.list [.int 9, .int 10]) (recvHandle a)) := refutedBy recvHandle_iff me1 hdW
theorem recvHandle_wrong2 : ¬Law RecvHandleAt (fun a => argF "recvfds" (fun l => [nthV l 0, .int 2]) (recvHandle a)) := refutedBy recvHandle_iff me1 hdW
theorem recvHandle_wrong3 : ¬Law RecvHandleAt (fun a => sk "with end" (recvHandle a)) := refutedBy recvHandle_iff me1 hdW
def dfW (p : A := o 4) : World := slW [] [("context.get_spawning_popen", [p]), ("duplicate_for_child", [int 6]), ("DupFd", [o 7])]
def dfA (h : Bool := true) : Bool × V := (h, .int 5)
/-- The descriptor is not made known to the child. -/
theorem dupFd_wrong1 : ¬Law DupFdAt (fun a => sk "duplicate_for_child" (dupFd a)) := refutedBy dupFd_iff dfA dfW
theorem dupFd_wrong2 : ¬Law DupFdAt (fun a => hear "context.get_spawning_popen" (.ok .none) (dupFd a)) := refutedBy dupFd_iff dfA dfW
theorem dupFd_wrong3 : ¬Law DupFdAt (fun a => dupFd (true, a.2)) := refutedBy dupFd_iff (dfA false) (dfW (.ok .none))

/-! ### The functions that reduce objects -/
def rmW (f : A := o 4) (k : A := .ok .none) : World := slW [("__self__", f), ("__class__", o 5), ("__func__", o 6), ("__name__", txt "f"), ("__objclass__", o 7), ("func", o 8), ("args", tuple [.int 1]), ("keywords", k), ("family", int 1), ("type", int 2), ("proto", int 0)] [("fileno", [int 5]), ("DupFd", [o 9]), ("detach", [int 6]), ("socket.socket", [o 10])]
/-- The class in every case -/
theorem reduceMethod_wrong1 : ¬Law ReduceMethodAt (fun a => seeA "__self__" (.ok .none) (reduceMethod a)) := refutedBy reduceMethod_iff me1 rmW
/-- None in the place of the class -/
theorem reduceMethod_wrong2 : ¬Law ReduceMethodAt (fun m => do let _ ← reduceMethod m; return V.list [cls "getattr", V.list [.none, st "f"]]) := refutedBy reduceMethod_iff me1 (rmW (.ok .none))
/-- The function itself, not its name -/
theorem reduceMethod_wrong3 : ¬Law ReduceMethodAt (fun a => sk "__name__" (reduceMethod a)) := refutedBy reduceMethod_iff me1 rmW
theorem cF_wrong1 : ¬Law CFAt (fun a => return a) := refutedBy cF_iff me1 rmW
theorem cF_wrong2 : ¬Law CFAt (fun _ => fail (builtinX "NotImplementedError" [] [])) := refutedBy cF_iff me1 rmW
theorem cF_wrong3 : ¬Law CFAt (fun a => do let _ ← rd a "f"; return .none) := refutedBy cF_iff me1 rmW
theorem reduceDescriptor_wrong1 : ¬Law ReduceDescriptorAt (fun a => asA "__objclass__" "__class__" (reduceDescriptor a)) := refutedBy reduceDescriptor_iff me1 rmW
theorem reduceDescriptor_wrong2 : ¬Law ReduceDescriptorAt (fun a => asA "__name__" "__qualname__" (reduceDescriptor a)) := refutedBy reduceDescriptor_iff me1 rmW
theorem reduceDescriptor_wrong3 : ¬Law ReduceDescriptorAt reduceMethod := refutedBy reduceDescriptor_iff me1 rmW
/-- None stays the keywords. -/
theorem reducePartial_wrong1 : ¬Law ReducePartialAt (fun p => do let _ ← reducePartial p; return V.list [cls "_rebuild_partial", V.list [.obj 8, V.list [.int 1], .none]]) := refutedBy reducePartial_iff me1 rmW
theorem reducePartial_wrong2 : ¬Law ReducePartialAt (fun a => seeA "keywords" (.ok .none) (reducePartial a)) := refutedBy reducePartial_iff me1 (rmW (k := o 3))
theorem reducePartial_wrong3 : ¬Law ReducePartialAt (fun p => do let v ← reducePartial p; return V.list [cls "functools.partial", nthV (v.members.getD []) 1]) := refutedBy reducePartial_iff me1 rmW
/-- One dict {} for all calls -/
theorem reducePartial_wrong4 : ¬Law ReducePartialAt (fun p => do let _ ← reducePartial p; return V.list [cls "_rebuild_partial", V.list [.obj 8, V.list [.int 1], V.dict .nil]]) := refutedBy reducePartial_iff me1 rmW
def rpA : V × V × V := (.obj 8, V.list [.int 1], .dict (V.list [V.list [st "a", .int 2]]))
theorem rebuildPartial_wrong1 : ¬Law RebuildPartialAt (fun a => rebuildPartial (a.1, a.2.1, .dict .nil)) := refutedBy rebuildPartial_iff rpA rmW
theorem rebuildPartial_wrong2 : ¬Law RebuildPartialAt (fun a => rebuildPartial (a.1, V.list [a.2.1], a.2.2)) := refutedBy rebuildPartial_iff rpA rmW
/-- The function is called. -/
theorem rebuildPartial_wrong3 : ¬Law RebuildPartialAt (fun a => starPre a.1 [] a.2.1 a.2.2 []) := refutedBy rebuildPartial_iff rpA rmW
/-- args is not asked for its length. -/
theorem rebuildPartial_wrong4 : ¬Law RebuildPartialAt (fun a => sk "len" (rebuildPartial a)) := refutedBy rebuildPartial_iff (.obj 5, .obj 8, .dict .nil) (slW [] [("iter", [o 9]), ("next", [oops "StopIteration"])])
/-- The descriptor as it is -/
theorem reduceSocket_wrong1 : ¬Law ReduceSocketAt (fun a => sk "DupFd" (reduceSocket a)) := refutedBy reduceSocket_iff me1 rmW
theorem reduceSocket_wrong2 : ¬Law ReduceSocketAt (fun a => asA "proto" "type" (reduceSocket a)) := refutedBy reduceSocket_iff me1 rmW
theorem reduceSocket_wrong3 : ¬Law ReduceSocketAt (fun p => do let v ← reduceSocket p; return V.list [cls "socket.socket", nthV (v.members.getD []) 1]) := refutedBy reduceSocket_iff me1 rmW
def rsA : V × V × V × V := (.obj 1, .int 1, .int 2, .int 0)
theorem rebuildSocket_wrong1 : ¬Law RebuildSocketAt (fun a => post (noKw "socket.socket") (rebuildSocket a)) := refutedBy rebuildSocket_iff rsA rmW
theorem rebuildSocket_wrong2 : ¬Law RebuildSocketAt (fun a => rebuildSocket (a.1, a.2.2.1, a.2.1, a.2.2.2)) := refutedBy rebuildSocket_iff rsA rmW
theorem rebuildSocket_wrong3 : ¬Law RebuildSocketAt (fun a => sk "detach" (rebuildSocket a)) := refutedBy rebuildSocket_iff rsA rmW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd
