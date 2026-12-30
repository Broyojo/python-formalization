import PyLean.TextLibs.Rd.Base

/-! Lib/multiprocessing/reduction.py:38-60, 142-281, CPython 3.15.2: ForkingPickler, the sending of descriptors over a socket, and the functions that reduce objects -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs
open PyLean.TextLibs.Bd (T)
open PyLean.Binary64 (F64)

/-- ForkingPickler.__init__ (:38-41); a is self and args. -/
def pickInit (a : V × List V) : L V := do let _ ← fn "super().__init__" a.2 []; let t ← rd a.1 "_copyreg_dispatch_table"; let t ← me t "copy" [] []; let _ ← sets a.1 "dispatch_table" t; let t ← rd a.1 "dispatch_table"; let f ← rd t "update"; let x ← rd a.1 "_extra_reducers"; let _ ← app f [x] []; return V.none
def PickInitAt (a : V × List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "super().__init__" a.2 s []) y fun _ s => ReadP a.1 "_copyreg_dispatch_table" w s y fun t s => MethK t "copy" [] [] w s y fun t s => Put a.1 "dispatch_table" t w s y fun s => ReadP a.1 "dispatch_table" w s y fun t s => ReadP t "update" w s y fun f s => ReadP a.1 "_extra_reducers" w s y fun x s => Called f [x] [] w s y fun _ s => y = (.ok V.none, s)
theorem pickInit_iff {a w s y} : PickInitAt a w s y ↔ Gives (pickInit a) w s y := by unfold PickInitAt pickInit; cz

/-- ForkingPickler.register (:44-46), a class method; a is cls, type and reduce. -/
def pickRegister (a : V × V × V) : L V := do let d ← rd a.1 "_extra_reducers"; let _ ← lift (itemSet d a.2.1 a.2.2); return V.none
def PickRegisterAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := ReadP a.1 "_extra_reducers" w s y fun d s => ItemSet d a.2.1 a.2.2 w s y fun s => y = (.ok V.none, s)
theorem pickRegister_iff {a w s y} : PickRegisterAt a w s y ↔ Gives (pickRegister a) w s y := by unfold PickRegisterAt pickRegister; cz

/-- ForkingPickler.dumps (:49-52), a class method; a is cls, obj and protocol. -/
def pickDumps (a : V × V × Option V) : L V := do let t := dflt a.2.2 .none; let b ← fn "io.BytesIO" [] []; let p ← app a.1 [b, t] []; let _ ← me p "dump" [a.2.1] []; let v ← me b "getbuffer" [] []; return v
def PickDumpsAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2.2 .none t → On (w.ask "io.BytesIO" [] s []) y fun b s => Called a.1 [b, t] [] w s y fun p s => MethK p "dump" [a.2.1] [] w s y fun _ s => MethK b "getbuffer" [] [] w s y fun v s => y = (.ok v, s)
theorem pickDumps_iff {a w s y} : PickDumpsAt a w s y ↔ Gives (pickDumps a) w s y := by unfold PickDumpsAt pickDumps; rw [one_iff fun _ => arg_iff]; cz

/-- dump (:58-60); a is obj, file and protocol. -/
def dumpF (a : V × V × Option V) : L V := do let t := dflt a.2.2 .none; let p ← fn "ForkingPickler" [a.2.1, t] []; let _ ← me p "dump" [a.1] []; return V.none
def DumpFAt (a : V × V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2.2 .none t → On (w.ask "ForkingPickler" [a.2.1, t] s []) y fun p s => MethK p "dump" [a.1] [] w s y fun _ s => y = (.ok V.none, s)
theorem dumpF_iff {a w s y} : DumpFAt a w s y ↔ Gives (dumpF a) w s y := by unfold DumpFAt dumpF; rw [one_iff fun _ => arg_iff]; cz

/-- sendfds (:142-148); a is sock and fds. SOL_SOCKET and SCM_RIGHTS are 1 on Linux. -/
def sendfds (a : V × V) : L V := do let f ← fn "array.array" [st "i", a.2] []; let n ← lift (lenZ f); let g ← rd a.1 "sendmsg"; let m ← lift (newM 0 (V.list [bytesV [n.toNat % 256]])); let x ← lift (newM 1 (V.list [V.list [.int 1, .int 1, f]])); let _ ← app g [m, x] []; let r ← me a.1 "recv" [.int 1] []; if isObj r = true then do let b ← fn "!=" [r, bytesV [65]] []; do if (← is b) = true then fail (builtinX "RuntimeError" [] (cs "did not receive acknowledgement of fd")) else return V.none else if rawIn r = some [65] then return V.none else fail (builtinX "RuntimeError" [] (cs "did not receive acknowledgement of fd"))
def SendfdsAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "array.array" [st "i", a.2] s []) y fun f s => LenZ f w s y fun n s => ReadP a.1 "sendmsg" w s y fun g s => NewAt 0 (V.list [bytesV [n.toNat % 256]]) s y fun m s => NewAt 1 (V.list [V.list [.int 1, .int 1, f]]) s y fun x s => Called g [m, x] [] w s y fun _ s => MethK a.1 "recv" [.int 1] [] w s y fun r s => (isObj r = true → On (w.ask "!=" [r, bytesV [65]] s []) y fun b s => Truth b w s y fun b9 s => (b9 = true → y = (.error (builtinX "RuntimeError" [] (cs "did not receive acknowledgement of fd")), s)) ∧ (¬b9 = true → y = (.ok V.none, s))) ∧ (¬(isObj r = true) → (rawIn r = some [65] → y = (.ok V.none, s)) ∧ (¬(rawIn r = some [65]) → y = (.error (builtinX "RuntimeError" [] (cs "did not receive acknowledgement of fd")), s)))
theorem sendfds_iff {a w s y} : SendfdsAt a w s y ↔ Gives (sendfds a) w s y := by unfold SendfdsAt sendfds; cz

/-- The descriptors in the data of the one item (:168-176); a is msg and cmsg_data. -/
def readFds (a : T × V) : L (Option V) := do let t ← lift (bytesM a.2); if t.length % 4 = 0 then match a.1 with | [] => fail (builtinX "IndexError" ["LookupError"] (cs "index out of range")) | m :: _ => if (fdsIn t).length % 256 = m then do let v ← lift (newM 0 (V.list ((fdsIn t).map .int))); return some v else fail (builtinX "AssertionError" [] (cs "Len is " ++ (Bd.num (fdsIn t).length ++ (cs " but msg[0] is " ++ Bd.num m)))) else fail (builtinX "ValueError" [] ([]))
def ReadFdsAt (a : T × V) (w : World) (s : S) (y : R (Option V)) : Prop := BytesAt a.2 s y fun t s => (t.length % 4 = 0 → (a.1 = [] → y = (.error (builtinX "IndexError" ["LookupError"] (cs "index out of range")), s)) ∧ ∀ m l, a.1 = m :: l → ((fdsIn t).length % 256 = m → NewIs (V.list ((fdsIn t).map .int)) s y fun v s => y = (.ok (some v), s)) ∧ (¬(fdsIn t).length % 256 = m → y = (.error (builtinX "AssertionError" [] (cs "Len is " ++ (Bd.num (fdsIn t).length ++ (cs " but msg[0] is " ++ Bd.num m)))), s))) ∧ (¬(t.length % 4 = 0) → y = (.error (builtinX "ValueError" [] ([])), s))
theorem readFds_iff {a w s y} : ReadFdsAt a w s y ↔ Gives (readFds a) w s y := by
  unfold ReadFdsAt readFds; refine step_iff (fun _ h => bytes_iff h) fun t s => gives_if ?_ gives_raise
  cases a.1 with
  | nil => exact Iff.trans ⟨fun g => g.1 rfl, fun g => ⟨fun _ => g, nofun⟩⟩ gives_raise
  | cons m l => exact Iff.trans ⟨fun g => g.2 m l rfl, fun g => ⟨nofun, fun _ _ e => by cases e; exact g⟩⟩ (gives_if (step_iff (fun _ h => newIs_iff h) fun _ _ => gives_pure) gives_raise)

/-- The one item of the extra data (:165-176): None when it is of another kind; a is msg and the item. -/
def itemFds (a : T × V) : L (Option V) := do let c ← unpackL 3 a.2; let b ← lift (eqM (c.getD 0 .none) (.int 1)); do if (← is b) = true then do let b ← lift (eqM (c.getD 1 .none) (.int 1)); do if (← is b) = true then readFds (a.1, c.getD 2 .none) else return none else return none
def ItemFdsAt (a : T × V) (w : World) (s : S) (y : R (Option V)) : Prop := Unpacks 3 a.2 w s y fun c s => Compared (c.getD 0 .none) (.int 1) w s y fun b s => Truth b w s y fun b11 s => (b11 = true → Compared (c.getD 1 .none) (.int 1) w s y fun b s => Truth b w s y fun b10 s => (b10 = true → ReadFdsAt (a.1, c.getD 2 .none) w s y) ∧ (¬b10 = true → y = (.ok none, s))) ∧ (¬b11 = true → y = (.ok none, s))
theorem itemFds_iff {a w s y} : ItemFdsAt a w s y ↔ Gives (itemFds a) w s y := by unfold ItemFdsAt itemFds; repeat' (first | cz1 | exact readFds_iff | refine behind_iff (fun _ => readFds_iff) fun _ _ => ?_)

/-- The block under try (:157-176); a is sock, msg and ancdata. -/
def ackFds (a : V × T × V) : L (Option V) := do let _ ← me a.1 "send" [bytesV [65]] []; let n ← lift (lenZ a.2.2); if n = 1 then do let i ← lift (elemM a.2.2 0); itemFds (a.2.1, i) else do let n ← lift (lenZ a.2.2); let t ← lift (fmtA (.int n)); fail (builtinX "RuntimeError" [] (cs "received " ++ (t ++ (cs " items of ancdata"))))
def AckFdsAt (a : V × T × V) (w : World) (s : S) (y : R (Option V)) : Prop := MethK a.1 "send" [bytesV [65]] [] w s y fun _ s => LenZ a.2.2 w s y fun n s => (n = 1 → ElemAt a.2.2 0 w s y fun i s => ItemFdsAt (a.2.1, i) w s y) ∧ (¬(n = 1) → LenZ a.2.2 w s y fun n s => FmtA (.int n) w s y fun t s => y = (.error (builtinX "RuntimeError" [] (cs "received " ++ (t ++ (cs " items of ancdata")))), s))
theorem ackFds_iff {a w s y} : AckFdsAt a w s y ↔ Gives (ackFds a) w s y := by unfold AckFdsAt ackFds; repeat' (first | cz1 | exact itemFds_iff | refine behind_iff (fun _ => itemFds_iff) fun _ _ => ?_)

/-- The answer, or the error behind the block (:156-179) -/
def goFds (a : V × T × V) : L V := do match ← tryL (ackFds a) ["ValueError", "IndexError"] with | .inl _e => (fail (builtinX "RuntimeError" [] (cs "Invalid data received"))) | .inr v => (match v with | some v => return v | none => fail (builtinX "RuntimeError" [] (cs "Invalid data received")))
def GoFdsAt (a : V × T × V) (w : World) (s : S) (y : R V) : Prop := Caught (fun z12 : R (Option V) => AckFdsAt a w s z12) ["ValueError", "IndexError"] y (fun _e s => y = (.error (builtinX "RuntimeError" [] (cs "Invalid data received")), s)) fun v s => (∀ x, v = some x → y = (.ok x, s)) ∧ (v = none → y = (.error (builtinX "RuntimeError" [] (cs "Invalid data received")), s))
theorem goFds_iff {a w s y} : GoFdsAt a w s y ↔ Gives (goFds a) w s y := by
  unfold GoFdsAt goFds; refine caught_iff (fun _ => ackFds_iff) (fun _ _ => gives_raise) fun v s => ?_
  cases v with
  | none => exact Iff.trans ⟨fun g => g.2 rfl, fun g => ⟨nofun, fun _ => g⟩⟩ gives_raise
  | some x => exact Iff.trans ⟨fun g => g.1 x rfl, fun g => ⟨fun _ e => (by cases e; exact g), nofun⟩⟩ gives_pure

/-- recvfds (:150-179); a is sock and size. -/
def recvfds (a : V × V) : L V := do let b ← lift (fourM a.2); let f ← rd a.1 "recvmsg"; let p ← fn "socket.CMSG_SPACE" [b] []; let q ← app f [.int 1, p] []; let l ← unpackL 4 q; let m ← lift (bytesM (l.getD 0 .none)); if m = [] then do if (← is (l.getD 1 .none)) = true then goFds (a.1, m, l.getD 1 .none) else fail (builtinX "EOFError" [] ([])) else goFds (a.1, m, l.getD 1 .none)
def RecvfdsAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := FourAt a.2 w s y fun b s => ReadP a.1 "recvmsg" w s y fun f s => On (w.ask "socket.CMSG_SPACE" [b] s []) y fun p s => Called f [.int 1, p] [] w s y fun q s => Unpacks 4 q w s y fun l s => BytesAt (l.getD 0 .none) s y fun m s => (m = [] → Truth (l.getD 1 .none) w s y fun b13 s => (b13 = true → GoFdsAt (a.1, m, l.getD 1 .none) w s y) ∧ (¬b13 = true → y = (.error (builtinX "EOFError" [] ([])), s))) ∧ (¬(m = []) → GoFdsAt (a.1, m, l.getD 1 .none) w s y)
theorem recvfds_iff {a w s y} : RecvfdsAt a w s y ↔ Gives (recvfds a) w s y := by unfold RecvfdsAt recvfds; repeat' (first | cz1 | exact goFds_iff | refine behind_iff (fun _ => goFds_iff) fun _ _ => ?_)

/-- send_handle (:181-184); a is conn, handle and destination_pid, which is not looked at. -/
def sendHandle (a : V × V × V) : L V := do let n ← me a.1 "fileno" [] []; let f ← fn "socket.fromfd" [n, cls "socket.AF_UNIX", cls "socket.SOCK_STREAM"] []; withA f (fun x => do let l ← lift (newM 0 (V.list [a.2.1])); let _ ← fn "sendfds" [x, l] []; return V.none)
def SendHandleAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "fileno" [] [] w s y fun n s => On (w.ask "socket.fromfd" [n, cls "socket.AF_UNIX", cls "socket.SOCK_STREAM"] s []) y fun f s => WithA f (fun x s (z14 : R V) => NewAt 0 (V.list [a.2.1]) s z14 fun l s => On (w.ask "sendfds" [x, l] s []) z14 fun _ s => z14 = (.ok V.none, s)) w s y
theorem sendHandle_iff {a w s y} : SendHandleAt a w s y ↔ Gives (sendHandle a) w s y := by unfold SendHandleAt sendHandle; cz

/-- recv_handle (:186-189); o is conn. -/
def recvHandle (o : V) : L V := do let n ← me o "fileno" [] []; let f ← fn "socket.fromfd" [n, cls "socket.AF_UNIX", cls "socket.SOCK_STREAM"] []; withA f (fun x => do let l ← fn "recvfds" [x, .int 1] []; let v ← lift (elemM l 0); return v)
def RecvHandleAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "fileno" [] [] w s y fun n s => On (w.ask "socket.fromfd" [n, cls "socket.AF_UNIX", cls "socket.SOCK_STREAM"] s []) y fun f s => WithA f (fun x s (z15 : R V) => On (w.ask "recvfds" [x, .int 1] s []) z15 fun l s => ElemAt l 0 w s z15 fun v s => z15 = (.ok v, s)) w s y
theorem recvHandle_iff {o w s y} : RecvHandleAt o w s y ↔ Gives (recvHandle o) w s y := by unfold RecvHandleAt recvHandle; cz

/-- DupFd (:191-200); a is HAVE_SEND_HANDLE and fd. -/
def dupFd (a : Bool × V) : L V := do let p ← fn "context.get_spawning_popen" [] []; if p = V.none then if a.1 = true then do let v ← fn "resource_sharer.DupFd" [a.2] []; return v else fail (builtinX "ValueError" [] (cs "SCM_RIGHTS appears not to be available")) else do let f ← rd p "DupFd"; let d ← me p "duplicate_for_child" [a.2] []; let v ← app f [d] []; return v
def DupFdAt (a : Bool × V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "context.get_spawning_popen" [] s []) y fun p s => (p = V.none → (a.1 = true → On (w.ask "resource_sharer.DupFd" [a.2] s []) y fun v s => y = (.ok v, s)) ∧ (¬(a.1 = true) → y = (.error (builtinX "ValueError" [] (cs "SCM_RIGHTS appears not to be available")), s))) ∧ (¬(p = V.none) → ReadP p "DupFd" w s y fun f s => MethK p "duplicate_for_child" [a.2] [] w s y fun d s => Called f [d] [] w s y fun v s => y = (.ok v, s))
theorem dupFd_iff {a w s y} : DupFdAt a w s y ↔ Gives (dupFd a) w s y := by unfold DupFdAt dupFd; cz

/-- _reduce_method (:206-210) -/
def reduceMethod (m : V) : L V := do let s' ← rd m "__self__"; if s' = V.none then do let o ← rd m "__class__"; let f ← rd m "__func__"; let n ← rd f "__name__"; return (V.list [cls "getattr", V.list [o, n]]) else do let o ← rd m "__self__"; let f ← rd m "__func__"; let n ← rd f "__name__"; return (V.list [cls "getattr", V.list [o, n]])
def ReduceMethodAt (m : V) (w : World) (s : S) (y : R V) : Prop := ReadP m "__self__" w s y fun s' s => (s' = V.none → ReadP m "__class__" w s y fun o s => ReadP m "__func__" w s y fun f s => ReadP f "__name__" w s y fun n s => y = (.ok (V.list [cls "getattr", V.list [o, n]]), s)) ∧ (¬(s' = V.none) → ReadP m "__self__" w s y fun o s => ReadP m "__func__" w s y fun f s => ReadP f "__name__" w s y fun n s => y = (.ok (V.list [cls "getattr", V.list [o, n]]), s))
theorem reduceMethod_iff {m w s y} : ReduceMethodAt m w s y ↔ Gives (reduceMethod m) w s y := by unfold ReduceMethodAt reduceMethod; cz

/-- _C.f (:212-213): nothing is done. -/
def cF (_ : V) : L V := do return V.none
def CFAt (_ : V) (w : World) (s : S) (y : R V) : Prop := y = (.ok V.none, s)
theorem cF_iff {a w s y} : CFAt a w s y ↔ Gives (cF a) w s y := gives_pure

/-- _reduce_method_descriptor (:217-218) -/
def reduceDescriptor (m : V) : L V := do let o ← rd m "__objclass__"; let n ← rd m "__name__"; return (V.list [cls "getattr", V.list [o, n]])
def ReduceDescriptorAt (m : V) (w : World) (s : S) (y : R V) : Prop := ReadP m "__objclass__" w s y fun o s => ReadP m "__name__" w s y fun n s => y = (.ok (V.list [cls "getattr", V.list [o, n]]), s)
theorem reduceDescriptor_iff {m w s y} : ReduceDescriptorAt m w s y ↔ Gives (reduceDescriptor m) w s y := by unfold ReduceDescriptorAt reduceDescriptor; cz

/-- _reduce_partial (:223-224); the {} in the place of false keywords is a new dict of each call. -/
def reducePartial (p : V) : L V := do let f ← rd p "func"; let a ← rd p "args"; let k ← rd p "keywords"; do if (← is k) = true then return (V.list [cls "_rebuild_partial", V.list [f, a, k]]) else do let d ← lift (newM 0 (V.dict .nil)); return (V.list [cls "_rebuild_partial", V.list [f, a, d]])
def ReducePartialAt (p : V) (w : World) (s : S) (y : R V) : Prop := ReadP p "func" w s y fun f s => ReadP p "args" w s y fun a s => ReadP p "keywords" w s y fun k s => Truth k w s y fun b16 s => (b16 = true → y = (.ok (V.list [cls "_rebuild_partial", V.list [f, a, k]]), s)) ∧ (¬b16 = true → NewIs (V.dict .nil) s y fun d s => y = (.ok (V.list [cls "_rebuild_partial", V.list [f, a, d]]), s))
theorem reducePartial_iff {p w s y} : ReducePartialAt p w s y ↔ Gives (reducePartial p) w s y := by unfold ReducePartialAt reducePartial; cz

/-- _rebuild_partial (:225-226); a is func, args and keywords. -/
def rebuildPartial (a : V × V × V) : L V := do starPre (cls "functools.partial") [a.1] a.2.1 a.2.2 []
def RebuildPartialAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := StarPre (cls "functools.partial") [a.1] a.2.1 a.2.2 [] w s y
theorem rebuildPartial_iff {a w s y} : RebuildPartialAt a w s y ↔ Gives (rebuildPartial a) w s y := by unfold RebuildPartialAt rebuildPartial; repeat' (first | cz1 | exact starPre_iff | refine behind_iff (fun _ => starPre_iff) fun _ _ => ?_)

/-- _reduce_socket (:242-244) -/
def reduceSocket (o : V) : L V := do let n ← me o "fileno" [] []; let d ← fn "DupFd" [n] []; let f ← rd o "family"; let t ← rd o "type"; let p ← rd o "proto"; return (V.list [cls "_rebuild_socket", V.list [d, f, t, p]])
def ReduceSocketAt (o : V) (w : World) (s : S) (y : R V) : Prop := MethK o "fileno" [] [] w s y fun n s => On (w.ask "DupFd" [n] s []) y fun d s => ReadP o "family" w s y fun f s => ReadP o "type" w s y fun t s => ReadP o "proto" w s y fun p s => y = (.ok (V.list [cls "_rebuild_socket", V.list [d, f, t, p]]), s)
theorem reduceSocket_iff {o w s y} : ReduceSocketAt o w s y ↔ Gives (reduceSocket o) w s y := by unfold ReduceSocketAt reduceSocket; cz

/-- _rebuild_socket (:245-247); a is df, family, type and proto. -/
def rebuildSocket (a : V × V × V × V) : L V := do let n ← me a.1 "detach" [] []; let v ← fn "socket.socket" [a.2.1, a.2.2.1, a.2.2.2] [(cs "fileno", n)]; return v
def RebuildSocketAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "detach" [] [] w s y fun n s => On (w.ask "socket.socket" [a.2.1, a.2.2.1, a.2.2.2] s [(cs "fileno", n)]) y fun v s => y = (.ok v, s)
theorem rebuildSocket_iff {a w s y} : RebuildSocketAt a w s y ↔ Gives (rebuildSocket a) w s y := by unfold RebuildSocketAt rebuildSocket; cz

/-- AbstractReducer.__init__ (:276-281): self and args are not looked at. -/
def abstractInit (_ : V × List V) : L V := do let _ ← fn "register" [cls "method", cls "_reduce_method"] []; let _ ← fn "register" [cls "method_descriptor", cls "_reduce_method_descriptor"] []; let _ ← fn "register" [cls "wrapper_descriptor", cls "_reduce_method_descriptor"] []; let _ ← fn "register" [cls "functools.partial", cls "_reduce_partial"] []; let _ ← fn "register" [cls "socket.socket", cls "_reduce_socket"] []; return V.none
def AbstractInitAt (_ : V × List V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "register" [cls "method", cls "_reduce_method"] s []) y fun _ s => On (w.ask "register" [cls "method_descriptor", cls "_reduce_method_descriptor"] s []) y fun _ s => On (w.ask "register" [cls "wrapper_descriptor", cls "_reduce_method_descriptor"] s []) y fun _ s => On (w.ask "register" [cls "functools.partial", cls "_reduce_partial"] s []) y fun _ s => On (w.ask "register" [cls "socket.socket", cls "_reduce_socket"] s []) y fun _ s => y = (.ok V.none, s)
theorem abstractInit_iff {a w s y} : AbstractInitAt a w s y ↔ Gives (abstractInit a) w s y := by unfold AbstractInitAt abstractInit; cz

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Rd
