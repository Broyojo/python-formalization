import PyLean.TextLibs.Cn.Sock

/-! Lib/multiprocessing/connection.py, CPython 3.15.2: ConnectionWrapper, the xmlrpc listener and client (:1012-1044), wait() (:1184-1205) and the functions that make a connection shareable (:1234-1239), with their laws -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### ConnectionWrapper (:1012-1025) -/
/-- `for attr in names: setattr(o, attr, getattr(c, attr))` -/
def wrapAll (o c : V) : List String → L V | [] => return .none | n :: l => do let v ← rd c n; let _ ← sets o n v; wrapAll o c l
def WrapAll (o c : V) (w : World) (y : R V) : List String → S → Prop | [], s => y = (.ok .none, s) | n :: l, s => ReadP c n w s y fun v s => Put o n v w s y fun s => WrapAll o c w y l s
theorem wrapAll_iff {o c w y} : ∀ {l s}, WrapAll o c w y l s ↔ Gives (wrapAll o c l) w s y
  | [], _ => gives_pure
  | _ :: _, _ => step_iff (fun _ h => readP_iff h) fun _ _ => step_iff (fun _ h => put_iff h) fun _ _ => wrapAll_iff
/-- a is self, conn, dumps and loads. -/
def wrapInit (a : V × V × V × V) : L V := do
  let _ ← sets a.1 "_conn" a.2.1; let _ ← sets a.1 "_dumps" a.2.2.1; let _ ← sets a.1 "_loads" a.2.2.2; wrapAll a.1 a.2.1 ["fileno", "close", "poll", "recv_bytes", "send_bytes"]
def WrapInitAt (a : V × V × V × V) (w : World) (s : S) (y : R V) : Prop := Put a.1 "_conn" a.2.1 w s y fun s => Put a.1 "_dumps" a.2.2.1 w s y fun s => Put a.1 "_loads" a.2.2.2 w s y fun s =>
  WrapAll a.1 a.2.1 w y ["fileno", "close", "poll", "recv_bytes", "send_bytes"] s
theorem wrapInit_iff {a w s y} : WrapInitAt a w s y ↔ Gives (wrapInit a) w s y := by unfold WrapInitAt wrapInit; ck; exact wrapAll_iff
/-- a is self and obj. -/
def wrapSend (a : V × V) : L V := do let t ← me a.1 "_dumps" [a.2]; let _ ← me (← rd a.1 "_conn") "send_bytes" [t]; return .none
def WrapSendAt (a : V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "_dumps" [a.2] [] w s y fun t s => ReadP a.1 "_conn" w s y fun c s => MethK c "send_bytes" [t] [] w s y fun _ s => y = (.ok .none, s)
theorem wrapSend_iff {a w s y} : WrapSendAt a w s y ↔ Gives (wrapSend a) w s y := by unfold WrapSendAt wrapSend; ck
def wrapRecv (o : V) : L V := do let b ← me (← rd o "_conn") "recv_bytes"; let v ← me o "_loads" [b]; return v
def WrapRecvAt (o : V) (w : World) (s : S) (y : R V) : Prop := ReadP o "_conn" w s y fun c s => MethK c "recv_bytes" [] [] w s y fun b s => MethK o "_loads" [b] [] w s y fun v s => y = (.ok v, s)
theorem wrapRecv_iff {o w s y} : WrapRecvAt o w s y ↔ Gives (wrapRecv o) w s y := by unfold WrapRecvAt wrapRecv; ck

/-! ### _xml_dumps, _xml_loads, XmlListener and XmlClient (:1027-1044) -/
/-- `v.n(...)` of a value that is asked when it is an object; the others have no such method. -/
def askedM (v : V) (n : String) (args : List V) : M V := if isObj v = true then methK v n args [] else raise (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs ("' object has no attribute '" ++ n ++ "'"))))
def Asked {β : Type} (v : V) (n : String) (args : List V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (isObj v = true → MethK v n args [] w s y K) ∧
  (¬isObj v = true → y = (.error (builtinX "AttributeError" [] (cs "'" ++ (kindName v ++ cs ("' object has no attribute '" ++ n ++ "'")))), s))
theorem asked_iff {β : Type} {v n args w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : Asked v n args w s y K ↔ y = Then (askedM v n args w s) k := by
  unfold Asked askedM; rw [ite_run, then_ite]; exact if_iff (methK_iff' h) Iff.rfl
/-- `v.encode('utf-8')`: a text is encoded here; another value is asked. -/
def encU (v : V) : M V := textOr v (fun t => fun _ s => ((utf8 t).map bytesV, s)) (askedM v "encode" [.str (cs "utf-8")])
def EncU {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := TextOr v (fun t => ∀ x, EncodeBy "utf-8" "surrogates not allowed" noSur (·.flatMap UnicodeObj.utf8EncodeChar) t x → On (x, s) y fun b s => K (bytesV b) s)
  (Asked v "encode" [.str (cs "utf-8")] w s y K)
theorem encU_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : EncU v w s y K ↔ y = Then (encU v w s) k := by
  unfold EncU encU; refine textOr_then (fun t => ?_) (asked_iff h)
  rw [one_iff fun _ => encodeBy_iff]; show On (utf8 t, s) y _ ↔ y = Then ((utf8 t).map bytesV, s) k
  cases utf8 t with
  | error e => exact ⟨fun l => l.1 e s rfl, fun l => ⟨fun _ _ q => (by cases q; exact l), fun _ _ q => by cases q⟩⟩
  | ok b => exact ⟨fun l => (h _ _).1 (l.2 b s rfl), fun l => ⟨fun _ _ q => (by cases q), fun _ _ q => by cases q; exact (h _ _).2 l⟩⟩
/-- `v.decode('utf-8')`: bytes and a bytearray are decoded here; another value is asked. -/
def decU (v : V) : M V := match rawIn v with
  | some b => (match UnicodeObj.utf8Decode b .strict with | .ok u => return .str u | .error (.named c m) => raise (builtinX c ["UnicodeError", "ValueError"] (cs m)) | .error _ => raise badShape)
  | none => askedM v "decode" [.str (cs "utf-8")]
def DecU {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → S → Prop) : Prop := (∀ b, rawIn v = some b → (∀ u, UnicodeObj.utf8Decode b .strict = .ok u → K (.str u) s) ∧
    (∀ c m, UnicodeObj.utf8Decode b .strict = .error (.named c m) → y = (.error (builtinX c ["UnicodeError", "ValueError"] (cs m)), s)) ∧
    ((∀ u, UnicodeObj.utf8Decode b .strict ≠ .ok u) → (∀ c m, UnicodeObj.utf8Decode b .strict ≠ .error (.named c m)) → y = (.error badShape, s))) ∧
  (rawIn v = none → Asked v "decode" [.str (cs "utf-8")] w s y K)
theorem decU_iff {β : Type} {v w s} {y : R β} {K} {k : V → S → R β} (h : ∀ v s, K v s ↔ y = k v s) : DecU v w s y K ↔ y = Then (decU v w s) k := by
  unfold DecU decU; rw [opt_two]; cases rawIn v with
  | none => exact asked_iff h
  | some b =>
    dsimp only; generalize UnicodeObj.utf8Decode b .strict = r
    rcases r with e | u
    · by_cases q : ∃ c m, e = .named c m
      · obtain ⟨c, m, rfl⟩ := q
        exact ⟨fun g => g.2.1 c m rfl, fun g => ⟨fun _ e => (by cases e), fun _ _ e => (by cases e; exact g), fun _ n => absurd rfl (n c m)⟩⟩
      · have n : ∀ c m, (Except.error e : Py UnicodeObj.Str) ≠ .error (.named c m) := fun c m z => q ⟨c, m, by cases z; rfl⟩
        refine Iff.trans ⟨fun g => g.2.2 (fun _ e => by cases e) n, fun g => ⟨fun _ e => (by cases e), fun c m e => absurd e (n c m), fun _ _ => g⟩⟩ ?_
        cases e <;> first | exact Iff.rfl | exact absurd rfl (n _ _)
    · exact Iff.trans ⟨fun g => g.1 u rfl, fun g => ⟨fun _ e => (by cases e; exact g), fun _ _ e => (by cases e), fun n => absurd rfl (n u)⟩⟩ (h _ _)
def xmlDumps (x : V) : L V := do let m ← lift (gC "xmlrpclib"); let t ← me m "dumps" [V.list [x], .none, .none, .none, .int 1]; let b ← lift (encU t); return b
def XmlDumpsAt (x : V) (w : World) (s : S) (y : R V) : Prop := GCAt "xmlrpclib" s y fun m s => MethK m "dumps" [V.list [x], .none, .none, .none, .int 1] [] w s y fun t s => EncU t w s y fun b s => y = (.ok b, s)
theorem xmlDumps_iff {x w s y} : XmlDumpsAt x w s y ↔ Gives (xmlDumps x) w s y := by unfold XmlDumpsAt xmlDumps; ck; exact last_iff (encU_iff fun _ _ => Iff.rfl)
def xmlLoads (b : V) : L V := do
  let m ← lift (gC "xmlrpclib"); let f ← rd m "loads"; let t ← lift (decU b); let l ← lift (unpackZ 2 (← app f [t])); let l ← lift (unpackZ 1 (one l)); return one l
def XmlLoadsAt (b : V) (w : World) (s : S) (y : R V) : Prop := GCAt "xmlrpclib" s y fun m s => ReadP m "loads" w s y fun f s => DecU b w s y fun t s => Called f [t] [] w s y fun r s => UnpackZ 2 r w s y fun l s => UnpackZ 1 (one l) w s y fun l s => y = (.ok (one l), s)
theorem xmlLoads_iff {x w s y} : XmlLoadsAt x w s y ↔ Gives (xmlLoads x) w s y := by unfold XmlLoadsAt xmlLoads; ck; exact step_iff (fun _ h => decU_iff h) fun _ _ => by ck
/-- `global xmlrpclib; import xmlrpc.client as xmlrpclib` -/
def importXml : L V := do let m ← fn "import" [.str (cs "xmlrpc.client")]; let _ ← lift (setC "xmlrpclib" m); return .none
def ImportXml (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [.str (cs "xmlrpc.client")] s) y fun m s => PutC "xmlrpclib" m s fun s => y = (.ok .none, s)
theorem importXml_iff {w s y} : ImportXml w s y ↔ Gives importXml w s y := by unfold ImportXml importXml; ck
def wrapped (c : V) : L V := do let v ← fn "ConnectionWrapper" [c, cls "_xml_dumps", cls "_xml_loads"]; return v
def Wrapped (c : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "ConnectionWrapper" [c, .meth (cs "_xml_dumps"), .meth (cs "_xml_loads")] s) y fun v s => y = (.ok v, s)
theorem wrapped_iff {c w s y} : Wrapped c w s y ↔ Gives (wrapped c) w s y := by unfold Wrapped wrapped; ck
def xmlAccept (o : V) : L V := do let _ ← importXml; let c ← listenAccept o; wrapped c
def XmlAcceptAt (o : V) (w : World) (s : S) (y : R V) : Prop := Behind (ImportXml w s) y fun _ s => Behind (ListenAcceptAt o w s) y fun c s => Wrapped c w s y
theorem xmlAccept_iff {o w s y} : XmlAcceptAt o w s y ↔ Gives (xmlAccept o) w s y := behind_iff (fun _ => importXml_iff) fun _ _ => behind_iff (fun _ => listenAccept_iff) fun _ _ => wrapped_iff
/-- a is args and kwds. -/
def xmlClient (a : List V × Names) : L V := do let _ ← importXml; let c ← fn "Client" a.1 a.2; wrapped c
def XmlClientAt (a : List V × Names) (w : World) (s : S) (y : R V) : Prop := Behind (ImportXml w s) y fun _ s => On (w.ask "Client" a.1 s a.2) y fun c s => Wrapped c w s y
theorem xmlClient_iff {a w s y} : XmlClientAt a w s y ↔ Gives (xmlClient a) w s y := behind_iff (fun _ => importXml_iff) fun _ _ => step_iff (fun _ h => on_iff h) fun _ _ => wrapped_iff

/-! ### wait() (:1184-1205) -/
/-- One turn of `while True`; q is the selector, d the deadline and t what timeout is now. -/
def waitTurn (q d t : V) : L (V ⊕ V) := do
  let r ← me q "select" [t]
  if (← is r) = true then do
    let l ← forL r [] fun l p => do let p ← lift (unpackZ 2 p); let f ← rd (one p) "fileobj"; return l ++ [f]
    let v ← lift (newOf l); return .inr v
  else if t = .none then return .inl t else do
    let n ← fn "time.monotonic"; let t ← lift (subM d n)
    if (← lift (lessI t 0)) = true then return .inr r else return .inl t
def WaitTurn (q d : V) (w : World) (t : V) (s : S) (y : R (V ⊕ V)) : Prop := MethK q "select" [t] [] w s y fun r s => Truth r w s y fun b s =>
  (b = true → For r [] (fun l p s (x : R (List V)) => UnpackZ 2 p w s x fun p s => ReadP (one p) "fileobj" w s x fun f s => x = (.ok (l ++ [f]), s)) w s y fun l s => NewOf l s y fun v s => y = (.ok (.inr v), s)) ∧
  (¬b = true → (t = .none → y = (.ok (.inl t), s)) ∧ (¬t = .none → On (w.ask "time.monotonic" [] s) y fun n s => SubAt d n w s y fun t s => LessI t 0 w s y fun b s => (b = true → y = (.ok (.inr r), s)) ∧ (¬b = true → y = (.ok (.inl t), s))))
theorem waitTurn_iff {q d w} (t s y) : WaitTurn q d w t s y ↔ Gives (waitTurn q d t) w s y := by unfold WaitTurn waitTurn; ck
/-- The block of the with statement -/
def waitIn (v t q : V) : L V := do
  let _ ← forL v () fun _ x => do let f ← rd q "register"; let e ← rd (cls "selectors") "EVENT_READ"; let _ ← app f [x, e]; return ()
  if t = .none then loop (waitTurn q .none) t else do let n ← fn "time.monotonic"; let d ← lift (plusM "+" n t); loop (waitTurn q d) t
def WaitIn (v t q : V) (w : World) (s : S) (y : R V) : Prop := For v () (fun _ x s (r : R Unit) => ReadP q "register" w s r fun f s => ReadP (.meth (cs "selectors")) "EVENT_READ" w s r fun e s => Called f [x, e] [] w s r fun _ s => r = (.ok (), s)) w s y fun _ s =>
  (t = .none → Runs (WaitTurn q .none w) t s y) ∧ (¬t = .none → On (w.ask "time.monotonic" [] s) y fun n s => PlusAt "+" n t w s y fun d s => Runs (WaitTurn q d w) t s y)
theorem waitIn_iff {v t q w s y} : WaitIn v t q w s y ↔ Gives (waitIn v t q) w s y := by unfold WaitIn waitIn; ck <;> exact gives_loop waitTurn_iff
/-- a is object_list and timeout. -/
def waitM (a : V × Option V) : L V := do let q ← fn "_WaitSelector"; withA q fun q => waitIn a.1 (dflt a.2 .none) q
def WaitAt (a : V × Option V) (w : World) (s : S) (y : R V) : Prop := ∀ t, Arg a.2 .none t → On (w.ask "_WaitSelector" [] s) y fun q s => WithA q (fun q s r => WaitIn a.1 t q w s r) w s y
theorem waitM_iff {a w s y} : WaitAt a w s y ↔ Gives (waitM a) w s y := by unfold WaitAt waitM; rw [one_iff fun _ => arg_iff]; ck; exact waitIn_iff

/-! ### reduce_connection and rebuild_connection (:1234-1239) -/
def reduceConn (c : V) : L V := do
  let h ← me c "fileno"; let d ← fn "reduction.DupFd" [h]; let r ← rd c "readable"; let x ← rd c "writable"; return V.list [cls "rebuild_connection", V.list [d, r, x]]
def ReduceConnAt (c : V) (w : World) (s : S) (y : R V) : Prop := MethK c "fileno" [] [] w s y fun h s => On (w.ask "reduction.DupFd" [h] s) y fun d s => ReadP c "readable" w s y fun r s => ReadP c "writable" w s y fun x s =>
  y = (.ok (V.list [.meth (cs "rebuild_connection"), V.list [d, r, x]]), s)
theorem reduceConn_iff {c w s y} : ReduceConnAt c w s y ↔ Gives (reduceConn c) w s y := by unfold ReduceConnAt reduceConn; ck
/-- a is df, readable and writable. -/
def rebuildConn (a : V × V × V) : L V := do let h ← me a.1 "detach"; let c ← fn "Connection" [h, a.2.1, a.2.2]; return c
def RebuildConnAt (a : V × V × V) (w : World) (s : S) (y : R V) : Prop := MethK a.1 "detach" [] [] w s y fun h s => On (w.ask "Connection" [h, a.2.1, a.2.2] s) y fun c s => y = (.ok c, s)
theorem rebuildConn_iff {a w s y} : RebuildConnAt a w s y ↔ Gives (rebuildConn a) w s y := by unfold RebuildConnAt rebuildConn; ck
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
