import PyLean.TextLibs.Po.Wrong

/-! The laws of Po/Wire.lean (Lib/poplib.py) for any function, and wrong functions that they refute: the connection, its end, TLS and the capabilities -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

/-- Left out: 110 and the default timeout of the module socket -/
def PopInitLaw (p : V → O → O → M V) : Prop := ∀ h q t q' t', Arg q (.int 110) q' → Arg t anyTime t' → ∀ w s, PopInitAt h q' t' w s (p h q t w s)
def popInitA (h : V) (q t : O) : M V := popInit h (dflt q (.int 110)) (dflt t anyTime)
/-- Left out: None -/
def StlsLaw (p : O → M V) : Prop := ∀ c c', Arg c .none c' → ∀ w s, StlsAt c' w s (p c w s)
def stlsA (c : O) : M V := stls (dflt c .none)
/-- Left out: 995, the default timeout and None -/
def SslPopLaw (p : V → O → O → O → M V) : Prop := ∀ h q t c q' t' c', Arg q (.int 995) q' → Arg t anyTime t' → Arg c .none c' → ∀ w s, SslPopAt h q' t' c' w s (p h q t c w s)
def sslPopA (h : V) (q t c : O) : M V := sslPop h (dflt q (.int 995)) (dflt t anyTime) (dflt c .none)
/-- One error for every argument and state; nothing is called and nothing changes. -/
def SslStlsLaw (p : O → M V) : Prop := ∀ c w s, p c w s = (.error (protoX (cs "-ERR TLS session already established")), s)
def LinkHere : Prop := PopInitLaw popInitA ∧ L1 PopSocketAt popSocket ∧ L0 PopCloseAt popClose ∧ Each0 CapaAt capa ∧ StlsLaw stlsA ∧ SslPopLaw sslPopA ∧ L1 SslPopSocketAt sslPopSocket ∧ SslStlsLaw sslStls
theorem linkHere : LinkHere := ⟨fun _ _ _ _ _ a b _ _ => by rw [arg_iff.1 a, arg_iff.1 b]; exact popInit_iff.2 rfl, fun _ _ _ => popSocket_iff.2 rfl, fun _ _ => popClose_iff.2 rfl, ⟨fun _ _ _ => capa_iff.2 rfl, capa_settled⟩, fun _ _ a _ _ => by rw [arg_iff.1 a]; exact stls_iff.2 rfl,
  fun _ _ _ _ _ _ _ a b c _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c]; exact sslPop_iff.2 rfl, fun _ _ _ => sslPopSocket_iff.2 rfl, fun _ _ _ => rfl⟩

/-- The answers to sys.audit, _create_socket, makefile and _getresp -/
def openT : List A := [okN, .ok (.obj 1), .ok (.obj 2), .ok (b8 "+OK hi")]
theorem pin_wrong {p : V → O → O → M V} (q t l) (d : look attrsP (p (st "h") q t (tell l) e0) ≠ look attrsP (popInitA (st "h") q t (tell l) e0)) : ¬PopInitLaw p := fun L => law_wrong (fun _ _ _ => popInit_iff) attrsP _ _ d (L (st "h") q t _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The port of POP3 with TLS -/
theorem pin_wrong1 : ¬PopInitLaw (fun h q t => popInitA h (some (dflt q (.int 995))) t) := pin_wrong none none openT (by decide +kernel)
/-- A left out timeout is None. -/
theorem pin_wrong2 : ¬PopInitLaw (fun h q t => popInitA h q (some (dflt t .none))) := pin_wrong none none openT (by decide +kernel)
/-- The timeout is not given on. -/
theorem pin_wrong3 : ¬PopInitLaw (fun h q _ => popInitA h q none) := pin_wrong none (some (.int 5)) openT (by decide +kernel)
/-- The greeting is not kept. -/
theorem pin_wrong4 : ¬PopInitLaw (fun h q t => do let r ← popInitA h q t; set "self.welcome" .none; return r) := pin_wrong none none openT (by decide +kernel)
/-- The file is one of texts. -/
theorem pin_wrong5 : ¬PopInitLaw (fun h q t => relog "makefile" (fun c => { c with args := [.obj 1, st "r"] }) (popInitA h q t)) := pin_wrong none none openT (by decide +kernel)
/-- After an error of the greeting the connection is closed. -/
theorem pin_wrong6 : ¬PopInitLaw (fun h q t => tryX (popInitA h q t) ["Exception"] fun e => do let _ ← call "self.close"; raise e) := pin_wrong none none [okN, .ok (.obj 1), .ok (.obj 2), boom] (by decide +kernel)
/-- There is no audit. -/
theorem pin_wrong7 : ¬PopInitLaw (fun h q t => without "sys.audit" (popInitA h q t)) := pin_wrong none none openT (by decide +kernel)
def at110 : S := have_ [("self.host", st "h"), ("self.port", .int 110)]
theorem pso_wrong {p : V → M V} (t l) (d : look attrsP (p t (tell l) at110) ≠ look attrsP (popSocket t (tell l) at110)) : ¬L1 PopSocketAt p := no1 popSocket_iff t attrsP _ _ d
/-- The timeout is left out. -/
theorem pso_wrong1 : ¬L1 PopSocketAt (fun t => relog "socket.create_connection" (fun c => { c with args := [Dt.tupleV [st "h", .int 110]] }) (popSocket t)) := pso_wrong (.int 5) [] (by decide +kernel)
/-- A timeout of 0 is taken. -/
theorem pso_wrong2 : ¬L1 PopSocketAt (fun t => do let h ← pop "host"; let p ← pop "port"; call "socket.create_connection" [Dt.tupleV [h, p], t]) := pso_wrong (.int 0) [] (by decide +kernel)
/-- None is refused too. -/
theorem pso_wrong3 : ¬L1 PopSocketAt (fun t => if t = .none then popSocket (.int 0) else popSocket t) := pso_wrong .none [] (by decide +kernel)
/-- An error of the connection is None. -/
theorem pso_wrong4 : ¬L1 PopSocketAt (fun t => tryX (popSocket t) ["OSError"] fun _ => return .none) := pso_wrong (.int 5) [.error osX] (by decide +kernel)
/-- An error of the socket with this errno -/
def errno (n : Int) : S := have_ [("self.file", .obj 1), ("self.sock", .obj 2), ("error.errno", .int n), ("error.winerror", .none)]
theorem pcl_wrong {p : M V} (l s) (d : look attrsP (p (tell l) s) ≠ look attrsP (popClose (tell l) s)) : ¬L0 PopCloseAt p := no0 popClose_iff attrsP _ _ d
/-- Every OSError of shutdown is passed over. -/
theorem pcl_wrong1 : ¬L0 PopCloseAt (fun w s => popClose w { s with attrs := fun k => if k = cs "error.errno" then some (.int 107) else s.attrs k }) := pcl_wrong [okN, .error osX] (errno 22) (by decide +kernel)
/-- The socket is not shut down before it is closed. -/
theorem pcl_wrong2 : ¬L0 PopCloseAt (without "shutdown" popClose) := pcl_wrong [] (errno 22) (by decide +kernel)
/-- After an error of the file the socket stays open. -/
theorem pcl_wrong3 : ¬L0 PopCloseAt (do let _ ← closeFileP; let _ ← closeSock; return .none) := pcl_wrong [boom] (errno 22) (by decide +kernel)
/-- An error of the file is passed over. -/
theorem pcl_wrong4 : ¬L0 PopCloseAt (tryX popClose ["ValueError"] fun _ => return .none) := pcl_wrong [boom] (errno 22) (by decide +kernel)
/-- The attributes are kept. -/
theorem pcl_wrong5 : ¬L0 PopCloseAt (do let k ← pop "sock"; let r ← popClose; set "self.sock" k; return r) := pcl_wrong [] (errno 22) (by decide +kernel)
/-- That nobody is connected is an error. -/
theorem pcl_wrong6 : ¬L0 PopCloseAt (seen "error.errno" (.int 22) popClose) := pcl_wrong [okN, .error osX] (errno 107) (by decide +kernel)
/-- Only the sending is shut down. -/
theorem pcl_wrong7 : ¬L0 PopCloseAt (relog "shutdown" (fun c => { c with args := [.obj 2, .int 1] }) popClose) := pcl_wrong [] (errno 22) (by decide +kernel)
def capsA (l : List String) : List A := [.ok (Dt.tupleV [b8 "+OK", V.list (l.map b8), .int 9])]
theorem cap_wrong {p : Nat → M V} (l) (d : look attrsP (p 4 (tell l) e0) ≠ look attrsP (capa 4 (tell l) e0)) : ¬Each0 CapaAt p := fun L => no0 (At := CapaAt 4) (m := capa 4) capa_iff attrsP _ _ d (L.1 4)
/-- The answer is the list of the lines. -/
theorem cap_wrong1 : ¬Each0 CapaAt (fun _ => do nth 1 (← call "self._longcmd" [st "CAPA"])) := cap_wrong (capsA ["TOP"]) (by decide +kernel)
/-- The first line of a name stays. -/
theorem cap_wrong2 : ¬Each0 CapaAt (fun n => do let d ← capa n; if d = dictV [(st "A", V.list [st "2"])] then return dictV [(st "A", V.list [st "1"])] else return d) := cap_wrong (capsA ["A 1", "A 2"]) (by decide +kernel)
/-- An empty line is passed over. -/
theorem cap_wrong3 : ¬Each0 CapaAt (fun n => tryX (capa n) ["IndexError"] fun _ => return dictV []) := cap_wrong (capsA [""]) (by decide +kernel)
/-- The error of the server goes on as it is. -/
theorem cap_wrong4 : ¬Each0 CapaAt capsM := cap_wrong [.error (protoX (cs "-ERR"))] (by decide +kernel)
/-- Every error is that of the server. -/
theorem cap_wrong5 : ¬Each0 CapaAt (fun n => tryX (capa n) ["Exception"] fun _ => raise (protoX (cs "-ERR CAPA not supported by server"))) := cap_wrong [boom] (by decide +kernel)
/-- The names are in small letters. -/
theorem cap_wrong6 : ¬Each0 CapaAt (fun n => do let d ← capa n; if d = dictV [(st "TOP", V.list [])] then return dictV [(st "top", V.list [])] else return d) := cap_wrong (capsA ["TOP"]) (by decide +kernel)
def plainS : S := have_ [("HAVE_SSL", .bool true), ("self._tls_established", .bool false), ("self.sock", .obj 1), ("self.host", st "h"), ("self.file", .obj 5)]
/-- The answers to capa, _shortcmd, the question for wrap_socket, its call and makefile, for a context of the caller -/
def tlsA : List A := [.ok (dictV [(st "STLS", V.list [])]), .ok (b8 "+OK"), .ok (.obj 7), .ok (.obj 8), .ok (.obj 9)]
theorem stl_wrong {p : O → M V} (c l s) (d : look attrsP (p c (tell l) s) ≠ look attrsP (stlsA c (tell l) s)) : ¬StlsLaw p := fun L => law_wrong (fun _ _ _ => stls_iff) attrsP _ _ d (L c _ (arg_iff.2 rfl) _ _)
/-- The host is not given on. -/
theorem stl_wrong1 : ¬StlsLaw (fun c => relog "call" (fun c => { c with kw := [] }) (stlsA c)) := stl_wrong (some (.obj 3)) tlsA plainS (by decide +kernel)
/-- The old file is kept. -/
theorem stl_wrong2 : ¬StlsLaw (fun c => do let r ← stlsA c; set "self.file" (.obj 5); return r) := stl_wrong (some (.obj 3)) tlsA plainS (by decide +kernel)
/-- A second stls is taken. -/
theorem stl_wrong3 : ¬StlsLaw (fun c => seen "self._tls_established" (.bool false) (stlsA c)) := stl_wrong (some (.obj 3)) tlsA (have_ [("HAVE_SSL", .bool true), ("self._tls_established", .bool true), ("self.sock", .obj 1), ("self.host", st "h")]) (by decide +kernel)
/-- It is not kept that TLS is there. -/
theorem stl_wrong4 : ¬StlsLaw (fun c => do let r ← stlsA c; set "self._tls_established" (.bool false); return r) := stl_wrong (some (.obj 3)) tlsA plainS (by decide +kernel)
/-- A server without STLS goes on without TLS. -/
theorem stl_wrong5 : ¬StlsLaw (fun c => tryX (stlsA c) ["error_proto"] fun _ => return .none) := stl_wrong (some (.obj 3)) [.ok (dictV [])] plainS (by decide +kernel)
/-- The context of the caller is not used. -/
theorem stl_wrong6 : ¬StlsLaw (fun _ => stlsA none) := stl_wrong (some (.obj 3)) tlsA plainS (by decide +kernel)
/-- Without the module ssl nothing is said. -/
theorem stl_wrong7 : ¬StlsLaw (fun c => seen "HAVE_SSL" (.bool true) (stlsA c)) := stl_wrong (some (.obj 3)) tlsA e0 (by decide +kernel)
theorem sin_wrong {p : V → O → O → O → M V} (q t c l) (d : look attrsP (p (st "h") q t c (tell l) e0) ≠ look attrsP (sslPopA (st "h") q t c (tell l) e0)) : ¬SslPopLaw p := fun L => law_wrong (fun _ _ _ => sslPop_iff) attrsP _ _ d (L (st "h") q t c _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The port of POP3 without TLS -/
theorem sin_wrong1 : ¬SslPopLaw (fun h q t c => sslPopA h (some (dflt q (.int 110))) t c) := sin_wrong none none none [.ok (.obj 1)] (by decide +kernel)
/-- The timeout is left out. -/
theorem sin_wrong2 : ¬SslPopLaw (fun h q _ c => sslPopA h q none c) := sin_wrong none (some (.int 5)) none [.ok (.obj 1)] (by decide +kernel)
/-- The context of the caller is not used. -/
theorem sin_wrong3 : ¬SslPopLaw (fun h q t _ => sslPopA h q t none) := sin_wrong none none (some (.obj 3)) [.ok (.obj 1)] (by decide +kernel)
/-- The context comes behind the connection, which needs it. -/
theorem sin_wrong4 : ¬SslPopLaw (fun h q t c => do let c ← context (dflt c .none); let _ ← call "POP3.__init__" [cls "self", h, dflt q (.int 995), dflt t anyTime]; set "self.context" c; return .none) := sin_wrong none none (some (.obj 3)) [boom] (by decide +kernel)
def withCtx : S := have_ [("self.context", .obj 3), ("self.host", st "h")]
/-- The answers to POP3._create_socket and the question for wrap_socket, and the answer of its call -/
def wrapT : List A := [.ok (.obj 1), .ok (.obj 7), .ok (.obj 8)]
theorem sso_wrong {p : V → M V} (t l) (d : look attrsP (p t (tell l) withCtx) ≠ look attrsP (sslPopSocket t (tell l) withCtx)) : ¬L1 SslPopSocketAt p := no1 sslPopSocket_iff t attrsP _ _ d
/-- The socket is given without TLS. -/
theorem sso_wrong1 : ¬L1 SslPopSocketAt (fun t => call "POP3._create_socket" [cls "self", t]) := sso_wrong (.int 5) wrapT (by decide +kernel)
/-- The timeout is left out. -/
theorem sso_wrong2 : ¬L1 SslPopSocketAt (fun _ => sslPopSocket .none) := sso_wrong (.int 5) wrapT (by decide +kernel)
/-- The host is not given on. -/
theorem sso_wrong3 : ¬L1 SslPopSocketAt (fun t => relog "call" (fun c => { c with kw := [] }) (sslPopSocket t)) := sso_wrong (.int 5) wrapT (by decide +kernel)
/-- An error of the handshake is passed over, and the socket has no TLS. -/
theorem sso_wrong4 : ¬L1 SslPopSocketAt (fun t => tryX (sslPopSocket t) ["Exception"] fun _ => return .obj 1) := sso_wrong (.int 5) [.ok (.obj 1), .ok (.obj 7), boom] (by decide +kernel)
theorem sst_wrong {p : O → M V} (c l s) (d : look attrsP (p c (tell l) s) ≠ look attrsP (sslStls c (tell l) s)) : ¬SslStlsLaw p := fun L => off attrsP (L c _ _) d
/-- That of POP3 -/
theorem sst_wrong1 : ¬SslStlsLaw stlsA := sst_wrong none tlsA plainS (by decide +kernel)
/-- Nothing is said. -/
theorem sst_wrong2 : ¬SslStlsLaw (fun _ => return .none) := sst_wrong none [] e0 (by decide +kernel)
/-- The text is that of a server that does not have it. -/
theorem sst_wrong3 : ¬SslStlsLaw (fun _ => raise (protoX (cs "-ERR STLS not supported by server"))) := sst_wrong none [] e0 (by decide +kernel)
/-- The connection is closed. -/
theorem sst_wrong4 : ¬SslStlsLaw (fun c => do let _ ← call "self.close"; sslStls c) := sst_wrong none [] e0 (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
