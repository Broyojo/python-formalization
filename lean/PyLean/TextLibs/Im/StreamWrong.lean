import PyLean.TextLibs.Im.CallsWrong
import PyLean.TextLibs.Im.Stream

/-! The laws of IMAP4_SSL and IMAP4_stream (Lib/imaplib.py:1748-1843) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

def attrsX : List String := ["self.ssl_context", "self.command", "self.host", "self.port", "self.sock", "self._imaplib_file", "self.process", "self.writefile", "self.readfile"]
/-- Left out: '', 993, None and None -/
def SslInitLaw (p : O → O → O → O → M V) : Prop := ∀ h q c t h' q' c' t', Arg h (st "") h' → Arg q (.int 993) q' → Arg c .none c' → Arg t .none t' → ∀ w s, SslInitAt h' q' c' t' w s (p h q c t w s)
def sslInitA (h p c t : O) : M V := sslInit (dflt h (st "")) (dflt p (.int 993)) (dflt c .none) (dflt t .none)
/-- Left out: '', 993 and None -/
def SslOpenLaw (p : O → O → O → M V) : Prop := ∀ h q t h' q' t', Arg h (st "") h' → Arg q (.int 993) q' → Arg t .none t' → ∀ w s, OnlyCall "IMAP4.open" [cls "self", h', q', t'] w s (p h q t w s)
def sslOpenA (h p t : O) : M V := sslOpen (dflt h (st "")) (dflt p (.int 993)) (dflt t .none)
def StreamInitLaw (p : V → M V) : Prop := ∀ c w s, OnlyCall "IMAP4.__init__" [cls "self"] w (s.put [(cs "self.command", c)]) (p c w s)
def StreamOpenLaw (p : O → O → O → M V) : Prop := ∀ h q t w s, StreamOpenAt w s (p h q t w s)
def streamOpenA (h p t : O) : M V := streamOpen (dflt h .none) (dflt p .none) (dflt t .none)
def StreamHere : Prop := SslInitLaw sslInitA ∧ L1 SslSocketAt sslSocket ∧ SslOpenLaw sslOpenA ∧ StreamInitLaw streamInit ∧ StreamOpenLaw streamOpenA ∧ L1 (fun n => OnFile "readfile" "read" [n]) streamRead ∧ L0 (OnFile "readfile" "readline" []) streamReadline ∧ L1 StreamSendAt streamSend ∧ L0 StreamShutdownAt streamShutdown
theorem streamHere : StreamHere := ⟨fun _ _ _ _ _ _ _ _ a b c d _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c, arg_iff.1 d]; exact sslInit_iff.2 rfl, fun _ _ _ => sslSocket_iff.2 rfl, fun _ _ _ _ _ _ a b c _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c]; exact onlyCall_iff.2 rfl,
  fun _ _ _ => onlyCall_iff.2 rfl, fun _ _ _ _ _ => streamOpen_iff.2 rfl, fun _ _ _ => onFile_iff.2 rfl, fun _ _ => onFile_iff.2 rfl, fun _ _ _ => streamSend_iff.2 rfl, fun _ _ => streamShutdown_iff.2 rfl⟩

theorem sslI_wrong {p} (h q c t l) (d : look attrsX (p h q c t (tell l) e0) ≠ look attrsX (sslInitA h q c t (tell l) e0)) : ¬SslInitLaw p := fun L => law_wrong (fun _ _ _ => sslInit_iff) attrsX _ _ d (L h q c t _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The port of IMAP without TLS -/
theorem sslI_wrong1 : ¬SslInitLaw (fun h p c t => sslInitA h (some (dflt p (.int 143))) c t) := sslI_wrong none none none none [.ok (.obj 1)] (by decide +kernel)
/-- The timeout is left out. -/
theorem sslI_wrong2 : ¬SslInitLaw (fun h p c _ => sslInitA h p c none) := sslI_wrong none none none (some (.int 5)) [.ok (.obj 1)] (by decide +kernel)
/-- The given context is not used. -/
theorem sslI_wrong3 : ¬SslInitLaw (fun h p _ t => sslInitA h p none t) := sslI_wrong none none (some (.obj 2)) none [.ok (.obj 1)] (by decide +kernel)
/-- The context is kept after the connection. -/
theorem sslI_wrong4 : ¬SslInitLaw (fun h p c t => tryX (sslInitA h p c t) ["ValueError"] fun e => do set "self.ssl_context" .none; raise e) := sslI_wrong none none none none [.ok (.obj 1), boom] (by decide +kernel)
theorem sslS_wrong {p} (t l s) (d : look attrsX (p t (tell l) s) ≠ look attrsX (sslSocket t (tell l) s)) : ¬L1 SslSocketAt p := no1 sslSocket_iff t attrsX _ _ d
/-- The plain socket is given. -/
theorem sslS_wrong1 : ¬L1 SslSocketAt (fun t => call "IMAP4._create_socket" [cls "self", t]) := sslS_wrong .none [.ok (.obj 3), .ok (.obj 4)] (have_ [("self.ssl_context", .obj 1), ("self.host", st "h")]) (by decide +kernel)
/-- The name of the host is not checked. -/
theorem sslS_wrong2 : ¬L1 SslSocketAt (fun t => relog "call" (fun k => { k with kw := [] }) (sslSocket t)) := sslS_wrong .none [.ok (.obj 3), .ok (.obj 4)] (have_ [("self.ssl_context", .obj 1), ("self.host", st "h")]) (by decide +kernel)
/-- The timeout is left out. -/
theorem sslS_wrong3 : ¬L1 SslSocketAt (fun _ => sslSocket .none) := sslS_wrong (.int 5) [.ok (.obj 3), .ok (.obj 4)] (have_ [("self.ssl_context", .obj 1), ("self.host", st "h")]) (by decide +kernel)
/-- The host is read before the method. -/
theorem sslS_wrong5 : ¬L1 SslSocketAt (fun t => do let k ← call "IMAP4._create_socket" [cls "self", t]; let c ← im "ssl_context"; let h ← im "host"; callK (← method ".wrap_socket" c []) [k] [(cs "server_hostname", h)]) :=
  sslS_wrong .none [.ok (.obj 3), .error (attrX .none "wrap_socket")] (have_ [("self.ssl_context", .obj 1)]) (by decide +kernel)
/-- Without a context the socket stays plain. -/
theorem sslS_wrong4 : ¬L1 SslSocketAt (fun t => tryX (sslSocket t) ["AttributeError"] fun _ => return .obj 3) := sslS_wrong .none [.ok (.obj 3)] e0 (by decide +kernel)
theorem sslO_wrong {p} (h q t l) (d : look attrsX (p h q t (tell l) e0) ≠ look attrsX (sslOpenA h q t (tell l) e0)) : ¬SslOpenLaw p := fun L => law_wrong (fun _ _ _ => onlyCall_iff) attrsX _ _ d (L h q t _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The port of IMAP without TLS -/
theorem sslO_wrong1 : ¬SslOpenLaw (fun h p t => sslOpenA h (some (dflt p (.int 143))) t) := sslO_wrong none none none [] (by decide +kernel)
/-- The timeout is left out. -/
theorem sslO_wrong2 : ¬SslOpenLaw (fun h p _ => sslOpenA h p none) := sslO_wrong none none (some (.int 5)) [] (by decide +kernel)
/-- An error of the connection is passed over. -/
theorem sslO_wrong3 : ¬SslOpenLaw (fun h p t => tryX (sslOpenA h p t) ["ValueError"] fun _ => return .none) := sslO_wrong none none none [boom] (by decide +kernel)
/-- The answer of IMAP4.open is given. -/
theorem sslO_wrong4 : ¬SslOpenLaw (fun h p t => call "IMAP4.open" [cls "self", dflt h (st ""), dflt p (.int 993), dflt t .none]) := sslO_wrong none none none [.ok (.obj 1)] (by decide +kernel)
theorem strI_wrong {p : V → M V} (c l) (d : look attrsX (p c (tell l) e0) ≠ look attrsX (streamInit c (tell l) e0)) : ¬StreamInitLaw p := fun L => off attrsX (onlyCall_iff.1 (L c _ _)) d
/-- The command is not kept. -/
theorem strI_wrong1 : ¬StreamInitLaw (fun _ => onlyCall "IMAP4.__init__" [cls "self"]) := strI_wrong (st "x") [] (by decide +kernel)
/-- The command is the host. -/
theorem strI_wrong2 : ¬StreamInitLaw (fun c => do set "self.command" c; onlyCall "IMAP4.__init__" [cls "self", c]) := strI_wrong (st "x") [] (by decide +kernel)
/-- An error of the connection is passed over. -/
theorem strI_wrong3 : ¬StreamInitLaw (fun c => tryX (streamInit c) ["ValueError"] fun _ => return .none) := strI_wrong (st "x") [boom] (by decide +kernel)
theorem strO_wrong {p} (h q t l) (d : look attrsX (p h q t (tell l) (have_ [("self.command", st "x")])) ≠ look attrsX (streamOpenA h q t (tell l) (have_ [("self.command", st "x")]))) : ¬StreamOpenLaw p := fun L => law_wrong (fun _ _ _ => streamOpen_iff) attrsX _ _ d (L h q t _ _)
/-- The host is kept. -/
theorem strO_wrong1 : ¬StreamOpenLaw (fun h p t => do let r ← streamOpenA h p t; set "self.host" (dflt h .none); return r) := strO_wrong (some (st "h")) none none [.ok (.obj 1), .ok (.obj 2), .ok (.obj 3)] (by decide +kernel)
/-- The two pipes change places. -/
theorem strO_wrong2 : ¬StreamOpenLaw (fun h p t => do let r ← streamOpenA h p t; let i ← im "writefile"; set "self.writefile" (← im "readfile"); set "self.readfile" i; return r) := strO_wrong none none none [.ok (.obj 1), .ok (.obj 2), .ok (.obj 3)] (by decide +kernel)
/-- The command runs without a shell. -/
theorem strO_wrong3 : ¬StreamOpenLaw (fun h p t => relog "subprocess.Popen" (fun c => { c with kw := c.kw.filter fun k => !(k.1 == cs "shell") }) (streamOpenA h p t)) := strO_wrong none none none [.ok (.obj 1), .ok (.obj 2), .ok (.obj 3)] (by decide +kernel)
/-- Another size of the buffer -/
theorem strO_wrong4 : ¬StreamOpenLaw (fun h p t => relog "subprocess.Popen" (fun c => { c with kw := (cs "bufsize", .int 8192) :: c.kw.drop 1 }) (streamOpenA h p t)) := strO_wrong none none none [.ok (.obj 1), .ok (.obj 2), .ok (.obj 3)] (by decide +kernel)
/-- An error of the process is passed over. -/
theorem strO_wrong5 : ¬StreamOpenLaw (fun h p t => tryX (streamOpenA h p t) ["ValueError"] fun _ => return .none) := strO_wrong none none none [boom] (by decide +kernel)
theorem strR_wrong {p : V → M V} (n l) (d : look attrsX (p n (tell l) (have_ [("self.readfile", .obj 1), ("self.writefile", .obj 2), ("self.process", .obj 3)])) ≠ look attrsX (streamRead n (tell l) (have_ [("self.readfile", .obj 1), ("self.writefile", .obj 2), ("self.process", .obj 3)]))) : ¬L1 (fun n => OnFile "readfile" "read" [n]) p := fun L => law_wrong (fun _ _ _ => onFile_iff) attrsX _ _ d (L n _ _)
/-- All that is there is read. -/
theorem strR_wrong1 : ¬L1 (fun n => OnFile "readfile" "read" [n]) (fun _ => onFile "readfile" "read" []) := strR_wrong (.int 5) [] (by decide +kernel)
/-- The file for writing is read. -/
theorem strR_wrong2 : ¬L1 (fun n => OnFile "readfile" "read" [n]) (fun n => onFile "writefile" "read" [n]) := strR_wrong (.int 5) [] (by decide +kernel)
/-- An error is the end of the stream. -/
theorem strR_wrong3 : ¬L1 (fun n => OnFile "readfile" "read" [n]) (fun n => tryX (streamRead n) ["ValueError"] fun _ => return b8 "") := strR_wrong (.int 5) [boom] (by decide +kernel)
theorem strL_wrong {p : M V} (l) (d : look attrsX (p (tell l) (have_ [("self.readfile", .obj 1), ("self.writefile", .obj 2), ("self.process", .obj 3)])) ≠ look attrsX (streamReadline (tell l) (have_ [("self.readfile", .obj 1), ("self.writefile", .obj 2), ("self.process", .obj 3)]))) : ¬L0 (OnFile "readfile" "readline" []) p := no0 onFile_iff attrsX _ _ d
/-- A line has a greatest length. -/
theorem strL_wrong1 : ¬L0 (OnFile "readfile" "readline" []) (onFile "readfile" "readline" [.int 1000000]) := strL_wrong [] (by decide +kernel)
/-- Everything is read. -/
theorem strL_wrong2 : ¬L0 (OnFile "readfile" "readline" []) (onFile "readfile" "read" []) := strL_wrong [] (by decide +kernel)
/-- An error is the end of the stream. -/
theorem strL_wrong3 : ¬L0 (OnFile "readfile" "readline" []) (tryX streamReadline ["ValueError"] fun _ => return b8 "") := strL_wrong [boom] (by decide +kernel)
theorem strS_wrong {p : V → M V} (n l) (d : look attrsX (p n (tell l) (have_ [("self.readfile", .obj 1), ("self.writefile", .obj 2), ("self.process", .obj 3)])) ≠ look attrsX (streamSend n (tell l) (have_ [("self.readfile", .obj 1), ("self.writefile", .obj 2), ("self.process", .obj 3)]))) : ¬L1 StreamSendAt p := no1 streamSend_iff n attrsX _ _ d
/-- The data stay in the buffer. -/
theorem strS_wrong1 : ¬L1 StreamSendAt (fun d => do let _ ← onFile "writefile" "write" [d]; return .none) := strS_wrong (b8 "x") [] (by decide +kernel)
/-- The buffer is written first. -/
theorem strS_wrong2 : ¬L1 StreamSendAt (fun d => do let _ ← onFile "writefile" "flush" []; let _ ← onFile "writefile" "write" [d]; return .none) := strS_wrong (b8 "x") [] (by decide +kernel)
/-- The number of bytes is given. -/
theorem strS_wrong3 : ¬L1 StreamSendAt (fun d => do let n ← onFile "writefile" "write" [d]; let _ ← onFile "writefile" "flush" []; return n) := strS_wrong (b8 "x") [.ok (.int 1)] (by decide +kernel)
/-- An error is passed over. -/
theorem strS_wrong4 : ¬L1 StreamSendAt (fun d => tryX (streamSend d) ["ValueError"] fun _ => return .none) := strS_wrong (b8 "x") [boom] (by decide +kernel)
theorem strX_wrong {p : M V} (l) (d : look attrsX (p (tell l) (have_ [("self.readfile", .obj 1), ("self.writefile", .obj 2), ("self.process", .obj 3)])) ≠ look attrsX (streamShutdown (tell l) (have_ [("self.readfile", .obj 1), ("self.writefile", .obj 2), ("self.process", .obj 3)]))) : ¬L0 StreamShutdownAt p := no0 streamShutdown_iff attrsX _ _ d
/-- The process is not waited for. -/
theorem strX_wrong1 : ¬L0 StreamShutdownAt (do let _ ← onFile "readfile" "close" []; let _ ← onFile "writefile" "close" []; return .none) := strX_wrong [] (by decide +kernel)
/-- The input is closed first. -/
theorem strX_wrong2 : ¬L0 StreamShutdownAt (do let _ ← onFile "writefile" "close" []; let _ ← onFile "readfile" "close" []; let _ ← onFile "process" "wait" []; return .none) := strX_wrong [] (by decide +kernel)
/-- After an error the rest is closed all the same. -/
theorem strX_wrong3 : ¬L0 StreamShutdownAt (tryX streamShutdown ["ValueError"] fun e => do let _ ← onFile "writefile" "close" []; let _ ← onFile "process" "wait" []; raise e) := strX_wrong [boom] (by decide +kernel)
/-- The status of the process is given. -/
theorem strX_wrong4 : ¬L0 StreamShutdownAt (do let _ ← onFile "readfile" "close" []; let _ ← onFile "writefile" "close" []; onFile "process" "wait" []) := strX_wrong [okN, okN, .ok (.int 1)] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
