import PyLean.CoreLibs.HttpMod.RespWrong

/-! The rows of a connection: that the model does exactly what the statements say, and wrong functions that do not. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli

section
variable {ω U σ : Type} (W : World ω U)
theorem encodeE : ValH (EncodeNamedIs (U := U) (σ := σ)) (fun i => encodeNamed i.1 i.2) := valH encodeNamed_iff
theorem strip6E : ValH (Strip6Is (U := U) (σ := σ)) strip6 := valH strip6_iff
theorem hostportE (d : Int) : ValH (HostportIs (U := U) (σ := σ) d) (fun i => hostport d i.1 i.2) := valH (hostport_iff d)
theorem methodE : ValH (MethodIs (U := U) (σ := σ)) checkMethod := valH method_iff
theorem urlE : ValH (UrlIs (U := U) (σ := σ)) checkUrl := valH url_iff
theorem encodeRequestE : ValH (EncodeRequestIs (U := U) (σ := σ)) encodeRequest := valH ascii_iff
theorem connCloseE : ValH (U1 fun (_ : Unit) => ConnCloseIs W) (fun _ => connClose W) := valH fun _ s R k => connClose_iff W s R (k ())
theorem sendE : ValH (U1 (SendCIs W)) (sendC W) := valH fun v s R k => send_iff W (connect W) v s R (k ())
theorem tunnelE (c : C ω U Unit) : ValH (U1 fun (_ : Unit) => TunnelIs W c) (fun _ => tunnel W c) := valH fun _ s R k => tunnel_iff W c s R (k ())
theorem connect1E : ValH (U1 fun (_ : Unit) => Connect1Is W) (fun _ => connect1 W) := valH fun _ s R k => connect1_iff W s R (k ())
theorem connectSE : ValH (U1 fun (_ : Unit) => ConnectSIs W) (fun _ => connectS W) := valH fun _ s R k => connectS_iff W s R (k ())
theorem initCE : ValH (InitCIs (U := U) (σ := σ)) (fun i => newConn i.1 i.2) := valH initC_iff
theorem contextE : ValH (ContextIs W) (httpsContext W) := valH (context_iff W)
theorem initSE : ValH (InitSIs W) (newConnS W) := valH (initS_iff W)
theorem setTunnelE : ValH (SetTunnelIs W) (fun i => setTunnel W i.1 i.2.1 i.2.2) := valH (setTunnel_iff W)
theorem proxyE : ValH (ProxyIs W) (fun _ => proxyHeaders W) := valH (proxy_iff W)
theorem putheaderE : ValH (PutheaderIs W) (fun i => putheader W i.1 i.2) := valH (putheader_iff W)
theorem putrequestE : ValH (PutrequestIs W) (fun i => putrequest W i.1 i.2.1 i.2.2.1 i.2.2.2) := valH (putrequest_iff W)
/-- `for chunk in self._read_readable(f): body(chunk)`, for any body. -/
def ReadableIs (i : V U × (V U → C ω U Unit)) (s : CS ω U) (R : Out (Exc U) (CS ω U) Unit) (k : Unit → CS ω U → Prop) : Prop := BlocksIs W i.1 (fun x s k => Then (i.2 x s) R fun _ s => k s) s R (k ())
theorem readableE : ValH (ReadableIs W) (fun i => forBlocks W i.1 i.2) := valH fun i s R k => blocks_iff W i.1 s R (fun _ _ _ => Iff.rfl) (k ())
theorem outputE : ValH (U1 fun i : V U × Bool => OutputIs W i.1 i.2) (fun i => sendOutput W i.1 i.2) := valH fun i s R k => output_iff W i.1 i.2 s R (k ())
theorem endE : ValH (EndIs W) (fun i => endheaders W i.1 i.2) := valH (end_iff W)
theorem requestE : ValH (RequestIs W) (fun i => sendRequest W i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := valH (request_iff W)
/-- `request(method, url, body, headers, encode_chunked=...)` hands everything to `_send_request`. -/
theorem requestE' : ValH (RequestIs W) (fun i => request W i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2) := valH (request_iff W)
theorem getresponseE : ValH (GetresponseIs W) (fun _ => getresponse W) := valH (getresponse_iff W)
end
/-- `_get_content_length`, for every body and method. -/
def LengthE (f : ∀ ω U, World ω U → V U → PStr → Option Nat) : Prop := ∀ (ω U : Type) (W : World ω U) (b : V U) (m : PStr) (r : Option Nat), LengthIs W b m r ↔ r = f ω U W b m
theorem lengthE : LengthE (fun _ _ => contentLength) := fun _ _ W b m r => length_iff W b m r

/-- Wrong: the name not used; the message of `encode`; what does not fit left out. -/
theorem encodeWrong : ¬ ValH EncodeNamedIs (fun i => (encodeNamed i.1 (cs "data") : CC _)) ∧ ¬ ValH EncodeNamedIs (fun i => (lift (latin1 i.1) : CC _)) ∧ ¬ ValH EncodeNamedIs (fun i => (pure (i.1.filter (· < 256)) : CC _)) :=
  ⟨noC encodeE ([256], cs "body") (cs0) (by decide +kernel), noC encodeE ([256], cs "body") (cs0) (by decide +kernel), noC encodeE ([256], cs "body") (cs0) (by decide +kernel)⟩
/-- Wrong: the zone stays; the ']' is not put back; no assertion. -/
theorem strip6Wrong : ¬ ValH Strip6Is (fun b => (pure b : CC _)) ∧ ¬ ValH Strip6Is (fun b => (pure (b.takeWhile (· ≠ 37)) : CC _)) ∧ ¬ ValH Strip6Is (fun b => (pure (if 37 ∈ b then b.takeWhile (· ≠ 37) ++ [93] else b) : CC _)) :=
  ⟨noC strip6E (cs "[a%b]") (cs0) (by decide +kernel), noC strip6E (cs "[a%b]") (cs0) (by decide +kernel), noC strip6E (cs "a%b") (cs0) (by decide +kernel)⟩
/-- Wrong: always; twice; never. -/
theorem wrap6Wrong : ¬ Wrap6 (fun b => 91 :: b ++ [93]) ∧ ¬ Wrap6 (fun b => if 58 ∈ b then 91 :: b ++ [93] else b) ∧ ¬ Wrap6 id := by
  refine ⟨fun h => absurd (h []) (by decide), fun h => absurd (h [91, 58]) (by decide), fun h => absurd (h [58]) (by decide)⟩
/-- Wrong: the port not looked for; a ':' in the brackets; another default port; a port in the host although one is given. -/
theorem hostportWrong : ¬ ValH (HostportIs 80) (fun i => (hostport 80 (i.1.takeWhile (· ≠ 58)) i.2 : CC _)) ∧ ¬ ValH (HostportIs 80) (fun i => (if i.2 = none ∧ i.1 = cs "[::1]" then pure (cs "[:", 1) else hostport 80 i.1 i.2 : CC _)) ∧ ¬ ValH (HostportIs 80) (fun i => (hostport 443 i.1 i.2 : CC _)) ∧ ¬ ValH (HostportIs 80) (fun i => (hostport 80 i.1 none : CC _)) :=
  ⟨noC (hostportE 80) (cs "a:8", none) (cs0) (by decide +kernel), noC (hostportE 80) (cs "[::1]", none) (cs0) (by decide +kernel), noC (hostportE 80) (cs "a:", none) (cs0) (by decide +kernel), noC (hostportE 80) (cs "a:8", some 9) (cs0) (by decide +kernel)⟩
/-- Wrong: a space is bad; nothing is; only CR and LF are. -/
theorem methodWrong : ¬ ValH MethodIs (fun t => (checkUrl t : CC _)) ∧ ¬ ValH MethodIs (fun _ => (pure () : CC _)) ∧ ¬ ValH MethodIs (fun t => (if 10 ∈ t ∨ 13 ∈ t then checkMethod t else pure () : CC _)) :=
  ⟨noC methodE [32] (cs0) (by decide +kernel), noC methodE [10] (cs0) (by decide +kernel), noC methodE [0] (cs0) (by decide +kernel)⟩
/-- Wrong: the check of a method; no check of DEL; the last bad character in the text. -/
theorem urlWrong : ¬ ValH UrlIs (fun t => (checkMethod t : CC _)) ∧ ¬ ValH UrlIs (fun t => (checkUrl (t.filter (· ≠ 127)) : CC _)) ∧ ¬ ValH UrlIs (fun t => (match badUrl t.reverse with
      | some c => errH "InvalidURL" (cs "URL can't contain control characters. " ++ repr t ++ cs " (found at least " ++ repr [c] ++ cs ")")
      | none => pure () : CC _)) :=
  ⟨noC urlE [32] (cs0) (by decide +kernel), noC urlE [127] (cs0) (by decide +kernel), noC urlE [32, 9] (cs0) (by decide +kernel)⟩
/-- Wrong: Latin-1; what is not ASCII left out; no check. -/
theorem encodeRequestWrong : ¬ ValH EncodeRequestIs (fun t => (lift (latin1 t) : CC _)) ∧ ¬ ValH EncodeRequestIs (fun t => (pure (t.filter (· < 128)) : CC _)) ∧ ¬ ValH EncodeRequestIs (fun t => (pure t : CC _)) :=
  ⟨noC encodeRequestE [200] (cs0) (by decide +kernel), noC encodeRequestE [200] (cs0) (by decide +kernel), noC encodeRequestE [200] (cs0) (by decide +kernel)⟩
def full : CS Sm Nat := { cs0 { phase := .sent, response := some 0 } with rs := [{ fp := some 70 }] }
/-- Wrong: the response is not closed; nor the socket; an exception of the socket leaves the response open; the state stays. -/
theorem connCloseWrong : ¬ ValH (U1 fun (_ : Unit) => ConnCloseIs T) (fun _ => do setC (fun c => { c with response := none }); connClose T) ∧ ¬ ValH (U1 fun (_ : Unit) => ConnCloseIs T) (fun _ => do setC (fun c => { c with sock := none }); connClose T) ∧
    ¬ ValH (U1 fun (_ : Unit) => ConnCloseIs T) (fun _ => do
      setC fun c => { c with phase := .idle, sock := none }
      call (T.close 60)
      connClose T) ∧ ¬ ValH (U1 fun (_ : Unit) => ConnCloseIs T) (fun _ => do let p := (← getH).c.phase; connClose T; setC fun c => { c with phase := p }) :=
  ⟨noC (connCloseE T) () full (by decide +kernel), noC (connCloseE T) () full (by decide +kernel), noC (connCloseE T) () { full with ext := failing [(10, 9)] } (by decide +kernel), noC (connCloseE T) () full (by decide +kernel)⟩
def it (l : List (V Nat)) : Sm := { items := l }
/-- Wrong: a closed connection is always NotConnected; a file is sent as it is; a TypeError passes; every exception means the items. -/
theorem sendWrong : ¬ ValH (U1 (SendCIs T)) (send T (errH "NotConnected" [])) ∧ ¬ ValH (U1 (SendCIs T)) (fun v => do call (T.auditSend v); onSock "sendall" fun u => T.sendall u v) ∧
    ¬ ValH (U1 (SendCIs T)) (fun v => if v.hasRead T then sendC T v else do call (T.auditSend v); onSock "sendall" fun u => T.sendall u v) ∧ ¬ ValH (U1 (SendCIs T)) (fun v => tryX (sendC T v) fun _ => some (forIn T v fun d => onSock "sendall" fun u => T.sendall u d)) :=
  ⟨noC (sendE T) (.bytes [1]) { ext := {} } (by decide +kernel), noC (sendE T) (.other 20) (cs0 {} (it [.bytes [1]])) (by decide +kernel), noC (sendE T) (.int 1) (cs0 {} (failing [(19, 1)])) (by decide +kernel), noC (sendE T) (.bytes [1]) (cs0 {} (failing [(19, 9)])) (by decide +kernel)⟩
def tun : Conn Nat := { tunnelHost := some (cs "t"), tunnelPort := 8, tunnelHeaders := [([97], .str [98])] }
def ans (l : List Bytes) (e : Sm := {}) : Sm := { e with inp := l }
/-- Wrong: the headers not sent; any status will do; the response stays open; the lines are not kept; bad hosts pass. -/
theorem tunnelWrong : let X := errH "modelFuel" []
    ¬ ValH (U1 fun (_ : Unit) => TunnelIs T X) (fun _ => do setC (fun c => { c with tunnelHeaders := [] }); tunnel T X; setC fun c => { c with tunnelHeaders := tun.tunnelHeaders }) ∧ ¬ ValH (U1 fun (_ : Unit) => TunnelIs T X) (fun _ => tryX (tunnel T X) fun e => if isExc T e "OSError" then some (pure ()) else none) ∧
    ¬ ValH (U1 fun (_ : Unit) => TunnelIs T X) (fun _ => do tunnel T X; setH fun s => { s with rs := s.rs.map fun r => { r with fp := some 70 } }) ∧ ¬ ValH (U1 fun (_ : Unit) => TunnelIs T X) (fun _ => do tunnel T X; setC fun c => { c with rawProxy := none }) ∧
    ¬ ValH (U1 fun (_ : Unit) => TunnelIs T X) (fun _ => tryX (tunnel T X) fun e => match e with | .py "ValueError" _ => some (pure ()) | _ => none) := by
  intro X
  exact ⟨noC (tunnelE T X) () (cs0 tun (ans [ok1, nl])) (by decide +kernel), noC (tunnelE T X) () (cs0 tun (ans [cs "HTTP/1.1 404 No", nl])) (by decide +kernel), noC (tunnelE T X) () (cs0 tun (ans [ok1, nl])) (by decide +kernel), noC (tunnelE T X) () (cs0 tun (ans [ok1, ab, nl])) (by decide +kernel),
    noC (tunnelE T X) () (cs0 { tun with tunnelHost := some [32] }) (by decide +kernel)⟩
/-- Wrong: every exception of TCP_NODELAY passes; none does; no tunnel; no audit event. -/
theorem connect1Wrong : ¬ ValH (U1 fun (_ : Unit) => Connect1Is T) (fun _ => connect1 { T with isA := fun _ _ => true, noProto := fun _ => true }) ∧ ¬ ValH (U1 fun (_ : Unit) => Connect1Is T) (fun _ => connect1 { T with noProto := fun _ => false }) ∧
    ¬ ValH (U1 fun (_ : Unit) => Connect1Is T) (fun _ => do
      let h := (← getH).c.tunnelHost
      setC fun c => { c with tunnelHost := none }
      connect1 T
      setC fun c => { c with tunnelHost := h }) ∧ ¬ ValH (U1 fun (_ : Unit) => Connect1Is T) (fun _ => connect1 { T with auditConnect := fun _ _ e => (.ok (), e) }) :=
  ⟨noC (connect1E T) () { ext := failing [(17, 9)] } (by decide +kernel), noC (connect1E T) () { ext := failing [(17, 3)] } (by decide +kernel), noC (connect1E T) () { c := tun, ext := ans [ok1, nl] } (by decide +kernel), noC (connect1E T) () { ext := {} } (by decide +kernel)⟩
def tls : Conn Nat := { https := true, context := some 80, host := cs "h" }
/-- Wrong: the socket is not wrapped; always for the host of the connection; wrapped before the tunnel. -/
theorem connectSWrong : ¬ ValH (U1 fun (_ : Unit) => ConnectSIs T) (fun _ => connect1 T) ∧ ¬ ValH (U1 fun (_ : Unit) => ConnectSIs T) (fun _ => do
      connect1 T
      let v ← call (T.wrap 80 60 (← getH).c.host)
      setC fun c => { c with sock := some v }) ∧ ¬ ValH (U1 fun (_ : Unit) => ConnectSIs T) (fun _ => do
      let h := (← getH).c.tunnelHost
      setC fun c => { c with tunnelHost := none }
      connectS T
      setC fun c => { c with tunnelHost := h }
      tunnel T (pure ())) :=
  ⟨noC (connectSE T) () { c := tls, ext := {} } (by decide +kernel), noC (connectSE T) () { c := { tls with tunnelHost := some (cs "t") }, ext := ans [ok1, nl] } (by decide +kernel), noC (connectSE T) () { c := { tls with tunnelHost := some (cs "t") }, ext := ans [ok1, nl] } (by decide +kernel)⟩
/-- Wrong: the port 80 for every class; the host not checked; the limit on headers lost. -/
theorem initCWrong : ¬ ValH InitCIs (fun i => (newConn 80 i.2 : CC _)) ∧ ¬ ValH InitCIs (fun i => (do
      let q ← hostport i.1 i.2.host i.2.port
      return { (← newConn i.1 { i.2 with host := [] }) with host := q.1, port := q.2 } : CC _)) ∧ ¬ ValH InitCIs (fun i => (newConn i.1 { i.2 with maxHeaders := none } : CC _)) :=
  ⟨noC initCE (443, { host := cs "h" }) (cs0) (by decide +kernel), noC initCE (80, { host := [32] }) (cs0) (by decide +kernel), noC initCE (80, { host := cs "h", maxHeaders := some 5 }) (cs0) (by decide +kernel)⟩
/-- Wrong: the protocol always offered; never; post_handshake_auth not looked at. -/
theorem contextWrong : ¬ ValH (ContextIs T) (fun _ => httpsContext T 11) ∧ ¬ ValH (ContextIs T) (fun _ => httpsContext T 10) ∧ ¬ ValH (ContextIs T) (httpsContext { T with hasPha := fun _ e => (.ok false, e) }) :=
  ⟨noC (contextE T) 10 (cs0) (by decide +kernel), noC (contextE T) 11 (cs0) (by decide +kernel), noC (contextE T) 11 (cs0) (by decide +kernel)⟩
/-- Wrong: always a new context; no context; the port 80. -/
theorem initSWrong : ¬ ValH (InitSIs T) (fun a => newConnS T { a with context := none }) ∧ ¬ ValH (InitSIs T) (fun a => newConn 443 a) ∧ ¬ ValH (InitSIs T) (fun a => do return { (← newConnS T { a with port := some (a.port.getD 80) }) with https := true }) :=
  ⟨noC (initSE T) { host := cs "h", context := some 81 } (cs0) (by decide +kernel), noC (initSE T) { host := cs "h" } (cs0) (by decide +kernel), noC (initSE T) { host := cs "h" } (cs0) (by decide +kernel)⟩
def cold : CS Sm Nat := { ext := {} }
/-- Wrong: allowed with a socket; a Host although there is one in other letters; no Host; the headers lost. -/
theorem setTunnelWrong : ¬ ValH (SetTunnelIs T) (fun i => do setC (fun c => { c with sock := none }); setTunnel T i.1 i.2.1 i.2.2) ∧ ¬ ValH (SetTunnelIs T) (fun i => do
      setTunnel T i.1 i.2.1 []
      setC fun c => { c with tunnelHeaders := i.2.2 ++ c.tunnelHeaders }) ∧ ¬ ValH (SetTunnelIs T) (fun i => do setTunnel T i.1 i.2.1 i.2.2; setC fun c => { c with tunnelHeaders := i.2.2 }) ∧ ¬ ValH (SetTunnelIs T) (fun i => setTunnel T i.1 i.2.1 []) :=
  ⟨noC (setTunnelE T) (cs "t", none, []) (cs0) (by decide +kernel), noC (setTunnelE T) (cs "t", none, [(cs "HOST", .none)]) cold (by decide +kernel), noC (setTunnelE T) (cs "t", none, []) cold (by decide +kernel), noC (setTunnelE T) (cs "t", none, [([97], .none)]) cold (by decide +kernel)⟩
/-- Wrong: a message without lines before a tunnel; None always; the first line only. -/
theorem proxyWrong : ¬ ValH (ProxyIs T) (fun _ => do return some (← parseLines T ((← getH).c.rawProxy.getD []))) ∧ ¬ ValH (ProxyIs T) (fun _ => pure none) ∧ ¬ ValH (ProxyIs T) (fun _ => do setC (fun c => { c with rawProxy := c.rawProxy.map (·.take 1) }); proxyHeaders T) :=
  ⟨noC (proxyE T) () (cs0) (by decide +kernel), noC (proxyE T) () (cs0 { rawProxy := some [ab] }) (by decide +kernel), noC (proxyE T) () (cs0 { rawProxy := some [ab, ab] }) (by decide +kernel)⟩
/-- Wrong: in every state; the name not checked; only the first value; the values joined by a comma; a value with a line feed passes. -/
theorem putheaderWrong : ¬ ValH (PutheaderIs T) (fun i => do setC (fun c => { c with phase := .started }); putheader T i.1 i.2) ∧ ¬ ValH (PutheaderIs T) (fun i => tryX (putheader T i.1 i.2) fun e => if isExc T e "ValueError" then some (pure ()) else none) ∧
    ¬ ValH (PutheaderIs T) (fun i => putheader T i.1 (i.2.take 1)) ∧ ¬ ValH (PutheaderIs T) (fun i => do
      if i.2.length = 2 then output (cs "a: b,c") else putheader T i.1 i.2) ∧ ¬ ValH (PutheaderIs T) (fun i => if i.2 = [.str [10]] then output (cs "a: \n") else putheader T i.1 i.2) :=
  ⟨noC (putheaderE T) (.inl [97], []) (cs0) (by decide +kernel), noC (putheaderE T) (.inl [58], []) (st0) (by decide +kernel), noC (putheaderE T) (.inl [97], [.str [98], .str [99]]) (st0) (by decide +kernel), noC (putheaderE T) (.inl [97], [.str [98], .str [99]]) (st0) (by decide +kernel),
   noC (putheaderE T) (.inl [97], [.str [10]]) (st0) (by decide +kernel)⟩
def G : PStr := cs "G"
/-- Wrong: in every state; Host always, or never; no Accept-Encoding; an empty target stays empty; a closed response still counts. -/
theorem putrequestWrong : ¬ ValH (PutrequestIs T) (fun i => do setC (fun c => { c with phase := .idle }); putrequest T i.1 i.2.1 i.2.2.1 i.2.2.2) ∧ ¬ ValH (PutrequestIs T) (fun i => putrequest T i.1 i.2.1 false i.2.2.2) ∧ ¬ ValH (PutrequestIs T) (fun i => putrequest T i.1 i.2.1 true i.2.2.2) ∧
    ¬ ValH (PutrequestIs T) (fun i => putrequest T i.1 i.2.1 i.2.2.1 true) ∧ ¬ ValH (PutrequestIs T) (fun i => do putrequest T i.1 i.2.1 i.2.2.1 i.2.2.2; setC fun c => { c with method := none }) ∧ ¬ ValH (PutrequestIs T) (fun i => do let r := (← getH).c.response; putrequest T i.1 i.2.1 i.2.2.1 i.2.2.2; setC fun c => { c with response := r }) :=
  ⟨noC (putrequestE T) (G, [], true, true) (st0) (by decide +kernel), noC (putrequestE T) (G, [], true, true) (cs0) (by decide +kernel), noC (putrequestE T) (G, [], false, true) (cs0) (by decide +kernel), noC (putrequestE T) (G, [], true, false) (cs0) (by decide +kernel), noC (putrequestE T) (G, [], true, true) (cs0) (by decide +kernel),
   noC (putrequestE T) (G, [], true, true) { cs0 { response := some 0 } with rs := [{}] } (by decide +kernel)⟩
/-- Wrong: one block; a text file as it is; all blocks before the first body. -/
theorem readableWrong : ¬ ValH (ReadableIs T) (fun i => do match ← nextBlock T i.1 with | some d => i.2 d | none => pure ()) ∧ ¬ ValH (ReadableIs T) (fun i => forBlocks { T with isText := fun _ => false } i.1 i.2) ∧ ¬ ValH (ReadableIs T) (fun i => do
      match ← nextBlock T i.1 with
      | some d => match ← nextBlock T i.1 with
        | some d' => do i.2 d; i.2 d'
        | none => i.2 d
      | none => pure ()) := by
  exact ⟨noC (readableE T) (.other 20, sendC T) (cs0 {} (it [.bytes [1], .bytes [2]])) (by decide +kernel), noC (readableE T) (.other 21, sendC T) (cs0 {} (it [.str [1]])) (by decide +kernel), noC (readableE T) (.other 20, sendC T) (cs0 {} (it [.bytes [1]])) (by decide +kernel)⟩
def buf1 : CS Sm Nat := cs0 { buffer := [[97]] }
/-- Wrong: the lines stay; no last chunk; never chunked; the body in one `send` with the head. -/
theorem outputWrong : ¬ ValH (U1 fun i : V Nat × Bool => OutputIs T i.1 i.2) (fun i => do sendOutput T i.1 i.2; setC fun c => { c with buffer := [[97]] }) ∧ ¬ ValH (U1 fun i : V Nat × Bool => OutputIs T i.1 i.2) (fun i => do sendOutput T .none false; sendChunk T i.2 i.1) ∧
    ¬ ValH (U1 fun i : V Nat × Bool => OutputIs T i.1 i.2) (fun i => sendOutput T i.1 false) ∧ ¬ ValH (U1 fun i : V Nat × Bool => OutputIs T i.1 i.2) (fun i => match i.1 with
      | .bytes b => do setC (fun c => { c with buffer := [] }); sendC T (.bytes (cs "a\r\n\r\n" ++ b))
      | b => sendOutput T b i.2) :=
  ⟨noC (outputE T) (.none, false) buf1 (by decide +kernel), noC (outputE T) (.bytes [1], true) buf1 (by decide +kernel), noC (outputE T) (.bytes [1], true) buf1 (by decide +kernel), noC (outputE T) (.bytes [1], false) buf1 (by decide +kernel)⟩
/-- Wrong: in every state; the state changed only after the body is sent; the body not sent. -/
theorem endWrong : ¬ ValH (EndIs T) (fun i => do setC (fun c => { c with phase := .started }); endheaders T i.1 i.2) ∧ ¬ ValH (EndIs T) (fun i => do
      if (← getH).c.phase = .started then do sendOutput T i.1 i.2; setC fun c => { c with phase := .sent }
      else errH "CannotSendHeader" []) ∧ ¬ ValH (EndIs T) (fun i => endheaders T .none i.2) :=
  ⟨noC (endE T) (.none, false) (cs0) (by decide +kernel), noC (endE T) (.none, false) { (st0) with ext := failing [(19, 9)] } (by decide +kernel), noC (endE T) (.bytes [1], false) (st0) (by decide +kernel)⟩
abbrev Req := PStr × PStr × V Nat × List (PStr × V Nat) × Bool
/-- Wrong: Host twice; no framing of the body; the headers not sent; always chunked; a text as it is. -/
theorem requestWrong : ¬ ValH (RequestIs T) (fun i : Req => do putrequest T i.1 i.2.1 false false; let c ← framed T i.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2; deliver T i.2.2.1 i.2.2.2.1 c) ∧
    ¬ ValH (RequestIs T) (fun i : Req => do putrequest T i.1 i.2.1 false false; deliver T i.2.2.1 i.2.2.2.1 false) ∧ ¬ ValH (RequestIs T) (fun i : Req => sendRequest T i.1 i.2.1 i.2.2.1 [] i.2.2.2.2) ∧ ¬ ValH (RequestIs T) (fun i : Req => sendRequest T i.1 i.2.1 i.2.2.1 i.2.2.2.1 true) ∧
    ¬ ValH (RequestIs T) (fun i : Req => sendRequest T i.1 i.2.1 (match i.2.2.1 with | .str t => .bytes t | b => b) i.2.2.2.1 i.2.2.2.2) :=
  ⟨noC (requestE T) (G, [], .none, [(cs "HOST", .str [98])], false) (cs0) (by decide +kernel), noC (requestE T) (G, [], .bytes [1], [], false) (cs0) (by decide +kernel), noC (requestE T) (G, [], .none, [([97], .str [98])], false) (cs0) (by decide +kernel),
   noC (requestE T) (G, [], .bytes [1], [(cs "transfer-encoding", .str [98])], false) (cs0) (by decide +kernel), noC (requestE T) (G, [], .str [256], [], false) (cs0) (by decide +kernel)⟩
def sent (l : List Bytes) (e : Sm := {}) : CS Sm Nat := cs0 { phase := .sent, method := some G } (ans l e)
/-- Wrong: in every state; the connection is never closed; always closed; the limit on headers lost; the response stays open after an exception; every exception closes the connection. -/
theorem getresponseWrong : ¬ ValH (GetresponseIs T) (fun _ => do setC (fun c => { c with phase := .sent }); getresponse T) ∧ ¬ ValH (GetresponseIs T) (fun _ => do let i ← getresponse T; setC (fun c => { c with sock := some 60 }); pure i) ∧ ¬ ValH (GetresponseIs T) (fun _ => do let i ← getresponse T; connClose T; pure i) ∧
    ¬ ValH (GetresponseIs T) (fun _ => do
      let m := (← getH).c.maxHeaders
      setC fun c => { c with maxHeaders := none }
      let i ← getresponse T
      setC fun c => { c with maxHeaders := m }
      pure i) ∧ ¬ ValH (GetresponseIs T) (fun _ => do
      let i ← makeResp T 0
      onResp i (begin T none)
      setC fun c => { c with phase := .idle, response := some i }
      pure i) ∧ ¬ ValH (GetresponseIs T) (fun _ => tryX (getresponse T) fun e => some (do connClose T; raise e)) :=
  ⟨noC (getresponseE T) () (cs0 {} (ans [ok1, nl])) (by decide +kernel), noC (getresponseE T) () (sent [ok1, nl]) (by decide +kernel), noC (getresponseE T) () (sent [ok1, nl] (hd [(cs "content-length", cs "1")])) (by decide +kernel),
   noC (getresponseE T) () { sent [ok1, ab, nl] with c := { (sent []).c with maxHeaders := some 0 } } (by decide +kernel), noC (getresponseE T) () (sent [cs "x"]) (by decide +kernel), noC (getresponseE T) () (sent [cs "x"]) (by decide +kernel)⟩
/-- Wrong: 0 for every method; the length of a file is 0; `len` of a buffer; None for a text. -/
theorem lengthWrong : ¬ LengthE (fun _ _ W b m => if b.isNone then some 0 else contentLength W b m) ∧ ¬ LengthE (fun _ _ W b m => if b.hasRead W then some 0 else contentLength W b m) ∧ ¬ LengthE (fun _ _ W b m => if (b.nbytes W).isSome then some 2 else contentLength W b m) ∧
    ¬ LengthE (fun _ _ W b m => match b with | .str _ => none | b => contentLength W b m) := by
  have key (f : ∀ ω U, World ω U → V U → PStr → Option Nat) (b : V Nat) (h : f Sm Nat T b G ≠ contentLength T b G) : ¬ LengthE f := fun g => h ((lengthE Sm Nat T b G _).1 ((g Sm Nat T b G _).2 rfl))
  exact ⟨key _ .none (by decide +kernel), key _ (.other 20) (by decide +kernel), key _ (.other 22) (by decide +kernel), key _ (.str []) (by decide +kernel)⟩

end PyLean.CoreLibs.HttpMod
