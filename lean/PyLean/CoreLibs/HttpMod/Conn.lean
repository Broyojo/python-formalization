import PyLean.CoreLibs.HttpMod.Resp

/-! HTTPConnection and HTTPSConnection. Lib/http/client.py, CPython 3.15.2. -/

namespace PyLean.CoreLibs.HttpMod

open PyLean PyLean.CoreLibs.Cli

/-- `_CS_IDLE`, `_CS_REQ_STARTED`, `_CS_REQ_SENT`, :98-100. -/
inductive Phase where
  | idle | started | sent
  deriving DecidableEq, Repr
def Phase.text : Phase → PStr
  | .idle => cs "Idle" | .started => cs "Request-started" | .sent => cs "Request-sent"

/-- A connection. -/
structure Conn (U : Type) where
  /-- Whether it is an HTTPSConnection, and its `_context`. -/
  https : Bool := false
  context : Option U := none
  host : PStr := []
  port : Int := 80
  timeout : V U := .none
  source : V U := .none
  blocksize : V U := .int 8192
  sock : Option U := none
  buffer : List Bytes := []
  /-- `__response`: the number of the response. -/
  response : Option Nat := none
  phase : Phase := .idle
  method : Option PStr := none
  tunnelHost : Option PStr := none
  tunnelPort : Int := 0
  tunnelHeaders : List (PStr × V U) := []
  rawProxy : Option (List Bytes) := none
  maxHeaders : Option Int := none
  /-- Attributes of the class, that a caller or a subclass may change: `debuglevel`, `default_port`, `auto_open`, `_http_vsn`, `_http_vsn_str`. -/
  debug : Int := 0
  defaultPort : Int := 80
  autoOpen : Bool := true
  vsn : Int := 11
  vsnStr : PStr := cs "HTTP/1.1"
  deriving DecidableEq, Repr, Inhabited

/-- A connection, all responses that it made, and everything outside. -/
structure CS (ω U : Type) where
  c : Conn U := {}
  rs : List (Resp U) := []
  ext : ω
instance {ω U : Type} : HasExt (CS ω U) ω := ⟨CS.ext, fun e s => { s with ext := e }⟩
abbrev C (ω U α : Type) := XM (Exc U) (CS ω U) α

section
variable {ω U : Type} (W : World ω U)

def setC (f : Conn U → Conn U) : C ω U Unit := setH fun s => { s with c := f s.c }
/-- A method of the response `i`. -/
def onResp {α : Type} (i : Nat) (m : M ω U α) : C ω U α := fun s =>
  let o := m { r := s.rs.getD i {}, ext := s.ext }
  (o.1, { s with rs := s.rs.set i o.2.r, ext := o.2.ext })
/-- `self.sock.name(...)`. -/
def onSock {α : Type} (name : String) (f : U → Op ω U α) : C ω U α := do
  let s ← getH
  match s.c.sock with
  | some u => call (f u)
  | none => errH "AttributeError" (cs "'NoneType' object has no attribute '" ++ cs name ++ cs "'")
def debugC (t : PStr) : C ω U Unit := do
  let s ← getH
  if s.c.debug > 0 then call (W.print t) else pure ()

/-! ### Values -/

def V.hasRead : V U → Bool
  | .other u => W.hasRead u
  | _ => false
def V.isText : V U → Bool
  | .other u => W.isText u
  | _ => false
/-- `memoryview(v).nbytes`, with none for the TypeError. -/
def V.nbytes : V U → Option Nat
  | .bytes b => some b.length
  | .other u => W.nbytes u
  | _ => Option.none
def V.isNone : V U → Bool
  | .none => true
  | _ => false
def V.iterable : V U → Bool
  | .bytes _ | .str _ => true
  | .other u => W.iterable u
  | _ => false
def truthV : V U → C ω U Bool
  | .none => pure false
  | .bytes b => pure (decide (b ≠ []))
  | .str s => pure (decide (s ≠ []))
  | .int n => pure (decide (n ≠ 0))
  | .other u => call (W.truth u)
def reprV : V U → C ω U PStr
  | .none => pure (cs "None")
  | .bytes b => pure (brepr b)
  | .str s => pure (repr s)
  | .int n => pure (intText n)
  | .other u => call (W.repr u)
/-- `str(v)`. -/
def strV : V U → C ω U PStr
  | .str s => pure s
  | .other u => call (W.str u)
  | v => reprV W v
def typeV : V U → PStr
  | .none => cs "<class 'NoneType'>" | .bytes _ => cs "<class 'bytes'>" | .str _ => cs "<class 'str'>" | .int _ => cs "<class 'int'>"
  | .other u => W.typeRepr u
/-- `v.encode("iso-8859-1")`. -/
def encodeV : V U → C ω U (V U)
  | .str s => do return .bytes (← lift (latin1 s))
  | .other u => call (W.encode u "iso-8859-1")
  | .none => errH "AttributeError" (cs "'NoneType' object has no attribute 'encode'")
  | .bytes _ => errH "AttributeError" (cs "'bytes' object has no attribute 'encode'")
  | .int _ => errH "AttributeError" (cs "'int' object has no attribute 'encode'")
/-- `'...%r' % v`: a tuple is the arguments. -/
def percentR (v : V U) : C ω U PStr := match v with
  | .other u => match W.tuple u with
    | none => call (W.repr u)
    | some [x] => reprV W x
    | some [] => errH "TypeError" (cs "not enough arguments for format string (required 1, got 0)")
    | some l => errH "TypeError" (cs "not all arguments converted during string formatting (required 1, got " ++ intText l.length ++ cs ")")
  | v => reprV W v

/-! ### Names and checks -/

/-- The index of the last `c`, or -1. -/
def rfind (c : Nat) (s : PStr) : Int := if c ∈ s then (s.length : Int) - 1 - (s.reverse.takeWhile (· ≠ c)).length else -1
/-- `_get_hostport`, :977-995. -/
def hostport {σ : Type} (dflt : Int) (host : PStr) (port : Option Int) : XM (Exc U) σ (PStr × Int) := do
  let (host, port) ← (match port with
    | some p => pure (host, p)
    | none =>
      let i := rfind 58 host
      let j := rfind 93 host
      if i > j then do
        let t := host.drop (i + 1).toNat
        let p ← (match intOfStr t with
          | some p => pure p
          | none => if t = [] then pure dflt else errH "InvalidURL" (cs "nonnumeric port: '" ++ t ++ cs "'"))
        pure (host.take i.toNat, p)
      else pure (host, dflt))
  pure (if host.head? = some 91 ∧ host.getLast? = some 93 then (host.drop 1).dropLast else host, port)
/-- `_wrap_ipv6`, :1000-1003. -/
def wrap6 (ip : Bytes) : Bytes := if 58 ∈ ip ∧ ip.head? ≠ some 91 then 91 :: ip ++ [93] else ip
/-- `_strip_ipv6_iface`, :187-193. -/
def strip6 {σ : Type} (b : Bytes) : XM (Exc U) σ Bytes :=
  let h := b.takeWhile (· ≠ 37)
  if 37 ∈ b then
    if h.head? = some 91 then pure (h ++ [93]) else errH "AssertionError" (brepr h)
  else pure b
/-- `_contains_disallowed_url_pchar_re`, :159, and `_contains_disallowed_method_pchar_re`, :166: the first match. -/
def badUrl (s : PStr) : Option Nat := s.find? fun c => c ≤ 32 || c = 127
def badMethod (s : PStr) : Option Nat := s.find? fun c => c ≤ 31
/-- `_validate_method`, `_validate_path` and `_validate_host`, :1329-1352. -/
def checkMethod {σ : Type} (m : PStr) : XM (Exc U) σ Unit := match badMethod m with
  | some c => errH "ValueError" (cs "method can't contain control characters. " ++ repr m ++ cs " (found at least " ++ repr [c] ++ cs ")")
  | none => pure ()
def checkUrl {σ : Type} (m : PStr) : XM (Exc U) σ Unit := match badUrl m with
  | some c => errH "InvalidURL" (cs "URL can't contain control characters. " ++ repr m ++ cs " (found at least " ++ repr [c] ++ cs ")")
  | none => pure ()
/-- `_is_legal_header_name`, :151. -/
def legalName : Bytes → Bool
  | [] => false
  | c :: l => c ≠ 58 && !asciiWs c && l.all fun c => c ≠ 58 && c ≠ 13 && c ≠ 10
/-- `_is_illegal_header_value`, :152: a line feed that no space or tab follows, or a carriage return that neither these nor a line feed follow. -/
def illegalValue : Bytes → Bool
  | [] => false
  | c :: l =>
    let sp := l.head? = some 32 || l.head? = some 9
    (c = 10 && !sp) || (c = 13 && !(sp || l.head? = some 10)) || illegalValue l

/-! ### Closing, sending -/

/-- `close`, :1075-1087. -/
def connClose : C ω U Unit := do
  setC fun c => { c with phase := .idle }
  finallyX (do
    let s ← getH
    match s.c.sock with
    | some u => do
      setC fun c => { c with sock := none }
      call (W.close u)
    | none => pure ()) (do
    let s ← getH
    match s.c.response with
    | some i => do
      setC fun c => { c with response := none }
      onResp i (closeR W)
    | none => pure ())
/-- One item of `while datablock := f.read(self.blocksize)`, encoded for a text file, :1109-1111 and :1139-1141. -/
def nextBlock (f : V U) : C ω U (Option (V U)) := do
  let s ← getH
  let d ← (match f with
    | .other u => call (W.readBody u s.c.blocksize)
    | _ => errH "AttributeError" (cs "~"))
  if ← truthV W d then do
    if f.isText W then do return some (← encodeV W d)
    else pure (some d)
  else pure none
/-- `for x in v: body(x)`. -/
def forIn (v : V U) (body : V U → C ω U Unit) : C ω U Unit := do
  let it ← call (W.iter v)
  iterX (call (W.next it)) body (.py "modelFuel" []) W.fuel
/-- `send`, :1089-1124, with `connect` for the method of the connection. -/
def send (connect : C ω U Unit) (data : V U) : C ω U Unit := do
  let s ← getH
  if s.c.sock = none then (if s.c.autoOpen then connect else errH "NotConnected" []) else pure ()
  let s ← getH
  if s.c.debug > 0 then do
    let r ← reprV W data
    call (W.print (cs "send: " ++ r))
  else pure ()
  if data.hasRead W then do
    debugC W (cs "sending a readable")
    if data.isText W then debugC W (cs "encoding file using iso-8859-1") else pure ()
    iterX (nextBlock W data) (fun d => do
      call (W.auditSend d)
      onSock "sendall" fun u => W.sendall u d) (.py "modelFuel" []) W.fuel
  else do
    call (W.auditSend data)
    tryX (onSock "sendall" fun u => W.sendall u data) fun e => if isExc W e "TypeError" then some (
      if data.iterable W then forIn W data fun d => onSock "sendall" fun u => W.sendall u d
      else errH "TypeError" (cs "data should be a bytes-like object or an iterable, got " ++ typeV W data)) else none

/-! ### Connecting -/

/-- `m`, and then `close` of the response `i` in any case. -/
def closing {α : Type} (i : Nat) (m : C ω U α) : C ω U α := finallyX m (onResp i (closeR W))
/-- One header of the CONNECT request, :1014-1021. -/
def tunnelLine (h : PStr × V U) : C ω U Bytes := do
  let n ← lift (latin1 h.1)
  let t ← strV W h.2
  let v ← lift (latin1 t)
  if ¬ legalName n then errH "ValueError" (cs "Invalid header name " ++ brepr n)
  else if illegalValue v then errH "ValueError" (cs "Invalid header value " ++ brepr v)
  else pure (n ++ cs ": " ++ v ++ [13, 10])
def mapX {E σ α β : Type} (f : α → XM E σ β) : List α → XM E σ (List β)
  | [] => pure []
  | a :: l => do let b ← f a; let bs ← mapX f l; pure (b :: bs)
/-- `response_class(self.sock, ...)`: the number of the new response. -/
def makeResp (debug : Int) : C ω U Nat := do
  let s ← getH
  let r ← (match s.c.sock with
    | some u => newResp W u debug s.c.method
    | none => errH "AttributeError" (cs "'NoneType' object has no attribute 'makefile'"))
  let s ← getH
  setH fun s => { s with rs := s.rs ++ [r] }
  pure s.rs.length
/-- The body of `_tunnel` after its response is made, :1031-1041: first what follows the header lines `l`. -/
def answerLines (q : PStr × Int × PStr) (l : List Bytes) : C ω U Unit := do
  setC fun c => { c with rawProxy := some l }
  let s ← getH
  if s.c.debug > 0 then eachX (fun h => do
    let t ← call (W.utf8 h)
    call (W.print (cs "header: " ++ t))) l
  else pure ()
  if q.2.1 ≠ 200 then do
    connClose W
    errH "OSError" (cs "Tunnel connection failed: " ++ intText q.2.1 ++ cs " " ++ stripBy isWs q.2.2)
  else pure ()
def answer (i : Nat) : C ω U Unit := do
  let q ← onResp i (readStatus W)
  let s ← getH
  let l ← (match (s.rs.getD i {}).fp with
    | some u => readHeaders W u s.c.maxHeaders
    | none => errH "AttributeError" (cs "'NoneType' object has no attribute 'readline'"))
  answerLines W q l
/-- `_tunnel`, :1005-1044. -/
def tunnel (connect : C ω U Unit) : C ω U Unit := do
  let s ← getH
  let host := s.c.tunnelHost.getD []
  if (badUrl host).isSome then errH "ValueError" (cs "Tunnel host can't contain control characters " ++ repr host)
  else do
    let h ← call (W.idna host)
    let v ← lift (ascii s.c.vsnStr)
    let l ← mapX (tunnelLine W) s.c.tunnelHeaders
    send W connect (.bytes (cs "CONNECT " ++ wrap6 h ++ cs ":" ++ intText s.c.tunnelPort ++ cs " " ++ v ++ [13, 10] ++ l.flatten ++ [13, 10]))
    let i ← makeResp W 0
    closing W i (answer W i)
/-- `HTTPConnection.connect`, :1060-1073. The socket is there when `_tunnel` sends. -/
def connect1 : C ω U Unit := do
  let s ← getH
  call (W.auditConnect s.c.host s.c.port)
  let u ← call (W.create s.c.host s.c.port s.c.timeout s.c.source)
  setC fun c => { c with sock := some u }
  tryX (call (W.nodelay u)) fun e => if isExc W e "OSError" ∧ W.noProto e then some (pure ()) else none
  let s ← getH
  if (s.c.tunnelHost.getD []) ≠ [] then tunnel W (errH "modelFuel" []) else pure ()
/-- `HTTPSConnection.connect`, :1533-1544. -/
def connectS : C ω U Unit := do
  connect1 W
  let s ← getH
  let name := if (s.c.tunnelHost.getD []) ≠ [] then s.c.tunnelHost.getD [] else s.c.host
  match s.c.context, s.c.sock with
  | some x, some u => do
    let v ← call (W.wrap x u name)
    setC fun c => { c with sock := some v }
  | _, _ => errH "AttributeError" (cs "~")
/-- `self.connect()`. -/
def connect : C ω U Unit := do
  let s ← getH
  if s.c.https then connectS W else connect1 W
def sendC (data : V U) : C ω U Unit := send W (connect W) data

/-! ### Making one -/

structure Args (U : Type) where
  host : PStr
  port : Option Int := none
  timeout : V U := .none
  source : V U := .none
  blocksize : V U := .int 8192
  maxHeaders : Option Int := none
  /-- For an HTTPSConnection. -/
  context : Option U := none
/-- `HTTPConnection.__init__`, :917-939, for the class with this default port. -/
def newConn {σ : Type} (dflt : Int) (a : Args U) : XM (Exc U) σ (Conn U) := do
  let q ← hostport dflt a.host a.port
  checkUrl q.1
  pure { host := q.1, port := q.2, timeout := a.timeout, source := a.source, blocksize := a.blocksize, maxHeaders := a.maxHeaders, defaultPort := dflt }
/-- `_create_https_context`, :856-866. -/
def httpsContext {σ : Type} [HasExt σ ω] (vsn : Int) : XM (Exc U) σ U := do
  let c ← call W.context
  if vsn = 11 then call (W.alpn c) else pure ()
  if ← call (W.hasPha c) then call (W.setPha c) else pure ()
  pure c
/-- `HTTPSConnection.__init__`, :1521-1531. -/
def newConnS {σ : Type} [HasExt σ ω] (a : Args U) : XM (Exc U) σ (Conn U) := do
  let c ← newConn 443 a
  let x ← (match a.context with | some x => pure x | none => httpsContext W 11)
  pure { c with https := true, context := some x }
def putKey {K A : Type} [DecidableEq K] (k : K) (v : A) : List (K × A) → List (K × A)
  | [] => [(k, v)]
  | (k', v') :: l => if k' = k then (k', v) :: l else (k', v') :: putKey k v l
/-- `set_tunnel`, :941-975. -/
def setTunnel (host : PStr) (port : Option Int) (headers : List (PStr × V U)) : C ω U Unit := do
  let s ← getH
  if s.c.sock.isSome then errH "RuntimeError" (cs "Can't set up tunnel for established connection")
  else do
    let q ← hostport s.c.defaultPort host port
    setC fun c => { c with tunnelHost := some q.1, tunnelPort := q.2, tunnelHeaders := headers }
    if headers.any fun q => lower q.1 = cs "host" then pure ()
    else do
      let e ← call (W.idna q.1)
      setC fun c => { c with tunnelHeaders := putKey (cs "Host") (.str (e ++ cs ":" ++ intText q.2)) headers }
/-- `get_proxy_response_headers`, :1046-1058. -/
def proxyHeaders : C ω U (Option U) := do
  let s ← getH
  match s.c.rawProxy with
  | some l => do return some (← parseLines W l)
  | none => pure none
/-- `set_debuglevel`, :997-998. -/
def setDebug (n : Int) : C ω U Unit := setC fun c => { c with debug := n }

/-! ### A request -/

/-- `_output`, :1126-1131. -/
def output (l : Bytes) : C ω U Unit := setC fun c => { c with buffer := c.buffer ++ [l] }
/-- `_encode_request`, :1325-1327. -/
def encodeRequest {σ : Type} (t : PStr) : XM (Exc U) σ Bytes := lift (ascii t)
/-- One value of a header as bytes, :1369-1376. -/
def headerValue (v : V U) : C ω U Bytes := do
  let b ← (match v with
    | .str s => lift (latin1 s)
    | .int n => pure (intText n)
    | .bytes b => pure b
    | .none => errH "TypeError" (cs "expected string or bytes-like object, got 'NoneType'")
    | .other u => if W.hasEncode u then do
        match ← call (W.encode u "latin-1") with
        | .bytes b => pure b
        | _ => errH "TypeError" (cs "~")
      else call (W.raw u))
  if illegalValue b then do
    let t ← (match v with | .other u => if W.hasEncode u then pure (brepr b) else call (W.repr u) | _ => pure (brepr b))
    errH "ValueError" (cs "Invalid header value " ++ t)
  else pure b
/-- `putheader`, :1354-1380, for a name that is a str or, with `Sum.inr`, bytes. -/
def putheader (name : PStr ⊕ Bytes) (values : List (V U)) : C ω U Unit := do
  let s ← getH
  if s.c.phase ≠ .started then errH "CannotSendHeader" []
  else do
    let n ← (match name with | .inl s => lift (ascii s) | .inr b => pure b)
    if ¬ legalName n then errH "ValueError" (cs "Invalid header name " ++ brepr n)
    else do
      let l ← mapX (headerValue W) values
      output (n ++ cs ": " ++ join [13, 10, 9] l)
/-- `s.encode("ascii")`, or `s.encode("idna")` for a UnicodeEncodeError. -/
def asciiOrIdna (s : PStr) : C ω U Bytes := if s.all (· < 128) then pure s else call (W.idna s)
def forget : C ω U Unit := do
  let s ← getH
  if (s.c.response.map fun i => (s.rs.getD i {}).fp.isNone) = some true then setC fun c => { c with response := none } else pure ()
/-- The automatic `Host` header, :1267-1300. -/
def putHost (url : PStr) : C ω U Unit := do
  let net ← (if (cs "http").isPrefixOf url then call (W.netloc url) else pure [])
  if net ≠ [] then do
    let b ← strip6 (← asciiOrIdna W net)
    putheader W (.inl (cs "Host")) [.bytes b]
  else do
    let s ← getH
    let p := if (s.c.tunnelHost.getD []) ≠ [] then (s.c.tunnelHost.getD [], s.c.tunnelPort) else (s.c.host, s.c.port)
    let b := wrap6 (← asciiOrIdna W p.1)
    let b ← (if 58 ∈ p.1 then strip6 b else pure b)
    if p.2 = s.c.defaultPort then putheader W (.inl (cs "Host")) [.bytes b]
    else putheader W (.inl (cs "Host")) [.str (b ++ cs ":" ++ intText p.2)]
/-- `putrequest`, :1198-1323. -/
def putrequest (method url : PStr) (skipHost skipEnc : Bool) : C ω U Unit := do
  forget
  let s ← getH
  if s.c.phase ≠ .idle then errH "CannotSendRequest" s.c.phase.text
  else do
    setC fun c => { c with phase := .started }
    checkMethod method
    setC fun c => { c with method := some method }
    let url := if url = [] then cs "/" else url
    checkUrl url
    let l ← encodeRequest (method ++ cs " " ++ url ++ cs " " ++ s.c.vsnStr)
    output l
    if s.c.vsn = 11 then do
      if skipHost then pure () else putHost W url
      if skipEnc then pure () else putheader W (.inl (cs "Accept-Encoding")) [.str (cs "identity")]
    else pure ()
/-- `f'{len(chunk):X}\r\n'.encode('ascii') + chunk + b'\r\n'`, :1190-1191. -/
def frame (v : V U) : C ω U (V U) := do
  let (n, b) ← (match v with
    | .bytes b => pure (b.length, b)
    | .str _ => errH "TypeError" (cs "can't concat str to bytes")
    | .int _ => errH "TypeError" (cs "object of type 'int' has no len()")
    | .none => errH "TypeError" (cs "object of type 'NoneType' has no len()")
    | .other u => do
      let n ← call (W.len u)
      let b ← call (W.raw u)
      pure (n, b))
  pure (.bytes (hexText n ++ [13, 10] ++ b ++ [13, 10]))
/-- One chunk, :1183-1192. -/
def sendChunk (chunked : Bool) (v : V U) : C ω U Unit := do
  if ← truthV W v then do
    let s ← getH
    let v ← (if chunked ∧ s.c.vsn = 11 then frame W v else pure v)
    sendC W v
  else debugC W (cs "Zero length chunk ignored")
/-- `for chunk in self._read_readable(f): body(chunk)`: the generator, :1133-1142, reads the next block when the body is done with the one before. -/
def forBlocks (f : V U) (body : V U → C ω U Unit) : C ω U Unit := do
  debugC W (cs "reading a readable")
  if f.isText W then debugC W (cs "encoding file using iso-8859-1") else pure ()
  iterX (nextBlock W f) body (.py "modelFuel" []) W.fuel
/-- `_send_output`, :1144-1196. -/
def sendOutput (body : V U) (chunked : Bool) : C ω U Unit := do
  let s ← getH
  setC fun c => { c with buffer := [] }
  sendC W (.bytes (join [13, 10] (s.c.buffer ++ [[], []])))
  if body.isNone then pure ()
  else do
    if body.hasRead W then forBlocks W body (sendChunk W chunked)
    else if (body.nbytes W).isSome then sendChunk W chunked body
    else do
      let it ← tryX (call (W.iter body)) fun e => if isExc W e "TypeError" then some (errH "TypeError" (cs "message_body should be a bytes-like object or an iterable, got " ++ typeV W body)) else none
      iterX (call (W.next it)) (sendChunk W chunked) (.py "modelFuel" []) W.fuel
    let s ← getH
    if chunked ∧ s.c.vsn = 11 then sendC W (.bytes (cs "0\r\n\r\n")) else pure ()
/-- `endheaders`, :1382-1393. -/
def endheaders (body : V U) (chunked : Bool) : C ω U Unit := do
  let s ← getH
  if s.c.phase = .started then do
    setC fun c => { c with phase := .sent }
    sendOutput W body chunked
  else errH "CannotSendHeader" []
/-- `_get_content_length`, :886-915. -/
def contentLength (body : V U) (method : PStr) : Option Nat := match body with
  | .none => if upper method ∈ [cs "PATCH", cs "POST", cs "PUT"] then some 0 else none
  | v => if v.hasRead W then none else match v.nbytes W with
    | some n => some n
    | none => match v with
      | .str s => some s.length
      | _ => none
/-- `_encode`, :173-185. -/
def encodeNamed {σ : Type} (data name : PStr) : XM (Exc U) σ Bytes := lift (match badRun 256 data with
  | none => .ok data
  | some (i, j) => .error (.py "UnicodeEncodeError" (encText "latin-1" data i j ((UnicodeObj.doTitle name).res ++ cs " (" ++ (repr ((data.drop i).take (j - i))).take 20 ++ cs ") is not valid Latin-1. Use " ++ name ++
      cs ".encode('utf-8') if you want to send it encoded in UTF-8."))))
/-- How the body is framed, :1418-1436: whether it is chunked. -/
def framed (method : PStr) (body : V U) (headers : List (PStr × V U)) (chunked : Bool) : C ω U Bool :=
  let names := headers.map fun q => lower q.1
  if cs "content-length" ∈ names then pure false
  else if cs "transfer-encoding" ∈ names then pure chunked
  else match contentLength W body method with
    | some n => do
      putheader W (.inl (cs "Content-Length")) [.str (intText n)]
      pure false
    | none => if body.isNone then pure false else do
      let s ← getH
      if s.c.debug > 0 then do
        let t ← percentR W body
        call (W.print (cs "Unable to determine size of " ++ t))
      else pure ()
      putheader W (.inl (cs "Transfer-Encoding")) [.str (cs "chunked")]
      pure true
/-- The headers, the encoding of the body, and the end, :1438-1444. -/
def deliver (body : V U) (headers : List (PStr × V U)) (chunked : Bool) : C ω U Unit := do
  eachX (fun q => putheader W (.inl q.1) [q.2]) headers
  match body with
  | .str s => do
    let b ← encodeNamed s (cs "body")
    endheaders W (.bytes b) chunked
  | b => endheaders W b chunked
/-- `_send_request`, :1400-1444. -/
def sendRequest (method url : PStr) (body : V U) (headers : List (PStr × V U)) (chunked : Bool) : C ω U Unit := do
  let names := headers.map fun q => lower q.1
  putrequest W method url (decide (cs "host" ∈ names)) (decide (cs "accept-encoding" ∈ names))
  let c ← framed W method body headers chunked
  deliver W body headers c
/-- `request`, :1395-1398. -/
def request (method url : PStr) (body : V U) (headers : List (PStr × V U)) (chunked : Bool) : C ω U Unit := sendRequest W method url body headers chunked

/-! ### The response -/

/-- `except: response.close(); raise`. -/
def orClose {α : Type} (i : Nat) (m : C ω U α) : C ω U α := tryX m fun e => some (do onResp i (closeR W); raise e)
/-- `getresponse`, :1446-1509. The number of the response. -/
def getresponse : C ω U Nat := do
  forget
  let s ← getH
  if s.c.phase ≠ .sent ∨ s.c.response.isSome then errH "ResponseNotReady" s.c.phase.text
  else do
    let i ← makeResp W (if s.c.debug > 0 then s.c.debug else 0)
    orClose W i (do
      tryX (onResp i (begin W s.c.maxHeaders)) fun e => if isExc W e "ConnectionError" then some (do connClose W; raise e) else none
      setC fun c => { c with phase := .idle }
      let s ← getH
      if (s.rs.getD i {}).willClose = some true then connClose W
      else setC fun c => { c with response := some i }
      pure i)
end

/-! ### The exceptions -/

/-- What the constructor of an exception leaves: `args`, and `version`, `line`, or `partial` and `expected`. -/
inductive Arg where
  | none | str (s : PStr) | bytes (b : Bytes) | int (n : Int)
  deriving DecidableEq, Repr
structure ExcObj where
  args : List Arg := []
  attrs : List (String × Arg) := []
  deriving DecidableEq, Repr
/-- `UnknownProtocol(version)`, :1560-1562. -/
def newUnknownProtocol (v : Arg) : ExcObj := { args := [v], attrs := [("version", v)] }
/-- `IncompleteRead(partial, expected)`, :1571-1574. -/
def newIncomplete (p : Arg) (e : Arg) : ExcObj := { args := [p], attrs := [("partial", p), ("expected", e)] }
/-- `IncompleteRead.__repr__`, :1575-1581, for a class with this name. -/
def incompleteRepr (cls : PStr) (part : Bytes) (expected : Option Int) : PStr :=
  cls ++ cs "(" ++ intText part.length ++ cs " bytes read" ++ (match expected with | some n => cs ", " ++ intText n ++ cs " more expected" | none => []) ++ cs ")"
/-- `BadStatusLine(line)`, :1597-1601: a false line is replaced by its `repr`. -/
def newBadStatus (line : Arg) : ExcObj :=
  let l := match line with | .none => .str (cs "None") | .str [] => .str (cs "''") | .bytes [] => .str (cs "b''") | .int 0 => .str (cs "0") | l => l
  { args := [l], attrs := [("line", l)] }
/-- `LineTooLong(line_type)`, :1604-1606. -/
def newLineTooLong (maxLine : Nat) (t : PStr) : ExcObj := { args := [.str (cs "got more than " ++ intText maxLine ++ cs " bytes when reading " ++ t)] }
/-- `RemoteDisconnected(*pos)`, :1609-1611: `line` by BadStatusLine, and `args` by OSError, which keeps two of three to five arguments if the third, a file name, is not None. -/
def newRemote (pos : List Arg) : ExcObj := { args := if pos.length ≤ 5 ∧ (pos[2]?.getD .none) ≠ .none then pos.take 2 else pos, attrs := (newBadStatus (.str [])).attrs }

/-- `getallmatchingheaders`, :201-222, for the list of the header names. -/
def matching (name : PStr) (keys : List PStr) : List PStr :=
  let name := lower name ++ [58]
  (keys.foldl (fun (q : Bool × List PStr) line =>
    let hit := if lower (line.take name.length) = name then true else if ((line.take 1).any UnicodeObj.isSpace) then q.1 else false
    (hit, if hit then q.2 ++ [line] else q.2)) (false, [])).2

end PyLean.CoreLibs.HttpMod
