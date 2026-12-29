import PyLean.TextLibs.Xr.TransportWrong

/-! Wrong functions that the laws of the request refute: send_request, send_headers, send_content, request, single_request and parse_response of Transport -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

/-- m, whose calls of the function fn have the arguments and names that f makes of them: the calls stand in the log, and the answers of the worlds below do not depend on them. -/
def relog (fn : String) (f : Call → Call) (m : M V) : M V := fun w s => match m w s with | (r, t) => (r, { t with log := t.log.map fun c => if c.fn = cs fn then f c else c })

/-! ### send_request -/
def reqS : S := have_ [("client.gzip", .obj 5), ("self._headers", V.list [Dt.tupleV [st "A", .int 1]]), ("self._extra_headers", V.list [Dt.tupleV [st "B", .int 2]]), ("self.accept_gzip_encoding", .bool true), ("self.user_agent", st "ua"), ("self.encode_threshold", .int 2)]
def reqW : World := ⟨fun c s => (if c.fn = cs "self.make_connection" then .ok (.obj 1) else if c.fn = cs "bool" then .ok (.bool true) else .ok .none, s.attrs), fun _ _ => ([], none)⟩
def reqN : List String := ["self._headers", "self._extra_headers"]
theorem sendRequest_wrong {p : V → V → V → V → M V} (debug : V) (d : look reqN (p (st "h") (st "/g") (st "b") debug reqW reqS) ≠ look reqN (sendRequest (st "h") (st "/g") (st "b") debug reqW reqS)) : ¬SendRequestLaw p :=
  fun L => law_wrong (fun _ _ _ => sendRequest_iff) reqN _ _ d (L _ _ _ _ _ _)
/-- The extra headers, and with them the password, are not sent. -/
theorem sendRequest_wrong1 : ¬SendRequestLaw (fun h g b d => do
    let c ← call "self.make_connection" [h]
    putRequest c g b (← tr "self._headers")) := sendRequest_wrong .none (by decide +kernel)
theorem sendRequest_wrong2 : ¬SendRequestLaw (fun h g b d => relog "putrequest" (fun c => { c with kw := [] }) (sendRequest h g b d)) := sendRequest_wrong .none (by decide +kernel)
theorem sendRequest_wrong3 : ¬SendRequestLaw (fun h g b _ => sendRequest h g b .none) := sendRequest_wrong (.bool true) (by decide +kernel)
/-- The headers of the request are put into the list of the transport, where they stay. -/
theorem sendRequest_wrong4 : ¬SendRequestLaw (fun h g b d => do let r ← sendRequest h g b d; let _ ← putA "self._headers" (← addM (← tr "self._headers") (← tr "self._extra_headers")); return r) := sendRequest_wrong .none (by decide +kernel)
theorem sendRequest_wrong5 : ¬SendRequestLaw (fun h g b d => do let _ ← sendRequest h g b d; return .none) := sendRequest_wrong .none (by decide +kernel)
/-- gzip is wanted though there is no module gzip. -/
def noGz : S := { reqS with attrs := fun n => if n = cs "client.gzip" then some .none else reqS.attrs n }
def gzAlways (h g b d : V) : M V := fun w s => sendRequest h g b d w { s with attrs := fun n => if n = cs "client.gzip" then some (.obj 5) else s.attrs n }
theorem sendRequest_wrong6 : ¬SendRequestLaw gzAlways := fun L =>
  law_wrong (m := sendRequest (st "h") (st "/g") (st "b") .none) (p := gzAlways (st "h") (st "/g") (st "b") .none) (fun _ _ _ => sendRequest_iff) [] reqW noGz (by decide +kernel) (L _ _ _ _ _ _)
/-- The content goes out before the headers. -/
theorem sendRequest_wrong7 : ¬SendRequestLaw (fun h g b d w s => match sendRequest h g b d w s with | (r, t) => (r, { t with log := t.log.dropLast.dropLast ++ (t.log.drop (t.log.length - 2)).reverse })) := sendRequest_wrong .none (by decide +kernel)

/-! ### send_headers -/
theorem sendHeaders_wrong {p : Nat → V → V → M V} (h : V) (w) (d : look [] (p 9 (.obj 1) h w (have_ [])) ≠ look [] (sendHeaders 9 (.obj 1) h w (have_ []))) : ¬SendHeadersLaw p := fun L => law_wrong (fun _ _ _ => sendHeaders_iff) [] _ _ d (L.1 _ _ _ _ _)
def twoH : V := V.list [Dt.tupleV [st "A", .int 1], Dt.tupleV [st "A", .int 2]]
theorem sendHeaders_wrong1 : ¬SendHeadersLaw (fun n c h => sendHeaders n c (V.list ((listOf h).getD []).reverse)) := sendHeaders_wrong twoH (tell []) (by decide +kernel)
/-- Of two headers with one name only the last is sent. -/
theorem sendHeaders_wrong2 : ¬SendHeadersLaw (fun n c h => do sendHeaders n c (← method "items" (← dictM h) [])) := sendHeaders_wrong twoH (tell []) (by decide +kernel)
theorem sendHeaders_wrong3 : ¬SendHeadersLaw (fun n c h => relog "putheader" (fun c => { c with args := (c.args.take 1) ++ (c.args.drop 1).reverse }) (sendHeaders n c h)) := sendHeaders_wrong twoH (tell []) (by decide +kernel)
/-- A pair that is a list and no tuple is an error. -/
theorem sendHeaders_wrong4 : ¬SendHeadersLaw (fun n c h => do let _ ← forV h (fun p => do let (k, v) ← duoM p; method "putheader" c [k, v]) n; return .none) := sendHeaders_wrong (V.list [V.list [st "A", .int 1]]) (tell []) (by decide +kernel)
/-- The first header that cannot be sent ends the loop without an error. -/
theorem sendHeaders_wrong5 : ¬SendHeadersLaw (fun n c h => tryX (sendHeaders n c h) ["Exception"] fun _ => return .none) := sendHeaders_wrong twoH (tell [boom]) (by decide +kernel)

/-! ### send_content -/
theorem sendContent_wrong {p : V → V → M V} (body : V) (s) (w) (d : look [] (p (.obj 1) body w s) ≠ look [] (sendContent (.obj 1) body w s)) : ¬L2 SendContentAt p := no2 sendContent_iff (.obj 1) body [] _ _ d
def zW : World := ⟨fun c s => (if c.fn = cs "gzip_encode" then .ok (bytesV (cs "zipped")) else if c.fn = cs "bool" then .ok (.bool true) else .ok .none, s.attrs), fun _ _ => ([], none)⟩
def sendWith (o : Op) (len : V → V → V) (c body : V) : M V := do
  ifM (← cmpM o (← tr "self.encode_threshold") (← lenM body)) (do
    let _ ← method "putheader" c [st "Content-Encoding", st "gzip"]
    let z ← call "gzip_encode" [body]
    let _ ← method "putheader" c [st "Content-Length", .str (← strM (← lenM (len body z)))]
    let _ ← method "endheaders" c [z]
    return .none) (finish c body)
/-- A body as long as the threshold is packed. -/
theorem sendContent_wrong1 : ¬L2 SendContentAt (sendWith .le fun _ z => z) := sendContent_wrong (bytesV (cs "ab")) reqS zW (by decide +kernel)
/-- The length is that of the body before it is packed. -/
theorem sendContent_wrong2 : ¬L2 SendContentAt (sendWith .lt fun b _ => b) := sendContent_wrong (bytesV (cs "abc")) reqS zW (by decide +kernel)
/-- Without a threshold the comparison is an error. -/
theorem sendContent_wrong3 : ¬L2 SendContentAt (sendWith .lt fun _ z => z) := sendContent_wrong (bytesV (cs "abc")) (have_ [("client.gzip", .none), ("self.encode_threshold", .none)]) zW (by decide +kernel)
theorem sendContent_wrong4 : ¬L2 SendContentAt (fun c b => finish c b) := sendContent_wrong (bytesV (cs "abc")) reqS zW (by decide +kernel)
/-- The length is a number and no text. -/
theorem sendContent_wrong5 : ¬L2 SendContentAt (fun c b => relog "putheader" (fun c => { c with args := c.args.map fun a => if a = st "3" then .int 3 else a }) (sendContent c b)) := sendContent_wrong (bytesV (cs "abc")) (have_ [("client.gzip", .none), ("self.encode_threshold", .none)]) zW (by decide +kernel)

/-! ### request -/
def oserr : X := builtinX "OSError" []
def gone : X := builtinX "RemoteDisconnected" ["ConnectionResetError", "ConnectionError", "OSError", "BadStatusLine", "HTTPException"]
def numbers (n : Int) : S := have_ [("errno.ECONNRESET", .int 104), ("errno.ECONNABORTED", .int 103), ("errno.EPIPE", .int 32), ("error.errno", .int n)]
theorem request_wrong {p : V → V → V → O → M V} (v : O) (w) (s) (d : look [] (p (st "h") (st "/g") (st "b") v w s) ≠ look [] (requestA (st "h") (st "/g") (st "b") v w s)) : ¬RequestLaw p := fun L => law_wrong (fun _ _ _ => request_iff) [] _ _ d (L _ _ _ v _ (arg_iff.2 rfl) _ _)
theorem request_wrong1 : ¬RequestLaw (fun h g b v => single h g b (v.getD (.bool false))) := request_wrong none (tell [.error gone]) (numbers 0) (by decide +kernel)
/-- Three tries -/
theorem request_wrong2 : ¬RequestLaw (fun h g b v => tryX (requestA h g b v) ["RemoteDisconnected"] fun _ => single h g b (v.getD (.bool false))) := request_wrong none (tell [.error gone, .error gone, ok (.int 1)]) (numbers 0) (by decide +kernel)
/-- EPIPE is no reason for a second try. -/
theorem request_wrong3 : ¬RequestLaw (fun h g b v => tryX (single h g b (v.getD (.bool false))) ["RemoteDisconnected", "OSError"] fun e => if e.is "RemoteDisconnected" = true then single h g b (v.getD (.bool false)) else do
    oneOf (← priv "error.errno") (single h g b (v.getD (.bool false))) (raise e) ["errno.ECONNRESET", "errno.ECONNABORTED"]) := request_wrong none (tell [.error oserr, ok (.int 1)]) (numbers 32) (by decide +kernel)
/-- Every OSError is one, such as a refused connection. -/
theorem request_wrong4 : ¬RequestLaw (fun h g b v => tryX (single h g b (v.getD (.bool false))) ["OSError"] fun _ => single h g b (v.getD (.bool false))) := request_wrong none (tell [.error oserr, ok (.int 1)]) (numbers 111) (by decide +kernel)
/-- A RemoteDisconnected is looked at by its errno, which is None. -/
theorem request_wrong5 : ¬RequestLaw (fun h g b v => tryX (single h g b (v.getD (.bool false))) ["OSError"] fun e => do oneOf (← priv "error.errno") (single h g b (v.getD (.bool false))) (raise e) resets) := request_wrong none (tell [.error gone, ok (.int 1)]) (numbers 0) (by decide +kernel)
theorem request_wrong6 : ¬RequestLaw (fun h g b v => requestA h g b (some (v.getD (.bool true)))) := request_wrong none (tell []) (numbers 0) (by decide +kernel)

/-! ### single_request -/
def sent1 (status : V) (rest : List A) : World := tell ([ok (.obj 1), ok (.obj 2), ok status] ++ rest)
def sN : List String := ["self.verbose", "raised.url", "raised.errcode", "raised.errmsg", "raised.headers"]
def bad404 : World := sent1 (.int 404) [ok (st ""), ok (.int 404), ok (st "no"), ok (V.list [Dt.tupleV [st "a", .int 1], Dt.tupleV [st "a", .int 2]])]
theorem single_wrong {p : V → V → V → O → M V} (v : O) (w) (d : look sN (p (st "h") (st "/g") (st "b") v w (have_ [])) ≠ look sN (singleRequestA (st "h") (st "/g") (st "b") v w (have_ []))) : ¬SingleRequestLaw p := fun L => law_wrong (fun _ _ _ => singleRequest_iff) sN _ _ d (L _ _ _ v _ (arg_iff.2 rfl) _ _)
def singleWith (handler : {α : Type} → X → M α) (rest : V → V → V → M V) (h g b : V) (v : O) : M V := do
  let (done, x) ← tryX (firstPart h g b (v.getD (.bool false))) ["BaseException"] handler
  if done = true then return x else rest h g x
def plainRest (h g x : V) : M V := do ifV (← method "getheader" x [st "content-length", st ""]) (do let _ ← method "read" x []; raiseProtocol h g x) (raiseProtocol h g x)
/-- The connection stays open behind an exception. -/
theorem singleRequest_wrong1 : ¬SingleRequestLaw (singleWith raise plainRest) := single_wrong none (tell [boom]) (by decide +kernel)
/-- A Fault closes the connection too. -/
theorem singleRequest_wrong2 : ¬SingleRequestLaw (singleWith (fun e => if e.is "Exception" = true then do let _ ← call "self.close"; raise e else raise e) plainRest) := single_wrong none (sent1 (.int 200) [.error (errorX "Fault" [])]) (by decide +kernel)
/-- A KeyboardInterrupt closes it. -/
theorem singleRequest_wrong3 : ¬SingleRequestLaw (singleWith (fun e => if e.is "Fault" = true then raise e else do let _ ← call "self.close"; raise e) plainRest) := single_wrong none (tell [.error KI]) (by decide +kernel)
/-- The response is read without a length too, and could wait without an end. -/
theorem singleRequest_wrong4 : ¬SingleRequestLaw (singleWith onError fun h g x => do let _ ← method "getheader" x [st "content-length", st ""]; let _ ← method "read" x []; raiseProtocol h g x) := single_wrong none bad404 (by decide +kernel)
/-- An answer with another status closes the connection. -/
theorem singleRequest_wrong5 : ¬SingleRequestLaw (singleWith onError fun h g x => tryX (plainRest h g x) ["Exception"] onError) := single_wrong none bad404 (by decide +kernel)
/-- The url is only the host. -/
theorem singleRequest_wrong6 : ¬SingleRequestLaw (singleWith onError fun h _ x => plainRest h (st "") x) := single_wrong none bad404 (by decide +kernel)
/-- The headers are a list. -/
theorem singleRequest_wrong7 : ¬SingleRequestLaw (fun h g b v => fun w s => match singleRequestA h g b v w s with | (r, t) => (r, t.put [(cs "raised.headers", V.list [])])) := single_wrong none bad404 (by decide +kernel)
/-- verbose is not kept for parse_response. -/
theorem singleRequest_wrong8 : ¬SingleRequestLaw (fun h g b v => do let r ← singleRequestA h g b v; let _ ← putA "self.verbose" (.bool false); return r) := single_wrong (some (.bool true)) (sent1 (.int 200) [ok (.int 5)]) (by decide +kernel)
/-- 201 is as good as 200. -/
theorem singleRequest_wrong9 : ¬SingleRequestLaw (singleWith onError fun h g x => do ifM (← cmpM .eq (← method ".status" x []) (.int 201)) (call "self.parse_response" [x]) (plainRest h g x)) := single_wrong none (sent1 (.int 201) [ok (.int 201)]) (by decide +kernel)

/-- The comments of the module take for a host a text or a pair of a text and the x509 values. An answer that is a ProtocolError for the text would then be one for the pair too. It is a TypeError. -/
def PairHostToo : Prop := ∀ (t g : T) (x509 b v : V) w s, (match (singleRequest (.str t) (.str g) b v w s).1 with | .error e => e.is "ProtocolError" | .ok _ => false) = true →
  (match (singleRequest (Dt.tupleV [.str t, x509]) (.str g) b v w s).1 with | .error e => e.is "ProtocolError" | .ok _ => false) = true
theorem pairHostToo_refuted : ¬PairHostToo := fun h => absurd (h (cs "h") (cs "/g") (.dict .nil) (st "b") (.bool false) bad404 (have_ []) (by decide +kernel)) (by decide +kernel)

/-! ### parse_response -/
def verb (v : Bool) : S := have_ [("self.verbose", .bool v)]
/-- hasattr, the header, then (with gzip) the unpacked stream, the parser and the target, one piece, the end -/
def zipped2 (h : V) : World := ⟨fun c s => (if c.fn = cs "hasattr" ∨ c.fn = cs "bool" then .ok (.bool true) else if c.fn = cs "getheader" then .ok h else if c.fn = cs "GzipDecodedResponse" then .ok (.obj 3) else if c.fn = cs "self.getparser" then .ok (Dt.tupleV [.obj 4, .obj 5])
  else if c.fn = cs "read" then .ok (if s.log.any (fun d => d.fn == cs "read") then bytesV [] else bytesV (cs "x")) else if c.fn = cs "repr" then .ok (st "b'x'") else if c.fn = cs "close" ∧ c.args = [.obj 5] then .ok (.int 7) else .ok .none, s.attrs), fun _ _ => ([], none)⟩
theorem parse_wrong {p : Nat → V → M V} (h : V) (v : Bool) (d : look [] (p 9 (.obj 1) (zipped2 h) (verb v)) ≠ look [] (parseResponse 9 (.obj 1) (zipped2 h) (verb v))) : ¬ParseResponseLaw p := fun L => law_wrong (fun _ _ _ => parseResponse_iff) [] _ _ d (L.1 _ _ _ _)
/-- The call of this function on this object is not there. -/
def without (fn : String) (o : Nat) (m : M V) : M V := fun w s => match m w s with | (r, t) => (r, { t with log := t.log.filter fun c => !(c.fn == cs fn && c.args.head? == some (.obj o)) })
/-- A response with gzip is read as it is. -/
theorem parseResponse_wrong1 : ¬ParseResponseLaw (fun n r => parseWith n r r false) := parse_wrong (st "gzip") false (by decide +kernel)
/-- The parser is not closed, so that a cut off answer is no error. -/
theorem parseResponse_wrong2 : ¬ParseResponseLaw (fun n r => without "close" 4 (parseResponse n r)) := parse_wrong (st "") false (by decide +kernel)
/-- The unpacked stream is not closed. -/
theorem parseResponse_wrong3 : ¬ParseResponseLaw (fun n r => without "close" 3 (parseResponse n r)) := parse_wrong (st "gzip") false (by decide +kernel)
/-- The response is closed, also when it is the connection's own. -/
theorem parseResponse_wrong4 : ¬ParseResponseLaw (fun n r => do let x ← parseResponse n r; let _ ← method "close" r []; return x) := parse_wrong (st "") false (by decide +kernel)
theorem parseResponse_wrong5 : ¬ParseResponseLaw (fun n r => do let _ ← parseResponse n r; return .none) := parse_wrong (st "") false (by decide +kernel)
/-- verbose changes nothing. -/
theorem parseResponse_wrong6 : ¬ParseResponseLaw (fun n r w s => parseResponse n r w { s with attrs := fun k => if k = cs "self.verbose" then some (.bool false) else s.attrs k }) := parse_wrong (st "") true (by decide +kernel)
theorem parseResponse_wrong7 : ¬ParseResponseLaw (fun n r => relog "read" (fun c => { c with args := c.args.take 1 }) (parseResponse n r)) := parse_wrong (st "") false (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr
