import PyLean.TextLibs.Xs.DispatchWrong
import PyLean.TextLibs.Xs.Handler

/-! The laws of the request handler of Lib/xmlrpc/server.py for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os

def LogRequestLaw (p : O → O → M V) : Prop := ∀ c z c' z', Arg c (st "-") c' → Arg z (st "-") z' → ∀ w s, LogRequestAt c' z' w s (p c z w s)
def DoPostLaw (p : Nat → M V) : Prop := (∀ n w s, DoPostAt n w s (p n w s)) ∧ Settled p
def logRequestA (c z : O) : M V := logRequest (c.getD (st "-")) (z.getD (st "-"))
def HandlerHere : Prop := L0 AcceptAt acceptEncodings ∧ L0 PathValidAt pathValid ∧ DoPostLaw doPost ∧ L1 DecodeContentAt decodeContent ∧ L0 Report404At report404 ∧ LogRequestLaw logRequestA
theorem handlerHere : HandlerHere := ⟨fun _ _ => accept_iff.2 rfl, fun _ _ => pathValid_iff.2 rfl, ⟨fun _ _ _ => doPost_iff.2 rfl, doPost_settled⟩, fun _ _ _ => decodeContent_iff.2 rfl, fun _ _ => report404_iff.2 rfl,
  fun _ _ _ _ h1 h2 _ _ => by rw [arg_iff.1 h1, arg_iff.1 h2]; exact logRequest_iff.2 rfl⟩

/-! ### accept_encodings -/
def hS (threshold : V) : S := have_ [("self.headers", .obj 1), ("self.rfile", .obj 2), ("self.server", .obj 3), ("self.wfile", .obj 4), ("self.path", st "/a"), ("self.rpc_paths", Dt.tupleV [st "/", st "/RPC2"]), ("self.encode_threshold", threshold)]
/-- With another separator, another reading of one part and another weight for none -/
def acceptBy (sep : Nat) (read : T → Option (T × Option T)) (none' : V) (args : List V) : M V := do
  let ae ← method "get" (← hd "self.headers") args
  let rec go : List T → List (V × V) → M V
    | [], r => return dictV r
    | e :: l, r => match read e with
      | none => go l r
      | some (n, some q) => do let v ← call "float" [.str q]; go l (store id (.str n) v r)
      | some (n, none) => go l (store id (.str n) none' r)
  go (Dt.splitC sep ((textOf ae).getD [])) []
def aeArgs : List V := [st "Accept-Encoding", st ""]
theorem accept_wrong {p : M V} (l : List A) (d : look [] (p (tell l) (hS .none)) ≠ look [] (acceptEncodings (tell l) (hS .none))) : ¬L0 AcceptAt p := no0 accept_iff [] _ _ d
/-- An encoding without a weight has none. -/
theorem accept_wrong1 : ¬L0 AcceptAt (acceptBy 44 coding (cls "0.0") aeArgs) := accept_wrong [okS "gzip"] (by decide +kernel)
/-- Whitespace before a name is a part of it. -/
theorem accept_wrong2 : ¬L0 AcceptAt (acceptBy 44 (fun t => coding t |>.map fun (n, q) => (t.takeWhile (· != 59) |>.take (t.length - (skipS t).length + n.length), q)) one_ aeArgs) := accept_wrong [okS "x, gzip"] (by decide +kernel)
/-- A Q is no q. -/
theorem accept_wrong3 : ¬L0 AcceptAt (acceptBy 44 (fun t => coding t |>.map fun (n, q) => (n, if t.contains 81 then none else q)) one_ aeArgs) := accept_wrong [okS "gzip;Q=0.5", ok (cls "0.5")] (by decide +kernel)
/-- Without the default "" -/
theorem accept_wrong4 : ¬L0 AcceptAt (acceptBy 44 coding one_ [st "Accept-Encoding"]) := accept_wrong [okS "gzip"] (by decide +kernel)
theorem accept_wrong5 : ¬L0 AcceptAt (acceptBy 59 coding one_ aeArgs) := accept_wrong [okS "a,gzip"] (by decide +kernel)
/-- An empty part is a name. -/
theorem accept_wrong6 : ¬L0 AcceptAt (acceptBy 44 (fun t => some ((coding t).getD ([], none))) one_ aeArgs) := accept_wrong [okS "gzip,"] (by decide +kernel)

/-! ### is_rpc_path_valid -/
def paths (c p : V) : S := have_ [("self.rpc_paths", c), ("self.path", p)]
theorem path_wrong {p : M V} (c v : V) (d : look [] (p (tell []) (paths c v)) ≠ look [] (pathValid (tell []) (paths c v))) : ¬L0 PathValidAt p := no0 pathValid_iff [] _ _ d
/-- Without paths none is right. -/
theorem path_wrong1 : ¬L0 PathValidAt (do let p ← hd "self.path"; inM p (← hd "self.rpc_paths")) := path_wrong (Dt.tupleV []) (st "/") (by decide +kernel)
/-- Only None is no paths. -/
theorem path_wrong2 : ¬L0 PathValidAt (do if (← hd "self.rpc_paths") = .none then return .bool true else do let p ← hd "self.path"; inM p (← hd "self.rpc_paths")) := path_wrong V.nil (st "/") (by decide +kernel)
theorem path_wrong3 : ¬L0 PathValidAt (return .bool true) := path_wrong (Dt.tupleV [st "/"]) (st "/x") (by decide +kernel)
/-- A text as rpc_paths is one path. -/
theorem path_wrong4 : ¬L0 PathValidAt (do let c ← hd "self.rpc_paths"; match textOf c with | some t => return .bool (decide ((← hd "self.path") = .str t)) | none => pathValid) := path_wrong (st "/RPC2") (st "/RPC") (by decide +kernel)
/-- A number as rpc_paths is taken for none. -/
theorem path_wrong5 : ¬L0 PathValidAt (tryX pathValid ["TypeError"] fun _ => return .bool false) := path_wrong (.int 1) (st "/") (by decide +kernel)
/-- 1.0 is another path than 1, and a nan is not the same object as itself. -/
theorem path_wrong6 : ¬L0 PathValidAt (do let p ← hd "self.path"; if (Dt.Ut.fltOf p).isSome = true then return .bool false else pathValid) := path_wrong (V.list [.int 1]) (Dt.Ut.fltV (Binary64.F64.ofInt 1)) (by decide +kernel)

/-! ### report_404, log_request and decode_request_content -/
def answer404 (l : List (String × List V)) (v : V) : M V := do let _ ← askAll l; writeOut v
theorem report404_wrong {p : M V} (d : look [] (p (tell []) (hS .none)) ≠ look [] (report404 (tell []) (hS .none))) : ¬L0 Report404At p := no0 report404_iff [] _ _ d
theorem report404_wrong1 : ¬L0 Report404At (answer404 (("self.send_response", [.int 400]) :: notFound.drop 1) (bytesV (cs "No such page"))) := report404_wrong (by decide +kernel)
theorem report404_wrong2 : ¬L0 Report404At (answer404 [("self.send_response", [.int 404]), header "Content-type" "text/plain", header "Content-length" "13", ended_] (bytesV (cs "No such page"))) := report404_wrong (by decide +kernel)
theorem report404_wrong3 : ¬L0 Report404At (answer404 (notFound.take 3) (bytesV (cs "No such page"))) := report404_wrong (by decide +kernel)
theorem report404_wrong4 : ¬L0 Report404At (answer404 notFound (st "No such page")) := report404_wrong (by decide +kernel)
theorem logRequest_wrong {p : O → O → M V} (c z : O) (l) (d : look [] (p c z (tell l) (hS .none)) ≠ look [] (logRequestA c z (tell l) (hS .none))) : ¬LogRequestLaw p := fun L => law_wrong (fun _ _ _ => logRequest_iff) [] _ _ d (L c z _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
def logs (l : List V) : M V := do let _ ← call "BaseHTTPRequestHandler.log_request" l; return .none
/-- Also for a server that wants no log -/
theorem logRequest_wrong1 : ¬LogRequestLaw (fun c z => do let _ ← method ".logRequests" (← hd "self.server") []; logs [me, c.getD (st "-"), z.getD (st "-")]) := logRequest_wrong none none [ok (.bool false)] (by decide +kernel)
theorem logRequest_wrong2 : ¬LogRequestLaw (fun c _ => logRequestA c none) := logRequest_wrong none (some (.int 5)) [ok (.bool true)] (by decide +kernel)
theorem logRequest_wrong3 : ¬LogRequestLaw (fun c z => logRequest (c.getD (.int 200)) (z.getD (st "-"))) := logRequest_wrong none none [ok (.bool true)] (by decide +kernel)
theorem decode_wrong {p : V → M V} (l) (d : look [] (p (bytesV (cs "z")) (tell l) (hS .none)) ≠ look [] (decodeContent (bytesV (cs "z")) (tell l) (hS .none))) : ¬L1 DecodeContentAt p := no1 decodeContent_iff _ [] _ _ d
def coded (d : String) (low : V → M V) (k : V → V → M V) (data : V) : M V := do
  let e ← low (← method "get" (← hd "self.headers") [st "content-encoding", st d])
  if e = st "identity" then return data else if e = st "gzip" then k data e else unknownCoding e
theorem decode_wrong1 : ¬L1 DecodeContentAt (coded "" lowerM gunzip) := decode_wrong [okS "gzip"] (by decide +kernel)
/-- GZIP is not known. -/
theorem decode_wrong2 : ¬L1 DecodeContentAt (coded "identity" (fun v => return v) gunzip) := decode_wrong [okS "GZIP", ok (bytesV (cs "a"))] (by decide +kernel)
def noGzip : X := ⟨[cs "NotImplementedError", cs "RuntimeError", cs "Exception", cs "BaseException", cs "object"], []⟩
/-- Without the module gzip, 400 -/
theorem decode_wrong3 : ¬L1 DecodeContentAt (coded "identity" lowerM fun d _ => tryX (call "gzip_decode" [d]) ["NotImplementedError", "ValueError"] fun _ => refuse 400 (cs "error decoding gzip content")) := decode_wrong [okS "gzip", .error noGzip] (by decide +kernel)
/-- Data that is no gzip is an exception. -/
theorem decode_wrong4 : ¬L1 DecodeContentAt (coded "identity" lowerM fun d e => tryX (call "gzip_decode" [d]) ["NotImplementedError"] fun _ => unknownCoding e) := decode_wrong [okS "gzip", boom] (by decide +kernel)
/-- Data in an unknown encoding is taken as it is. -/
theorem decode_wrong5 : ¬L1 DecodeContentAt (fun d => do let r ← decodeContent d; if r = .none then return d else return r) := decode_wrong [okS "br"] (by decide +kernel)
/-- The length is sent also when the data is right. -/
theorem decode_wrong6 : ¬L1 DecodeContentAt (fun d => do let r ← decodeContent d; let _ ← call "self.send_header" [st "Content-length", st "0"]; return r) := decode_wrong [okS "identity"] (by decide +kernel)

/-! ### do_POST -/
theorem post_wrong {p : Nat → M V} (l) (t : V) (d : look [] (p 5 (tell l) (hS t)) ≠ look [] (doPost 5 (tell l) (hS t))) : ¬DoPostLaw p := fun L => law_wrong (fun _ _ _ => doPost_iff) [] _ _ d (L.1 _ _ _)
/-- A request of n bytes, read and decoded, and its answer -/
def req (n : Int) (more : List A) : List A := [ok (.bool true), okS "5", ok (.int n), ok (bytesV (cs "hello")), ok (bytesV (cs "hello"))] ++ more
def postBy (t : M (Option V)) (cl : List String) (send : V → M V) : M V := do
  let v ← call "self.is_rpc_path_valid"
  ifV v (do match ← tryX t cl (fun e => do let _ ← failed e; return none) with | some r => send r | none => return .none) (do let _ ← call "self.report_404"; return .none)
/-- An error of the sending gets a second status. -/
theorem post_wrong1 : ¬DoPostLaw (fun n => postBy (do match ← tried n with | some r => do let _ ← sendBack r; return none | none => return none) ["Exception"] sendBack) := post_wrong (req 5 [ok (bytesV (cs "r")), boom]) .none (by decide +kernel)
/-- A KeyboardInterrupt gets the status 500. -/
theorem post_wrong2 : ¬DoPostLaw (fun n => postBy (tried n) ["BaseException"] sendBack) := post_wrong (req 5 [.error KI]) .none (by decide +kernel)
/-- The path does not go to the server. -/
theorem post_wrong3 : ¬DoPostLaw (fun n => relog "_marshaled_dispatch" (fun c => { c with args := c.args.dropLast }) (doPost n)) := post_wrong (req 5 [ok (bytesV (cs "r"))]) .none (by decide +kernel)
/-- One piece is all. -/
theorem post_wrong4 : ¬DoPostLaw (fun _ => postBy (do
    let size ← number (← call "int" [← itemOf (← hd "self.headers") (st "content-length")])
    let c ← method "read" (← hd "self.rfile") [.int (min size 10485760)]
    let data ← call "self.decode_request_content" [c]
    if data = .none then return none else do return some (← toServer data)) ["Exception"] sendBack) := post_wrong [ok (.bool true), okS "9", ok (.int 9), ok (bytesV (cs "hello")), ok (bytesV (cs "more")), ok (bytesV (cs "x"))] .none (by decide +kernel)
/-- The whole size is asked for at once. -/
theorem post_wrong5 : ¬DoPostLaw (fun n => relog "read" (fun c => if c.args = [.obj 2, .int 10485760] then { c with args := [.obj 2, .int 10485761] } else c) (doPost n)) := post_wrong [ok (.bool true), okS "10485761", ok (.int 10485761), ok (bytesV [])] .none (by decide +kernel)
/-- The status 200 also when the decoding has answered. -/
theorem post_wrong6 : ¬DoPostLaw (fun n => postBy (do match ← tried n with | some r => return some r | none => return some .none) ["Exception"] sendBack) := post_wrong [ok (.bool true), okS "5", ok (.int 5), ok (bytesV (cs "hello")), ok .none] .none (by decide +kernel)
/-- The traceback goes to every client. -/
theorem post_wrong7 : ¬DoPostLaw (fun n => postBy (tryX (tried n) ["Exception"] fun e => do let _ ← call "self.send_response" [.int 500]; let _ ← traced e; let _ ← askAll lastTwo; return none) ["Exception"] sendBack) :=
  post_wrong (req 5 [boom, ok .none, ok (.bool false)]) .none (by decide +kernel)
/-- As long as the threshold is packed. -/
theorem post_wrong8 : ¬DoPostLaw (fun n => postBy (tried n) ["Exception"] fun r => do
    let _ ← askAll [("self.send_response", [.int 200]), header "Content-type" "text/xml"]
    let q ← gzipOf (← call "self.accept_encodings")
    ifQ q (packed r) (sendIt r)) := post_wrong (req 5 [ok (bytesV (cs "abc"))]) (.int 3) (by decide +kernel)
/-- The weight 0.0 is not looked at. -/
theorem post_wrong9 : ¬DoPostLaw (fun n => postBy (tried n) ["Exception"] fun r => do
    let _ ← askAll [("self.send_response", [.int 200]), header "Content-type" "text/xml"]
    let _ ← call "self.accept_encodings"
    packed r) := post_wrong (req 5 [ok (bytesV (cs "abcd")), ok .none, ok .none, ok (dictV [(st "gzip", cls "0.0")])]) (.int 3) (by decide +kernel)
/-- A path that is not right is read too. -/
theorem post_wrong10 : ¬DoPostLaw (fun n => do let r ← doPost n; let _ ← method "read" (← hd "self.rfile") []; return r) := post_wrong [ok (.bool false)] .none (by decide +kernel)
/-- A float as encode_threshold is refused. -/
theorem post_wrong11 : ¬DoPostLaw (fun n => do if (Dt.Ut.fltOf (← hd "self.encode_threshold")).isSome = true then raise (typeX (cs "'>' not supported between instances of 'int' and 'float'")) else doPost n) := post_wrong (req 5 [ok (bytesV (cs "r"))]) (Dt.Ut.fltV (Binary64.F64.ofInt 1400)) (by decide +kernel)
/-- It is rounded up to an int: 1 byte is more than 0.5, but not more than 1. -/
theorem post_wrong12 : ¬DoPostLaw (fun n w s => doPost n w (s.put [(cs "self.encode_threshold", .int 1)])) := post_wrong (req 5 [ok (bytesV (cs "r"))]) (Dt.Ut.fltV (Binary64.F64.ofBits 0x3FE0000000000000)) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
