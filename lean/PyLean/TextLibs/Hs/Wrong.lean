import PyLean.TextLibs.Hs.Handler
import PyLean.TextLibs.Sl.Wrong

/-! Lib/http/server.py: the laws of Hs/Handler.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ver (v : String := "HTTP/1.1") : String × A := ("request_version", .ok (st v))
def bufs : List (String × A) := [("_headers_buffer", o 5), ("_default_response_headers", o 6), ("protocol_version", .ok (st "HTTP/1.0"))]
def RespondOnlyL (p : CodeArgs → M V) : Prop := Obeys RespondOnlyAt p
def roA (c : V) (m : Option V := none) : CodeArgs := (k0, me1, c, m)
def roW (v : String) (b : A := yes) (l : List (String × A) := bufs) : World := slW (ver v :: ("responses", o 7) :: l) [("in", [b]), ("[]", [.ok (V.list [st "OK", st "all"])])]
theorem respondOnly_wrong {p : CodeArgs → M V} (a w) (d : look [] (p a w s0) ≠ look [] (respondOnly a w s0)) : ¬RespondOnlyL p := not_obeys (f := respondOnly) (fun _ _ _ _ => respondOnly_iff) [] a w s0 d
/-- A status line for HTTP/0.9 -/
theorem respondOnly_wrong1 : ¬RespondOnlyL (fun a => faked (isAttr "request_version") (.ok (st "HTTP/1.0")) (respondOnly a)) := respondOnly_wrong (roA (.int 200)) (roW "HTTP/0.9") (by decide +kernel)
/-- A code that is not in responses has a phrase, too. -/
theorem respondOnly_wrong2 : ¬RespondOnlyL (fun a => faked (isFn "in") yes (respondOnly a)) := respondOnly_wrong (roA (.int 999)) (roW "HTTP/1.0" no) (by decide +kernel)
/-- An empty phrase is taken as none. -/
theorem respondOnly_wrong3 : ¬RespondOnlyL (fun a => respondOnly (a.1, a.2.1, a.2.2.1, if a.2.2.2 = some (st "") then none else a.2.2.2)) := respondOnly_wrong (roA (.int 200) (some (st ""))) (roW "HTTP/1.0") (by decide +kernel)
theorem respondOnly_wrong4 : ¬RespondOnlyL (fun a => giving "append" (fun _ => [bytesV (cs "HTTP/1.0 200 OK\n")]) (respondOnly a)) := respondOnly_wrong (roA (.int 200)) (roW "HTTP/1.0") (by decide +kernel)
theorem respondOnly_wrong5 : ¬RespondOnlyL (fun a => passes "UnicodeEncodeError" (respondOnly a)) := respondOnly_wrong (roA (.int 200) (some (st "€"))) (roW "HTTP/1.0") (by decide +kernel)
/-- The number of a member of HTTPStatus, not its name; the phrase is the first of the two texts. -/
theorem respondOnly_wrong6 : ¬RespondOnlyL (fun a => respondOnly (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (st "all")))) := respondOnly_wrong (roA (cls "HTTPStatus.OK")) (roW "HTTP/1.0") (by decide +kernel)
/-- `responses[code]` is bytes: what is written is the number of the first byte. -/
theorem respondOnly_wrong7 : ¬RespondOnlyL (fun a => giving "append" (fun _ => [bytesV (cs "HTTP/1.0 200 a\r\n")]) (respondOnly a)) := respondOnly_wrong (roA (.int 200)) (slW (ver "HTTP/1.0" :: ("responses", o 7) :: bufs) [("in", [yes]), ("[]", [.ok (bytesV (cs "ab"))])]) (by decide +kernel)
/-- A request_version whose own != answers b'' is not unequal. -/
def neW : World := slW (("request_version", o 9) :: ("responses", o 7) :: bufs) [("!=", [.ok (bytesV [])]), ("in", [yes]), ("[]", [.ok (V.list [st "OK", st "all"])])]
theorem respondOnly_wrong8 : ¬RespondOnlyL (fun a => faked (isFn "!=") yes (respondOnly a)) := respondOnly_wrong (roA (.int 200)) neW (by decide +kernel)
/-- The name of the type has its module before it. -/
theorem respondOnly_wrong9 : ¬RespondOnlyL (fun a => respondOnly ({ name := a.1.name }, a.2)) := respondOnly_wrong (k1, me1, .obj 3, none) (roW "HTTP/1.0") (by decide +kernel)
def SendHeaderL (p : HeadArgs → M V) : Prop := Obeys SendHeaderAt p
def shA (k v : String) (e : Option V := none) : HeadArgs := (me1, st k, st v, e)
def shW (v : String := "HTTP/1.1") (l : List (String × A) := bufs) : World := slW (ver v :: l)
theorem sendHeader_wrong {p : HeadArgs → M V} (a w) (d : look [] (p a w s0) ≠ look [] (sendHeader a w s0)) : ¬SendHeaderL p := not_obeys (f := sendHeader) (fun _ _ _ _ => sendHeader_iff) [] a w s0 d
/-- The case of the name counts. -/
theorem sendHeader_wrong1 : ¬SendHeaderL (fun a => if a.2.1 = st "Connection" then noSet "close_connection" (sendHeader a) else sendHeader a) := sendHeader_wrong (shA "Connection" "close") shW (by decide +kernel)
theorem sendHeader_wrong2 : ¬SendHeaderL (fun a => setAs "close_connection" (.bool true) (sendHeader a)) := sendHeader_wrong (shA "connection" "Keep-Alive") shW (by decide +kernel)
/-- _is_extra is not looked at. -/
theorem sendHeader_wrong3 : ¬SendHeaderL (fun a => sendHeader (a.1, a.2.1, a.2.2.1, none)) := sendHeader_wrong (shA "a" "b" (some (.bool true))) shW (by decide +kernel)
/-- With HTTP/0.9 nothing is done, also not for Connection. -/
theorem sendHeader_wrong4 : ¬SendHeaderL (fun a => do if (← isOld a.1) = true then return .none else sendHeader a) := sendHeader_wrong (shA "Connection" "close") (shW "HTTP/0.9") (by decide +kernel)
/-- The list is not made when it is missing. -/
theorem sendHeader_wrong5 : ¬SendHeaderL (fun a => noSet "_headers_buffer" (sendHeader a)) := sendHeader_wrong (shA "a" "b") (shW "HTTP/1.1" [("_headers_buffer", .error AE)]) (by decide +kernel)
theorem sendHeader_wrong6 : ¬SendHeaderL (fun a => passes "UnicodeEncodeError" (sendHeader a)) := sendHeader_wrong (shA "a" "€") shW (by decide +kernel)
/-- `_is_extra=b''` is taken as true. -/
theorem sendHeader_wrong7 : ¬SendHeaderL (fun a => sendHeader (a.1, a.2.1, a.2.2.1, a.2.2.2.map fun v => if v = bytesV [] then .bool true else v)) := sendHeader_wrong (me1, st "a", st "b", some (bytesV [])) shW (by decide +kernel)
theorem sendHeader_wrong8 : ¬SendHeaderL (fun a => faked (isFn "!=") yes (sendHeader a)) := sendHeader_wrong (shA "a" "b") neW (by decide +kernel)
def EndHeadersL (p : V → M V) : Prop := Obeys EndHeadersAt p
theorem endHeaders_wrong {p : V → M V} (v) (d : look [] (p me1 (shW v) s0) ≠ look [] (endHeaders me1 (shW v) s0)) : ¬EndHeadersL p := not_obeys (f := endHeaders) (fun _ _ _ _ => endHeaders_iff) [] _ _ s0 d
theorem endHeaders_wrong1 : ¬EndHeadersL (fun o => skip "flush_headers" (endHeaders o)) := endHeaders_wrong "HTTP/1.1" (by decide +kernel)
theorem endHeaders_wrong2 : ¬EndHeadersL (fun o => giving "append" (fun _ => [bytesV [10]]) (endHeaders o)) := endHeaders_wrong "HTTP/1.1" (by decide +kernel)
theorem endHeaders_wrong3 : ¬EndHeadersL (fun o => faked (isAttr "request_version") (.ok (st "HTTP/1.0")) (endHeaders o)) := endHeaders_wrong "HTTP/0.9" (by decide +kernel)
theorem endHeaders_wrong4 : ¬EndHeadersL (fun o => faked (isFn "!=") yes (endHeaders o)) := not_obeys (f := endHeaders) (fun _ _ _ _ => endHeaders_iff) [] me1 neW s0 (by decide +kernel)
def FlushHeadersL (p : Kinds × V → M V) : Prop := Obeys FlushHeadersAt p
def fhW (b : A := .ok (V.list [bytesV (cs "a"), bytesV (cs "b")])) (e : A := o 6) : World := slW [("_headers_buffer", b), ("_default_response_headers", e)]
theorem flushHeaders_wrong {p : Kinds × V → M V} (w) (d : look [] (p (k0, me1) w s0) ≠ look [] (flushHeaders (k0, me1) w s0)) : ¬FlushHeadersL p := not_obeys (f := flushHeaders) (fun _ _ _ _ => flushHeaders_iff) [] _ w s0 d
/-- The same lines go out again with the next answer. -/
theorem flushHeaders_wrong1 : ¬FlushHeadersL (fun a => noSet "_headers_buffer" (flushHeaders a)) := flushHeaders_wrong fhW (by decide +kernel)
theorem flushHeaders_wrong2 : ¬FlushHeadersL (fun a => noSet "_default_response_headers" (flushHeaders a)) := flushHeaders_wrong fhW (by decide +kernel)
/-- Without a buffer nothing at all is done. -/
theorem flushHeaders_wrong3 : ¬FlushHeadersL (fun a => do if (← hasM a.2 "_headers_buffer") = true then flushHeaders a else return .none) := flushHeaders_wrong (fhW (.error AE)) (by decide +kernel)
theorem flushHeaders_wrong4 : ¬FlushHeadersL (fun a => giving "write" (fun _ => [bytesV (cs "a\r\nb")]) (flushHeaders a)) := flushHeaders_wrong fhW (by decide +kernel)
theorem flushHeaders_wrong5 : ¬FlushHeadersL (fun a => passes "TypeError" (flushHeaders a)) := flushHeaders_wrong (fhW (.ok (V.list [st "a"]))) (by decide +kernel)
/-- Only bytes and a bytearray can be joined, no memoryview. -/
theorem flushHeaders_wrong6 : ¬FlushHeadersL (fun a => flushHeaders ({ a.1 with buf := fun _ => none }, a.2)) := not_obeys (f := flushHeaders) (fun _ _ _ _ => flushHeaders_iff) [] (k1, me1) (fhW (.ok (V.list [bytesV (cs "a"), .obj 6]))) s0 (by decide +kernel)

def RespondL (p : V × V × Option V → M V) : Prop := Obeys RespondAt p
def rsW : World := slW [] [("version_string", [.ok (st "v")]), ("date_time_string", [.ok (st "d")])]
theorem respond_wrong {p : V × V × Option V → M V} (m) (d : look [] (p (me1, .int 200, m) rsW s0) ≠ look [] (respond (me1, .int 200, m) rsW s0)) : ¬RespondL p := not_obeys (f := respond) (fun _ _ _ _ => respond_iff) [] _ _ s0 d
theorem respond_wrong1 : ¬RespondL (fun a => respond (a.1, a.2.1, none)) := respond_wrong (some (st "m")) (by decide +kernel)
theorem respond_wrong2 : ¬RespondL (fun a => skip "log_request" (respond a)) := respond_wrong none (by decide +kernel)
theorem respond_wrong3 : ¬RespondL (fun a => giving "send_header" (fun l => match l with | [_, v] => [st "Server", v] | l => l) (respond a)) := respond_wrong none (by decide +kernel)
theorem respond_wrong4 : ¬RespondL (fun a => respond (a.1, a.2.1, some (dflt a.2.2 (st "")))) := respond_wrong none (by decide +kernel)
def Expect100L (p : V → M V) : Prop := Obeys Expect100At p
theorem expect100_wrong {p : V → M V} (d : look [] (p me1 (slW []) s0) ≠ look [] (expect100 me1 (slW []) s0)) : ¬Expect100L p := not_obeys (f := expect100) (fun _ _ _ _ => expect100_iff) [] _ _ s0 d
theorem expect100_wrong1 : ¬Expect100L (fun o => lost (expect100 o)) := expect100_wrong (by decide +kernel)
theorem expect100_wrong2 : ¬Expect100L (fun o => skip "end_headers" (expect100 o)) := expect100_wrong (by decide +kernel)
theorem expect100_wrong3 : ¬Expect100L (fun o => giving "send_response_only" (fun _ => [cls "HTTPStatus.OK"]) (expect100 o)) := expect100_wrong (by decide +kernel)
def VersionStringL (p : V → M V) : Prop := Obeys VersionStringAt p
theorem versionString_wrong {p : V → M V} (v : V) (d : look [] (p me1 (slW [("server_version", .ok v), ("sys_version", .ok (st "P"))]) s0) ≠ look [] (versionString me1 (slW [("server_version", .ok v), ("sys_version", .ok (st "P"))]) s0)) : ¬VersionStringL p := not_obeys (f := versionString) (fun _ _ _ _ => versionString_iff) [] _ _ s0 d
theorem versionString_wrong1 : ¬VersionStringL (fun o => readP o "server_version") := versionString_wrong (st "B") (by decide +kernel)
theorem versionString_wrong2 : ¬VersionStringL (fun o => do plusM (← readP o "server_version") (← readP o "sys_version")) := versionString_wrong (st "B") (by decide +kernel)
theorem versionString_wrong3 : ¬VersionStringL (fun o => passes "TypeError" (versionString o)) := versionString_wrong .none (by decide +kernel)
def DateStringL (p : V × Option V → M V) : Prop := Obeys DateStringAt p
theorem dateString_wrong {p : V × Option V → M V} (t) (d : look [] (p (me1, t) (slW [] [("time.time", [.ok (.int 9)])]) s0) ≠ look [] (dateString (me1, t) (slW [] [("time.time", [.ok (.int 9)])]) s0)) : ¬DateStringL p := not_obeys (f := dateString) (fun _ _ _ _ => dateString_iff) [] _ _ s0 d
theorem dateString_wrong1 : ¬DateStringL (fun a => dateString (a.1, none)) := dateString_wrong (some (.int 5)) (by decide +kernel)
theorem dateString_wrong2 : ¬DateStringL (fun a => noKw "email.utils.formatdate" (dateString a)) := dateString_wrong none (by decide +kernel)
/-- 0 is taken as None. -/
theorem dateString_wrong3 : ¬DateStringL (fun a => dateString (a.1, if a.2 = some (.int 0) then none else a.2)) := dateString_wrong (some (.int 0)) (by decide +kernel)

def LogErrorL (p : V × List V → M V) : Prop := Obeys LogErrorAt p
theorem logError_wrong {p : V × List V → M V} (d : look [] (p (me1, [st "%s", st "a"]) (slW []) s0) ≠ look [] (logError (me1, [st "%s", st "a"]) (slW []) s0)) : ¬LogErrorL p := not_obeys (f := logError) (fun _ _ _ _ => logError_iff) [] _ _ s0 d
theorem logError_wrong1 : ¬LogErrorL (fun a => noSet "_log_is_error" (logError a)) := logError_wrong (by decide +kernel)
theorem logError_wrong2 : ¬LogErrorL (fun a => logError (a.1, a.2.take 1)) := logError_wrong (by decide +kernel)
theorem logError_wrong3 : ¬LogErrorL (fun a => do let r ← meth a.1 "log_message" a.2; let _ ← setV a.1 "_log_is_error" (.bool true); return r) := logError_wrong (by decide +kernel)
def LogRequestL (p : V × Option V × Option V → M V) : Prop := Obeys LogRequestAt p
theorem logRequest_wrong {p : V × Option V × Option V → M V} (c z) (d : look [] (p (me1, c, z) (slW [("requestline", .ok (st "GET /"))]) s0) ≠ look [] (logRequest (me1, c, z) (slW [("requestline", .ok (st "GET /"))]) s0)) : ¬LogRequestL p := not_obeys (f := logRequest) (fun _ _ _ _ => logRequest_iff) [] _ _ s0 d
theorem logRequest_wrong1 : ¬LogRequestL (fun a => logRequest (a.1, a.2.1, none)) := logRequest_wrong none (some (.int 5)) (by decide +kernel)
theorem logRequest_wrong2 : ¬LogRequestL (fun a => noSet "_log_request_info" (logRequest a)) := logRequest_wrong none none (by decide +kernel)
/-- The member of HTTPStatus itself is kept. -/
theorem logRequest_wrong3 : ¬LogRequestL (fun a => setAs "_log_request_info" (V.list [dflt a.2.1 (st "-"), dflt a.2.2 (st "-")]) (logRequest a)) := logRequest_wrong (some (cls "HTTPStatus.OK")) none (by decide +kernel)
theorem logRequest_wrong4 : ¬LogRequestL (fun a => logRequest (a.1, some (dflt a.2.1 .none), a.2.2)) := logRequest_wrong none none (by decide +kernel)
def LogDateL (p : V → M V) : Prop := Obeys LogDateAt p
def ldW : World := slW [("monthname", .ok (V.list ((.none :: ["Jan", "Feb", "Mar"].map st))))] [("time.time", [.ok (.int 9)]), ("time.localtime", [.ok (V.list ([2026, 2, 3, 4, 5, 6, 0, 0, 0].map .int))])]
theorem logDate_wrong {p : V → M V} (d : look [] (p me1 ldW s0) ≠ look [] (logDate me1 ldW s0)) : ¬LogDateL p := not_obeys (f := logDate) (fun _ _ _ _ => logDate_iff) [] _ _ s0 d
theorem logDate_wrong1 : ¬LogDateL (fun o => onAnswer (fun _ => st "3/Feb/2026 04:05:06") (logDate o)) := logDate_wrong (by decide +kernel)
/-- The months are counted from 0. -/
theorem logDate_wrong2 : ¬LogDateL (fun o => onAnswer (fun _ => st "03/Mar/2026 04:05:06") (logDate o)) := logDate_wrong (by decide +kernel)
theorem logDate_wrong3 : ¬LogDateL (fun o => argsOf' "time.localtime" (fun _ => []) (logDate o)) := logDate_wrong (by decide +kernel)
def AddressL (p : V → M V) : Prop := Obeys AddressAt p
theorem address_wrong {p : V → M V} (v) (d : look [] (p me1 (slW [("client_address", .ok v)]) s0) ≠ look [] (address me1 (slW [("client_address", .ok v)]) s0)) : ¬AddressL p := not_obeys (f := address) (fun _ _ _ _ => addressString_iff) [] _ _ s0 d
theorem address_wrong1 : ¬AddressL (fun o => readP o "client_address") := address_wrong (V.list [st "h", .int 5]) (by decide +kernel)
theorem address_wrong2 : ¬AddressL (fun o => passes "IndexError" (address o)) := address_wrong (st "") (by decide +kernel)
theorem address_wrong3 : ¬AddressL (fun o => attrAs "client_address" "server" (address o)) := address_wrong (V.list [st "h", .int 5]) (by decide +kernel)

def OneRequestL (p : V → M V) : Prop := Obeys OneRequestAt p
def orW (l : T := cs "GET / HTTP/1.0") (at_ : List (String × A) := []) (r : List (String × List A) := []) : World := slW ([("raw_requestline", .ok (bytesV l)), ("command", .ok (st "GET"))] ++ at_) (r ++ [("parse_request", [yes])])
def late : A := oops "TimeoutError" ["OSError"]
theorem oneRequest_wrong {p : V → M V} (w) (d : look [] (p me1 w s0) ≠ look [] (oneRequest me1 w s0)) : ¬OneRequestL p := not_obeys (f := oneRequest) (fun _ _ _ _ => oneRequest_iff) [] _ w s0 d
/-- The end of the input is an error of the request. -/
theorem oneRequest_wrong1 : ¬OneRequestL (fun o => noSet "close_connection" (oneRequest o)) := oneRequest_wrong (orW []) (by decide +kernel)
theorem oneRequest_wrong2 : ¬OneRequestL (fun o => faked (fun c => decide (target c = cs "parse_request")) yes (oneRequest o)) := oneRequest_wrong (orW (r := [("parse_request", [no])])) (by decide +kernel)
theorem oneRequest_wrong3 : ¬OneRequestL (fun o => skip "flush" (oneRequest o)) := oneRequest_wrong orW (by decide +kernel)
/-- A method that is not there gets no answer. -/
theorem oneRequest_wrong4 : ¬OneRequestL (fun o => skip "send_error" (oneRequest o)) := oneRequest_wrong (orW (at_ := [("do_GET", .error AE)])) (by decide +kernel)
theorem oneRequest_wrong5 : ¬OneRequestL (fun o => oneTry o) := oneRequest_wrong (orW (r := [("readline", [late])])) (by decide +kernel)
/-- Any OSError is taken as the end of the time. -/
theorem oneRequest_wrong6 : ¬OneRequestL (fun o => passes "OSError" (oneRequest o)) := oneRequest_wrong (orW (r := [("readline", [ose])])) (by decide +kernel)
/-- readline() without a limit -/
theorem oneRequest_wrong7 : ¬OneRequestL (fun o => giving "readline" (fun _ => []) (oneRequest o)) := oneRequest_wrong orW (by decide +kernel)
/-- A short line gets the answer for a long one. -/
theorem oneRequest_wrong8 : ¬OneRequestL (fun o => do let _ ← meth o "send_error" [cls "HTTPStatus.URI_TOO_LONG"]; oneRequest o) := oneRequest_wrong orW (by decide +kernel)
/-- A parse_request that answers b'' is taken as true. -/
theorem oneRequest_wrong9 : ¬OneRequestL (fun o => faked (fun c => decide (target c = cs "parse_request")) yes (oneRequest o)) := oneRequest_wrong (orW (r := [("parse_request", [.ok (bytesV [])])])) (by decide +kernel)
/-- p n is handle with n turns at most. -/
def HandleL (p : Nat → V → World → S → Option (R V)) : Prop := ∀ o, LoopFrom (fun w => HandleAt o w) false fun n => p n o
def handleN (n : Nat) (o : V) : World → S → Option (R V) := loopM (handleStep o) n false
theorem handle_law : HandleL handleN := fun o => loop_from (fun w a s y => handleStep_iff w a s y) false
theorem handle_wrong {p : Nat → V → World → S → Option (R V)} (w : World) (d : (p 5 me1 w s0).map (look []) ≠ (handleN 5 me1 w s0).map (look [])) (h : (p 5 me1 w s0).isSome = true) (g : (handleN 5 me1 w s0).isSome = true) : ¬HandleL p := fun L => by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h; obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 g
  refine d ?_; rw [hy, hz, runs_one (fun a s x y h1 h2 => by rw [(handleStep_iff w a s x).1 h1, (handleStep_iff w a s y).1 h2]) ((L me1 w s0 y).1 5 hy) ((handle_law me1 w s0 z).1 5 hz)]
/-- close_connection is false once, then true. -/
def twice (n : A := no) : World := ⟨fun c s => (if c.fn = cs "getattr" then (if c.args.drop 1 = [st "close_connection"] then (if s.log.length < 5 then n else yes) else .ok (V.list (c.args.drop 1))) else ok, s.attrs), fun _ _ => ([], none)⟩
/-- One request, and no look at close_connection -/
theorem handle_wrong1 : ¬HandleL (fun _ o w s => some ((do let _ ← setV o "close_connection" (.bool true); let _ ← meth o "handle_one_request"; return .none : M V) w s)) := handle_wrong (twice) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- One that stops at close_connection = b'' -/
theorem handle_wrong4 : ¬HandleL (fun _ o w s => some ((do let _ ← setV o "close_connection" (.bool true); let _ ← meth o "handle_one_request"; return .none : M V) w s)) := handle_wrong (twice (.ok (bytesV []))) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- close_connection is not set before the first request. -/
theorem handle_wrong2 : ¬HandleL (fun n o w s => (handleN n o w s).map fun r => (r.1, { r.2 with log := r.2.log.filter fun c => c.fn ≠ cs "setattr" })) := handle_wrong (twice) (by decide +kernel) (by decide +kernel) (by decide +kernel)
/-- close_connection is asked before the first request already. -/
theorem handle_wrong3 : ¬HandleL (fun n o => loopM (handleStep o) n true) := handle_wrong (twice) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
