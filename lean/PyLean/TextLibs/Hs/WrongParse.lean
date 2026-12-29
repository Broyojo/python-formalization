import PyLean.TextLibs.Hs.Parse
import PyLean.TextLibs.Hs.Error
import PyLean.TextLibs.Hs.Wrong

/-! Lib/http/server.py: the laws of parse_request and send_error as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ParseRequestL (p : Kinds × V → M V) : Prop := Obeys ParseRequestAt p
/-- The line, the version of the server, the answers of headers.get() and what the other calls give -/
def prW (l : String) (v : String := "HTTP/1.1") (g : List A := [.ok (st ""), .ok (st "")]) (r : List (String × List A) := []) (path : String := "/") : World :=
  slW [("raw_requestline", .ok (bytesV (cs l))), ("default_request_version", .ok (st "HTTP/0.9")), ("request_version", .ok (st "HTTP/1.1")), ("protocol_version", .ok (st v)), ("path", .ok (st path)), ("headers", o 4)] (r ++ [("http.client.parse_headers", [o 4]), ("get", g)])
theorem parse_wrong {p : Kinds × V → M V} (w) (d : look [] (p (k0, me1) w s0) ≠ look [] (parseRequest (k0, me1) w s0)) : ¬ParseRequestL p := not_obeys (f := parseRequest) (fun _ _ _ _ => parseRequest_iff) [] _ w s0 d
/-- The command of the request before stays when the line is wrong. -/
theorem parse_wrong1 : ¬ParseRequestL (fun a => noSet "command" (parseRequest a)) := parse_wrong (prW "x\r\n") (by decide +kernel)
/-- Blanks at the end are cut, too. -/
theorem parse_wrong2 : ¬ParseRequestL (fun a => setAs "requestline" (st "x") (parseRequest a)) := parse_wrong (prW "x \r\n") (by decide +kernel)
/-- HTTP/1.1 does not keep the connection. -/
theorem parse_wrong3 : ¬ParseRequestL (fun a => setAs "close_connection" (.bool true) (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1") (by decide +kernel)
/-- The version of the server is not looked at. -/
theorem parse_wrong4 : ¬ParseRequestL (fun a => faked (isAttr "protocol_version") (.ok (st "HTTP/1.1")) (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1" "HTTP/1.0") (by decide +kernel)
/-- The slashes at the beginning stay. -/
theorem parse_wrong5 : ¬ParseRequestL (fun a => setAs "path" (st "//a") (parseRequest a)) := parse_wrong (prW "GET //a HTTP/1.1" (path := "//a")) (by decide +kernel)
/-- A wrong version gets no answer. -/
theorem parse_wrong6 : ¬ParseRequestL (fun a => skip "send_error" (parseRequest a)) := parse_wrong (prW "GET / HTTP/1") (by decide +kernel)
theorem parse_wrong7 : ¬ParseRequestL (fun a => noKw "http.client.parse_headers" (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1") (by decide +kernel)
/-- headers.get(name) without '' -/
theorem parse_wrong8 : ¬ParseRequestL (fun a => giving "get" (fun l => l.take 1) (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1") (by decide +kernel)
theorem parse_wrong9 : ¬ParseRequestL (fun a => skip "handle_expect_100" (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1" (g := [.ok (st ""), .ok (st "100-Continue")]) (r := [("handle_expect_100", [yes])])) (by decide +kernel)
/-- A false answer of handle_expect_100 is not passed on. -/
theorem parse_wrong10 : ¬ParseRequestL (fun a => onAnswer (fun _ => .bool true) (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1" (g := [.ok (st ""), .ok (st "100-Continue")]) (r := [("handle_expect_100", [no])])) (by decide +kernel)
/-- Too many headers are no error of the client. -/
theorem parse_wrong11 : ¬ParseRequestL (fun a => skip "send_error" (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1" (r := [("http.client.parse_headers", [oops "HTTPException" ["Exception"]])])) (by decide +kernel)
/-- A long line has the text for too many headers. -/
theorem parse_wrong12 : ¬ParseRequestL (fun a => giving "send_error" (fun l => match l with | [c, _, t] => [c, st "Too many headers", t] | l => l) (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1" (r := [("http.client.parse_headers", [oops "LineTooLong" ["HTTPException", "Exception"]])])) (by decide +kernel)
/-- Each error of parse_headers is caught. -/
theorem parse_wrong13 : ¬ParseRequestL (fun a => passes "OSError" (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1" (r := [("http.client.parse_headers", [ose])])) (by decide +kernel)
/-- request_version stays when the line is wrong. -/
theorem parse_wrong14 : ¬ParseRequestL (fun a => setAs "request_version" (st "HTTP/0.9") (parseRequest a)) := parse_wrong (prW "POST /") (by decide +kernel)
/-- An answer b'' of handle_expect_100 is taken as true. -/
theorem parse_wrong15 : ¬ParseRequestL (fun a => onAnswer (fun _ => .bool true) (parseRequest a)) := parse_wrong (prW "GET / HTTP/1.1" (g := [.ok (st ""), .ok (st "100-Continue")]) (r := [("handle_expect_100", [.ok (bytesV [])])])) (by decide +kernel)
/-- A memoryview is no line. -/
theorem parse_wrong16 : ¬ParseRequestL (fun a => parseRequest ({ a.1 with buf := fun _ => none }, a.2)) := not_obeys (f := parseRequest) (fun _ _ _ _ => parseRequest_iff) [] (k1, me1) (slW [("raw_requestline", o 6)]) s0 (by decide +kernel)

def SendErrorL (p : ErrArgs → M V) : Prop := Obeys SendErrorAt p
def seW (c : String := "GET") (r : List (String × List A) := []) : World := slW [("error_message_format", .ok (st "%(code)d %(message)s: %(explain)s%%")), ("command", .ok (st c)), ("responses", o 7), ("error_content_type", .ok (st "text/html"))]
  (r ++ [("[]", [.ok (V.list [st "No", st "why"])]), ("html.escape", [.ok (st "é"), .ok (st "why")])])
theorem sendError_wrong {p : ErrArgs → M V} (c m e w) (d : look [] (p (me1, c, m, e) w s0) ≠ look [] (sendError (me1, c, m, e) w s0)) : ¬SendErrorL p := not_obeys (f := sendError) (fun _ _ _ _ => sendError_iff) [] _ w s0 d
theorem sendError_wrong1 : ¬SendErrorL (fun a => sendError (a.1, a.2.1, a.2.2.1, none)) := sendError_wrong (.int 404) none (some (st "x")) seW (by decide +kernel)
/-- An empty message is taken as none. -/
theorem sendError_wrong2 : ¬SendErrorL (fun a => sendError (a.1, a.2.1, if a.2.2.1 = some (st "") then none else a.2.2.1, a.2.2.2)) := sendError_wrong (.int 404) (some (st "")) none seW (by decide +kernel)
/-- A code that is not in responses is a KeyError. -/
theorem sendError_wrong3 : ¬SendErrorL (fun a => do let _ ← texts a.1 a.2.1; sendError a) := sendError_wrong (.int 999) none none (seW (r := [("[]", [oops "KeyError" ["LookupError", "Exception"]])])) (by decide +kernel)
/-- html.escape changes quotes, too. -/
theorem sendError_wrong4 : ¬SendErrorL (fun a => noKw "html.escape" (sendError a)) := sendError_wrong (.int 404) none none seW (by decide +kernel)
/-- The body goes out for HEAD, too. -/
theorem sendError_wrong5 : ¬SendErrorL (fun a => faked (isAttr "command") (.ok (st "GET")) (sendError a)) := sendError_wrong (.int 404) none none (seW "HEAD") (by decide +kernel)
/-- Content-Length counts characters: here 11, not 12. -/
theorem sendError_wrong6 : ¬SendErrorL (fun a => giving "send_header" (fun l => if l.head? = some (st "Content-Length") then [st "Content-Length", st "11"] else l) (sendError a)) := sendError_wrong (.int 404) none none seW (by decide +kernel)
theorem sendError_wrong7 : ¬SendErrorL (fun a => skip "log_error" (sendError a)) := sendError_wrong (.int 404) none none seW (by decide +kernel)
/-- An answer 204 has a body. -/
theorem sendError_wrong8 : ¬SendErrorL (fun a => do let r ← sendError a; if a.2.1 = .int 204 then do { let _ ← meth (← readP a.1 "wfile") "write" [bytesV (cs "x")]; return r } else return r) := sendError_wrong (.int 204) none none seW (by decide +kernel)
/-- A command whose own != answers b'' is no HEAD, and gets a body. -/
theorem sendError_wrong9 : ¬SendErrorL (fun a => faked (isFn "!=") yes (sendError a)) := sendError_wrong (.int 404) none none (slW [("error_message_format", .ok (st "x")), ("command", o 9), ("responses", o 7), ("error_content_type", .ok (st "text/html"))] [("!=", [.ok (bytesV [])]), ("[]", [.ok (V.list [st "No", st "why"])]), ("html.escape", [.ok (st "é"), .ok (st "why")])]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Hs
