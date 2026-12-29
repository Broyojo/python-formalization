import PyLean.TextLibs.Wh.Wrong
import PyLean.TextLibs.Wh.Rest

/-! Lib/wsgiref/handlers.py: the laws of Wh/Rest.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ConvertL (p : V × V × T → M V) : Prop := Obeys ConvertAt p
/-- Each value passes. -/
theorem convert_wrong1 : ¬ConvertL (fun a => return a.2.1) := wr convert_iff (me1, .int 5, cs "Status") (slW []) (by decide +kernel)
/-- The value is made a text. -/
theorem convert_wrong2 : ¬ConvertL (fun a => do return .str (← strM a.2.1)) := wr convert_iff (me1, .int 5, cs "Status") (slW []) (by decide +kernel)
/-- The title is left out. -/
theorem convert_wrong3 : ¬ConvertL (fun a => convertM (a.1, a.2.1, [])) := wr convert_iff (me1, .int 5, cs "Status") (slW []) (by decide +kernel)
/-- The text of the value and not its repr -/
theorem convert_wrong4 : ¬ConvertL (fun a => textOr a.2.1 (fun _ => return a.2.1) do let r ← strM a.2.1; raise (assertX (a.2.2 ++ (cs " must be of type str (got " ++ (r ++ cs ")"))))) := wr convert_iff (me1, .obj 2, cs "Status") (slW [] [("str", [txt "x"]), ("repr", [txt "<x>"])]) (by decide +kernel)

def ValidL (p : V × T → M V) : Prop := Obeys ValidAt p
/-- Control characters pass. -/
theorem valid_wrong1 : ¬ValidL (fun a => validM (a.1, a.2.filter fun c => decide (32 ≤ c))) := wr valid_iff (me1, cs "200 OK" ++ [10]) (slW []) (by decide +kernel)
/-- DEL passes. -/
theorem valid_wrong2 : ¬ValidL (fun a => validM (a.1, a.2.filter fun c => decide (c ≠ 127))) := wr valid_iff (me1, cs "200 OK" ++ [127]) (slW []) (by decide +kernel)
/-- Three characters are enough. -/
theorem valid_wrong3 : ¬ValidL (fun a => if a.2.length = 3 then return .none else validM a) := wr valid_iff (me1, cs "200") (slW []) (by decide +kernel)
/-- Only the first character must be a digit. -/
theorem valid_wrong4 : ¬ValidL (fun a => validM (a.1, a.2.take 1 ++ cs "00" ++ a.2.drop 3)) := wr valid_iff (me1, cs "2x0 OK") (slW []) (by decide +kernel)
/-- Only 0 to 9 are digits. -/
theorem valid_wrong5 : ¬ValidL (fun a => if ∀ c ∈ a.2.take 3, 48 ≤ c ∧ c ≤ 57 then validM a else raise (assertT "Status message must begin w/3-digit code")) := wr valid_iff (me1, [0x662, 0x660, 0x660] ++ cs " x") (slW []) (by decide +kernel)
/-- The space is not asked for. -/
theorem valid_wrong6 : ¬ValidL (fun a => validM (a.1, a.2.take 3 ++ 32 :: a.2.drop 4)) := wr valid_iff (me1, cs "200OK") (slW []) (by decide +kernel)
/-- The length is looked at first. -/
theorem valid_wrong7 : ¬ValidL (fun a => if a.2.length < 4 then raise (assertT "Status must be at least 4 characters") else validM a) := wr valid_iff (me1, [0]) (slW []) (by decide +kernel)

def StartL (p : StartArgs → M V) : Prop := Obeys StartAt p
/-- The headers may be set twice. -/
theorem start_wrong1 : ¬StartL (fun a => do let r ← tryX (startM a) ["AssertionError"] fun _ => return .none; return r) := wr start_iff { self := me1, status := st "200 OK", headers := listV [V.list [st "a", st "b"]] } (slW [("headers", o 2), ("headers_sent", no)] [("_convert_string_type", [txt "200 OK", txt "a", txt "b"]), ("is_hop_by_hop", [no])]) (by decide +kernel)
/-- exc_info is dropped. -/
theorem start_wrong2 : ¬StartL (fun a => startM { a with exc := none }) := wr start_iff { self := me1, status := st "200 OK", headers := listV [V.list [st "a", st "b"]], exc := some (.obj 5), active := some (builtinX "ValueError" [] (cs "v")) } (slW [("headers", o 2), ("headers_sent", no)] [("_convert_string_type", [txt "200 OK", txt "a", txt "b"]), ("is_hop_by_hop", [no])]) (by decide +kernel)
/-- The exception is not raised again behind sent headers. -/
theorem start_wrong3 : ¬StartL (fun a => passes "ValueError" (startM a)) := wr start_iff { self := me1, status := st "200 OK", headers := listV [V.list [st "a", st "b"]], exc := some (.obj 5), active := some (builtinX "ValueError" [] (cs "v")) } (slW [("headers", o 2), ("headers_sent", yes)] [("_convert_string_type", [txt "200 OK", txt "a", txt "b"]), ("is_hop_by_hop", [no])]) (by decide +kernel)
/-- Another exception is raised again. -/
theorem start_wrong4 : ¬StartL (fun a => startM { a with active := none }) := wr start_iff { self := me1, status := st "200 OK", headers := listV [V.list [st "a", st "b"]], exc := some (.obj 5), active := some (builtinX "ValueError" [] (cs "v")) } (slW [("headers", o 2), ("headers_sent", yes)] [("_convert_string_type", [txt "200 OK", txt "a", txt "b"]), ("is_hop_by_hop", [no])]) (by decide +kernel)
/-- The status is kept as _convert_string_type gave it. -/
theorem start_wrong5 : ¬StartL (fun a => setAs "status" (.obj 9) (startM a)) := wr start_iff { self := me1, status := st "200 OK", headers := listV [V.list [st "a", st "b"]] } (slW [("headers", .ok .none), ("headers_sent", no)] [("_convert_string_type", [txt "200 OK", txt "a", txt "b"]), ("is_hop_by_hop", [no])]) (by decide +kernel)
/-- The status is not checked. -/
theorem start_wrong6 : ¬StartL (fun a => skip "_validate_status" (startM a)) := wr start_iff { self := me1, status := st "200 OK", headers := listV [V.list [st "a", st "b"]] } (slW [("headers", .ok .none), ("headers_sent", no)] [("_convert_string_type", [txt "200 OK", txt "a", txt "b"]), ("is_hop_by_hop", [no])]) (by decide +kernel)
/-- Hop-by-hop headers pass. -/
theorem start_wrong7 : ¬StartL (fun a => heard "is_hop_by_hop" no (faked (isFn "is_hop_by_hop") no (startM a))) := wr start_iff { self := me1, status := st "200 OK", headers := listV [V.list [st "a", st "b"]] } (slW [("headers", .ok .none), ("headers_sent", no)] [("_convert_string_type", [txt "200 OK", txt "a", txt "b"]), ("is_hop_by_hop", [yes])]) (by decide +kernel)
/-- The value of a header is not checked. -/
theorem start_wrong8 : ¬StartL (fun a => altered (fun c => if c.args.getLast? = some (st "Header value") then { c with args := c.args.dropLast ++ [st "Header name"] } else c) (startM a)) := wr start_iff { self := me1, status := st "200 OK", headers := listV [V.list [st "a", st "b"]] } (slW [("headers", .ok .none), ("headers_sent", no)] [("_convert_string_type", [txt "200 OK", txt "a", txt "b"]), ("is_hop_by_hop", [no])]) (by decide +kernel)
/-- None is given and not write. -/
theorem start_wrong9 : ¬StartL (fun a => give0 (startM a)) := wr start_iff { self := me1, status := st "200 OK", headers := listV [V.list [st "a", st "b"]] } (slW [("headers", .ok .none), ("write", o 7)]) (by decide +kernel)

def PreambleL (p : V × Kinds → M V) : Prop := Obeys PreambleAt p
/-- The line ends with a line feed only. -/
theorem preamble_wrong1 : ¬PreambleL (fun a => giving "_write" (fun l => if l = [bytesV (cs "HTTP/1.0 200 OK\r\n")] then [bytesV (cs "HTTP/1.0 200 OK\n")] else l) (preambleM a)) := wr preamble_iff (me1, k0) (slW [("origin_server", yes), ("http_version", txt "1.0"), ("status", txt "200 OK"), ("server_software", txt "S"), ("headers", o 3)] [("client_is_modern", [yes]), ("in", [no]), ("format_date_time", [txt "D"])]) (by decide +kernel)
/-- A Date that is there is sent twice. -/
theorem preamble_wrong2 : ¬PreambleL (fun a => faked (isFn "in") no (preambleM a)) := wr preamble_iff (me1, k0) (slW [("origin_server", yes), ("http_version", txt "1.0"), ("status", txt "200 OK"), ("server_software", txt "S"), ("headers", o 3)] [("client_is_modern", [yes]), ("in", [yes]), ("format_date_time", [txt "D"])]) (by decide +kernel)
/-- The Server is not sent. -/
theorem preamble_wrong3 : ¬PreambleL (fun a => giving "_write" (fun l => if l = [bytesV (cs "Server: S\r\n")] then [] else l) (preambleM a)) := wr preamble_iff (me1, k0) (slW [("origin_server", yes), ("http_version", txt "1.0"), ("status", txt "200 OK"), ("server_software", txt "S"), ("headers", o 3)] [("client_is_modern", [yes]), ("in", [no]), ("format_date_time", [txt "D"])]) (by decide +kernel)
/-- The status line has HTTP/1.1. -/
theorem preamble_wrong4 : ¬PreambleL (fun a => giving "_write" (fun l => if l = [bytesV (cs "HTTP/1.0 200 OK\r\n")] then [bytesV (cs "HTTP/1.1 200 OK\r\n")] else l) (preambleM a)) := wr preamble_iff (me1, k0) (slW [("origin_server", yes), ("http_version", txt "1.0"), ("status", txt "200 OK"), ("server_software", txt "S"), ("headers", o 3)] [("client_is_modern", [yes]), ("in", [no]), ("format_date_time", [txt "D"])]) (by decide +kernel)
/-- A gateway gets the status line of HTTP. -/
theorem preamble_wrong5 : ¬PreambleL (fun a => giving "_write" (fun l => if l = [bytesV (cs "Status: 200 OK\r\n")] then [bytesV (cs "HTTP/1.0 200 OK\r\n")] else l) (preambleM a)) := wr preamble_iff (me1, k0) (slW [("origin_server", no), ("http_version", txt "1.0"), ("status", txt "200 OK"), ("server_software", txt "S"), ("headers", o 3)] [("client_is_modern", [yes]), ("in", [no]), ("format_date_time", [txt "D"])]) (by decide +kernel)
/-- An old client gets a preamble. -/
theorem preamble_wrong6 : ¬PreambleL (fun a => heard "client_is_modern" yes (preambleM a)) := wr preamble_iff (me1, k0) (slW [("origin_server", yes), ("http_version", txt "1.0"), ("status", txt "200 OK"), ("server_software", txt "S"), ("headers", o 3)] [("client_is_modern", [no]), ("in", [no]), ("format_date_time", [txt "D"])]) (by decide +kernel)

def NeedsL (p : T → M V) : Prop := Obeys NeedsAt p
/-- REDIRECT_ is not taken off. -/
theorem needs_wrong1 : ¬NeedsL (fun k => if cs "REDIRECT_" <+: k then return .bool false else needsM k) := wr needs_iff (cs "REDIRECT_HTTPS") (slW []) (by decide +kernel)
/-- It is taken off once only. -/
theorem needs_wrong2 : ¬NeedsL (fun k => if cs "REDIRECT_REDIRECT_" <+: k then return .bool false else needsM k) := wr needs_iff (cs "REDIRECT_REDIRECT_HTTPS") (slW []) (by decide +kernel)
/-- Each name with REDIRECT_ -/
theorem needs_wrong3 : ¬NeedsL (fun k => if cs "REDIRECT_" <+: k then return .bool true else needsM k) := wr needs_iff (cs "REDIRECT_URL") (slW []) (by decide +kernel)
/-- SSL_ is forgotten. -/
theorem needs_wrong4 : ¬NeedsL (fun k => if cs "SSL_" <+: k then return .bool false else needsM k) := wr needs_iff (cs "SSL_CIPHER") (slW []) (by decide +kernel)
/-- REQUEST_URI too -/
theorem needs_wrong5 : ¬NeedsL (fun k => if k = cs "REQUEST_URI" then return .bool true else needsM k) := wr needs_iff (cs "REQUEST_URI") (slW []) (by decide +kernel)

def IisInitL (p : V → M V) : Prop := Obeys IisInitAt p
/-- The name is not taken off the path. -/
theorem iisInit_wrong1 : ¬IisInitL (fun o => skip "[]=" (iisInit o)) := wr iisInit_iff me1 (slW [] [("read_environ", [o 9]), ("get", [txt "/a/b", txt "/a"])]) (by decide +kernel)
/-- It is taken off also in the middle of a name. -/
theorem iisInit_wrong2 : ¬IisInitL (fun o => do let r ← iisInit o; let _ ← setAt (.obj 9) "PATH_INFO" (st "b"); return r) := wr iisInit_iff me1 (slW [] [("read_environ", [o 9]), ("get", [txt "/ab", txt "/a"])]) (by decide +kernel)
/-- The slash behind it is taken off too. -/
theorem iisInit_wrong3 : ¬IisInitL (fun o => reArg "[]=" (fun l => l.set 2 (st "b")) (iisInit o)) := wr iisInit_iff me1 (slW [] [("read_environ", [o 9]), ("get", [txt "/a/b", txt "/a"])]) (by decide +kernel)
/-- multithread is true. -/
theorem iisInit_wrong4 : ¬IisInitL (fun o => altered (renamed "BaseCGIHandler.__init__" fun c => { c with kw := kws [("multithread", .bool true), ("multiprocess", .bool true)] }) (iisInit o)) := wr iisInit_iff me1 (slW [] [("read_environ", [o 9]), ("get", [txt "", txt ""])]) (by decide +kernel)
/-- The environ is not handed on. -/
theorem iisInit_wrong5 : ¬IisInitL (fun o => reArg "BaseCGIHandler.__init__" (fun l => l.take 4) (iisInit o)) := wr iisInit_iff me1 (slW [] [("read_environ", [o 9]), ("get", [txt "", txt ""])]) (by decide +kernel)

/-! ### The loops -/
def FinishL (p : V → Nat → World → S → Option (R V)) : Prop := ∀ o, LoopFrom (fun w a s y => FinishAt o w a s y) none (p o)
theorem finish_law : FinishL finishResponse := fun o => loop_from (step := finishStep o) (fun _ _ _ _ => finishStep_iff) _
theorem finish_wrong {p : V → Nat → World → S → Option (R V)} (w) (d : (seen [] (p me1 9 w s0)).isSome = true ∧ (seen [] (finishResponse me1 9 w s0)).isSome = true ∧ seen [] (p me1 9 w s0) ≠ seen [] (finishResponse me1 9 w s0)) : ¬FinishL p := fun L =>
  loop_wrong (step := finishStep me1) (p := fun n _ => p me1 n) (fun _ _ _ _ => finishStep_iff) [] 9 none w s0 d (L me1)
def OutL (p : V × T → Nat → World → S → Option (R V)) : Prop := ∀ a, LoopFrom (fun w x s y => OutAt a w x s y) none (p a)
theorem out_law : OutL simpleWrite := fun a => loop_from (step := outStep a) (fun _ _ _ _ => outStep_iff) _
theorem out_wrong {p : V × T → Nat → World → S → Option (R V)} (a w) (d : (seen [] (p a 9 w s0)).isSome = true ∧ (seen [] (simpleWrite a 9 w s0)).isSome = true ∧ seen [] (p a 9 w s0) ≠ seen [] (simpleWrite a 9 w s0)) : ¬OutL p := fun L =>
  loop_wrong (step := outStep a) (p := fun n _ => p a n) (fun _ _ _ _ => outStep_iff) [] 9 none w s0 d (L a)
def fW (wr : A := ok) (file : A := no) (send : A := no) : World := slW [("result", .ok (listV [bytesV (cs "a"), bytesV (cs "b")]))] [("result_is_file", [file]), ("sendfile", [send]), ("write", [wr])]
def fO (wr : A := ok) : World := slW [("result", o 5)] [("result_is_file", [no]), ("iter", [o 6]), ("next", [oops "StopIteration"]), ("write", [wr]), ("finish_content", [wr])]
def oW (l : List A) : World := slW [("stdout", o 5)] [("write", l)]
def abc : V × T := (me1, cs "abc")
/-- The handler is not closed. -/
theorem finish_wrong1 : ¬FinishL (fun o => dropped "close" (finishResponse o)) := finish_wrong (fW) (by decide +kernel)
/-- The content is not finished. -/
theorem finish_wrong2 : ¬FinishL (fun o => dropped "finish_content" (finishResponse o)) := finish_wrong (fW) (by decide +kernel)
/-- Only one block is written. -/
theorem finish_wrong3 : ¬FinishL (fun o => alteredN (told "write" fun l => if l = [bytesV (cs "b")] then [] else l) (finishResponse o)) := finish_wrong (fW) (by decide +kernel)
/-- The error is held back. -/
theorem finish_wrong4 : ¬FinishL (fun o => endsAs (fun r => match r with | (.error _, s) => (.ok .none, s) | r => r) (finishResponse o)) := finish_wrong (fW value) (by decide +kernel)
/-- The result is not closed behind an error. -/
theorem finish_wrong5 : ¬FinishL (fun o => dropped "close" (finishResponse o)) := finish_wrong (fO value) (by decide +kernel)
/-- A file that was sent is written too. -/
theorem finish_wrong6 : ¬FinishL (fun o => nth "sendfile" no (finishResponse o)) := finish_wrong (fW ok yes yes) (by decide +kernel)
/-- sendfile() is called for a result that is no file. -/
theorem finish_wrong7 : ¬FinishL (fun o => nth "result_is_file" yes (finishResponse o)) := finish_wrong (fW ok no no) (by decide +kernel)
/-- There is no warning. -/
theorem out_wrong1 : ¬OutL (fun a => dropped "warn" (simpleWrite a)) := out_wrong abc (oW [int 1, int 2]) (by decide +kernel)
/-- The rest is lost. -/
theorem out_wrong2 : ¬OutL (fun a => dropped "write" (simpleWrite a)) := out_wrong abc (oW [int 1, int 2]) (by decide +kernel)
/-- The whole is written again. -/
theorem out_wrong3 : ¬OutL (fun a => alteredN (told "write" fun l => if l = [bytesV (cs "bc")] then [bytesV (cs "abc")] else l) (simpleWrite a)) := out_wrong abc (oW [int 1, int 2]) (by decide +kernel)
/-- Each write() that is not complete is an error. -/
theorem out_wrong4 : ¬OutL (fun a => endsAs (fun r => (.error (builtinX "OSError" []), r.2)) (simpleWrite a)) := out_wrong abc (oW [int 1, int 2]) (by decide +kernel)
/-- The class of the warning is UserWarning. -/
theorem out_wrong5 : ¬OutL (fun a => alteredN (fun c => if c.fn = cs "warn" then { c with args := c.args.take 1 } else c) (simpleWrite a)) := out_wrong abc (oW [int 1, int 2]) (by decide +kernel)
/-- The number of bytes is given. -/
theorem out_wrong6 : ¬OutL (fun a => endsAs (fun r => (.ok (.int 3), r.2)) (simpleWrite a)) := out_wrong abc (oW [int 3]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
