import PyLean.TextLibs.Sk.WrongNet
import PyLean.TextLibs.Wh.Base

/-! Lib/wsgiref/handlers.py: the laws of Wh/Base.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def broken : A := oops "BrokenPipeError" ["ConnectionError", "OSError"]
def value : A := oops "ValueError"

def NoWriteL (p : List V → M V) : Prop := Obeys AbsentAt p
/-- None is given. -/
theorem noWrite_wrong1 : ¬NoWriteL (fun _ => return .none) := wr absent_iff [] (slW []) (by decide +kernel)
/-- The class is RuntimeError. -/
theorem noWrite_wrong2 : ¬NoWriteL (fun _ => raise (builtinX "RuntimeError" [])) := wr absent_iff [] (slW []) (by decide +kernel)
/-- self is asked first. -/
theorem noWrite_wrong3 : ¬NoWriteL (fun l => do let _ ← readP (l.headD .none) "stdout"; absent l) := wr absent_iff [me1] (slW []) (by decide +kernel)

def NoFlushL (p : List V → M V) : Prop := Obeys AbsentAt p
/-- None is given. -/
theorem noFlush_wrong1 : ¬NoFlushL (fun _ => return .none) := wr absent_iff [] (slW []) (by decide +kernel)
/-- The class is RuntimeError. -/
theorem noFlush_wrong2 : ¬NoFlushL (fun _ => raise (builtinX "RuntimeError" [])) := wr absent_iff [] (slW []) (by decide +kernel)
/-- self is asked first. -/
theorem noFlush_wrong3 : ¬NoFlushL (fun l => do let _ ← readP (l.headD .none) "stdout"; absent l) := wr absent_iff [me1] (slW []) (by decide +kernel)

def NoStdinL (p : List V → M V) : Prop := Obeys AbsentAt p
/-- None is given. -/
theorem noStdin_wrong1 : ¬NoStdinL (fun _ => return .none) := wr absent_iff [] (slW []) (by decide +kernel)
/-- The class is RuntimeError. -/
theorem noStdin_wrong2 : ¬NoStdinL (fun _ => raise (builtinX "RuntimeError" [])) := wr absent_iff [] (slW []) (by decide +kernel)
/-- self is asked first. -/
theorem noStdin_wrong3 : ¬NoStdinL (fun l => do let _ ← readP (l.headD .none) "stdout"; absent l) := wr absent_iff [me1] (slW []) (by decide +kernel)

def NoStderrL (p : List V → M V) : Prop := Obeys AbsentAt p
/-- None is given. -/
theorem noStderr_wrong1 : ¬NoStderrL (fun _ => return .none) := wr absent_iff [] (slW []) (by decide +kernel)
/-- The class is RuntimeError. -/
theorem noStderr_wrong2 : ¬NoStderrL (fun _ => raise (builtinX "RuntimeError" [])) := wr absent_iff [] (slW []) (by decide +kernel)
/-- self is asked first. -/
theorem noStderr_wrong3 : ¬NoStderrL (fun l => do let _ ← readP (l.headD .none) "stdout"; absent l) := wr absent_iff [me1] (slW []) (by decide +kernel)

def NoVarsL (p : List V → M V) : Prop := Obeys AbsentAt p
/-- None is given. -/
theorem noVars_wrong1 : ¬NoVarsL (fun _ => return .none) := wr absent_iff [] (slW []) (by decide +kernel)
/-- The class is RuntimeError. -/
theorem noVars_wrong2 : ¬NoVarsL (fun _ => raise (builtinX "RuntimeError" [])) := wr absent_iff [] (slW []) (by decide +kernel)
/-- self is asked first. -/
theorem noVars_wrong3 : ¬NoVarsL (fun l => do let _ ← readP (l.headD .none) "stdout"; absent l) := wr absent_iff [me1] (slW []) (by decide +kernel)

def NoSendingL (p : V → M V) : Prop := Obeys NoSendingAt p
/-- None is given. -/
theorem noSending_wrong1 : ¬NoSendingL (fun _ => return .none) := wr noSending_iff me1 (slW []) (by decide +kernel)
/-- True is given. -/
theorem noSending_wrong2 : ¬NoSendingL (fun _ => return .bool true) := wr noSending_iff me1 (slW []) (by decide +kernel)
/-- It raises, as the abstract methods do. -/
theorem noSending_wrong3 : ¬NoSendingL (fun _ => raise notHere) := wr noSending_iff me1 (slW []) (by decide +kernel)

def SimpleInitL (p : InitArgs → M V) : Prop := Obeys SimpleInitAt p
/-- multithread is false by default. -/
theorem simpleInit_wrong1 : ¬SimpleInitL (fun a => simpleInit { a with thread := some (dflt a.thread (.bool false)) }) := wr simpleInit_iff { self := me1, stdin := .obj 2, stdout := .obj 3, stderr := .obj 4, environ := .obj 5 } (slW []) (by decide +kernel)
/-- multiprocess is true by default. -/
theorem simpleInit_wrong2 : ¬SimpleInitL (fun a => simpleInit { a with process := some (dflt a.process (.bool true)) }) := wr simpleInit_iff { self := me1, stdin := .obj 2, stdout := .obj 3, stderr := .obj 4, environ := .obj 5 } (slW []) (by decide +kernel)
/-- stdout and stderr change places. -/
theorem simpleInit_wrong3 : ¬SimpleInitL (fun a => simpleInit { a with stdout := a.stderr, stderr := a.stdout }) := wr simpleInit_iff { self := me1, stdin := .obj 2, stdout := .obj 3, stderr := .obj 4, environ := .obj 5 } (slW []) (by decide +kernel)
/-- base_env is not set. -/
theorem simpleInit_wrong4 : ¬SimpleInitL (fun a => noSet "base_env" (simpleInit a)) := wr simpleInit_iff { self := me1, stdin := .obj 2, stdout := .obj 3, stderr := .obj 4, environ := .obj 5 } (slW []) (by decide +kernel)
/-- multithread is dropped. -/
theorem simpleInit_wrong5 : ¬SimpleInitL (fun a => simpleInit { a with thread := none }) := wr simpleInit_iff { self := me1, stdin := .obj 2, stdout := .obj 3, stderr := .obj 4, environ := .obj 5, thread := some (.int 0) } (slW []) (by decide +kernel)

def GetStdinL (p : V → M V) : Prop := Obeys (GetAt "stdin") p
/-- Another stream -/
theorem getStdin_wrong1 : ¬GetStdinL (fun o => readP o "stdout") := wr getStdin_iff me1 (slW [("stdin", o 2), ("stdout", o 3)]) (by decide +kernel)
/-- None is given. -/
theorem getStdin_wrong2 : ¬GetStdinL (fun o => do let _ ← getStdin o; return .none) := wr getStdin_iff me1 (slW [("stdin", o 2)]) (by decide +kernel)
/-- The stream of sys -/
theorem getStdin_wrong3 : ¬GetStdinL (fun _ => readP (cls "sys") "stdin") := wr getStdin_iff me1 (slW [("stdin", o 2)]) (by decide +kernel)

def GetStderrL (p : V → M V) : Prop := Obeys (GetAt "stderr") p
/-- Another stream -/
theorem getStderr_wrong1 : ¬GetStderrL (fun o => readP o "stdin") := wr getStderr_iff me1 (slW [("stderr", o 2), ("stdin", o 3)]) (by decide +kernel)
/-- None is given. -/
theorem getStderr_wrong2 : ¬GetStderrL (fun o => do let _ ← getStderr o; return .none) := wr getStderr_iff me1 (slW [("stderr", o 2)]) (by decide +kernel)
/-- The stream of sys -/
theorem getStderr_wrong3 : ¬GetStderrL (fun _ => readP (cls "sys") "stderr") := wr getStderr_iff me1 (slW [("stderr", o 2)]) (by decide +kernel)

def CgiVarsL (p : V → M V) : Prop := Obeys CgiVarsAt p
/-- os_environ and not base_env -/
theorem cgiVars_wrong1 : ¬CgiVarsL (fun o => do let u ← readP (← readP o "environ") "update"; let _ ← callV u [← readP o "os_environ"]; return .none) := wr cgiVars_iff me1 (slW []) (by decide +kernel)
/-- The answer of update() -/
theorem cgiVars_wrong2 : ¬CgiVarsL (fun o => do let u ← readP (← readP o "environ") "update"; callV u [← readP o "base_env"]) := wr cgiVars_iff me1 (slW [] [("update", [yes])]) (by decide +kernel)
/-- An error is held back. -/
theorem cgiVars_wrong3 : ¬CgiVarsL (fun o => passes "ValueError" (cgiVars o)) := wr cgiVars_iff me1 (slW [] [("update", [value])]) (by decide +kernel)

def FlushL (p : V → M V) : Prop := Obeys FlushAt p
/-- flush() is not kept. -/
theorem flush_wrong1 : ¬FlushL (fun o => noSet "_flush" (flushM o)) := wr flush_iff me1 (slW []) (by decide +kernel)
/-- It is kept and not called. -/
theorem flush_wrong2 : ¬FlushL (fun o => skip "flush" (flushM o)) := wr flush_iff me1 (slW []) (by decide +kernel)
/-- The stream itself is kept. -/
theorem flush_wrong3 : ¬FlushL (fun o => setAs "_flush" (.obj 5) (flushM o)) := wr flush_iff me1 (slW [("stdout", o 5)]) (by decide +kernel)

def CgiInitL (p : V → M V) : Prop := Obeys CgiInitAt p
/-- multithread is true. -/
theorem cgiInit_wrong1 : ¬CgiInitL (fun o => altered (renamed "BaseCGIHandler.__init__" fun c => { c with kw := kws [("multithread", .bool true), ("multiprocess", .bool true)] }) (cgiInit o)) := wr cgiInit_iff me1 (slW []) (by decide +kernel)
/-- os.environ is not read anew. -/
theorem cgiInit_wrong2 : ¬CgiInitL (fun o => reArg "BaseCGIHandler.__init__" (fun l => l.set 4 (.dict .nil)) (cgiInit o)) := wr cgiInit_iff me1 (slW [] [("read_environ", [o 9])]) (by decide +kernel)
/-- The error stream is the one of bytes too. -/
theorem cgiInit_wrong3 : ¬CgiInitL (fun o => reArg "BaseCGIHandler.__init__" (fun l => l.set 3 (.obj 8)) (cgiInit o)) := wr cgiInit_iff me1 (slW [("buffer", o 8)]) (by decide +kernel)

def SchemeL (p : V → M V) : Prop := Obeys SchemeAt p
/-- Always 'http' -/
theorem scheme_wrong1 : ¬SchemeL (fun o => onAnswer (fun _ => st "http") (schemeM o)) := wr scheme_iff me1 (slW [] [("guess_scheme", [txt "https"])]) (by decide +kernel)
/-- os_environ is asked. -/
theorem scheme_wrong2 : ¬SchemeL (fun o => do call "guess_scheme" [← readP o "os_environ"]) := wr scheme_iff me1 (slW [("environ", o 2), ("os_environ", o 3)]) (by decide +kernel)
/-- The answer is dropped. -/
theorem scheme_wrong3 : ¬SchemeL (fun o => give0 (schemeM o)) := wr scheme_iff me1 (slW [] [("guess_scheme", [txt "https"])]) (by decide +kernel)

def LengthL (p : V → M V) : Prop := Obeys LengthAt p
/-- The number of the blocks and not of the bytes -/
theorem length_wrong1 : ¬LengthL (fun o => reArg "[]=" (fun l => l.set 2 (st "1")) (lengthM o)) := wr length_iff me1 (slW [("result", .ok (listV [.int 1])), ("bytes_sent", int 7), ("headers", o 3)]) (by decide +kernel)
/-- An int and not its text -/
theorem length_wrong2 : ¬LengthL (fun o => reArg "[]=" (fun l => l.set 2 (.int 7)) (lengthM o)) := wr length_iff me1 (slW [("result", .ok (listV [.int 1])), ("bytes_sent", int 7), ("headers", o 3)]) (by decide +kernel)
/-- The header is set for two blocks too. -/
theorem length_wrong3 : ¬LengthL (fun o => do let _ ← lenM (← readP o "result"); let t ← strM (← readP o "bytes_sent"); let _ ← setAt (← readP o "headers") "Content-Length" (.str t); return .none) := wr length_iff me1 (slW [("result", .ok (listV [.int 1, .int 2])), ("bytes_sent", int 7), ("headers", o 3)]) (by decide +kernel)
/-- A TypeError of len() goes on. -/
theorem length_wrong4 : ¬LengthL (fun o => do let _ ← lenM (← readP o "result"); lengthM o) := wr length_iff me1 (slW [("result", o 2), ("headers", o 3)] [("len", [oops "TypeError"])]) (by decide +kernel)
/-- Each exception of len() is held back. -/
theorem length_wrong5 : ¬LengthL (fun o => passes "Exception" (lengthM o)) := wr length_iff me1 (slW [("result", o 2), ("headers", o 3)] [("len", [value])]) (by decide +kernel)

def CleanL (p : V → M V) : Prop := Obeys CleanAt p
/-- The length is computed also when there is one. -/
theorem clean_wrong1 : ¬CleanL (fun o => do let _ ← inM (st "Content-Length") (← readP o "headers"); let _ ← meth o "set_content_length"; return .none) := wr clean_iff me1 (slW [("headers", o 3)] [("in", [yes])]) (by decide +kernel)
/-- It is never computed. -/
theorem clean_wrong2 : ¬CleanL (fun o => skip "set_content_length" (cleanM o)) := wr clean_iff me1 (slW [("headers", o 3)] [("in", [no])]) (by decide +kernel)
/-- Another header is looked for. -/
theorem clean_wrong3 : ¬CleanL (fun o => reArg "in" (fun l => l.set 0 (st "Content-Type")) (cleanM o)) := wr clean_iff me1 (slW [("headers", o 3)] [("in", [no])]) (by decide +kernel)

def FinishContentL (p : V → M V) : Prop := Obeys FinishContentAt p
/-- The headers are sent twice. -/
theorem finishContent_wrong1 : ¬FinishContentL (fun o => do let _ ← readP o "headers_sent"; let _ ← meth (← readP o "headers") "setdefault" [st "Content-Length", st "0"]; let _ ← meth o "send_headers"; return .none) := wr finishContent_iff me1 (slW [("headers_sent", yes)]) (by decide +kernel)
/-- The length is not set. -/
theorem finishContent_wrong2 : ¬FinishContentL (fun o => skip "setdefault" (finishContent o)) := wr finishContent_iff me1 (slW [("headers_sent", no)]) (by decide +kernel)
/-- The length is an int. -/
theorem finishContent_wrong3 : ¬FinishContentL (fun o => giving "setdefault" (fun l => l.set 1 (.int 0)) (finishContent o)) := wr finishContent_iff me1 (slW [("headers_sent", no)]) (by decide +kernel)
/-- The headers are not sent. -/
theorem finishContent_wrong4 : ¬FinishContentL (fun o => skip "send_headers" (finishContent o)) := wr finishContent_iff me1 (slW [("headers_sent", no)]) (by decide +kernel)

def IsFileL (p : V → M V) : Prop := Obeys IsFileAt p
/-- isinstance() is asked for None too. -/
theorem isFile_wrong1 : ¬IsFileL (fun o => do let c ← readP o "wsgi_file_wrapper"; call "isinstance" [← readP o "result", c]) := wr isFile_iff me1 (slW [("wsgi_file_wrapper", .ok .none)]) (by decide +kernel)
/-- None for no wrapper -/
theorem isFile_wrong2 : ¬IsFileL (fun o => swap (.bool false) .none (isFileM o)) := wr isFile_iff me1 (slW [("wsgi_file_wrapper", .ok .none)]) (by decide +kernel)
/-- The arguments change places. -/
theorem isFile_wrong3 : ¬IsFileL (fun o => reArg "isinstance" List.reverse (isFileM o)) := wr isFile_iff me1 (slW [("wsgi_file_wrapper", o 2), ("result", o 3)]) (by decide +kernel)

def ModernL (p : V → M V) : Prop := Obeys ModernAt p
/-- The small letters are not made great. -/
theorem modern_wrong1 : ¬ModernL (fun o => do neM (← itemGet (← readP o "environ") (st "SERVER_PROTOCOL")) (st "HTTP/0.9")) := wr modern_iff me1 (slW [("environ", o 2)] [("[]", [txt "http/0.9"])]) (by decide +kernel)
/-- True for HTTP/0.9 -/
theorem modern_wrong2 : ¬ModernL (fun o => onAnswer (fun v => .bool !v.tru) (modernM o)) := wr modern_iff me1 (slW [("environ", o 2)] [("[]", [txt "HTTP/0.9"])]) (by decide +kernel)
/-- HTTP/1.0 is no modern one. -/
theorem modern_wrong3 : ¬ModernL (fun o => do neM (← upperM (← itemGet (← readP o "environ") (st "SERVER_PROTOCOL"))) (st "HTTP/1.0")) := wr modern_iff me1 (slW [("environ", o 2)] [("[]", [txt "HTTP/1.0"])]) (by decide +kernel)
/-- A KeyError is held back. -/
theorem modern_wrong4 : ¬ModernL (fun o => passes "KeyError" (modernM o)) := wr modern_iff me1 (slW [("environ", o 2)] [("[]", [oops "KeyError"])]) (by decide +kernel)

def SendHeadersL (p : V → M V) : Prop := Obeys SendHeadersAt p
/-- headers_sent stays false. -/
theorem sendHeaders_wrong1 : ¬SendHeadersL (fun o => noSet "headers_sent" (sendHeaders o)) := wr sendHeaders_iff me1 (slW [("origin_server", yes)] [("client_is_modern", [yes]), ("bytes", [o 9])]) (by decide +kernel)
/-- An old client gets headers too. -/
theorem sendHeaders_wrong2 : ¬SendHeadersL (fun o => heard "client_is_modern" yes (sendHeaders o)) := wr sendHeaders_iff me1 (slW [("origin_server", yes)] [("client_is_modern", [no]), ("bytes", [o 9])]) (by decide +kernel)
/-- Without an origin server nothing is sent. -/
theorem sendHeaders_wrong3 : ¬SendHeadersL (fun o => do if (← truthM (← readP o "origin_server")) = true then sendHeaders o else return .none) := wr sendHeaders_iff me1 (slW [("origin_server", no)] [("client_is_modern", [yes]), ("bytes", [o 9])]) (by decide +kernel)
/-- The headers are not cleaned up. -/
theorem sendHeaders_wrong4 : ¬SendHeadersL (fun o => skip "cleanup_headers" (sendHeaders o)) := wr sendHeaders_iff me1 (slW [("origin_server", yes)] [("client_is_modern", [yes]), ("bytes", [o 9])]) (by decide +kernel)
/-- The preamble is left out. -/
theorem sendHeaders_wrong5 : ¬SendHeadersL (fun o => skip "send_preamble" (sendHeaders o)) := wr sendHeaders_iff me1 (slW [("origin_server", yes)] [("client_is_modern", [yes]), ("bytes", [o 9])]) (by decide +kernel)
/-- The headers are not made bytes. -/
theorem sendHeaders_wrong6 : ¬SendHeadersL (fun o => giving "_write" (fun _ => [.obj 3]) (sendHeaders o)) := wr sendHeaders_iff me1 (slW [("origin_server", yes)] [("client_is_modern", [yes]), ("bytes", [o 9])]) (by decide +kernel)

def RunL (p : V × V → M V) : Prop := Obeys RunAt p
/-- Of the three errors of a lost connection one is handled. -/
theorem run_wrong1 : ¬RunL (fun a => do let r ← runM a; let _ ← meth a.1 "handle_error"; return r) := wr run_iff (me1, .obj 2) (slW [] [("finish_response", [broken])]) (by decide +kernel)
/-- An error is not handled. -/
theorem run_wrong2 : ¬RunL (fun a => skip "handle_error" (runM a)) := wr run_iff (me1, .obj 2) (slW [] [("setup_environ", [value])]) (by decide +kernel)
/-- close() is not called after two errors. -/
theorem run_wrong3 : ¬RunL (fun a => skip "close" (runM a)) := wr run_iff (me1, .obj 2) (slW [] [("setup_environ", [value]), ("handle_error", [ose])]) (by decide +kernel)
/-- The second error is held back. -/
theorem run_wrong4 : ¬RunL (fun a => passes "OSError" (runM a)) := wr run_iff (me1, .obj 2) (slW [] [("setup_environ", [value]), ("handle_error", [ose])]) (by decide +kernel)
/-- The answer of the application is dropped. -/
theorem run_wrong5 : ¬RunL (fun a => setAs "result" .none (runM a)) := wr run_iff (me1, .obj 2) (slW [] [("", [o 7])]) (by decide +kernel)
/-- The application gets the environ only. -/
theorem run_wrong6 : ¬RunL (fun a => altered (fun c => if c.fn = cs "()" ∧ c.args.head? = some (.obj 2) then { c with args := c.args.take 2 } else c) (runM a)) := wr run_iff (me1, .obj 2) (slW []) (by decide +kernel)
/-- A lost connection in handle_error() is held back too. -/
theorem run_wrong7 : ¬RunL (fun a => passes "BrokenPipeError" (runM a)) := wr run_iff (me1, .obj 2) (slW [] [("setup_environ", [value]), ("handle_error", [broken])]) (by decide +kernel)

/-- handle_error() is called behind the clause: sys.exc_info() gives nothing there. -/
theorem run_wrong8 : ¬RunL (fun a => altered (fun c => { c with kw := [] }) (runM a)) := wr run_iff (me1, .obj 2) (slW [] [("setup_environ", [value])]) (by decide +kernel)

def SetupL (p : V → M V) : Prop := Obeys SetupAt p
/-- os_environ itself and no copy -/
theorem setup_wrong1 : ¬SetupL (fun o => setAs "environ" (.obj 5) (setupM o)) := wr setup_iff me1 (slW [("wsgi_file_wrapper", .ok .none), ("origin_server", no), ("server_software", no), ("wsgi_multithread", yes), ("wsgi_multiprocess", no)] [("copy", [o 9])]) (by decide +kernel)
/-- The CGI variables are left out. -/
theorem setup_wrong2 : ¬SetupL (fun o => skip "add_cgi_vars" (setupM o)) := wr setup_iff me1 (slW [("wsgi_file_wrapper", .ok .none), ("origin_server", no), ("server_software", no), ("wsgi_multithread", yes), ("wsgi_multiprocess", no)] [("copy", [o 9])]) (by decide +kernel)
/-- wsgi.multithread has the value of the processes. -/
theorem setup_wrong3 : ¬SetupL (fun o => reArg "[]=" (fun l => if (l.drop 1).head? = some (st "wsgi.multithread") then l.set 2 (.bool false) else l) (setupM o)) := wr setup_iff me1 (slW [("wsgi_file_wrapper", .ok .none), ("origin_server", no), ("server_software", no), ("wsgi_multithread", yes), ("wsgi_multiprocess", no)] [("copy", [o 9])]) (by decide +kernel)
/-- wsgi.file_wrapper is None and not left out. -/
theorem setup_wrong4 : ¬SetupL (fun o => do let _ ← setupM o; let _ ← setAt (.obj 9) "wsgi.file_wrapper" .none; return .none) := wr setup_iff me1 (slW [("wsgi_file_wrapper", .ok .none), ("origin_server", no), ("server_software", no), ("wsgi_multithread", yes), ("wsgi_multiprocess", no)] [("copy", [o 9])]) (by decide +kernel)
/-- SERVER_SOFTWARE is replaced. -/
theorem setup_wrong5 : ¬SetupL (fun o => skip "setdefault" (setupM o)) := wr setup_iff me1 (slW [("wsgi_file_wrapper", o 4), ("origin_server", yes), ("server_software", txt "S"), ("wsgi_multithread", yes), ("wsgi_multiprocess", no)] [("copy", [o 9])]) (by decide +kernel)
/-- SERVER_SOFTWARE is set for a gateway too. -/
theorem setup_wrong6 : ¬SetupL (fun o => altered id (do let _ ← setupM o; let _ ← meth (.obj 9) "setdefault" [st "SERVER_SOFTWARE", st "S"]; return .none)) := wr setup_iff me1 (slW [("wsgi_file_wrapper", o 4), ("origin_server", no), ("server_software", txt "S"), ("wsgi_multithread", yes), ("wsgi_multiprocess", no)] [("copy", [o 9])]) (by decide +kernel)
/-- Another key for the errors -/
theorem setup_wrong7 : ¬SetupL (fun o => reArg "[]=" (fun l => if (l.drop 1).head? = some (st "wsgi.errors") then l.set 1 (st "wsgi.error") else l) (setupM o)) := wr setup_iff me1 (slW [("wsgi_file_wrapper", .ok .none), ("origin_server", no), ("server_software", no), ("wsgi_multithread", yes), ("wsgi_multiprocess", no)] [("copy", [o 9])]) (by decide +kernel)

def WriteL (p : V × V → M V) : Prop := Obeys WriteAt p
/-- A bytearray passes. -/
theorem write_wrong1 : ¬WriteL (fun a => writeM (a.1, bytesV (cs "ab"))) := wr write_iff (me1, rawV "bytearray" (cs "ab")) (slW [("status", yes), ("headers_sent", yes), ("bytes_sent", int 5)]) (by decide +kernel)
/-- A missing status is not seen. -/
theorem write_wrong2 : ¬WriteL (fun a => passes "AssertionError" (writeM a)) := wr write_iff (me1, bytesV (cs "ab")) (slW [("status", no), ("headers_sent", no), ("bytes_sent", int 5)]) (by decide +kernel)
/-- The bytes are not added up. -/
theorem write_wrong3 : ¬WriteL (fun a => setAs "bytes_sent" (.int 2) (writeM a)) := wr write_iff (me1, bytesV (cs "ab")) (slW [("status", yes), ("headers_sent", yes), ("bytes_sent", int 5)]) (by decide +kernel)
/-- The headers are not sent. -/
theorem write_wrong4 : ¬WriteL (fun a => skip "send_headers" (writeM a)) := wr write_iff (me1, bytesV (cs "ab")) (slW [("status", yes), ("headers_sent", no), ("bytes_sent", int 5)]) (by decide +kernel)
/-- Nothing is flushed. -/
theorem write_wrong5 : ¬WriteL (fun a => skip "_flush" (writeM a)) := wr write_iff (me1, bytesV (cs "ab")) (slW [("status", yes), ("headers_sent", yes), ("bytes_sent", int 5)]) (by decide +kernel)
/-- The number of bytes is not known when the headers are sent. -/
theorem write_wrong6 : ¬WriteL (fun a => noSet "bytes_sent" (writeM a)) := wr write_iff (me1, bytesV (cs "ab")) (slW [("status", yes), ("headers_sent", no), ("bytes_sent", int 5)]) (by decide +kernel)
/-- The data are not written the first time. -/
theorem write_wrong7 : ¬WriteL (fun a => skip "_write" (writeM a)) := wr write_iff (me1, bytesV (cs "ab")) (slW [("status", yes), ("headers_sent", no), ("bytes_sent", int 5)]) (by decide +kernel)
/-- One text for each bytes_sent that is no number -/
theorem write_wrong8 : ¬WriteL (fun a => retold (fun _ => cs "unsupported operand type(s) for +=: 'bytes' and 'int'") (writeM a)) := wr write_iff (me1, bytesV (cs "ab")) (slW [("status", yes), ("headers_sent", yes), ("bytes_sent", .ok (bytesV (cs "a")))]) (by decide +kernel)
/-- A list has the text of `+`. -/
theorem write_wrong9 : ¬WriteL (fun a => retold (fun _ => cs "can only concatenate list (not \"int\") to list") (writeM a)) := wr write_iff (me1, bytesV (cs "ab")) (slW [("status", yes), ("headers_sent", yes), ("bytes_sent", .ok (listV [.int 1]))]) (by decide +kernel)
/-- An object is asked for its `+`. -/
theorem write_wrong10 : ¬WriteL (fun a => altered (renamed "+=" fun c => { c with fn := cs "+" }) (writeM a)) := wr write_iff (me1, bytesV (cs "ab")) (slW [("status", yes), ("headers_sent", yes), ("bytes_sent", o 9)]) (by decide +kernel)

def CloseL (p : V → M V) : Prop := Obeys CloseAt p
/-- The result is not closed. -/
theorem close_wrong1 : ¬CloseL (fun o => skip "close" (closeM o)) := wr close_iff me1 (slW [("result", o 5)]) (by decide +kernel)
/-- When close() raises, nothing is reset. -/
theorem close_wrong2 : ¬CloseL (fun o => do let _ ← meth (← readP o "result") "close"; closeM o) := wr close_iff me1 (slW [("result", o 5)] [("close", [value])]) (by decide +kernel)
/-- The error of close() is held back. -/
theorem close_wrong3 : ¬CloseL (fun o => passes "ValueError" (closeM o)) := wr close_iff me1 (slW [("result", o 5)] [("close", [value])]) (by decide +kernel)
/-- headers_sent stays. -/
theorem close_wrong4 : ¬CloseL (fun o => noSet "headers_sent" (closeM o)) := wr close_iff me1 (slW [("result", o 5)]) (by decide +kernel)
/-- bytes_sent becomes None. -/
theorem close_wrong5 : ¬CloseL (fun o => setAs "bytes_sent" .none (closeM o)) := wr close_iff me1 (slW [("result", o 5)]) (by decide +kernel)
/-- A list must have a close(). -/
theorem close_wrong6 : ¬CloseL (fun o => do let _ ← shutM (← readP o "result"); closeM o) := wr close_iff me1 (slW [("result", .ok (listV []))]) (by decide +kernel)

def LogL (p : V × V → M V) : Prop := Obeys LogAt p
/-- The limit is dropped. -/
theorem log_wrong1 : ¬LogL (fun a => reArg "print_exception" (fun l => l.set 3 .none) (logM a)) := wr log_iff (me1, V.list [.obj 2, .obj 3, .obj 4]) (slW [("traceback_limit", int 3)] [("get_stderr", [o 8])]) (by decide +kernel)
/-- sys.stderr is taken. -/
theorem log_wrong2 : ¬LogL (fun a => reArg "print_exception" (fun l => l.set 4 .none) (logM a)) := wr log_iff (me1, V.list [.obj 2, .obj 3, .obj 4]) (slW [] [("get_stderr", [o 8])]) (by decide +kernel)
/-- Nothing is flushed. -/
theorem log_wrong3 : ¬LogL (fun a => skip "flush" (logM a)) := wr log_iff (me1, V.list [.obj 2, .obj 3, .obj 4]) (slW [] [("get_stderr", [o 8])]) (by decide +kernel)
/-- An error of the log is held back. -/
theorem log_wrong4 : ¬LogL (fun a => passes "ValueError" (logM a)) := wr log_iff (me1, V.list [.obj 2, .obj 3, .obj 4]) (slW [] [("get_stderr", [o 8]), ("print_exception", [value])]) (by decide +kernel)
/-- A tuple with two members passes. -/
theorem log_wrong5 : ¬LogL (fun a => passes "IndexError" (logM a)) := wr log_iff (me1, V.list [.obj 2, .obj 3]) (slW [] [("get_stderr", [o 8])]) (by decide +kernel)

def HandleL (p : V → M V) : Prop := Obeys HandleAt p
/-- Nothing is logged. -/
theorem handle_wrong1 : ¬HandleL (fun o => skip "log_exception" (handleM o)) := wr handle_iff me1 (slW [("headers_sent", yes)]) (by decide +kernel)
/-- The error page follows also behind sent headers. -/
theorem handle_wrong2 : ¬HandleL (fun o => do let _ ← handleM o; let _ ← meth o "finish_response"; return .none) := wr handle_iff me1 (slW [("headers_sent", yes)]) (by decide +kernel)
/-- The page is not sent. -/
theorem handle_wrong3 : ¬HandleL (fun o => skip "finish_response" (handleM o)) := wr handle_iff me1 (slW [("headers_sent", no)]) (by decide +kernel)
/-- The result is not kept. -/
theorem handle_wrong4 : ¬HandleL (fun o => noSet "result" (handleM o)) := wr handle_iff me1 (slW [("headers_sent", no)]) (by decide +kernel)
/-- error_output() gets no start_response. -/
theorem handle_wrong5 : ¬HandleL (fun o => giving "error_output" (fun l => l.take 1) (handleM o)) := wr handle_iff me1 (slW [("headers_sent", no)]) (by decide +kernel)

def ErrorOutL (p : V × V × V → M V) : Prop := Obeys ErrorOutAt p
/-- The list of the class is handed out. -/
theorem errorOut_wrong1 : ¬ErrorOutL (fun a => altered (fun c => if c.args.head? = some (.obj 3) then { c with args := c.args.set 2 (listV [.int 1]) } else c) (errorOut a)) := wr errorOut_iff (me1, .obj 2, .obj 3) (slW [("error_headers", .ok (listV [.int 1])), ("error_status", txt "500 E"), ("error_body", .ok (bytesV (cs "b")))] [("sys.exc_info", [o 8])]) (by decide +kernel)
/-- exc_info is dropped. -/
theorem errorOut_wrong2 : ¬ErrorOutL (fun a => altered (fun c => if c.args.head? = some (.obj 3) then { c with args := c.args.take 3 } else c) (errorOut a)) := wr errorOut_iff (me1, .obj 2, .obj 3) (slW [("error_headers", .ok (listV [.int 1])), ("error_status", txt "500 E"), ("error_body", .ok (bytesV (cs "b")))] [("sys.exc_info", [o 8])]) (by decide +kernel)
/-- The body itself and no list -/
theorem errorOut_wrong3 : ¬ErrorOutL (fun a => onAnswer (fun _ => bytesV (cs "b")) (errorOut a)) := wr errorOut_iff (me1, .obj 2, .obj 3) (slW [("error_headers", .ok (listV [.int 1])), ("error_status", txt "500 E"), ("error_body", .ok (bytesV (cs "b")))] [("sys.exc_info", [o 8])]) (by decide +kernel)
/-- None for the headers passes. -/
theorem errorOut_wrong4 : ¬ErrorOutL (fun a => passes "TypeError" (errorOut a)) := wr errorOut_iff (me1, .obj 2, .obj 3) (slW [("error_headers", .ok .none), ("error_status", txt "500 E"), ("error_body", .ok (bytesV (cs "b")))] [("sys.exc_info", [o 8])]) (by decide +kernel)
/-- `dict(self.error_headers)` or list() for a dict, and a float that is handed on as it is -/
theorem errorOut_wrong5 : ¬ErrorOutL (fun a => passes "KeyError" (errorOut a)) := wr errorOut_iff (me1, .obj 2, .obj 3) (slW [("error_headers", .ok (.dict (V.list [V.list [st "a", st "b"]]))), ("error_status", txt "500 E"), ("error_body", .ok (bytesV (cs "b")))] [("sys.exc_info", [o 8])]) (by decide +kernel)
theorem errorOut_wrong6 : ¬ErrorOutL (fun a => tryX (errorOut a) ["TypeError"] fun _ => newM 0 (V.list [bytesV (cs "b")])) := wr errorOut_iff (me1, .obj 2, .obj 3) (slW [("error_headers", .ok (fltV (.ofInt 1))), ("error_status", txt "500 E"), ("error_body", .ok (bytesV (cs "b")))] [("sys.exc_info", [o 8])]) (by decide +kernel)
/-- `bytes(self.error_headers)` for a bytearray -/
theorem errorOut_wrong7 : ¬ErrorOutL (fun a => altered (fun c => if c.args.head? = some (.obj 3) then { c with args := c.args.set 2 (bytesV (cs "h")) } else c) (errorOut a)) := wr errorOut_iff (me1, .obj 2, .obj 3) (slW [("error_headers", .ok (rawV "bytearray" (cs "h"))), ("error_status", txt "500 E"), ("error_body", .ok (bytesV (cs "b")))] [("sys.exc_info", [o 8])]) (by decide +kernel)
/-- sys.exc_info() is called first, so it is called although the headers cannot be cut. -/
theorem errorOut_wrong8 : ¬ErrorOutL (fun a => do let _ ← readP a.1 "error_status"; let _ ← call "sys.exc_info"; errorOut a) := wr errorOut_iff (me1, .obj 2, .obj 3) (slW [("error_headers", .ok (fltV (.ofInt 1))), ("error_status", txt "500 E"), ("error_body", .ok (bytesV (cs "b")))] [("sys.exc_info", [o 8])]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
