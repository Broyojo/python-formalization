import PyLean.TextLibs.Wh.WrongUtil
import PyLean.TextLibs.Wh.Simple

/-! Lib/wsgiref/simple_server.py: the laws of Wh/Simple.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The call c of the outside is not made. -/
def lacking (f : Call → Bool) (m : M V) : M V := fun w s => match m w s with | (r, s') => (r, { s' with log := s'.log.filter fun c => !f c })
def setsKey (k : String) (c : Call) : Bool := decide (c.fn = cs "[]=") && decide ((c.args.drop 1).take 1 = [st k])
/-- The item k gets v. -/
def itemAs (k : String) (v : V) (m : M V) : M V := altered (fun c => if setsKey k c = true then { c with args := c.args.take 2 ++ [v] } else c) m

/-! ### ServerHandler and WSGIServer -/
def ShutLogL (p : V → M V) : Prop := Obeys ShutLogAt p
def slogW (a : A) (l : A := ok) : World := slW [("status", a), ("bytes_sent", int 5)] [("log_request", [l])]
/-- The whole status is written. -/
theorem shutLog_wrong1 : ¬ShutLogL (fun o => finalM (do let f ← readP (← readP o "request_handler") "log_request"; let c ← readP o "status"; let _ ← callV f [c, ← readP o "bytes_sent"]; return .none) (call "SimpleHandler.close" [o])) := wr shutLog_iff me1 (slogW (txt "200 OK")) (by decide +kernel)
/-- An error of log_request leaves the handler open. -/
theorem shutLog_wrong2 : ¬ShutLogL (fun o => do let f ← readP (← readP o "request_handler") "log_request"; let c ← Hs.headAt 32 (← readP o "status"); let _ ← callV f [c, ← readP o "bytes_sent"]; let _ ← call "SimpleHandler.close" [o]; return .none) := wr shutLog_iff me1 (slogW (txt "200 OK") ose) (by decide +kernel)
/-- The error of a status that is None is lost. -/
theorem shutLog_wrong3 : ¬ShutLogL (fun o => passes "AttributeError" (shutLog o)) := wr shutLog_iff me1 (slogW ok) (by decide +kernel)
/-- bytes_sent is dropped. -/
theorem shutLog_wrong4 : ¬ShutLogL (fun o => giving "log_request" (·.take 1) (shutLog o)) := wr shutLog_iff me1 (slogW (txt "200 OK")) (by decide +kernel)
def BindL (p : V → M V) : Prop := Obeys BindAt p
/-- The environment is set up before the socket is bound, so without a server_name. -/
theorem bind_wrong1 : ¬BindL (fun o => do let _ ← meth o "setup_environ"; let _ ← call "HTTPServer.server_bind" [o]; return .none) := wr bind_iff me1 (slW []) (by decide +kernel)
theorem bind_wrong2 : ¬BindL (fun o => do let _ ← call "HTTPServer.server_bind" [o]; return .none) := wr bind_iff me1 (slW []) (by decide +kernel)
/-- An address that is in use is no error. -/
theorem bind_wrong3 : ¬BindL (fun o => passes "OSError" (bindM o)) := wr bind_iff me1 (slW [] [("HTTPServer.server_bind", [ose])]) (by decide +kernel)
def BaseEnvL (p : V → M V) : Prop := Obeys BaseEnvAt p
def beW (p : A) : World := slW [("server_name", txt "h"), ("server_port", p)]
/-- The port stays a number. -/
theorem baseEnv_wrong1 : ¬BaseEnvL (fun o => itemAs "SERVER_PORT" (.int 80) (baseEnv o)) := wr baseEnv_iff me1 (beW (int 80)) (by decide +kernel)
/-- CGI/1.0 -/
theorem baseEnv_wrong2 : ¬BaseEnvL (fun o => itemAs "GATEWAY_INTERFACE" (st "CGI/1.0") (baseEnv o)) := wr baseEnv_iff me1 (beW (int 80)) (by decide +kernel)
/-- There is no SCRIPT_NAME. -/
theorem baseEnv_wrong3 : ¬BaseEnvL (fun o => lacking (setsKey "SCRIPT_NAME") (baseEnv o)) := wr baseEnv_iff me1 (beW (int 80)) (by decide +kernel)
/-- The dict goes into self.base_environ at the end only, so not when server_name fails. -/
theorem baseEnv_wrong4 : ¬BaseEnvL (fun o => noSet "base_environ" (baseEnv o)) := wr baseEnv_iff me1 (slW [("server_name", ose)]) (by decide +kernel)
def GetAppL (p : V → M V) : Prop := Obeys GetAppAt p
/-- The application is called. -/
theorem getApp_wrong1 : ¬GetAppL (fun o => meth o "application") := wr getApp_iff me1 (slW [("application", o 5)]) (by decide +kernel)
theorem getApp_wrong2 : ¬GetAppL (fun o => readP o "app") := wr getApp_iff me1 (slW [("application", o 5)]) (by decide +kernel)
/-- An application that is not set is an error. -/
theorem getApp_wrong3 : ¬GetAppL (fun o => do let v ← readP o "application"; if v = .none then raise (valueX (cs "no application")) else return v) := wr getApp_iff me1 (slW [("application", ok)]) (by decide +kernel)
def SetAppL (p : V × V → M V) : Prop := Obeys SetAppAt p
/-- The application is dropped. -/
theorem setApp_wrong1 : ¬SetAppL (fun a => setApp (a.1, .none)) := wr setApp_iff (me1, .obj 5) (slW []) (by decide +kernel)
/-- self is given, for a chain of calls. -/
theorem setApp_wrong2 : ¬SetAppL (fun a => onAnswer (fun _ => a.1) (setApp a)) := wr setApp_iff (me1, .obj 5) (slW []) (by decide +kernel)
/-- The first application stays. -/
theorem setApp_wrong3 : ¬SetAppL (fun a => do if (← readP a.1 "application") = .none then setApp a else return .none) := wr setApp_iff (me1, .obj 5) (slW [("application", o 6)]) (by decide +kernel)

/-! ### WSGIRequestHandler -/
def GetEnvironL (p : V → M V) : Prop := Obeys GetEnvironAt p
/-- A request for path with the headers l: gets are the answers of headers.get(), held those of `in`. -/
def rqEnv (path : String) (l : List (String × String)) (gets held : List A) (old : A := txt "1") : World :=
  slW [("path", txt path), ("client_address", tuple [st "1.2.3.4", .int 5])] [("copy", [o 7]), ("urllib.parse.unquote", [txt "/u"]), ("get", gets), ("get_content_type", [txt "text/plain"]), ("items", [.ok (listV (l.map fun x => V.list [st x.1, st x.2]))]), ("in", held), ("[]", [old])]
/-- The base environment itself is changed. -/
theorem getEnviron_wrong1 : ¬GetEnvironL (fun o => skip "copy" (getEnviron o)) := wr getEnviron_iff me1 (rqEnv "/a" [] [ok, ok] []) (by decide +kernel)
/-- The last '?' is the end of the path. -/
theorem getEnviron_wrong2 : ¬GetEnvironL (fun o => itemAs "QUERY_STRING" (st "c") (getEnviron o)) := wr getEnviron_iff me1 (rqEnv "/a?b?c" [] [ok, ok] []) (by decide +kernel)
/-- The path is read as UTF-8. -/
theorem getEnviron_wrong3 : ¬GetEnvironL (fun o => reArg "urllib.parse.unquote" (·.take 1) (getEnviron o)) := wr getEnviron_iff me1 (rqEnv "/a" [] [ok, ok] []) (by decide +kernel)
/-- A repeated header takes the place of the first one. -/
theorem getEnviron_wrong4 : ¬GetEnvironL (fun o => itemAs "HTTP_X_A" (st "2") (getEnviron o)) := wr getEnviron_iff me1 (rqEnv "/a" [("X-A", " 2 ")] [ok, ok] [no, yes]) (by decide +kernel)
/-- '; ' stands between two values. -/
theorem getEnviron_wrong5 : ¬GetEnvironL (fun o => itemAs "HTTP_X_A" (st "1; 2") (getEnviron o)) := wr getEnviron_iff me1 (rqEnv "/a" [("X-A", " 2 ")] [ok, ok] [no, yes]) (by decide +kernel)
/-- Blanks around a value stay. -/
theorem getEnviron_wrong6 : ¬GetEnvironL (fun o => itemAs "HTTP_X_A" (st " 2 ") (getEnviron o)) := wr getEnviron_iff me1 (rqEnv "/a" [("X-A", " 2 ")] [ok, ok] [no, no]) (by decide +kernel)
/-- The '-' stay in the name. -/
theorem getEnviron_wrong7 : ¬GetEnvironL (fun o => altered (fun c => if setsKey "HTTP_X_A" c = true then { c with args := [.obj 7, st "HTTP_X-A", st "2"] } else c) (getEnviron o)) := wr getEnviron_iff me1 (rqEnv "/a" [("X-A", " 2 ")] [ok, ok] [no, no]) (by decide +kernel)
/-- A CONTENT_LENGTH is set always. -/
theorem getEnviron_wrong8 : ¬GetEnvironL (fun o => do let e ← getEnviron o; let _ ← setAt e "CONTENT_LENGTH" (st "0"); return e) := wr getEnviron_iff me1 (rqEnv "/a" [] [ok, ok] []) (by decide +kernel)
/-- An empty Content-Type is a missing one. -/
theorem getEnviron_wrong9 : ¬GetEnvironL (fun o => itemAs "CONTENT_TYPE" (st "text/plain") (getEnviron o)) := wr getEnviron_iff me1 (rqEnv "/a" [] [txt "", ok] [] (txt "")) (by decide +kernel)
/-- A client without an address is no error. -/
theorem getEnviron_wrong10 : ¬GetEnvironL (fun o => passes "IndexError" (getEnviron o)) := wr getEnviron_iff me1 (slW [("path", txt "/a"), ("client_address", tuple [])] [("copy", [o 7])]) (by decide +kernel)
def SysStderrL (p : V → M V) : Prop := Obeys SysStderrAt p
/-- The original stderr -/
theorem sysStderr_wrong1 : ¬SysStderrL (fun _ => readP (cls "sys") "__stderr__") := wr sysStderr_iff me1 (slW [("stderr", o 5)]) (by decide +kernel)
theorem sysStderr_wrong2 : ¬SysStderrL (fun _ => readP (cls "sys") "stdout") := wr sysStderr_iff me1 (slW [("stderr", o 5)]) (by decide +kernel)
/-- That of the request -/
theorem sysStderr_wrong3 : ¬SysStderrL (fun o => readP o "stderr") := wr sysStderr_iff me1 (slW [("stderr", o 5)]) (by decide +kernel)
def HandleOneL (p : V → M V) : Prop := Obeys HandleOneAt p
def hoW (n : Int) (b : A) : World := slW [("raw_requestline", o 4)] [("readline", [o 4]), ("len", [int n]), ("parse_request", [b]), ("ServerHandler", [o 8])]
/-- A line of 65536 bytes is too long. -/
theorem handleOne_wrong1 : ¬HandleOneL (fun o => do let _ ← setV o "raw_requestline" (← meth (← readP o "rfile") "readline" [.int 65537]); if 65535 < (← lenB (← readP o "raw_requestline")) then do let _ ← meth o "send_error" [.int 414]; return .none else return .none) := wr handleOne_iff me1 (hoW 65536 no) (by decide +kernel)
/-- 400 instead of 414 -/
theorem handleOne_wrong2 : ¬HandleOneL (fun o => giving "send_error" (fun _ => [.int 400]) (handleOne o)) := wr handleOne_iff me1 (hoW 65537 no) (by decide +kernel)
/-- After an error of parse_request the handler runs. -/
theorem handleOne_wrong3 : ¬HandleOneL (fun o => faked (fun c => decide (target c = cs "parse_request")) yes (handleOne o)) := wr handleOne_iff me1 (hoW 5 no) (by decide +kernel)
/-- multithread is left out, so it is true. -/
theorem handleOne_wrong4 : ¬HandleOneL (fun o => altered (renamed "ServerHandler" fun c => { c with kw := [] }) (handleOne o)) := wr handleOne_iff me1 (hoW 5 yes) (by decide +kernel)
/-- The handler does not know the request. -/
theorem handleOne_wrong5 : ¬HandleOneL (fun o => noSet "request_handler" (handleOne o)) := wr handleOne_iff me1 (hoW 5 yes) (by decide +kernel)
/-- The old command stays with a line that is too long. -/
theorem handleOne_wrong6 : ¬HandleOneL (fun o => noSet "command" (handleOne o)) := wr handleOne_iff me1 (hoW 65537 yes) (by decide +kernel)

/-! ### The functions of the module -/
def DemoAppL (p : V × V → M V) : Prop := Obeys DemoAppAt p
def daW (l : List (V × V)) (f : A := ok) : World := slW [] [("StringIO", [o 6]), ("items", [o 7]), ("sorted", [.ok (listV (l.map fun x => V.list [x.1, x.2]))]), ("getvalue", [o 8]), ("encode", [raw "b"]), ("()", [f]), ("start_response", [f])]
/-- The items are not sorted. -/
theorem demoApp_wrong1 : ¬DemoAppL (fun a => without "sorted" (demoApp a)) := wr demoApp_iff (me1, .obj 5) (daW []) (by decide +kernel)
/-- The values are written without repr(). -/
theorem demoApp_wrong2 : ¬DemoAppL (fun a => reArg "print" (fun l => if l.length = 3 then l.take 2 ++ [st "b"] else l) (demoApp a)) := wr demoApp_iff (me1, .obj 5) (daW [(st "a", st "b")]) (by decide +kernel)
/-- The bytes are given and no list of them. -/
theorem demoApp_wrong3 : ¬DemoAppL (fun a => onAnswer (fun _ => bytesV (cs "b")) (demoApp a)) := wr demoApp_iff (me1, .obj 5) (daW []) (by decide +kernel)
/-- No charset -/
theorem demoApp_wrong4 : ¬DemoAppL (fun a => altered (fun c => if c.args.take 2 = [.obj 5, st "200 OK"] then { c with args := [.obj 5, st "200 OK", newV ab 0 (V.list [V.list [st "Content-Type", st "text/plain"]])] } else c) (demoApp a)) := wr demoApp_iff (me1, .obj 5) (daW []) (by decide +kernel)
/-- An environ without items() is an empty one. -/
theorem demoApp_wrong5 : ¬DemoAppL (fun a => passes "AttributeError" (demoApp a)) := wr demoApp_iff (.none, .obj 5) (daW []) (by decide +kernel)
def gvW (t : T) : World := slW [] [("StringIO", [o 6]), ("items", [o 7]), ("sorted", [.ok (listV [])]), ("getvalue", [.ok (.str t)])]
/-- The text is given as it is, not as bytes. -/
theorem demoApp_wrong6 : ¬DemoAppL (fun a => do let _ ← demoApp a; newM 0 (V.list [st "Hello world!\n\n"])) := wr demoApp_iff (me1, .obj 5) (gvW (cs "Hello world!\n\n")) (by decide +kernel)
/-- The codec is latin-1. -/
theorem demoApp_wrong7 : ¬DemoAppL (fun a => do let r ← demoApp a; return refill r (V.list [bytesV [233]])) := wr demoApp_iff (me1, .obj 5) (gvW [233]) (by decide +kernel)
/-- A surrogate, which utf-8 has not, is replaced or passed over. -/
theorem demoApp_wrong8 : ¬DemoAppL (fun a => tryX (demoApp a) ["UnicodeEncodeError"] fun _ => newM 0 (V.list [bytesV (cs "?")])) := wr demoApp_iff (me1, .obj 5) (gvW [0xd800]) (by decide +kernel)
def MakeServerL (p : MakeArgs → M V) : Prop := Obeys MakeServerAt p
def mkA : MakeArgs := { host := st "", port := .int 80, app := .obj 5 }
def mkW : World := slW [] [("", [o 9])]
/-- HTTPServer as the default -/
theorem makeServer_wrong1 : ¬MakeServerL (fun a => makeServer { a with server := some (dflt a.server (cls "HTTPServer")) }) := wr makeServer_iff mkA mkW (by decide +kernel)
/-- The handler class is dropped. -/
theorem makeServer_wrong2 : ¬MakeServerL (fun a => makeServer { a with handler := none }) := wr makeServer_iff { mkA with handler := some (.obj 6) } mkW (by decide +kernel)
/-- The application is not set. -/
theorem makeServer_wrong3 : ¬MakeServerL (fun a => skip "set_app" (makeServer a)) := wr makeServer_iff mkA mkW (by decide +kernel)
/-- What set_app() gives is the answer. -/
theorem makeServer_wrong4 : ¬MakeServerL (fun a => give0 (makeServer a)) := wr makeServer_iff mkA (slW [] [("", [o 9]), ("set_app", [ok])]) (by decide +kernel)
def ModuleGetL (p : V → M V) : Prop := Obeys ModuleGetAt p
/-- No warning is given. -/
theorem moduleGet_wrong1 : ¬ModuleGetL (fun n => without "_deprecated" (moduleGet n)) := wr moduleGet_iff (st "__version__") (slW []) (by decide +kernel)
/-- '0.1' -/
theorem moduleGet_wrong2 : ¬ModuleGetL (fun n => onAnswer (fun _ => st "0.1") (moduleGet n)) := wr moduleGet_iff (st "__version__") (slW []) (by decide +kernel)
/-- It goes in 3.19. -/
theorem moduleGet_wrong3 : ¬ModuleGetL (fun n => altered (renamed "_deprecated" fun c => { c with kw := [(cs "remove", V.list [.int 3, .int 19])] }) (moduleGet n)) := wr moduleGet_iff (st "__version__") (slW []) (by decide +kernel)
/-- None for a name that is not there -/
theorem moduleGet_wrong4 : ¬ModuleGetL (fun n => passes "AttributeError" (moduleGet n)) := wr moduleGet_iff (st "x") (slW []) (by decide +kernel)
/-- The name is written without quotes. -/
theorem moduleGet_wrong5 : ¬ModuleGetL (fun n => retold (fun _ => cs "module 'wsgiref.simple_server' has no attribute x") (moduleGet n)) := wr moduleGet_iff (st "x") (slW []) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
