import PyLean.TextLibs.Cn.Xml
import PyLean.TextLibs.Cn.PipeConn
import PyLean.TextLibs.Cn.Wrong

/-! Lib/multiprocessing/connection.py: wrong functions that the laws of Cn/Sock.lean and Cn/Xml.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The globals: the family that is taken without another one, and xmlrpc.client -/
def gN (fam : String := "AF_UNIX") : S := have_ [("connection.default_family", st fam), ("connection.xmlrpclib", .obj 20)]
abbrev GN : List String := ["connection.default_family", "connection.xmlrpclib"]
macro "refutedIn" i:term:max a:term:max w:term:max : term => `(no_lawG $i GN 40 $a $w (gN) (by decide +kernel))
/-- `with` swallows no exception. -/
def exits : String × List A := ("with end", [no])

/-! ### Listener -/
def inet : V := V.list [st "h", .int 1]
def liA (a f b k : Option V := none) : ListenArgs := ⟨me1, a, f, b, k⟩
def liW (fam : A := txt "AF_INET") (pipe : List A := [o 7]) (we : A := int 231) : World := slW [("ERROR_PIPE_BUSY", int 231), ("ERROR_ACCESS_DENIED", int 5)] [("address_type", [fam]), ("arbitrary_address", [txt "x1", txt "x2", txt "x3"]), ("SocketListener", [o 6]), ("PipeListener", pipe), ("exc.winerror", [we])]
theorem listenInit_wrong1 : ¬Law ListenInitAt (fun a => listenInit { a with backlog := none }) := refutedIn listenInit_iff (liA (some inet) none (some (.int 5))) liW
/-- The default of backlog is 5. -/
theorem listenInit_wrong2 : ¬Law ListenInitAt (fun a => listenInit { a with backlog := some (dflt a.backlog (.int 5)) }) := refutedIn listenInit_iff (liA (some inet)) liW
/-- The family is not looked for in the address. -/
theorem listenInit_wrong3 : ¬Law ListenInitAt (fun a => hear "address_type" ok (listenInit a)) := refutedIn listenInit_iff (liA (some inet)) liW
/-- A str as the key is taken. -/
theorem listenInit_wrong4 : ¬Law ListenInitAt (fun a => do
    if (dflt a.authkey .none) = st "k" then do let _ ← listenInit { a with authkey := none }; let _ ← sets a.self "_authkey" (st "k"); return .none else listenInit a) := refutedIn listenInit_iff (liA (some inet) none none (some (st "k"))) liW
theorem listenInit_wrong5 : ¬Law ListenInitAt (fun a => ns "_authkey" (listenInit a)) := refutedIn listenInit_iff (liA (some inet) none none (some (bytesV (cs "k")))) liW
/-- The error of a name that is taken goes on. -/
theorem listenInit_wrong6 : ¬Law ListenInitAt (fun a => hear "exc.winerror" (int 2) (listenInit a)) := refutedIn listenInit_iff (liA none (some (st "AF_PIPE"))) (liW ok [ose, o 7])
/-- Each error of PipeListener is tried again. -/
theorem listenInit_wrong7 : ¬Law ListenInitAt (fun a => hear "exc.winerror" (int 5) (listenInit a)) := refutedIn listenInit_iff (liA none (some (st "AF_PIPE"))) (liW ok [ose, o 7] (int 2))
theorem listenInit_wrong8 : ¬Law ListenInitAt (fun a => sk "_validate_family" (listenInit a)) := refutedIn listenInit_iff (liA (some inet)) liW
/-- The same free name is tried again. -/
theorem listenInit_wrong9 : ¬Law ListenInitAt (fun a => hear "arbitrary_address" (txt "x1") (listenInit a)) := refutedIn listenInit_iff (liA none (some (st "AF_PIPE"))) (liW ok [ose, o 7])
/-- One attempt -/
theorem listenInit_wrong10 : ¬Law ListenInitAt (fun a => do let _ ← fn "_validate_family" [st "AF_PIPE"]; let _ ← loop (pipeTurn a.self (st "AF_PIPE") (.int 1)) 100; keepKey a.self .none) := refutedIn listenInit_iff (liA none (some (st "AF_PIPE"))) (liW ok [ose, o 7])
def laW (l : A := o 5) (k : A := .ok (bytesV (cs "k"))) (d : A := ok) : World := slW [("_listener", l), ("_authkey", k), ("_address", txt "/a"), ("_last_accepted", txt "/b")] [("accept", [o 6]), ("deliver_challenge", [d]), ("close", [d]), ("ConnectionWrapper", [o 8]), ("import", [o 21])]
theorem listenAccept_wrong1 : ¬Law ListenAcceptAt (fun a => sk "answer_challenge" (listenAccept a)) := refutedBy listenAccept_iff me1 laW
/-- An empty key is no key. -/
theorem listenAccept_wrong2 : ¬Law ListenAcceptAt (fun a => do let c ← me (← rd a "_listener") "accept"; if (← is (← rd a "_authkey")) = true then listenAccept a else return c) := refutedBy listenAccept_iff me1 (laW (k := .ok (bytesV [])))
theorem listenAccept_wrong3 : ¬Law ListenAcceptAt (fun a => passL "AuthenticationError" (listenAccept a)) := refutedBy listenAccept_iff me1 (laW (d := err "AuthenticationError" ["ProcessError"]))
theorem listenAccept_wrong4 : ¬Law ListenAcceptAt (fun a => passL "OSError" (listenAccept a)) := refutedBy listenAccept_iff me1 (laW ok)
/-- The other side is asked first, as in Client(). -/
theorem listenAccept_wrong5 : ¬Law ListenAcceptAt (fun a => do
    let _ ← rd a "_listener"; let c ← me (← rd a "_listener") "accept"; let _ ← rd a "_authkey"; let k ← rd a "_authkey"; let _ ← fn "answer_challenge" [c, k]; let k ← rd a "_authkey"; let _ ← fn "deliver_challenge" [c, k]; return c) := refutedBy listenAccept_iff me1 laW
theorem listenClose_wrong1 : ¬Law ListenCloseAt (fun a => ns "_listener" (listenClose a)) := refutedBy listenClose_iff me1 laW
/-- When close() raises, the listener stays. -/
theorem listenClose_wrong2 : ¬Law ListenCloseAt (fun a => do let l ← rd a "_listener"; if l = .none then return .none else do let _ ← me l "close"; let _ ← sets a "_listener" .none; return .none) := refutedBy listenClose_iff me1 (laW (d := ose))
theorem listenClose_wrong3 : ¬Law ListenCloseAt (fun a => passL "OSError" (listenClose a)) := refutedBy listenClose_iff me1 (laW (d := ose))
theorem listenClose_wrong4 : ¬Law ListenCloseAt (fun a => sk "close" (listenClose a)) := refutedBy listenClose_iff me1 laW
theorem address_wrong1 : ¬Law (BelowPAt "_address") (belowP "_last_accepted") := refutedBy belowP_iff me1 laW
/-- The attribute of the listener itself -/
theorem address_wrong2 : ¬Law (BelowPAt "_address") (fun a => do let v ← rd a "_address"; return v) := refutedBy belowP_iff me1 laW
/-- None for a closed listener -/
theorem address_wrong3 : ¬Law (BelowPAt "_address") (fun a => passL "AttributeError" (belowP "_address" a)) := refutedBy belowP_iff me1 (laW ok)
theorem lastAccepted_wrong1 : ¬Law (BelowPAt "_last_accepted") (belowP "_address") := refutedBy belowP_iff me1 laW
theorem lastAccepted_wrong2 : ¬Law (BelowPAt "_last_accepted") (fun a => do let v ← rd a "_last_accepted"; return v) := refutedBy belowP_iff me1 laW
theorem lastAccepted_wrong3 : ¬Law (BelowPAt "_last_accepted") (fun a => passL "AttributeError" (belowP "_last_accepted" a)) := refutedBy belowP_iff me1 (laW ok)
theorem listenEnter_wrong1 : ¬Law ListenEnterAt (fun a => do let l ← rd a "_listener"; return l) := refutedBy listenEnter_iff me1 laW
theorem listenEnter_wrong2 : ¬Law ListenEnterAt (fun _ => return .none) := refutedBy listenEnter_iff me1 laW
theorem listenEnter_wrong3 : ¬Law ListenEnterAt (fun a => do let c ← listenAccept a; return c) := refutedBy listenEnter_iff me1 laW
def lxA : V × V × V × V := (me1, cls "OSError", .obj 2, .obj 3)
theorem listenExit_wrong1 : ¬Law ListenExitAt (fun a => sk "close" (listenExit a)) := refutedBy listenExit_iff lxA laW
/-- The exception of the block is swallowed. -/
theorem listenExit_wrong2 : ¬Law ListenExitAt (fun a => andV (.bool true) (listenExit a)) := refutedBy listenExit_iff lxA laW
theorem listenExit_wrong3 : ¬Law ListenExitAt (fun a => passL "OSError" (listenExit a)) := refutedBy listenExit_iff lxA (laW (d := ose))

/-! ### Client and Pipe -/
def clA (f k : Option V := none) : ClientArgs := ⟨inet, f, k⟩
def clW (fam : A := txt "AF_INET") (c : A := ok) : World := slW [] [("address_type", [fam]), ("SocketClient", [o 6]), ("PipeClient", [o 7]), ("answer_challenge", [c])]
theorem clientM_wrong1 : ¬Law ClientAt (fun a => clientM { a with family := none }) := refutedBy clientM_iff (clA (some (st "AF_PIPE"))) clW
theorem clientM_wrong2 : ¬Law ClientAt (fun a => clientM { a with authkey := none }) := refutedBy clientM_iff (clA none (some (bytesV (cs "k")))) clW
/-- The key is checked before the connection is made. -/
theorem clientM_wrong3 : ¬Law ClientAt (fun a => if a.authkey = some (st "k") then fail keyX else clientM a) := refutedBy clientM_iff (clA none (some (st "k"))) clW
theorem clientM_wrong4 : ¬Law ClientAt (fun a => sk "deliver_challenge" (clientM a)) := refutedBy clientM_iff (clA none (some (bytesV (cs "k")))) clW
theorem clientM_wrong5 : ¬Law ClientAt (fun a => sk "_validate_family" (clientM a)) := refutedBy clientM_iff clA clW
theorem clientM_wrong6 : ¬Law ClientAt (fun a => passL "AuthenticationError" (clientM a)) := refutedBy clientM_iff (clA none (some (bytesV (cs "k")))) (clW (c := err "AuthenticationError" ["ProcessError"]))
/-- An empty key is no key. -/
theorem clientM_wrong7 : ¬Law ClientAt (fun a => clientM { a with authkey := if a.authkey = some (bytesV []) then none else a.authkey }) := refutedBy clientM_iff (clA none (some (bytesV []))) clW
def pmW (p : A := tuple [.obj 3, .obj 4]) : World := slW [] [("socketpair", [p]), ("os.pipe", [p]), ("detach", [int 13, int 14]), ("Connection", [o 5, o 6])]
/-- The default is a pipe of one direction. -/
theorem pipeM_wrong1 : ¬Law PipeAt (fun a => pipeM (some (dflt a (.bool false)))) := refutedBy pipeM_iff none pmW
theorem pipeM_wrong2 : ¬Law PipeAt (fun a => nk "Connection" (pipeM a)) := refutedBy pipeM_iff (some (.bool false)) pmW
/-- The end that writes is the first one. -/
theorem pipeM_wrong3 : ¬Law PipeAt (fun a => hear "os.pipe" (tuple [.obj 4, .obj 3]) (pipeM a)) := refutedBy pipeM_iff (some (.bool false)) pmW
theorem pipeM_wrong4 : ¬Law PipeAt (fun a => sk "setblocking" (pipeM a)) := refutedBy pipeM_iff none pmW
/-- The socket keeps its descriptor. -/
theorem pipeM_wrong5 : ¬Law PipeAt (fun a => asA "detach" "fileno" (pipeM a)) := refutedBy pipeM_iff none pmW
theorem pipeM_wrong6 : ¬Law PipeAt (fun a => passL "OSError" (pipeM a)) := refutedBy pipeM_iff none (pmW ose)
def pwW (h : List A := [o 7]) (we : A := int 231) (e : Int := 0) : World := slW [("PIPE_ACCESS_DUPLEX", int 3), ("PIPE_ACCESS_INBOUND", int 1), ("GENERIC_READ", int 8), ("GENERIC_WRITE", int 4), ("FILE_FLAG_OVERLAPPED", int 64), ("FILE_FLAG_FIRST_PIPE_INSTANCE", int 16), ("PIPE_TYPE_MESSAGE", int 4),
    ("PIPE_READMODE_MESSAGE", int 2), ("PIPE_WAIT", int 0), ("NMPWAIT_WAIT_FOREVER", int 99), ("NULL", int 0), ("OPEN_EXISTING", int 3), ("ERROR_PIPE_BUSY", int 231), ("ERROR_ACCESS_DENIED", int 5)]
  [("arbitrary_address", [txt "p1", txt "p2"]), ("CreateNamedPipe", h), ("CreateFile", [o 9]), ("ConnectNamedPipe", [o 10]), ("GetOverlappedResult", [tuple [.int 0, .int e]]), ("exc.winerror", [we]), ("PipeConnection", [o 11, o 12])]
theorem pipeW_wrong1 : ¬Law PipeWAt (fun a => pipeW (some (dflt a (.bool false)))) := refutedBy pipeW_iff none pwW
theorem pipeW_wrong2 : ¬Law PipeWAt (fun a => nk "PipeConnection" (pipeW a)) := refutedBy pipeW_iff (some (.bool false)) pwW
/-- The first name must be free. -/
theorem pipeW_wrong3 : ¬Law PipeWAt (fun a => hear "exc.winerror" (int 2) (pipeW a)) := refutedBy pipeW_iff none (pwW [ose, o 7])
theorem pipeW_wrong4 : ¬Law PipeWAt (fun a => hear "exc.winerror" (int 231) (pipeW a)) := refutedBy pipeW_iff none (pwW [ose, o 7] (int 2))
/-- An error of the joining is not seen. -/
theorem pipeW_wrong5 : ¬Law PipeWAt (fun a => hear "GetOverlappedResult" (tuple [.int 0, .int 0]) (pipeW a)) := refutedBy pipeW_iff none (pwW (e := 5))
/-- Another name is opened than the one that was made. -/
theorem pipeW_wrong6 : ¬Law PipeWAt (fun a => argM "CreateFile" (fun l => st "p1" :: l.drop 1) (pipeW a)) := refutedBy pipeW_iff none (pwW [ose, o 7])
/-- The buffer for the output is there in both cases. -/
theorem pipeW_wrong7 : ¬Law PipeWAt (fun a => argM "CreateNamedPipe" (fun l => l.take 4 ++ (.int 65536 :: l.drop 5)) (pipeW a)) := refutedBy pipeW_iff (some (.bool false)) pwW
theorem pipeW_wrong8 : ¬Law PipeWAt (fun a => argM "CreateNamedPipe" (fun l => l.take 1 ++ (.int 67 :: l.drop 2)) (pipeW a)) := refutedBy pipeW_iff none pwW

/-! ### SocketListener and SocketClient -/
def siA (f : String := "AF_UNIX") (b : Option V := none) : SockArgs := ⟨me1, st "/s", st f, b⟩
def siW (b : A := ok) (abs : A := no) (nm : String := "posix") : World := slW [("name", txt nm), ("_socket", o 5), ("SOL_SOCKET", int 1), ("SO_REUSEADDR", int 2)] [("bind", [b]), ("getsockname", [txt "/s"]), ("util.is_abstract_socket_namespace", [abs]), ("util.Finalize", [o 7]), ("socket", [o 5])]
theorem sockInit_wrong1 : ¬Law SockInitAt (fun a => sockInit { a with backlog := none }) := refutedBy sockInit_iff (siA "AF_UNIX" (some (.int 9))) siW
theorem sockInit_wrong2 : ¬Law SockInitAt (fun a => sockInit { a with backlog := some (dflt a.backlog (.int 5)) }) := refutedBy sockInit_iff siA siW
/-- The socket stays open when bind() fails. -/
theorem sockInit_wrong3 : ¬Law SockInitAt (fun a => sk "close" (sockInit a)) := refutedBy sockInit_iff siA (siW ose)
theorem sockInit_wrong4 : ¬Law SockInitAt (fun a => passL "OSError" (sockInit a)) := refutedBy sockInit_iff siA (siW ose)
/-- It is closed for every exception. -/
theorem sockInit_wrong5 : ¬Law SockInitAt (fun a => do
    match ← tryL (sockInit a) ["TypeError"] with | .inl e => do let _ ← me (← rd a.self "_socket") "close" [] (handling e); fail e | .inr v => return v) := refutedBy sockInit_iff siA (siW (err "TypeError"))
/-- A file is removed for a name that is no file. -/
theorem sockInit_wrong6 : ¬Law SockInitAt (fun a => hear "util.is_abstract_socket_namespace" no (sockInit a)) := refutedBy sockInit_iff siA (siW ok yes)
theorem sockInit_wrong7 : ¬Law SockInitAt (fun a => argK "util.Finalize" (fun l => l.take 1) (sockInit a)) := refutedBy sockInit_iff siA siW
/-- SO_REUSEADDR is set on Windows too. -/
theorem sockInit_wrong8 : ¬Law SockInitAt (fun a => seeA "name" (txt "posix") (sockInit a)) := refutedBy sockInit_iff siA (siW (nm := "nt"))
theorem sockInit_wrong9 : ¬Law SockInitAt (fun a => ns "_last_accepted" (sockInit a)) := refutedBy sockInit_iff siA siW
/-- The address is the one that was given. -/
theorem sockInit_wrong10 : ¬Law SockInitAt (fun a => setTo "_address" (V.list [st "h", .int 0]) (sockInit a)) := refutedBy sockInit_iff siA siW
/-- The handled exception is lost for the close(). -/
theorem sockInit_wrong11 : ¬Law SockInitAt (fun a => nk "close" (sockInit a)) := refutedBy sockInit_iff siA (siW ose)
def saW (a : A := tuple [.obj 8, st "/peer"]) (u : A := o 9) (c : A := ok) : World := slW [("_socket", o 5), ("_unlink", u)] [("accept", [a]), ("detach", [int 7]), ("fileno", [int 7]), ("Connection", [o 6]), ("close", [c])]
theorem sockAccept_wrong1 : ¬Law SockAcceptAt (fun a => ns "_last_accepted" (sockAccept a)) := refutedBy sockAccept_iff me1 saW
theorem sockAccept_wrong2 : ¬Law SockAcceptAt (fun a => sk "setblocking" (sockAccept a)) := refutedBy sockAccept_iff me1 saW
theorem sockAccept_wrong3 : ¬Law SockAcceptAt (fun a => asA "detach" "fileno" (sockAccept a)) := refutedBy sockAccept_iff me1 saW
theorem sockAccept_wrong4 : ¬Law SockAcceptAt (fun a => passL "OSError" (sockAccept a)) := refutedBy sockAccept_iff me1 (saW ose)
theorem sockClose_wrong1 : ¬Law SockCloseAt (fun a => do let _ ← me (← rd a "_socket") "close"; sockUnlink a []) := refutedBy sockClose_iff me1 (saW (c := ose))
theorem sockClose_wrong2 : ¬Law SockCloseAt (fun a => passL "OSError" (sockClose a)) := refutedBy sockClose_iff me1 (saW (c := ose))
/-- A second close() removes the file again. -/
theorem sockClose_wrong3 : ¬Law SockCloseAt (fun a => ns "_unlink" (sockClose a)) := refutedBy sockClose_iff me1 saW
theorem sockClose_wrong4 : ¬Law SockCloseAt (fun a => seeA "_unlink" ok (sockClose a)) := refutedBy sockClose_iff me1 saW
theorem sockClose_wrong5 : ¬Law SockCloseAt (fun a => nk "" (sockClose a)) := refutedBy sockClose_iff me1 (saW (c := ose))
def scW (c : A := ok) (x : A := no) : World := slW [] [("address_type", [txt "AF_UNIX"]), ("socket", [o 5]), ("with", [o 6]), ("connect", [c]), ("with end", [x]), ("detach", [int 7]), ("Connection", [o 8])]
theorem sockClient_wrong1 : ¬Law SockClientAt (fun a => sk "with end" (sockClient a)) := refutedBy sockClient_iff (st "/s") scW
theorem sockClient_wrong2 : ¬Law SockClientAt (fun a => passL "OSError" (sockClient a)) := refutedBy sockClient_iff (st "/s") (scW ose)
theorem sockClient_wrong3 : ¬Law SockClientAt (fun a => sk "setblocking" (sockClient a)) := refutedBy sockClient_iff (st "/s") scW
/-- The connection has the socket and not the descriptor. -/
theorem sockClient_wrong4 : ¬Law SockClientAt (fun a => argF "Connection" (fun _ => [.obj 6]) (sockClient a)) := refutedBy sockClient_iff (st "/s") scW
/-- What __enter__() gives is not looked at. -/
theorem sockClient_wrong5 : ¬Law SockClientAt (fun a => hear "with" (o 5) (sockClient a)) := refutedBy sockClient_iff (st "/s") scW
/-- What __exit__() gives is not looked at. -/
theorem sockClient_wrong6 : ¬Law SockClientAt (fun a => hear "with end" no (sockClient a)) := refutedBy sockClient_iff (st "/s") (scW ose yes)

/-! ### ConnectionWrapper and the xmlrpc parts -/
def wrA : V × V × V × V := (me1, .obj 2, .obj 3, .obj 4)
theorem wrapInit_wrong1 : ¬Law WrapInitAt (fun a => ns "poll" (wrapInit a)) := refutedBy wrapInit_iff wrA w0
/-- dumps and loads change places. -/
theorem wrapInit_wrong2 : ¬Law WrapInitAt (fun a => wrapInit (a.1, a.2.1, a.2.2.2, a.2.2.1)) := refutedBy wrapInit_iff wrA w0
theorem wrapInit_wrong3 : ¬Law WrapInitAt (fun a => passL "AttributeError" (wrapInit a)) := refutedBy wrapInit_iff wrA (slW [("poll", err "AttributeError")])
theorem wrapInit_wrong4 : ¬Law WrapInitAt (fun a => setTo "close" (.obj 9) (wrapInit a)) := refutedBy wrapInit_iff wrA w0
def wsW (t : A := o 5) (c : A := o 6) : World := slW [("_conn", o 3)] [("_dumps", [t]), ("recv_bytes", [c]), ("_loads", [o 7]), ("send_bytes", [c])]
/-- The object itself is sent. -/
theorem wrapSend_wrong1 : ¬Law WrapSendAt (fun a => argM "send_bytes" (fun _ => [a.2]) (wrapSend a)) := refutedBy wrapSend_iff (me1, .obj 2) wsW
theorem wrapSend_wrong2 : ¬Law WrapSendAt (fun a => passL "TypeError" (wrapSend a)) := refutedBy wrapSend_iff (me1, .obj 2) (wsW (err "TypeError"))
/-- What send_bytes() gives is given. -/
theorem wrapSend_wrong3 : ¬Law WrapSendAt (fun a => do let t ← me a.1 "_dumps" [a.2]; let v ← me (← rd a.1 "_conn") "send_bytes" [t]; return v) := refutedBy wrapSend_iff (me1, .obj 2) wsW
theorem wrapRecv_wrong1 : ¬Law WrapRecvAt (fun a => do let b ← me (← rd a "_conn") "recv_bytes"; return b) := refutedBy wrapRecv_iff me1 wsW
theorem wrapRecv_wrong2 : ¬Law WrapRecvAt (fun a => passL "EOFError" (wrapRecv a)) := refutedBy wrapRecv_iff me1 (wsW (c := err "EOFError"))
theorem wrapRecv_wrong3 : ¬Law WrapRecvAt (fun a => andV .none (wrapRecv a)) := refutedBy wrapRecv_iff me1 wsW
def xmW (d : A := txt "é") (l : A := tuple [V.list [.obj 5], .none]) : World := slW [] [("dumps", [d]), ("loads", [l])]
theorem xmlDumps_wrong1 : ¬Law XmlDumpsAt (fun a => argM "dumps" (fun _ => [a, .none, .none, .none, .int 1]) (xmlDumps a)) := refutedIn xmlDumps_iff (.obj 2) xmW
/-- None is not allowed in the message. -/
theorem xmlDumps_wrong2 : ¬Law XmlDumpsAt (fun a => argM "dumps" (fun l => l.take 4 ++ [.int 0]) (xmlDumps a)) := refutedIn xmlDumps_iff (.obj 2) xmW
/-- The codec is latin-1. -/
theorem xmlDumps_wrong3 : ¬Law XmlDumpsAt (fun a => do let _ ← xmlDumps a; return bytesV [233]) := refutedIn xmlDumps_iff (.obj 2) xmW
theorem xmlDumps_wrong4 : ¬Law XmlDumpsAt (fun a => passL "UnicodeEncodeError" (xmlDumps a)) := refutedIn xmlDumps_iff (.obj 2) (xmW (.ok (.str [0xd800])))
theorem xmlDumps_wrong5 : ¬Law XmlDumpsAt (fun a => passL "NameError" (xmlDumps a)) := refutedBy xmlDumps_iff (.obj 2) xmW
/-- All arguments are given, not the one of them. -/
theorem xmlLoads_wrong1 : ¬Law XmlLoadsAt (fun b => do let m ← lift (gC "xmlrpclib"); let l ← lift (unpackZ 2 (← me m "loads" [← lift (decU b)])); return one l) := refutedIn xmlLoads_iff (bytesV (cs "a")) xmW
theorem xmlLoads_wrong2 : ¬Law XmlLoadsAt (fun a => passL "UnicodeDecodeError" (xmlLoads a)) := refutedIn xmlLoads_iff (bytesV [255]) xmW
/-- The bytes are not decoded. -/
theorem xmlLoads_wrong3 : ¬Law XmlLoadsAt (fun a => argM "loads" (fun _ => [a]) (xmlLoads a)) := refutedIn xmlLoads_iff (bytesV (cs "a")) xmW
/-- The first of several arguments is given. -/
theorem xmlLoads_wrong4 : ¬Law XmlLoadsAt (fun a => passL "ValueError" (xmlLoads a)) := refutedIn xmlLoads_iff (bytesV (cs "a")) (xmW (l := tuple [V.list [.obj 5, .obj 6], .none]))
theorem xmlAccept_wrong1 : ¬Law XmlAcceptAt (fun a => listenAccept a) := refutedIn xmlAccept_iff me1 laW
/-- The global stays as it was. -/
theorem xmlAccept_wrong2 : ¬Law XmlAcceptAt (fun a => do let v ← xmlAccept a; let _ ← lift (setC "xmlrpclib" (.obj 20)); return v) := refutedIn xmlAccept_iff me1 laW
/-- The functions of pickle -/
theorem xmlAccept_wrong3 : ¬Law XmlAcceptAt (fun a => argF "ConnectionWrapper" (fun l => l.take 1 ++ [cls "dumps", cls "loads"]) (xmlAccept a)) := refutedIn xmlAccept_iff me1 laW
theorem xmlAccept_wrong4 : ¬Law XmlAcceptAt (fun a => passL "OSError" (xmlAccept a)) := refutedIn xmlAccept_iff me1 (laW ok)
def xcA : List V × Names := ([inet], [(cs "authkey", bytesV (cs "k"))])
def xcW (i : A := o 21) : World := slW [] [("import", [i]), ("Client", [o 6]), ("ConnectionWrapper", [o 8])]
theorem xmlClient_wrong1 : ¬Law XmlClientAt (fun a => nk "Client" (xmlClient a)) := refutedIn xmlClient_iff xcA xcW
theorem xmlClient_wrong2 : ¬Law XmlClientAt (fun a => do let _ ← importXml; let c ← fn "Client" a.1 a.2; return c) := refutedIn xmlClient_iff xcA xcW
theorem xmlClient_wrong3 : ¬Law XmlClientAt (fun a => do let v ← xmlClient a; let _ ← lift (setC "xmlrpclib" (.obj 20)); return v) := refutedIn xmlClient_iff xcA xcW
theorem xmlClient_wrong4 : ¬Law XmlClientAt (fun a => passL "ImportError" (xmlClient a)) := refutedIn xmlClient_iff xcA (xcW (err "ImportError"))

/-! ### wait(), reduce_connection() and rebuild_connection() -/
def keyOf (f : Int) : V := V.list [.obj (f.toNat), .int 1]
/-- What select() gives in turn, and the times -/
def waW (r : List A := [lst [keyOf 7]]) (t : List A := [int 100, int 101, int 106]) (x : A := no) : World := slW [("fileobj", o 9), ("EVENT_READ", int 1)] [("_WaitSelector", [o 4]), ("with", [o 5]), ("select", r), ("time.monotonic", t), ("with end", [x]), ("bool", [yes])]
def waA (t : Option V := none) : V × Option V := (listV [.obj 2, .obj 3], t)
/-- The timeout is left out. -/
theorem waitM_wrong1 : ¬Law WaitAt (fun a => waitM (a.1, none)) := refutedBy waitM_iff (waA (some (.int 5))) waW
/-- The keys are given and not the objects. -/
theorem waitM_wrong2 : ¬Law WaitAt (fun a => seeA "fileobj" (o 7) (waitM a)) := refutedBy waitM_iff waA waW
/-- After an empty answer it is over, though the time is not. -/
theorem waitM_wrong3 : ¬Law WaitAt (fun a => hear "time.monotonic" (int 200) (waitM a)) := refutedBy waitM_iff (waA (some (.int 5))) (waW [lst [], lst [keyOf 7]])
/-- Each turn waits for the whole time again. -/
theorem waitM_wrong4 : ¬Law WaitAt (fun a => argM "select" (fun _ => [.int 5]) (waitM a)) := refutedBy waitM_iff (waA (some (.int 5))) (waW [lst [], lst [keyOf 7]])
theorem waitM_wrong5 : ¬Law WaitAt (fun a => sk "with end" (waitM a)) := refutedBy waitM_iff waA waW
theorem waitM_wrong6 : ¬Law WaitAt (fun a => passL "ValueError" (waitM a)) := refutedBy waitM_iff waA (waW [err "ValueError"])
/-- The objects are not registered. -/
theorem waitM_wrong7 : ¬Law WaitAt (fun a => waitM (V.list [], a.2)) := refutedBy waitM_iff waA waW
/-- None is given when the time is over. -/
theorem waitM_wrong8 : ¬Law WaitAt (fun a => do let v ← waitM a; if v = listV [] then return .none else return v) := refutedBy waitM_iff (waA (some (.int 0))) (waW [lst []])
def rcW (d : A := o 5) : World := slW [("readable", yes), ("writable", no)] [("fileno", [int 7]), ("reduction.DupFd", [d]), ("detach", [int 8]), ("Connection", [d])]
theorem reduceConn_wrong1 : ¬Law ReduceConnAt (fun a => asA "writable" "readable" (reduceConn a)) := refutedBy reduceConn_iff me1 rcW
/-- The number itself is given and no copy. -/
theorem reduceConn_wrong2 : ¬Law ReduceConnAt (fun a => hear "reduction.DupFd" (int 7) (reduceConn a)) := refutedBy reduceConn_iff me1 rcW
theorem reduceConn_wrong3 : ¬Law ReduceConnAt (fun a => passL "OSError" (reduceConn a)) := refutedBy reduceConn_iff me1 (rcW ose)
theorem reduceConn_wrong4 : ¬Law ReduceConnAt (fun c => do let h ← me c "fileno"; let d ← fn "reduction.DupFd" [h]; let r ← rd c "readable"; let x ← rd c "writable"; return V.list [cls "Connection", V.list [d, r, x]]) := refutedBy reduceConn_iff me1 rcW
def rbA : V × V × V := (me1, .bool true, .bool false)
theorem rebuildConn_wrong1 : ¬Law RebuildConnAt (fun a => argF "Connection" (·.take 1) (rebuildConn a)) := refutedBy rebuildConn_iff rbA rcW
theorem rebuildConn_wrong2 : ¬Law RebuildConnAt (fun a => argF "Connection" (fun _ => [a.1, a.2.1, a.2.2]) (rebuildConn a)) := refutedBy rebuildConn_iff rbA rcW
theorem rebuildConn_wrong3 : ¬Law RebuildConnAt (fun a => passL "OSError" (rebuildConn a)) := refutedBy rebuildConn_iff rbA (rcW ose)
theorem rebuildConn_wrong4 : ¬Law RebuildConnAt (fun a => rebuildConn (a.1, a.2.2, a.2.1)) := refutedBy rebuildConn_iff rbA rcW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn
