import PyLean.TextLibs.Tls.Sock
import PyLean.TextLibs.Tls.WrongObj

/-! Lib/ssl.py, SSLSocket: wrong functions that the laws of Tls/Sock.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The errno of each exception is 107. -/
def tlsqW (r : List (String × List A) := []) (x : List (String × A) := []) : World := toW (r ++ [("send", [.ok (.int 1)]), ("errno", [.ok (.int 107)]), ("args[0]", [.ok (.int 8)]), ("memoryview", [o 60]), ("with", [o 61, o 62]), ("cast", [o 63]), ("len", [.ok (.int 2)]), ("[]", [o 64]), ("gettimeout", [.ok (.int 5)]), ("getblocking", [yes]), ("recv", [.ok (bytesV [])]), ("getsockopt", [.ok (.int 1)]),
  ("fileno", [.ok (.int 7)]), ("_encode_hostname", [.ok (st "h")]), ("_wrap_socket", [o 41]), ("SSLError", [.ok (excObj (builtinX "SSLError" ["OSError"] (cs "e")))]), ("socket.accept", [.ok (V.list [.obj 65, st "peer"])]), ("wrap_socket", [o 66]), ("socket.connect_ex", [.ok (.int 0)]), ("uses_ktls_for_send", [yes]), ("_sendfile_use_send", [.ok (.int 10)]), ("_sendfile_zerocopy", [.ok (.int 11)]),
  ("socket.send", [.ok (.int 20)]), ("socket.sendto", [.ok (.int 21)]), ("socket.recv", [.ok (bytesV [22])]), ("socket.recvfrom", [o 23]), ("socket.recvfrom_into", [o 24]), ("socket.recv_into", [.ok (.int 25)]), ("socket.sendfile", [.ok (.int 26)]), ("_real_connect", [.ok (.int 27)])])
  (x ++ [("suppress_ragged_eofs", yes), ("do_handshake_on_connect", yes), ("nbytes", .ok (.int 9)), ("sendfile", o 67), ("_session", o 32), ("family", .ok (.int 2)), ("type", .ok (.int 1)), ("proto", .ok (.int 0)), ("_connected", no), ("__class__", .ok (st "<class 'ssl.SSLSocket'>"))])
/-- There is no object of _ssl. -/
def tsN (r : List (String × List A) := []) (x : List (String × A) := []) : World := tlsqW r (x ++ [("_sslobj", nn)])
def eofX : A := oops "SSLError" ["OSError"]
def tsI : TlsIntoBy := ⟨me1, .obj 5, none, none⟩
def tsF : TlsFileBy := ⟨me1, .obj 5, none, none⟩
def tsD : TlsDialBy := ⟨me1, st "a", .bool false⟩
def tsS : TlsSockBy := ⟨.obj 7, .obj 6, none, none, none, some (st "h"), some (.obj 30), none⟩
theorem xsSend_wrong1 : ¬Law XsSend (fun a => me a.1 "write" [a.2.1]) := refutedBy xsSend_iff (me1, bytesV [1], none) tlsqW
theorem xsSend_wrong2 : ¬Law XsSend (fun a => sk "_checkClosed" (xsSend a)) := refutedBy xsSend_iff (me1, bytesV [1], none) tlsqW
/-- Flags are passed over. -/
theorem xsSend_wrong3 : ¬Law XsSend (fun a => passL "ValueError" (xsSend a)) := refutedBy xsSend_iff (me1, bytesV [1], some (.int 1)) tlsqW
theorem xsSend_wrong4 : ¬Law XsSend (fun a => xoWrite (a.1, a.2.1)) := refutedBy xsSend_iff (me1, bytesV [1], some (.int 1)) tlsqW
theorem xsSend_wrong5 : ¬Law XsSend (fun a => andV .none (xsSend a)) := refutedBy xsSend_iff (me1, bytesV [1], none) tlsqW
theorem xsSend_wrong6 : ¬Law XsSend (fun a => argF "socket.send" (fun l => l.take 2) (xsSend a)) := refutedBy xsSend_iff (me1, bytesV [1], none) tsN
theorem xsSend_wrong7 : ¬Law XsSend (fun a => xsSend (a.1, a.2.1, none)) := refutedBy xsSend_iff (me1, bytesV [1], some (.int 4)) tsN
/-- None as an address -/
theorem xsSendTo_wrong1 : ¬Law XsSendTo (fun a => argF "socket.sendto" (fun l => l ++ [.none]) (xsSendTo a)) := refutedBy xsSendTo_iff (me1, bytesV [1], V.obj 5, none) tsN
theorem xsSendTo_wrong2 : ¬Law XsSendTo (fun a => xsSendTo (a.1, a.2.1, a.2.2.1, none)) := refutedBy xsSendTo_iff (me1, bytesV [1], V.int 0, some (.obj 5)) tsN
theorem xsSendTo_wrong3 : ¬Law XsSendTo (fun a => passL "ValueError" (xsSendTo a)) := refutedBy xsSendTo_iff (me1, bytesV [1], V.obj 5, none) tlsqW
/-- It is sent without TLS. -/
theorem xsSendTo_wrong4 : ¬Law XsSendTo (fun a => fn "socket.sendto" [a.1, a.2.1, a.2.2.1]) := refutedBy xsSendTo_iff (me1, bytesV [1], V.obj 5, none) tlsqW
theorem xsNever_wrong1 : ¬Law (XsNever "sendmsg") (fun a => return .none) := refutedBy (xsNever_iff (n := "sendmsg")) me1 tsN
theorem xsNever_wrong2 : ¬Law (XsNever "sendmsg") (fun a => xsNever "recvmsg" a) := refutedBy (xsNever_iff (n := "sendmsg")) me1 tsN
theorem xsNever_wrong3 : ¬Law (XsNever "sendmsg") (fun a => passL "NotImplementedError" (xsNever "sendmsg" a)) := refutedBy (xsNever_iff (n := "sendmsg")) me1 tsN
theorem xsNever_wrong4 : ¬Law (XsNever "recvmsg") (fun a => return .none) := refutedBy (xsNever_iff (n := "recvmsg")) me1 tsN
theorem xsNever_wrong5 : ¬Law (XsNever "recvmsg") (fun a => xsNever "recvmsg_into" a) := refutedBy (xsNever_iff (n := "recvmsg")) me1 tsN
theorem xsNever_wrong6 : ¬Law (XsNever "recvmsg") (fun a => passL "NotImplementedError" (xsNever "recvmsg" a)) := refutedBy (xsNever_iff (n := "recvmsg")) me1 tsN
theorem xsNever_wrong7 : ¬Law (XsNever "recvmsg_into") (fun a => return .none) := refutedBy (xsNever_iff (n := "recvmsg_into")) me1 tsN
theorem xsNever_wrong8 : ¬Law (XsNever "recvmsg_into") (fun a => xsNever "recvmsg" a) := refutedBy (xsNever_iff (n := "recvmsg_into")) me1 tsN
theorem xsNever_wrong9 : ¬Law (XsNever "recvmsg_into") (fun a => passL "NotImplementedError" (xsNever "recvmsg_into" a)) := refutedBy (xsNever_iff (n := "recvmsg_into")) me1 tsN
theorem xsRecv_wrong1 : ¬Law XsRecv (fun a => xsRecv (a.1, some (.int 1), none)) := refutedBy xsRecv_iff (me1, none, none) tlsqW
theorem xsRecv_wrong2 : ¬Law XsRecv (fun a => xoRead (a.1, a.2.1, none)) := refutedBy xsRecv_iff (me1, none, none) tlsqW
theorem xsRecv_wrong3 : ¬Law XsRecv (fun a => passL "ValueError" (xsRecv a)) := refutedBy xsRecv_iff (me1, none, some (.int 2)) tlsqW
theorem xsRecv_wrong4 : ¬Law XsRecv (fun a => argF "socket.recv" (fun l => l.take 2) (xsRecv a)) := refutedBy xsRecv_iff (me1, none, none) tsN
theorem xsRecv_wrong5 : ¬Law XsRecv (fun a => xsRecv (a.1, none, a.2.2)) := refutedBy xsRecv_iff (me1, some (.int 5), none) tlsqW
theorem xsRecv_wrong6 : ¬Law XsRecv (fun a => do let r ← me a.1 "read" [dflt a.2.1 (.int 1024)]; return r) := refutedBy xsRecv_iff (me1, none, none) tsN
theorem xsRecvFrom_wrong1 : ¬Law XsRecvFrom (fun a => xsRecvFrom (a.1, some (.int 1), none)) := refutedBy xsRecvFrom_iff (me1, none, none) tsN
theorem xsRecvFrom_wrong2 : ¬Law XsRecvFrom (fun a => passL "ValueError" (xsRecvFrom a)) := refutedBy xsRecvFrom_iff (me1, none, none) tlsqW
theorem xsRecvFrom_wrong3 : ¬Law XsRecvFrom (fun a => fn "socket.recvfrom" [a.1, dflt a.2.1 (.int 1024), dflt a.2.2 (.int 0)]) := refutedBy xsRecvFrom_iff (me1, none, none) tlsqW
theorem xsRecvFrom_wrong4 : ¬Law XsRecvFrom (fun a => xsRecvFrom (a.1, a.2.1, none)) := refutedBy xsRecvFrom_iff (me1, none, some (.int 2)) tsN
theorem xsRecvFromInto_wrong1 : ¬Law XsRecvFromInto (fun a => xsRecvFromInto (a.1, a.2.1, some (.int 1024), none)) := refutedBy xsRecvFromInto_iff (me1, V.obj 5, none, none) tsN
theorem xsRecvFromInto_wrong2 : ¬Law XsRecvFromInto (fun a => passL "ValueError" (xsRecvFromInto a)) := refutedBy xsRecvFromInto_iff (me1, V.obj 5, none, none) tlsqW
theorem xsRecvFromInto_wrong3 : ¬Law XsRecvFromInto (fun a => argF "socket.recvfrom_into" (fun l => l.take 2) (xsRecvFromInto a)) := refutedBy xsRecvFromInto_iff (me1, V.obj 5, none, none) tsN
theorem xsRecvFromInto_wrong4 : ¬Law XsRecvFromInto (fun a => xsRecvFromInto (a.1, a.2.1, a.2.2.1, none)) := refutedBy xsRecvFromInto_iff (me1, V.obj 5, none, some (.int 2)) tsN
theorem xsRead_wrong1 : ¬Law XsRead (fun a => sk "_checkClosed" (xsRead a)) := refutedBy xsRead_iff (me1, none, none) tlsqW
/-- The end without a close_notify is an error. -/
theorem xsRead_wrong2 : ¬Law XsRead (fun a => xoRead a) := refutedBy xsRead_iff (me1, none, none) (tlsqW [("read", [eofX])])
/-- Each SSLError is an end. -/
theorem xsRead_wrong3 : ¬Law XsRead (fun a => hear "args[0]" (.ok (.int 8)) (xsRead a)) := refutedBy xsRead_iff (me1, none, none) (tlsqW [("read", [eofX]), ("args[0]", [.ok (.int 1)])])
theorem xsRead_wrong4 : ¬Law XsRead (fun a => seeA "suppress_ragged_eofs" yes (xsRead a)) := refutedBy xsRead_iff (me1, none, none) (tlsqW [("read", [eofX])] [("suppress_ragged_eofs", no)])
theorem xsRead_wrong5 : ¬Law XsRead (fun a => passL "ValueError" (xsRead a)) := refutedBy xsRead_iff (me1, none, none) tsN
/-- Bytes for a buffer -/
theorem xsRead_wrong6 : ¬Law XsRead (fun a => return bytesV []) := refutedBy xsRead_iff (me1, none, some (.obj 5)) (tlsqW [("read", [eofX])])
theorem xsRead_wrong7 : ¬Law XsRead (fun a => do let v ← (xsRead a); if v = bytesV [] then return .int 0 else return v) := refutedBy xsRead_iff (me1, none, none) (tlsqW [("read", [eofX])])
theorem xsRead_wrong8 : ¬Law XsRead (fun a => passL "OSError" (xsRead a)) := refutedBy xsRead_iff (me1, none, none) (tlsqW [("read", [ose])])
theorem xsRead_wrong9 : ¬Law XsRead (fun a => xoRead (a.1, a.2.1, none)) := refutedBy xsRead_iff (me1, none, some (.obj 5)) tlsqW
theorem xsRead_wrong10 : ¬Law XsRead (fun a => fail (valueE "Write on closed or unwrapped SSL socket.")) := refutedBy xsRead_iff (me1, none, none) tsN
/-- The size of the buffer is not asked. -/
theorem xsInto_wrong1 : ¬Law XsInto (fun a => xsInto { a with nbytes := some (.int 1024) }) := refutedBy xsInto_iff tsI tlsqW
theorem xsInto_wrong2 : ¬Law XsInto (fun a => argM "read" (fun l => l.take 1) (xsInto a)) := refutedBy xsInto_iff tsI tlsqW
theorem xsInto_wrong3 : ¬Law XsInto (fun a => argM "read" (fun l => l.reverse) (xsInto a)) := refutedBy xsInto_iff tsI tlsqW
theorem xsInto_wrong4 : ¬Law XsInto (fun a => sk "with end" (xsInto a)) := refutedBy xsInto_iff tsI tlsqW
theorem xsInto_wrong5 : ¬Law XsInto (fun a => passL "ValueError" (xsInto a)) := refutedBy xsInto_iff ({ tsI with flags := some (.int 1) }) tlsqW
theorem xsInto_wrong6 : ¬Law XsInto (fun a => xsInto { a with nbytes := none }) := refutedBy xsInto_iff ({ tsI with nbytes := some (.int 5) }) tlsqW
theorem xsInto_wrong7 : ¬Law XsInto (fun a => argF "socket.recv_into" (fun l => l.take 3) (xsInto a)) := refutedBy xsInto_iff tsI tsN
theorem xsInto_wrong8 : ¬Law XsInto (fun a => seeA "nbytes" (.ok (.int 0)) (xsInto a)) := refutedBy xsInto_iff tsI tlsqW
/-- An empty buffer asks for nothing. -/
theorem xsInto_wrong9 : ¬Law XsInto (fun a => xsInto { a with nbytes := some (.int 0) }) := refutedBy xsInto_iff tsI (tlsqW [] [("nbytes", .ok (.int 0))])
/-- One send() only -/
theorem xsSendAll_wrong1 : ¬Law XsSendAll (fun a => do let _ ← xsSend (a.1, a.2.1, none); return .none) := refutedBy xsSendAll_iff (me1, V.obj 5, none) tlsqW
/-- What send() did not take is lost. -/
theorem xsSendAll_wrong2 : ¬Law XsSendAll (fun a => hear "send" (.ok (.int 2)) (xsSendAll a)) := refutedBy xsSendAll_iff (me1, V.obj 5, none) tlsqW
theorem xsSendAll_wrong3 : ¬Law XsSendAll (fun a => argM "cast" (fun _ => [st "c"]) (xsSendAll a)) := refutedBy xsSendAll_iff (me1, V.obj 5, none) tlsqW
theorem xsSendAll_wrong4 : ¬Law XsSendAll (fun a => sk "with end" (xsSendAll a)) := refutedBy xsSendAll_iff (me1, V.obj 5, none) tlsqW
theorem xsSendAll_wrong5 : ¬Law XsSendAll (fun a => passL "ValueError" (xsSendAll a)) := refutedBy xsSendAll_iff (me1, V.obj 5, some (.int 1)) tlsqW
theorem xsSendAll_wrong6 : ¬Law XsSendAll (fun a => andV (.int 2) (xsSendAll a)) := refutedBy xsSendAll_iff (me1, V.obj 5, none) tlsqW
/-- Without TLS -/
theorem xsSendAll_wrong7 : ¬Law XsSendAll (fun a => fn "socket.sendall" [a.1, a.2.1, .int 0]) := refutedBy xsSendAll_iff (me1, V.obj 5, none) tlsqW
theorem xsSendAll_wrong8 : ¬Law XsSendAll (fun a => argF "socket.sendall" (fun l => l.take 2) (xsSendAll a)) := refutedBy xsSendAll_iff (me1, V.obj 5, none) tsN
/-- Without TLS -/
theorem xsSendFile_wrong1 : ¬Law XsSendFile (fun a => fn "socket.sendfile" [a.self, a.file, .int 0, .none]) := refutedBy xsSendFile_iff tsF tlsqW
theorem xsSendFile_wrong2 : ¬Law XsSendFile (fun a => hear "uses_ktls_for_send" yes (xsSendFile a)) := refutedBy xsSendFile_iff tsF (tlsqW [("uses_ktls_for_send", [no])])
theorem xsSendFile_wrong3 : ¬Law XsSendFile (fun a => xsByHand a.self [a.file, .int 0, .none] []) := refutedBy xsSendFile_iff tsF tlsqW
theorem xsSendFile_wrong4 : ¬Law XsSendFile (fun a => argM "_sendfile_zerocopy" (fun l => l.take 4) (xsSendFile a)) := refutedBy xsSendFile_iff tsF tlsqW
theorem xsSendFile_wrong5 : ¬Law XsSendFile (fun a => me a.self "_sendfile_zerocopy" [.obj 67, cls "_GiveupOnSSLSendfile", a.file, .int 0, .none]) := refutedBy xsSendFile_iff tsF (tlsqW [("_sendfile_zerocopy", [oops "_GiveupOnSSLSendfile"])])
theorem xsSendFile_wrong6 : ¬Law XsSendFile (fun a => xsSendFile { a with offset := none }) := refutedBy xsSendFile_iff ({ tsF with offset := some (.int 5) }) tlsqW
theorem xsSendFile_wrong7 : ¬Law XsSendFile (fun a => xsSendFile { a with count := none }) := refutedBy xsSendFile_iff ({ tsF with count := some (.int 5) }) tlsqW
theorem xsSendFile_wrong8 : ¬Law XsSendFile (fun a => passL "AttributeError" (xsSendFile a)) := refutedBy xsSendFile_iff tsF (tsN [("socket.sendfile", [oops "AttributeError"])])
theorem xsSendFile_wrong9 : ¬Law XsSendFile (fun a => seeA "sendfile" (o 67) (xsSendFile a)) := refutedBy xsSendFile_iff tsF (tlsqW [] [("sendfile", .error (builtinX "AttributeError" [] []))])
/-- xsKernel with the sending by hand outside of the except clause -/
def xsKernelOld (o g : V) (l : List V) : L V := do match ← tryL (α := V) (me o "_sendfile_zerocopy" (g :: cls "_GiveupOnSSLSendfile" :: l) [] >>= fun v => return v) ["_GiveupOnSSLSendfile"] with | .inl _e => (xsByHand o l []) | .inr v => (return v)
/-- The body with that in the place of xsKernel: a program that asks for sys.exception() in its _sendfile_use_send() sees None. -/
def xsSendFileOld (a : TlsFileBy) : L V := do let k := dflt a.offset (.int 0); let n := dflt a.count .none; let q ← rd a.self "_sslobj"; if q = .none then fn "socket.sendfile" [a.self,a.file,k,n] [] >>= fun v => return v else do let q ← rd a.self "_sslobj"; let b ← askB q "uses_ktls_for_send" [] []; if b = true then do let q ← rd a.self "_sslobj"; let g ← xsOwn q; if g = .none then xsByHand a.self [a.file, k, n] [] else xsKernelOld a.self g [a.file, k, n] else xsByHand a.self [a.file, k, n] []
theorem xsSendFile_wrong10 : ¬Law XsSendFile xsSendFileOld := refutedBy xsSendFile_iff tsF (tlsqW [("_sendfile_zerocopy", [oops "_GiveupOnSSLSendfile"])])
theorem xsShake_wrong1 : ¬Law XsShake (fun a => xoShake a.1) := refutedBy xsShake_iff (me1, none) tlsqW
/-- The timeout is not set again. -/
theorem xsShake_wrong2 : ¬Law XsShake (fun a => sk "settimeout" (xsShake a)) := refutedBy xsShake_iff (me1, none) tlsqW
theorem xsShake_wrong3 : ¬Law XsShake (fun a => sk "_check_connected" (xsShake a)) := refutedBy xsShake_iff (me1, none) tlsqW
/-- block is passed over. -/
theorem xsShake_wrong4 : ¬Law XsShake (fun a => xsShake (a.1, none)) := refutedBy xsShake_iff (me1, some (.bool true)) (tlsqW [("gettimeout", [.ok zeroF])])
theorem xsShake_wrong5 : ¬Law XsShake (fun a => xsShake (a.1, some (.bool true))) := refutedBy xsShake_iff (me1, none) (tlsqW [("gettimeout", [.ok zeroF])])
theorem xsShake_wrong6 : ¬Law XsShake (fun a => passL "OSError" (xsShake a)) := refutedBy xsShake_iff (me1, none) (tlsqW [("do_handshake", [ose])])
/-- After an exception the timeout is not set again. -/
theorem xsShake_wrong7 : ¬Law XsShake (fun a => do let _ ← me a.1 "_check_connected"; let t ← me a.1 "gettimeout"; let _ ← xsTry a.1 (dflt a.2 (.bool false)) t; let _ ← me a.1 "settimeout" [t]; return .none) := refutedBy xsShake_iff (me1, none) (tlsqW [("do_handshake", [ose])])
theorem xsShake_wrong8 : ¬Law XsShake (fun a => nk "settimeout" (xsShake a)) := refutedBy xsShake_iff (me1, none) (tlsqW [("do_handshake", [ose])])
theorem xsReal_wrong1 : ¬Law XsReal (fun a => xsReal { a with ex := .bool true }) := refutedBy xsReal_iff tsD tsN
theorem xsReal_wrong2 : ¬Law XsReal (fun a => ns "_sslobj" (xsReal a)) := refutedBy xsReal_iff tsD tsN
theorem xsReal_wrong3 : ¬Law XsReal (fun a => ns "_connected" (xsReal a)) := refutedBy xsReal_iff tsD tsN
theorem xsReal_wrong4 : ¬Law XsReal (fun a => sk "do_handshake" (xsReal a)) := refutedBy xsReal_iff tsD tsN
theorem xsReal_wrong5 : ¬Law XsReal (fun a => passL "ValueError" (xsReal a)) := refutedBy xsReal_iff tsD (tsN [] [("server_side", yes)])
theorem xsReal_wrong6 : ¬Law XsReal (fun a => passL "ValueError" (xsReal a)) := refutedBy xsReal_iff tsD (tsN [] [("_connected", yes)])
theorem xsReal_wrong7 : ¬Law XsReal (fun a => seeA "_sslobj" nn (xsReal a)) := refutedBy xsReal_iff tsD tlsqW
/-- Without the session -/
theorem xsReal_wrong8 : ¬Law XsReal (fun a => nk "_wrap_socket" (xsReal a)) := refutedBy xsReal_iff tsD tsN
/-- After an error the object of _ssl stays. -/
theorem xsReal_wrong9 : ¬Law XsReal (fun a => ns "_sslobj" (xsReal a)) := refutedBy xsReal_iff tsD (tsN [("socket.connect", [ose])])
theorem xsReal_wrong10 : ¬Law XsReal (fun a => passL "OSError" (xsReal a)) := refutedBy xsReal_iff tsD (tsN [("socket.connect", [ose])])
theorem xsReal_wrong11 : ¬Law XsReal (fun a => andV .none (xsReal a)) := refutedBy xsReal_iff ({ tsD with ex := .bool true }) (tsN [("socket.connect_ex", [.ok (.int 111)])])
theorem xsReal_wrong12 : ¬Law XsReal (fun a => do let _ ← (xsReal a); let _ ← sets a.self "_connected" (.bool true); return .int 111) := refutedBy xsReal_iff ({ tsD with ex := .bool true }) (tsN [("socket.connect_ex", [.ok (.int 111)])])
theorem xsConnect_wrong1 : ¬Law XsConnect (fun a => me a.1 "_real_connect" [a.2, .bool false]) := refutedBy xsConnect_iff (me1, st "a") tsN
theorem xsConnect_wrong2 : ¬Law XsConnect (fun a => argM "_real_connect" (fun _ => [st "a", .bool true]) (xsConnect a)) := refutedBy xsConnect_iff (me1, st "a") tsN
theorem xsConnect_wrong3 : ¬Law XsConnect (fun a => return .none) := refutedBy xsConnect_iff (me1, st "a") tsN
theorem xsConnectEx_wrong1 : ¬Law XsConnectEx (fun a => andV .none (xsConnectEx a)) := refutedBy xsConnectEx_iff (me1, st "a") tsN
theorem xsConnectEx_wrong2 : ¬Law XsConnectEx (fun a => argM "_real_connect" (fun _ => [st "a", .bool false]) (xsConnectEx a)) := refutedBy xsConnectEx_iff (me1, st "a") tsN
theorem xsConnectEx_wrong3 : ¬Law XsConnectEx (fun a => return .int 27) := refutedBy xsConnectEx_iff (me1, st "a") tsN
/-- The connection is without TLS. -/
theorem xsAccept_wrong1 : ¬Law XsAccept (fun a => fn "socket.accept" [a]) := refutedBy xsAccept_iff me1 tlsqW
theorem xsAccept_wrong2 : ¬Law XsAccept (fun a => do let v ← (xsAccept a); lift (itemAt v 0)) := refutedBy xsAccept_iff me1 tlsqW
theorem xsAccept_wrong3 : ¬Law XsAccept (fun a => nk "wrap_socket" (xsAccept a)) := refutedBy xsAccept_iff me1 tlsqW
theorem xsAccept_wrong4 : ¬Law XsAccept (fun a => argK "wrap_socket" (fun l => l.drop 1) (xsAccept a)) := refutedBy xsAccept_iff me1 tlsqW
theorem xsAccept_wrong5 : ¬Law XsAccept (fun a => seeA "do_handshake_on_connect" no (xsAccept a)) := refutedBy xsAccept_iff me1 tlsqW
theorem xsAccept_wrong6 : ¬Law XsAccept (fun a => seeA "suppress_ragged_eofs" no (xsAccept a)) := refutedBy xsAccept_iff me1 tlsqW
/-- Two objects close the same file. -/
theorem xsCreate_wrong1 : ¬Law XsCreate (fun a => sk "detach" (xsCreate a)) := refutedBy xsCreate_iff tsS tlsqW
theorem xsCreate_wrong2 : ¬Law XsCreate (fun a => passL "NotImplementedError" (xsCreate a)) := refutedBy xsCreate_iff tsS (tlsqW [("getsockopt", [.ok (.int 2)])])
theorem xsCreate_wrong3 : ¬Law XsCreate (fun a => passL "ValueError" (xsCreate a)) := refutedBy xsCreate_iff ({ tsS with host := none }) tlsqW
theorem xsCreate_wrong4 : ¬Law XsCreate (fun a => xsCreate { a with side := some (.bool true), host := none }) := refutedBy xsCreate_iff tsS tlsqW
theorem xsCreate_wrong5 : ¬Law XsCreate (fun a => xsCreate { a with hello := some (.bool false) }) := refutedBy xsCreate_iff tsS tlsqW
theorem xsCreate_wrong6 : ¬Law XsCreate (fun a => xsCreate { a with ragged := some (.bool false) }) := refutedBy xsCreate_iff tsS tlsqW
theorem xsCreate_wrong7 : ¬Law XsCreate (fun a => xsCreate { a with session := some (.int 5) }) := refutedBy xsCreate_iff tsS tlsqW
theorem xsCreate_wrong8 : ¬Law XsCreate (fun a => ns "_sslobj" (xsCreate a)) := refutedBy xsCreate_iff tsS tlsqW
theorem xsCreate_wrong9 : ¬Law XsCreate (fun a => ns "_connected" (xsCreate a)) := refutedBy xsCreate_iff tsS tlsqW
theorem xsCreate_wrong10 : ¬Law XsCreate (fun a => sk "do_handshake" (xsCreate a)) := refutedBy xsCreate_iff tsS tlsqW
theorem xsCreate_wrong11 : ¬Law XsCreate (fun a => sk "settimeout" (xsCreate a)) := refutedBy xsCreate_iff tsS tlsqW
/-- After an error the socket stays open. -/
theorem xsCreate_wrong12 : ¬Law XsCreate (fun a => sk "close" (xsCreate a)) := refutedBy xsCreate_iff tsS (tlsqW [("_encode_hostname", [oops "UnicodeError" ["ValueError"]])])
theorem xsCreate_wrong13 : ¬Law XsCreate (fun a => passL "OSError" (xsCreate a)) := refutedBy xsCreate_iff tsS (tlsqW [("getpeername", [ose]), ("errno", [.ok (.int 9)])])
/-- Data that came before the handshake is not looked for. -/
theorem xsCreate_wrong14 : ¬Law XsCreate (fun a => sk "recv" (xsCreate a)) := refutedBy xsCreate_iff tsS (tlsqW [("getpeername", [ose])])
theorem xsCreate_wrong15 : ¬Law XsCreate (fun a => passL "SSLError" (xsCreate a)) := refutedBy xsCreate_iff tsS (tlsqW [("getpeername", [ose]), ("recv", [.ok (bytesV [1])])])
theorem xsCreate_wrong16 : ¬Law XsCreate (fun a => passL "ValueError" (xsCreate a)) := refutedBy xsCreate_iff tsS (tlsqW [("gettimeout", [.ok zeroF])])
theorem xsCreate_wrong17 : ¬Law XsCreate (fun a => hear "close" nn (xsCreate a)) := refutedBy xsCreate_iff tsS (tlsqW [("_encode_hostname", [oops "UnicodeError" ["ValueError"]]), ("close", [oops "ValueError"])])
theorem xsCreate_wrong18 : ¬Law XsCreate (fun a => return .obj 41) := refutedBy xsCreate_iff tsS tlsqW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
