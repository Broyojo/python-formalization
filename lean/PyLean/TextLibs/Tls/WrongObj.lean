import PyLean.TextLibs.Tls.Obj
import PyLean.TextLibs.Tls.WrongText

/-! Lib/ssl.py, SSLObject and what SSLSocket asks of its _sslobj: wrong functions that the laws of Tls/Obj.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The object of _ssl is 40; the context is 30. -/
def toW (r : List (String × List A) := []) (x : List (String × A) := []) : World := tlW (r ++ [("__new__", [o 9]), ("_wrap_bio", [o 41]), ("read", [.ok (bytesV [1])]), ("write", [.ok (.int 1)]), ("getpeercert", [o 42]), ("get_channel_binding", [o 43]), ("shutdown", [o 44]), ("version", [.ok (st "TLSv1.3")]), ("cipher", [o 45]), ("group", [o 46]), ("pending", [.ok (.int 3)]), ("selected_alpn_protocol", [.ok (st "h2")]),
  ("client_sigalg", [o 51]), ("server_sigalg", [o 52]), ("shared_ciphers", [o 53]), ("compression", [o 54]), ("verify_client_post_handshake", [o 55]),
  ("get_verified_chain", [.ok (V.list [.obj 47, .obj 48])]), ("get_unverified_chain", [.ok (V.list [.obj 47])]), ("public_bytes", [.ok (bytesV [1]), .ok (bytesV [2])]), ("getattr", [o 49])])
  (x ++ [("_sslobj", o 40), ("check_hostname", yes), ("__name__", .ok (st "SSLObject")), ("context", o 30), ("_context", o 31), ("session", o 32), ("session_reused", no), ("server_side", no), ("server_hostname", .ok (st "h")), ("_connected", yes), ("HAS_ALPN", yes), ("__doc__", .ok (st "d")), ("__class__", o 33)])
/-- There is no object of _ssl. -/
def toN (r : List (String × List A) := []) (x : List (String × A) := []) : World := toW r (x ++ [("_sslobj", nn)])
def toC : TlsCheckBy := ⟨.bool false, some (.obj 30), some (st "h"), none⟩
def toM : TlsMakeBy := ⟨.obj 7, .obj 3, .obj 4, none, some (st "h"), none, some (.obj 30)⟩
theorem xoCheck_wrong1 : ¬Law XoCheck (fun a => passL "ValueError" (xoCheck a)) := refutedBy xoCheck_iff ({ toC with host := none }) toW
theorem xoCheck_wrong2 : ¬Law XoCheck (fun a => passL "ValueError" (xoCheck a)) := refutedBy xoCheck_iff ({ toC with side := .bool true }) toW
theorem xoCheck_wrong3 : ¬Law XoCheck (fun a => passL "ValueError" (xoCheck a)) := refutedBy xoCheck_iff ({ toC with side := .bool true, host := none, session := some (.obj 5) }) toW
/-- An empty name is enough. -/
theorem xoCheck_wrong4 : ¬Law XoCheck (fun a => passL "ValueError" (xoCheck a)) := refutedBy xoCheck_iff ({ toC with host := some (st "") }) toW
/-- Only True is a server. -/
theorem xoCheck_wrong5 : ¬Law XoCheck (fun a => xoCheck { a with side := .bool false }) := refutedBy xoCheck_iff ({ toC with side := .int 1 }) toW
theorem xoCheck_wrong6 : ¬Law XoCheck (fun a => xoCheck { a with context := none }) := refutedBy xoCheck_iff toC toW
/-- A falsy session is none. -/
theorem xoCheck_wrong7 : ¬Law XoCheck (fun a => xoCheck { a with session := none }) := refutedBy xoCheck_iff ({ toC with side := .bool true, host := none, session := some (.int 0) }) toW
theorem xoCheck_wrong8 : ¬Law XoCheck (fun a => return .none) := refutedBy xoCheck_iff toC toW
theorem xoNo_wrong1 : ¬Law (XoNo "wrap_bio") (fun a => return .none) := refutedBy (xoNo_iff (by_ := "wrap_bio")) me1 toW
theorem xoNo_wrong2 : ¬Law (XoNo "wrap_bio") (fun a => xoNo "wrap_socket" a) := refutedBy (xoNo_iff (by_ := "wrap_bio")) me1 toW
theorem xoNo_wrong3 : ¬Law (XoNo "wrap_bio") (fun a => seeA "__name__" (.ok (st "SSLSocket")) (xoNo "wrap_bio" a)) := refutedBy (xoNo_iff (by_ := "wrap_bio")) me1 toW
theorem xoNo_wrong4 : ¬Law (XoNo "wrap_socket") (fun a => return .none) := refutedBy (xoNo_iff (by_ := "wrap_socket")) me1 toW
theorem xoNo_wrong5 : ¬Law (XoNo "wrap_socket") (fun a => xoNo "wrap_bio" a) := refutedBy (xoNo_iff (by_ := "wrap_socket")) me1 toW
theorem xoNo_wrong6 : ¬Law (XoNo "wrap_socket") (fun a => seeA "__name__" (.ok (st "SSLSocket")) (xoNo "wrap_socket" a)) := refutedBy (xoNo_iff (by_ := "wrap_socket")) me1 toW
theorem xoMake_wrong1 : ¬Law XoMake (fun a => sk "_wrap_bio" (xoMake a)) := refutedBy xoMake_iff toM toW
theorem xoMake_wrong2 : ¬Law XoMake (fun a => nk "_wrap_bio" (xoMake a)) := refutedBy xoMake_iff toM toW
theorem xoMake_wrong3 : ¬Law XoMake (fun a => ns "_sslobj" (xoMake a)) := refutedBy xoMake_iff toM toW
/-- The object of _ssl -/
theorem xoMake_wrong4 : ¬Law XoMake (fun a => return .obj 41) := refutedBy xoMake_iff toM toW
theorem xoMake_wrong5 : ¬Law XoMake (fun a => xoMake { a with incoming := a.outgoing, outgoing := a.incoming }) := refutedBy xoMake_iff toM toW
theorem xoMake_wrong6 : ¬Law XoMake (fun a => xoMake { a with side := some (.bool true), host := none }) := refutedBy xoMake_iff ({ toM with side := some (.bool false) }) toW
theorem xoMake_wrong7 : ¬Law XoMake (fun a => xoMake { a with session := none }) := refutedBy xoMake_iff ({ toM with session := some (.obj 5) }) toW
theorem xoMake_wrong8 : ¬Law XoMake (fun a => xoMake { a with host := none }) := refutedBy xoMake_iff toM (toW [] [("check_hostname", no)])
theorem xoMake_wrong9 : ¬Law XoMake (fun a => passL "ValueError" (xoMake a)) := refutedBy xoMake_iff ({ toM with host := none }) toW
theorem xoGet_wrong1 : ¬Law (XoGet "context") (fun a => xoGet "session" a) := refutedBy (xoGet_iff (n := "context")) me1 toW
/-- That of self -/
theorem xoGet_wrong2 : ¬Law (XoGet "context") (fun a => rd a "context") := refutedBy (xoGet_iff (n := "context")) me1 toW
theorem xoGet_wrong3 : ¬Law (XoGet "context") (fun a => return .none) := refutedBy (xoGet_iff (n := "context")) me1 toW
theorem xoGet_wrong4 : ¬Law (XoGet "session") (fun a => xoGet "session_reused" a) := refutedBy (xoGet_iff (n := "session")) me1 toW
theorem xoGet_wrong5 : ¬Law (XoGet "session") (fun a => rd a "session") := refutedBy (xoGet_iff (n := "session")) me1 toW
theorem xoGet_wrong6 : ¬Law (XoGet "session") (fun a => return .none) := refutedBy (xoGet_iff (n := "session")) me1 toW
theorem xoGet_wrong7 : ¬Law (XoGet "session_reused") (fun a => xoGet "session" a) := refutedBy (xoGet_iff (n := "session_reused")) me1 toW
theorem xoGet_wrong8 : ¬Law (XoGet "session_reused") (fun a => return .bool true) := refutedBy (xoGet_iff (n := "session_reused")) me1 toW
theorem xoGet_wrong9 : ¬Law (XoGet "session_reused") (fun a => rd a "session_reused") := refutedBy (xoGet_iff (n := "session_reused")) me1 toW
theorem xoGet_wrong10 : ¬Law (XoGet "server_side") (fun a => xoGet "server_hostname" a) := refutedBy (xoGet_iff (n := "server_side")) me1 toW
theorem xoGet_wrong11 : ¬Law (XoGet "server_side") (fun a => return .bool true) := refutedBy (xoGet_iff (n := "server_side")) me1 toW
theorem xoGet_wrong12 : ¬Law (XoGet "server_side") (fun a => rd a "server_side") := refutedBy (xoGet_iff (n := "server_side")) me1 toW
theorem xoGet_wrong13 : ¬Law (XoGet "server_hostname") (fun a => xoGet "server_side" a) := refutedBy (xoGet_iff (n := "server_hostname")) me1 toW
theorem xoGet_wrong14 : ¬Law (XoGet "server_hostname") (fun a => return .none) := refutedBy (xoGet_iff (n := "server_hostname")) me1 toW
theorem xoGet_wrong15 : ¬Law (XoGet "server_hostname") (fun a => rd a "server_hostname") := refutedBy (xoGet_iff (n := "server_hostname")) me1 toW
theorem xoSet_wrong1 : ¬Law (XoSet "context") (fun a => ns "context" (xoSet "context" a)) := refutedBy (xoSet_iff (n := "context")) (me1, V.obj 5) toW
theorem xoSet_wrong2 : ¬Law (XoSet "context") (fun a => xoSet "session" a) := refutedBy (xoSet_iff (n := "context")) (me1, V.obj 5) toW
theorem xoSet_wrong3 : ¬Law (XoSet "context") (fun a => andV a.2 (xoSet "context" a)) := refutedBy (xoSet_iff (n := "context")) (me1, V.obj 5) toW
theorem xoSet_wrong4 : ¬Law (XoSet "session") (fun a => ns "session" (xoSet "session" a)) := refutedBy (xoSet_iff (n := "session")) (me1, V.obj 5) toW
theorem xoSet_wrong5 : ¬Law (XoSet "session") (fun a => xoSet "context" a) := refutedBy (xoSet_iff (n := "session")) (me1, V.obj 5) toW
theorem xoSet_wrong6 : ¬Law (XoSet "session") (fun a => do let _ ← sets a.1 "session" a.2; return .none) := refutedBy (xoSet_iff (n := "session")) (me1, V.obj 5) toW
theorem xoCall_wrong1 : ¬Law (XoCall "selected_alpn_protocol") (fun a => xoCall "cipher" a) := refutedBy (xoCall_iff (n := "selected_alpn_protocol")) me1 toW
theorem xoCall_wrong2 : ¬Law (XoCall "selected_alpn_protocol") (fun a => andV .none (xoCall "selected_alpn_protocol" a)) := refutedBy (xoCall_iff (n := "selected_alpn_protocol")) me1 toW
theorem xoCall_wrong3 : ¬Law (XoCall "selected_alpn_protocol") (fun a => me a "selected_alpn_protocol") := refutedBy (xoCall_iff (n := "selected_alpn_protocol")) me1 toW
theorem xoCall_wrong4 : ¬Law (XoCall "cipher") (fun a => xoCall "group" a) := refutedBy (xoCall_iff (n := "cipher")) me1 toW
theorem xoCall_wrong5 : ¬Law (XoCall "cipher") (fun a => andV .none (xoCall "cipher" a)) := refutedBy (xoCall_iff (n := "cipher")) me1 toW
theorem xoCall_wrong6 : ¬Law (XoCall "cipher") (fun a => me a "cipher") := refutedBy (xoCall_iff (n := "cipher")) me1 toW
theorem xoCall_wrong7 : ¬Law (XoCall "group") (fun a => xoCall "client_sigalg" a) := refutedBy (xoCall_iff (n := "group")) me1 toW
theorem xoCall_wrong8 : ¬Law (XoCall "group") (fun a => andV .none (xoCall "group" a)) := refutedBy (xoCall_iff (n := "group")) me1 toW
theorem xoCall_wrong9 : ¬Law (XoCall "group") (fun a => me a "group") := refutedBy (xoCall_iff (n := "group")) me1 toW
theorem xoCall_wrong10 : ¬Law (XoCall "client_sigalg") (fun a => xoCall "server_sigalg" a) := refutedBy (xoCall_iff (n := "client_sigalg")) me1 toW
theorem xoCall_wrong11 : ¬Law (XoCall "client_sigalg") (fun a => andV .none (xoCall "client_sigalg" a)) := refutedBy (xoCall_iff (n := "client_sigalg")) me1 toW
theorem xoCall_wrong12 : ¬Law (XoCall "client_sigalg") (fun a => me a "client_sigalg") := refutedBy (xoCall_iff (n := "client_sigalg")) me1 toW
theorem xoCall_wrong13 : ¬Law (XoCall "server_sigalg") (fun a => xoCall "shared_ciphers" a) := refutedBy (xoCall_iff (n := "server_sigalg")) me1 toW
theorem xoCall_wrong14 : ¬Law (XoCall "server_sigalg") (fun a => andV .none (xoCall "server_sigalg" a)) := refutedBy (xoCall_iff (n := "server_sigalg")) me1 toW
theorem xoCall_wrong15 : ¬Law (XoCall "server_sigalg") (fun a => me a "server_sigalg") := refutedBy (xoCall_iff (n := "server_sigalg")) me1 toW
theorem xoCall_wrong16 : ¬Law (XoCall "shared_ciphers") (fun a => xoCall "compression" a) := refutedBy (xoCall_iff (n := "shared_ciphers")) me1 toW
theorem xoCall_wrong17 : ¬Law (XoCall "shared_ciphers") (fun a => andV .none (xoCall "shared_ciphers" a)) := refutedBy (xoCall_iff (n := "shared_ciphers")) me1 toW
theorem xoCall_wrong18 : ¬Law (XoCall "shared_ciphers") (fun a => me a "shared_ciphers") := refutedBy (xoCall_iff (n := "shared_ciphers")) me1 toW
theorem xoCall_wrong19 : ¬Law (XoCall "compression") (fun a => xoCall "pending" a) := refutedBy (xoCall_iff (n := "compression")) me1 toW
theorem xoCall_wrong20 : ¬Law (XoCall "compression") (fun a => andV .none (xoCall "compression" a)) := refutedBy (xoCall_iff (n := "compression")) me1 toW
theorem xoCall_wrong21 : ¬Law (XoCall "compression") (fun a => me a "compression") := refutedBy (xoCall_iff (n := "compression")) me1 toW
theorem xoCall_wrong22 : ¬Law (XoCall "pending") (fun a => xoCall "version" a) := refutedBy (xoCall_iff (n := "pending")) me1 toW
theorem xoCall_wrong23 : ¬Law (XoCall "pending") (fun a => andV .none (xoCall "pending" a)) := refutedBy (xoCall_iff (n := "pending")) me1 toW
theorem xoCall_wrong24 : ¬Law (XoCall "pending") (fun a => me a "pending") := refutedBy (xoCall_iff (n := "pending")) me1 toW
theorem xoCall_wrong25 : ¬Law (XoCall "version") (fun a => xoCall "verify_client_post_handshake" a) := refutedBy (xoCall_iff (n := "version")) me1 toW
theorem xoCall_wrong26 : ¬Law (XoCall "version") (fun a => andV .none (xoCall "version" a)) := refutedBy (xoCall_iff (n := "version")) me1 toW
theorem xoCall_wrong27 : ¬Law (XoCall "version") (fun a => me a "version") := refutedBy (xoCall_iff (n := "version")) me1 toW
theorem xoCall_wrong28 : ¬Law (XoCall "verify_client_post_handshake") (fun a => xoCall "shutdown" a) := refutedBy (xoCall_iff (n := "verify_client_post_handshake")) me1 toW
theorem xoCall_wrong29 : ¬Law (XoCall "verify_client_post_handshake") (fun a => andV .none (xoCall "verify_client_post_handshake" a)) := refutedBy (xoCall_iff (n := "verify_client_post_handshake")) me1 toW
theorem xoCall_wrong30 : ¬Law (XoCall "verify_client_post_handshake") (fun a => me a "verify_client_post_handshake") := refutedBy (xoCall_iff (n := "verify_client_post_handshake")) me1 toW
theorem xoCall_wrong31 : ¬Law (XoCall "shutdown") (fun a => xoCall "selected_alpn_protocol" a) := refutedBy (xoCall_iff (n := "shutdown")) me1 toW
theorem xoCall_wrong32 : ¬Law (XoCall "shutdown") (fun a => andV .none (xoCall "shutdown" a)) := refutedBy (xoCall_iff (n := "shutdown")) me1 toW
theorem xoCall_wrong33 : ¬Law (XoCall "shutdown") (fun a => me a "shutdown") := refutedBy (xoCall_iff (n := "shutdown")) me1 toW
theorem xsCall_wrong1 : ¬Law (XsCall "cipher" .none) (fun a => xsCall "group" .none a) := refutedBy (xsCall_iff (n := "cipher") (d := .none)) me1 toW
theorem xsCall_wrong2 : ¬Law (XsCall "cipher" .none) (fun a => xoCall "cipher" a) := refutedBy (xsCall_iff (n := "cipher") (d := .none)) me1 toW
theorem xsCall_wrong3 : ¬Law (XsCall "cipher" .none) (fun a => return .none) := refutedBy (xsCall_iff (n := "cipher") (d := .none)) me1 toW
/-- Without an object of _ssl it is an error. -/
theorem xsCall_wrong4 : ¬Law (XsCall "cipher" .none) (fun a => xoCall "cipher" a) := refutedBy (xsCall_iff (n := "cipher") (d := .none)) me1 toN
theorem xsCall_wrong5 : ¬Law (XsCall "group" .none) (fun a => xsCall "client_sigalg" .none a) := refutedBy (xsCall_iff (n := "group") (d := .none)) me1 toW
theorem xsCall_wrong6 : ¬Law (XsCall "group" .none) (fun a => xoCall "group" a) := refutedBy (xsCall_iff (n := "group") (d := .none)) me1 toW
theorem xsCall_wrong7 : ¬Law (XsCall "group" .none) (fun a => return .none) := refutedBy (xsCall_iff (n := "group") (d := .none)) me1 toW
/-- Without an object of _ssl it is an error. -/
theorem xsCall_wrong8 : ¬Law (XsCall "group" .none) (fun a => xoCall "group" a) := refutedBy (xsCall_iff (n := "group") (d := .none)) me1 toN
theorem xsCall_wrong9 : ¬Law (XsCall "client_sigalg" .none) (fun a => xsCall "server_sigalg" .none a) := refutedBy (xsCall_iff (n := "client_sigalg") (d := .none)) me1 toW
theorem xsCall_wrong10 : ¬Law (XsCall "client_sigalg" .none) (fun a => xoCall "client_sigalg" a) := refutedBy (xsCall_iff (n := "client_sigalg") (d := .none)) me1 toW
theorem xsCall_wrong11 : ¬Law (XsCall "client_sigalg" .none) (fun a => return .none) := refutedBy (xsCall_iff (n := "client_sigalg") (d := .none)) me1 toW
/-- Without an object of _ssl it is an error. -/
theorem xsCall_wrong12 : ¬Law (XsCall "client_sigalg" .none) (fun a => xoCall "client_sigalg" a) := refutedBy (xsCall_iff (n := "client_sigalg") (d := .none)) me1 toN
theorem xsCall_wrong13 : ¬Law (XsCall "server_sigalg" .none) (fun a => xsCall "shared_ciphers" .none a) := refutedBy (xsCall_iff (n := "server_sigalg") (d := .none)) me1 toW
theorem xsCall_wrong14 : ¬Law (XsCall "server_sigalg" .none) (fun a => xoCall "server_sigalg" a) := refutedBy (xsCall_iff (n := "server_sigalg") (d := .none)) me1 toW
theorem xsCall_wrong15 : ¬Law (XsCall "server_sigalg" .none) (fun a => return .none) := refutedBy (xsCall_iff (n := "server_sigalg") (d := .none)) me1 toW
/-- Without an object of _ssl it is an error. -/
theorem xsCall_wrong16 : ¬Law (XsCall "server_sigalg" .none) (fun a => xoCall "server_sigalg" a) := refutedBy (xsCall_iff (n := "server_sigalg") (d := .none)) me1 toN
theorem xsCall_wrong17 : ¬Law (XsCall "shared_ciphers" .none) (fun a => xsCall "compression" .none a) := refutedBy (xsCall_iff (n := "shared_ciphers") (d := .none)) me1 toW
theorem xsCall_wrong18 : ¬Law (XsCall "shared_ciphers" .none) (fun a => xoCall "shared_ciphers" a) := refutedBy (xsCall_iff (n := "shared_ciphers") (d := .none)) me1 toW
theorem xsCall_wrong19 : ¬Law (XsCall "shared_ciphers" .none) (fun a => return .none) := refutedBy (xsCall_iff (n := "shared_ciphers") (d := .none)) me1 toW
/-- Without an object of _ssl it is an error. -/
theorem xsCall_wrong20 : ¬Law (XsCall "shared_ciphers" .none) (fun a => xoCall "shared_ciphers" a) := refutedBy (xsCall_iff (n := "shared_ciphers") (d := .none)) me1 toN
theorem xsCall_wrong21 : ¬Law (XsCall "compression" .none) (fun a => xsCall "cipher" .none a) := refutedBy (xsCall_iff (n := "compression") (d := .none)) me1 toW
theorem xsCall_wrong22 : ¬Law (XsCall "compression" .none) (fun a => xoCall "compression" a) := refutedBy (xsCall_iff (n := "compression") (d := .none)) me1 toW
theorem xsCall_wrong23 : ¬Law (XsCall "compression" .none) (fun a => return .none) := refutedBy (xsCall_iff (n := "compression") (d := .none)) me1 toW
/-- Without an object of _ssl it is an error. -/
theorem xsCall_wrong24 : ¬Law (XsCall "compression" .none) (fun a => xoCall "compression" a) := refutedBy (xsCall_iff (n := "compression") (d := .none)) me1 toN
theorem xsCall_wrong25 : ¬Law (XsCall "pending" (.int 0)) (fun a => xsCall "group" (.int 0) a) := refutedBy (xsCall_iff (n := "pending") (d := (.int 0))) me1 toW
theorem xsCall_wrong26 : ¬Law (XsCall "pending" (.int 0)) (fun a => xoCall "pending" a) := refutedBy (xsCall_iff (n := "pending") (d := (.int 0))) me1 toW
theorem xsCall_wrong27 : ¬Law (XsCall "pending" (.int 0)) (fun a => return (.int 0)) := refutedBy (xsCall_iff (n := "pending") (d := (.int 0))) me1 toW
theorem xsCall_wrong28 : ¬Law (XsCall "pending" (.int 0)) (fun a => xsCall "pending" .none a) := refutedBy (xsCall_iff (n := "pending") (d := (.int 0))) me1 toN
theorem xsGet_wrong1 : ¬Law (XsGet "session") (fun a => xsGet "session_reused" a) := refutedBy (xsGet_iff (n := "session")) me1 toW
theorem xsGet_wrong2 : ¬Law (XsGet "session") (fun a => return .none) := refutedBy (xsGet_iff (n := "session")) me1 toW
theorem xsGet_wrong3 : ¬Law (XsGet "session") (fun a => xoGet "session" a) := refutedBy (xsGet_iff (n := "session")) me1 toN
theorem xsGet_wrong4 : ¬Law (XsGet "session_reused") (fun a => xsGet "session" a) := refutedBy (xsGet_iff (n := "session_reused")) me1 toW
theorem xsGet_wrong5 : ¬Law (XsGet "session_reused") (fun a => return .none) := refutedBy (xsGet_iff (n := "session_reused")) me1 toW
theorem xsGet_wrong6 : ¬Law (XsGet "session_reused") (fun a => xoGet "session_reused" a) := refutedBy (xsGet_iff (n := "session_reused")) me1 toN
theorem xoRead_wrong1 : ¬Law XoRead (fun a => xoRead (a.1, some (.int 1025), a.2.2)) := refutedBy xoRead_iff (me1, none, none) toW
theorem xoRead_wrong2 : ¬Law XoRead (fun a => xoRead (a.1, none, a.2.2)) := refutedBy xoRead_iff (me1, some (.int 5), none) toW
/-- The buffer is dropped. -/
theorem xoRead_wrong3 : ¬Law XoRead (fun a => xoRead (a.1, a.2.1, none)) := refutedBy xoRead_iff (me1, none, some (.obj 5)) toW
theorem xoRead_wrong4 : ¬Law XoRead (fun a => xoRead (a.1, a.2.1, some (dflt a.2.2 (.obj 5)))) := refutedBy xoRead_iff (me1, none, none) toW
theorem xoRead_wrong5 : ¬Law XoRead (fun a => return bytesV [1]) := refutedBy xoRead_iff (me1, none, none) toW
/-- None is given on as the buffer. -/
theorem xoRead_wrong6 : ¬Law XoRead (fun a => do let q ← rd a.1 "_sslobj"; me q "read" [dflt a.2.1 (.int 1024), dflt a.2.2 .none]) := refutedBy xoRead_iff (me1, none, none) toW
theorem xoWrite_wrong1 : ¬Law XoWrite (fun a => argM "write" (fun _ => []) (xoWrite a)) := refutedBy xoWrite_iff (me1, bytesV [1]) toW
theorem xoWrite_wrong2 : ¬Law XoWrite (fun a => andV .none (xoWrite a)) := refutedBy xoWrite_iff (me1, bytesV [1]) toW
theorem xoWrite_wrong3 : ¬Law XoWrite (fun a => me a.1 "write" [a.2]) := refutedBy xoWrite_iff (me1, bytesV [1]) toW
theorem xoCert_wrong1 : ¬Law XoCert (fun a => xoCert (a.1, some (.bool true))) := refutedBy xoCert_iff (me1, none) toW
theorem xoCert_wrong2 : ¬Law XoCert (fun a => argM "getpeercert" (fun _ => []) (xoCert a)) := refutedBy xoCert_iff (me1, none) toW
theorem xoCert_wrong3 : ¬Law XoCert (fun a => xoCert (a.1, none)) := refutedBy xoCert_iff (me1, some (.bool true)) toW
theorem xoBinding_wrong1 : ¬Law XoBinding (fun a => xoBinding (a.1, some (st "tls-server-end-point"))) := refutedBy xoBinding_iff (me1, none) toW
theorem xoBinding_wrong2 : ¬Law XoBinding (fun a => argM "get_channel_binding" (fun _ => []) (xoBinding a)) := refutedBy xoBinding_iff (me1, none) toW
theorem xoBinding_wrong3 : ¬Law XoBinding (fun a => xoBinding (a.1, none)) := refutedBy xoBinding_iff (me1, some (st "x")) toW
theorem xoChain_wrong1 : ¬Law (XoChain "get_verified_chain") (fun a => xoChain "get_unverified_chain" a) := refutedBy (xoChain_iff (n := "get_verified_chain")) me1 toW
/-- ENCODING_PEM -/
theorem xoChain_wrong2 : ¬Law (XoChain "get_verified_chain") (fun a => argM "public_bytes" (fun _ => [.int 1]) (xoChain "get_verified_chain" a)) := refutedBy (xoChain_iff (n := "get_verified_chain")) me1 toW
/-- None stays None. -/
theorem xoChain_wrong3 : ¬Law (XoChain "get_verified_chain") (fun a => return .none) := refutedBy (xoChain_iff (n := "get_verified_chain")) me1 (toW [("get_verified_chain", [nn])])
theorem xoChain_wrong4 : ¬Law (XoChain "get_verified_chain") (fun a => me (.obj 40) "get_verified_chain") := refutedBy (xoChain_iff (n := "get_verified_chain")) me1 toW
/-- Only the first -/
theorem xoChain_wrong5 : ¬Law (XoChain "get_verified_chain") (fun a => hear "get_verified_chain" (.ok (V.list [.obj 47])) (xoChain "get_verified_chain" a)) := refutedBy (xoChain_iff (n := "get_verified_chain")) me1 toW
theorem xoChain_wrong6 : ¬Law (XoChain "get_unverified_chain") (fun a => xoChain "get_verified_chain" a) := refutedBy (xoChain_iff (n := "get_unverified_chain")) me1 toW
theorem xoChain_wrong7 : ¬Law (XoChain "get_unverified_chain") (fun a => argM "public_bytes" (fun _ => [.int 1]) (xoChain "get_unverified_chain" a)) := refutedBy (xoChain_iff (n := "get_unverified_chain")) me1 toW
theorem xoChain_wrong8 : ¬Law (XoChain "get_unverified_chain") (fun a => return .none) := refutedBy (xoChain_iff (n := "get_unverified_chain")) me1 (toW [("get_unverified_chain", [nn])])
theorem xoChain_wrong9 : ¬Law (XoChain "get_unverified_chain") (fun a => me (.obj 40) "get_unverified_chain") := refutedBy (xoChain_iff (n := "get_unverified_chain")) me1 toW
theorem xoNpn_wrong1 : ¬Law XoNpn (fun a => sk "warnings.warn" (xoNpn a)) := refutedBy xoNpn_iff me1 toW
theorem xoNpn_wrong2 : ¬Law XoNpn (fun a => nk "warnings.warn" (xoNpn a)) := refutedBy xoNpn_iff me1 toW
theorem xoNpn_wrong3 : ¬Law XoNpn (fun a => argF "warnings.warn" (fun l => l.take 1) (xoNpn a)) := refutedBy xoNpn_iff me1 toW
theorem xoNpn_wrong4 : ¬Law XoNpn (fun a => xoCall "selected_npn_protocol" a) := refutedBy xoNpn_iff me1 toW
theorem xoShake_wrong1 : ¬Law XoShake (fun a => xoCall "do_handshake" a) := refutedBy xoShake_iff me1 (toW [("do_handshake", [o 5])])
theorem xoShake_wrong2 : ¬Law XoShake (fun a => sk "do_handshake" (xoShake a)) := refutedBy xoShake_iff me1 toW
theorem xoShake_wrong3 : ¬Law XoShake (fun a => me a "do_handshake") := refutedBy xoShake_iff me1 toW
theorem xoDoc_wrong1 : ¬Law XoDoc (fun a => ns "__doc__" (xoDoc a)) := refutedBy xoDoc_iff (V.obj 5) toW
theorem xoDoc_wrong2 : ¬Law XoDoc (fun a => return .none) := refutedBy xoDoc_iff (V.obj 5) toW
theorem xoDoc_wrong3 : ¬Law XoDoc (fun a => argF "getattr" (fun l => match l with | [x, n] => if x = cls "SSLObject" then [cls "SSLSocket", n] else [x, n] | l => l) (xoDoc a)) := refutedBy xoDoc_iff (V.obj 5) toW
theorem xoDoc_wrong4 : ¬Law XoDoc (fun a => setTo "__doc__" .none (xoDoc a)) := refutedBy xoDoc_iff (V.obj 5) toW
theorem xsContext_wrong1 : ¬Law XsContext (fun a => rd a "context") := refutedBy xsContext_iff me1 toW
/-- That of the object of _ssl -/
theorem xsContext_wrong2 : ¬Law XsContext (fun a => xoGet "context" a) := refutedBy xsContext_iff me1 toW
theorem xsContext_wrong3 : ¬Law XsContext (fun a => return .none) := refutedBy xsContext_iff me1 toW
theorem xsSetContext_wrong1 : ¬Law XsSetContext (fun a => ns "_context" (xsSetContext a)) := refutedBy xsSetContext_iff (me1, V.obj 5) toW
/-- The handshake goes on with the old one. -/
theorem xsSetContext_wrong2 : ¬Law XsSetContext (fun a => ns "context" (xsSetContext a)) := refutedBy xsSetContext_iff (me1, V.obj 5) toW
/-- None as _sslobj is passed over. -/
theorem xsSetContext_wrong3 : ¬Law XsSetContext (fun a => passL "AttributeError" (xsSetContext a)) := refutedBy xsSetContext_iff (me1, V.obj 5) toN
theorem xsSetContext_wrong4 : ¬Law XsSetContext (fun a => andV a.2 (xsSetContext a)) := refutedBy xsSetContext_iff (me1, V.obj 5) toW
theorem xsSetSession_wrong1 : ¬Law XsSetSession (fun a => ns "_session" (xsSetSession a)) := refutedBy xsSetSession_iff (me1, V.obj 5) toW
theorem xsSetSession_wrong2 : ¬Law XsSetSession (fun a => ns "session" (xsSetSession a)) := refutedBy xsSetSession_iff (me1, V.obj 5) toW
theorem xsSetSession_wrong3 : ¬Law XsSetSession (fun a => do let _ ← sets a.1 "_session" a.2; xoSet "session" a) := refutedBy xsSetSession_iff (me1, V.obj 5) toN
theorem xsSetSession_wrong4 : ¬Law XsSetSession (fun a => andV a.2 (xsSetSession a)) := refutedBy xsSetSession_iff (me1, V.obj 5) toW
theorem xsDup_wrong1 : ¬Law XsDup (fun a => return .none) := refutedBy xsDup_iff me1 toW
theorem xsDup_wrong2 : ¬Law XsDup (fun a => seeA "__name__" (.ok (st "SSLSocket")) (xsDup a)) := refutedBy xsDup_iff me1 toW
theorem xsDup_wrong3 : ¬Law XsDup (fun a => fail (builtinX "NotImplementedError" ["RuntimeError"] [])) := refutedBy xsDup_iff me1 toW
theorem xsPass_wrong1 : ¬Law XsPass (fun a => return .bool true) := refutedBy xsPass_iff (me1, none) toW
theorem xsPass_wrong2 : ¬Law XsPass (fun a => do let _ ← rd a.1 "_closed"; return .none) := refutedBy xsPass_iff (me1, none) toW
theorem xsPass_wrong3 : ¬Law XsPass (fun a => fail (valueE "closed")) := refutedBy xsPass_iff (me1, none) toW
theorem xsLinked_wrong1 : ¬Law XsLinked (fun a => do let _ ← me a "getpeername"; return .none) := refutedBy xsLinked_iff me1 toW
theorem xsLinked_wrong2 : ¬Law XsLinked (fun a => sk "getpeername" (xsLinked a)) := refutedBy xsLinked_iff me1 (toW [] [("_connected", no)])
theorem xsLinked_wrong3 : ¬Law XsLinked (fun a => me a "getpeername") := refutedBy xsLinked_iff me1 (toW [("getpeername", [o 5])] [("_connected", no)])
theorem xsLinked_wrong4 : ¬Law XsLinked (fun a => passL "OSError" (xsLinked a)) := refutedBy xsLinked_iff me1 (toW [("getpeername", [ose])] [("_connected", no)])
theorem xsWrite_wrong1 : ¬Law XsWrite (fun a => sk "_checkClosed" (xsWrite a)) := refutedBy xsWrite_iff (me1, bytesV [1]) toW
theorem xsWrite_wrong2 : ¬Law XsWrite (fun a => xoWrite a) := refutedBy xsWrite_iff (me1, bytesV [1]) toW
theorem xsWrite_wrong3 : ¬Law XsWrite (fun a => passL "ValueError" (xsWrite a)) := refutedBy xsWrite_iff (me1, bytesV [1]) toN
theorem xsWrite_wrong4 : ¬Law XsWrite (fun a => argM "write" (fun _ => []) (xsWrite a)) := refutedBy xsWrite_iff (me1, bytesV [1]) toW
theorem xsWrite_wrong5 : ¬Law XsWrite (fun a => fail (valueE "Read on closed or unwrapped SSL socket.")) := refutedBy xsWrite_iff (me1, bytesV [1]) toN
theorem xsCert_wrong1 : ¬Law XsCert (fun a => xoCert a) := refutedBy xsCert_iff (me1, none) toW
theorem xsCert_wrong2 : ¬Law XsCert (fun a => sk "_check_connected" (xsCert a)) := refutedBy xsCert_iff (me1, none) toW
theorem xsCert_wrong3 : ¬Law XsCert (fun a => xsCert (a.1, some (.bool true))) := refutedBy xsCert_iff (me1, none) toW
theorem xsCert_wrong4 : ¬Law XsCert (fun a => xsCert (a.1, none)) := refutedBy xsCert_iff (me1, some (.bool true)) toW
theorem xsNpn_wrong1 : ¬Law XsNpn (fun a => xoNpn a) := refutedBy xsNpn_iff me1 toW
theorem xsNpn_wrong2 : ¬Law XsNpn (fun a => sk "warnings.warn" (xsNpn a)) := refutedBy xsNpn_iff me1 toW
theorem xsNpn_wrong3 : ¬Law XsNpn (fun a => sk "_checkClosed" (xsNpn a)) := refutedBy xsNpn_iff me1 toW
theorem xsNpn_wrong4 : ¬Law XsNpn (fun a => nk "warnings.warn" (xsNpn a)) := refutedBy xsNpn_iff me1 toW
theorem xsAlpn_wrong1 : ¬Law XsAlpn (fun a => xoCall "selected_alpn_protocol" a) := refutedBy xsAlpn_iff me1 toW
theorem xsAlpn_wrong2 : ¬Law XsAlpn (fun a => xsCall "selected_alpn_protocol" .none a) := refutedBy xsAlpn_iff me1 toW
theorem xsAlpn_wrong3 : ¬Law XsAlpn (fun a => xsCall "selected_alpn_protocol" .none a) := refutedBy xsAlpn_iff me1 (toW [] [("HAS_ALPN", no)])
theorem xsAlpn_wrong4 : ¬Law XsAlpn (fun a => return .none) := refutedBy xsAlpn_iff me1 toW
theorem xsVersion_wrong1 : ¬Law XsVersion (fun a => xsCall "version" .none a) := refutedBy xsVersion_iff me1 toW
theorem xsVersion_wrong2 : ¬Law XsVersion (fun a => xoCall "version" a) := refutedBy xsVersion_iff me1 toN
theorem xsVersion_wrong3 : ¬Law XsVersion (fun a => return .none) := refutedBy xsVersion_iff me1 toW
theorem xsVersion_wrong4 : ¬Law XsVersion (fun a => do let q ← rd a "_sslobj"; if q = .none then return .none else xoCall "cipher" a) := refutedBy xsVersion_iff me1 toW
theorem xsUnwrap_wrong1 : ¬Law XsUnwrap (fun a => ns "_sslobj" (xsUnwrap a)) := refutedBy xsUnwrap_iff me1 toW
theorem xsUnwrap_wrong2 : ¬Law XsUnwrap (fun a => andV .none (xsUnwrap a)) := refutedBy xsUnwrap_iff me1 toW
theorem xsUnwrap_wrong3 : ¬Law XsUnwrap (fun a => return .none) := refutedBy xsUnwrap_iff me1 toN
theorem xsUnwrap_wrong4 : ¬Law XsUnwrap (fun a => do let q ← rd a "_sslobj"; me q "shutdown") := refutedBy xsUnwrap_iff me1 toW
theorem xsUnwrap_wrong5 : ¬Law XsUnwrap (fun a => xsShut (a, .int 2)) := refutedBy xsUnwrap_iff me1 toW
theorem xsPost_wrong1 : ¬Law XsPost (fun a => return .none) := refutedBy xsPost_iff me1 toW
theorem xsPost_wrong2 : ¬Law XsPost (fun a => passL "ValueError" (xsPost a)) := refutedBy xsPost_iff me1 toN
theorem xsPost_wrong3 : ¬Law XsPost (fun a => xoCall "verify_client_post_handshake" a) := refutedBy xsPost_iff me1 toN
theorem xsPost_wrong4 : ¬Law XsPost (fun a => xsUnwrap a) := refutedBy xsPost_iff me1 toW
/-- What follows is sent with TLS. -/
theorem xsShut_wrong1 : ¬Law XsShut (fun a => ns "_sslobj" (xsShut a)) := refutedBy xsShut_iff (me1, V.int 2) toW
theorem xsShut_wrong2 : ¬Law XsShut (fun a => argF "socket.shutdown" (fun l => l.take 1) (xsShut a)) := refutedBy xsShut_iff (me1, V.int 2) toW
theorem xsShut_wrong3 : ¬Law XsShut (fun a => sk "_checkClosed" (xsShut a)) := refutedBy xsShut_iff (me1, V.int 2) toW
theorem xsShut_wrong4 : ¬Law XsShut (fun a => fn "socket.shutdown" [a.1, a.2]) := refutedBy xsShut_iff (me1, V.int 2) (toW [("socket.shutdown", [o 5])])
theorem xsClose_wrong1 : ¬Law XsClose (fun a => ns "_sslobj" (xsClose a)) := refutedBy xsClose_iff me1 toW
theorem xsClose_wrong2 : ¬Law XsClose (fun a => sk "socket._real_close" (xsClose a)) := refutedBy xsClose_iff me1 toW
theorem xsClose_wrong3 : ¬Law XsClose (fun a => fn "socket._real_close" [a]) := refutedBy xsClose_iff me1 (toW [("socket._real_close", [o 5])])
theorem xsBinding_wrong1 : ¬Law XsBinding (fun a => xoBinding a) := refutedBy xsBinding_iff (me1, none) toN
theorem xsBinding_wrong2 : ¬Law XsBinding (fun a => passL "ValueError" (xsBinding a)) := refutedBy xsBinding_iff (me1, some (st "x")) toN
theorem xsBinding_wrong3 : ¬Law XsBinding (fun a => xsBinding (a.1, some (st "tls-exporter"))) := refutedBy xsBinding_iff (me1, none) toW
theorem xsBinding_wrong4 : ¬Law XsBinding (fun a => return .none) := refutedBy xsBinding_iff (me1, none) toW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
