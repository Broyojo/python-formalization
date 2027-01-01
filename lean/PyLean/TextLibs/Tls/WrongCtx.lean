import PyLean.TextLibs.Tls.Ctx
import PyLean.TextLibs.Tls.WrongText

/-! Lib/ssl.py, SSLContext and the functions that make one: wrong functions that the laws of Tls/Ctx.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def tkW (r : List (String × List A) := []) (x : List (String × A) := []) : World := tlW (r ++ [("_SSLContext.__new__", [o 9]), ("str.encode", [.ok (bytesV (cs "h"))]), ("_create", [o 8]), ("_encode_hostname", [.ok (st "h")]), ("isinstance", [yes]), ("callable", [yes]), ("hasattr", [yes]), ("SSLContext", [o 30]), ("==", [yes]), ("os.environ.get", [.ok (st "/k")]),
  ("TLSVersion", [o 91]), ("Options", [o 92]), ("_SSLMethod", [o 93]), ("VerifyFlags", [o 94]), ("VerifyMode", [o 95]), ("_TLSContentType", [.ok (.int 22)]), ("_TLSMessageType", [o 96]), ("_TLSAlertType", [o 97]), ("enum_certificates", [.ok (V.list [V.list [bytesV [1], st "x509_asn", .bool true], V.list [bytesV [2], st "pkcs_7_asn", .bool true]])]),
  ("_create_stdlib_context", [o 30]), ("create_connection", [o 31]), ("with", [o 32, o 33]), ("wrap_socket", [o 34]), ("getpeercert", [.ok (bytesV [65])]), ("_SSLContext.verify_mode.__get__", [.ok (.int 2)]), ("_SSLContext._msg_callback.__get__", [o 35])])
  (x ++ [("sslsocket_class", o 7), ("sslobject_class", o 6), ("platform", .ok (st "linux")), ("_windows_cert_stores", .ok (V.list [st "CA", st "ROOT"])), ("options", .ok (.int 33554435)), ("_host_flags", .ok (.int 4)), ("user_function", o 36), ("verify_flags", .ok (.int 0)), ("verify_mode", .ok (.int 2)), ("ignore_environment", no), ("oid", .ok (st "1.2"))])
def tcS : TlsWrapBy := ⟨me1, .obj 5, none, none, none, none, none⟩
def tcB : TlsBioBy := ⟨me1, .obj 4, .obj 5, none, none, none⟩
def tcH : TlsShimBy := ⟨me1, .obj 3, .obj 4, st "é", .obj 5⟩
def tcC : TlsStoreBy := ⟨me1, st "CA", .obj 50⟩
def tcM : TlsMsgBy := ⟨.obj 3, .obj 4, st "read", .int 772, .int 22, .int 1, bytesV [1]⟩
def tcD : TlsDefaultBy := ⟨none, none, none, none⟩
def tcL : TlsLooseBy := ⟨none, none, none, none, none, none, none, none, none⟩
def tcP : TlsPeerBy := ⟨V.list [st "h", .int 443], none, none, none⟩
/-- PROTOCOL_TLS_CLIENT is the default. -/
theorem xcNew_wrong1 : ¬Law XcNew (fun a => xcNew (a.1, some (.int 16))) := refutedBy xcNew_iff (me1, none) tkW
theorem xcNew_wrong2 : ¬Law XcNew (fun a => sk "warnings.warn" (xcNew a)) := refutedBy xcNew_iff (me1, none) tkW
theorem xcNew_wrong3 : ¬Law XcNew (fun a => nk "warnings.warn" (xcNew a)) := refutedBy xcNew_iff (me1, none) tkW
theorem xcNew_wrong4 : ¬Law XcNew (fun a => argF "warnings.warn" (fun _ => [st "x"]) (xcNew a)) := refutedBy xcNew_iff (me1, none) tkW
theorem xcNew_wrong5 : ¬Law XcNew (fun a => return .none) := refutedBy xcNew_iff (me1, none) tkW
theorem xcNew_wrong6 : ¬Law XcNew (fun a => argF "_SSLContext.__new__" (fun l => l.take 1) (xcNew a)) := refutedBy xcNew_iff (me1, none) tkW
/-- The protocol is dropped. -/
theorem xcNew_wrong7 : ¬Law XcNew (fun a => xcNew (a.1, none)) := refutedBy xcNew_iff (me1, some (.int 17)) tkW
theorem xcHost_wrong1 : ¬Law XcHost (fun a => return a.2) := refutedBy xcHost_iff (me1, st "é") tkW
theorem xcHost_wrong2 : ¬Law XcHost (fun a => argF "str.encode" (fun l => l.take 1 ++ [st "ascii"]) (xcHost a)) := refutedBy xcHost_iff (me1, st "é") tkW
theorem xcHost_wrong3 : ¬Law XcHost (fun a => hear "str.encode" (.ok (bytesV (cs "g"))) (xcHost a)) := refutedBy xcHost_iff (me1, st "é") tkW
/-- The bytes are given. -/
theorem xcHost_wrong4 : ¬Law XcHost (fun a => fn "str.encode" [a.2, st "idna"]) := refutedBy xcHost_iff (me1, st "é") tkW
theorem xcHost_wrong5 : ¬Law XcHost (fun a => passL "UnicodeDecodeError" (xcHost a)) := refutedBy xcHost_iff (me1, bytesV [233]) tkW
theorem xcHost_wrong6 : ¬Law XcHost (fun a => return st "") := refutedBy xcHost_iff (me1, V.none) tkW
theorem xcWrap_wrong1 : ¬Law XcWrap (fun a => xcWrap { a with side := some (.bool true) }) := refutedBy xcWrap_iff tcS tkW
theorem xcWrap_wrong2 : ¬Law XcWrap (fun a => xcWrap { a with hello := some (.bool false) }) := refutedBy xcWrap_iff tcS tkW
theorem xcWrap_wrong3 : ¬Law XcWrap (fun a => xcWrap { a with ragged := some (.bool false) }) := refutedBy xcWrap_iff tcS tkW
theorem xcWrap_wrong4 : ¬Law XcWrap (fun a => xcWrap { a with host := none }) := refutedBy xcWrap_iff ({ tcS with host := some (st "h") }) tkW
theorem xcWrap_wrong5 : ¬Law XcWrap (fun a => xcWrap { a with session := none }) := refutedBy xcWrap_iff ({ tcS with session := some (.obj 9) }) tkW
theorem xcWrap_wrong6 : ¬Law XcWrap (fun a => asA "sslsocket_class" "sslobject_class" (xcWrap a)) := refutedBy xcWrap_iff tcS tkW
theorem xcWrap_wrong7 : ¬Law XcWrap (fun a => argK "_create" (fun k => k.filter fun p => decide (p.1 ≠ cs "context")) (xcWrap a)) := refutedBy xcWrap_iff tcS tkW
theorem xcWrap_wrong8 : ¬Law XcWrap (fun a => andV a.sock (xcWrap a)) := refutedBy xcWrap_iff tcS tkW
theorem xcWrap_wrong9 : ¬Law XcWrap (fun a => xcWrap { a with side := a.hello, hello := a.side }) := refutedBy xcWrap_iff ({ tcS with side := some (.int 0) }) tkW
theorem xcBio_wrong1 : ¬Law XcBio (fun a => xcBio { a with side := some (.bool true) }) := refutedBy xcBio_iff tcB tkW
/-- The two buffers are exchanged. -/
theorem xcBio_wrong2 : ¬Law XcBio (fun a => xcBio { a with incoming := a.outgoing, outgoing := a.incoming }) := refutedBy xcBio_iff tcB tkW
theorem xcBio_wrong3 : ¬Law XcBio (fun a => sk "_encode_hostname" (xcBio a)) := refutedBy xcBio_iff tcB tkW
theorem xcBio_wrong4 : ¬Law XcBio (fun a => hear "_encode_hostname" (.ok (st "é")) (xcBio a)) := refutedBy xcBio_iff tcB tkW
theorem xcBio_wrong5 : ¬Law XcBio (fun a => xcBio { a with host := none }) := refutedBy xcBio_iff ({ tcB with host := some (st "h") }) tkW
theorem xcBio_wrong6 : ¬Law XcBio (fun a => xcBio { a with session := none }) := refutedBy xcBio_iff ({ tcB with session := some (.obj 9) }) tkW
theorem xcBio_wrong7 : ¬Law XcBio (fun a => asA "sslobject_class" "sslsocket_class" (xcBio a)) := refutedBy xcBio_iff tcB tkW
theorem xcBio_wrong8 : ¬Law XcBio (fun a => argK "_create" (fun k => k.filter fun p => decide (p.1 ≠ cs "context")) (xcBio a)) := refutedBy xcBio_iff tcB tkW
theorem xcNpn_wrong1 : ¬Law XcNpn (fun a => sk "warnings.warn" (xcNpn a)) := refutedBy xcNpn_iff (me1, V.list [st "h2", st "a"]) tkW
theorem xcNpn_wrong2 : ¬Law XcNpn (fun a => nk "warnings.warn" (xcNpn a)) := refutedBy xcNpn_iff (me1, V.list [st "h2", st "a"]) tkW
theorem xcNpn_wrong3 : ¬Law XcNpn (fun a => sk "_set_npn_protocols" (xcNpn a)) := refutedBy xcNpn_iff (me1, V.list [st "h2", st "a"]) tkW
/-- Without the lengths -/
theorem xcNpn_wrong4 : ¬Law XcNpn (fun a => argM "_set_npn_protocols" (fun _ => [tlsArray (cs "h2a")]) (xcNpn a)) := refutedBy xcNpn_iff (me1, V.list [st "h2", st "a"]) tkW
/-- Bytes, no bytearray -/
theorem xcNpn_wrong5 : ¬Law XcNpn (fun a => argM "_set_npn_protocols" (fun _ => [bytesV (2 :: cs "h2" ++ (1 :: cs "a"))]) (xcNpn a)) := refutedBy xcNpn_iff (me1, V.list [st "h2", st "a"]) tkW
theorem xcNpn_wrong6 : ¬Law XcNpn (fun a => passL "SSLError" (xcNpn a)) := refutedBy xcNpn_iff (me1, V.list [st ""]) tkW
theorem xcNpn_wrong7 : ¬Law XcNpn (fun a => passL "TypeError" (xcNpn a)) := refutedBy xcNpn_iff (me1, V.list [bytesV [104]]) tkW
theorem xcNpn_wrong8 : ¬Law XcNpn (fun a => xcAlpn a) := refutedBy xcNpn_iff (me1, V.list [st "h2", st "a"]) tkW
theorem xcAlpn_wrong1 : ¬Law XcAlpn (fun a => sk "_set_alpn_protocols" (xcAlpn a)) := refutedBy xcAlpn_iff (me1, V.list [st "h2", st "a"]) tkW
theorem xcAlpn_wrong2 : ¬Law XcAlpn (fun a => argM "_set_alpn_protocols" (fun _ => [tlsArray (cs "h2a")]) (xcAlpn a)) := refutedBy xcAlpn_iff (me1, V.list [st "h2", st "a"]) tkW
/-- In the other order -/
theorem xcAlpn_wrong3 : ¬Law XcAlpn (fun a => argM "_set_alpn_protocols" (fun _ => [tlsArray (1 :: cs "a" ++ (2 :: cs "h2"))]) (xcAlpn a)) := refutedBy xcAlpn_iff (me1, V.list [st "h2", st "a"]) tkW
/-- An empty name is passed over. -/
theorem xcAlpn_wrong4 : ¬Law XcAlpn (fun a => passL "SSLError" (xcAlpn a)) := refutedBy xcAlpn_iff (me1, V.list [st ""]) tkW
/-- One of 256 bytes too -/
theorem xcAlpn_wrong5 : ¬Law XcAlpn (fun a => passL "SSLError" (xcAlpn a)) := refutedBy xcAlpn_iff (me1, V.list [.str (List.replicate 256 97)]) tkW
theorem xcAlpn_wrong6 : ¬Law XcAlpn (fun a => passL "TypeError" (xcAlpn a)) := refutedBy xcAlpn_iff (me1, V.list [bytesV [104]]) tkW
theorem xcAlpn_wrong7 : ¬Law XcAlpn (fun a => passL "UnicodeEncodeError" (xcAlpn a)) := refutedBy xcAlpn_iff (me1, V.list [st "é"]) tkW
/-- The look-alike text -/
theorem xcAlpn_wrong8 : ¬Law XcAlpn (fun a => do let v ← passL "SSLError" (xcAlpn a); if v = .none then fail (tlsX (cs "'NPN protocols must be 1 to 255 in length'")) else return v) := refutedBy xcAlpn_iff (me1, V.list [st ""]) tkW
theorem xcAlpn_wrong9 : ¬Law XcAlpn (fun a => xcNpn a) := refutedBy xcAlpn_iff (me1, V.list [st "h2", st "a"]) tkW
theorem xcName_wrong1 : ¬Law XcName (fun a => ns "sni_callback" (xcName a)) := refutedBy xcName_iff (me1, V.obj 5) tkW
/-- The callback itself, which gets the encoded name -/
theorem xcName_wrong2 : ¬Law XcName (fun a => setTo "sni_callback" (.obj 5) (xcName a)) := refutedBy xcName_iff (me1, V.obj 5) tkW
theorem xcName_wrong3 : ¬Law XcName (fun a => xcName (a.1, .none)) := refutedBy xcName_iff (me1, V.obj 5) tkW
theorem xcName_wrong4 : ¬Law XcName (fun a => passL "TypeError" (xcName a)) := refutedBy xcName_iff (me1, V.obj 5) (tkW [("callable", [no])])
theorem xcName_wrong5 : ¬Law XcName (fun a => sk "callable" (xcName a)) := refutedBy xcName_iff (me1, V.obj 5) tkW
/-- None leaves the old one. -/
theorem xcName_wrong6 : ¬Law XcName (fun a => return .none) := refutedBy xcName_iff (me1, V.none) tkW
theorem xcShim_wrong1 : ¬Law XcShim (fun a => sk "_encode_hostname" (xcShim a)) := refutedBy xcShim_iff tcH tkW
theorem xcShim_wrong2 : ¬Law XcShim (fun a => xcShim { a with sslobj := a.context, context := a.sslobj }) := refutedBy xcShim_iff tcH tkW
theorem xcShim_wrong3 : ¬Law XcShim (fun a => andV .none (xcShim a)) := refutedBy xcShim_iff tcH (tkW [("", [o 5])])
/-- The name as it came -/
theorem xcShim_wrong4 : ¬Law XcShim (fun a => app a.func [a.sslobj, a.name, a.context] []) := refutedBy xcShim_iff tcH tkW
theorem xcStore_wrong1 : ¬Law XcStore (fun a => sk "load_verify_locations" (xcStore a)) := refutedBy xcStore_iff tcC tkW
theorem xcStore_wrong2 : ¬Law XcStore (fun a => nk "load_verify_locations" (xcStore a)) := refutedBy xcStore_iff tcC tkW
theorem xcStore_wrong3 : ¬Law XcStore (fun a => sk "warnings.warn" (xcStore a)) := refutedBy xcStore_iff tcC (tkW [("enum_certificates", [oops "PermissionError" ["OSError"]])])
theorem xcStore_wrong4 : ¬Law XcStore (fun a => sk "warnings.warn" (xcStore a)) := refutedBy xcStore_iff tcC (tkW [("load_verify_locations", [oops "SSLError" ["OSError"]])])
theorem xcStore_wrong5 : ¬Law XcStore (fun a => passL "OSError" (xcStore a)) := refutedBy xcStore_iff tcC (tkW [("enum_certificates", [ose])])
theorem xcStore_wrong6 : ¬Law XcStore (fun a => argF "enum_certificates" (fun _ => [st "ROOT"]) (xcStore a)) := refutedBy xcStore_iff tcC tkW
/-- No certificate is taken. -/
theorem xcStore_wrong7 : ¬Law XcStore (fun a => hear "enum_certificates" (.ok (V.list [])) (xcStore a)) := refutedBy xcStore_iff tcC tkW
/-- One for another purpose is trusted. -/
theorem xcStore_wrong8 : ¬Law XcStore (fun a => hear "in" yes (xcStore a)) := refutedBy xcStore_iff tcC (tkW [("enum_certificates", [.ok (V.list [V.list [bytesV [1], st "x509_asn", .obj 51]])]), ("in", [no])])
theorem xcLoad_wrong1 : ¬Law XcLoad (fun a => sk "set_default_verify_paths" (xcLoad a)) := refutedBy xcLoad_iff (me1, none) tkW
theorem xcLoad_wrong2 : ¬Law XcLoad (fun a => xcLoad (a.1, some (cls "Purpose.CLIENT_AUTH"))) := refutedBy xcLoad_iff (me1, none) tkW
theorem xcLoad_wrong3 : ¬Law XcLoad (fun a => passL "TypeError" (xcLoad a)) := refutedBy xcLoad_iff (me1, some (.obj 50)) (tkW [("isinstance", [no])])
theorem xcLoad_wrong4 : ¬Law XcLoad (fun a => sk "_load_windows_store_certs" (xcLoad a)) := refutedBy xcLoad_iff (me1, none) (tkW [] [("platform", .ok (st "win32"))])
/-- The stores of Windows are asked for everywhere. -/
theorem xcLoad_wrong5 : ¬Law XcLoad (fun a => seeA "platform" (.ok (st "win32")) (xcLoad a)) := refutedBy xcLoad_iff (me1, none) tkW
theorem xcLoad_wrong6 : ¬Law XcLoad (fun a => argM "_load_windows_store_certs" (fun l => l.take 1) (xcLoad a)) := refutedBy xcLoad_iff (me1, none) (tkW [] [("platform", .ok (st "win32"))])
theorem xcGet_wrong1 : ¬Law (XcGet "minimum_version" "TLSVersion") (fun a => xcGet "maximum_version" "TLSVersion" a) := refutedBy (xcGet_iff (n := "minimum_version") (c := "TLSVersion")) me1 tkW
theorem xcGet_wrong2 : ¬Law (XcGet "minimum_version" "TLSVersion") (fun a => fn "_SSLContext.minimum_version.__get__" [a]) := refutedBy (xcGet_iff (n := "minimum_version") (c := "TLSVersion")) me1 tkW
theorem xcGet_wrong3 : ¬Law (XcGet "minimum_version" "TLSVersion") (fun a => xcGet "minimum_version" "Options" a) := refutedBy (xcGet_iff (n := "minimum_version") (c := "TLSVersion")) me1 tkW
theorem xcGet_wrong4 : ¬Law (XcGet "maximum_version" "TLSVersion") (fun a => xcGet "minimum_version" "TLSVersion" a) := refutedBy (xcGet_iff (n := "maximum_version") (c := "TLSVersion")) me1 tkW
theorem xcGet_wrong5 : ¬Law (XcGet "maximum_version" "TLSVersion") (fun a => fn "_SSLContext.maximum_version.__get__" [a]) := refutedBy (xcGet_iff (n := "maximum_version") (c := "TLSVersion")) me1 tkW
theorem xcGet_wrong6 : ¬Law (XcGet "maximum_version" "TLSVersion") (fun a => passL "ValueError" (xcGet "maximum_version" "TLSVersion" a)) := refutedBy (xcGet_iff (n := "maximum_version") (c := "TLSVersion")) me1 (tkW [("TLSVersion", [oops "ValueError"])])
theorem xcGet_wrong7 : ¬Law (XcGet "options" "Options") (fun a => xcGet "verify_flags" "VerifyFlags" a) := refutedBy (xcGet_iff (n := "options") (c := "Options")) me1 tkW
theorem xcGet_wrong8 : ¬Law (XcGet "options" "Options") (fun a => fn "_SSLContext.options.__get__" [a]) := refutedBy (xcGet_iff (n := "options") (c := "Options")) me1 tkW
theorem xcGet_wrong9 : ¬Law (XcGet "options" "Options") (fun a => xcGet "options" "VerifyFlags" a) := refutedBy (xcGet_iff (n := "options") (c := "Options")) me1 tkW
theorem xcGet_wrong10 : ¬Law (XcGet "protocol" "_SSLMethod") (fun a => fn "_SSLContext.protocol.__get__" [a]) := refutedBy (xcGet_iff (n := "protocol") (c := "_SSLMethod")) me1 tkW
theorem xcGet_wrong11 : ¬Law (XcGet "protocol" "_SSLMethod") (fun a => xcGet "protocol" "TLSVersion" a) := refutedBy (xcGet_iff (n := "protocol") (c := "_SSLMethod")) me1 tkW
theorem xcGet_wrong12 : ¬Law (XcGet "protocol" "_SSLMethod") (fun a => return .int 2) := refutedBy (xcGet_iff (n := "protocol") (c := "_SSLMethod")) me1 tkW
theorem xcGet_wrong13 : ¬Law (XcGet "verify_flags" "VerifyFlags") (fun a => fn "_SSLContext.verify_flags.__get__" [a]) := refutedBy (xcGet_iff (n := "verify_flags") (c := "VerifyFlags")) me1 tkW
theorem xcGet_wrong14 : ¬Law (XcGet "verify_flags" "VerifyFlags") (fun a => xcGet "verify_mode" "VerifyFlags" a) := refutedBy (xcGet_iff (n := "verify_flags") (c := "VerifyFlags")) me1 tkW
theorem xcGet_wrong15 : ¬Law (XcGet "verify_flags" "VerifyFlags") (fun a => xcGet "verify_flags" "VerifyMode" a) := refutedBy (xcGet_iff (n := "verify_flags") (c := "VerifyFlags")) me1 tkW
theorem xcSet_wrong1 : ¬Law (XcSet "maximum_version") (fun a => xcSet "minimum_version" a) := refutedBy (xcSet_iff (n := "maximum_version")) (me1, V.int 772) tkW
theorem xcSet_wrong2 : ¬Law (XcSet "maximum_version") (fun a => xcSet "maximum_version" (a.1, .int 771)) := refutedBy (xcSet_iff (n := "maximum_version")) (me1, V.int 772) tkW
theorem xcSet_wrong3 : ¬Law (XcSet "maximum_version") (fun a => return .none) := refutedBy (xcSet_iff (n := "maximum_version")) (me1, V.int 772) tkW
theorem xcSet_wrong4 : ¬Law (XcSet "options") (fun a => xcSet "verify_flags" a) := refutedBy (xcSet_iff (n := "options")) (me1, V.int 5) tkW
/-- The old options are kept. -/
theorem xcSet_wrong5 : ¬Law (XcSet "options") (fun a => xcSet "options" (a.1, .int 7)) := refutedBy (xcSet_iff (n := "options")) (me1, V.int 5) tkW
theorem xcSet_wrong6 : ¬Law (XcSet "options") (fun a => return .none) := refutedBy (xcSet_iff (n := "options")) (me1, V.int 5) tkW
theorem xcSet_wrong7 : ¬Law (XcSet "verify_flags") (fun a => xcSet "verify_mode" a) := refutedBy (xcSet_iff (n := "verify_flags")) (me1, V.int 5) tkW
theorem xcSet_wrong8 : ¬Law (XcSet "verify_flags") (fun a => xcSet "verify_flags" (a.1, .int 7)) := refutedBy (xcSet_iff (n := "verify_flags")) (me1, V.int 5) tkW
theorem xcSet_wrong9 : ¬Law (XcSet "verify_flags") (fun a => andV a.2 (xcSet "verify_flags" a)) := refutedBy (xcSet_iff (n := "verify_flags")) (me1, V.int 5) tkW
theorem xcSet_wrong10 : ¬Law (XcSet "verify_mode") (fun a => xcSet "verify_flags" a) := refutedBy (xcSet_iff (n := "verify_mode")) (me1, V.int 1) tkW
theorem xcSet_wrong11 : ¬Law (XcSet "verify_mode") (fun a => xcSet "verify_mode" (a.1, .int 2)) := refutedBy (xcSet_iff (n := "verify_mode")) (me1, V.int 1) tkW
theorem xcSet_wrong12 : ¬Law (XcSet "verify_mode") (fun a => andV a.2 (xcSet "verify_mode" a)) := refutedBy (xcSet_iff (n := "verify_mode")) (me1, V.int 1) tkW
/-- OP_NO_SSLv3 stays. -/
theorem xcLeast_wrong1 : ¬Law XcLeast (fun a => xcSet "minimum_version" a) := refutedBy xcLeast_iff (me1, V.int 768) tkW
theorem xcLeast_wrong2 : ¬Law XcLeast (fun a => ns "options" (xcLeast a)) := refutedBy xcLeast_iff (me1, V.int 768) tkW
theorem xcLeast_wrong3 : ¬Law XcLeast (fun a => setTo "options" (.int 33554435) (xcLeast a)) := refutedBy xcLeast_iff (me1, V.int 768) tkW
theorem xcLeast_wrong4 : ¬Law XcLeast (fun a => return .none) := refutedBy xcLeast_iff (me1, V.int 768) tkW
/-- The options are set for each version. -/
theorem xcLeast_wrong5 : ¬Law XcLeast (fun a => do let p ← rd a.1 "options"; let _ ← sets a.1 "options" p; xcSet "minimum_version" a) := refutedBy xcLeast_iff (me1, V.int 769) tkW
theorem xcCommon_wrong1 : ¬Law XcCommon (fun a => return .bool false) := refutedBy xcCommon_iff me1 tkW
theorem xcCommon_wrong2 : ¬Law XcCommon (fun a => return .bool true) := refutedBy xcCommon_iff me1 (tkW [] [("_host_flags", .ok (.int 36))])
theorem xcCommon_wrong3 : ¬Law XcCommon (fun a => rd a "_host_flags") := refutedBy xcCommon_iff me1 tkW
theorem xcCommon_wrong4 : ¬Law XcCommon (fun a => seeA "_host_flags" (.ok (.int 32)) (xcCommon a)) := refutedBy xcCommon_iff me1 tkW
theorem xcSetCommon_wrong1 : ¬Law XcSetCommon (fun a => xcSetCommon (a.1, .bool true)) := refutedBy xcSetCommon_iff (me1, V.bool false) tkW
/-- The other flags are lost. -/
theorem xcSetCommon_wrong2 : ¬Law XcSetCommon (fun a => setTo "_host_flags" (.int 32) (xcSetCommon a)) := refutedBy xcSetCommon_iff (me1, V.bool false) tkW
theorem xcSetCommon_wrong3 : ¬Law XcSetCommon (fun a => ns "_host_flags" (xcSetCommon a)) := refutedBy xcSetCommon_iff (me1, V.bool false) tkW
/-- Only True counts. -/
theorem xcSetCommon_wrong4 : ¬Law XcSetCommon (fun a => xcSetCommon (a.1, .bool false)) := refutedBy xcSetCommon_iff (me1, V.int 5) tkW
theorem xcAlways_wrong1 : ¬Law XcAlways (fun a => return .bool false) := refutedBy xcAlways_iff me1 tkW
theorem xcAlways_wrong2 : ¬Law XcAlways (fun a => return .none) := refutedBy xcAlways_iff me1 tkW
theorem xcAlways_wrong3 : ¬Law XcAlways (fun a => do let _ ← rd a "_host_flags"; return .bool true) := refutedBy xcAlways_iff me1 tkW
/-- The inner function -/
theorem xcMsg_wrong1 : ¬Law XcMsg (fun a => fn "_SSLContext._msg_callback.__get__" [a]) := refutedBy xcMsg_iff me1 tkW
theorem xcMsg_wrong2 : ¬Law XcMsg (fun a => return .none) := refutedBy xcMsg_iff me1 tkW
theorem xcMsg_wrong3 : ¬Law XcMsg (fun a => passL "AttributeError" (xcMsg a)) := refutedBy xcMsg_iff me1 (tkW [("_SSLContext._msg_callback.__get__", [.ok (.int 5)])])
theorem xcMsg_wrong4 : ¬Law XcMsg (fun a => seeA "user_function" nn (xcMsg a)) := refutedBy xcMsg_iff me1 tkW
/-- The callback itself -/
theorem xcSetMsg_wrong1 : ¬Law XcSetMsg (fun a => xcSet "_msg_callback" a) := refutedBy xcSetMsg_iff (me1, V.obj 5) tkW
theorem xcSetMsg_wrong2 : ¬Law XcSetMsg (fun a => xcSetMsg (a.1, .none)) := refutedBy xcSetMsg_iff (me1, V.obj 5) tkW
theorem xcSetMsg_wrong3 : ¬Law XcSetMsg (fun a => passL "TypeError" (xcSetMsg a)) := refutedBy xcSetMsg_iff (me1, V.obj 5) (tkW [("hasattr", [no]), ("format", [.ok (st "f")])])
theorem xcSetMsg_wrong4 : ¬Law XcSetMsg (fun a => sk "hasattr" (xcSetMsg a)) := refutedBy xcSetMsg_iff (me1, V.obj 5) tkW
theorem xcSetMsg_wrong5 : ¬Law XcSetMsg (fun a => return .none) := refutedBy xcSetMsg_iff (me1, V.none) tkW
theorem xcInner_wrong1 : ¬Law XcInner (fun a => xcInner { a with type := .int 2 }) := refutedBy xcInner_iff tcM tkW
theorem xcInner_wrong2 : ¬Law XcInner (fun a => hear "_TLSMessageType" (.ok (.int 1)) (xcInner a)) := refutedBy xcInner_iff tcM tkW
theorem xcInner_wrong3 : ¬Law XcInner (fun a => hear "TLSVersion" (.ok (.int 772)) (xcInner a)) := refutedBy xcInner_iff tcM tkW
theorem xcInner_wrong4 : ¬Law XcInner (fun a => do let _ ← (xcInner a); return .none) := refutedBy xcInner_iff tcM (tkW [("", [o 5])])
theorem xcInner_wrong5 : ¬Law XcInner (fun a => xcInner { a with direction := st "write" }) := refutedBy xcInner_iff tcM tkW
/-- An alert -/
theorem xcInner_wrong6 : ¬Law XcInner (fun a => hear "_TLSContentType" (.ok (.int 21)) (xcInner a)) := refutedBy xcInner_iff tcM tkW
/-- A header -/
theorem xcInner_wrong7 : ¬Law XcInner (fun a => hear "_TLSContentType" (.ok (.int 256)) (xcInner a)) := refutedBy xcInner_iff tcM tkW
/-- A version that is known is left a number. -/
theorem xcInner_wrong8 : ¬Law XcInner (fun a => hear "TLSVersion" (oops "ValueError") (xcInner a)) := refutedBy xcInner_iff tcM tkW
theorem xcMode_wrong1 : ¬Law XcMode (fun a => fn "_SSLContext.verify_mode.__get__" [a]) := refutedBy xcMode_iff me1 tkW
theorem xcMode_wrong2 : ¬Law XcMode (fun a => return .none) := refutedBy xcMode_iff me1 (tkW [("VerifyMode", [oops "ValueError"])])
theorem xcMode_wrong3 : ¬Law XcMode (fun a => xcGet "verify_mode" "VerifyMode" a) := refutedBy xcMode_iff me1 (tkW [("VerifyMode", [oops "ValueError"])])
theorem xcMode_wrong4 : ¬Law XcMode (fun a => xcGet "verify_mode" "VerifyFlags" a) := refutedBy xcMode_iff me1 tkW
theorem xdDefault_wrong1 : ¬Law XdDefault (fun a => ns "verify_mode" (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdDefault_wrong2 : ¬Law XdDefault (fun a => ns "check_hostname" (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdDefault_wrong3 : ¬Law XdDefault (fun a => setTo "check_hostname" (.bool false) (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdDefault_wrong4 : ¬Law XdDefault (fun a => setTo "verify_mode" (.int 0) (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
/-- CERT_OPTIONAL -/
theorem xdDefault_wrong5 : ¬Law XdDefault (fun a => setTo "verify_mode" (.int 1) (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
/-- PROTOCOL_TLS -/
theorem xdDefault_wrong6 : ¬Law XdDefault (fun a => argF "SSLContext" (fun _ => [.int 2]) (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdDefault_wrong7 : ¬Law XdDefault (fun a => argF "SSLContext" (fun _ => [.int 17]) (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdDefault_wrong8 : ¬Law XdDefault (fun a => ns "verify_flags" (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
/-- Without VERIFY_X509_PARTIAL_CHAIN -/
theorem xdDefault_wrong9 : ¬Law XdDefault (fun a => setTo "verify_flags" (.int 32) (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdDefault_wrong10 : ¬Law XdDefault (fun a => sk "load_default_certs" (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdDefault_wrong11 : ¬Law XdDefault (fun a => sk "load_verify_locations" (xdDefault a)) := refutedBy xdDefault_iff ({ tcD with data := some (st "c") }) tkW
theorem xdDefault_wrong12 : ¬Law XdDefault (fun a => argM "load_verify_locations" (fun l => l.reverse) (xdDefault a)) := refutedBy xdDefault_iff ({ tcD with file := some (st "f") }) tkW
theorem xdDefault_wrong13 : ¬Law XdDefault (fun a => argM "load_default_certs" (fun _ => []) (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdDefault_wrong14 : ¬Law XdDefault (fun a => ns "keylog_filename" (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdDefault_wrong15 : ¬Law XdDefault (fun a => seeA "ignore_environment" no (xdDefault a)) := refutedBy xdDefault_iff tcD (tkW [] [("ignore_environment", yes)])
theorem xdDefault_wrong16 : ¬Law XdDefault (fun a => xdDefault { a with purpose := none }) := refutedBy xdDefault_iff ({ tcD with purpose := some (.obj 50) }) (tkW [("==", [no, yes])])
theorem xdDefault_wrong17 : ¬Law XdDefault (fun a => passL "TypeError" (xdDefault a)) := refutedBy xdDefault_iff ({ tcD with purpose := some (.int 5) }) (tkW [("isinstance", [no])])
/-- A purpose that is neither -/
theorem xdDefault_wrong18 : ¬Law XdDefault (fun a => passL "ValueError" (xdDefault a)) := refutedBy xdDefault_iff ({ tcD with purpose := some (.obj 50) }) (tkW [("==", [no])])
theorem xdDefault_wrong19 : ¬Law XdDefault (fun a => andV .none (xdDefault a)) := refutedBy xdDefault_iff tcD tkW
theorem xdLoose_wrong1 : ¬Law XdLoose (fun a => xdLoose { a with reqs := some (.int 2) }) := refutedBy xdLoose_iff tcL tkW
theorem xdLoose_wrong2 : ¬Law XdLoose (fun a => xdLoose { a with check := some (.bool true) }) := refutedBy xdLoose_iff tcL tkW
theorem xdLoose_wrong3 : ¬Law XdLoose (fun a => xdLoose { a with reqs := some .none }) := refutedBy xdLoose_iff tcL tkW
theorem xdLoose_wrong4 : ¬Law XdLoose (fun a => argF "SSLContext" (fun _ => [.int 2]) (xdLoose a)) := refutedBy xdLoose_iff tcL tkW
theorem xdLoose_wrong5 : ¬Law XdLoose (fun a => ns "check_hostname" (xdLoose a)) := refutedBy xdLoose_iff tcL tkW
theorem xdLoose_wrong6 : ¬Law XdLoose (fun a => ns "verify_mode" (xdLoose a)) := refutedBy xdLoose_iff tcL tkW
theorem xdLoose_wrong7 : ¬Law XdLoose (fun a => xdLoose { a with protocol := none }) := refutedBy xdLoose_iff ({ tcL with protocol := some (.int 5) }) tkW
theorem xdLoose_wrong8 : ¬Law XdLoose (fun a => xdLoose { a with cert := none }) := refutedBy xdLoose_iff ({ tcL with cert := some (st "c") }) tkW
theorem xdLoose_wrong9 : ¬Law XdLoose (fun a => xdLoose { a with key := none }) := refutedBy xdLoose_iff ({ tcL with cert := some (st "c"), key := some (st "k") }) tkW
/-- A key without a certificate -/
theorem xdLoose_wrong10 : ¬Law XdLoose (fun a => passL "ValueError" (xdLoose a)) := refutedBy xdLoose_iff ({ tcL with key := some (st "k") }) tkW
theorem xdLoose_wrong11 : ¬Law XdLoose (fun a => xdLoose { a with file := none }) := refutedBy xdLoose_iff ({ tcL with file := some (st "f") }) tkW
theorem xdLoose_wrong12 : ¬Law XdLoose (fun a => xdLoose { a with path := none }) := refutedBy xdLoose_iff ({ tcL with path := some (st "f") }) tkW
theorem xdLoose_wrong13 : ¬Law XdLoose (fun a => xdLoose { a with data := none }) := refutedBy xdLoose_iff ({ tcL with data := some (st "f") }) tkW
theorem xdLoose_wrong14 : ¬Law XdLoose (fun a => xdLoose { a with purpose := none }) := refutedBy xdLoose_iff ({ tcL with purpose := some (.obj 50) }) (tkW [("==", [no, yes])])
theorem xdLoose_wrong15 : ¬Law XdLoose (fun a => passL "TypeError" (xdLoose a)) := refutedBy xdLoose_iff ({ tcL with purpose := some (.int 5) }) (tkW [("isinstance", [no])])
theorem xdLoose_wrong16 : ¬Law XdLoose (fun a => sk "load_default_certs" (xdLoose a)) := refutedBy xdLoose_iff tcL tkW
theorem xdLoose_wrong17 : ¬Law XdLoose (fun a => ns "keylog_filename" (xdLoose a)) := refutedBy xdLoose_iff tcL tkW
theorem xdServerCert_wrong1 : ¬Law XdServerCert (fun a => xdServerCert { a with version := some (.int 2) }) := refutedBy xdServerCert_iff tcP tkW
/-- It waits for ever. -/
theorem xdServerCert_wrong2 : ¬Law XdServerCert (fun a => xdServerCert { a with timeout := some .none }) := refutedBy xdServerCert_iff tcP tkW
theorem xdServerCert_wrong3 : ¬Law XdServerCert (fun a => xdServerCert { a with cas := none }) := refutedBy xdServerCert_iff ({ tcP with cas := some (st "f") }) tkW
/-- What is given is not checked. -/
theorem xdServerCert_wrong4 : ¬Law XdServerCert (fun a => argK "_create_stdlib_context" (fun k => k.map fun p => if p.1 = cs "cert_reqs" then (p.1, V.int 0) else p) (xdServerCert a)) := refutedBy xdServerCert_iff ({ tcP with cas := some (st "f") }) tkW
/-- Without the name of the server -/
theorem xdServerCert_wrong5 : ¬Law XdServerCert (fun a => nk "wrap_socket" (xdServerCert a)) := refutedBy xdServerCert_iff tcP tkW
theorem xdServerCert_wrong6 : ¬Law XdServerCert (fun a => argM "getpeercert" (fun _ => []) (xdServerCert a)) := refutedBy xdServerCert_iff tcP tkW
/-- The sockets stay open. -/
theorem xdServerCert_wrong7 : ¬Law XdServerCert (fun a => sk "with end" (xdServerCert a)) := refutedBy xdServerCert_iff tcP tkW
theorem xdServerCert_wrong8 : ¬Law XdServerCert (fun a => return .str []) := refutedBy xdServerCert_iff tcP tkW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
