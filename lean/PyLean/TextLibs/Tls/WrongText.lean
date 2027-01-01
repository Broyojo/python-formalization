import PyLean.TextLibs.Tls.Text
import PyLean.TextLibs.Aio.WrongSslState

/-! Lib/ssl.py, names, addresses, dates and certificates: wrong functions that the laws of Tls/Text.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

def tlW (r : List (String × List A) := []) (x : List (String × A) := []) : World := slW (x ++ [("AF_INET6", .ok (.int 10))]) (r ++ [("socket.inet_aton", [.ok (bytesV [1, 2, 3, 4])]), ("socket.inet_ntoa", [.ok (st "1.2.3.4")]), ("socket.inet_pton", [.ok (bytesV [6])]),
  ("_ssl.get_default_verify_paths", [.ok (V.list [st "A", st "/a", st "B", st "/b"])]), ("os.environ.get", [.ok (st "/x"), .ok (st "/y")]), ("os.path.isfile", [yes]), ("os.path.isdir", [yes]), ("DefaultVerifyPaths", [o 9]), ("super().__new__", [o 9]),
  ("_ssl.txt2obj", [.ok (V.list [.int 129, st "a", st "b", st "1.2"])]), ("_ssl.nid2obj", [.ok (V.list [.int 129, st "a", st "b", st "1.2"])]), ("time.strptime", [.ok (V.list [.int 2018, .int 1, .int 5, .int 9, .int 34, .int 43, .int 4, .int 5, .int (-1)])]), ("calendar.timegm", [.ok (.int 77)]),
  ("base64.b64encode", [.ok (bytesV (cs "QQ=="))]), ("str", [.ok (st "QQ==")]), ("base64.decodebytes", [.ok (bytesV [65])]), ("decode", [.ok (st "h")])])
def dnA (a b : String) : Option T × T := (some (cs a), cs b)
theorem xtMatch_wrong1 : ¬Law XtMatch (fun a => return .bool false) := refutedBy xtMatch_iff (dnA "*.a.b" "x.a.b") tlW
theorem xtMatch_wrong2 : ¬Law XtMatch (fun a => return .bool true) := refutedBy xtMatch_iff (dnA "*.a.b" "x.y.b") tlW
theorem xtMatch_wrong3 : ¬Law XtMatch (fun a => return .bool true) := refutedBy xtMatch_iff (none, cs "x") tlW
/-- An empty name of the certificate is the empty host. -/
theorem xtMatch_wrong4 : ¬Law XtMatch (fun a => return .bool true) := refutedBy xtMatch_iff (dnA "" "") tlW
/-- Upper and lower case differ. -/
theorem xtMatch_wrong5 : ¬Law XtMatch (fun a => return .bool (decide (a.1 = some a.2))) := refutedBy xtMatch_iff (dnA "A.b" "a.B") tlW
/-- They differ behind a wildcard. -/
theorem xtMatch_wrong6 : ¬Law XtMatch (fun a => return .bool (decide (dotRest (a.1.getD []) = dotRest a.2))) := refutedBy xtMatch_iff (dnA "*.A.b" "x.a.B") tlW
theorem xtMatch_wrong7 : ¬Law XtMatch (fun a => passL "SSLCertVerificationError" (xtMatch a)) := refutedBy xtMatch_iff (dnA "*.*.b" "x.a.b") tlW
theorem xtMatch_wrong8 : ¬Law XtMatch (fun a => passL "SSLCertVerificationError" (xtMatch a)) := refutedBy xtMatch_iff (dnA "*a.b" "xa.b") tlW
/-- A wildcard of a part is left out. -/
theorem xtMatch_wrong9 : ¬Law XtMatch (fun a => xtMatch (a.1.map fun t => t.filter (· ≠ 42), a.2)) := refutedBy xtMatch_iff (dnA "a*.b" "a.b") tlW
/-- A wildcard stands for nothing too. -/
theorem xtMatch_wrong10 : ¬Law XtMatch (fun a => return .bool (decide (dotRest (a.1.getD []) = dotRest a.2))) := refutedBy xtMatch_iff (dnA "*.a" ".a") tlW
/-- A wildcard stands for two labels. -/
theorem xtMatch_wrong11 : ¬Law XtMatch (fun a => return .bool (decide (dotRest (a.1.getD []) <:+ a.2))) := refutedBy xtMatch_iff (dnA "*.a" "x.y.a") tlW
/-- The look-alike text -/
theorem xtMatch_wrong12 : ¬Law XtMatch (fun a => xtWild "wildcard can only be present in the leftmost label: " (a.1.getD [])) := refutedBy xtMatch_iff (dnA "*.*" "x.a") tlW
theorem xtMatch_wrong13 : ¬Law XtMatch (fun a => xtWild "partial wildcards in leftmost label are not supported: " (a.1.getD [])) := refutedBy xtMatch_iff (dnA "*" "x") tlW
theorem xtMatch_wrong14 : ¬Law XtMatch (fun a => xtWild "sole wildcard without additional labels are not support: " (a.1.getD [])) := refutedBy xtMatch_iff (dnA "x*.a" "x") tlW
theorem xtMatch_wrong15 : ¬Law XtMatch (fun a => xtWild "partial wildcards in leftmost label are not supported: " (a.1.getD [])) := refutedBy xtMatch_iff (dnA "x.*.a" "x") tlW
theorem xtPack_wrong1 : ¬Law XtPack (fun a => return bytesV [6]) := refutedBy xtPack_iff (st "1.2.3.4") tlW
/-- The short form of an address is not refused. -/
theorem xtPack_wrong2 : ¬Law XtPack (fun a => sk "socket.inet_ntoa" (xtPack a)) := refutedBy xtPack_iff (st "1.2.3.4") tlW
/-- An address with less than four numbers is taken. -/
theorem xtPack_wrong3 : ¬Law XtPack (fun a => hear "socket.inet_ntoa" (.ok (st "127.1")) (xtPack a)) := refutedBy xtPack_iff (st "127.1") (tlW [("socket.inet_ntoa", [.ok (st "127.0.0.1")])])
theorem xtPack_wrong4 : ¬Law XtPack (fun a => passL "ValueError" (xtPack a)) := refutedBy xtPack_iff (st "127.1") tlW
theorem xtPack_wrong5 : ¬Law XtPack (fun a => passL "ValueError" (xtPack a)) := refutedBy xtPack_iff (st "1.2.3.4") (tlW [("socket.inet_aton", [ose]), ("socket.inet_pton", [ose])])
theorem xtPack_wrong6 : ¬Law XtPack (fun a => passL "ValueError" (xtPack a)) := refutedBy xtPack_iff (st "1.2.3.4") (tlW [("socket.inet_aton", [ose])] [("AF_INET6", .error (builtinX "AttributeError" [] []))])
/-- AF_INET -/
theorem xtPack_wrong7 : ¬Law XtPack (fun a => argF "socket.inet_pton" (fun l => .int 2 :: l.drop 1) (xtPack a)) := refutedBy xtPack_iff (st "1.2.3.4") (tlW [("socket.inet_aton", [ose])])
/-- The form of IPv4 is not tried. -/
theorem xtPack_wrong8 : ¬Law XtPack (fun a => xtSix a) := refutedBy xtPack_iff (st "1.2.3.4") tlW
theorem xtPack_wrong9 : ¬Law XtPack (fun a => hear "socket.inet_aton" (oops "ValueError") (xtPack a)) := refutedBy xtPack_iff (st "1.2.3.4") (tlW [("socket.inet_aton", [ose])])
theorem xtPack_wrong10 : ¬Law XtPack (fun a => asA "AF_INET6" "AF_INET" (xtPack a)) := refutedBy xtPack_iff (st "1.2.3.4") (tlW [("socket.inet_aton", [ose])])
/-- The text for a module without IPv6 -/
theorem xtPack_wrong11 : ¬Law XtPack (fun a => do let v ← passL "ValueError" (xtPack a); if v = .none then fail (valueE "'x' is not an IPv4 address.") else return v) := refutedBy xtPack_iff (st "x") (tlW [("socket.inet_aton", [ose]), ("socket.inet_pton", [ose])])
/-- The newline is kept. -/
theorem xtSame_wrong1 : ¬Law XtSame (fun a => do let p ← xtPack (.str a.1); lift (eqZ p a.2)) := refutedBy xtSame_iff (cs "1.2.3.4\n", bytesV [1, 2, 3, 4]) tlW
/-- Blanks before it are cut off too. -/
theorem xtSame_wrong2 : ¬Law XtSame (fun a => do let p ← xtPack (.str (bothCut a.1)); lift (eqZ p a.2)) := refutedBy xtSame_iff (cs " 1.2.3.4", bytesV [1, 2, 3, 4]) tlW
theorem xtSame_wrong3 : ¬Law XtSame (fun a => return .bool true) := refutedBy xtSame_iff (cs "1.2.3.4", bytesV [1, 2, 3, 5]) tlW
/-- The text is compared with the bytes. -/
theorem xtSame_wrong4 : ¬Law XtSame (fun a => lift (eqZ (.str a.1) a.2)) := refutedBy xtSame_iff (cs "1.2.3.4\n", bytesV [1, 2, 3, 4]) tlW
/-- An address that is none is only not the same. -/
theorem xtSame_wrong5 : ¬Law XtSame (fun a => passL "ValueError" (xtSame a)) := refutedBy xtSame_iff (cs "x", bytesV [1]) tlW
/-- Without a default -/
theorem xtPaths_wrong1 : ¬Law XtPaths (fun a => argF "os.environ.get" (fun l => l.take 1) (xtPaths a)) := refutedBy xtPaths_iff () tlW
/-- The look-alike names -/
theorem xtPaths_wrong2 : ¬Law XtPaths (fun a => argF "os.environ.get" (fun l => if l.head? = some (st "B") then [st "A", st "/a"] else l) (xtPaths a)) := refutedBy xtPaths_iff () tlW
theorem xtPaths_wrong3 : ¬Law XtPaths (fun a => sk "os.path.isfile" (xtPaths a)) := refutedBy xtPaths_iff () tlW
/-- A file that is not there -/
theorem xtPaths_wrong4 : ¬Law XtPaths (fun a => hear "os.path.isfile" yes (xtPaths a)) := refutedBy xtPaths_iff () (tlW [("os.path.isfile", [no])])
theorem xtPaths_wrong5 : ¬Law XtPaths (fun a => hear "os.path.isdir" yes (xtPaths a)) := refutedBy xtPaths_iff () (tlW [("os.path.isdir", [no])])
theorem xtPaths_wrong6 : ¬Law XtPaths (fun a => argF "DefaultVerifyPaths" (fun l => l.take 2) (xtPaths a)) := refutedBy xtPaths_iff () tlW
theorem xtPaths_wrong7 : ¬Law XtPaths (fun a => argF "DefaultVerifyPaths" (fun l => match l with | a :: b :: l => b :: a :: l | l => l) (xtPaths a)) := refutedBy xtPaths_iff () tlW
theorem xtPaths_wrong8 : ¬Law XtPaths (fun a => argF "DefaultVerifyPaths" (fun l => l.take 2 ++ [st "/a", st "A"]) (xtPaths a)) := refutedBy xtPaths_iff () tlW
theorem xtPaths_wrong9 : ¬Law XtPaths (fun a => return .none) := refutedBy xtPaths_iff () tlW
theorem xaNew_wrong1 : ¬Law XaNew (fun a => xaName a) := refutedBy xaNew_iff (me1, st "1.2") tlW
theorem xaNew_wrong2 : ¬Law XaNew (fun a => nk "_ssl.txt2obj" (xaNew a)) := refutedBy xaNew_iff (me1, st "1.2") tlW
theorem xaNew_wrong3 : ¬Law XaNew (fun a => argF "super().__new__" (fun l => l.take 4) (xaNew a)) := refutedBy xaNew_iff (me1, st "1.2") tlW
/-- The class of a subclass is lost. -/
theorem xaNew_wrong4 : ¬Law XaNew (fun a => argF "super().__new__" (fun l => cls "_ASN1Object" :: l.drop 1) (xaNew a)) := refutedBy xaNew_iff (me1, st "1.2") tlW
theorem xaNew_wrong5 : ¬Law XaNew (fun a => return .none) := refutedBy xaNew_iff (me1, st "1.2") tlW
theorem xaId_wrong1 : ¬Law XaId (fun a => xaNew a) := refutedBy xaId_iff (me1, V.int 129) tlW
theorem xaId_wrong2 : ¬Law XaId (fun a => argF "_ssl.nid2obj" (fun _ => [.int 130]) (xaId a)) := refutedBy xaId_iff (me1, V.int 129) tlW
theorem xaId_wrong3 : ¬Law XaId (fun a => argF "super().__new__" (fun l => l.take 4) (xaId a)) := refutedBy xaId_iff (me1, V.int 129) tlW
theorem xaId_wrong4 : ¬Law XaId (fun a => argF "super().__new__" (fun l => cls "_ASN1Object" :: l.drop 1) (xaId a)) := refutedBy xaId_iff (me1, V.int 129) tlW
theorem xaName_wrong1 : ¬Law XaName (fun a => xaNew a) := refutedBy xaName_iff (me1, st "serverAuth") tlW
theorem xaName_wrong2 : ¬Law XaName (fun a => nk "_ssl.txt2obj" (xaName a)) := refutedBy xaName_iff (me1, st "serverAuth") tlW
theorem xaName_wrong3 : ¬Law XaName (fun a => argF "super().__new__" (fun l => cls "_ASN1Object" :: l.drop 1) (xaName a)) := refutedBy xaName_iff (me1, st "serverAuth") tlW
theorem xaName_wrong4 : ¬Law XaName (fun a => andV a.2 (xaName a)) := refutedBy xaName_iff (me1, st "serverAuth") tlW
/-- The months are counted from 0. -/
theorem xtTime_wrong1 : ¬Law XtTime (fun a => argF "calendar.timegm" (fun _ => [V.list [.int 2018, .int 0, .int 5, .int 9, .int 34, .int 43]]) (xtTime a)) := refutedBy xtTime_iff (cs "Jan  5 09:34:43 2018 GMT") tlW
/-- The month of strptime(), which did not see it -/
theorem xtTime_wrong2 : ¬Law XtTime (fun a => argF "calendar.timegm" (fun _ => [V.list [.int 2018, .int 1, .int 5, .int 9, .int 34, .int 43]]) (xtTime a)) := refutedBy xtTime_iff (cs "Feb  5 09:34:43 2018 GMT") tlW
/-- The month as the locale has it -/
theorem xtTime_wrong3 : ¬Law XtTime (fun a => argF "time.strptime" (fun l => [.str a, st "%b %d %H:%M:%S %Y GMT"]) (xtTime a)) := refutedBy xtTime_iff (cs "Jan  5 09:34:43 2018 GMT") tlW
/-- Another zone than GMT -/
theorem xtTime_wrong4 : ¬Law XtTime (fun a => argF "time.strptime" (fun l => l.take 1 ++ [st " %d %H:%M:%S %Y %Z"]) (xtTime a)) := refutedBy xtTime_iff (cs "Jan  5 09:34:43 2018 GMT") tlW
/-- Only the usual writing -/
theorem xtTime_wrong5 : ¬Law XtTime (fun a => if a.take 3 ∈ tlsMonths then (xtTime a) else fail (valueX [])) := refutedBy xtTime_iff (cs "JAN  5 09:34:43 2018 GMT") tlW
theorem xtTime_wrong6 : ¬Law XtTime (fun a => passL "ValueError" (xtTime a)) := refutedBy xtTime_iff (cs "Foo  5 09:34:43 2018 GMT") tlW
theorem xtTime_wrong7 : ¬Law XtTime (fun a => return .int 77) := refutedBy xtTime_iff (cs "Jan  5 09:34:43 2018 GMT") tlW
theorem xtTime_wrong8 : ¬Law XtTime (fun a => do let v ← passL "ValueError" (xtTime a); if v = .none then fail (valueE "time data 'x' does not match format '%b %d %H:%M:%S %Y GMT'") else return v) := refutedBy xtTime_iff (cs "x") tlW
theorem xtPem_wrong1 : ¬Law XtPem (fun a => return st "QQ==") := refutedBy xtPem_iff (bytesV [65]) tlW
/-- One long line -/
theorem xtPem_wrong2 : ¬Law XtPem (fun a => nk "base64.b64encode" (xtPem a)) := refutedBy xtPem_iff (bytesV [65]) tlW
/-- The text is "b'QQ=='". -/
theorem xtPem_wrong3 : ¬Law XtPem (fun a => argF "str" (fun l => l.take 1) (xtPem a)) := refutedBy xtPem_iff (bytesV [65]) tlW
/-- Without the newline at the end -/
theorem xtPem_wrong4 : ¬Law XtPem (fun a => return .str (pemHead ++ (cs "\n" ++ (cs "QQ==" ++ (cs "\n" ++ pemFoot))))) := refutedBy xtPem_iff (bytesV [65]) tlW
theorem xtPem_wrong5 : ¬Law XtPem (fun a => return .str (pemFoot ++ (cs "\n" ++ (cs "QQ==" ++ (cs "\n" ++ (pemHead ++ cs "\n")))))) := refutedBy xtPem_iff (bytesV [65]) tlW
/-- The bytes are taken for their text. -/
theorem xtWhen_wrong1 : ¬Law XtWhen (fun a => optL (rawIn a) xtTime (xtWhen a)) := refutedBy xtWhen_iff (bytesV (cs "Jan  5 09:34:43 2018 GMT")) tlW
/-- None is no date. -/
theorem xtWhen_wrong2 : ¬Law XtWhen (fun a => if a = .none then fail (valueE "time data None does not match format \"%b %d %H:%M:%S %Y GMT\"") else xtWhen a) := refutedBy xtWhen_iff .none tlW
theorem xtWhen_wrong3 : ¬Law XtWhen (fun a => passL "AttributeError" (xtWhen a)) := refutedBy xtWhen_iff (V.list [st "J", st "a"]) tlW
theorem xtWhen_wrong4 : ¬Law XtWhen (fun a => passL "TypeError" (xtWhen a)) := refutedBy xtWhen_iff (.int 5) tlW
theorem xtWhen_wrong5 : ¬Law XtWhen (fun a => do if (textOf a).isSome = true then return .none else xtWhen a) := refutedBy xtWhen_iff (st "Jan  5 09:34:43 2018 GMT") tlW
/-- A file that is read as bytes -/
theorem xtPemIn_wrong1 : ¬Law XtPemIn (fun a => optL (rawIn a) xtDer (xtPemIn a)) := refutedBy xtPemIn_iff (bytesV (pemHead ++ pemFoot)) tlW
theorem xtPemIn_wrong2 : ¬Law XtPemIn (fun a => if a = .none then fail (valueE "Invalid PEM encoding; must start with -----BEGIN CERTIFICATE-----") else xtPemIn a) := refutedBy xtPemIn_iff .none tlW
theorem xtPemIn_wrong3 : ¬Law XtPemIn (fun a => passL "TypeError" (xtPemIn a)) := refutedBy xtPemIn_iff (bytesV pemHead) tlW
theorem xtPemIn_wrong4 : ¬Law XtPemIn (fun a => do if (textOf a).isSome = true then return .none else xtPemIn a) := refutedBy xtPemIn_iff (.str (pemHead ++ pemFoot)) tlW
/-- With the two lines -/
theorem xtDer_wrong1 : ¬Law XtDer (fun a => fn "base64.decodebytes" [bytesV a]) := refutedBy xtDer_iff (pemHead ++ (cs "\nQQ==\n" ++ (pemFoot ++ cs "\n"))) tlW
/-- The newline at the end is not cut off first. -/
theorem xtDer_wrong2 : ¬Law XtDer (fun a => fn "base64.decodebytes" [bytesV (between 27 25 a)]) := refutedBy xtDer_iff (pemHead ++ (cs "\nQQ==\n" ++ (pemFoot ++ cs "\n"))) tlW
theorem xtDer_wrong3 : ¬Law XtDer (fun a => passL "ValueError" (xtDer a)) := refutedBy xtDer_iff (cs "QQ==") tlW
theorem xtDer_wrong4 : ¬Law XtDer (fun a => passL "ValueError" (xtDer a)) := refutedBy xtDer_iff pemHead tlW
theorem xtDer_wrong5 : ¬Law XtDer (fun a => passL "UnicodeEncodeError" (xtDer a)) := refutedBy xtDer_iff (pemHead ++ (233 :: pemFoot)) tlW
/-- A newline before the first line is taken. -/
theorem xtDer_wrong6 : ¬Law XtDer (fun a => xtDer (bothCut a)) := refutedBy xtDer_iff (10 :: pemHead ++ pemFoot) tlW
theorem xtDer_wrong7 : ¬Law XtDer (fun a => do let v ← passL "ValueError" (xtDer a); if v = .none then fail (valueE "Invalid PEM encoding; must start with -----BEGIN CERTIFICATE-----") else return v) := refutedBy xtDer_iff pemHead tlW
theorem xtDer_wrong8 : ¬Law XtDer (fun a => return .none) := refutedBy xtDer_iff (pemHead ++ (cs "\nQQ==\n" ++ (pemFoot ++ cs "\n"))) tlW
theorem xtMethod_wrong1 : ¬Law XtMethod (fun a => return st "PROTOCOL_TLSv1") := refutedBy xtMethod_iff (V.int 2) tlW
theorem xtMethod_wrong2 : ¬Law XtMethod (fun a => return st "<unknown>") := refutedBy xtMethod_iff (V.int 2) tlW
theorem xtMethod_wrong3 : ¬Law XtMethod (fun a => return .none) := refutedBy xtMethod_iff (V.int 99) tlW
theorem xtMethod_wrong4 : ¬Law XtMethod (fun a => return st "<unknown>") := refutedBy xtMethod_iff (V.int 17) tlW
theorem xtMethod_wrong5 : ¬Law XtMethod (fun a => passL "TypeError" (xtMethod a)) := refutedBy xtMethod_iff (listV []) tlW
theorem xtMethod_wrong6 : ¬Law XtMethod (fun a => if a = .bool true then return st "PROTOCOL_TLS" else (xtMethod a)) := refutedBy xtMethod_iff (.bool true) tlW
theorem xtText_wrong1 : ¬Law XtText (fun a => return .none) := refutedBy xtText_iff (bytesV (cs "h")) tlW
theorem xtText_wrong2 : ¬Law XtText (fun a => xtText (bytesV (cs "x"))) := refutedBy xtText_iff (bytesV (cs "h")) tlW
theorem xtText_wrong3 : ¬Law XtText (fun a => passL "UnicodeDecodeError" (xtText a)) := refutedBy xtText_iff (bytesV [104, 233]) tlW
theorem xtText_wrong4 : ¬Law XtText (fun a => do let v ← passL "UnicodeDecodeError" (xtText a); if v = .none then fail (builtinX "UnicodeDecodeError" ["UnicodeError", "ValueError"] (cs "'ascii' codec can't decode byte 0xe9 in position 0: ordinal not in range(128)")) else return v) := refutedBy xtText_iff (bytesV [104, 233]) tlW
theorem xtText_wrong5 : ¬Law XtText (fun a => argM "decode" (fun _ => [st "utf-8"]) (xtText a)) := refutedBy xtText_iff (V.obj 5) tlW
theorem xtText_wrong6 : ¬Law XtText (fun a => sk "decode" (xtText a)) := refutedBy xtText_iff (V.obj 5) tlW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
