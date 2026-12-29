import PyLean.TextLibs.Ft.DataWrong
import PyLean.TextLibs.Ft.Tls

/-! The laws of Ft/Tls.lean (Lib/ftplib.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-- FTP_TLS(host='', user='', passwd='', acct='', *, context=None, timeout=_GLOBAL_DEFAULT_TIMEOUT, source_address=None, encoding='utf-8') -/
def TlsInitLaw (p : O → O → O → O → O → O → O → O → M V) : Prop := ∀ a b c d x e f g a' b' c' d' x' e' f' g', Arg a (st "") a' → Arg b (st "") b' → Arg c (st "") c' → Arg d (st "") d' → Arg x V.none x' → Arg e anyTime e' → Arg f V.none f' → Arg g (st "utf-8") g' → ∀ w s, TlsInitAt a' b' c' d' x' e' f' g' w s (p a b c d x e f g w s)
def tlsInitA (a b c d x e f g : O) : M V := tlsInit (dflt a (st "")) (dflt b (st "")) (dflt c (st "")) (dflt d (st "")) (dflt x .none) (dflt e anyTime) (dflt f .none) (dflt g (st "utf-8"))
/-- login(user='', passwd='', acct='', secure=True) -/
def TlsLoginLaw (p : O → O → O → O → M V) : Prop := ∀ a b c d a' b' c' d', Arg a (st "") a' → Arg b (st "") b' → Arg c (st "") c' → Arg d (.bool true) d' → ∀ w s, TlsLoginAt a' b' c' d' w s (p a b c d w s)
def tlsLoginA (a b c d : O) : M V := tlsLogin (dflt a (st "")) (dflt b (st "")) (dflt c (st "")) (dflt d (.bool true))
/-- ntransfercmd(cmd, rest=None) -/
def TlsNtransferLaw (p : V → O → M V) : Prop := ∀ c a r, Arg a V.none r → ∀ w s, TlsNtransferAt c r w s (p c a w s)
def tlsNtransferA (c : V) (a : O) : M V := tlsNtransfer c (dflt a .none)
/-- ftpcp(source, sourcename, target, targetname='', type='I') -/
def FtpcpLaw (p : V → V → V → O → O → M V) : Prop := ∀ a b c d e d' e', Arg d (st "") d' → Arg e (st "I") e' → ∀ w s, FtpcpAt a b c d' e' w s (p a b c d e w s)
def ftpcpA (a b c : V) (d e : O) : M V := ftpcp a b c (dflt d (st "")) (dflt e (st "I"))
def TlsHere : Prop := TlsInitLaw tlsInitA ∧ TlsLoginLaw tlsLoginA ∧ L0 TlsAuthAt tlsAuth ∧ L0 TlsCccAt tlsCcc ∧ L0 ProtPAt protP ∧ L0 ProtCAt protC ∧ TlsNtransferLaw tlsNtransferA ∧ L0 TlsAbortAt tlsAbort
theorem tlsHere : TlsHere := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d x e f g _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c, arg_iff.1 d, arg_iff.1 x, arg_iff.1 e, arg_iff.1 f, arg_iff.1 g]; exact tlsInit_iff.2 rfl,
  fun _ _ _ _ _ _ _ _ a b c d _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c, arg_iff.1 d]; exact tlsLogin_iff.2 rfl, fun _ _ => tlsAuth_iff.2 rfl, fun _ _ => tlsCcc_iff.2 rfl, fun _ _ => protP_iff.2 rfl, fun _ _ => protC_iff.2 rfl,
  fun _ _ _ a _ _ => by rw [arg_iff.1 a]; exact tlsNtransfer_iff.2 rfl, fun _ _ => tlsAbort_iff.2 rfl⟩
def CopyHere : Prop := FtpcpLaw ftpcpA ∧ L0 TestMainAt testMain
theorem copyHere : CopyHere := ⟨fun _ _ _ _ _ _ _ a b _ _ => by rw [arg_iff.1 a, arg_iff.1 b]; exact ftpcp_iff.2 rfl, fun _ _ => testMain_iff.2 rfl⟩

def attrsS : List String := "self.context" :: "self._prot_p" :: "self.sock" :: "self.file" :: attrsD
/-! ### FTP_TLS -/
theorem tin_wrong {p : O → O → O → O → O → O → O → O → M V} (a b c d x e f g l) (n : look attrsS (p a b c d x e f g (tell l) e0) ≠ look attrsS (tlsInitA a b c d x e f g (tell l) e0)) : ¬TlsInitLaw p := fun L =>
  off attrsS (tlsInit_iff.1 (L a b c d x e f g _ _ _ _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) n
/-- A context that is given is not used. -/
theorem tin_wrong1 : ¬TlsInitLaw (fun a b c d _ e f g => tlsInitA a b c d none e f g) := tin_wrong none none none none (some (.obj 7)) none none none [ob 1] (by decide +kernel)
/-- The data connections are secure from the start. -/
theorem tin_wrong2 : ¬TlsInitLaw (fun a b c d x e f g => do let r ← tlsInitA a b c d x e f g; set "self._prot_p" (.bool true); return r) := tin_wrong none none none none none none none none [ob 1] (by decide +kernel)
/-- The timeout is None when it is left out. -/
theorem tin_wrong3 : ¬TlsInitLaw (fun a b c d x e f g => tlsInitA a b c d x (some (dflt e .none)) f g) := tin_wrong none none none none none none none none [ob 1] (by decide +kernel)
/-- An error of the context is passed over. -/
theorem tin_wrong4 : ¬TlsInitLaw (fun a b c d x e f g => tryX (tlsInitA a b c d x e f g) ["ValueError"] fun _ => return .none) := tin_wrong none none none none none none none none [boom] (by decide +kernel)
/-- The connection is made before the context is there. -/
theorem tin_wrong5 : ¬TlsInitLaw (fun a b c d x e f g => do let _ ← initA a b c d e f g; let k ← context (dflt x .none); set "self.context" k; set "self._prot_p" (.bool false); return .none) := tin_wrong hO none none none none none none none [] (by decide +kernel)
theorem tlo_wrong {p : O → O → O → O → M V} (a b c d l s) (n : look attrsS (p a b c d (tell l) s) ≠ look attrsS (tlsLoginA a b c d (tell l) s)) : ¬TlsLoginLaw p := fun L =>
  off attrsS (tlsLogin_iff.1 (L a b c d _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) n
/-- The socket 1 of self is not one of ssl; the context is 7. -/
def plainS : S := have_ [("self.sock", .none), ("self.context", .obj 7), ("self.host", st "h"), ("self._prot_p", .bool false), ("self.encoding", st "utf-8")]
/-- secure is False when it is left out. -/
theorem tlo_wrong1 : ¬TlsLoginLaw (fun a b c d => tlsLoginA a b c (some (dflt d (.bool false)))) := tlo_wrong hO none none none [okN, say_ "230"] plainS (by decide +kernel)
/-- secure is not looked at. -/
theorem tlo_wrong2 : ¬TlsLoginLaw (fun a b c _ => tlsLoginA a b c none) := tlo_wrong hO none none (some (.bool false)) [say_ "230"] plainS (by decide +kernel)
/-- An error of auth is passed over, and the password goes out in the open. -/
theorem tlo_wrong3 : ¬TlsLoginLaw (fun a b c d => tryX (tlsLoginA a b c d) ["ValueError"] fun _ => loginA a b c) := tlo_wrong hO none none none [boom, say_ "230"] plainS (by decide +kernel)
/-- acct is dropped. -/
theorem tlo_wrong4 : ¬TlsLoginLaw (fun a b _ d => tlsLoginA a b none d) := tlo_wrong hO none hO none [okN, say_ "331", say_ "332", say_ "230"] plainS (by decide +kernel)
theorem tau_wrong {p : M V} (l s) (d : look attrsS (p (tell l) s) ≠ look attrsS (tlsAuth (tell l) s)) : ¬L0 TlsAuthAt p := no0 tlsAuth_iff attrsS _ _ d
/-- protocol, the answer to AUTH, wrap_socket, the new socket, makefile, the file -/
def tauT (n : Int) : List A := [.ok (.int n), say_ "234", ob 2, ob 3, ob 4, ob 5]
/-- AUTH TLS is always sent. -/
theorem tau_wrong1 : ¬L0 TlsAuthAt (relog "self.voidcmd" (fun c => { c with args := [st "AUTH TLS"] }) tlsAuth) := tau_wrong (tauT 1) plainS (by decide +kernel)
/-- PROTOCOL_TLS itself is taken as older. -/
theorem tau_wrong2 : ¬L0 TlsAuthAt (relog "self.voidcmd" (fun c => { c with args := [st "AUTH SSL"] }) tlsAuth) := tau_wrong (tauT 2) plainS (by decide +kernel)
/-- The new socket is not kept. -/
theorem tau_wrong3 : ¬L0 TlsAuthAt (do let k ← fa "sock"; let r ← tlsAuth; set "self.sock" k; return r) := tau_wrong (tauT 2) plainS (by decide +kernel)
/-- The name of the host is not given to wrap_socket. -/
theorem tau_wrong4 : ¬L0 TlsAuthAt (relog "call" (fun c => { c with kw := c.kw.filter fun q => q.1 ≠ cs "server_hostname" }) tlsAuth) := tau_wrong (tauT 2) plainS (by decide +kernel)
/-- The old file stays. -/
theorem tau_wrong5 : ¬L0 TlsAuthAt (do let r ← tlsAuth; set "self.file" .none; return r) := tau_wrong (tauT 2) plainS (by decide +kernel)
def sslS : S := have_ [("self.sock", cls "SSLSocket"), ("self.context", .obj 7)]
theorem tcc_wrong {p : M V} (l s) (d : look attrsS (p (tell l) s) ≠ look attrsS (tlsCcc (tell l) s)) : ¬L0 TlsCccAt p := no0 tlsCcc_iff attrsS _ _ d
/-- A socket without TLS is no error. -/
theorem tcc_wrong1 : ¬L0 TlsCccAt (tryX tlsCcc ["ValueError"] fun _ => return .none) := tcc_wrong [] plainS (by decide +kernel)
/-- The text of the error is that of auth. -/
theorem tcc_wrong2 : ¬L0 TlsCccAt (tryX tlsCcc ["ValueError"] fun _ => raise (valueX "Already using TLS")) := tcc_wrong [] plainS (by decide +kernel)
/-- The answer to CCC is dropped. -/
theorem tcc_wrong3 : ¬L0 TlsCccAt (do let _ ← call "self.voidcmd" [st "CCC"]; return .none) := tcc_wrong [say_ "200"] plainS (by decide +kernel)
/-- PROT C is sent. -/
theorem tcc_wrong4 : ¬L0 TlsCccAt (relog "self.voidcmd" (fun c => { c with args := [st "PROT C"] }) tlsCcc) := tcc_wrong [yes_, say_ "200", ob 2] (have_ [("self.sock", .obj 1)]) (by decide +kernel)
theorem prp_wrong {p : M V} (l) (d : look attrsS (p (tell l) plainS) ≠ look attrsS (protP (tell l) plainS)) : ¬L0 ProtPAt p := no0 protP_iff attrsS _ _ d
/-- PBSZ is left out. -/
theorem prp_wrong1 : ¬L0 ProtPAt (do let r ← call "self.voidcmd" [st "PROT P"]; set "self._prot_p" (.bool true); return r) := prp_wrong [] (by decide +kernel)
/-- The flag is not set. -/
theorem prp_wrong2 : ¬L0 ProtPAt (do let _ ← call "self.voidcmd" [st "PBSZ 0"]; call "self.voidcmd" [st "PROT P"]) := prp_wrong [] (by decide +kernel)
/-- The flag is set before the server has agreed. -/
theorem prp_wrong3 : ¬L0 ProtPAt (do set "self._prot_p" (.bool true); let _ ← call "self.voidcmd" [st "PBSZ 0"]; call "self.voidcmd" [st "PROT P"]) := prp_wrong [okN, boom] (by decide +kernel)
/-- The answer to PBSZ is given. -/
theorem prp_wrong4 : ¬L0 ProtPAt (do let r ← call "self.voidcmd" [st "PBSZ 0"]; let _ ← call "self.voidcmd" [st "PROT P"]; set "self._prot_p" (.bool true); return r) := prp_wrong [say_ "200 a", say_ "200 b"] (by decide +kernel)
def privS : S := have_ [("self._prot_p", .bool true)]
theorem prc_wrong {p : M V} (l) (d : look attrsS (p (tell l) privS) ≠ look attrsS (protC (tell l) privS)) : ¬L0 ProtCAt p := no0 protC_iff attrsS _ _ d
/-- PROT P is sent. -/
theorem prc_wrong1 : ¬L0 ProtCAt (relog "self.voidcmd" (fun c => { c with args := [st "PROT P"] }) protC) := prc_wrong [] (by decide +kernel)
/-- The flag stays. -/
theorem prc_wrong2 : ¬L0 ProtCAt (call "self.voidcmd" [st "PROT C"]) := prc_wrong [] (by decide +kernel)
/-- The flag is taken away before the server has agreed. -/
theorem prc_wrong3 : ¬L0 ProtCAt (do set "self._prot_p" (.bool false); call "self.voidcmd" [st "PROT C"]) := prc_wrong [boom] (by decide +kernel)
def tntS (b : Bool) : S := have_ [("self.passiveserver", .bool true), ("self.timeout", .int 5), ("self.source_address", .none), ("self._prot_p", .bool b), ("self.context", .obj 7), ("self.host", st "h")]
theorem tnt_wrong {p : V → O → M V} (r l b) (d : look attrsS (p (st "RETR x") r (tell l) (tntS b)) ≠ look attrsS (tlsNtransferA (st "RETR x") r (tell l) (tntS b))) : ¬TlsNtransferLaw p := fun L => off attrsS (tlsNtransfer_iff.1 (L _ r _ (arg_iff.2 rfl) _ _)) d
/-- The connection is never made secure. -/
theorem tnt_wrong1 : ¬TlsNtransferLaw (fun c r => ntransferA c r) := tnt_wrong none (pasT [say_ "125 x", ob 5, ob 6]) true (by decide +kernel)
/-- The connection is always made secure. -/
theorem tnt_wrong2 : ¬TlsNtransferLaw (fun c r => seen "self._prot_p" (.bool true) (tlsNtransferA c r)) := tnt_wrong none (pasT [say_ "125 x", ob 5, ob 6]) false (by decide +kernel)
/-- rest is dropped. -/
theorem tnt_wrong3 : ¬TlsNtransferLaw (fun c _ => tlsNtransferA c none) := tnt_wrong (some (.int 5)) (pasT [okN, say_ "125 x"]) false (by decide +kernel)
/-- The connection is given without the size. -/
theorem tnt_wrong4 : ¬TlsNtransferLaw (fun c r => do Po.nth 0 (← tlsNtransferA c r)) := tnt_wrong none (pasT [say_ "125 x"]) false (by decide +kernel)
/-- The host is not checked. -/
theorem tnt_wrong5 : ¬TlsNtransferLaw (fun c r => relog "call" (fun c => { c with kw := [] }) (tlsNtransferA c r)) := tnt_wrong none (pasT [say_ "125 x", ob 5, ob 6]) true (by decide +kernel)
def sockS : S := have_ [("self.sock", .obj 1)]
theorem tab_wrong {p : M V} (l) (d : look attrsS (p (tell l) sockS) ≠ look attrsS (tlsAbort (tell l) sockS)) : ¬L0 TlsAbortAt p := no0 tlsAbort_iff attrsS _ _ d
/-- The flag for urgent data is given, as in FTP.abort. -/
theorem tab_wrong1 : ¬L0 TlsAbortAt (relog "call" (fun c => { c with args := c.args ++ [.int 1] }) tlsAbort) := tab_wrong [ob 2, okN, say_ "226"] (by decide +kernel)
/-- 225 is an error. -/
theorem tab_wrong2 : ¬L0 TlsAbortAt (do let r ← tlsAbort; if r = st "225" then refuse "error_proto" r else return r) := tab_wrong [ob 2, okN, say_ "225"] (by decide +kernel)
/-- Every answer is taken. -/
theorem tab_wrong3 : ¬L0 TlsAbortAt (tryX tlsAbort ["error_proto"] fun _ => return .none) := tab_wrong [ob 2, okN, say_ "500"] (by decide +kernel)
/-- The answer is dropped. -/
theorem tab_wrong4 : ¬L0 TlsAbortAt (do let _ ← tlsAbort; return .none) := tab_wrong [ob 2, okN, say_ "226"] (by decide +kernel)

/-! ### ftpcp -/
theorem fcp_wrong {p : V → V → V → O → O → M V} (d e l) (n : look attrsS (p (.obj 1) (st "a") (.obj 2) d e (tell l) e0) ≠ look attrsS (ftpcpA (.obj 1) (st "a") (.obj 2) d e (tell l) e0)) : ¬FtpcpLaw p := fun L => off attrsS (ftpcp_iff.1 (L _ _ _ d e _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) n
/-- Two answers to TYPE, PASV, the address, whether it is trusted, the socket and its peer, sendport, then STOR and RETR with their answers, two voidresp -/
def fcpT (trust : Bool) (a b : String) : List A := [okN, okN, ob 3, say_ "227 x", .ok (addr "10.0.0.1" 5), .ok (.bool trust)] ++ (if trust = true then [] else [ob 4, .ok (addr "1.2.3.4" 21)]) ++ [okN, ob 5, say_ a, ob 6, say_ b, okN, okN]
/-- The type is A when it is left out. -/
theorem fcp_wrong1 : ¬FtpcpLaw (fun a b c d e => ftpcpA a b c d (some (dflt e (st "A")))) := fcp_wrong none none (fcpT false "150" "150") (by decide +kernel)
/-- The name at the target is always that of the source. -/
theorem fcp_wrong2 : ¬FtpcpLaw (fun a b c _ e => ftpcpA a b c none e) := fcp_wrong hO none (fcpT false "150" "150") (by decide +kernel)
/-- The host of the answer to PASV is always trusted. -/
theorem fcp_wrong3 : ¬FtpcpLaw (fun a b c d e => relog "sendport" (fun k => { k with args := [.obj 2, st "10.0.0.1", .int 5] }) (ftpcpA a b c d e)) := fcp_wrong none none (fcpT false "150" "150") (by decide +kernel)
/-- The host is never trusted. -/
theorem fcp_wrong4 : ¬FtpcpLaw (fun a b c d e => relog "sendport" (fun k => { k with args := [.obj 2, st "1.2.3.4", .int 5] }) (ftpcpA a b c d e)) := fcp_wrong none none (fcpT true "150" "150") (by decide +kernel)
/-- An answer that is neither 125 nor 150 is passed over. -/
theorem fcp_wrong5 : ¬FtpcpLaw (fun a b c d e => tryX (ftpcpA a b c d e) ["error_proto"] fun _ => return .none) := fcp_wrong none none (fcpT false "226" "150") (by decide +kernel)
/-- The two last answers are not waited for. -/
theorem fcp_wrong6 : ¬FtpcpLaw (fun a b c d e => without "voidresp" (ftpcpA a b c d e)) := fcp_wrong none none (fcpT false "150" "125") (by decide +kernel)

/-! ### test -/
def lineS (l : List String) : S := have_ [("sys.argv", wordsV (l.map cs)), ("sys.stdout", .obj 8), ("sys.stderr", .obj 9)]
theorem tes_wrong {p : M V} (l s) (d : look attrsS (p (tell l) s) ≠ look attrsS (testMain (tell l) s)) : ¬L0 TestMainAt p := no0 testMain_iff attrsS _ _ d
def rcT (q : A) : List A := [ob 1, okN, ob 2, q]
def acc : A := .ok (Dt.tupleV [st "u", st "acct", st "pw"])
/-- The account is taken for the password, which is the order of authenticators. -/
theorem tes_wrong1 : ¬L0 TestMainAt (relog "login" (fun c => { c with args := [.obj 1, st "u", st "acct", st "pw"] }) testMain) := tes_wrong (rcT acc) (lineS ["f", "h"]) (by decide +kernel)
/-- `-d` is not counted. -/
theorem tes_wrong2 : ¬L0 TestMainAt (relog "set_debuglevel" (fun c => { c with args := [.obj 1, .int 0] }) testMain) := tes_wrong (rcT acc) (lineS ["f", "-d", "-d", "h"]) (by decide +kernel)
/-- The file of `-r` is not read. -/
theorem tes_wrong3 : ¬L0 TestMainAt (relog "netrc.netrc" (fun c => { c with args := [.none] }) testMain) := tes_wrong (rcT acc) (lineS ["f", "-rx", "h"]) (by decide +kernel)
/-- A file of accounts that cannot be read is told although none was named. -/
theorem tes_wrong4 : ¬L0 TestMainAt (do let _ ← warn "Could not open account file -- using anonymous login."; testMain) := tes_wrong [ob 1, okN, .error osX] (lineS ["f", "h"]) (by decide +kernel)
/-- A host without an account is not told. -/
theorem tes_wrong5 : ¬L0 TestMainAt (without "print" testMain) := tes_wrong (rcT okN) (lineS ["f", "h"]) (by decide +kernel)
/-- The files are read in pieces of 8192. -/
theorem tes_wrong6 : ¬L0 TestMainAt (relog "call" (fun c => { c with args := c.args.map fun a => if a = .int 1024 then .int 8192 else a }) testMain) := tes_wrong (rcT acc ++ [okN, ob 3, ob 4, ob 5]) (lineS ["f", "h", "x"]) (by decide +kernel)
/-- `-p` always asks for the passive mode. -/
theorem tes_wrong7 : ¬L0 TestMainAt (relog "call" (fun c => { c with args := c.args.map fun a => if a = .bool false then .bool true else a }) testMain) := tes_wrong (rcT acc ++ [okN, ob 3, yes_]) (lineS ["f", "h", "-p"]) (by decide +kernel)
/-- quit is left out. -/
theorem tes_wrong8 : ¬L0 TestMainAt (without "quit" testMain) := tes_wrong (rcT acc) (lineS ["f", "h"]) (by decide +kernel)
/-- `-r` without a host is no error. -/
theorem tes_wrong9 : ¬L0 TestMainAt (tryX testMain ["IndexError"] fun _ => return .none) := tes_wrong [] (lineS ["f", "-r"]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft
