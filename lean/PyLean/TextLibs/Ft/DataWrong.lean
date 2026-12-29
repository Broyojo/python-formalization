import PyLean.TextLibs.Ft.MoveWrong
import PyLean.TextLibs.Ft.Data

/-! The laws of Ft/Data.lean (Lib/ftplib.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

/-! ### The laws, where None is an argument that is left out -/
/-- FTP(host='', user='', passwd='', acct='', timeout=_GLOBAL_DEFAULT_TIMEOUT, source_address=None, *, encoding='utf-8') -/
def InitLaw (p : O → O → O → O → O → O → O → M V) : Prop := ∀ a b c d e f g a' b' c' d' e' f' g', Arg a (st "") a' → Arg b (st "") b' → Arg c (st "") c' → Arg d (st "") d' → Arg e anyTime e' → Arg f V.none f' → Arg g (st "utf-8") g' → ∀ w s, FtpInitAt a' b' c' d' e' f' g' w s (p a b c d e f g w s)
def initA (a b c d e f g : O) : M V := ftpInit (dflt a (st "")) (dflt b (st "")) (dflt c (st "")) (dflt d (st "")) (dflt e anyTime) (dflt f .none) (dflt g (st "utf-8"))
/-- connect(host='', port=0, timeout=-999, source_address=None) -/
def ConnectLaw (p : O → O → O → O → M V) : Prop := ∀ a b c d a' b' c' d', Arg a (st "") a' → Arg b (.int 0) b' → Arg c (.int (-999)) c' → Arg d V.none d' → ∀ w s, FtpConnectAt a' b' c' d' w s (p a b c d w s)
def connectA (a b c d : O) : M V := ftpConnect (dflt a (st "")) (dflt b (.int 0)) (dflt c (.int (-999))) (dflt d .none)
/-- ntransfercmd(cmd, rest=None) -/
def NtransferLaw (p : V → O → M V) : Prop := ∀ c a r, Arg a V.none r → ∀ w s, NtransferAt c r w s (p c a w s)
def ntransferA (c : V) (a : O) : M V := ntransfer c (dflt a .none)
/-- retrbinary(cmd, callback, blocksize=8192, rest=None). More turns change nothing when some are enough. -/
def RetrBinaryLaw (p : Nat → V → V → O → O → M V) : Prop := (∀ n c b z r z' r', Arg z (.int 8192) z' → Arg r V.none r' → ∀ w s, RetrBinaryAt n c b z' r' w s (p n c b z r w s)) ∧ ∀ c b z r, Settled fun n => p n c b z r
def retrBinaryA (n : Nat) (c b : V) (z r : O) : M V := retrBinary n c b (dflt z (.int 8192)) (dflt r .none)
/-- retrlines(cmd, callback=None) -/
def RetrLinesLaw (p : Nat → V → O → M V) : Prop := (∀ n c b b', Arg b V.none b' → ∀ w s, RetrLinesAt n c b' w s (p n c b w s)) ∧ ∀ c b, Settled fun n => p n c b
def retrLinesA (n : Nat) (c : V) (b : O) : M V := retrLines n c (dflt b .none)
/-- storbinary(cmd, fp, blocksize=8192, callback=None, rest=None) -/
def StorBinaryLaw (p : Nat → V → V → O → O → O → M V) : Prop := (∀ n c f z b r z' b' r', Arg z (.int 8192) z' → Arg b V.none b' → Arg r V.none r' → ∀ w s, StorBinaryAt n c f z' b' r' w s (p n c f z b r w s)) ∧ ∀ c f z b r, Settled fun n => p n c f z b r
def storBinaryA (n : Nat) (c f : V) (z b r : O) : M V := storBinary n c f (dflt z (.int 8192)) (dflt b .none) (dflt r .none)
/-- storlines(cmd, fp, callback=None) -/
def StorLinesLaw (p : Nat → V → V → O → M V) : Prop := (∀ n c f b b', Arg b V.none b' → ∀ w s, StorLinesAt n c f b' w s (p n c f b w s)) ∧ ∀ c f b, Settled fun n => p n c f b
def storLinesA (n : Nat) (c f : V) (b : O) : M V := storLines n c f (dflt b .none)
/-- nlst(*args) and dir(*args) -/
def NlstLaw (p : List V → M V) : Prop := ∀ a, L0 (NlstAt a) (p a)
def DirLaw (p : List V → M V) : Prop := ∀ a, L0 (DirAt a) (p a)
/-- mlsd(path='', facts=[]) -/
def MlsdLaw (p : Nat → O → O → M V) : Prop := (∀ n a b a' b', Arg a (st "") a' → Arg b V.nil b' → ∀ w s, MlsdAt n a' b' w s (p n a b w s)) ∧ ∀ a b, Settled fun n => p n a b
def mlsdA (n : Nat) (a b : O) : M V := mlsd n (dflt a (st "")) (dflt b .nil)
def PortHere : Prop := InitLaw initA ∧ ConnectLaw connectA ∧ L2 SendPortAt sendPort ∧ L2 SendEprtAt sendEprt ∧ L0 MakePortAt makePort ∧ NtransferLaw ntransferA
theorem portHere : PortHere := ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ a b c d e f g _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c, arg_iff.1 d, arg_iff.1 e, arg_iff.1 f, arg_iff.1 g]; exact ftpInit_iff.2 rfl,
  fun _ _ _ _ _ _ _ _ a b c d _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c, arg_iff.1 d]; exact ftpConnect_iff.2 rfl, fun _ _ _ _ => sendPort_iff.2 rfl, fun _ _ _ _ => sendEprt_iff.2 rfl, fun _ _ => makePort_iff.2 rfl, fun _ _ _ a _ _ => by rw [arg_iff.1 a]; exact ntransfer_iff.2 rfl⟩
def StreamHere : Prop := RetrBinaryLaw retrBinaryA ∧ RetrLinesLaw retrLinesA ∧ StorBinaryLaw storBinaryA ∧ StorLinesLaw storLinesA ∧ NlstLaw nlst ∧ DirLaw dirL ∧ MlsdLaw mlsdA
theorem streamHere : StreamHere := ⟨⟨fun _ _ _ _ _ _ _ a b _ _ => by rw [arg_iff.1 a, arg_iff.1 b]; exact retrBinary_iff.2 rfl, fun _ _ _ _ => carried_settled _ _ _ _⟩, ⟨fun _ _ _ _ a _ _ => by rw [arg_iff.1 a]; exact retrLines_iff.2 rfl, fun _ _ => retrLines_settled _ _⟩,
  ⟨fun _ _ _ _ _ _ _ _ _ a b c _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c]; exact storBinary_iff.2 rfl, fun _ _ _ _ _ => carried_settled _ _ _ _⟩, ⟨fun _ _ _ _ _ a _ _ => by rw [arg_iff.1 a]; exact storLines_iff.2 rfl, fun _ _ _ => carried_settled _ _ _ _⟩,
  fun _ _ _ => nlst_iff.2 rfl, fun _ _ _ => dirL_iff.2 rfl, ⟨fun _ _ _ _ _ a b _ _ => by rw [arg_iff.1 a, arg_iff.1 b]; exact mlsd_iff.2 rfl, fun _ _ => mlsd_settled _ _⟩⟩

def attrsD : List String := "sys.argv" :: "self.trust_server_pasv_ipv4_address" :: attrsF
def ob (n : Nat) : A := .ok (.obj n)
def no_ : A := .ok (.bool false)
def yes_ : A := .ok (.bool true)
/-! ### __init__ and connect -/
theorem ini_wrong {p : O → O → O → O → O → O → O → M V} (a b c d e f g l) (n : look attrsD (p a b c d e f g (tell l) e0) ≠ look attrsD (initA a b c d e f g (tell l) e0)) : ¬InitLaw p := fun L =>
  off attrsD (ftpInit_iff.1 (L a b c d e f g _ _ _ _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) n
def hO : O := some (st "h")
/-- The encoding is latin-1 when it is left out. -/
theorem ini_wrong1 : ¬InitLaw (fun a b c d e f g => initA a b c d e f (some (dflt g (st "latin-1")))) := ini_wrong none none none none none none none [] (by decide +kernel)
/-- The timeout is None when it is left out. -/
theorem ini_wrong2 : ¬InitLaw (fun a b c d e f g => initA a b c d (some (dflt e .none)) f g) := ini_wrong none none none none none none none [] (by decide +kernel)
/-- login is called without a user too. -/
theorem ini_wrong3 : ¬InitLaw (fun a b c d e f g => do let _ ← initA a none c d e f g; ifV (dflt a (st "")) (do let _ ← call "self.login" [dflt b (st ""), dflt c (st ""), dflt d (st "")]; return .none) (return .none)) := ini_wrong hO none none none none none none [] (by decide +kernel)
/-- login is called without a host too. -/
theorem ini_wrong4 : ¬InitLaw (fun a b c d e f g => do let _ ← initA a none c d e f g; ifV (dflt b (st "")) (do let _ ← call "self.login" [dflt b (st ""), dflt c (st ""), dflt d (st "")]; return .none) (return .none)) := ini_wrong none hO none none none none none [] (by decide +kernel)
/-- acct is not given on. -/
theorem ini_wrong5 : ¬InitLaw (fun a b c _ e f g => initA a b c none e f g) := ini_wrong hO hO none hO none none none [] (by decide +kernel)
/-- An error of connect is passed over. -/
theorem ini_wrong6 : ¬InitLaw (fun a b c d e f g => tryX (initA a b c d e f g) ["OSError"] fun _ => return .none) := ini_wrong hO none none none none none none [.error osX] (by decide +kernel)
theorem con_wrong {p : O → O → O → O → M V} (a b c d l s) (n : look attrsD (p a b c d (tell l) s) ≠ look attrsD (connectA a b c d (tell l) s)) : ¬ConnectLaw p := fun L =>
  off attrsD (ftpConnect_iff.1 (L a b c d _ _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) n
/-- What a connection answers: the audit, the socket, its family, makefile, the file, the welcome -/
def conT : List A := [okN, ob 1, .ok (.int 2), ob 2, ob 3, say_ "220 x"]
def conS : S := have_ [("self.port", .int 2121), ("self.timeout", .int 5), ("self.source_address", .none), ("self.encoding", st "utf-8")]
/-- The port is 21 when it is left out, whatever self has. -/
theorem con_wrong1 : ¬ConnectLaw (fun a b c d => connectA a (some (dflt b (.int 21))) c d) := con_wrong hO none none none conT conS (by decide +kernel)
/-- The timeout is None when it is left out. -/
theorem con_wrong2 : ¬ConnectLaw (fun a b c d => connectA a b (some (dflt c .none)) d) := con_wrong hO none none none conT conS (by decide +kernel)
/-- A timeout of 0 is no error. -/
theorem con_wrong3 : ¬ConnectLaw (fun a b c d => tryX (connectA a b c d) ["ValueError"] fun _ => return .none) := con_wrong hO none (some (.int 0)) none conT conS (by decide +kernel)
/-- source_address is not kept. -/
theorem con_wrong4 : ¬ConnectLaw (fun a b c _ => connectA a b c none) := con_wrong hO none none hO conT conS (by decide +kernel)
/-- There is no audit. -/
theorem con_wrong5 : ¬ConnectLaw (fun a b c d => without "sys.audit" (connectA a b c d)) := con_wrong hO none none none conT conS (by decide +kernel)
/-- The file is one of bytes. -/
theorem con_wrong6 : ¬ConnectLaw (fun a b c d => relog "call" (fun c => { c with args := [.obj 2, st "rb"] }) (connectA a b c d)) := con_wrong hO none none none conT conS (by decide +kernel)
/-- The welcome is given but not kept. -/
theorem con_wrong7 : ¬ConnectLaw (fun a b c d => do let r ← connectA a b c d; set "self.welcome" .none; return r) := con_wrong hO none none none conT conS (by decide +kernel)

/-! ### The ports -/
theorem spo_wrong {p : V → V → M V} (a b l) (d : look attrsD (p a b (tell l) e0) ≠ look attrsD (sendPort a b (tell l) e0)) : ¬L2 SendPortAt p := no2 sendPort_iff a b attrsD _ _ d
/-- PORT with the parts of a text and the numbers that f makes of the port -/
def portBy (sep : T) (f : Int → List Int) (h p : V) : M V := match textOf h, numOf p with
  | some t, some i => call "self.voidcmd" [.str (cs "PORT " ++ joined sep (Dt.splitC 46 t ++ (f i).map Bd.num))]
  | _, _ => sendPort h p
/-- The low byte stands first. -/
theorem spo_wrong1 : ¬L2 SendPortAt (portBy [44] fun i => [i % 256, i / 256]) := spo_wrong (st "1.2") (.int 1286) [] (by decide +kernel)
/-- The port is one number. -/
theorem spo_wrong2 : ¬L2 SendPortAt (portBy [44] fun i => [i]) := spo_wrong (st "1.2") (.int 1286) [] (by decide +kernel)
/-- The dots stay. -/
theorem spo_wrong3 : ¬L2 SendPortAt (portBy [46] fun i => [i / 256, i % 256]) := spo_wrong (st "1.2") (.int 1286) [] (by decide +kernel)
/-- A port of a wrong type is passed over. -/
theorem spo_wrong4 : ¬L2 SendPortAt (fun h p => tryX (sendPort h p) ["TypeError"] fun _ => return .none) := spo_wrong (st "1.2") .none [] (by decide +kernel)
def famS (n : Int) : S := have_ [("self.af", .int n)]
theorem sep_wrong {p : V → V → M V} (a b l s) (d : look attrsD (p a b (tell l) s) ≠ look attrsD (sendEprt a b (tell l) s)) : ¬L2 SendEprtAt p := no2 sendEprt_iff a b attrsD _ _ d
/-- IPv6 is written as IPv4. -/
theorem sep_wrong1 : ¬L2 SendEprtAt (fun h p => seen "self.af" (.int 2) (sendEprt h p)) := sep_wrong (st "::1") (.int 5) [] (famS 10) (by decide +kernel)
/-- The number is that of the family itself. -/
theorem sep_wrong2 : ¬L2 SendEprtAt (fun h p => do let f ← fa "af"; let f ← reprN 9 f; let p ← reprN 9 p; let t ← joinS [124] 0 [st "", .str f, h, .str p, st ""] []; call "self.voidcmd" [.str (cs "EPRT " ++ t)]) := sep_wrong (st "h") (.int 5) [] (famS 2) (by decide +kernel)
/-- Nothing stands behind the port. -/
theorem sep_wrong3 : ¬L2 SendEprtAt (fun h p => do let p ← reprN 9 p; let t ← joinS [124] 0 [st "", st "1", h, .str p] []; call "self.voidcmd" [.str (cs "EPRT " ++ t)]) := sep_wrong (st "h") (.int 5) [] (famS 2) (by decide +kernel)
/-- Another family is no error. -/
theorem sep_wrong4 : ¬L2 SendEprtAt (fun h p => tryX (sendEprt h p) ["error_proto"] fun _ => return .none) := sep_wrong (st "h") (.int 5) [] (famS 1) (by decide +kernel)
def mpoS (t : V) : S := have_ [("self.af", .int 2), ("self.sock", .obj 1), ("self.timeout", t)]
def mpoT : List A := [ob 5, .ok (addr "0.0.0.0" 1286), .ok (addr "1.2.3.4" 21), okN, ob 6, okN]
theorem mpo_wrong {p : M V} (s) (d : look attrsD (p (tell mpoT) s) ≠ look attrsD (makePort (tell mpoT) s)) : ¬L0 MakePortAt p := no0 makePort_iff attrsD _ _ d
/-- The host is that of the new socket. -/
theorem mpo_wrong1 : ¬L0 MakePortAt (relog "self.sendport" (fun c => { c with args := [st "0.0.0.0", .int 1286] }) makePort) := mpo_wrong (mpoS (.int 5)) (by decide +kernel)
/-- The backlog is left out. -/
theorem mpo_wrong2 : ¬L0 MakePortAt (relog "socket.create_server" (fun c => { c with kw := c.kw.take 1 }) makePort) := mpo_wrong (mpoS (.int 5)) (by decide +kernel)
/-- The new socket gets no timeout. -/
theorem mpo_wrong3 : ¬L0 MakePortAt (without "call" makePort) := mpo_wrong (mpoS (.int 5)) (by decide +kernel)
/-- The default timeout is given to the socket too. -/
theorem mpo_wrong4 : ¬L0 MakePortAt (do let k ← makePort; let f ← method ".settimeout" k []; let t ← fa "timeout"; let _ ← callK f [t] []; return k) := mpo_wrong (mpoS anyTime) (by decide +kernel)
/-- The answer to PORT is given. -/
theorem mpo_wrong5 : ¬L0 MakePortAt (do let _ ← makePort; return .none) := mpo_wrong (mpoS (.int 5)) (by decide +kernel)

/-! ### ntransfercmd -/
def ntrS (b : Bool) : S := have_ [("self.passiveserver", .bool b), ("self.timeout", .int 5), ("self.source_address", hO.getD .none)]
theorem ntr_wrong {p : V → O → M V} (r l b) (d : look attrsD (p (st "RETR x") r (tell l) (ntrS b)) ≠ look attrsD (ntransferA (st "RETR x") r (tell l) (ntrS b))) : ¬NtransferLaw p := fun L => off attrsD (ntransfer_iff.1 (L _ r _ (arg_iff.2 rfl) _ _)) d
def pasT (l : List A) : List A := [.ok (addr "h" 5), ob 1] ++ l
/-- What the socket that listens gives: itself, the answer, a connection and its address, settimeout, None, and what `__exit__` gives -/
def actT : List A := [ob 1, ob 2, say_ "150 x", .ok (Dt.tupleV [.obj 3, addr "h" 5]), ob 4, okN, okN, .ok (.int 7)]
/-- rest is dropped. -/
theorem ntr_wrong1 : ¬NtransferLaw (fun c _ => ntransferA c none) := ntr_wrong (some (.int 5)) (pasT [okN, say_ "150 x", .ok (.int 7)]) true (by decide +kernel)
/-- rest is 0 when it is left out. -/
theorem ntr_wrong2 : ¬NtransferLaw (fun c r => ntransferA c (some (dflt r (.int 0)))) := ntr_wrong none (pasT [say_ "150 x", .ok (.int 7)]) true (by decide +kernel)
/-- The connection stays open when the command fails. -/
theorem ntr_wrong3 : ¬NtransferLaw (fun c r => without "close" (ntransferA c r)) := ntr_wrong none (pasT [say_ "500 no"]) true (by decide +kernel)
/-- An answer with 2 before the one with 1 is an error. -/
theorem ntr_wrong4 : ¬NtransferLaw (fun c r => do let q ← ntransferA c r; let l ← (fun _ s => (.ok (s.log.any fun k => k.fn == cs "self.getresp"), s) : M Bool); if l = true then raise (ftpX "error_reply" (cs "200 ok")) else return q) := ntr_wrong none (pasT [say_ "200 ok", say_ "150 x", .ok (.int 7)]) true (by decide +kernel)
/-- The size is 0 when the answer has none. -/
theorem ntr_wrong5 : ¬NtransferLaw (fun c r => do let q ← ntransferA c r; match tupleOf q with | some [k, .none] => return Dt.tupleV [k, .int 0] | _ => return q) := ntr_wrong none (pasT [say_ "125 x"]) true (by decide +kernel)
/-- The connection is always passive. -/
theorem ntr_wrong6 : ¬NtransferLaw (fun c r => seen "self.passiveserver" (.bool true) (ntransferA c r)) := ntr_wrong none actT false (by decide +kernel)
/-- The accepted connection gets no timeout. -/
theorem ntr_wrong7 : ¬NtransferLaw (fun c r => without "call" (ntransferA c r)) := ntr_wrong none actT false (by decide +kernel)
/-- The source address is left out. -/
theorem ntr_wrong8 : ¬NtransferLaw (fun c r => relog "socket.create_connection" (fun c => { c with kw := [] }) (ntransferA c r)) := ntr_wrong none (pasT [say_ "125 x"]) true (by decide +kernel)

/-! ### The four transfers -/
/-- Bytes of a text -/
def by_ (t : String) : A := .ok (b8 t)
def strS : S := have_ [("self.encoding", st "utf-8")]
theorem rbi_wrong {p : Nat → V → V → O → O → M V} (z r l) (d : look attrsD (p 3 (st "c") (.obj 9) z r (tell l) strS) ≠ look attrsD (retrBinaryA 3 (st "c") (.obj 9) z r (tell l) strS)) : ¬RetrBinaryLaw p := fun L => off attrsD (retrBinary_iff.1 (L.1 3 _ _ z r _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) d
def rbiT (tls : A) : List A := [okN, ob 1, ob 2, by_ "ab", okN, by_ "", tls]
/-- The size is 1024 when it is left out. -/
theorem rbi_wrong1 : ¬RetrBinaryLaw (fun n c b z r => retrBinaryA n c b (some (dflt z (.int 1024))) r) := rbi_wrong none none (rbiT no_) (by decide +kernel)
/-- rest is dropped. -/
theorem rbi_wrong2 : ¬RetrBinaryLaw (fun n c b z _ => retrBinaryA n c b z none) := rbi_wrong none (some (.int 5)) (rbiT no_) (by decide +kernel)
/-- The type is A. -/
theorem rbi_wrong3 : ¬RetrBinaryLaw (fun n c b z r => relog "self.voidcmd" (fun c => { c with args := [st "TYPE A"] }) (retrBinaryA n c b z r)) := rbi_wrong none none (rbiT no_) (by decide +kernel)
/-- TLS over the connection is not ended. -/
theorem rbi_wrong4 : ¬RetrBinaryLaw (fun n c b z r => without "unwrap" (retrBinaryA n c b z r)) := rbi_wrong none none (rbiT yes_) (by decide +kernel)
/-- An error of the callback leaves the connection open. -/
theorem rbi_wrong5 : ¬RetrBinaryLaw (fun n c b z r => without "__exit__" (retrBinaryA n c b z r)) := rbi_wrong none none [okN, ob 1, ob 2, by_ "ab", boom] (by decide +kernel)
theorem rli_wrong {p : Nat → V → O → M V} (b l s) (d : look attrsD (p 3 (st "c") b (tell l) s) ≠ look attrsD (retrLinesA 3 (st "c") b (tell l) s)) : ¬RetrLinesLaw p := fun L => off attrsD (retrLines_iff.1 (L.1 3 _ b _ (arg_iff.2 rfl) _ _)) d
/-- The connection, its file, the line t and the end -/
def rliT (t : String) : List A := [okN, ob 1, ob 2, ob 3, ob 4, ob 5, ob 6, say_ t, okN, ob 6, say_ "", no_]
/-- The type is I. -/
theorem rli_wrong1 : ¬RetrLinesLaw (fun n c b => relog "self.sendcmd" (fun c => { c with args := [st "TYPE I"] }) (retrLinesA n c b)) := rli_wrong none (rliT "a\r\n") strS (by decide +kernel)
/-- The end of the line goes to the callback. -/
theorem rli_wrong2 : ¬RetrLinesLaw (fun n c b => relog "print_line" (fun c => { c with args := [st "a\r\n"] }) (retrLinesA n c b)) := rli_wrong none (rliT "a\r\n") strS (by decide +kernel)
/-- Without a callback nothing is printed. -/
theorem rli_wrong3 : ¬RetrLinesLaw (fun n c b => without "print_line" (retrLinesA n c b)) := rli_wrong none (rliT "a\r\n") strS (by decide +kernel)
/-- One CR at the end is taken away, as getline does. -/
theorem rli_wrong4 : ¬RetrLinesLaw (fun n c b => relog "print_line" (fun c => { c with args := [st "a"] }) (retrLinesA n c b)) := rli_wrong none (rliT "a\r") strS (by decide +kernel)
/-- The limit is always 8192. -/
theorem rli_wrong5 : ¬RetrLinesLaw (fun n c b => unseen "self.maxline" (retrLinesA n c b)) := rli_wrong none (rliT "abc") (have_ [("self.encoding", st "utf-8"), ("self.maxline", .int 1)]) (by decide +kernel)
/-- An error leaves the file and the connection open. -/
theorem rli_wrong6 : ¬RetrLinesLaw (fun n c b => without "__exit__" (retrLinesA n c b)) := rli_wrong none [okN, ob 1, ob 2, ob 3, ob 4, ob 5, boom] strS (by decide +kernel)
theorem sbi_wrong {p : Nat → V → V → O → O → O → M V} (z b r l) (d : look attrsD (p 3 (st "c") (.obj 8) z b r (tell l) strS) ≠ look attrsD (storBinaryA 3 (st "c") (.obj 8) z b r (tell l) strS)) : ¬StorBinaryLaw p := fun L => off attrsD (storBinary_iff.1 (L.1 3 _ _ z b r _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) d
def sbiT : List A := [okN, ob 1, ob 2, by_ "ab", ob 3, okN, yes_, okN, by_ "", no_]
/-- The size is 1024 when it is left out. -/
theorem sbi_wrong1 : ¬StorBinaryLaw (fun n c f z b r => storBinaryA n c f (some (dflt z (.int 1024))) b r) := sbi_wrong none none none [okN, ob 1, ob 2, by_ ""] (by decide +kernel)
/-- The callback is not called. -/
theorem sbi_wrong2 : ¬StorBinaryLaw (fun n c f z _ r => storBinaryA n c f z none r) := sbi_wrong none (some (.obj 9)) none sbiT (by decide +kernel)
/-- rest is dropped. -/
theorem sbi_wrong3 : ¬StorBinaryLaw (fun n c f z b _ => storBinaryA n c f z b none) := sbi_wrong none none (some (.int 5)) [okN, ob 1, ob 2, by_ ""] (by decide +kernel)
/-- An error of the sending is passed over. -/
theorem sbi_wrong4 : ¬StorBinaryLaw (fun n c f z b r => tryX (storBinaryA n c f z b r) ["ValueError"] fun _ => return .none) := sbi_wrong none none none [okN, ob 1, ob 2, by_ "ab", ob 3, boom] (by decide +kernel)
theorem sli_wrong {p : Nat → V → V → O → M V} (b l s) (d : look attrsD (p 3 (st "c") (.obj 8) b (tell l) s) ≠ look attrsD (storLinesA 3 (st "c") (.obj 8) b (tell l) s)) : ¬StorLinesLaw p := fun L => off attrsD (storLines_iff.1 (L.1 3 _ _ b _ (arg_iff.2 rfl) _ _)) d
def sliT (t : String) : List A := [okN, ob 1, ob 2, ob 4, by_ t, ob 3, okN, yes_, okN, ob 4, by_ "", no_]
/-- What is sent is x and not y. -/
def sends (x y : String) (m : M V) : M V := relog "call" (fun c => { c with args := c.args.map fun a => if a = b8 x then b8 y else a }) m
/-- A line is sent as it is. -/
theorem sli_wrong1 : ¬StorLinesLaw (fun n c f b => sends "a\r\n" "a\n" (storLinesA n c f b)) := sli_wrong none (sliT "a\n") strS (by decide +kernel)
/-- One CR at the end stays before CR LF. -/
theorem sli_wrong2 : ¬StorLinesLaw (fun n c f b => sends "a\r\n" "a\r\r\n" (storLinesA n c f b)) := sli_wrong none (sliT "a\r") strS (by decide +kernel)
/-- The type is I. -/
theorem sli_wrong3 : ¬StorLinesLaw (fun n c f b => relog "self.voidcmd" (fun c => { c with args := [st "TYPE I"] }) (storLinesA n c f b)) := sli_wrong none (sliT "a\n") strS (by decide +kernel)
/-- The callback is not called. -/
theorem sli_wrong4 : ¬StorLinesLaw (fun n c f _ => storLinesA n c f none) := sli_wrong (some (.obj 9)) (sliT "a\n") strS (by decide +kernel)
/-- A text is made to bytes. -/
theorem sli_wrong5 : ¬StorLinesLaw (fun n c f b => tryX (storLinesA n c f b) ["TypeError"] fun _ => return .none) := sli_wrong none [okN, ob 1, ob 2, ob 4, say_ "a\n"] strS (by decide +kernel)
/-- The limit is always 8192. -/
theorem sli_wrong6 : ¬StorLinesLaw (fun n c f b => unseen "self.maxline" (storLinesA n c f b)) := sli_wrong none (sliT "abc\n") (have_ [("self.maxline", .int 1)]) (by decide +kernel)
/-- The last member of what readline gives is an object, which gives the answers of l. -/
def sliO (l : List A) : List A := [okN, ob 1, ob 2, ob 4, .ok (V.list [.obj 6])] ++ l ++ [.ok (.obj 7), ob 3, okN, yes_, okN, ob 4, by_ "", no_]
/-- An object as last member is asked for its buffer only. -/
theorem sli_wrong7 : ¬StorLinesLaw (fun n c f b => without "index" (storLinesA n c f b)) := sli_wrong none (sliO [.ok (.int 300)]) strS (by decide +kernel)
/-- An exception of its __index__ comes out. -/
theorem sli_wrong8 : ¬StorLinesLaw (fun n c f b w s => let r := storLinesA n c f b w s; if r.2.log.any (fun c => c.fn = cs "index") then (.error osX, r.2) else r) := sli_wrong none (sliO [.error osX, .ok (b8 "\n")]) strS (by decide +kernel)
/-- A number that is no byte is no end of a line, and no error. -/
theorem sli_wrong9 : ¬StorLinesLaw (fun n c f b => tryX (storLinesA n c f b) ["ValueError"] fun _ => return .none) := sli_wrong none (sliO [.ok (.int 300), .ok .none]) strS (by decide +kernel)

/-! ### nlst, dir, mlsd -/
/-- retrlines makes the list n to l; a yield gives a. -/
def lister (n : String) (l : List String) (a : A := okN) : World := ⟨fun c s => if c.fn = cs "yield" then (a, s.attrs) else (.ok (st "226"), fun k => if k = cs n then some (V.list (l.map st)) else s.attrs k), fun _ _ => ([], none)⟩
theorem nls_wrong {p : List V → M V} (a) (d : look attrsD (p a (lister "files" ["x", "y"]) e0) ≠ look attrsD (nlst a (lister "files" ["x", "y"]) e0)) : ¬NlstLaw p := fun L => off attrsD (nlst_iff.1 (L a _ _)) d
/-- The command is LIST. -/
theorem nls_wrong1 : ¬NlstLaw (fun a => relog "self.retrlines" (fun c => { c with args := [st "LIST", cls "files.append"] }) (nlst a)) := nls_wrong [] (by decide +kernel)
/-- Only the first argument is taken. -/
theorem nls_wrong2 : ¬NlstLaw (fun a => nlst (a.take 1)) := nls_wrong [st "a", st "b"] (by decide +kernel)
/-- The answer of retrlines is given. -/
theorem nls_wrong3 : ¬NlstLaw (fun a => do let _ ← nlst a; return st "226") := nls_wrong [] (by decide +kernel)
/-- An empty argument is passed over, as in dir. -/
theorem nls_wrong4 : ¬NlstLaw (fun a => nlst (a.filter (· ≠ st ""))) := nls_wrong [st ""] (by decide +kernel)
theorem dir_wrong {p : List V → M V} (a l) (d : look attrsD (p a (tell l) e0) ≠ look attrsD (dirL a (tell l) e0)) : ¬DirLaw p := fun L => off attrsD (dirL_iff.1 (L a _ _)) d
/-- The last argument is always the callback. -/
theorem dir_wrong1 : ¬DirLaw (fun a => do let c ← overA behindIf a.dropLast (st "LIST"); let _ ← call "self.retrlines" [c, a.getLast?.getD .none]; return .none) := dir_wrong [st "a"] [] (by decide +kernel)
/-- There is no callback. -/
theorem dir_wrong2 : ¬DirLaw (fun a => do let c ← overA behindIf a (st "LIST"); let _ ← call "self.retrlines" [c, .none]; return .none) := dir_wrong [st "a", .none, V.list [st "f"]] [] (by decide +kernel)
/-- An empty argument is a blank. -/
theorem dir_wrong3 : ¬DirLaw (fun a => do let c ← overA behind a (st "LIST"); let _ ← call "self.retrlines" [c, .none]; return .none) := dir_wrong [st ""] [] (by decide +kernel)
/-- The answer of retrlines is given. -/
theorem dir_wrong4 : ¬DirLaw (fun a => do let _ ← dirL a; return st "226") := dir_wrong [] [] (by decide +kernel)
def mlsT : List String := ["Type=file;Size=5; a b", "x=1;X=2; c\r\n"]
theorem mls_wrong' {p : Nat → O → O → M V} (a b w) (d : look attrsD (p 4 a b w e0) ≠ look attrsD (mlsdA 4 a b w e0)) : ¬MlsdLaw p := fun L => off attrsD (mlsd_iff.1 (L.1 4 a b _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)) d
theorem mls_wrong {p : Nat → O → O → M V} (a b y) (d : look attrsD (p 4 a b (lister "lines" mlsT y) e0) ≠ look attrsD (mlsdA 4 a b (lister "lines" mlsT y) e0)) : ¬MlsdLaw p := mls_wrong' _ _ _ d
def factsO : O := some (V.list [st "type", st "size"])
/-- No ';' stands behind the last fact that is asked for. -/
theorem mls_wrong1 : ¬MlsdLaw (fun n a b => relog "self.sendcmd" (fun c => { c with args := [st "OPTS MLST type;size"] }) (mlsdA n a b)) := mls_wrong none factsO okN (by decide +kernel)
/-- The facts are not asked for. -/
theorem mls_wrong2 : ¬MlsdLaw (fun n a _ => mlsdA n a none) := mls_wrong none factsO okN (by decide +kernel)
/-- The path is left out. -/
theorem mls_wrong3 : ¬MlsdLaw (fun n _ b => mlsdA n none b) := mls_wrong hO none okN (by decide +kernel)
/-- The first letters of the facts stay capital. -/
theorem mls_wrong4 : ¬MlsdLaw (fun n a b => relog "yield" (fun c => if c.args = [Dt.tupleV [st "a b", dictV [(st "type", st "file"), (st "size", st "5")]]] then { c with args := [Dt.tupleV [st "a b", dictV [(st "Type", st "file"), (st "Size", st "5")]]] } else c) (mlsdA n a b)) := mls_wrong none none okN (by decide +kernel)
set_option maxRecDepth 100000 in
/-- Of two facts with one name the first one counts. -/
theorem mls_wrong5 : ¬MlsdLaw (fun n a b => relog "yield" (fun c => if c.args = [Dt.tupleV [st "c", dictV [(st "x", st "2")]]] then { c with args := [Dt.tupleV [st "c", dictV [(st "x", st "1")]]] } else c) (mlsdA n a b)) := mls_wrong none none okN (by decide +kernel)
/-- A StopIteration that is thrown into it comes out as it is. -/
theorem mls_wrong6 : ¬MlsdLaw (fun n a b => tryX (mlsdA n a b) ["RuntimeError"] fun _ => raise (builtinX "StopIteration" [])) := mls_wrong none none (.error (builtinX "StopIteration" [])) (by decide +kernel)
/-- The world where retrlines makes the lines to l, and a yield that finds one line adds another -/
def adds (l m : List String) : World := ⟨fun c s => if c.fn = cs "yield" then (.ok .none, if s.attrs (cs "lines") = some (V.list (l.map st)) then upd s.attrs (cs "lines") (V.list ((l ++ m).map st)) else s.attrs) else (.ok (st "226"), upd s.attrs (cs "lines") (V.list (l.map st))), fun _ _ => ([], none)⟩
/-- The list of lines is read once: what a kept callback adds during a yield is lost. -/
theorem mls_wrong7 : ¬MlsdLaw (fun n a b w s => let w' : World := ⟨fun c s => if c.fn = cs "yield" then ((w.run c s).1, s.attrs) else w.run c s, w.lines⟩; mlsdA n a b w' s) := mls_wrong' none none (adds ["x=1; a"] ["y=2; b"]) (by decide +kernel)
def yields (x y : V) (m : M V) : M V := relog "yield" (fun c => if c.args = [x] then { c with args := [y] } else c) m
set_option maxRecDepth 100000 in
/-- The values are made small too. -/
theorem mls_wrong8 : ¬MlsdLaw (fun n a b => yields (Dt.tupleV [st "n", dictV [(st "type", st "Σ")]]) (Dt.tupleV [st "n", dictV [(st "type", st "σ")]]) (mlsdA n a b)) := mls_wrong' none none (lister "lines" ["Type=Σ; n"]) (by decide +kernel)
set_option maxRecDepth 100000 in
/-- A capital sigma at the end of a word has the small form that it has elsewhere. -/
theorem mls_wrong9 : ¬MlsdLaw (fun n a b => yields (Dt.tupleV [st "n", dictV [(st "aς", st "1")]]) (Dt.tupleV [st "n", dictV [(st "aσ", st "1")]]) (mlsdA n a b)) := mls_wrong' none none (lister "lines" ["AΣ=1; n"]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft
