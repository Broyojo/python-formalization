import PyLean.TextLibs.Im.StreamWrong
import PyLean.TextLibs.Im.IdleWrong
import PyLean.TextLibs.Im.HelpWrong
import PyLean.TextLibs.Im.Log

/-! The laws of Im/Open.lean and Im/Buffer.lean (Lib/imaplib.py:200-464) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

def attrsO : List String := ["the dict self._cmd_log", "the dict self.tagged_commands", "the dict self.untagged_responses", "self.debug", "self.state", "self.literal", "self.tagged_commands", "self.untagged_responses", "self.continuation_response", "self._idle_responses", "self._idle_capture", "self.is_readonly", "self.tagnum", "self._tls_established", "self._readbuf", "self.utf8_enabled", "self._encoding",
  "self.Literal", "self.Untagged_status", "self.tagpre", "self.tagre", "self._cmd_log_len", "self._cmd_log_idx", "self._cmd_log", "self.welcome", "self.PROTOCOL_VERSION", "self.host", "self.port", "self.sock", "self._imaplib_file"]
/-- Left out: '', 143 and None -/
def Addressed (At : V → V → V → World → S → R V → Prop) (p : O → O → O → M V) : Prop := ∀ h q t h' q' t', Arg h (st "") h' → Arg q (.int 143) q' → Arg t .none t' → ∀ w s, At h' q' t' w s (p h q t w s)
def initO (h p t : O) : M V := imapInit (dflt h (st "")) (dflt p (.int 143)) (dflt t .none)
def openA (h p t : O) : M V := imapOpen (dflt h (st "")) (dflt p (.int 143)) (dflt t .none)
/-- For each number of steps the law, and more steps change nothing when some are enough -/
def Each1 (At : Nat → V → World → S → R V → Prop) (p : Nat → V → M V) : Prop := (∀ n, L1 (At n) (p n)) ∧ ∀ v, Settled fun n => p n v
def Each0 (At : Nat → World → S → R V → Prop) (p : Nat → M V) : Prop := (∀ n, L0 (At n) (p n)) ∧ Settled p
def EnterLaw (p : M V) : Prop := L0 (fun _ s y => y = (.ok (cls "self"), s)) p
/-- The arguments are not looked at. -/
def LeaveLaw (p : List V → M V) : Prop := ∀ a, L0 ImapExitAt (p a)
def OpenHere : Prop := Addressed ImapInitAt initO ∧ L0 ModeAsciiAt modeAscii ∧ L0 ModeUtf8At modeUtf8 ∧ L0 ImapConnectAt imapConnect ∧ L1 ImapGetattrAt imapGetattr ∧ EnterLaw imapEnter ∧ LeaveLaw imapExit ∧ L1 CreateSocketAt createSocket ∧ Addressed ImapOpenAt openA ∧
  L0 FileGetAt fileGet ∧ L1 FileSetAt fileSet ∧ L0 CloseFileAt closeFile ∧ L1 ImapSendAt imapSend ∧ L0 ImapShutdownAt imapShutdown ∧ L0 ImapSocketAt imapSocket
theorem openHere : OpenHere := ⟨fun _ _ _ _ _ _ a b c _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c]; exact imapInit_iff.2 rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => imapConnect_iff.2 rfl, fun _ _ _ => imapGetattr_iff.2 rfl, fun _ _ => rfl, fun a _ _ => (imapExit_iff (a := a)).2 rfl,
  fun _ _ _ => createSocket_iff.2 rfl, fun _ _ _ _ _ _ a b c _ _ => by rw [arg_iff.1 a, arg_iff.1 b, arg_iff.1 c]; exact imapOpen_iff.2 rfl, fun _ _ => fileGet_iff.2 rfl, fun _ _ _ => fileSet_iff.2 rfl, fun _ _ => closeFile_iff.2 rfl, fun _ _ _ => imapSend_iff.2 rfl, fun _ _ => imapShutdown_iff.2 rfl, fun _ _ => imapSocket_iff.2 rfl⟩
def BufferHere : Prop := Each1 ImapReadAt imapRead ∧ Each0 ImapReadlineAt imapReadline
theorem bufferHere : BufferHere := ⟨⟨fun _ _ _ _ => imapRead_iff.2 rfl, imapRead_settled⟩, fun _ _ _ => imapReadline_iff.2 rfl, imapReadline_settled⟩
/-- The calls for which the test does not hold are left out. -/
def without (f : String) (m : M V) : M V := fun w s => match m w s with | (r, t) => (r, { t with log := t.log.filter fun c => !(c.fn == cs f) })
def osX : X := builtinX "OSError" [] (cs "m")

theorem ini_wrong {p} (h q t l s) (d : look attrsO (p h q t (tell l) s) ≠ look attrsO (initO h q t (tell l) s)) : ¬Addressed ImapInitAt p := fun L => law_wrong (fun _ _ _ => imapInit_iff) attrsO _ _ d (L h q t _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The port of IMAP with TLS -/
theorem ini_wrong1 : ¬Addressed ImapInitAt (fun h p t => initO h (some (dflt p (.int 993))) t) := ini_wrong none none none [] e0 (by decide +kernel)
/-- The timeout is left out. -/
theorem ini_wrong2 : ¬Addressed ImapInitAt (fun h p _ => initO h p none) := ini_wrong none none (some (.int 5)) [] e0 (by decide +kernel)
/-- The socket stays open when the connection fails. -/
theorem ini_wrong3 : ¬Addressed ImapInitAt (fun h p t => without "self.shutdown" (initO h p t)) := ini_wrong none none none [okN, okN, boom] e0 (by decide +kernel)
/-- An OSError of shutdown takes the place of the first error. -/
theorem ini_wrong4 : ¬Addressed ImapInitAt (fun h p t => tryX (initO h p t) ["ValueError"] fun _ => raise osX) := ini_wrong none none none [okN, okN, boom, .error osX] e0 (by decide +kernel)
/-- Debug is not read. -/
theorem ini_wrong5 : ¬Addressed ImapInitAt (fun h p t => unseen "Debug" (initO h p t)) := ini_wrong none none none [] (have_ [("Debug", .int 4)]) (by decide +kernel)
/-- A KeyboardInterrupt closes the connection too. -/
theorem ini_wrong6 : ¬Addressed ImapInitAt (fun h p t => tryX (initO h p t) ["KeyboardInterrupt"] fun e => do let _ ← call "self.shutdown"; raise e) := ini_wrong none none none [okN, okN, .error (builtinX "KeyboardInterrupt" [])] e0 (by decide +kernel)
/-- The state is that of a connection. -/
theorem ini_wrong7 : ¬Addressed ImapInitAt (fun h p t => do let r ← initO h p t; set "self.state" (st "NONAUTH"); return r) := ini_wrong none none none [] e0 (by decide +kernel)
/-- Dicts of the class are emptied. -/
theorem ini_wrong8 : ¬Addressed ImapInitAt (fun h p t => emptied "self.tagged_commands" (initO h p t)) := ini_wrong none none none [] e0 (by decide +kernel)
theorem ini_wrong9 : ¬Addressed ImapInitAt (fun h p t => emptied "self.untagged_responses" (initO h p t)) := ini_wrong none none none [] e0 (by decide +kernel)
theorem mda_wrong {p} (d : look attrsO (p (tell []) e0) ≠ look attrsO (modeAscii (tell []) e0)) : ¬L0 ModeAsciiAt p := no0 modeAscii_iff attrsO _ _ d
/-- The other mode -/
theorem mda_wrong1 : ¬L0 ModeAsciiAt modeUtf8 := mda_wrong (by decide +kernel)
/-- The digits of other scripts are taken. -/
theorem mda_wrong2 : ¬L0 ModeAsciiAt (modeSet false "ascii" 0) := mda_wrong (by decide +kernel)
/-- The encoding is latin-1. -/
theorem mda_wrong3 : ¬L0 ModeAsciiAt (modeSet false "latin-1" 256) := mda_wrong (by decide +kernel)
/-- The pattern for a literal has no $. -/
theorem mda_wrong4 : ¬L0 ModeAsciiAt (do let r ← modeAscii; set "self.Literal" (patV ".*{(?P<size>\\d+)}" 256); return r) := mda_wrong (by decide +kernel)
theorem mdu_wrong {p} (d : look attrsO (p (tell []) e0) ≠ look attrsO (modeUtf8 (tell []) e0)) : ¬L0 ModeUtf8At p := no0 modeUtf8_iff attrsO _ _ d
/-- The other mode -/
theorem mdu_wrong1 : ¬L0 ModeUtf8At modeAscii := mdu_wrong (by decide +kernel)
/-- The flag stays off. -/
theorem mdu_wrong2 : ¬L0 ModeUtf8At (modeSet false "utf-8" 0) := mdu_wrong (by decide +kernel)
/-- The patterns stay those of ASCII. -/
theorem mdu_wrong3 : ¬L0 ModeUtf8At (modeSet true "utf-8" 256) := mdu_wrong (by decide +kernel)

/-- After the greeting with the untagged responses u, with the capabilities c -/
def met (u c : V) : S := quiet [("self.untagged_responses", u), ("self.capabilities", c)]
def okU : V := dictV [(st "OK", V.list [b8 "x"])]
theorem con_wrong {p} (l s) (d : look attrsO (p (tell l) s) ≠ look attrsO (imapConnect (tell l) s)) : ¬L0 ImapConnectAt p := no0 imapConnect_iff attrsO _ _ d
/-- OK is enough for AUTH. -/
theorem con_wrong1 : ¬L0 ImapConnectAt (do let r ← imapConnect; set "self.state" (st "AUTH"); return r) := con_wrong [.ok (.int 4096), .ok (b8 "x")] (met okU (Dt.tupleV [st "IMAP4REV1"])) (by decide +kernel)
/-- A tag may have fewer than four letters. -/
theorem con_wrong2 : ¬L0 ImapConnectAt (relog "random.randint" (fun c => { c with args := [.int 0, .int 65535] }) imapConnect) := con_wrong [.ok (.int 4096), .ok (b8 "x")] (met okU (Dt.tupleV [st "IMAP4REV1"])) (by decide +kernel)
/-- The older version is taken first. -/
theorem con_wrong3 : ¬L0 ImapConnectAt (do let r ← imapConnect; set "self.PROTOCOL_VERSION" (st "IMAP4"); return r) := con_wrong [.ok (.int 4096), .ok (b8 "x")] (met okU (Dt.tupleV [st "IMAP4REV1", st "IMAP4"])) (by decide +kernel)
/-- A server without a version is taken. -/
theorem con_wrong4 : ¬L0 ImapConnectAt (tryX imapConnect ["error"] fun _ => return .none) := con_wrong [.ok (.int 4096), .ok (b8 "x")] (met okU (Dt.tupleV [])) (by decide +kernel)
/-- Another greeting is taken for OK. -/
theorem con_wrong5 : ¬L0 ImapConnectAt (seen "self.untagged_responses" okU imapConnect) := con_wrong [.ok (.int 4096), .ok (b8 "x")] (met (dictV [(st "BYE", V.list [b8 "x"])]) (Dt.tupleV [st "IMAP4REV1"])) (by decide +kernel)
/-- The log has 100 lines. -/
theorem con_wrong6 : ¬L0 ImapConnectAt (do let r ← imapConnect; set "self._cmd_log_len" (.int 100); return r) := con_wrong [.ok (.int 4096), .ok (b8 "x")] (met okU (Dt.tupleV [st "IMAP4REV1"])) (by decide +kernel)
/-- The responses to CAPABILITY stay. -/
theorem con_wrong7 : ¬L0 ImapConnectAt (relog "self._refresh_capabilities" (fun c => { c with kw := [] }) imapConnect) := con_wrong [.ok (.int 4096), .ok (b8 "x")] (met okU (Dt.tupleV [st "IMAP4REV1"])) (by decide +kernel)
/-- The tag is told at debug 0 too. -/
theorem con_wrong8 : ¬L0 ImapConnectAt (do let _ ← call "self._mesg" [st "new IMAP4 connection, tag=b'BAAA'"]; imapConnect) := con_wrong [.ok (.int 4096), .ok (b8 "x")] (met okU (Dt.tupleV [st "IMAP4REV1"])) (by decide +kernel)
/-- The dict _cmd_log that is there, which may be one of all objects, is emptied. -/
theorem con_wrong9 : ¬L0 ImapConnectAt (emptied "self._cmd_log" imapConnect) := con_wrong [.ok (.int 4096), .ok (b8 "x")] (met okU (Dt.tupleV [st "IMAP4REV1"])) (by decide +kernel)
def cmds : S := have_ [("Commands", dictV [(st "FETCH", Dt.tupleV [st "SELECTED"])])]
theorem gta_wrong {p : V → M V} (v l) (d : look attrsO (p v (tell l) cmds) ≠ look attrsO (imapGetattr v (tell l) cmds)) : ¬L1 ImapGetattrAt p := no1 imapGetattr_iff v attrsO _ _ d
/-- The name is looked up as it is. -/
theorem gta_wrong1 : ¬L1 ImapGetattrAt (fun a => relog "getattr" (fun c => { c with args := [cls "self", a] }) (imapGetattr a)) := gta_wrong (st "FETCH") [] (by decide +kernel)
/-- Every name is looked up in small letters. -/
theorem gta_wrong2 : ¬L1 ImapGetattrAt (fun a => do let l ← lowerM a; call "getattr" [cls "self", l]) := gta_wrong (st "foo") [] (by decide +kernel)
/-- A command in small letters is taken too. -/
theorem gta_wrong3 : ¬L1 ImapGetattrAt (fun a => if a = st "fetch" then imapGetattr (st "FETCH") else imapGetattr a) := gta_wrong (st "fetch") [] (by decide +kernel)
/-- The name in the text is as repr() has it. -/
theorem gta_wrong4 : ¬L1 ImapGetattrAt (fun a => tryX (imapGetattr a) ["AttributeError"] fun _ => do raise (builtinX "AttributeError" [] (cs "Unknown IMAP4 command: " ++ (← reprN 9 a)))) := gta_wrong (st "it's") [] (by decide +kernel)
theorem ent_wrong {p : M V} (l s) (d : look attrsO (p (tell l) s) ≠ look attrsO (imapEnter (tell l) s)) : ¬EnterLaw p := fun L => off attrsO (L _ _) d
/-- Nothing is given. -/
theorem ent_wrong1 : ¬EnterLaw (return .none) := ent_wrong [] e0 (by decide +kernel)
/-- The connection is made. -/
theorem ent_wrong2 : ¬EnterLaw (do let _ ← call "self.open"; return cls "self") := ent_wrong [] e0 (by decide +kernel)
/-- After LOGOUT it is an error. -/
theorem ent_wrong3 : ¬EnterLaw (do if (← im "state") = st "LOGOUT" then raise (errX (cs "x")) else return cls "self") := ent_wrong [] (have_ [("self.state", st "LOGOUT")]) (by decide +kernel)
def inState (t : String) : S := have_ [("self.state", st t)]
theorem lea_wrong {p : List V → M V} (a l s) (d : look attrsO (p a (tell l) s) ≠ look attrsO (imapExit a (tell l) s)) : ¬LeaveLaw p := fun L => no0 (At := ImapExitAt) (imapExit_iff (a := a)) attrsO _ _ d (L a)
/-- logout is called in every state. -/
theorem lea_wrong1 : ¬LeaveLaw (fun a => seen "self.state" (st "AUTH") (imapExit a)) := lea_wrong [] [] (inState "LOGOUT") (by decide +kernel)
/-- An OSError goes on. -/
theorem lea_wrong2 : ¬LeaveLaw (fun _ => do let _ ← call "self.logout"; return .none) := lea_wrong [] [.error osX] (inState "AUTH") (by decide +kernel)
/-- An exception of the body is swallowed. -/
theorem lea_wrong3 : ¬LeaveLaw (fun a => do let _ ← imapExit a; return .bool true) := lea_wrong [cls "ValueError"] [] (inState "AUTH") (by decide +kernel)
/-- After an exception nobody logs out. -/
theorem lea_wrong4 : ¬LeaveLaw (fun a => if a.head?.getD .none = .none then imapExit a else return .none) := lea_wrong [cls "ValueError"] [] (inState "AUTH") (by decide +kernel)
/-- Every error of logout is passed over. -/
theorem lea_wrong5 : ¬LeaveLaw (fun a => tryX (imapExit a) ["Exception"] fun _ => return .none) := lea_wrong [] [boom] (inState "AUTH") (by decide +kernel)

def to (h : String) : S := have_ [("self.host", st h), ("self.port", .int 143)]
theorem cso_wrong {p : V → M V} (t l s) (d : look attrsO (p t (tell l) s) ≠ look attrsO (createSocket t (tell l) s)) : ¬L1 CreateSocketAt p := no1 createSocket_iff t attrsO _ _ d
/-- The timeout is left out. -/
theorem cso_wrong1 : ¬L1 CreateSocketAt (fun _ => createSocket .none) := cso_wrong (.int 5) [] (to "h") (by decide +kernel)
/-- A timeout of 0 is taken. -/
theorem cso_wrong2 : ¬L1 CreateSocketAt (fun t => tryX (createSocket t) ["ValueError"] fun _ => createSocket .none) := cso_wrong (.int 0) [] (to "h") (by decide +kernel)
/-- An empty host is in the address. -/
theorem cso_wrong3 : ¬L1 CreateSocketAt (fun t => relog "socket.create_connection" (fun c => { c with args := [Dt.tupleV [st "", .int 143]] }) (createSocket t)) := cso_wrong .none [] (to "") (by decide +kernel)
/-- The audit has None for an empty host. -/
theorem cso_wrong4 : ¬L1 CreateSocketAt (fun t => relog "sys.audit" (fun c => { c with args := [st "imaplib.open", cls "self", .none, .int 143] }) (createSocket t)) := cso_wrong .none [] (to "") (by decide +kernel)
/-- None is given as the timeout, which is not the default of the module socket. -/
theorem cso_wrong5 : ¬L1 CreateSocketAt (fun t => if t = .none then relog "socket.create_connection" (fun c => { c with args := c.args ++ [.none] }) (createSocket t) else createSocket t) := cso_wrong .none [] (to "h") (by decide +kernel)
/-- There is no audit. -/
theorem cso_wrong6 : ¬L1 CreateSocketAt (fun t => without "sys.audit" (createSocket t)) := cso_wrong .none [] (to "h") (by decide +kernel)
theorem opn_wrong {p} (h q t l) (d : look attrsO (p h q t (tell l) e0) ≠ look attrsO (openA h q t (tell l) e0)) : ¬Addressed ImapOpenAt p := fun L => law_wrong (fun _ _ _ => imapOpen_iff) attrsO _ _ d (L h q t _ _ _ (arg_iff.2 rfl) (arg_iff.2 rfl) (arg_iff.2 rfl) _ _)
/-- The port of IMAP with TLS -/
theorem opn_wrong1 : ¬Addressed ImapOpenAt (fun h p t => openA h (some (dflt p (.int 993))) t) := opn_wrong none none none [.ok (.obj 1)] (by decide +kernel)
/-- The timeout is left out. -/
theorem opn_wrong2 : ¬Addressed ImapOpenAt (fun h p _ => openA h p none) := opn_wrong none none (some (.int 5)) [.ok (.obj 1)] (by decide +kernel)
/-- The file is one of texts. -/
theorem opn_wrong3 : ¬Addressed ImapOpenAt (fun h p t => relog "makefile" (fun c => { c with args := [.obj 1, st "r"] }) (openA h p t)) := opn_wrong none none none [.ok (.obj 1)] (by decide +kernel)
/-- The host is kept only after the connection. -/
theorem opn_wrong4 : ¬Addressed ImapOpenAt (fun h p t => tryX (openA h p t) ["Exception"] fun e => do set "self.host" .none; raise e) := opn_wrong none none none [boom] (by decide +kernel)
/-- The file is not kept. -/
theorem opn_wrong5 : ¬Addressed ImapOpenAt (fun h p t => do let r ← openA h p t; set "self._imaplib_file" .none; return r) := opn_wrong none none none [.ok (.obj 1), .ok (.obj 2)] (by decide +kernel)
def wired : S := have_ [("self.sock", .obj 1), ("self._imaplib_file", .obj 2)]
def until17 (m : M V) : M V := relog "warnings._deprecated" (fun c => { c with kw := [(cs "remove", Dt.tupleV [.int 3, .int 17])] }) m
theorem fge_wrong {p : M V} (l) (d : look attrsO (p (tell l) wired) ≠ look attrsO (fileGet (tell l) wired)) : ¬L0 FileGetAt p := no0 fileGet_iff attrsO _ _ d
/-- Without the warning -/
theorem fge_wrong1 : ¬L0 FileGetAt (im "_imaplib_file") := fge_wrong [] (by decide +kernel)
/-- It goes away in 3.17. -/
theorem fge_wrong2 : ¬L0 FileGetAt (until17 fileGet) := fge_wrong [] (by decide +kernel)
/-- The socket is given. -/
theorem fge_wrong3 : ¬L0 FileGetAt (do let _ ← fileGet; im "sock") := fge_wrong [] (by decide +kernel)
/-- A warning that is an error is passed over. -/
theorem fge_wrong4 : ¬L0 FileGetAt (tryX fileGet ["Exception"] fun _ => im "_imaplib_file") := fge_wrong [boom] (by decide +kernel)
theorem fse_wrong {p : V → M V} (v l) (d : look attrsO (p v (tell l) wired) ≠ look attrsO (fileSet v (tell l) wired)) : ¬L1 FileSetAt p := no1 fileSet_iff v attrsO _ _ d
/-- Without the warning -/
theorem fse_wrong1 : ¬L1 FileSetAt (fun v => do set "self._imaplib_file" v; return .none) := fse_wrong (.obj 3) [] (by decide +kernel)
/-- It goes away in 3.17. -/
theorem fse_wrong2 : ¬L1 FileSetAt (fun v => until17 (fileSet v)) := fse_wrong (.obj 3) [] (by decide +kernel)
/-- The value is not kept. -/
theorem fse_wrong3 : ¬L1 FileSetAt (fun _ => do let _ ← oldFile; return .none) := fse_wrong (.obj 3) [] (by decide +kernel)
/-- The value is kept before the warning, which may be an error. -/
theorem fse_wrong4 : ¬L1 FileSetAt (fun v => do set "self._imaplib_file" v; fileSet v) := fse_wrong (.obj 3) [boom] (by decide +kernel)
theorem clf_wrong {p : M V} (l s) (d : look attrsO (p (tell l) s) ≠ look attrsO (closeFile (tell l) s)) : ¬L0 CloseFileAt p := no0 closeFile_iff attrsO _ _ d
/-- None is asked to close. -/
theorem clf_wrong1 : ¬L0 CloseFileAt (do let _ ← method "close" (← im "_imaplib_file") []; return .none) := clf_wrong [] (have_ [("self._imaplib_file", .none)]) (by decide +kernel)
/-- An OSError goes on. -/
theorem clf_wrong2 : ¬L0 CloseFileAt (do let f ← im "_imaplib_file"; if f = .none then return .none else do let _ ← method "close" f []; return .none) := clf_wrong [.error osX] wired (by decide +kernel)
/-- The file is None afterwards. -/
theorem clf_wrong3 : ¬L0 CloseFileAt (do let r ← closeFile; set "self._imaplib_file" .none; return r) := clf_wrong [] wired (by decide +kernel)
/-- Every error is passed over. -/
theorem clf_wrong4 : ¬L0 CloseFileAt (tryX closeFile ["Exception"] fun _ => return .none) := clf_wrong [boom] wired (by decide +kernel)
theorem sen_wrong {p : V → M V} (v l) (d : look attrsO (p v (tell l) wired) ≠ look attrsO (imapSend v (tell l) wired)) : ¬L1 ImapSendAt p := no1 imapSend_iff v attrsO _ _ d
/-- There is no audit. -/
theorem sen_wrong1 : ¬L1 ImapSendAt (fun d => do let _ ← onSock "sendall" [d]; return .none) := sen_wrong (b8 "x") [] (by decide +kernel)
/-- send of the socket may leave out a part. -/
theorem sen_wrong2 : ¬L1 ImapSendAt (fun d => do let _ ← call "sys.audit" [st "imaplib.send", cls "self", d]; let _ ← onSock "send" [d]; return .none) := sen_wrong (b8 "x") [] (by decide +kernel)
/-- An audit that refuses is passed over. -/
theorem sen_wrong3 : ¬L1 ImapSendAt (fun d => do let _ ← tryX (call "sys.audit" [st "imaplib.send", cls "self", d]) ["Exception"] fun _ => return .none; let _ ← onSock "sendall" [d]; return .none) := sen_wrong (b8 "x") [boom] (by decide +kernel)
/-- The end of the line is added. -/
theorem sen_wrong4 : ¬L1 ImapSendAt (fun d => match rawOf d with | some t => imapSend (bytesV (t ++ [13, 10])) | none => imapSend d) := sen_wrong (b8 "x") [] (by decide +kernel)

/-- The OSError of shutdown has this errno. -/
def failed (n : Int) (l : List (String × V)) : S := have_ ([("self.sock", .obj 1), ("error.errno", .int n)] ++ l)
theorem shu_wrong {p : M V} (l s) (d : look attrsO (p (tell l) s) ≠ look attrsO (imapShutdown (tell l) s)) : ¬L0 ImapShutdownAt p := no0 imapShutdown_iff attrsO _ _ d
/-- Only the writing end is shut down. -/
theorem shu_wrong1 : ¬L0 ImapShutdownAt (relog "shutdown" (fun c => { c with args := [.obj 1, .int 1] }) imapShutdown) := shu_wrong [] (failed 0 []) (by decide +kernel)
/-- After an error of shutdown the socket stays open. -/
theorem shu_wrong2 : ¬L0 ImapShutdownAt (do let _ ← call "self._close_imaplib_file"; let _ ← tryX (onSock "shutdown" [.int 2]) ["OSError"] notConnected; let _ ← onSock "close" []; return .none) := shu_wrong [okN, .error osX] (failed 5 []) (by decide +kernel)
/-- Every OSError is passed over. -/
theorem shu_wrong3 : ¬L0 ImapShutdownAt (tryX imapShutdown ["OSError"] fun _ => return .none) := shu_wrong [okN, .error osX] (failed 5 []) (by decide +kernel)
/-- A socket that is not connected is an error. -/
theorem shu_wrong4 : ¬L0 ImapShutdownAt (seen "error.errno" (.int 5) imapShutdown) := shu_wrong [okN, .error osX] (failed 107 []) (by decide +kernel)
/-- WSAEINVAL is an error. -/
theorem shu_wrong5 : ¬L0 ImapShutdownAt (unseen "error.winerror" imapShutdown) := shu_wrong [okN, .error osX] (failed 5 [("error.winerror", .int 10022)]) (by decide +kernel)
/-- The file stays open. -/
theorem shu_wrong6 : ¬L0 ImapShutdownAt (without "self._close_imaplib_file" imapShutdown) := shu_wrong [] (failed 0 []) (by decide +kernel)
theorem soc_wrong {p : M V} (s) (d : look attrsO (p (tell []) s) ≠ look attrsO (imapSocket (tell []) s)) : ¬L0 ImapSocketAt p := no0 imapSocket_iff attrsO _ _ d
/-- The file is given. -/
theorem soc_wrong1 : ¬L0 ImapSocketAt (im "_imaplib_file") := soc_wrong wired (by decide +kernel)
/-- None is an error. -/
theorem soc_wrong2 : ¬L0 ImapSocketAt (do let k ← im "sock"; if k = .none then raise (errX (cs "x")) else return k) := soc_wrong (have_ [("self.sock", .none)]) (by decide +kernel)
/-- A missing socket is None. -/
theorem soc_wrong3 : ¬L0 ImapSocketAt (tryX imapSocket ["AttributeError"] fun _ => return .none) := soc_wrong e0 (by decide +kernel)

def buf (l : List V) : S := have_ [("self.sock", .obj 1), ("self._readbuf", V.list l)]
theorem rea_wrong {p : Nat → V → M V} (z l s) (d : look attrsO (p 9 z (tell l) s) ≠ look attrsO (imapRead 9 z (tell l) s)) : ¬Each1 ImapReadAt p := fun L => no1 (At := ImapReadAt 9) imapRead_iff z attrsO _ _ d (L.1 9)
/-- The rest of a piece is lost. -/
theorem rea_wrong1 : ¬Each1 ImapReadAt (fun n z => do let r ← imapRead n z; set "self._readbuf" (V.list []); return r) := rea_wrong (.int 2) [] (buf [b8 "abc"]) (by decide +kernel)
/-- One piece is read, and no more. -/
theorem rea_wrong2 : ¬Each1 ImapReadAt (fun _ z => do onSome (← pieceM 0) (fun b => do joinB 0 (← cutHere [] b z) []) (return b8 "")) := rea_wrong (.int 2) [] (buf [b8 "a", b8 "bc"]) (by decide +kernel)
/-- The end of the connection is an error. -/
theorem rea_wrong3 : ¬Each1 ImapReadAt (fun n z => do let r ← imapRead n z; if r = b8 "" then raise (errX (cs "x")) else return r) := rea_wrong (.int 2) [.ok (b8 "")] (buf []) (by decide +kernel)
/-- The socket is asked for 4096 bytes. -/
theorem rea_wrong4 : ¬Each1 ImapReadAt (fun n z => relog "recv" (fun c => { c with args := [.obj 1, .int 4096] }) (imapRead n z)) := rea_wrong (.int 2) [.ok (b8 "ab")] (buf []) (by decide +kernel)
/-- The end of the time is like the end of the connection. -/
theorem rea_wrong5 : ¬Each1 ImapReadAt (fun n z => tryX (imapRead n z) ["TimeoutError"] fun _ => return b8 "") := rea_wrong (.int 2) [.error (builtinX "TimeoutError" ["OSError"])] (buf []) (by decide +kernel)
/-- A lost connection is an error. -/
theorem rea_wrong6 : ¬Each1 ImapReadAt (fun n z w s => match (w.ask "recv" [.obj 1, .int 131072] s).1 with | .error e => (.error e, s) | .ok _ => imapRead n z w s) := rea_wrong (.int 2) [.error (builtinX "ConnectionResetError" ["ConnectionError", "OSError"])] (buf []) (by decide +kernel)
/-- One byte too many -/
theorem rea_wrong7 : ¬Each1 ImapReadAt (fun n z => do imapRead n (← augM z 1)) := rea_wrong (.int 2) [] (buf [b8 "abc"]) (by decide +kernel)
theorem rli_wrong {p : Nat → M V} (l s) (d : look attrsO (p 9 (tell l) s) ≠ look attrsO (imapReadline 9 (tell l) s)) : ¬Each0 ImapReadlineAt p := fun L => no0 (At := ImapReadlineAt 9) imapReadline_iff attrsO _ _ d (L.1 9)
/-- The line comes without its line feed. -/
theorem rli_wrong1 : ¬Each0 ImapReadlineAt (fun n => do let r ← imapReadline n; return ((rawOf r).map fun t => bytesV t.dropLast).getD r) := rli_wrong [] (buf [b8 "ab\ncd"]) (by decide +kernel)
/-- What is behind the line feed is lost. -/
theorem rli_wrong2 : ¬Each0 ImapReadlineAt (fun n => do let r ← imapReadline n; set "self._readbuf" (V.list []); return r) := rli_wrong [] (buf [b8 "ab\ncd"]) (by decide +kernel)
/-- One piece is read, and no more. -/
theorem rli_wrong3 : ¬Each0 ImapReadlineAt (fun _ => do onSome (← pieceM 0) (fun b => return b) (return b8 "")) := rli_wrong [] (buf [b8 "ab", b8 "c\n"]) (by decide +kernel)
/-- The end of the connection is an error. -/
theorem rli_wrong4 : ¬Each0 ImapReadlineAt (fun n => do let r ← imapReadline n; if r = b8 "" then raise (errX (cs "x")) else return r) := rli_wrong [.ok (b8 "")] (buf []) (by decide +kernel)
/-- A line has at most 200 bytes. -/
theorem rli_wrong5 : ¬Each0 ImapReadlineAt (fun n => do let r ← imapReadline n; if 200 < ((rawOf r).getD []).length then raise (errX (cs "got more than 200 bytes")) else return r) := rli_wrong [] (buf [bytesV (List.replicate 201 97 ++ [10])]) (by decide +kernel)
/-- The end of the time is like the end of the connection. -/
theorem rli_wrong6 : ¬Each0 ImapReadlineAt (fun n => tryX (imapReadline n) ["TimeoutError"] fun _ => return b8 "") := rli_wrong [.error (builtinX "TimeoutError" ["OSError"])] (buf []) (by decide +kernel)
/-- What the law says of a line of more than 1000000 bytes -/
theorem rli_long (n : Nat) (w : World) (s s1 s2 : S) (parts : List V) (t : T) (h1 : lineLoop n [] (.int 0) w s = (.ok parts, s1)) (h2 : joinB 0 parts [] w s1 = (.ok (bytesV t), s2)) (h : 1000000 < t.length) : imapReadline n w s = (.error (errX (cs "got more than 1000000 bytes")), s2) :=
  let q := ((imapReadline_iff (n := n) (w := w) (s := s)).2 rfl (.ok parts, s1) ((lineLoop_iff _ _ _ _).2 h1.symm)).2 parts s1 rfl
  ((q (.ok (bytesV t), s2) ((joinB_iff _ _ _ _).2 h2.symm)).2 _ s2 rfl t rfl).1 h
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im
