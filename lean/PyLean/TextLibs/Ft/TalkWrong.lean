import PyLean.TextLibs.Po.Wrong
import PyLean.TextLibs.Ft.Talk

/-! The laws of Ft/Talk.lean (Lib/ftplib.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

def attrsF : List String := ["self.debugging", "self.host", "self.port", "self.maxline", "self.sock", "self.file", "self.welcome", "self.passiveserver", "self.lastresp", "self.af", "self.encoding", "self.timeout", "self.source_address", "self.context", "self._prot_p", "the refusal"]
def ReplyHere : Prop := L0 FtpWelcomeAt ftpWelcome ∧ L1 (SetTo "debugging") (setTo "debugging") ∧ L1 (SetTo "passiveserver") (setTo "passiveserver") ∧ L1 SanitizeAt sanitize ∧ L1 FtpPutAt ftpPut ∧ L1 FtpCmdAt ftpCmd ∧ L0 FtpLineAt ftpLine ∧ Each0 GetMultiAt getMulti ∧ L0 FtpRespAt ftpResp ∧ L0 VoidRespAt voidResp ∧
  L0 FtpAbortAt ftpAbort ∧ L1 (PutThen "self.getresp") (putThen "self.getresp") ∧ L1 (PutThen "self.voidresp") (putThen "self.voidresp")
theorem replyHere : ReplyHere := ⟨fun _ _ => ftpWelcome_iff.2 rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => sanitize_iff.2 rfl, fun _ _ _ => ftpPut_iff.2 rfl, fun _ _ _ => ftpCmd_iff.2 rfl, fun _ _ => ftpLine_iff.2 rfl, ⟨fun _ _ _ => getMulti_iff.2 rfl, getMulti_settled⟩, fun _ _ => ftpResp_iff.2 rfl, fun _ _ => voidResp_iff.2 rfl,
  fun _ _ => ftpAbort_iff.2 rfl, fun _ _ _ => putThen_iff.2 rfl, fun _ _ _ => putThen_iff.2 rfl⟩
/-- The arguments are not looked at. -/
def ExitLaw (p : List V → M V) : Prop := ∀ a, L0 FtpExitAt (p a)
def OrdersHere : Prop := EnterLaw imapEnter ∧ ExitLaw ftpExit ∧ L1 (Plus "self.voidcmd" "ACCT ") (plus "self.voidcmd" "ACCT ") ∧ L2 RenameAt rename ∧ L1 DeleteAt delete ∧ L1 CwdAt cwd ∧ L1 SizeAt sizeC ∧ L1 MkdAt mkd ∧ L1 (Plus "self.voidcmd" "RMD ") (plus "self.voidcmd" "RMD ") ∧ L0 PwdAt pwd ∧ L0 FtpQuitAt ftpQuit ∧ L0 FtpCloseAt ftpClose
theorem ordersHere : OrdersHere := ⟨fun _ _ => rfl, fun a _ _ => (ftpExit_iff (a := a)).2 rfl, fun _ _ _ => plus_iff.2 rfl, fun _ _ _ _ => rename_iff.2 rfl, fun _ _ _ => delete_iff.2 rfl, fun _ _ _ => cwd_iff.2 rfl, fun _ _ _ => sizeC_iff.2 rfl, fun _ _ _ => mkd_iff.2 rfl, fun _ _ _ => plus_iff.2 rfl, fun _ _ => pwd_iff.2 rfl, fun _ _ => ftpQuit_iff.2 rfl, fun _ _ => ftpClose_iff.2 rfl⟩
def ParseHere : Prop := L1 Parse150At parse150 ∧ L1 Parse227At parse227 ∧ L2 Parse229At parse229 ∧ L1 Parse257At parse257 ∧ L1 PrintLineAt printLine
theorem parseHere : ParseHere := ⟨fun _ _ _ => parse150_iff.2 rfl, fun _ _ _ => parse227_iff.2 rfl, fun _ _ _ _ => parse229_iff.2 rfl, fun _ _ _ => parse257_iff.2 rfl, fun _ _ _ => printLine_iff.2 rfl⟩

/-! ### The talk with the server -/
def say_ (t : String) : A := .ok (st t)
def hi (n : Int) : S := have_ [("self.debugging", .int n), ("self.welcome", st "220 hi")]
theorem fwe_wrong {p : M V} (l s) (d : look attrsF (p (tell l) s) ≠ look attrsF (ftpWelcome (tell l) s)) : ¬L0 FtpWelcomeAt p := no0 ftpWelcome_iff attrsF _ _ d
/-- Nothing is printed. -/
theorem fwe_wrong1 : ¬L0 FtpWelcomeAt (fa "welcome") := fwe_wrong [] (hi 1) (by decide +kernel)
/-- It is printed as it is. -/
theorem fwe_wrong2 : ¬L0 FtpWelcomeAt (do let v ← fa "welcome"; let _ ← call "print" [st "*welcome*", v]; return v) := fwe_wrong [] (hi 1) (by decide +kernel)
/-- The clean text is given. -/
theorem fwe_wrong3 : ¬L0 FtpWelcomeAt (do let _ ← ftpWelcome; call "self.sanitize" [← fa "welcome"]) := fwe_wrong [] (hi 0) (by decide +kernel)
/-- Without a connection it is an error. -/
theorem fwe_wrong4 : ¬L0 FtpWelcomeAt (pop "welcome") := fwe_wrong [] e0 (by decide +kernel)
theorem sdl_wrong {n : String} {p : V → M V} (v s) (d : look attrsF (p v (tell []) s) ≠ look attrsF (setTo n v (tell []) s)) : ¬L1 (SetTo n) p := no1 (m := setTo n) Iff.rfl v attrsF _ _ d
/-- The level becomes an int. -/
theorem sdl_wrong1 : ¬L1 (SetTo "debugging") (fun v => do setTo "debugging" (← call "int" [v])) := sdl_wrong (st "2") e0 (by decide +kernel)
/-- The old level is given. -/
theorem sdl_wrong2 : ¬L1 (SetTo "debugging") (fun v => do let o ← fa "debugging"; let _ ← setTo "debugging" v; return o) := sdl_wrong (.int 2) e0 (by decide +kernel)
/-- Another attribute, that of the module poplib -/
theorem sdl_wrong3 : ¬L1 (SetTo "debugging") (setTo "_debugging") := sdl_wrong (.int 2) e0 (by decide +kernel)
/-- The value becomes a bool. -/
theorem spa_wrong1 : ¬L1 (SetTo "passiveserver") (fun v => do ifV v (setTo "passiveserver" (.bool true)) (setTo "passiveserver" (.bool false))) := sdl_wrong (.int 1) e0 (by decide +kernel)
/-- The sense is the other one. -/
theorem spa_wrong2 : ¬L1 (SetTo "passiveserver") (fun v => do ifV v (setTo "passiveserver" (.bool false)) (setTo "passiveserver" (.bool true))) := sdl_wrong (.bool true) e0 (by decide +kernel)
/-- The value is not looked at. -/
theorem spa_wrong3 : ¬L1 (SetTo "passiveserver") (fun _ => setTo "passiveserver" (.bool true)) := sdl_wrong (.bool false) e0 (by decide +kernel)
theorem san_wrong {p : V → M V} (v l) (d : look attrsF (p v (tell l) e0) ≠ look attrsF (sanitize v (tell l) e0)) : ¬L1 SanitizeAt p := no1 sanitize_iff v attrsF _ _ d
/-- The password is shown. -/
theorem san_wrong1 : ¬L1 SanitizeAt (fun v => do return .str (← reprN 9 v)) := san_wrong (st "PASS ab\r\n") [] (by decide +kernel)
/-- The end is hidden too. -/
theorem san_wrong2 : ¬L1 SanitizeAt (fun v => if v = st "PASS ab\r\n" then return st "'PASS ****'" else sanitize v) := san_wrong (st "PASS ab\r\n") [] (by decide +kernel)
/-- The number of the stars is always the same. -/
theorem san_wrong3 : ¬L1 SanitizeAt (fun v => if v = st "PASS ab" then return st "'PASS ********'" else sanitize v) := san_wrong (st "PASS ab") [] (by decide +kernel)
/-- Small letters are not looked for. -/
theorem san_wrong4 : ¬L1 SanitizeAt (fun v => do let h ← sliceOf v "[:5]" (List.take 5); let v ← ifV (← inSet ["PASS "] h) (hidden v) (return v); return .str (← reprN 9 v)) := san_wrong (st "pass ab") [] (by decide +kernel)
/-- A blank at the end of the password is part of the end. -/
theorem san_wrong5 : ¬L1 SanitizeAt (fun v => if v = st "PASS a " then return st "'PASS * '" else sanitize v) := san_wrong (st "PASS a ") [] (by decide +kernel)
def wire (n : Int) : S := have_ [("self.debugging", .int n), ("self.sock", .obj 1), ("self.file", .obj 2), ("self.encoding", st "utf-8")]
def no0F : A := .ok (.bool false)
theorem fpu_wrong {p : V → M V} (v l s) (d : look attrsF (p v (tell l) s) ≠ look attrsF (ftpPut v (tell l) s)) : ¬L1 FtpPutAt p := no1 ftpPut_iff v attrsF _ _ d
/-- A line with a CR or an LF is sent. -/
theorem fpu_wrong1 : ¬L1 FtpPutAt sendLine := fpu_wrong (st "a\nb") sendT (wire 0) (by decide +kernel)
/-- Only CR and LF together are refused. -/
theorem fpu_wrong2 : ¬L1 FtpPutAt (fun v => do ifV (← hasWord "\r\n" v) (raise newline) (sendLine v)) := fpu_wrong (st "a\rb") sendT (wire 0) (by decide +kernel)
/-- The encoding is latin-1, as before 3.9. -/
theorem fpu_wrong3 : ¬L1 FtpPutAt (fun v => seen "self.encoding" (st "latin-1") (ftpPut v)) := fpu_wrong (st "é") sendT (have_ [("self.sock", .obj 1), ("self.encoding", st "utf-8")]) (by decide +kernel)
/-- There is no audit. -/
theorem fpu_wrong4 : ¬L1 FtpPutAt (fun v => without "sys.audit" (ftpPut v)) := fpu_wrong (st "a") sendT (wire 0) (by decide +kernel)
/-- The line is shown at the level 1 too. -/
theorem fpu_wrong5 : ¬L1 FtpPutAt (fun v => seen "self.debugging" (.int 2) (ftpPut v)) := fpu_wrong (st "a") sendT (have_ [("self.debugging", .int 1), ("self.sock", .obj 1), ("self.encoding", st "utf-8")]) (by decide +kernel)
/-- 'UTF-8' is taken for latin-1, and so is every name but 'utf-8'. -/
theorem fpu_wrong10 : ¬L1 FtpPutAt (fun v => seen "self.encoding" (st "latin-1") (ftpPut v)) := fpu_wrong (st "é") sendT (have_ [("self.sock", .obj 1), ("self.encoding", st "UTF-8")]) (by decide +kernel)
/-- 'Latin1' is taken for utf-8. -/
theorem fpu_wrong11 : ¬L1 FtpPutAt (fun v => seen "self.encoding" (st "utf-8") (ftpPut v)) := fpu_wrong (st "é") sendT (have_ [("self.sock", .obj 1), ("self.encoding", st "Latin1")]) (by decide +kernel)
/-- What the names are for CPython -/
theorem names_run : (["utf-8", "UTF-8", "utf8", "UTF_8", " utf 8 ", "Utf--8"].all fun t => utf8E (st t)) = true ∧ (["utf-16", "u8", "8", "", "utf.8"].all fun t => !utf8E (st t)) = true ∧
    (["ascii", "ASCII", "us-ascii"].all fun t => asciiE (st t)) = true ∧ (["latin1", "Latin-1", "ISO-8859-1", "iso8859_1"].all fun t => latinE (st t)) = true ∧ latinE (st "iso-8859-15") = false := by decide +kernel
/-- The end is an LF alone. -/
theorem fpu_wrong6 : ¬L1 FtpPutAt (fun v => relog "call" (fun c => { c with args := [.obj 3, b8 "a\n"] }) (ftpPut v)) := fpu_wrong (st "a") sendT (wire 0) (by decide +kernel)
/-- The encoding is read before encode is looked up, so that its own error comes first. -/
theorem fpu_wrong7 : ¬L1 FtpPutAt (fun v => do let _ ← fa "encoding"; ftpPut v) := fpu_wrong (.obj 5) [no0F, no0F, .ok .none, .ok (.obj 6), .ok (.obj 3), .error (attrX (.obj 6) "encode")] (have_ [("self.sock", .obj 1)]) (by decide +kernel)
theorem fcm_wrong {p : V → M V} (v l s) (d : look attrsF (p v (tell l) s) ≠ look attrsF (ftpCmd v (tell l) s)) : ¬L1 FtpCmdAt p := no1 ftpCmd_iff v attrsF _ _ d
/-- The line is printed as it is, a password too. -/
theorem fcm_wrong1 : ¬L1 FtpCmdAt (fun v => do let _ ← call "print" [st "*cmd*", v]; let _ ← call "self.putline" [v]; return .none) := fcm_wrong (st "PASS a") [] (hi 1) (by decide +kernel)
/-- Nothing is printed. -/
theorem fcm_wrong2 : ¬L1 FtpCmdAt (fun v => do let _ ← call "self.putline" [v]; return .none) := fcm_wrong (st "a") [] (hi 1) (by decide +kernel)
/-- The answer of putline is given. -/
theorem fcm_wrong3 : ¬L1 FtpCmdAt (fun v => call "self.putline" [v]) := fcm_wrong (st "a") [.ok (.int 1)] (hi 0) (by decide +kernel)
/-- An error of the sending is passed over. -/
theorem fcm_wrong4 : ¬L1 FtpCmdAt (fun v => tryX (ftpCmd v) ["Exception"] fun _ => return .none) := fcm_wrong (st "a") [boom] (hi 0) (by decide +kernel)
theorem fli_wrong {p : M V} (l s) (d : look attrsF (p (tell l) s) ≠ look attrsF (ftpLine (tell l) s)) : ¬L0 FtpLineAt p := no0 ftpLine_iff attrsF _ _ d
/-- The sum is made before readline is looked up. -/
theorem fli_wrong9 : ¬L0 FtpLineAt (do let _ ← addM (← fa "maxline") (.int 1); ftpLine) := fli_wrong [.error (attrX (.obj 2) "readline")] (have_ [("self.maxline", .none), ("self.file", .obj 2)]) (by decide +kernel)
/-- The end of the connection is an empty line. -/
theorem fli_wrong1 : ¬L0 FtpLineAt (tryX ftpLine ["EOFError"] fun _ => return st "") := fli_wrong [.ok (.obj 3), say_ ""] (wire 0) (by decide +kernel)
/-- Every blank at the end is cut. -/
theorem fli_wrong2 : ¬L0 FtpLineAt (do stripE (← ftpLine)) := fli_wrong [.ok (.obj 3), say_ "a \r\n"] (wire 0) (by decide +kernel)
/-- Only CR LF is an end. -/
theorem fli_wrong3 : ¬L0 FtpLineAt (do let line ← readTo (← fa "file"); ifV (← eqT (← sliceOf line "[-2:]" fun l => l.drop (l.length - 2)) "\r\n") (sliceOf line "[:-2]" fun l => l.take (l.length - 2)) (return line)) := fli_wrong [.ok (.obj 3), say_ "a\n"] (wire 0) (by decide +kernel)
/-- The limit is always 8192. -/
theorem fli_wrong4 : ¬L0 FtpLineAt (unseen "self.maxline" ftpLine) := fli_wrong [.ok (.obj 3), say_ "abc"] (have_ [("self.maxline", .int 1), ("self.file", .obj 2)]) (by decide +kernel)
/-- As many bytes as the limit has are read, so that a line that is too long is cut. -/
theorem fli_wrong5 : ¬L0 FtpLineAt (relog "call" (fun c => { c with args := [.obj 3, .int 8192] }) ftpLine) := fli_wrong [.ok (.obj 3), say_ "a\r\n"] (wire 0) (by decide +kernel)
/-- A line that is too long is an error of the protocol. -/
theorem fli_wrong6 : ¬L0 FtpLineAt (tryX ftpLine ["Error"] fun e => raise (ftpX "error_proto" e.text)) := fli_wrong [.ok (.obj 3), say_ "abc"] (have_ [("self.maxline", .int 1), ("self.file", .obj 2)]) (by decide +kernel)
/-- A maxline that has become None is written as 0. -/
theorem fli_wrong7 : ¬L0 FtpLineAt (tryX ftpLine ["TypeError"] fun _ => raise (moreThan (cs "0"))) := fli_wrong [.ok (.obj 3), .ok (.int 1), say_ "ab", .ok (.bool true)] (have_ [("self.maxline", .none), ("self.file", .obj 2)]) (by decide +kernel)
/-- A TypeError of the object that maxline is comes out as it is. -/
theorem fli_wrong8 : ¬L0 FtpLineAt (tryX ftpLine ["TypeError"] fun _ => raise (typeX (cs "x"))) := fli_wrong [.ok (.obj 3), .ok (.int 1), say_ "ab", .ok (.bool true), .error (typeX (cs "x"))] (have_ [("self.maxline", .obj 7), ("self.file", .obj 2)]) (by decide +kernel)
theorem fml_wrong {p : Nat → M V} (l) (d : look attrsF (p 4 (tell l) e0) ≠ look attrsF (getMulti 4 (tell l) e0)) : ¬Each0 GetMultiAt p := fun L => no0 (At := GetMultiAt 4) (m := getMulti 4) getMulti_iff attrsF _ _ d (L.1 4)
/-- Only the first line is read. -/
theorem fml_wrong1 : ¬Each0 GetMultiAt (fun _ => call "self.getline") := fml_wrong [say_ "220-a", say_ "220 b"] (by decide +kernel)
/-- The lines are joined without an LF. -/
theorem fml_wrong2 : ¬Each0 GetMultiAt (fun n => do let r ← getMulti n; if r = st "220-a\n220 b" then return st "220-a220 b" else return r) := fml_wrong [say_ "220-a", say_ "220 b"] (by decide +kernel)
/-- The second line is the last one. -/
theorem fml_wrong3 : ¬Each0 GetMultiAt (fun _ => do let a ← call "self.getline"; let b ← call "self.getline"; addM a (← addM (st "\n") b)) := fml_wrong [say_ "220-a", say_ "221 b", say_ "220 c"] (by decide +kernel)
/-- A line with the code and '-' ends the answer. -/
theorem fml_wrong4 : ¬Each0 GetMultiAt (fun _ => do let a ← call "self.getline"; ifV (← eqT (← fourth a) "-") (do let c ← three a; let b ← call "self.getline"; let r ← addM a (← addM (st "\n") b); ifV (← eqRaw (← three b) c) (return r) (raise fuelX)) (return a)) := fml_wrong [say_ "220-a", say_ "220-b", say_ "220 c"] (by decide +kernel)
/-- Only the last line is given. -/
theorem fml_wrong5 : ¬Each0 GetMultiAt (fun n => do let r ← getMulti n; if r = st "220-a\n220 b" then return st "220 b" else return r) := fml_wrong [say_ "220-a", say_ "220 b"] (by decide +kernel)
theorem frs_wrong {p : M V} (l s) (d : look attrsF (p (tell l) s) ≠ look attrsF (ftpResp (tell l) s)) : ¬L0 FtpRespAt p := no0 ftpResp_iff attrsF _ _ d
/-- 4 is an error for good. -/
theorem frs_wrong1 : ¬L0 FtpRespAt (tryX ftpResp ["error_temp"] fun e => raise (ftpX "error_perm" e.text)) := frs_wrong [say_ "426 x"] (hi 0) (by decide +kernel)
/-- 3 is an error. -/
theorem frs_wrong2 : ¬L0 FtpRespAt (do let r ← ftpResp; if r = st "331 x" then refuse "error_reply" r else return r) := frs_wrong [say_ "331 x"] (hi 0) (by decide +kernel)
/-- Something else is given. -/
theorem frs_wrong3 : ¬L0 FtpRespAt (tryX ftpResp ["error_proto"] fun _ => return st "x") := frs_wrong [say_ "x"] (hi 0) (by decide +kernel)
/-- lastresp stays. -/
theorem frs_wrong4 : ¬L0 FtpRespAt (do let r ← ftpResp; set "self.lastresp" (st ""); return r) := frs_wrong [say_ "200 x"] (hi 0) (by decide +kernel)
/-- lastresp is the whole answer. -/
theorem frs_wrong5 : ¬L0 FtpRespAt (do let r ← ftpResp; set "self.lastresp" r; return r) := frs_wrong [say_ "200 x"] (hi 0) (by decide +kernel)
/-- The error has the code alone. -/
theorem frs_wrong6 : ¬L0 FtpRespAt (tryX ftpResp ["error_perm"] fun e => raise (ftpX "error_perm" (e.text.take 3))) := frs_wrong [say_ "550 x"] (hi 0) (by decide +kernel)
theorem fvr_wrong {p : M V} (l) (d : look attrsF (p (tell l) e0) ≠ look attrsF (voidResp (tell l) e0)) : ¬L0 VoidRespAt p := no0 voidResp_iff attrsF _ _ d
/-- Every good answer is taken. -/
theorem fvr_wrong1 : ¬L0 VoidRespAt (call "self.getresp") := fvr_wrong [say_ "331 x"] (by decide +kernel)
/-- The error is that of the protocol. -/
theorem fvr_wrong2 : ¬L0 VoidRespAt (tryX voidResp ["error_reply"] fun e => raise (ftpX "error_proto" e.text)) := fvr_wrong [say_ "331 x"] (by decide +kernel)
/-- Nothing is given. -/
theorem fvr_wrong3 : ¬L0 VoidRespAt (do let _ ← voidResp; return .none) := fvr_wrong [say_ "200 x"] (by decide +kernel)
/-- Only 200 is good. -/
theorem fvr_wrong4 : ¬L0 VoidRespAt (do let r ← call "self.getresp"; ifV (← neT (← three r) "200") (refuse "error_reply" r) (return r)) := fvr_wrong [say_ "226 x"] (by decide +kernel)
theorem fab_wrong {p : M V} (l s) (d : look attrsF (p (tell l) s) ≠ look attrsF (ftpAbort (tell l) s)) : ¬L0 FtpAbortAt p := no0 ftpAbort_iff attrsF _ _ d
/-- The line does not go out of band. -/
theorem fab_wrong1 : ¬L0 FtpAbortAt (relog "call" (fun c => { c with args := [.obj 3, abor] }) ftpAbort) := fab_wrong [.ok (.obj 3), okN, say_ "226 x"] (wire 0) (by decide +kernel)
/-- An answer with 2 is enough. -/
theorem fab_wrong2 : ¬L0 FtpAbortAt (tryX ftpAbort ["error_proto"] fun e => return .str e.text) := fab_wrong [.ok (.obj 3), okN, say_ "200 x"] (wire 0) (by decide +kernel)
/-- 426 is an error. -/
theorem fab_wrong3 : ¬L0 FtpAbortAt (do let r ← ftpAbort; if r = st "426 x" then refuse "error_temp" r else return r) := fab_wrong [.ok (.obj 3), okN, say_ "426 x"] (wire 0) (by decide +kernel)
/-- The line goes by putcmd. -/
theorem fab_wrong4 : ¬L0 FtpAbortAt (do let _ ← call "self.putcmd" [st "ABOR"]; aborted) := fab_wrong [okN, say_ "226 x"] (wire 0) (by decide +kernel)
theorem fse_wrong {f : String} {p : V → M V} (v l) (d : look attrsF (p v (tell l) e0) ≠ look attrsF (putThen f v (tell l) e0)) : ¬L1 (PutThen f) p := no1 putThen_iff v attrsF _ _ d
/-- Only an answer with 2 is good. -/
theorem fse_wrong1 : ¬L1 (PutThen "self.getresp") (putThen "self.voidresp") := fse_wrong (st "a") [] (by decide +kernel)
/-- No answer is read. -/
theorem fse_wrong2 : ¬L1 (PutThen "self.getresp") (fun v => call "self.putcmd" [v]) := fse_wrong (st "a") [] (by decide +kernel)
/-- The line is not told at debugging 1. -/
theorem fse_wrong3 : ¬L1 (PutThen "self.getresp") (fun v => do let _ ← call "self.putline" [v]; call "self.getresp") := fse_wrong (st "a") [] (by decide +kernel)
/-- Every good answer is taken. -/
theorem fvo_wrong1 : ¬L1 (PutThen "self.voidresp") (putThen "self.getresp") := fse_wrong (st "a") [] (by decide +kernel)
/-- No answer is read. -/
theorem fvo_wrong2 : ¬L1 (PutThen "self.voidresp") (fun v => call "self.putcmd" [v]) := fse_wrong (st "a") [] (by decide +kernel)
/-- Nothing is given. -/
theorem fvo_wrong3 : ¬L1 (PutThen "self.voidresp") (fun v => do let _ ← putThen "self.voidresp" v; return .none) := fse_wrong (st "a") [okN, say_ "200 x"] (by decide +kernel)

/-! ### The commands -/
def openS : S := have_ [("self.sock", .obj 1), ("self.file", .obj 2)]
theorem fex_wrong {p : List V → M V} (a l s) (d : look attrsF (p a (tell l) s) ≠ look attrsF (ftpExit a (tell l) s)) : ¬ExitLaw p := fun L => no0 (At := FtpExitAt) (ftpExit_iff (a := a)) attrsF _ _ d (L a)
/-- Every error of quit is passed over. -/
theorem fex_wrong1 : ¬ExitLaw (fun a => tryX (ftpExit a) ["Exception"] fun _ => return .none) := fex_wrong [] [boom] openS (by decide +kernel)
/-- The connection stays open when quit fails. -/
theorem fex_wrong2 : ¬ExitLaw (fun a => without "self.close" (ftpExit a)) := fex_wrong [] [.error osX] openS (by decide +kernel)
/-- An exception of the body is swallowed. -/
theorem fex_wrong3 : ¬ExitLaw (fun a => do let _ ← ftpExit a; return .bool true) := fex_wrong [cls "ValueError"] [] e0 (by decide +kernel)
/-- quit is sent without a connection too. -/
theorem fex_wrong4 : ¬ExitLaw (fun a => seen "self.sock" (.obj 1) (ftpExit a)) := fex_wrong [] [] e0 (by decide +kernel)
/-- An EOFError goes on. -/
theorem fex_wrong5 : ¬ExitLaw (fun _ => do let _ ← ifOpen (endsM (tryX (call "self.quit") ["OSError"] fun _ => return .none) (ifOpen (call "self.close"))); return .none) := fex_wrong [] [.error eofX] openS (by decide +kernel)
/-- For a command with one argument: another word, one without its blank, an answer that is not looked at, and str() for a sum -/
def PlusWrong (f g lead other bare : String) : Prop := ¬L1 (Plus f lead) (plus f other) ∧ ¬L1 (Plus f lead) (plus f bare) ∧ ¬L1 (Plus f lead) (plus g lead) ∧ ¬L1 (Plus f lead) (fun v => do call f [.str (cs lead ++ (← strN v))])
theorem plus_wrong {f lead : String} {p : V → M V} (v l) (d : look [] (p v (tell l) e0) ≠ look [] (plus f lead v (tell l) e0)) : ¬L1 (Plus f lead) p := no1 plus_iff v [] _ _ d
theorem acct_wrong : PlusWrong "self.voidcmd" "self.sendcmd" "ACCT " "PASS " "ACCT" := ⟨plus_wrong (st "a") [] (by decide +kernel), plus_wrong (st "a") [] (by decide +kernel), plus_wrong (st "a") [] (by decide +kernel), plus_wrong (.int 5) [] (by decide +kernel)⟩
theorem rmd_wrong : PlusWrong "self.voidcmd" "self.sendcmd" "RMD " "DELE " "RMD" := ⟨plus_wrong (st "a") [] (by decide +kernel), plus_wrong (st "a") [] (by decide +kernel), plus_wrong (st "a") [] (by decide +kernel), plus_wrong (.int 5) [] (by decide +kernel)⟩
theorem ren_wrong {p : V → V → M V} (l) (d : look attrsF (p (st "a") (st "b") (tell l) e0) ≠ look attrsF (rename (st "a") (st "b") (tell l) e0)) : ¬L2 RenameAt p := no2 rename_iff _ _ attrsF _ _ d
/-- The two names change places. -/
theorem ren_wrong1 : ¬L2 RenameAt (fun a b => rename b a) := ren_wrong [say_ "350 x"] (by decide +kernel)
/-- The first answer is not looked at. -/
theorem ren_wrong2 : ¬L2 RenameAt (fun a b => do let _ ← plus "self.sendcmd" "RNFR " a; plus "self.voidcmd" "RNTO " b) := ren_wrong [say_ "250 x"] (by decide +kernel)
/-- The first command has to have an answer with 2. -/
theorem ren_wrong3 : ¬L2 RenameAt (fun a b => do let _ ← plus "self.voidcmd" "RNFR " a; plus "self.voidcmd" "RNTO " b) := ren_wrong [say_ "350 x"] (by decide +kernel)
/-- The first answer is given. -/
theorem ren_wrong4 : ¬L2 RenameAt (fun a b => do let _ ← rename a b; return st "350 x") := ren_wrong [say_ "350 x", say_ "250 y"] (by decide +kernel)
theorem fde_wrong {p : V → M V} (l) (d : look attrsF (p (st "a") (tell l) e0) ≠ look attrsF (delete (st "a") (tell l) e0)) : ¬L1 DeleteAt p := no1 delete_iff _ attrsF _ _ d
/-- Every answer with 2 is good. -/
theorem fde_wrong1 : ¬L1 DeleteAt (plus "self.voidcmd" "DELE ") := fde_wrong [say_ "250 x"] (by decide +kernel)
/-- 200 is an error. -/
theorem fde_wrong2 : ¬L1 DeleteAt (fun a => do let r ← delete a; ifV (← neT (← three r) "250") (refuse "error_reply" r) (return r)) := fde_wrong [say_ "200 x"] (by decide +kernel)
/-- Nothing is given. -/
theorem fde_wrong3 : ¬L1 DeleteAt (fun a => do let _ ← delete a; return .none) := fde_wrong [say_ "250 x"] (by decide +kernel)
/-- The answer is not looked at. -/
theorem fde_wrong4 : ¬L1 DeleteAt (plus "self.sendcmd" "DELE ") := fde_wrong [say_ "226 x"] (by decide +kernel)
theorem fcw_wrong {p : V → M V} (v l) (d : look attrsF (p (st v) (tell l) e0) ≠ look attrsF (cwd (st v) (tell l) e0)) : ¬L1 CwdAt p := no1 cwd_iff _ attrsF _ _ d
/-- '..' is a name as every other one. -/
theorem fcw_wrong1 : ¬L1 CwdAt (plus "self.voidcmd" "CWD ") := fcw_wrong ".." [] (by decide +kernel)
/-- '' is sent as it is. -/
theorem fcw_wrong2 : ¬L1 CwdAt (fun v => do ifV (← eqT v "..") (cdup v) (plus "self.voidcmd" "CWD " v)) := fcw_wrong "" [] (by decide +kernel)
/-- After every error CWD .. is sent. -/
theorem fcw_wrong3 : ¬L1 CwdAt (fun v => tryX (cwd v) ["error_perm"] fun _ => plus "self.voidcmd" "CWD " v) := fcw_wrong ".." [.error (ftpX "error_perm" (cs "550 x"))] (by decide +kernel)
/-- After no error CWD .. is sent. -/
theorem fcw_wrong4 : ¬L1 CwdAt (fun v => do ifV (← eqT v "..") (call "self.voidcmd" [st "CDUP"]) (cwd v)) := fcw_wrong ".." [.error (ftpX "error_perm" (cs "500 x"))] (by decide +kernel)
theorem fsi_wrong {p : V → M V} (l) (d : look attrsF (p (st "a") (tell l) e0) ≠ look attrsF (sizeC (st "a") (tell l) e0)) : ¬L1 SizeAt p := no1 sizeC_iff _ attrsF _ _ d
/-- The size is given as a text. -/
theorem fsi_wrong1 : ¬L1 SizeAt (fun a => do let r ← plus "self.sendcmd" "SIZE " a; ifV (← eqT (← three r) "213") (do stripE (← sliceOf r "[3:]" (List.drop 3))) (return .none)) := fsi_wrong [say_ "213 5"] (by decide +kernel)
/-- Another answer is an error. -/
theorem fsi_wrong2 : ¬L1 SizeAt (fun a => do let r ← plus "self.sendcmd" "SIZE " a; ifV (← eqT (← three r) "213") (do intE (← sliceOf r "[3:]" (List.drop 3))) (refuse "error_reply" r)) := fsi_wrong [say_ "200 x"] (by decide +kernel)
/-- What is no number is None. -/
theorem fsi_wrong3 : ¬L1 SizeAt (fun a => tryX (sizeC a) ["ValueError"] fun _ => return .none) := fsi_wrong [say_ "213 x"] (by decide +kernel)
/-- The whole answer is read as a number. -/
theorem fsi_wrong4 : ¬L1 SizeAt (fun a => do intE (← plus "self.sendcmd" "SIZE " a)) := fsi_wrong [say_ "213"] (by decide +kernel)
/-- For MKD: 257 is wanted, the answer is not read, None for '', and 2 is not looked at -/
theorem fmk_wrong {p : V → M V} (l) (d : look attrsF (p (st "a") (tell l) e0) ≠ look attrsF (mkd (st "a") (tell l) e0)) : ¬L1 MkdAt p := no1 mkd_iff _ attrsF _ _ d
theorem fmk_wrong1 : ¬L1 MkdAt (fun a => do call "parse257" [← plus "self.voidcmd" "MKD " a]) := fmk_wrong [say_ "250 x"] (by decide +kernel)
theorem fmk_wrong2 : ¬L1 MkdAt (plus "self.voidcmd" "MKD ") := fmk_wrong [say_ "257 \"a\""] (by decide +kernel)
theorem fmk_wrong3 : ¬L1 MkdAt (fun a => do let r ← mkd a; if r = st "" then return .none else return r) := fmk_wrong [say_ "250 x"] (by decide +kernel)
theorem fmk_wrong4 : ¬L1 MkdAt (fun a => do nameOf (← plus "self.sendcmd" "MKD " a)) := fmk_wrong [say_ "257 \"a\""] (by decide +kernel)
/-- The same for PWD, and another word -/
theorem fpw_wrong {p : M V} (l) (d : look attrsF (p (tell l) e0) ≠ look attrsF (pwd (tell l) e0)) : ¬L0 PwdAt p := no0 pwd_iff attrsF _ _ d
theorem fpw_wrong1 : ¬L0 PwdAt (do call "parse257" [← call "self.voidcmd" [st "PWD"]]) := fpw_wrong [say_ "250 x"] (by decide +kernel)
theorem fpw_wrong2 : ¬L0 PwdAt (call "self.voidcmd" [st "PWD"]) := fpw_wrong [say_ "257 \"a\""] (by decide +kernel)
theorem fpw_wrong3 : ¬L0 PwdAt (do let r ← pwd; if r = st "" then return .none else return r) := fpw_wrong [say_ "250 x"] (by decide +kernel)
theorem fpw_wrong4 : ¬L0 PwdAt (do nameOf (← call "self.voidcmd" [st "XPWD"])) := fpw_wrong [say_ "257 \"a\""] (by decide +kernel)
theorem fqu_wrong {p : M V} (l) (d : look attrsF (p (tell l) e0) ≠ look attrsF (ftpQuit (tell l) e0)) : ¬L0 FtpQuitAt p := no0 ftpQuit_iff attrsF _ _ d
/-- The connection stays open. -/
theorem fqu_wrong1 : ¬L0 FtpQuitAt (call "self.voidcmd" [st "QUIT"]) := fqu_wrong [say_ "221 x"] (by decide +kernel)
/-- The connection is closed after an error too. -/
theorem fqu_wrong2 : ¬L0 FtpQuitAt (endsM (call "self.voidcmd" [st "QUIT"]) (call "self.close")) := fqu_wrong [boom] (by decide +kernel)
/-- Nothing is given. -/
theorem fqu_wrong3 : ¬L0 FtpQuitAt (do let _ ← ftpQuit; return .none) := fqu_wrong [say_ "221 x"] (by decide +kernel)
theorem fcl_wrong {p : M V} (l s) (d : look attrsF (p (tell l) s) ≠ look attrsF (ftpClose (tell l) s)) : ¬L0 FtpCloseAt p := no0 ftpClose_iff attrsF _ _ d
/-- After an error of the file the socket stays open. -/
theorem fcl_wrong1 : ¬L0 FtpCloseAt (do let _ ← closeOne "file"; let _ ← closeOne "sock"; return .none) := fcl_wrong [boom] openS (by decide +kernel)
/-- An error of the file is passed over. -/
theorem fcl_wrong2 : ¬L0 FtpCloseAt (tryX ftpClose ["Exception"] fun _ => return .none) := fcl_wrong [boom] openS (by decide +kernel)
/-- The socket is shut down first. -/
theorem fcl_wrong3 : ¬L0 FtpCloseAt (do let _ ← method "shutdown" (← fa "sock") [.int 2]; ftpClose) := fcl_wrong [] openS (by decide +kernel)
/-- The attributes are kept. -/
theorem fcl_wrong4 : ¬L0 FtpCloseAt (do let k ← fa "sock"; let _ ← ftpClose; set "self.sock" k; return .none) := fcl_wrong [] openS (by decide +kernel)
/-- A second close is an error. -/
theorem fcl_wrong5 : ¬L0 FtpCloseAt (do let _ ← method "close" (← fa "file") []; ftpClose) := fcl_wrong [] e0 (by decide +kernel)

/-! ### The readers -/
theorem p15_wrong {p : V → M V} (t) (d : look attrsF (p (st t) (tell []) e0) ≠ look attrsF (parse150 (st t) (tell []) e0)) : ¬L1 Parse150At p := no1 parse150_iff _ attrsF _ _ d
/-- m, that takes the answer a for the text t -/
def takes (t : String) (a : V) (m : V → M V) (v : V) : M V := if v = st t then return a else m v
/-- One blank between 150 and the bracket is enough. -/
theorem p15_wrong1 : ¬L1 Parse150At (takes "150 (5 bytes)" (.int 5) parse150) := p15_wrong "150 (5 bytes)" (by decide +kernel)
/-- The first size counts. -/
theorem p15_wrong2 : ¬L1 Parse150At (takes "150 a (5 bytes) (6 bytes)" (.int 5) parse150) := p15_wrong "150 a (5 bytes) (6 bytes)" (by decide +kernel)
/-- Capital letters are not taken. -/
theorem p15_wrong3 : ¬L1 Parse150At (takes "150 a (5 BYTES)" .none parse150) := p15_wrong "150 a (5 BYTES)" (by decide +kernel)
/-- The size may stand in the second line. -/
theorem p15_wrong4 : ¬L1 Parse150At (takes "150 a\n (5 bytes)" (.int 5) parse150) := p15_wrong "150 a\n (5 bytes)" (by decide +kernel)
/-- Another code is None. -/
theorem p15_wrong5 : ¬L1 Parse150At (fun v => tryX (parse150 v) ["error_reply"] fun _ => return .none) := p15_wrong "125 a (5 bytes)" (by decide +kernel)
theorem p27_wrong {p : V → M V} (t) (d : look attrsF (p (st t) (tell []) e0) ≠ look attrsF (parse227 (st t) (tell []) e0)) : ¬L1 Parse227At p := no1 parse227_iff _ attrsF _ _ d
def addr (h : String) (p : Int) : V := Dt.tupleV [st h, .int p]
/-- The two bytes of the port change places. -/
theorem p27_wrong1 : ¬L1 Parse227At (takes "227 (1,2,3,4,5,6)" (addr "1.2.3.4" 1541) parse227) := p27_wrong "227 (1,2,3,4,5,6)" (by decide +kernel)
/-- A number above 255 is an error. -/
theorem p27_wrong2 : ¬L1 Parse227At (fun v => if v = st "227 (1,2,3,4,256,6)" then refuse "error_proto" v else parse227 v) := p27_wrong "227 (1,2,3,4,256,6)" (by decide +kernel)
/-- The brackets are wanted. -/
theorem p27_wrong3 : ¬L1 Parse227At (fun v => if v = st "227 1,2,3,4,5,6" then refuse "error_proto" v else parse227 v) := p27_wrong "227 1,2,3,4,5,6" (by decide +kernel)
/-- The last six of seven numbers count. -/
theorem p27_wrong4 : ¬L1 Parse227At (takes "227 9,1,2,3,4,5,6" (addr "1.2.3.4" 1286) parse227) := p27_wrong "227 9,1,2,3,4,5,6" (by decide +kernel)
/-- An answer without numbers is None. -/
theorem p27_wrong5 : ¬L1 Parse227At (fun v => tryX (parse227 v) ["error_proto"] fun _ => return .none) := p27_wrong "227 x" (by decide +kernel)
theorem p29_wrong {p : V → V → M V} (t) (d : look attrsF (p (st t) (addr "h" 1) (tell []) e0) ≠ look attrsF (parse229 (st t) (addr "h" 1) (tell []) e0)) : ¬L2 Parse229At p := no2 parse229_iff _ _ attrsF _ _ d
/-- Only | may stand between the parts. -/
theorem p29_wrong1 : ¬L2 Parse229At (fun v q => if v = st "229 (!!!5!)" then refuse "error_proto" v else parse229 v q) := p29_wrong "229 (!!!5!)" (by decide +kernel)
/-- The host of the answer is taken. -/
theorem p29_wrong2 : ¬L2 Parse229At (fun v q => if v = st "229 (|1|g|5|)" then return addr "g" 5 else parse229 v q) := p29_wrong "229 (|1|g|5|)" (by decide +kernel)
/-- The port of the peer is taken. -/
theorem p29_wrong3 : ¬L2 Parse229At (fun v q => do let r ← parse229 v q; return Dt.tupleV [← Po.nth 0 r, ← Po.nth 1 q]) := p29_wrong "229 (|||5|)" (by decide +kernel)
/-- The port is a text. -/
theorem p29_wrong4 : ¬L2 Parse229At (fun v q => do let _ ← parse229 v q; return Dt.tupleV [st "h", st "5"]) := p29_wrong "229 (|||5|)" (by decide +kernel)
/-- What is no port is an error of the protocol. -/
theorem p29_wrong5 : ¬L2 Parse229At (fun v q => tryX (parse229 v q) ["ValueError"] fun _ => refuse "error_proto" v) := p29_wrong "229 (|||x|)" (by decide +kernel)
theorem p57_wrong {p : V → M V} (t) (d : look attrsF (p (st t) (tell []) e0) ≠ look attrsF (parse257 (st t) (tell []) e0)) : ¬L1 Parse257At p := no1 parse257_iff _ attrsF _ _ d
/-- Two quotation marks end the name. -/
theorem p57_wrong1 : ¬L1 Parse257At (takes "257 \"a\"\"b\"" (st "a") parse257) := p57_wrong "257 \"a\"\"b\"" (by decide +kernel)
/-- Two quotation marks stay two. -/
theorem p57_wrong2 : ¬L1 Parse257At (takes "257 \"a\"\"b\"" (st "a\"\"b") parse257) := p57_wrong "257 \"a\"\"b\"" (by decide +kernel)
/-- A name without its end is ''. -/
theorem p57_wrong3 : ¬L1 Parse257At (takes "257 \"a" (st "") parse257) := p57_wrong "257 \"a" (by decide +kernel)
/-- An answer without a quotation mark is an error. -/
theorem p57_wrong4 : ¬L1 Parse257At (fun v => do let r ← parse257 v; if r = st "" then refuse "error_reply" v else return r) := p57_wrong "257 a" (by decide +kernel)
/-- Another code is ''. -/
theorem p57_wrong5 : ¬L1 Parse257At (fun v => tryX (parse257 v) ["error_reply"] fun _ => return st "") := p57_wrong "250 \"a\"" (by decide +kernel)
theorem pli_wrong {p : V → M V} (l) (d : look attrsF (p (st "a") (tell l) e0) ≠ look attrsF (printLine (st "a") (tell l) e0)) : ¬L1 PrintLineAt p := no1 printLine_iff _ attrsF _ _ d
/-- The line gets one more LF. -/
theorem pli_wrong1 : ¬L1 PrintLineAt (fun v => do let _ ← call "print" [← addM v (st "\n")]; return .none) := pli_wrong [] (by decide +kernel)
/-- Nothing is printed behind the line. -/
theorem pli_wrong2 : ¬L1 PrintLineAt (fun v => do let _ ← call "print" [v] [(cs "end", st "")]; return .none) := pli_wrong [] (by decide +kernel)
/-- The answer of print is given. -/
theorem pli_wrong3 : ¬L1 PrintLineAt (fun v => call "print" [v]) := pli_wrong [.ok (.int 1)] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft
