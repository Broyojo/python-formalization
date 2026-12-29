import PyLean.TextLibs.Im.LogWrong
import PyLean.TextLibs.Po.Wire

/-! The laws of Po/Wire.lean (Lib/poplib.py) for any function, and wrong functions that they refute: the lines and the commands -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs

def attrsP : List String := ["self.host", "self.port", "self._tls_established", "self.sock", "self.file", "self._debugging", "self.welcome", "self.context", "the refusal", "the missing key"]
def LinesHere : Prop := L1 PutLineAt putLine ∧ L1 PutCmdAt putCmd ∧ L0 GetLineAt getLineP ∧ L0 GetRespAt getResp ∧ Each0 GetLongAt getLong ∧ L1 (ThenAsk "self._getresp") shortCmd ∧ L1 (ThenAsk "self._getlongresp") longCmd
theorem linesHere : LinesHere := ⟨fun _ _ _ => putLine_iff.2 rfl, fun _ _ _ => putCmd_iff.2 rfl, fun _ _ => getLineP_iff.2 rfl, fun _ _ => getResp_iff.2 rfl, ⟨fun _ _ _ => getLong_iff.2 rfl, getLong_settled⟩, fun _ _ _ => thenAsk_iff.2 rfl, fun _ _ _ => thenAsk_iff.2 rfl⟩
/-- Left out: None -/
def Listed (name : String) (p : O → M V) : Prop := ∀ x v, Arg x .none v → ∀ w s, Listing name v w s (p x w s)
def listA (name : String) (x : O) : M V := listing name (dflt x .none)
def CommandsHere : Prop := L0 GetWelcomeAt getWelcome ∧ L1 SetDebugAt setDebug ∧ L1 (WithOne "self._shortcmd" "USER ") (withOne "self._shortcmd" "USER ") ∧ L1 (WithOne "self._shortcmd" "PASS ") (withOne "self._shortcmd" "PASS ") ∧ L0 StatAt stat ∧ Listed "LIST" (listA "LIST") ∧
  L1 (WithOne "self._longcmd" "RETR ") (withOne "self._longcmd" "RETR ") ∧ L1 (WithOne "self._shortcmd" "DELE ") (withOne "self._shortcmd" "DELE ") ∧ L0 (PlainShort "NOOP") (plainShort "NOOP") ∧ L0 (PlainShort "RSET") (plainShort "RSET") ∧ L0 QuitAt quit ∧
  L1 (WithOne "self._shortcmd" "RPOP ") (withOne "self._shortcmd" "RPOP ") ∧ L2 ApopAt apop ∧ L2 (WithTwo "self._longcmd" "TOP ") (withTwo "self._longcmd" "TOP ") ∧ Listed "UIDL" (listA "UIDL") ∧ L0 (PlainShort "UTF8") (plainShort "UTF8")
theorem commandsHere : CommandsHere := ⟨fun _ _ => getWelcome_iff.2 rfl, fun _ _ _ => rfl, fun _ _ _ => withOne_iff.2 rfl, fun _ _ _ => withOne_iff.2 rfl, fun _ _ => stat_iff.2 rfl, fun _ _ a _ _ => by rw [arg_iff.1 a]; exact listing_iff.2 rfl, fun _ _ _ => withOne_iff.2 rfl, fun _ _ _ => withOne_iff.2 rfl, fun _ _ => rfl, fun _ _ => rfl,
  fun _ _ => quit_iff.2 rfl, fun _ _ _ => withOne_iff.2 rfl, fun _ _ _ _ => apop_iff.2 rfl, fun _ _ _ _ => withTwo_iff.2 rfl, fun _ _ a _ _ => by rw [arg_iff.1 a]; exact listing_iff.2 rfl, fun _ _ => rfl⟩

/-! ### The lines -/
def calm (l : List (String × V)) : S := have_ (("self._debugging", .int 0) :: l)
def told (n : Int) (l : List (String × V)) : S := have_ (("self._debugging", .int n) :: l)
def sockS : S := calm [("self.sock", .obj 1), ("self.file", .obj 2)]
/-- The answers to sys.audit and to the question for sendall -/
def sendT : List A := [okN, .ok (.obj 3)]
theorem ptl_wrong {p : V → M V} (v l s) (d : look attrsP (p v (tell l) s) ≠ look attrsP (putLine v (tell l) s)) : ¬L1 PutLineAt p := no1 putLine_iff v attrsP _ _ d
/-- The end is a line feed alone. -/
theorem ptl_wrong1 : ¬L1 PutLineAt (fun v => relog "call" (fun c => { c with args := [.obj 3, b8 "a\n"] }) (putLine v)) := ptl_wrong (b8 "a") sendT sockS (by decide +kernel)
/-- There is no audit. -/
theorem ptl_wrong2 : ¬L1 PutLineAt (fun v => without "sys.audit" (putLine v)) := ptl_wrong (b8 "a") sendT sockS (by decide +kernel)
/-- An OSError of the socket is passed over. -/
theorem ptl_wrong3 : ¬L1 PutLineAt (fun v => tryX (putLine v) ["OSError"] fun _ => return .none) := ptl_wrong (b8 "a") (sendT ++ [.error osX]) sockS (by decide +kernel)
/-- The line is shown at the level 1 too. -/
theorem ptl_wrong4 : ¬L1 PutLineAt (fun v => seen "self._debugging" (.int 2) (putLine v)) := ptl_wrong (b8 "a") sendT (told 1 [("self.sock", .obj 1)]) (by decide +kernel)
/-- The answer of sendall is given. -/
theorem ptl_wrong5 : ¬L1 PutLineAt (fun v => do let _ ← putLine v; return .int 0) := ptl_wrong (b8 "a") sendT sockS (by decide +kernel)
theorem ptc_wrong {p : V → M V} (v l s) (d : look attrsP (p v (tell l) s) ≠ look attrsP (putCmd v (tell l) s)) : ¬L1 PutCmdAt p := no1 putCmd_iff v attrsP _ _ d
/-- Control characters are sent, as before 3.15. -/
theorem ptc_wrong1 : ¬L1 PutCmdAt (fun v => do let _ ← loud1 "*cmd*" v; let b ← coded v; let _ ← call "self._putline" [b]; return .none) := ptc_wrong (st "a\nb") [] (calm []) (by decide +kernel)
/-- 0x7F is no control character. -/
theorem ptc_wrong2 : ¬L1 PutCmdAt (fun v => if v = st "\x7f" then (do let _ ← call "self._putline" [b8 "\x7f"]; return .none) else putCmd v) := ptc_wrong (st "\x7f") [] (calm []) (by decide +kernel)
/-- A blank is refused. -/
theorem ptc_wrong3 : ¬L1 PutCmdAt (fun v => do let t ← octets (← coded v); if ∃ c ∈ t, c ≤ 32 then raise (valueX "Control characters not allowed in commands") else putCmd v) := ptc_wrong (st "USER a") [] (calm []) (by decide +kernel)
/-- The encoding is ASCII. -/
theorem ptc_wrong4 : ¬L1 PutCmdAt (fun v => if v = st "é" then raise (valueX "x") else putCmd v) := ptc_wrong (st "é") [] (calm []) (by decide +kernel)
/-- An encoding of self is not looked at. -/
theorem ptc_wrong5 : ¬L1 PutCmdAt (fun v => unseen "self.encoding" (putCmd v)) := ptc_wrong (st "é") [.ok (b8 "x")] (calm [("self.encoding", st "latin-1")]) (by decide +kernel)
/-- Only one spelling of UTF-8 is known: the others are asked for by bytes(). -/
theorem ptc_wrong9 : ¬L1 PutCmdAt (fun v w s => if s.attrs (cs "self.encoding") = some (st "utf8") then (do let _ ← call "bytes" [v, st "utf8"]; putCmd v : M V) w s else putCmd v w s) := ptc_wrong (st "a") [.ok (b8 "x")] (calm [("self.encoding", st "utf8")]) (by decide +kernel)
/-- The text of the error is another one. -/
theorem ptc_wrong6 : ¬L1 PutCmdAt (fun v => tryX (putCmd v) ["ValueError"] fun _ => raise (valueX "control characters")) := ptc_wrong (st "\n") [] (calm []) (by decide +kernel)
/-- The answer of _putline is given. -/
theorem ptc_wrong7 : ¬L1 PutCmdAt (fun v => do let _ ← loud1 "*cmd*" v; call "self._putline" [← coded v]) := ptc_wrong (st "a") [.ok (.int 1)] (calm []) (by decide +kernel)
/-- The line is looked at before the encoding. -/
theorem ptc_wrong8 : ¬L1 PutCmdAt (fun v => if v = .int 5 then raise (typeX (cs "encoding without a string argument")) else putCmd v) := ptc_wrong (.int 5) [] (calm [("self.encoding", .int 5)]) (by decide +kernel)
theorem gtl_wrong {p : M V} (l s) (d : look attrsP (p (tell l) s) ≠ look attrsP (getLineP (tell l) s)) : ¬L0 GetLineAt p := no0 getLineP_iff attrsP _ _ d
def lineA (t : String) : List A := [.ok (b8 t)]
/-- The limit is that of a file: 2048 bytes are asked for, and no line is too long. -/
theorem gtl_wrong1 : ¬L0 GetLineAt (relog "readline" (fun c => { c with args := [.obj 2, .int 2048] }) getLineP) := gtl_wrong (lineA "a\r\n") sockS (by decide +kernel)
/-- The end of the connection is an empty line. -/
theorem gtl_wrong2 : ¬L0 GetLineAt (tryX getLineP ["error_proto"] fun _ => return Dt.tupleV [b8 "", .int 0]) := gtl_wrong (lineA "") sockS (by decide +kernel)
/-- One byte is cut in any case. -/
def cutOne : M V := do let line ← method "readline" (← pop "file") [.int 2049]; return Dt.tupleV [← sliceOf line "[:-1]" List.dropLast, ← lenM line]
theorem gtl_wrong3 : ¬L0 GetLineAt cutOne := gtl_wrong (lineA "a\r\n") sockS (by decide +kernel)
/-- A CR at the front stays. -/
def crStays : M V := do
  let line ← method "readline" (← pop "file") [.int 2049]
  ifV (← eqRaw (← sliceOf line "[-2:]" fun l => l.drop (l.length - 2)) (bytesV [13, 10])) (do return Dt.tupleV [← sliceOf line "[:-2]" fun l => l.take (l.length - 2), ← lenM line]) (do return Dt.tupleV [← sliceOf line "[:-1]" List.dropLast, ← lenM line])
theorem gtl_wrong4 : ¬L0 GetLineAt crStays := gtl_wrong (lineA "\ra\n") sockS (by decide +kernel)
/-- The length is that of the line without its end. -/
theorem gtl_wrong5 : ¬L0 GetLineAt (do let r ← getLineP; let u ← nth 0 r; return Dt.tupleV [u, ← lenM u]) := gtl_wrong (lineA "a\r\n") sockS (by decide +kernel)
/-- The end of the connection is an EOFError. -/
theorem gtl_wrong6 : ¬L0 GetLineAt (tryX getLineP ["error_proto"] fun _ => raise (builtinX "EOFError" [])) := gtl_wrong (lineA "") sockS (by decide +kernel)
theorem gtr_wrong {p : M V} (l s) (d : look attrsP (p (tell l) s) ≠ look attrsP (getResp (tell l) s)) : ¬L0 GetRespAt p := no0 getResp_iff attrsP _ _ d
def pairA (t : String) (n : Int) : A := .ok (Dt.tupleV [b8 t, .int n])
/-- The pair is given, with the length. -/
theorem gtr_wrong1 : ¬L0 GetRespAt (do let p ← call "self._getline"; return p) := gtr_wrong [pairA "+OK" 5] (calm []) (by decide +kernel)
/-- An error of the server is an answer. -/
theorem gtr_wrong2 : ¬L0 GetRespAt (tryX getResp ["error_proto"] fun _ => return b8 "-ERR") := gtr_wrong [pairA "-ERR" 6] (calm []) (by decide +kernel)
/-- Only +OK is good. -/
theorem gtr_wrong3 : ¬L0 GetRespAt (do let r ← getResp; ifV (← startsB (cs "+OK") r) (return r) (refused r)) := gtr_wrong [pairA "+ x" 5] (calm []) (by decide +kernel)
/-- The exception does not have the line. -/
theorem gtr_wrong4 : ¬L0 GetRespAt (tryX getResp ["error_proto"] fun _ => refused (st "-ERR")) := gtr_wrong [pairA "-ERR x" 8] (calm []) (by decide +kernel)
/-- An empty line is good. -/
theorem gtr_wrong5 : ¬L0 GetRespAt (tryX getResp ["error_proto"] fun _ => return b8 "") := gtr_wrong [pairA "" 2] (calm []) (by decide +kernel)
theorem glr_wrong {p : Nat → M V} (l s) (d : look attrsP (p 4 (tell l) s) ≠ look attrsP (getLong 4 (tell l) s)) : ¬Each0 GetLongAt p := fun L => no0 (At := GetLongAt 4) (m := getLong 4) getLong_iff attrsP _ _ d (L.1 4)
def linesA (l : List A) : List A := .ok (b8 "+OK") :: l
/-- m, with the list and the sum of its answer changed -/
def mapped (f : List V → List V) (g : Int → Int) (m : M V) : M V := do let r ← m; let l ← nth 1 r; let n ← nth 2 r; return Dt.tupleV [← nth 0 r, V.list (f ((listOf l).getD [])), .int (g ((numOf n).getD 0))]
/-- The two dots stay. -/
theorem glr_wrong1 : ¬Each0 GetLongAt (fun n => mapped (List.map fun v => if v = b8 ".a" then b8 "..a" else v) id (getLong n)) := glr_wrong (linesA [pairA "..a" 5, pairA "." 3]) (calm []) (by decide +kernel)
/-- The dot that is taken away is counted. -/
theorem glr_wrong2 : ¬Each0 GetLongAt (fun n => mapped id (· + 1) (getLong n)) := glr_wrong (linesA [pairA "..a" 5, pairA "." 3]) (calm []) (by decide +kernel)
/-- The last line is in the list. -/
theorem glr_wrong3 : ¬Each0 GetLongAt (fun n => mapped (· ++ [b8 "."]) id (getLong n)) := glr_wrong (linesA [pairA "a" 3, pairA "." 3]) (calm []) (by decide +kernel)
/-- The length of the last line is counted. -/
theorem glr_wrong4 : ¬Each0 GetLongAt (fun n => mapped id (· + 3) (getLong n)) := glr_wrong (linesA [pairA "." 3]) (calm []) (by decide +kernel)
/-- An empty line ends the answer. -/
theorem glr_wrong5 : ¬Each0 GetLongAt (fun n => do let resp ← call "self._getresp"; let q ← unpack2 (← call "self._getline"); if q.1 = b8 "" then return Dt.tupleV [resp, V.list [], .int 0] else longLoop resp n q.1 q.2 [] (.int 0)) := glr_wrong (linesA [pairA "" 2, pairA "." 3]) (calm []) (by decide +kernel)
/-- Every dot at the front is taken away. -/
theorem glr_wrong6 : ¬Each0 GetLongAt (fun n => mapped (List.map fun v => if v = b8 ".a" then b8 "a" else v) id (getLong n)) := glr_wrong (linesA [pairA ".a" 4, pairA "." 3]) (calm []) (by decide +kernel)
theorem ask_wrong {f : String} {p m : V → M V} (h : m = thenAsk f) (v l s) (d : look attrsP (p v (tell l) s) ≠ look attrsP (m v (tell l) s)) : ¬L1 (ThenAsk f) p := by subst h; exact no1 thenAsk_iff v attrsP _ _ d
/-- The answer is that of the other kind. -/
theorem sho_wrong1 : ¬L1 (ThenAsk "self._getresp") longCmd := ask_wrong (m := shortCmd) rfl (st "NOOP") [] e0 (by decide +kernel)
/-- The answer is not read. -/
theorem sho_wrong2 : ¬L1 (ThenAsk "self._getresp") (fun v => call "self._putcmd" [v]) := ask_wrong (m := shortCmd) rfl (st "NOOP") [] e0 (by decide +kernel)
/-- An error of the sending is passed over. -/
theorem sho_wrong3 : ¬L1 (ThenAsk "self._getresp") (fun v => do let _ ← tryX (call "self._putcmd" [v]) ["Exception"] fun _ => return .none; call "self._getresp") := ask_wrong (m := shortCmd) rfl (st "NOOP") [boom] e0 (by decide +kernel)
/-- The line is sent without a look at it. -/
theorem sho_wrong4 : ¬L1 (ThenAsk "self._getresp") (fun v => do let _ ← call "self._putline" [v]; call "self._getresp") := ask_wrong (m := shortCmd) rfl (st "NOOP") [] e0 (by decide +kernel)
/-- The answer is that of the other kind. -/
theorem lng_wrong1 : ¬L1 (ThenAsk "self._getlongresp") shortCmd := ask_wrong (m := longCmd) rfl (st "LIST") [] e0 (by decide +kernel)
/-- The answer is not read. -/
theorem lng_wrong2 : ¬L1 (ThenAsk "self._getlongresp") (fun v => call "self._putcmd" [v]) := ask_wrong (m := longCmd) rfl (st "LIST") [] e0 (by decide +kernel)
/-- An error of the sending is passed over. -/
theorem lng_wrong3 : ¬L1 (ThenAsk "self._getlongresp") (fun v => do let _ ← tryX (call "self._putcmd" [v]) ["Exception"] fun _ => return .none; call "self._getlongresp") := ask_wrong (m := longCmd) rfl (st "LIST") [boom] e0 (by decide +kernel)
/-- The line is sent without a look at it. -/
theorem lng_wrong4 : ¬L1 (ThenAsk "self._getlongresp") (fun v => do let _ ← call "self._putline" [v]; call "self._getlongresp") := ask_wrong (m := longCmd) rfl (st "LIST") [] e0 (by decide +kernel)

/-! ### The commands -/
theorem gwl_wrong {p : M V} (s) (d : look attrsP (p (tell []) s) ≠ look attrsP (getWelcome (tell []) s)) : ¬L0 GetWelcomeAt p := no0 getWelcome_iff attrsP _ _ d
/-- The greeting is read again. -/
theorem gwl_wrong1 : ¬L0 GetWelcomeAt (call "self._getresp") := gwl_wrong (have_ [("self.welcome", b8 "+OK")]) (by decide +kernel)
/-- A missing greeting is None. -/
theorem gwl_wrong2 : ¬L0 GetWelcomeAt (tryX getWelcome ["AttributeError"] fun _ => return .none) := gwl_wrong e0 (by decide +kernel)
/-- The greeting is given as a text. -/
theorem gwl_wrong3 : ¬L0 GetWelcomeAt (do let v ← getWelcome; if v = b8 "+OK" then return st "+OK" else return v) := gwl_wrong (have_ [("self.welcome", b8 "+OK")]) (by decide +kernel)
theorem sdb_wrong {p : V → M V} (v) (d : look attrsP (p v (tell []) (calm [])) ≠ look attrsP (setDebug v (tell []) (calm []))) : ¬L1 SetDebugAt p := no1 (m := setDebug) Iff.rfl v attrsP _ _ d
/-- The level becomes an int. -/
theorem sdb_wrong1 : ¬L1 SetDebugAt (fun v => do set "self._debugging" (← call "int" [v]); return .none) := sdb_wrong (st "2") (by decide +kernel)
/-- The old level is given. -/
theorem sdb_wrong2 : ¬L1 SetDebugAt (fun v => do let o ← pop "_debugging"; set "self._debugging" v; return o) := sdb_wrong (.int 2) (by decide +kernel)
/-- Every true level is 1. -/
theorem sdb_wrong3 : ¬L1 SetDebugAt (fun v => if v = .int 2 then setDebug (.int 1) else setDebug v) := sdb_wrong (.int 2) (by decide +kernel)
/-- For a command with one argument: another word, the other kind of answer, repr for str, a tuple that is not taken apart, and no answer -/
def OneWrong (f g lead other : String) : Prop := ¬L1 (WithOne f lead) (withOne f other) ∧ ¬L1 (WithOne f lead) (withOne g lead) ∧ ¬L1 (WithOne f lead) (fun v => do call f [.str (cs lead ++ (← reprN 9 v))]) ∧ ¬L1 (WithOne f lead) (fun v => do call f [.str (cs lead ++ (← strN v))]) ∧
  ¬L1 (WithOne f lead) (fun v => do let _ ← withOne f lead v; return .none)
theorem one_wrong {f lead : String} {p : V → M V} (v l) (d : look [] (p v (tell l) e0) ≠ look [] (withOne f lead v (tell l) e0)) : ¬L1 (WithOne f lead) p := no1 withOne_iff v [] _ _ d
theorem user_wrong : OneWrong "self._shortcmd" "self._longcmd" "USER " "PASS " := ⟨one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (Dt.tupleV [st "a"]) [] (by decide +kernel), one_wrong (st "a") (lineA "x") (by decide +kernel)⟩
theorem pass_wrong : OneWrong "self._shortcmd" "self._longcmd" "PASS " "USER " := ⟨one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (Dt.tupleV [st "a"]) [] (by decide +kernel), one_wrong (st "a") (lineA "x") (by decide +kernel)⟩
theorem retr_wrong : OneWrong "self._longcmd" "self._shortcmd" "RETR " "TOP " := ⟨one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (Dt.tupleV [st "a"]) [] (by decide +kernel), one_wrong (st "a") (lineA "x") (by decide +kernel)⟩
theorem dele_wrong : OneWrong "self._shortcmd" "self._longcmd" "DELE " "RETR " := ⟨one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (Dt.tupleV [st "a"]) [] (by decide +kernel), one_wrong (st "a") (lineA "x") (by decide +kernel)⟩
theorem rpop_wrong : OneWrong "self._shortcmd" "self._longcmd" "RPOP " "APOP " := ⟨one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (st "a") [] (by decide +kernel), one_wrong (Dt.tupleV [st "a"]) [] (by decide +kernel), one_wrong (st "a") (lineA "x") (by decide +kernel)⟩
/-- For a command without arguments: another word, the other kind of answer, no answer, and an error that is passed over -/
def PlainWrong (name other : String) : Prop := ¬L0 (PlainShort name) (plainShort other) ∧ ¬L0 (PlainShort name) (call "self._longcmd" [st name]) ∧ ¬L0 (PlainShort name) (do let _ ← plainShort name; return .none) ∧ ¬L0 (PlainShort name) (tryX (plainShort name) ["Exception"] fun _ => return .none)
theorem plain_wrong {name : String} {p : M V} (l) (d : look [] (p (tell l) e0) ≠ look [] (plainShort name (tell l) e0)) : ¬L0 (PlainShort name) p := no0 (m := plainShort name) Iff.rfl [] _ _ d
theorem noop_wrong : PlainWrong "NOOP" "RSET" := ⟨plain_wrong [] (by decide +kernel), plain_wrong [] (by decide +kernel), plain_wrong (lineA "x") (by decide +kernel), plain_wrong [boom] (by decide +kernel)⟩
theorem rset_wrong : PlainWrong "RSET" "NOOP" := ⟨plain_wrong [] (by decide +kernel), plain_wrong [] (by decide +kernel), plain_wrong (lineA "x") (by decide +kernel), plain_wrong [boom] (by decide +kernel)⟩
theorem utf8_wrong : PlainWrong "UTF8" "UTF-8" := ⟨plain_wrong [] (by decide +kernel), plain_wrong [] (by decide +kernel), plain_wrong (lineA "x") (by decide +kernel), plain_wrong [boom] (by decide +kernel)⟩
/-- For LIST and UIDL: without a number one line, 0 as no number, another word, a left out number that is 1, and with a number a list -/
def ListWrong (name other : String) : Prop := ¬Listed name (fun x => withOne "self._shortcmd" (name ++ " ") (dflt x .none)) ∧ ¬Listed name (fun x => if dflt x .none = .int 0 then listA name none else listA name x) ∧ ¬Listed name (listA other) ∧ ¬Listed name (fun x => listing name (dflt x (.int 1))) ∧
  ¬Listed name (fun x => if dflt x .none = .none then listA name x else withOne "self._longcmd" (name ++ " ") (dflt x .none))
theorem list_wrong {name : String} {p : O → M V} (x) (d : look [] (p x (tell []) e0) ≠ look [] (listA name x (tell []) e0)) : ¬Listed name p := fun L => law_wrong (fun _ _ _ => listing_iff) [] _ _ d (L x _ (arg_iff.2 rfl) _ _)
theorem lists_wrong : ListWrong "LIST" "UIDL" := ⟨list_wrong none (by decide +kernel), list_wrong (some (.int 0)) (by decide +kernel), list_wrong none (by decide +kernel), list_wrong none (by decide +kernel), list_wrong (some (.int 1)) (by decide +kernel)⟩
theorem uidls_wrong : ListWrong "UIDL" "LIST" := ⟨list_wrong none (by decide +kernel), list_wrong (some (.int 0)) (by decide +kernel), list_wrong none (by decide +kernel), list_wrong none (by decide +kernel), list_wrong (some (.int 1)) (by decide +kernel)⟩
theorem top_wrong {p : V → V → M V} (a b l) (d : look [] (p a b (tell l) e0) ≠ look [] (withTwo "self._longcmd" "TOP " a b (tell l) e0)) : ¬L2 (WithTwo "self._longcmd" "TOP ") p := no2 withTwo_iff a b [] _ _ d
/-- The two change places. -/
theorem top_wrong1 : ¬L2 (WithTwo "self._longcmd" "TOP ") (fun a b => withTwo "self._longcmd" "TOP " b a) := top_wrong (.int 1) (.int 2) [] (by decide +kernel)
/-- One line is read. -/
theorem top_wrong2 : ¬L2 (WithTwo "self._longcmd" "TOP ") (withTwo "self._shortcmd" "TOP ") := top_wrong (.int 1) (.int 2) [] (by decide +kernel)
/-- The number of lines is left out. -/
theorem top_wrong3 : ¬L2 (WithTwo "self._longcmd" "TOP ") (fun a _ => withOne "self._longcmd" "TOP " a) := top_wrong (.int 1) (.int 2) [] (by decide +kernel)
/-- A tuple as the message is taken apart. -/
theorem top_wrong4 : ¬L2 (WithTwo "self._longcmd" "TOP ") (fun a b => do let t ← pctOne strN a; withTwo "self._longcmd" "TOP " (.str t) b) := top_wrong (Dt.tupleV [.int 1]) (.int 2) [] (by decide +kernel)
theorem sta_wrong {p : M V} (l s) (d : look attrsP (p (tell l) s) ≠ look attrsP (stat (tell l) s)) : ¬L0 StatAt p := no0 stat_iff attrsP _ _ d
/-- The words are given as they are. -/
theorem sta_wrong1 : ¬L0 StatAt (do let r ← splitV (← call "self._shortcmd" [st "STAT"]); return Dt.tupleV [← nth 1 r, ← nth 2 r]) := sta_wrong (lineA "+OK 2 320") (calm []) (by decide +kernel)
/-- The two change places. -/
theorem sta_wrong2 : ¬L0 StatAt (do let r ← stat; return Dt.tupleV [← nth 1 r, ← nth 0 r]) := sta_wrong (lineA "+OK 2 320") (calm []) (by decide +kernel)
/-- An answer that is too short is an IndexError. -/
theorem sta_wrong3 : ¬L0 StatAt (do let r ← splitV (← call "self._shortcmd" [st "STAT"]); tryX (twoInts r) ["ValueError"] fun _ => raise (protoX (cs "Invalid STAT response data: non-numeric values"))) := sta_wrong (lineA "+OK 2") (calm []) (by decide +kernel)
/-- The ValueError goes on. -/
theorem sta_wrong4 : ¬L0 StatAt (do let r ← splitV (← call "self._shortcmd" [st "STAT"]); twoInts r) := sta_wrong (lineA "+OK 2 x") (calm []) (by decide +kernel)
/-- More than three words are an error. -/
theorem sta_wrong5 : ¬L0 StatAt (do let r ← splitV (← call "self._shortcmd" [st "STAT"]); if (listOf r).getD [] |>.length |> (· = 3) then twoInts r else raise (protoX (cs "Invalid STAT response format"))) := sta_wrong (lineA "+OK 2 320 x") (calm []) (by decide +kernel)
/-- A number with a sign is refused. -/
theorem sta_wrong6 : ¬L0 StatAt (do let r ← stat; if r = Dt.tupleV [.int (-7), .int 5] then raise (protoX (cs "Invalid STAT response data: non-numeric values")) else return r) := sta_wrong (lineA "+OK -7 +5") (calm []) (by decide +kernel)
theorem qui_wrong {p : M V} (l) (d : look attrsP (p (tell l) e0) ≠ look attrsP (quit (tell l) e0)) : ¬L0 QuitAt p := no0 quit_iff attrsP _ _ d
/-- The connection stays open. -/
theorem qui_wrong1 : ¬L0 QuitAt (call "self._shortcmd" [st "QUIT"]) := qui_wrong (lineA "+OK") (by decide +kernel)
/-- The answer of close is given. -/
theorem qui_wrong2 : ¬L0 QuitAt (do let _ ← call "self._shortcmd" [st "QUIT"]; call "self.close") := qui_wrong (lineA "+OK") (by decide +kernel)
/-- The connection is closed after an error too. -/
theorem qui_wrong3 : ¬L0 QuitAt (do let r ← endsM (call "self._shortcmd" [st "QUIT"]) (call "self.close"); return r) := qui_wrong [boom] (by decide +kernel)
/-- An error of close is passed over. -/
theorem qui_wrong4 : ¬L0 QuitAt (do let r ← call "self._shortcmd" [st "QUIT"]; let _ ← tryX (call "self.close") ["Exception"] fun _ => return .none; return r) := qui_wrong [.ok (b8 "+OK"), boom] (by decide +kernel)
def hello (t : String) : S := calm [("self.welcome", b8 t)]
def md5A : List A := [.ok (.obj 1), .ok (st "0a")]
theorem apo_wrong {p : V → V → M V} (u v l s) (d : look attrsP (p u v (tell l) s) ≠ look attrsP (apop u v (tell l) s)) : ¬L2 ApopAt p := no2 apop_iff u v attrsP _ _ d
/-- m, where the hash is that of t -/
def hashed (t : String) (m : V → V → M V) (u v : V) : M V := relog "hashlib.md5" (fun c => { c with args := [b8 t] }) (m u v)
/-- The brackets are not hashed. -/
theorem apo_wrong1 : ¬L2 ApopAt (hashed "1@xpw" apop) := apo_wrong (st "u") (st "pw") md5A (hello "+OK <1@x>") (by decide +kernel)
/-- The password comes first. -/
theorem apo_wrong2 : ¬L2 ApopAt (hashed "pw<1@x>" apop) := apo_wrong (st "u") (st "pw") md5A (hello "+OK <1@x>") (by decide +kernel)
/-- The stamp ends at the first '>'. -/
theorem apo_wrong3 : ¬L2 ApopAt (hashed "<1>pw" apop) := apo_wrong (st "u") (st "pw") md5A (hello "+OK <1>2>") (by decide +kernel)
/-- The password is sent as it is. -/
theorem apo_wrong4 : ¬L2 ApopAt (withTwo "self._shortcmd" "APOP ") := apo_wrong (st "u") (st "pw") md5A (hello "+OK <1@x>") (by decide +kernel)
/-- Without a stamp the password alone is hashed. -/
theorem apo_wrong5 : ¬L2 ApopAt (fun u v => tryX (apop u v) ["error_proto"] fun _ => do let h ← call "hashlib.md5" [v]; withTwo "self._shortcmd" "APOP " u (← method "hexdigest" h [])) := apo_wrong (st "u") (st "pw") md5A (hello "+OK") (by decide +kernel)
/-- A stamp right behind +OK is found. -/
theorem apo_wrong6 : ¬L2 ApopAt (fun u v => seen "self.welcome" (b8 "+OK <1@x>") (apop u v)) := apo_wrong (st "u") (st "pw") md5A (hello "+OK<1@x>") (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
