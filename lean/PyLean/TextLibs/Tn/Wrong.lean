import PyLean.TextLibs.Tn.Space
import PyLean.TextLibs.Gw.Wrong

/-! The laws of Tn/Check.lean for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (env1 thenNone neV sysA)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw (errG ob yes_ no_ thenKeep)

/-! ### What the wrong functions are made of -/
def nst : List String := ["verbose", "filename_only", "raised.lineno", "raised.msg", "raised.line", "self.lineno", "self.msg", "self.line", "self.raw", "self.n", "self.nt", "self.norm", "self.is_simple"]
def tnS (l : List (String × V)) : S := have_ (l ++ [("sys.stderr", .obj 1), ("sys.argv", V.list [st "tabnanny", st "-v", st "a.py", st "b.py"]), ("sys.executable", st "/usr/bin/python3"), ("verbose", .int 0), ("filename_only", .int 0), ("Whitespace.S", st " "), ("Whitespace.T", st "\t"), ("__name__", st "tabnanny"),
  ("tokenize.INDENT", .int 5), ("tokenize.DEDENT", .int 6), ("tokenize.NEWLINE", .int 4), ("tokenize.COMMENT", .int 65), ("tokenize.NL", .int 66), ("self.lineno", .int 7), ("self.msg", st "m"), ("self.line", st "  x"),
  ("self.raw", st " \t "), ("self.n", .int 3), ("self.nt", .int 1), ("self.norm", normV [0, 1] 1), ("self.is_simple", .bool false)])
def s0 : S := tnS []
/-- The state without one name -/
def dropped (n : String) : S := { s0 with attrs := fun k => if k = cs n then none else s0.attrs k }
def okV (v : V) : A := .ok v
/-- (['-v'], ['a.py', 'b.py']) as getopt gives it -/
def opts (o : List String) (a : List String) : A := .ok (Dt.tupleV [V.list (o.map fun x => Dt.tupleV [st x, st ""]), V.list (a.map st)])
def ErrprintLaw (p : List V → M V) : Prop := ∀ (a : List V), ∀ w s, ErrprintAt a w s (p a w s)
theorem errprintLaw : ErrprintLaw errprint := fun _ _ _ => errprint_iff.2 rfl
theorem errprint_wrong {p : List V → M V} (a : List V) (w : World) (s : S) (dif : look nst (p a w s) ≠ look nst (errprint a w s)) : ¬ErrprintLaw p := fun L => law_wrong (fun _ _ _ => errprint_iff) nst w s dif (L a w s)
/-- No blank between two -/
theorem errprint_wrong1 : ¬ErrprintLaw (fun a => withArgs "write" (fun l => l.map fun x => if x = st " y" then st "y" else x) (errprint a)) := errprint_wrong [st "x", st "y"] (tell []) s0 (by decide +kernel)
/-- The program goes on. -/
theorem errprint_wrong2 : ¬ErrprintLaw (fun a => without "sys.exit" (errprint a)) := errprint_wrong [st "x"] (tell []) s0 (by decide +kernel)
/-- The exit code is 0. -/
theorem errprint_wrong3 : ¬ErrprintLaw (fun a => withArgs "sys.exit" (fun _ => [.int 0]) (errprint a)) := errprint_wrong [st "x"] (tell []) s0 (by decide +kernel)
/-- No newline without arguments -/
theorem errprint_wrong4 : ¬ErrprintLaw (fun a => if a = [] then call "sys.exit" [.int 1] else errprint a) := errprint_wrong [] (tell []) s0 (by decide +kernel)
/-- All in one write -/
theorem errprint_wrong5 : ¬ErrprintLaw (fun a => match a with | [.str x, .str y] => (do let o ← sysA "stderr"; let _ ← method "write" o [.str (x ++ 32 :: (y ++ [10]))]; let _ ← call "sys.exit" [.int 1]; return .none) | l => errprint l) := errprint_wrong [st "x", st "y"] (tell []) s0 (by decide +kernel)
/-- An OSError of the write is passed over. -/
theorem errprint_wrong6 : ¬ErrprintLaw (fun a => calm "OSError" .none (errprint a)) := errprint_wrong [st "x"] (tell [errG "OSError"]) s0 (by decide +kernel)
def MainLaw (p : Nat → M V) : Prop := (∀ n w s, MainTAt n w s (p n  w s)) ∧ Settled fun n => p n 
theorem mainLaw : MainLaw mainT := ⟨fun _ _ _ => mainT_iff.2 rfl, mainT_settled⟩
theorem main_wrong {p : Nat → M V}  (w : World) (s : S) (dif : look nst (p 9  w s) ≠ look nst (mainT 9  w s)) : ¬MainLaw p := fun L => law_wrong (fun _ _ _ => mainT_iff) nst w s dif (L.1 9 w s)
/-- -v counts as -q. -/
theorem main_wrong1 : ¬MainLaw (fun n => do let r ← mainT n; let v ← glob "verbose"; let _ ← keep [("filename_only", v), ("verbose", .int 0)]; return r) := main_wrong (tell [okN, opts ["-v"] ["a.py"]]) s0 (by decide +kernel)
/-- -v is told once. -/
theorem main_wrong2 : ¬MainLaw (fun n => thenKeep [("verbose", .int 1)] (mainT n)) := main_wrong (tell [okN, opts ["-v", "-v"] ["a.py"]]) s0 (by decide +kernel)
/-- The name of the program is an option too. -/
theorem main_wrong3 : ¬MainLaw (fun n => withArgs "getopt.getopt" (fun _ => [V.list [st "tabnanny", st "-v", st "a.py", st "b.py"], st "qv"]) (mainT n)) := main_wrong (tell [okN, opts [] ["a.py"]]) s0 (by decide +kernel)
/-- Only -v is known. -/
theorem main_wrong4 : ¬MainLaw (fun n => withArgs "getopt.getopt" (fun l => [l.headD .none, st "v"]) (mainT n)) := main_wrong (tell [okN, opts [] ["a.py"]]) s0 (by decide +kernel)
/-- The usage is missing. -/
theorem main_wrong5 : ¬MainLaw (fun n => without "errprint" (mainT n)) := main_wrong (tell [okN, opts [] []]) s0 (by decide +kernel)
/-- A wrong option is passed over. -/
theorem main_wrong6 : ¬MainLaw (fun n => calm "UnboundLocalError" .none (mainT n)) := main_wrong (tell [okN, .error (builtinX "GetoptError" [] (cs "option -x not recognized"))]) s0 (by decide +kernel)
/-- Only the first file -/
theorem main_wrong7 : ¬MainLaw (fun n => fun w s => match mainT n w s with | (r, t) => (r, { t with log := t.log.take 3 })) := main_wrong (tell [okN, opts [] ["a.py", "b.py"]]) s0 (by decide +kernel)
def NagInitLaw (p : V → V → V → M V) : Prop := ∀ (a : V) (b : V) (c : V), ∀ w s, NagInitAt a b c w s (p a b c w s)
theorem nagInitLaw : NagInitLaw nagInit := fun _ _ _ _ _ => nagInit_iff.2 rfl
theorem nagInit_wrong {p : V → V → V → M V} (a : V) (b : V) (c : V) (w : World) (s : S) (dif : look nst (p a b c w s) ≠ look nst (nagInit a b c w s)) : ¬NagInitLaw p := fun L => law_wrong (fun _ _ _ => nagInit_iff) nst w s dif (L a b c w s)
/-- msg and line change places. -/
theorem nagInit_wrong1 : ¬NagInitLaw (fun a b c => nagInit a c b) := nagInit_wrong (.int 1) (st "m") (st "l") (tell []) s0 (by decide +kernel)
/-- The line is lost. -/
theorem nagInit_wrong2 : ¬NagInitLaw (fun a b _ => nagInit a b .none) := nagInit_wrong (.int 1) (st "m") (st "l") (tell []) s0 (by decide +kernel)
/-- The number is a text. -/
theorem nagInit_wrong3 : ¬NagInitLaw (fun _ b c => nagInit (st "1") b c) := nagInit_wrong (.int 1) (st "m") (st "l") (tell []) s0 (by decide +kernel)
def LinenoLaw (p : M V) : Prop := ∀ w s, GetterAt "self.lineno" w s (p  w s)
theorem linenoLaw : LinenoLaw getLineno := fun _ _ => getter_iff.2 rfl
theorem lineno_wrong {p : M V}  (w : World) (s : S) (dif : look nst (p  w s) ≠ look nst (getLineno  w s)) : ¬LinenoLaw p := fun L => law_wrong (fun _ _ _ => getter_iff) nst w s dif (L  w s)
/-- Another attribute -/
theorem lineno_wrong1 : ¬LinenoLaw (ownA "self.line" "NannyNag") := lineno_wrong (tell []) s0 (by decide +kernel)
/-- None when it is missing -/
theorem lineno_wrong2 : ¬LinenoLaw (calm "AttributeError" .none getLineno) := lineno_wrong (tell []) (dropped "self.lineno") (by decide +kernel)
/-- The attribute is gone afterwards. -/
theorem lineno_wrong3 : ¬LinenoLaw (thenKeep [("self.lineno", .none)] getLineno) := lineno_wrong (tell []) s0 (by decide +kernel)
def MsgLaw (p : M V) : Prop := ∀ w s, GetterAt "self.msg" w s (p  w s)
theorem msgLaw : MsgLaw getMsg := fun _ _ => getter_iff.2 rfl
theorem msg_wrong {p : M V}  (w : World) (s : S) (dif : look nst (p  w s) ≠ look nst (getMsg  w s)) : ¬MsgLaw p := fun L => law_wrong (fun _ _ _ => getter_iff) nst w s dif (L  w s)
/-- Another attribute -/
theorem msg_wrong1 : ¬MsgLaw (ownA "self.lineno" "NannyNag") := msg_wrong (tell []) s0 (by decide +kernel)
/-- None when it is missing -/
theorem msg_wrong2 : ¬MsgLaw (calm "AttributeError" .none getMsg) := msg_wrong (tell []) (dropped "self.msg") (by decide +kernel)
/-- The attribute is gone afterwards. -/
theorem msg_wrong3 : ¬MsgLaw (thenKeep [("self.msg", .none)] getMsg) := msg_wrong (tell []) s0 (by decide +kernel)
def LineLaw (p : M V) : Prop := ∀ w s, GetterAt "self.line" w s (p  w s)
theorem lineLaw : LineLaw getLine := fun _ _ => getter_iff.2 rfl
theorem line_wrong {p : M V}  (w : World) (s : S) (dif : look nst (p  w s) ≠ look nst (getLine  w s)) : ¬LineLaw p := fun L => law_wrong (fun _ _ _ => getter_iff) nst w s dif (L  w s)
/-- Another attribute -/
theorem line_wrong1 : ¬LineLaw (ownA "self.msg" "NannyNag") := line_wrong (tell []) s0 (by decide +kernel)
/-- None when it is missing -/
theorem line_wrong2 : ¬LineLaw (calm "AttributeError" .none getLine) := line_wrong (tell []) (dropped "self.line") (by decide +kernel)
/-- The attribute is gone afterwards. -/
theorem line_wrong3 : ¬LineLaw (thenKeep [("self.line", .none)] getLine) := line_wrong (tell []) s0 (by decide +kernel)
def CheckLaw (p : Nat → V → M V) : Prop := ∀ (a : V), (∀ n w s, CheckTAt n a w s (p n a w s)) ∧ Settled fun n => p n a
theorem checkLaw : CheckLaw checkT := fun _ => ⟨fun _ _ _ => checkT_iff.2 rfl, checkT_settled _⟩
theorem check_wrong {p : Nat → V → M V} (a : V) (w : World) (s : S) (dif : look nst (p 9 a w s) ≠ look nst (checkT 9 a w s)) : ¬CheckLaw p := fun L => law_wrong (fun _ _ _ => checkT_iff) nst w s dif ((L a).1 9 w s)
/-- A link to a directory is followed. -/
theorem check_wrong1 : ¬CheckLaw (fun n a => do let b ← call "os.path.isdir" [a]; ifV b (checkDir n a) (checkFile a)) := check_wrong (st "d") (tell [yes_, yes_, ob 5]) s0 (by decide +kernel)
/-- Any file in a directory is checked. -/
theorem check_wrong2 : ¬CheckLaw (fun n a => seen "none" .none (do let b ← isTree a; ifV b (do let l ← call "os.listdir" [a]; let _ ← forA l (fun x _ => do let p ← call "os.path.join" [a, x]; call "check" [p]) n V.none; return .none) (checkFile a))) := check_wrong (st "d") (tell [yes_, no_, okV (V.list [st "x.txt"]), okS "d/x.txt", no_, okS "txt"]) s0 (by decide +kernel)
/-- A file is not closed. -/
theorem check_wrong3 : ¬CheckLaw (fun n a => without "close" (checkT n a)) := check_wrong (st "a.py") (tell [no_, ob 5]) s0 (by decide +kernel)
/-- A file that cannot be opened is passed over. -/
theorem check_wrong4 : ¬CheckLaw (fun n a => without "errprint" (checkT n a)) := check_wrong (st "a.py") (tell [no_, errG "OSError"]) s0 (by decide +kernel)
/-- Every file gets its line. -/
theorem check_wrong5 : ¬CheckLaw (fun n a => seen "verbose" (.int 1) (checkT n a)) := check_wrong (st "a.py") (tell [no_, ob 5]) s0 (by decide +kernel)
/-- `checking` is told by one -v. -/
theorem check_wrong6 : ¬CheckLaw (fun n a => do let v ← glob "verbose"; if v = .int 1 then seen "verbose" (.int 2) (checkT n a) else checkT n a) := check_wrong (st "a.py") (tell [no_, ob 5]) (tnS [("verbose", .int 1)]) (by decide +kernel)
/-- A SyntaxError is told and goes out. -/
theorem check_wrong7 : ¬CheckLaw (fun n a => do let _ ← checkT n a; raise (builtinX "SyntaxError" [] (cs "m"))) := check_wrong (st "a.py") (tell [no_, ob 5, ob 6, ob 7, errG "SyntaxError"]) s0 (by decide +kernel)
/-- An IndentationError is told as a SyntaxError. -/
theorem check_wrong8 : ¬CheckLaw (fun n a => withArgs "errprint" (fun _ => [st "'a.py': Syntax Error: m"]) (checkT n a)) := check_wrong (st "a.py") (tell [no_, ob 5, ob 6, ob 7, .error (builtinX "IndentationError" ["SyntaxError"] (cs "m"))]) s0 (by decide +kernel)
/-- filename_only is not looked at. -/
theorem check_wrong9 : ¬CheckLaw (fun n a => seen "filename_only" (.int 0) (checkT n a)) := check_wrong (st "a.py") (tell [no_, ob 5, ob 6, ob 7, errG "NannyNag", okV (.int 3), okS "  x"]) (tnS [("filename_only", .int 1)]) (by decide +kernel)
/-- The name has no quotes when it has a blank. -/
theorem check_wrong10 : ¬CheckLaw (fun n a => withArgs "print" (fun l => a :: l.drop 1) (checkT n a)) := check_wrong (st "a b.py") (tell [no_, ob 5, ob 6, ob 7, errG "NannyNag", okV (.int 3), okS "  x"]) s0 (by decide +kernel)
/-- A clean bill for a file with a fault -/
theorem check_wrong11 : ¬CheckLaw (fun n a => do let r ← checkT n a; let _ ← call "print" [st "'a.py': Clean bill of health."]; return r) := check_wrong (st "a.py") (tell [no_, ob 5, ob 6, ob 7, errG "NannyNag", okV (.int 3), okS "  x"]) (tnS [("verbose", .int 1)]) (by decide +kernel)
/-- errprint, main, NannyNag.__init__, its three getters, check -/
def CheckHere : Prop := ErrprintLaw errprint ∧ MainLaw mainT ∧ NagInitLaw nagInit ∧ LinenoLaw getLineno ∧ MsgLaw getMsg ∧ LineLaw getLine ∧ CheckLaw checkT
theorem checkHere : CheckHere := ⟨errprintLaw, mainLaw, nagInitLaw, linenoLaw, msgLaw, lineLaw, checkLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Tn
