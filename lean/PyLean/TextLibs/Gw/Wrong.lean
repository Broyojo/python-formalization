import PyLean.TextLibs.Gw.Body
import PyLean.TextLibs.Sc.Wrong

/-! The laws of the ways to a password in Gw/Body.lean for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (env1 thenNone)

/-! ### What the wrong functions are made of. The objects of the state: 0 is the password, 1 dispatch; 2 is the next one. -/
def nsg : List String := ["self.stream", "self.echo_char", "self.prompt", "self.password", "self.cursor_pos", "self.eof_pressed", "self.literal_next", "self.ctrl", "self.dispatch", "object 0", "object 1", "object 2", "object 3", "the cause", "the missing key"]
def gpS (l : List (String × V)) : S := have_ (l ++ [("os.O_RDWR", .int 2), ("os.O_NOCTTY", .int 256), ("os.environ", dictV []), ("sys.stdin", .obj 1), ("sys.__stdin__", .obj 1), ("sys.stderr", .obj 2),
  ("termios.ECHO", .int 8), ("termios.ICANON", .int 2), ("termios.IEXTEN", .int 32768), ("termios.TCSAFLUSH", .int 2), ("termios.VERASE", .int 0), ("termios.VKILL", .int 1), ("termios.VWERASE", .int 2), ("termios.VLNEXT", .int 3), ("termios.VEOF", .int 4), ("termios.VINTR", .int 5),
  ("self.stream", .obj 3), ("self.echo_char", st "*"), ("self.prompt", st "P"), ("self.password", refV 0), ("object 0", V.list [st "a", st " ", st "b"]), ("self.cursor_pos", .int 1), ("self.eof_pressed", .bool false), ("self.literal_next", .bool false), ("self.ctrl", dictV posixKeys),
  ("self.dispatch", refV 1), ("object 1", dictV [(.str [1], bound "handle_move_start")]), ("the next object", .int 2)])
def sg : S := gpS []
def errG (n : String) : A := .error (builtinX n [] (cs "m"))
def ob (n : Nat) : A := .ok (.obj n)
def yes_ : A := .ok (.bool true)
def no_ : A := .ok (.bool false)
def okC (n : Nat) : A := .ok (.str [n])
/-- What tcgetattr gives: the lflags are 15, and the characters of the terminal a to f. -/
def modes : A := .ok (V.list [.int 1, .int 2, .int 3, .int 15, .int 5, .int 6, V.list (["a", "b", "c", "d", "e", "f"].map fun c => bytesV (cs c))])
/-- Behind m the state has these. -/
def thenKeep (l : List (String × V)) (m : M V) : M V := do let r ← m; let _ ← keep l; return r
/-- Behind m the password is what f makes of the one before. -/
def thenHold (f : List V → List V) (m : M V) : M V := do let r ← passList; let x ← m; let _ ← hold r.1 (f r.2); return x
def CtrlCharsLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, CtrlCharsAt a w s (p a w s)
theorem ctrlCharsLaw : CtrlCharsLaw ctrlChars := fun _ _ _ => ctrlChars_iff.2 rfl
theorem cc_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p a w s) ≠ look nsg (ctrlChars a w s)) : ¬CtrlCharsLaw p := fun L => law_wrong (fun _ _ _ => ctrlChars_iff) nsg w s dif (L a w s)
/-- The characters of the terminal are not used. -/
theorem cc_wrong1 : ¬CtrlCharsLaw (fun a => do let _ ← ctrlChars a; return dictV posixKeys) := cc_wrong (.int 5) (tell [modes]) sg (by decide +kernel)
/-- ERASE is always DEL. -/
theorem cc_wrong2 : ¬CtrlCharsLaw (fun a => seen "termios.VERASE" (.int 9) (ctrlChars a)) := cc_wrong (.int 5) (tell [modes]) sg (by decide +kernel)
/-- An OSError of tcgetattr goes out. -/
theorem cc_wrong3 : ¬CtrlCharsLaw (fun a => do let o ← call "termios.tcgetattr" [a]; let cc ← itemOf o (.int 6); capsAll cc) := cc_wrong (.int 5) (tell [errG "OSError"]) sg (by decide +kernel)
/-- A terminal without tcgetattr has no characters. -/
theorem cc_wrong4 : ¬CtrlCharsLaw (fun a => do let o ← tryX (call "termios.tcgetattr" [a]) ["termios.error", "OSError"] fun _ => return .none; if o = .none then return dictV [] else ctrlChars a) := cc_wrong (.int 5) (tell [errG "termios.error"]) sg (by decide +kernel)
/-- Always the terminal of stdin -/
theorem cc_wrong5 : ¬CtrlCharsLaw (fun a => withArgs "termios.tcgetattr" (fun _ => [.int 0]) (ctrlChars a)) := cc_wrong (.int 5) (tell [modes]) sg (by decide +kernel)
/-- Without a terminal the mapping of the module itself is the answer. -/
theorem cc_wrong6 : ¬CtrlCharsLaw (fun a => do let o ← tryX (call "termios.tcgetattr" [a]) ["termios.error", "OSError"] fun _ => return .none; if o = .none then return cls "_POSIX_CTRL_CHARS" else ctrlChars a) := cc_wrong (.int 5) (tell [errG "termios.error"]) sg (by decide +kernel)
/-- One dict for all calls, which is changed again and again -/
theorem cc_wrong7 : ¬CtrlCharsLaw (fun a => do let r ← ctrlChars a; let l ← heldAs pairsOf r; let _ ← writeTo (refV 1) (dictV l); return refV 1) := cc_wrong (.int 5) (tell [modes]) sg (by decide +kernel)
def UnixGetLaw (p : O → O → O → M V) : Prop := ∀ (a : O) (b : O) (c : O), ∀ w s, UnixGetAt a b c w s (p a b c w s)
theorem unixGetLaw : UnixGetLaw unixGet := fun _ _ _ _ _ => unixGet_iff.2 rfl
theorem ux_wrong {p : O → O → O → M V} (a : O) (b : O) (c : O) (w : World) (s : S) (dif : look nsg (p a b c w s) ≠ look nsg (unixGet a b c w s)) : ¬UnixGetLaw p := fun L => law_wrong (fun _ _ _ => unixGet_iff) nsg w s dif (L a b c w s)
/-- The terminal is not put back. -/
theorem ux_wrong1 : ¬UnixGetLaw (fun a b c => without "termios.tcsetattr" (unixGet a b c)) := ux_wrong none none none (tell [okN, ob 10, ob 11, .ok (.int 5), ob 12, okN, ob 13, okN, modes, okN, okS "pw"]) sg (by decide +kernel)
/-- Another prompt when it is left out -/
theorem ux_wrong2 : ¬UnixGetLaw (fun a b c => unixGet (some (dflt a (st "Password:"))) b c) := ux_wrong none none none (tell [okN, ob 10, ob 11, .ok (.int 5), ob 12, okN, ob 13, okN, modes, okN, okS "pw"]) sg (by decide +kernel)
/-- No newline behind the password -/
theorem ux_wrong3 : ¬UnixGetLaw (fun a b c => without "write" (unixGet a b c)) := ux_wrong none none none (tell [okN, ob 10, ob 11, .ok (.int 5), ob 12, okN, ob 13, okN, modes, okN, okS "pw"]) sg (by decide +kernel)
/-- The echo character is lost. -/
theorem ux_wrong4 : ¬UnixGetLaw (fun a b c => unixGet a b none) := ux_wrong none none (some (st "*")) (tell [okN, ob 10, ob 11, .ok (.int 5), ob 12, okN, ob 13, okN, modes, okN, okN, okS "pw"]) sg (by decide +kernel)
/-- A termios.error behind the password is passed over. -/
theorem ux_wrong5 : ¬UnixGetLaw (fun a b c => calm "termios.error" (st "pw") (unixGet a b c)) := ux_wrong none none none (tell [okN, ob 10, ob 11, .ok (.int 5), ob 12, okN, ob 13, okN, modes, okN, okS "pw", errG "termios.error"]) sg (by decide +kernel)
/-- Without a terminal it is an error. -/
theorem ux_wrong6 : ¬UnixGetLaw (fun a b c => failed "OSError" (unixGet a b c)) := ux_wrong none none none (tell [okN, ob 10, ob 11, errG "OSError", okN, .ok (.int 0), modes, okN, okS "pw"]) sg (by decide +kernel)
/-- What was typed before is not thrown away (TCSANOW). -/
theorem ux_wrong7 : ¬UnixGetLaw (fun a b c => seen "termios.TCSAFLUSH" (.int 0) (unixGet a b c)) := ux_wrong none none none (tell [okN, ob 10, ob 11, .ok (.int 5), ob 12, okN, ob 13, okN, modes, okN, okS "pw"]) sg (by decide +kernel)
/-- The terminal still edits the line when there is an echo character. -/
theorem ux_wrong8 : ¬UnixGetLaw (fun a b c => seen "termios.ICANON" (.int 0) (unixGet a b c)) := ux_wrong none none (some (st "*")) (tell [okN, ob 10, ob 11, .ok (.int 5), ob 12, okN, ob 13, okN, modes, okN, okN, okS "pw"]) sg (by decide +kernel)
/-- The echo stays on. -/
theorem ux_wrong9 : ¬UnixGetLaw (fun a b c => seen "termios.ECHO" (.int 0) (unixGet a b c)) := ux_wrong none none none (tell [okN, ob 10, ob 11, .ok (.int 5), ob 12, okN, ob 13, okN, modes, okN, okS "pw"]) sg (by decide +kernel)
def WinGetLaw (p : Nat → O → O → O → M V) : Prop := ∀ (a : O) (b : O) (c : O), (∀ n w s, WinGetAt n a b c w s (p n a b c w s)) ∧ Settled fun n => p n a b c
theorem winGetLaw : WinGetLaw winGet := fun _ _ _ => ⟨fun _ _ _ => winGet_iff.2 rfl, winGet_settled _ _ _⟩
theorem wi_wrong {p : Nat → O → O → O → M V} (a : O) (b : O) (c : O) (w : World) (s : S) (dif : look nsg (p 9 a b c w s) ≠ look nsg (winGet 9 a b c w s)) : ¬WinGetLaw p := fun L => law_wrong (fun _ _ _ => winGet_iff) nsg w s dif ((L a b c).1 9 w s)
/-- The backspace takes nothing away. -/
theorem wi_wrong1 : ¬WinGetLaw (fun n a b c => turn (st "a") (st "ab") (winGet n a b c)) := wi_wrong (some (st "")) none none (tell [okN, okS "a", okS "b", okC 8, okC 13]) sg (by decide +kernel)
/-- Ctrl+C is a character. -/
theorem wi_wrong2 : ¬WinGetLaw (fun n a b c => calm "KeyboardInterrupt" (.str [3]) (winGet n a b c)) := wi_wrong (some (st "")) none none (tell [okN, okC 3]) sg (by decide +kernel)
/-- No echo character -/
theorem wi_wrong3 : ¬WinGetLaw (fun n a b c => winGet n a b none) := wi_wrong (some (st "")) none (some (st "*")) (tell [okN, okS "a", okC 13]) sg (by decide +kernel)
/-- Another stdin is not seen. -/
theorem wi_wrong4 : ¬WinGetLaw (fun n a b c => seen "sys.__stdin__" (.obj 9) (winGet n a b c)) := wi_wrong (some (st "")) none none (tell [okN, okS "a", okC 13]) (gpS [("sys.stdin", .obj 9)]) (by decide +kernel)
/-- The stream is lost. -/
theorem wi_wrong5 : ¬WinGetLaw (fun n a b c => winGet n a none c) := wi_wrong (some (st "")) (some (.obj 3)) none (tell [okS "pw"]) (gpS [("sys.stdin", .obj 9)]) (by decide +kernel)
/-- No new line at the end -/
theorem wi_wrong6 : ¬WinGetLaw (fun n a b c => without "msvcrt.putwch" (winGet n a b c)) := wi_wrong (some (st "")) none none (tell [okN, okS "a", okC 13]) sg (by decide +kernel)
def FallbackLaw (p : O → O → O → M V) : Prop := ∀ (a : O) (b : O) (c : O), ∀ w s, FallbackAt a b c w s (p a b c w s)
theorem fallbackLaw : FallbackLaw fallback := fun _ _ _ _ _ => fallback_iff.2 rfl
theorem fb_wrong {p : O → O → O → M V} (a : O) (b : O) (c : O) (w : World) (s : S) (dif : look nsg (p a b c w s) ≠ look nsg (fallback a b c w s)) : ¬FallbackLaw p := fun L => law_wrong (fun _ _ _ => fallback_iff) nsg w s dif (L a b c w s)
/-- No warning -/
theorem fb_wrong1 : ¬FallbackLaw (fun a b c => without "warnings.warn" (fallback a b c)) := fb_wrong none none none (tell []) sg (by decide +kernel)
/-- The warning is said to come from getpass.py. -/
theorem fb_wrong2 : ¬FallbackLaw (fun a b c => noKw "warnings.warn" (fallback a b c)) := fb_wrong none none none (tell []) sg (by decide +kernel)
/-- The stream is lost. -/
theorem fb_wrong3 : ¬FallbackLaw (fun a b c => fallback a none c) := fb_wrong none (some (.obj 3)) none (tell [okN, okN, okN, yes_]) sg (by decide +kernel)
/-- The echo character is not passed on. -/
theorem fb_wrong4 : ¬FallbackLaw (fun a b c => noKw "_raw_input" (fallback a b c)) := fb_wrong none none (some (st "*")) (tell []) sg (by decide +kernel)
/-- The line on the stream is missing. -/
theorem fb_wrong5 : ¬FallbackLaw (fun a b c => without "print" (fallback a b c)) := fb_wrong none none none (tell []) sg (by decide +kernel)
/-- stdout is the stream when it is left out. -/
theorem fb_wrong6 : ¬FallbackLaw (fun a b c => seen "sys.stderr" (.obj 7) (fallback a b c)) := fb_wrong none none none (tell []) sg (by decide +kernel)
def CheckEchoLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, CheckEchoAt a w s (p a w s)
theorem checkEchoLaw : CheckEchoLaw checkEcho := fun _ _ _ => checkEcho_iff.2 rfl
theorem ce_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsg (p a w s) ≠ look nsg (checkEcho a w s)) : ¬CheckEchoLaw p := fun L => law_wrong (fun _ _ _ => checkEcho_iff) nsg w s dif (L a w s)
/-- Everything passes. -/
theorem ce_wrong1 : ¬CheckEchoLaw (fun a => if a = .none then return .none else return .none) := ce_wrong (st "ab") (tell []) sg (by decide +kernel)
/-- A character beyond ASCII passes. -/
theorem ce_wrong2 : ¬CheckEchoLaw (fun a => calm "ValueError" .none (checkEcho a)) := ce_wrong (.str [233]) (tell []) sg (by decide +kernel)
/-- Bytes pass. -/
theorem ce_wrong3 : ¬CheckEchoLaw (fun a => calm "TypeError" .none (checkEcho a)) := ce_wrong (bytesV (cs "a")) (tell []) sg (by decide +kernel)
/-- None is no answer. -/
theorem ce_wrong4 : ¬CheckEchoLaw (fun a => strOnly a fun w s => singleOf a w s) := ce_wrong .none (tell []) sg (by decide +kernel)
/-- A blank does not pass. -/
theorem ce_wrong5 : ¬CheckEchoLaw (fun a => do let r ← checkEcho a; if a = st " " then failed "ValueError" (return r) else return r) := ce_wrong (st " ") (tell []) sg (by decide +kernel)
/-- The truth of isprintable is asked twice. -/
theorem ce_wrong6 : ¬CheckEchoLaw (fun a => tryX (checkEcho a) ["ValueError"] fun e => do let _ ← call "bool" [.obj 6]; raise e) := ce_wrong (.obj 5) (tell [yes_, .ok (.int 1), ob 6, no_, okS "x"]) sg (by decide +kernel)
/-- _get_terminal_ctrl_chars, unix_getpass, win_getpass, fallback_getpass, _check_echo_char -/
def GetpassTop : Prop := CtrlCharsLaw ctrlChars ∧ UnixGetLaw unixGet ∧ WinGetLaw winGet ∧ FallbackLaw fallback ∧ CheckEchoLaw checkEcho
theorem getpassTop : GetpassTop := ⟨ctrlCharsLaw, unixGetLaw, winGetLaw, fallbackLaw, checkEchoLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw
