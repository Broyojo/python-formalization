import PyLean.TextLibs.Gw.Wrong

/-! The laws of _raw_input, _readline_with_echo_char and getuser for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc (env1 thenNone)
def RawInputLaw (p : O → O → O → O → O → M V) : Prop := ∀ (a : O) (b : O) (c : O) (d : O) (e : O), ∀ w s, RawInputAt a b c d e w s (p a b c d e w s)
theorem rawInputLaw : RawInputLaw rawInput := fun _ _ _ _ _ _ _ => rawInput_iff.2 rfl
theorem ri_wrong {p : O → O → O → O → O → M V} (a : O) (b : O) (c : O) (d : O) (e : O) (w : World) (s : S) (dif : look nsg (p a b c d e w s) ≠ look nsg (rawInput a b c d e w s)) : ¬RawInputLaw p := fun L => law_wrong (fun _ _ _ => rawInput_iff) nsg w s dif (L a b c d e w s)
/-- The newline stays. -/
theorem ri_wrong1 : ¬RawInputLaw (fun a b c d e => turn (st "pw") (st "pw\n") (rawInput a b c d e)) := ri_wrong (some (st "P")) (some (.obj 3)) (some (.obj 4)) none none (tell [yes_, yes_, okN, okN, okS "pw\n"]) sg (by decide +kernel)
/-- The end of the file is an empty password. -/
theorem ri_wrong2 : ¬RawInputLaw (fun a b c d e => calm "EOFError" (st "") (rawInput a b c d e)) := ri_wrong (some (st "P")) (some (.obj 3)) (some (.obj 4)) none none (tell [yes_, yes_, okN, okN, okS ""]) sg (by decide +kernel)
/-- Blanks at the end go too. -/
theorem ri_wrong3 : ¬RawInputLaw (fun a b c d e => turn (st "pw ") (st "pw") (rawInput a b c d e)) := ri_wrong (some (st "P")) (some (.obj 3)) (some (.obj 4)) none none (tell [yes_, yes_, okN, okN, okS "pw \n"]) sg (by decide +kernel)
/-- The prompt is not flushed. -/
theorem ri_wrong4 : ¬RawInputLaw (fun a b c d e => without "flush" (rawInput a b c d e)) := ri_wrong (some (st "P")) (some (.obj 3)) (some (.obj 4)) none none (tell [yes_, yes_, okN, okN, okS "pw"]) sg (by decide +kernel)
/-- The echo character is not used. -/
theorem ri_wrong5 : ¬RawInputLaw (fun a b c d e => rawInput a b c none e) := ri_wrong (some (st "P")) (some (.obj 3)) (some (.obj 4)) (some (st "*")) none (tell [yes_, yes_, okN, okN, okS "pw"]) sg (by decide +kernel)
/-- stdout is the stream when it is left out. -/
theorem ri_wrong6 : ¬RawInputLaw (fun a b c d e => seen "sys.stderr" (.obj 7) (rawInput a b c d e)) := ri_wrong (some (st "P")) none none none none (tell [okN, okN, okS "pw"]) sg (by decide +kernel)
/-- A prompt that the stream cannot write is an error. -/
theorem ri_wrong7 : ¬RawInputLaw (fun a b c d e => failed "UnicodeEncodeError" (rawInput a b c d e)) := ri_wrong (some (st "P")) (some (.obj 3)) (some (.obj 4)) none none (tell [yes_, yes_, errG "UnicodeEncodeError", okS "ascii", okS "b", okS "ascii", okS "?", okN, okN, okS "pw"]) sg (by decide +kernel)
/-- The characters of the terminal are lost. -/
theorem ri_wrong8 : ¬RawInputLaw (fun a b c d e => rawInput a b c d none) := ri_wrong (some (st "P")) (some (.obj 3)) (some (.obj 4)) (some (st "*")) (some (dictV [])) (tell [yes_, yes_, okN, okN, okS "pw"]) sg (by decide +kernel)
def EchoLineLaw (p : V → V → V → O → O → M V) : Prop := ∀ (a : V) (b : V) (c : V) (d : O) (e : O), ∀ w s, EchoLineAt a b c d e w s (p a b c d e w s)
theorem echoLineLaw : EchoLineLaw echoLine := fun _ _ _ _ _ _ _ => echoLine_iff.2 rfl
theorem el_wrong {p : V → V → V → O → O → M V} (a : V) (b : V) (c : V) (d : O) (e : O) (w : World) (s : S) (dif : look nsg (p a b c d e w s) ≠ look nsg (echoLine a b c d e w s)) : ¬EchoLineLaw p := fun L => law_wrong (fun _ _ _ => echoLine_iff) nsg w s dif (L a b c d e w s)
/-- The characters of the terminal are lost. -/
theorem el_wrong1 : ¬EchoLineLaw (fun a b c d e => echoLine a b c none e) := el_wrong (.obj 3) (.obj 4) (st "*") (some (dictV [])) none (tell [ob 8, okS "pw"]) sg (by decide +kernel)
/-- The prompt is lost. -/
theorem el_wrong2 : ¬EchoLineLaw (fun a b c d e => echoLine a b c d none) := el_wrong (.obj 3) (.obj 4) (st "*") none (some (st "P")) (tell [ob 8, okS "pw"]) sg (by decide +kernel)
/-- No characters when they are left out -/
theorem el_wrong3 : ¬EchoLineLaw (fun a b c d e => echoLine a b c (some (dflt d (dictV []))) e) := el_wrong (.obj 3) (.obj 4) (st "*") none none (tell [ob 8, okS "pw"]) sg (by decide +kernel)
/-- The line is not given back. -/
theorem el_wrong4 : ¬EchoLineLaw (fun a b c d e => thenNone (echoLine a b c d e)) := el_wrong (.obj 3) (.obj 4) (st "*") none none (tell [ob 8, okS "pw"]) sg (by decide +kernel)
def GetUserLaw (p : M V) : Prop := ∀ w s, GetUserAt w s (p w s)
theorem getUserLaw : GetUserLaw getUser := fun _ _ => getUser_iff.2 rfl
theorem us_wrong {p : M V} (w : World) (s : S) (dif : look nsg (p w s) ≠ look nsg (getUser w s)) : ¬GetUserLaw p := fun L => law_wrong (fun _ _ _ => getUser_iff) nsg w s dif (L w s)
/-- USER is before LOGNAME. -/
theorem us_wrong1 : ¬GetUserLaw (turn (st "a") (st "b") getUser) := us_wrong (tell []) (gpS [("os.environ", env1 [("LOGNAME", "a"), ("USER", "b")])]) (by decide +kernel)
/-- The environment is not looked at. -/
theorem us_wrong2 : ¬GetUserLaw (seen "os.environ" (dictV []) getUser) := us_wrong (tell [okN, .ok (.int 5), .ok (Dt.tupleV [st "me"])]) (gpS [("os.environ", env1 [("USERNAME", "a")])]) (by decide +kernel)
/-- A variable that is empty is a name. -/
theorem us_wrong3 : ¬GetUserLaw (turn (st "b") (st "") getUser) := us_wrong (tell []) (gpS [("os.environ", env1 [("LOGNAME", ""), ("USER", "b")])]) (by decide +kernel)
/-- Without the module pwd it is None. -/
theorem us_wrong4 : ¬GetUserLaw (calm "OSError" .none getUser) := us_wrong (tell [errG "ImportError"]) sg (by decide +kernel)
/-- The KeyError is not the cause of the OSError. -/
theorem us_wrong5 : ¬GetUserLaw (unsaved "the cause" getUser) := us_wrong (tell [okN, .ok (.int 5), errG "KeyError"]) sg (by decide +kernel)
/-- The effective user -/
theorem us_wrong6 : ¬GetUserLaw (relog "os.getuid" (fun c => { c with fn := cs "os.geteuid" }) getUser) := us_wrong (tell [okN, .ok (.int 5), .ok (Dt.tupleV [st "me"])]) sg (by decide +kernel)
/-- _raw_input, _readline_with_echo_char, getuser -/
def GetpassLine : Prop := RawInputLaw rawInput ∧ EchoLineLaw echoLine ∧ GetUserLaw getUser
theorem getpassLine : GetpassLine := ⟨rawInputLaw, echoLineLaw, getUserLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Gw
