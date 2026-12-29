import PyLean.TextLibs.Dt.CheckerLaw
import PyLean.TextLibs.Dt.FinderWrong

/-! Wrong functions for the laws of OutputChecker, and the statement of the entry -/

namespace PyLean.TextLibs.Pdb.Out.Dt

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def AsciiLaw (p : V → M V) : Prop := ∀ v w s, Chars v → AsciiAt v w s (p v w s)
theorem ascii_wrong {p} (v : V) (hv : Chars v) (h : look [] (p v w0 ab) ≠ look [] (toAscii v w0 ab)) : ¬AsciiLaw p := fun L => off [] ((ascii_iff hv).1 (L v w0 ab hv)) h
theorem chars_str {t : T} (h : ∀ c ∈ t, c < 1114112) : Chars (.str t) := fun _ q => by cases q; exact h
/-- é stays as it is, as in Latin-1. -/
theorem ascii_wrong1 : ¬AsciiLaw (fun v => match v with | .str t => return .str (t.flatMap fun c => if c < 256 then [c] else escC c) | v => toAscii v) := ascii_wrong (.str [233]) (chars_str (by decide)) (by decide +kernel)
/-- A character is left out, as with ignore. -/
theorem ascii_wrong2 : ¬AsciiLaw (fun v => match v with | .str t => return .str (t.filter (· < 128)) | v => toAscii v) := ascii_wrong (.str [233]) (chars_str (by decide)) (by decide +kernel)
/-- \x is written as \u00. -/
theorem ascii_wrong3 : ¬AsciiLaw (fun v => match v with | .str t => return .str (t.flatMap fun c => if c < 128 then [c] else cs "\\u" ++ hexN 4 c) | v => toAscii v) := ascii_wrong (.str [233]) (chars_str (by decide)) (by decide +kernel)
/-- None is an empty text. -/
theorem ascii_wrong4 : ¬AsciiLaw (fun v => if v = .none then return .str [] else toAscii v) := ascii_wrong .none (fun _ q => by cases q) (by decide +kernel)

def CheckLaw (p : V → V → Int → M V) : Prop := ∀ a b o w s, CheckAt a b o w s (p a b o w s)
/-- What _toAscii gives for got and want, and what _ellipsis_match says -/
def outs (got want : String) (more : List A := []) : World := tell (.ok (st got) :: .ok (st want) :: more)
theorem check_wrong {p} (o w) (h : look [] (p (st "w") (st "g") o w ab) ≠ look [] (checkOutput (st "w") (st "g") o w ab)) : ¬CheckLaw p := fun L => off [] (check_iff.1 (L (st "w") (st "g") o w ab)) h
/-- True for 1 is never taken. -/
theorem check_wrong1 : ¬CheckLaw (fun a b o => checkOutput a b (if flagOn o 1 = true then o else o + 1)) := check_wrong 0 (outs "True\n" "1\n") (by decide +kernel)
/-- 1 for True is taken too. -/
theorem check_wrong2 : ¬CheckLaw (fun a b o => do let r ← checkOutput a b o; if r = .bool false ∧ ¬flagOn o 1 = true then return .bool true else return r) := check_wrong 0 (outs "1\n" "True\n") (by decide +kernel)
/-- The flag for <BLANKLINE> is looked at the wrong way round. -/
theorem check_wrong3 : ¬CheckLaw (fun a b o => checkOutput a b (if flagOn o 2 = true then o - 2 else o + 2)) := check_wrong 0 (outs "a\n\nb" "a\n<BLANKLINE>\nb") (by decide +kernel)
/-- White space is always passed over. -/
theorem check_wrong4 : ¬CheckLaw (fun a b o => checkOutput a b (if flagOn o 4 = true then o else o + 4)) := check_wrong 0 (outs "a  b" "a b") (by decide +kernel)
/-- An exception of _toAscii is False. -/
theorem check_wrong5 : ¬CheckLaw (fun a b o => tryX (checkOutput a b o) ["AttributeError"] fun _ => return .bool false) := check_wrong 0 (tell [AE]) (by decide +kernel)
/-- The arguments of _ellipsis_match are exchanged. -/
theorem check_wrong6 : ¬CheckLaw (fun a b o => altered (renamed "_ellipsis_match" fun x => { x with args := x.args.reverse }) (checkOutput a b o)) := check_wrong 8 (outs "ab" "a...") (by decide +kernel)

def FancyLaw (p : V → V → Int → M V) : Prop := ∀ a b o w s, FancyAt a b o w s (p a b o w s)
theorem fancy_wrong {p} (a b o) (h : look [] (p a b o w0 ab) ≠ look [] (fancyDiff a b o w0 ab)) : ¬FancyLaw p := fun L => off [] (fancy_iff.1 (L a b o w0 ab)) h
/-- Two line ends are enough. -/
theorem fancy_wrong1 : ¬FancyLaw (fun a b o => do if flagOn o 64 = true ∧ ¬flagOn o 256 = true then return .bool (decide ((← countM a) > 1 ∧ (← countM b) > 1)) else fancyDiff a b o) := fancy_wrong (st "\n\n") (st "\n\n") 64 (by decide +kernel)
/-- got is not looked at. -/
theorem fancy_wrong2 : ¬FancyLaw (fun a _ o => fancyDiff a a o) := fancy_wrong (st "\n\n\n") (st "") 64 (by decide +kernel)
/-- An ndiff needs the lines too. -/
theorem fancy_wrong3 : ¬FancyLaw (fun a b o => fancyDiff a b (if flagOn o 256 = true then 64 else o)) := fancy_wrong (st "") (st "") 256 (by decide +kernel)
/-- A want of None has no lines, instead of the AttributeError. -/
theorem fancy_wrong4 : ¬FancyLaw (fun a b o => tryX (fancyDiff a b o) ["AttributeError"] fun _ => return .bool false) := fancy_wrong .none (st "") 64 (by decide +kernel)

def OutputLaw (p : V → T → Int → M V) : Prop := ∀ e g o w s, OutputAt e g o w s (p e g o w s)
theorem output_wrong {p} (g o w) (h : look [] (p (.obj 1) g o w ab) ≠ look [] (outputDifference (.obj 1) g o w ab)) : ¬OutputLaw p := fun L => off [] (output_iff.1 (L (.obj 1) g o w ab)) h
/-- Blank lines of got are shown as they are. -/
theorem output_wrong1 : ¬OutputLaw (fun e g o => outputDifference e g (if flagOn o 2 = true then o else o + 2)) := output_wrong (cs "\n") 0 (tell [.ok (st "")]) (by decide +kernel)
/-- An empty output is a blank line. -/
theorem output_wrong2 : ¬OutputLaw (fun e g o => outputDifference e (if g = [] then cs "<BLANKLINE>" else g) o) := output_wrong [] 0 (tell [.ok (st "")]) (by decide +kernel)
def three : List A := [.ok (st "a"), .ok (.bool true), .ok (V.list [st "1", st "2", st "3"]), .ok (st "i")]
/-- Three lines around a change, as difflib does by itself. -/
theorem output_wrong3 : ¬OutputLaw (fun e g o => altered (renamed "difflib.unified_diff" fun x => { x with kw := [(cs "n", .int 3)] }) (outputDifference e g o)) := output_wrong (cs "b") 64 (tell three) (by decide +kernel)
/-- The two lines of the header are kept. -/
theorem output_wrong4 : ¬OutputLaw (fun e g o => altered (renamed "_indent" fun x => { x with args := x.args.map fun v => if v = st "3" then st "123" else v }) (outputDifference e g o)) := output_wrong (cs "b") 64 (tell three) (by decide +kernel)
/-- A diff without a flag is an ndiff, instead of the AssertionError. -/
theorem output_wrong5 : ¬OutputLaw (fun e g o => tryX (outputDifference e g o) ["AssertionError"] fun _ => outputDifference e g 256) := output_wrong (cs "b") 0 (tell [.ok (st "a"), .ok (.bool true)]) (by decide +kernel)

def CheckerHere : Prop := AsciiLaw toAscii ∧ CheckLaw checkOutput ∧ FancyLaw fancyDiff ∧ OutputLaw outputDifference
theorem checkerHere : CheckerHere := ⟨fun _ _ _ h => (ascii_iff h).2 rfl, fun _ _ _ _ _ => check_iff.2 rfl, fun _ _ _ _ _ => fancy_iff.2 rfl, fun _ _ _ _ _ => output_iff.2 rfl⟩
end PyLean.TextLibs.Pdb.Out.Dt
