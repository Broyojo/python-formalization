import PyLean.TextLibs.Pyk.WrongPyk

/-! The small files of Lib/_pyrepl: wrong functions that the laws of Pyk/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pkEmpty_wrong3 : ¬Law (PkEmpty) (fun a => (do rd a "results")) := refutedBy pkEmpty_iff (.obj 5) pkW
/-- There is no newline. -/
theorem pkTrace_wrong1 : ¬Law (PkTrace) (fun a => argM "write" (fun _ => [st "f"]) (pkTrace a)) := refutedBy pkTrace_iff ⟨.obj 5, st "x", [.int 1], []⟩ pkW
theorem pkTrace_wrong2 : ¬Law (PkTrace) (fun a => sk "flush" (pkTrace a)) := refutedBy pkTrace_iff ⟨.obj 5, st "x", [.int 1], []⟩ pkW
/-- The arguments are not put in. -/
theorem pkTrace_wrong3 : ¬Law (PkTrace) (fun a => argM "write" (fun _ => [st "x\n"]) (pkTrace a)) := refutedBy pkTrace_iff ⟨.obj 5, st "x", [.int 1], []⟩ pkW
/-- A line without arguments is formatted too. -/
theorem pkTrace_wrong4 : ¬Law (PkTrace) (fun a => (do let _ ← fn "str.format" [st "x"] []; pkTrace a)) := refutedBy pkTrace_iff ⟨.obj 5, st "x", [], []⟩ pkW
/-- Without a file the line is formatted. -/
theorem pkTrace_wrong5 : ¬Law (PkTrace) (fun a => (do let _ ← fn "str.format" [st "x", .int 1] []; return .none)) := refutedBy pkTrace_iff ⟨.none, st "x", [.int 1], []⟩ pkW
theorem pkTrace_wrong6 : ¬Law (PkTrace) (fun a => (return .int 2)) := refutedBy pkTrace_iff ⟨.obj 5, st "x", [.int 1], []⟩ pkW
/-- Nothing shows that there is more. -/
theorem pkShort_wrong1 : ¬Law (PkShortL) (fun a => (return st "'ab'")) := refutedBy pkShort_iff (st "abcd", some (.int 2)) pkW
/-- repr() is not used. -/
theorem pkShort_wrong2 : ¬Law (PkShortL) (fun a => (return st "ab...")) := refutedBy pkShort_iff (st "abcd", some (.int 2)) pkW
theorem pkShort_wrong3 : ¬Law (PkShortL) (fun a => (return st "'ab'...")) := refutedBy pkShort_iff (st "abcd", some (.int 2)) pkW
/-- A text of just this length is cut. -/
theorem pkShort_wrong4 : ¬Law (PkShortL) (fun a => (return st "'ab...'")) := refutedBy pkShort_iff (st "ab", some (.int 2)) pkW
theorem pkShort_wrong5 : ¬Law (PkShortL) (fun a => (return st "'abcd'")) := refutedBy pkShort_iff (st "abcd", some (.int 2)) pkW
theorem pkShort_wrong6 : ¬Law (PkShortL) (fun a => pkShort a.1 (some (.int 3))) := refutedBy pkShort_iff (st "abcd", none) pkW
/-- A limit below 0 leaves nothing. -/
theorem pkShort_wrong7 : ¬Law (PkShortL) (fun a => (return st "'...'")) := refutedBy pkShort_iff (st "abcd", some (.int (-1))) pkW
theorem pkTheme_wrong1 : ¬Law (PkTheme) (fun a => nk "_colorize.get_theme" (pkTheme a)) := refutedBy pkTheme_iff ([(cs "force_color", .bool true)]) pkW
/-- The whole theme is given. -/
theorem pkTheme_wrong2 : ¬Law (PkTheme) (fun a => (do fn "_colorize.get_theme" [] a)) := refutedBy pkTheme_iff ([(cs "force_color", .bool true)]) pkW
theorem pkTheme_wrong3 : ¬Law (PkTheme) (fun a => asA "syntax" "timeit" (pkTheme a)) := refutedBy pkTheme_iff ([(cs "force_color", .bool true)]) pkW
/-- The end is not in the span. -/
theorem pkFromRe_wrong1 : ¬Law (PkFromReL) (fun a => (do let _ ← me (.obj 8) "span" [.int 1]; app (.obj 7) [.int 3, .int 7])) := refutedBy pkFromRe_iff (.obj 7, .obj 8, .int 1) pkW
/-- The group is not looked at. -/
theorem pkFromRe_wrong2 : ¬Law (PkFromReL) (fun a => argM "span" (fun _ => []) (pkFromRe a.1 a.2.1 a.2.2)) := refutedBy pkFromRe_iff (.obj 7, .obj 8, .int 1) pkW
theorem pkFromRe_wrong3 : ¬Law (PkFromReL) (fun a => (do let _ ← me (.obj 8) "span" [.int 1]; app (.obj 7) [.int 2, .int 6])) := refutedBy pkFromRe_iff (.obj 7, .obj 8, .int 1) pkW
/-- The class is not asked. -/
theorem pkFromRe_wrong4 : ¬Law (PkFromReL) (fun a => (do let _ ← me (.obj 8) "span" [.int 1]; return V.list [.int 3, .int 6])) := refutedBy pkFromRe_iff (.obj 7, .obj 8, .int 1) pkW
/-- The lines are counted from 0. -/
theorem pkFromToken_wrong1 : ¬Law (PkFromTokenL) (fun a => pkFromToken a.1 a.2.1 [10, 20, 30]) := refutedBy pkFromToken_iff (.obj 7, .obj 8, [0, 10, 20]) pkW
theorem pkFromToken_wrong2 : ¬Law (PkFromTokenL) (fun a => (do let _ ← pkFromToken a.1 a.2.1 a.2.2; return .int 0)) := refutedBy pkFromToken_iff (.obj 7, .obj 8, [0, 10, 20]) pkW
theorem pkFromToken_wrong3 : ¬Law (PkFromTokenL) (fun a => pkFromToken a.1 a.2.1 [0, 10, 21]) := refutedBy pkFromToken_iff (.obj 7, .obj 8, [0, 10, 20]) pkW
/-- A brace at the end of a text in an f-string is not counted twice. -/
theorem pkFromToken_wrong4 : ¬Law (PkFromTokenL) (fun a => (do let b ← rd (.obj 8) "type"; let _ ← rd (.obj 8) "string"; let _ ← rd (.obj 8) "start"; let _ ← rd (.obj 8) "start"; let _ ← rd (.obj 8) "end"; let _ ← rd (.obj 8) "end"; let _ := b; app (.obj 7) [.int 11, .int 23])) := refutedBy pkFromToken_iff (.obj 7, .obj 8, [0, 10, 20]) (pkW [] [("type", .ok (.int 60))])
/-- A line that is not there is no failure. -/
theorem pkFromToken_wrong5 : ¬Law (PkFromTokenL) (fun a => passL "IndexError" (pkFromToken a.1 a.2.1 a.2.2)) := refutedBy pkFromToken_iff (.obj 7, .obj 8, [0]) pkW
theorem pkControl_wrong1 : ¬Law (PkControl) (fun a => (return .str [94, 1])) := refutedBy pkControl_iff (.str [1]) pkW
theorem pkControl_wrong2 : ¬Law (PkControl) (fun a => (return .none)) := refutedBy pkControl_iff (.str [1]) pkW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
