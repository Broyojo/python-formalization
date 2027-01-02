import PyLean.TextLibs.Pyk.WrongPyk

/-! The small files of Lib/_pyrepl: wrong functions that the laws of Pyk/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pkControl_wrong3 : ¬Law (PkControl) (fun a => (return st "\\x01")) := refutedBy pkControl_iff (.str [1]) pkW
/-- DEL is no control character. -/
theorem pkControl_wrong4 : ¬Law (PkControl) (fun a => (return .none)) := refutedBy pkControl_iff (.str [127]) pkW
theorem pkControl_wrong5 : ¬Law (PkControl) (fun a => (return .str [94, 191])) := refutedBy pkControl_iff (.str [127]) pkW
/-- A space is one. -/
theorem pkControl_wrong6 : ¬Law (PkControl) (fun a => (return .str [94, 96])) := refutedBy pkControl_iff (.str [32]) pkW
/-- Two characters are no failure. -/
theorem pkControl_wrong7 : ¬Law (PkControl) (fun a => passL "TypeError" (pkControl a)) := refutedBy pkControl_iff (st "ab") pkW
/-- Nothing is asked. -/
theorem pkWidth_wrong1 : ¬Law (PkWidthL) (fun a => (return .int 2)) := refutedBy pkWidth_iff (none, .str [20013]) pkW
theorem pkWidth_wrong2 : ¬Law (PkWidthL) (fun a => (do let _ ← pkWidth a.1 a.2; return .int 1)) := refutedBy pkWidth_iff (none, .str [20013]) pkW
/-- A combining character takes room. -/
theorem pkWidth_wrong3 : ¬Law (PkWidthL) (fun a => (do let _ ← pkWidth a.1 a.2; return .int 2)) := refutedBy pkWidth_iff (none, .str [20013]) (pkW [("unicodedata.combining", [.ok (.int 230)])])
/-- A joiner takes room. -/
theorem pkWidth_wrong4 : ¬Law (PkWidthL) (fun a => (do let _ ← pkWidth a.1 a.2; return .int 1)) := refutedBy pkWidth_iff (none, .str [20013]) (pkW [("unicodedata.category", [.ok (st "Cf")])])
/-- A soft hyphen takes none. -/
theorem pkWidth_wrong5 : ¬Law (PkWidthL) (fun a => (do let _ ← pkWidth a.1 a.2; return .int 0)) := refutedBy pkWidth_iff (none, .str [173]) (pkW [("unicodedata.category", [.ok (st "Cf")])])
/-- An ambiguous character is wide. -/
theorem pkWidth_wrong6 : ¬Law (PkWidthL) (fun a => (do let _ ← pkWidth a.1 a.2; return .int 2)) := refutedBy pkWidth_iff (none, .str [20013]) (pkW [("unicodedata.east_asian_width", [.ok (st "A")])])
/-- The answer is not kept. -/
theorem pkWidth_wrong7 : ¬Law (PkWidthL) (fun a => pkWidth none a.2) := refutedBy pkWidth_iff (some (.int 2), .str [20013]) pkW
/-- A control character takes no room. -/
theorem pkWidth_wrong8 : ¬Law (PkWidthL) (fun a => (return .int 0)) := refutedBy pkWidth_iff (none, .str [0]) pkW
/-- The escape is counted. -/
theorem pkLen_wrong1 : ¬Law (PkLen) (fun a => (do let _ ← pkLen a; return .int 12)) := refutedBy pkLen_iff (cs "a\x1b[1mb") pkW
theorem pkLen_wrong2 : ¬Law (PkLen) (fun a => (do let _ ← pkLen a; return .int 4)) := refutedBy pkLen_iff (cs "a\x1b[1mb") pkW
theorem pkLen_wrong3 : ¬Law (PkLen) (fun a => (return .int 6)) := refutedBy pkLen_iff (cs "a\x1b[1mb") pkW
/-- A single \x1a is as wide as another control character. -/
theorem pkLen_wrong4 : ¬Law (PkLen) (fun a => (do let _ ← pkLen a; return .int 2)) := refutedBy pkLen_iff [26] pkW
/-- A \x1a has no room of its own. -/
theorem pkLen_wrong5 : ¬Law (PkLen) (fun a => (do let _ ← pkLen a; return .int 4)) := refutedBy pkLen_iff ([26, 97]) pkW
/-- An escape that is not finished takes no room. -/
theorem pkLen_wrong6 : ¬Law (PkLen) (fun a => (do let _ ← pkLen a; return .int 2)) := refutedBy pkLen_iff ([27, 91]) pkW
/-- The text between them stays. -/
theorem pkUnbracket_wrong1 : ¬Law (PkUnbracketL) (fun a => (return st "abc")) := refutedBy pkUnbracket_iff ([97, 1, 98, 2, 99], some (.bool true)) pkW
theorem pkUnbracket_wrong2 : ¬Law (PkUnbracketL) (fun a => (return st "a")) := refutedBy pkUnbracket_iff ([97, 1, 98, 2, 99], some (.bool true)) pkW
theorem pkUnbracket_wrong3 : ¬Law (PkUnbracketL) (fun a => (return .str [97, 1, 98, 2, 99])) := refutedBy pkUnbracket_iff ([97, 1, 98, 2, 99], some (.bool true)) pkW
/-- The default takes the text between them away. -/
theorem pkUnbracket_wrong4 : ¬Law (PkUnbracketL) (fun a => (return st "ac")) := refutedBy pkUnbracket_iff ([97, 1, 98, 2, 99], none) pkW
theorem pkUnbracket_wrong5 : ¬Law (PkUnbracketL) (fun a => (return st "a")) := refutedBy pkUnbracket_iff ([1, 98, 2, 97, 1, 99, 2], some (.bool false)) pkW
/-- It goes on to the last \x02. -/
theorem pkUnbracket_wrong6 : ¬Law (PkUnbracketL) (fun a => (return st "")) := refutedBy pkUnbracket_iff ([1, 98, 2, 97, 1, 99, 2], some (.bool true)) pkW
/-- A newline may stand between them. -/
theorem pkUnbracket_wrong7 : ¬Law (PkUnbracketL) (fun a => (return st "")) := refutedBy pkUnbracket_iff ([1, 10, 2], some (.bool true)) pkW
/-- A \x01 alone goes away. -/
theorem pkUnbracket_wrong8 : ¬Law (PkUnbracketL) (fun a => (return st "a")) := refutedBy pkUnbracket_iff ([1, 97], some (.bool true)) pkW
/-- No sgr is handed on. -/
theorem pkFromTag_wrong1 : ¬Law (PkFromTagL) (fun a => (do app (.obj 7) [] [(cs "tag", st "op")])) := refutedBy pkFromTag_iff (.obj 7, st "op", none) pkW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
