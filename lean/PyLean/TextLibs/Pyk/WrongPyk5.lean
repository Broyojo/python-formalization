import PyLean.TextLibs.Pyk.WrongPyk

/-! The small files of Lib/_pyrepl: wrong functions that the laws of Pyk/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem pkFromTag_wrong2 : ¬Law (PkFromTagL) (fun a => (do app (.obj 7) [st "op", st ""])) := refutedBy pkFromTag_iff (.obj 7, st "op", none) pkW
/-- The default is None. -/
theorem pkFromTag_wrong3 : ¬Law (PkFromTagL) (fun a => (do app (.obj 7) [] [(cs "tag", st "op"), (cs "sgr", .none)])) := refutedBy pkFromTag_iff (.obj 7, st "op", none) pkW
/-- The empty text is handed on. -/
theorem pkFromSgr_wrong1 : ¬Law (PkFromSgrL) (fun a => (do app (.obj 7) [] [(cs "sgr", st "")])) := refutedBy pkFromSgr_iff (.obj 7, st "") pkW
theorem pkFromSgr_wrong2 : ¬Law (PkFromSgrL) (fun a => (return .none)) := refutedBy pkFromSgr_iff (.obj 7, st "") pkW
/-- The text is lost. -/
theorem pkFromSgr_wrong3 : ¬Law (PkFromSgrL) (fun a => (do app (.obj 7))) := refutedBy pkFromSgr_iff (.obj 7, st "x") pkW
theorem pkFromSgr_wrong4 : ¬Law (PkFromSgrL) (fun a => (do app (.obj 7) [] [(cs "tag", st "x")])) := refutedBy pkFromSgr_iff (.obj 7, st "x") pkW
theorem pkIsPlain_wrong1 : ¬Law (PkIsPlain) (fun a => (return .bool true)) := refutedBy pkIsPlain_iff (.obj 5) pkW
theorem pkIsPlain_wrong2 : ¬Law (PkIsPlain) (fun a => (do let _ ← pkIsPlain a; return .bool true)) := refutedBy pkIsPlain_iff (.obj 5) pkW
/-- The sgr is not looked at. -/
theorem pkIsPlain_wrong3 : ¬Law (PkIsPlain) (fun a => (do let t ← rd a "tag"; let _ := t; return .bool true)) := refutedBy pkIsPlain_iff (.obj 5) (pkW [] [("tag", .ok .none), ("sgr", .ok (st "x"))])
/-- An empty tag is no tag. -/
theorem pkIsPlain_wrong4 : ¬Law (PkIsPlain) (fun a => (do let t ← rd a "tag"; let _ := t; return .bool true)) := refutedBy pkIsPlain_iff (.obj 5) (pkW [] [("tag", .ok (st ""))])
/-- The cursor on the first place is not seen. -/
theorem pkOnLine_wrong1 : ¬Law (PkOnLine) (fun a => (do let b ← flagL a "cursor_index"; return .bool b)) := refutedBy pkOnLine_iff (.obj 5) pkW
theorem pkOnLine_wrong2 : ¬Law (PkOnLine) (fun a => (do rd a "cursor_index")) := refutedBy pkOnLine_iff (.obj 5) pkW
theorem pkOnLine_wrong3 : ¬Law (PkOnLine) (fun a => (do let _ ← pkOnLine a; return .bool true)) := refutedBy pkOnLine_iff (.obj 5) (pkW [] [("cursor_index", .ok .none)])
/-- The first line is lost. -/
theorem pkPrompt_wrong1 : ¬Law (PkPrompt) (fun a => argF "PromptContent" (fun _ => [V.list [], st ">> ", .int 4]) (pkPrompt a)) := refutedBy pkPrompt_iff (cs "a\n>> ") pkW
theorem pkPrompt_wrong2 : ¬Law (PkPrompt) (fun a => argF "PromptContent" (fun _ => [V.list [.obj 27], st "a\n>> ", .int 4]) (pkPrompt a)) := refutedBy pkPrompt_iff (cs "a\n>> ") pkW
/-- The newline stays. -/
theorem pkPrompt_wrong3 : ¬Law (PkPrompt) (fun a => argF "ContentFragment" (fun _ => [st "a\n", .int 4]) (pkPrompt a)) := refutedBy pkPrompt_iff (cs "a\n>> ") pkW
/-- The width is that of the text with its marks. -/
theorem pkPrompt_wrong4 : ¬Law (PkPrompt) (fun a => argF "wlen" (fun _ => [.str [1, 98, 2, 97]]) (pkPrompt a)) := refutedBy pkPrompt_iff ([1, 98, 2, 97]) pkW
/-- The marks stay in the text. -/
theorem pkPrompt_wrong5 : ¬Law (PkPrompt) (fun a => argF "PromptContent" (fun _ => [V.list [], .str [1, 98, 2, 97], .int 4]) (pkPrompt a)) := refutedBy pkPrompt_iff ([1, 98, 2, 97]) pkW
/-- What is between the marks is lost. -/
theorem pkPrompt_wrong6 : ¬Law (PkPrompt) (fun a => argF "PromptContent" (fun _ => [V.list [], st "a", .int 4]) (pkPrompt a)) := refutedBy pkPrompt_iff ([1, 98, 2, 97]) pkW
theorem pkFragments_wrong1 : ¬Law (PkFragments) (fun a => (do let _ ← pkFragments a; return V.list [.obj 28, .obj 27])) := refutedBy pkFragments_iff (st "xy", .obj 9, .int 0) pkW
/-- A list is given. -/
theorem pkFragments_wrong2 : ¬Law (PkFragments) (fun a => (do let _ ← pkFragments a; return Ut.listV [.obj 27, .obj 28])) := refutedBy pkFragments_iff (st "xy", .obj 9, .int 0) pkW
/-- The style is lost. -/
theorem pkFragments_wrong3 : ¬Law (PkFragments) (fun a => argF "ContentFragment" (fun l => l.take 2) (pkFragments a)) := refutedBy pkFragments_iff (st "xy", .obj 9, .int 0) pkW
theorem pkFragments_wrong4 : ¬Law (PkFragments) (fun a => sk "StyleRef.from_tag" (pkFragments a)) := refutedBy pkFragments_iff (st "xy", .obj 9, .int 0) pkW
/-- The place of the text is lost. -/
theorem pkFragments_wrong5 : ¬Law (PkFragments) (fun a => argF "iter_display_chars" (fun l => l.take 2) (pkFragments a)) := refutedBy pkFragments_iff (st "xy", .obj 9, .int 0) pkW
/-- The theme is asked for without colours too. -/
theorem pkFragments_wrong6 : ¬Law (PkFragments) (fun a => (do let _ ← fn "THEME" []; pkFragments a)) := refutedBy pkFragments_iff (st "xy", .none, .int 0) pkW
theorem pkFragments_wrong7 : ¬Law (PkFragments) (fun a => passL "RuntimeError" (pkFragments a)) := refutedBy pkFragments_iff (st "xy", .obj 9, .int 0) (pkW [("ContentFragment", [oops "StopIteration" ["Exception"]])])
theorem pkFragments_wrong8 : ¬Law (PkFragments) (fun a => sk "StyleRef" (pkFragments a)) := refutedBy pkFragments_iff (st "xy", .obj 9, .int 0) (pkW [] [("tag", .ok .none)])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
