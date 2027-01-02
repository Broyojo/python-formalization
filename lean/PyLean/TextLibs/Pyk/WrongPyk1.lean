import PyLean.TextLibs.Pyk.WrongPyk

/-! The small files of Lib/_pyrepl: wrong functions that the laws of Pyk/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- \C- is not looked at. -/
theorem pkOne_wrong1 : ¬Law (PkOneL) (fun a => pkOne (cs "a") 0) := refutedBy pkOne_iff (cs "\\C-a", 0) pkW
/-- The letter stays as it is. -/
theorem pkOne_wrong2 : ¬Law (PkOneL) (fun a => (do let l ← lift (newOf [st "a"]); return V.list [l, .int 4])) := refutedBy pkOne_iff (cs "\\C-a", 0) pkW
theorem pkOne_wrong3 : ¬Law (PkOneL) (fun a => (do let l ← lift (newOf [.str [1]]); return V.list [l, .int 3])) := refutedBy pkOne_iff (cs "\\C-a", 0) pkW
/-- The letter of \M- is made small. -/
theorem pkOne_wrong4 : ¬Law (PkOneL) (fun a => (do let l ← lift (newOf [.str [27], st "a"]); return V.list [l, .int 4])) := refutedBy pkOne_iff (cs "\\M-A", 0) pkW
/-- The escape comes last. -/
theorem pkOne_wrong5 : ¬Law (PkOneL) (fun a => (do let l ← lift (newOf [st "a", .str [27]]); return V.list [l, .int 4])) := refutedBy pkOne_iff (cs "\\M-a", 0) pkW
theorem pkOne_wrong6 : ¬Law (PkOneL) (fun a => (do let l ← lift (newOf [st "left"]); return V.list [l, .int 10])) := refutedBy pkOne_iff (cs "\\C-\\<left>", 0) pkW
/-- Each key may come with \C-. -/
theorem pkOne_wrong7 : ¬Law (PkOneL) (fun a => passL "KeySpecError" (pkOne a.1 a.2)) := refutedBy pkOne_iff (cs "\\C-\\<up>", 0) pkW
/-- A second \C- does no harm. -/
theorem pkOne_wrong8 : ¬Law (PkOneL) (fun a => passL "KeySpecError" (pkOne a.1 a.2)) := refutedBy pkOne_iff (cs "\\C-\\C-a", 0) pkW
/-- s is not looked at. -/
theorem pkOne_wrong9 : ¬Law (PkOneL) (fun a => (do let l ← lift (newOf [.str [1]]); return V.list [l, .int 4])) := refutedBy pkOne_iff (cs "\\001a", 1) pkW
/-- A single backslash at the end is no failure. -/
theorem pkOne_wrong10 : ¬Law (PkOneL) (fun a => passL "IndexError" (pkOne a.1 a.2)) := refutedBy pkOne_iff (cs "\\", 0) pkW
/-- The number is not in base 8. -/
theorem pkOne_wrong11 : ¬Law (PkOneL) (fun a => (do let l ← lift (newOf [.str [65]]); return V.list [l, .int 4])) := refutedBy pkOne_iff (cs "\\065", 0) pkW
/-- The name stands for another key. -/
theorem pkOne_wrong12 : ¬Law (PkOneL) (fun a => (do let l ← lift (newOf [.str [13]]); return V.list [l, .int 8])) := refutedBy pkOne_iff (cs "\\<tab>", 0) pkW
/-- A name that is not known is left out. -/
theorem pkOne_wrong13 : ¬Law (PkOneL) (fun a => passL "KeySpecError" (pkOne a.1 a.2)) := refutedBy pkOne_iff (cs "\\<x>", 0) pkW
theorem pkOne_wrong14 : ¬Law (PkOneL) (fun a => pkOne (cs "a") 1) := refutedBy pkOne_iff (cs "a", 0) pkW
/-- \M- is left out. -/
theorem pkKeys_wrong1 : ¬Law (PkKeys) (fun a => (do lift (newOf [st "a", st "b"]))) := refutedBy pkKeys_iff (st "\\M-ab") pkW
/-- Only the first key is taken. -/
theorem pkKeys_wrong2 : ¬Law (PkKeys) (fun a => (do lift (newOf [.str [27], st "a"]))) := refutedBy pkKeys_iff (st "\\M-ab") pkW
theorem pkKeys_wrong3 : ¬Law (PkKeys) (fun a => (do lift (newOf [st "b", .str [27], st "a"]))) := refutedBy pkKeys_iff (st "\\M-ab") pkW
theorem pkKeys_wrong4 : ¬Law (PkKeys) (fun a => (do lift (newOf [st "\\", st "M", st "-", st "a", st "b"]))) := refutedBy pkKeys_iff (st "\\M-ab") pkW
/-- None is taken for no keys. -/
theorem pkKeys_wrong5 : ¬Law (PkKeys) (fun a => (do lift (newOf []))) := refutedBy pkKeys_iff .none pkW
/-- The empty text gives an empty key. -/
theorem pkKeys_wrong6 : ¬Law (PkKeys) (fun a => (do lift (newOf [.str []]))) := refutedBy pkKeys_iff (st "") pkW
theorem pkAbsPush_wrong1 : ¬Law (PkAbsPushL) (fun a => (do let r ← rd a.1 "results"; let _ ← me r "append" [a.2]; return .none)) := refutedBy pkAbsPush_iff ((.obj 5), (.obj 6)) pkW
theorem pkAbsPush_wrong2 : ¬Law (PkAbsPushL) (fun a => (return a.2)) := refutedBy pkAbsPush_iff ((.obj 5), (.obj 6)) pkW
theorem pkAbsPush_wrong3 : ¬Law (PkAbsPushL) (fun a => (fail (builtinX "NotImplementedError" ["RuntimeError"] []))) := refutedBy pkAbsPush_iff ((.obj 5), (.obj 6)) pkW
theorem pkAbsGet_wrong1 : ¬Law (PkAbsGet) (fun a => (do let r ← rd a "results"; me r "popleft")) := refutedBy pkAbsGet_iff (.obj 5) pkW
theorem pkAbsGet_wrong2 : ¬Law (PkAbsGet) (fun a => (return .bool false)) := refutedBy pkAbsGet_iff (.obj 5) pkW
theorem pkAbsGet_wrong3 : ¬Law (PkAbsGet) (fun a => (fail (builtinX "NotImplementedError" ["RuntimeError"] []))) := refutedBy pkAbsGet_iff (.obj 5) pkW
theorem pkAbsEmpty_wrong1 : ¬Law (PkAbsEmpty) (fun a => (return .bool false)) := refutedBy pkAbsEmpty_iff (.obj 5) pkW
theorem pkAbsEmpty_wrong2 : ¬Law (PkAbsEmpty) (fun a => (return .none)) := refutedBy pkAbsEmpty_iff (.obj 5) pkW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
