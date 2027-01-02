import PyLean.TextLibs.Clz.WrongClz

/-! Lib/_colorize.py: wrong functions that the laws of Clz/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem clzInit_wrong1 : ¬Law (ClzInit) (fun a => sk "super().__setattr__" (clzInit a)) := refutedBy clzInit_iff (.obj 5) clzW
theorem clzInit_wrong2 : ¬Law (ClzInit) (fun a => return .none) := refutedBy clzInit_iff (.obj 5) clzW
theorem clzInit_wrong3 : ¬Law (ClzInit) (fun a => argF "super().__setattr__" (fun l => [st "name_to_value"] ++ l.drop 1) (clzInit a)) := refutedBy clzInit_iff (.obj 5) clzW
/-- The colors are empty. -/
theorem clzInit_wrong4 : ¬Law (ClzInit) (fun a => argF "super().__setattr__" (fun _ => [st "_name_to_value", V.list [cls "__getitem__", dictOf [(st "a", st ""), (st "b", st "")]]]) (clzInit a)) := refutedBy clzInit_iff (.obj 5) clzW
/-- What was given is not used. -/
theorem clzCopy_wrong1 : ¬Law (fun a => ClzCopy a [(cs "b", .int 3)]) (fun a => clzCopy a []) := refutedBy clzCopy_iff (.obj 5) clzW
theorem clzCopy_wrong2 : ¬Law (fun a => ClzCopy a [(cs "b", .int 3)]) (fun a => clzCopy a [(cs "a", .int 3)]) := refutedBy clzCopy_iff (.obj 5) clzW
theorem clzCopy_wrong3 : ¬Law (fun a => ClzCopy a [(cs "b", .int 3)]) (fun a => clzPlain a) := refutedBy clzCopy_iff (.obj 5) clzW
/-- The section itself is given. -/
theorem clzCopy_wrong4 : ¬Law (fun a => ClzCopy a [(cs "b", .int 3)]) (fun a => (do let _ ← clzCopy a [(cs "b", .int 3)]; return a)) := refutedBy clzCopy_iff (.obj 5) clzW
/-- The other colors are those of the class. -/
theorem clzCopy_wrong5 : ¬Law (fun a => ClzCopy a [(cs "b", .int 3)]) (fun a => (do let t ← fn "type" [a]; app t [] [(cs "b", .int 3)])) := refutedBy clzCopy_iff (.obj 5) clzW
theorem clzPlain_wrong1 : ¬Law (ClzPlain) (fun a => clzCopy a []) := refutedBy clzPlain_iff (.obj 5) clzW
/-- The colors of the class are kept. -/
theorem clzPlain_wrong2 : ¬Law (ClzPlain) (fun a => (do let _ ← rd a "__dataclass_fields__"; app a [] [])) := refutedBy clzPlain_iff (.obj 5) clzW
theorem clzPlain_wrong3 : ¬Law (ClzPlain) (fun a => (do let _ ← rd a "__dataclass_fields__"; app a [] [(cs "a", .none), (cs "b", .none)])) := refutedBy clzPlain_iff (.obj 5) clzW
theorem clzGet_wrong1 : ¬Law (ClzGet) (fun a => lift (itemGet a.1 a.2)) := refutedBy clzGet_iff (.obj 5, st "a") clzW
theorem clzGet_wrong2 : ¬Law (ClzGet) (fun a => me a.1 "_name_to_value" [] []) := refutedBy clzGet_iff (.obj 5, st "a") clzW
theorem clzGet_wrong3 : ¬Law (ClzGet) (fun a => rd a.1 "_name_to_value") := refutedBy clzGet_iff (.obj 5, st "a") clzW
theorem clzLen_wrong1 : ¬Law (ClzLen) (fun a => return .int 2) := refutedBy clzLen_iff (.obj 5) clzW
theorem clzLen_wrong2 : ¬Law (ClzLen) (fun a => (do let n ← clzLen a; return .bool (decide (n = .int 2)))) := refutedBy clzLen_iff (.obj 5) clzW
theorem clzLen_wrong3 : ¬Law (ClzLen) (fun a => (do let _ ← rd a "__dataclass_fields__"; return .int 3)) := refutedBy clzLen_iff (.obj 5) clzW
theorem clzIter_wrong1 : ¬Law (ClzIter) (fun a => rd a "__dataclass_fields__") := refutedBy clzIter_iff (.obj 5) clzW
theorem clzIter_wrong2 : ¬Law (ClzIter) (fun a => (do let _ ← rd a "__dataclass_fields__"; fn "iter" [a])) := refutedBy clzIter_iff (.obj 5) clzW
theorem clzIter_wrong3 : ¬Law (ClzIter) (fun a => fn "iter" [a]) := refutedBy clzIter_iff (.obj 5) clzW
/-- What was given is not used. -/
theorem clzTheme_wrong1 : ¬Law (fun a => ClzTheme a [none, some (.int 7)]) (fun a => clzTheme a []) := refutedBy clzTheme_iff (.obj 5) clzW
theorem clzTheme_wrong2 : ¬Law (fun a => ClzTheme a [none, some (.int 7)]) (fun a => clzTheme a [some (.int 7)]) := refutedBy clzTheme_iff (.obj 5) clzW
/-- The last section is forgotten. -/
theorem clzTheme_wrong3 : ¬Law (fun a => ClzTheme a [none, some (.int 7)]) (fun a => argK "" (·.take 13) (clzTheme a [none, some (.int 7)])) := refutedBy clzTheme_iff (.obj 5) clzW
theorem clzTheme_wrong4 : ¬Law (fun a => ClzTheme a [none, some (.int 7)]) (fun a => (do let _ ← clzTheme a [none, some (.int 7)]; return a)) := refutedBy clzTheme_iff (.obj 5) clzW
/-- The last section has its colors. -/
theorem clzBare_wrong1 : ¬Law (ClzBare) (fun a => argK "" (·.take 13) (clzBare a)) := refutedBy clzBare_iff (.obj 5) clzW
theorem clzBare_wrong2 : ¬Law (ClzBare) (fun a => app a [] []) := refutedBy clzBare_iff (.obj 5) clzW
theorem clzBare_wrong3 : ¬Law (ClzBare) (fun a => argK "" (fun k => k.map fun p => (p.1, .none)) (clzBare a)) := refutedBy clzBare_iff (.obj 5) clzW
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
