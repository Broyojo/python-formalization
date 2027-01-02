import PyLean.TextLibs.Cpr.WrongCpr

/-! Lib/copyreg.py: wrong functions that the laws of Cpr/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem cprCons_wrong1 : ¬Law (CprCons) (fun a => return .none) := refutedBy cprCons_iff (.int 3) crgW
theorem cprCons_wrong2 : ¬Law (CprCons) (fun a => fail (valueX (cs "constructors must be callable"))) := refutedBy cprCons_iff (.int 3) crgW
/-- What can be called is refused. -/
theorem cprCons_wrong3 : ¬Law (CprCons) (fun a => fail (typeX (cs "constructors must be callable"))) := refutedBy cprCons_iff (.obj 7) crgW
/-- The constructor is not looked at. -/
theorem cprPickle_wrong1 : ¬Law (CprPickle) (fun a => cprPickle { a with cons := none }) := refutedBy cprPickle_iff (⟨.obj 5, .obj 6, some (.int 3)⟩) crgW
/-- It is looked at before the table is written. -/
theorem cprPickle_wrong2 : ¬Law (CprPickle) (fun a => (do let _ ← cprCons (a.cons.getD .none); cprPickle a)) := refutedBy cprPickle_iff (⟨.obj 5, .obj 6, some (.int 3)⟩) crgW
/-- No function can be registered. -/
theorem cprPickle_wrong3 : ¬Law (CprPickle) (fun a => cprPickle { a with fn := .int 0 }) := refutedBy cprPickle_iff (⟨.obj 5, .obj 6, some (.int 3)⟩) crgW
/-- The table is not written. -/
theorem cprPickle_wrong4 : ¬Law (CprPickle) (fun a => cprCons a.fn) := refutedBy cprPickle_iff ⟨.obj 5, .obj 6, none⟩ crgW
/-- The imaginary part is read first. -/
theorem cprComplex_wrong1 : ¬Law (CprComplex) (fun a => (do let i ← rd a "imag"; let r ← rd a "real"; return V.list [cls "complex", V.list [r, i]])) := refutedBy cprComplex_iff (.obj 5) crgW
theorem cprComplex_wrong2 : ¬Law (CprComplex) (fun a => (do let r ← rd a "real"; let i ← rd a "imag"; return V.list [cls "complex", V.list [i, r]])) := refutedBy cprComplex_iff (.obj 5) crgW
theorem cprComplex_wrong3 : ¬Law (CprComplex) (fun a => (do let r ← rd a "real"; let _ ← rd a "imag"; return V.list [cls "complex", V.list [r]])) := refutedBy cprComplex_iff (.obj 5) crgW
theorem cprUnion_wrong1 : ¬Law (CprUnion) (fun a => (do let x ← rd a "__args__"; return V.list [cls "Union", V.list [cls "operator.getitem", x]])) := refutedBy cprUnion_iff (.obj 5) crgW
theorem cprUnion_wrong2 : ¬Law (CprUnion) (fun a => (do let x ← rd a "__args__"; return V.list [cls "operator.getitem", V.list [cls "Union"], x])) := refutedBy cprUnion_iff (.obj 5) crgW
theorem cprUnion_wrong3 : ¬Law (CprUnion) (fun a => rd a "__args__") := refutedBy cprUnion_iff (.obj 5) crgW
/-- The object is read first. -/
theorem cprSuper_wrong1 : ¬Law (CprSuper) (fun a => (do let x ← rd a "__self__"; let y ← rd a "__thisclass__"; return V.list [cls "super", V.list [y, x]])) := refutedBy cprSuper_iff (.obj 5) crgW
theorem cprSuper_wrong2 : ¬Law (CprSuper) (fun a => (do let _ ← rd a "__thisclass__"; let y ← rd a "__self__"; return V.list [cls "super", V.list [y]])) := refutedBy cprSuper_iff (.obj 5) crgW
theorem cprSuper_wrong3 : ¬Law (CprSuper) (fun a => (do let x ← rd a "__thisclass__"; let y ← rd a "__self__"; return V.list [cls "super", V.list [y, x]])) := refutedBy cprSuper_iff (.obj 5) crgW
theorem cprRebuild_wrong1 : ¬Law (CprRebuild) (fun a => cprRebuild (a.1, cprObject, a.2.2)) := refutedBy cprRebuild_iff (.obj 5, .obj 6, .obj 7) crgW
/-- The object is not initialized. -/
theorem cprRebuild_wrong2 : ¬Law (CprRebuild) (fun a => sk "__init__" (cprRebuild a)) := refutedBy cprRebuild_iff (.obj 5, .obj 6, .obj 7) crgW
/-- The state is not given to __new__(). -/
theorem cprRebuild_wrong3 : ¬Law (CprRebuild) (fun a => argM "__new__" (·.take 1) (cprRebuild a)) := refutedBy cprRebuild_iff (.obj 5, .obj 6, .obj 7) crgW
theorem cprRebuild_wrong4 : ¬Law (CprRebuild) (fun a => argM "__init__" (·.take 1) (cprRebuild a)) := refutedBy cprRebuild_iff (.obj 5, .obj 6, .obj 7) crgW
/-- object.__new__() is given the state. -/
theorem cprRebuild_wrong5 : ¬Law (CprRebuild) (fun a => argM "__new__" (· ++ [.none]) (cprRebuild a)) := refutedBy cprRebuild_iff (.obj 5, cprObject, .none) crgW
/-- Each protocol goes. -/
theorem cprReduce_wrong1 : ¬Law (CprReduce) (fun a => cprReduce (a.1, .int 0)) := refutedBy cprReduce_iff (.obj 1, .int 2) crgNo
/-- The state is made without self. -/
theorem cprReduce_wrong2 : ¬Law (CprReduce) (fun a => argF "()" (·.take 1) (cprReduce a)) := refutedBy cprReduce_iff (.obj 1, .int 1) crgOld
/-- The dict is left out. -/
theorem cprReduce_wrong3 : ¬Law (CprReduce) (fun a => (do match ← cprReduce a with | .cons f (.cons x _) => return V.list [f, x] | v => return v)) := refutedBy cprReduce_iff (.obj 1, .int 1) crgNo
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
