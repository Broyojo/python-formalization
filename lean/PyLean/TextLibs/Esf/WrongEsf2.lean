import PyLean.TextLibs.Esf.WrongEsf

/-! Lib/encodings/__init__.py: wrong functions that the laws of Esf/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The fifth member is not looked at. -/
theorem esfMade_wrong6 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => hear "callable" yes (esfMade a.1 a.2)) := refutedBy esfMade_iff (.obj 5, V.list [esfF, esfF, .none, .none, esfF]) (esfW esf4 [("callable", [yes, yes, no])])
theorem esfMade_wrong7 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => hear "callable" yes (esfMade a.1 a.2)) := refutedBy esfMade_iff (.obj 5, esf4) (esfW esf4 [("callable", [yes, no])])
/-- The name in the entry is replaced. -/
theorem esfMade_wrong8 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => argF "codecs.CodecInfo" (fun l => l.take 6 ++ [st "x"]) (esfMade a.1 a.2)) := refutedBy esfMade_iff (.obj 5, esf7) (esfW esf4)
/-- A None in the place of the name is replaced; the body puts the name behind it. -/
theorem esfMade_wrong9 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => argF "codecs.CodecInfo" (fun l => l.take 6 ++ [st "x"]) (esfMade a.1 a.2)) := refutedBy esfMade_iff (.obj 5, esf7n) (esfW esf4)
/-- No None is put in for what is missing. -/
theorem esfMade_wrong10 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => argF "codecs.CodecInfo" (fun l => l.take 4 ++ [st "x"]) (esfMade a.1 a.2)) := refutedBy esfMade_iff (.obj 5, esf4) (esfW esf4)
/-- What stands behind the last dot -/
theorem esfNamed_wrong1 : ¬Law (fun a : V × V => EsfNamed a.1 a.2) (fun a => (do let _ ← rd a.1 "__name__"; return V.list [esfF, esfF, .none, .none, .none, .none, st "b"])) := refutedBy esfNamed_iff (.obj 5, esf4) (slW [("__name__", .ok (st "encodings.a.b"))])
/-- The whole name -/
theorem esfNamed_wrong2 : ¬Law (fun a : V × V => EsfNamed a.1 a.2) (fun a => (do let _ ← rd a.1 "__name__"; return V.list [esfF, esfF, .none, .none, .none, .none, st "encodings.a.b"])) := refutedBy esfNamed_iff (.obj 5, esf4) (slW [("__name__", .ok (st "encodings.a.b"))])
/-- A module name without a dot is no error. -/
theorem esfNamed_wrong3 : ¬Law (fun a : V × V => EsfNamed a.1 a.2) (fun a => (do let _ ← rd a.1 "__name__"; return a.2)) := refutedBy esfNamed_iff (.obj 5, esf4) (slW [("__name__", .ok (st "x"))])
theorem esfStore_wrong1 : ¬Law (fun a : V × V => EsfStore a.1 a.2) (fun a => sk "clear" (esfStore a.1 a.2)) := refutedBy esfStore_iff (st "X", .obj 60) (slW [] [("len", [.ok (.int 500)])])
/-- The cache may have 501 names. -/
theorem esfStore_wrong2 : ¬Law (fun a : V × V => EsfStore a.1 a.2) (fun a => (do let n ← lift (lenZ esfCache); if 501 ≤ n then (do let _ ← me esfCache "clear"; return V.none) else (do let _ ← lift (itemSet esfCache a.1 a.2); return V.none))) := refutedBy esfStore_iff (st "X", .obj 60) (slW [] [("len", [.ok (.int 500)])])
/-- It is emptied after the name is put in. -/
theorem esfStore_wrong3 : ¬Law (fun a : V × V => EsfStore a.1 a.2) (fun a => (do let _ ← lift (itemSet esfCache a.1 a.2); let n ← lift (lenZ esfCache); if 500 ≤ n then me esfCache "clear" else return V.none)) := refutedBy esfStore_iff (st "X", .obj 60) (slW [] [("len", [.ok (.int 500)])])
theorem esfMore_wrong1 : ¬Law (fun a : V × V => EsfMore a.1 a.2) (fun a => return .none) := refutedBy esfMore_iff (.obj 5, st "x") (esfW esf4)
/-- An alias that is there is set again. -/
theorem esfMore_wrong2 : ¬Law (fun a : V × V => EsfMore a.1 a.2) (fun a => passL "AttributeError" (do let l ← me a.1 "getaliases"; let _ ← forL l () fun _ x => (do let _ ← lift (itemSet esfAliases x a.2); return () : L Unit); return V.none)) := refutedBy esfMore_iff (.obj 5, st "x") (esfW esf4)
/-- The aliases are not put into the table. -/
theorem esfMore_wrong3 : ¬Law (fun a : V × V => EsfMore a.1 a.2) (fun a => (do let _ ← me a.1 "getaliases"; return V.none)) := refutedBy esfMore_iff (.obj 5, st "x") (esfW esf4)
/-- A module without getaliases() is an error. -/
theorem esfMore_wrong4 : ¬Law (fun a : V × V => EsfMore a.1 a.2) (fun a => (do let l ← me a.1 "getaliases"; let _ ← forL l () fun _ x => (esfAliasOne a.2 x : L Unit); return V.none)) := refutedBy esfMore_iff (.obj 5, st "x") (esfW esf4 [("getaliases", [oops "AttributeError"])])
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
