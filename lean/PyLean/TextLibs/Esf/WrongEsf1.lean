import PyLean.TextLibs.Esf.WrongEsf

/-! Lib/encodings/__init__.py: wrong functions that the laws of Esf/Model.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- The cache is asked with None for what is not in it. -/
theorem esfSearch_wrong1 : ¬Law (EsfSearch) (fun a => (do let c ← me esfCache "get" [a, .none]; if c = .none then esfSearch a else return c)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- The cache is never emptied. -/
theorem esfSearch_wrong2 : ¬Law (EsfSearch) (fun a => sk "clear" (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4 [("len", [.ok (.int 500)])])
/-- None is put into the cache for a codec that was found. -/
theorem esfSearch_wrong3 : ¬Law (EsfSearch) (fun a => argF "[]=" (fun l => match l with | [d, k, v] => if d = esfCache then [d, k, .none] else [d, k, v] | l => l) (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- The aliases are for the name that was given, not for that of the module. -/
theorem esfSearch_wrong4 : ¬Law (EsfSearch) (fun a => argF "[]=" (fun l => match l with | [d, k, v] => if d = esfAliases then [d, k, st "X"] else [d, k, v] | l => l) (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- The level of the import is left out. -/
theorem esfSearch_wrong5 : ¬Law (EsfSearch) (fun a => argK "__import__" (fun _ => [(cs "fromlist", listV [st "*"])]) (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- fromlist is a tuple. -/
theorem esfSearch_wrong6 : ¬Law (EsfSearch) (fun a => argK "__import__" (fun _ => [(cs "fromlist", V.list [st "*"]), (cs "level", .int 0)]) (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- A module outside the package encodings is imported. -/
theorem esfSearch_wrong7 : ¬Law (EsfSearch) (fun a => argF "__import__" (fun _ => [st "x"]) (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- An ImportError of getregentry() is swallowed. -/
theorem esfSearch_wrong8 : ¬Law (EsfSearch) (fun a => passL "ImportError" (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4 [("getregentry", [oops "ImportError"])])
/-- An AttributeError of getregentry() is swallowed. -/
theorem esfSearch_wrong9 : ¬Law (EsfSearch) (fun a => passL "AttributeError" (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4 [("getregentry", [oops "AttributeError"])])
theorem esfSearch_wrong10 : ¬Law (EsfSearch) (fun a => sk "getaliases" (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- An alias that is there gets another codec. -/
theorem esfSearch_wrong11 : ¬Law (EsfSearch) (fun a => hear "in" no (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- The name is not handed on. -/
theorem esfSearch_wrong12 : ¬Law (EsfSearch) (fun a => argF "codecs.CodecInfo" (fun l => l.take 6) (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- None is given for a codec that was found. -/
theorem esfSearch_wrong13 : ¬Law (EsfSearch) (fun a => andV .none (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- An unknown encoding is a LookupError. -/
theorem esfSearch_wrong14 : ¬Law (EsfSearch) (fun a => (do let _ ← esfSearch a; fail (builtinX "LookupError" [] []))) := refutedBy esfSearch_iff (st "X") esfMiss
/-- The name is not normalised. -/
theorem esfSearch_wrong15 : ¬Law (EsfSearch) (fun a => sk "normalize_encoding" (esfSearch a)) := refutedBy esfSearch_iff (st "X") (esfW esf4)
/-- The name with its dots is the only one that is asked. -/
theorem esfAlias_wrong1 : ¬Law (EsfAlias) (fun a => me esfAliases "get" [a]) := refutedBy esfAlias_iff (st "a.b") (slW [] [("get", [.ok .none, .ok (st "c")])])
theorem esfAlias_wrong2 : ¬Law (EsfAlias) (fun a => (do let b ← me esfAliases "get" [st "a_b"]; return b)) := refutedBy esfAlias_iff (st "a.b") (slW [] [("get", [.ok .none, .ok (st "c")])])
/-- The alias is not tried. -/
theorem esfFind_wrong1 : ¬Law (EsfFind) (fun a => (do let n ← fn "normalize_encoding" [a]; let _ ← esfAlias n; esfTurn n)) := refutedBy esfFind_iff (st "X") (esfW esf4 [("get", [.ok (st "y")]), ("__import__", [oops "ImportError", o 5])])
/-- The name itself is not tried after the alias. -/
theorem esfFind_wrong2 : ¬Law (EsfFind) (fun a => (do let n ← fn "normalize_encoding" [a]; let b ← esfAlias n; esfTurn b)) := refutedBy esfFind_iff (st "X") (esfW esf4 [("get", [.ok (st "y")]), ("__import__", [oops "ImportError", o 5])])
theorem esfFind_wrong3 : ¬Law (EsfFind) (fun a => (do let n ← fn "normalize_encoding" [a]; let b ← esfAlias n; let r ← esfTurn n; let _ ← esfTurn b; return r)) := refutedBy esfFind_iff (st "X") (esfW esf4 [("get", [.ok (st "y")]), ("__import__", [oops "ImportError", o 5])])
/-- A name with a dot is imported too. -/
theorem esfTurn_wrong1 : ¬Law (EsfTurn) (fun a => (do let x ← fn "__import__" [.str (cs "encodings." ++ cs "a.b")] [(cs "fromlist", listV [st "*"]), (cs "level", .int 0)]; return some (x, a))) := refutedBy esfTurn_iff (st "a.b") (esfW esf4)
/-- An empty name is imported too. -/
theorem esfTurn_wrong2 : ¬Law (EsfTurn) (fun a => (do let x ← fn "__import__" [.str (cs "encodings.")] [(cs "fromlist", listV [st "*"]), (cs "level", .int 0)]; return some (x, a))) := refutedBy esfTurn_iff (st "") (esfW esf4)
theorem esfTurn_wrong3 : ¬Law (EsfTurn) (fun a => return none) := refutedBy esfTurn_iff (st "a") (esfW esf4)
/-- The length of the entry is not looked at. -/
theorem esfMade_wrong1 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => (do let b ← esfBad a.2; if b = true then esfRefuse "incompatible codecs in module \"" ")" a.1 else do let e ← esfNamed a.1 a.2; let l ← esfSpread e; fn "codecs.CodecInfo" l)) := refutedBy esfMade_iff (.obj 5, V.list [esfF, esfF, .none]) (esfW esf4)
/-- The text of the other exception -/
theorem esfMade_wrong2 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => esfRefuse "incompatible codecs in module \"" ")" a.1) := refutedBy esfMade_iff (.obj 5, V.list [esfF, esfF, .none]) (esfW esf4)
/-- The file is not named. -/
theorem esfMade_wrong3 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => (do let n ← rd a.1 "__name__"; let _ ← rd a.1 "__file__"; let n ← lift (strA n); fail (builtinX "CodecRegistryError" ["LookupError", "SystemError"] (cs "module \"" ++ (n ++ cs "\" failed to register"))))) := refutedBy esfMade_iff (.obj 5, V.list [esfF, esfF, .none]) (esfW esf4)
/-- The module is not read. -/
theorem esfMade_wrong4 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => (do let _ ← fn "isinstance" [a.2, cls "codecs.CodecInfo"]; fail (builtinX "CodecRegistryError" ["LookupError", "SystemError"] (cs "module \"encodings.x\" (F) failed to register")))) := refutedBy esfMade_iff (.obj 5, V.list [esfF, esfF, .none]) (esfW esf4)
/-- Each entry is taken as it is. -/
theorem esfMade_wrong5 : ¬Law (fun a : V × V => EsfMade a.1 a.2) (fun a => hear "isinstance" yes (esfMade a.1 a.2)) := refutedBy esfMade_iff (.obj 5, esf4) (esfW esf4)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
