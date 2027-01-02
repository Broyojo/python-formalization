import PyLean.TextLibs.Chs.Coders
import PyLean.TextLibs.Zco.WrongZco2

/-! Wrong functions that the laws of Chs/Coders.lean refuse. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

/-- self has errors = e and a mapping. -/
def kcW (e : String := "strict") : World := slW [("errors", .ok (st e)), ("mapping", o 33), ("encode", .ok (mth "e")), ("decode", .ok (mth "d")), ("write", .ok (mth "write"))]
  [("codecs.charmap_encode", [.ok (V.list [bz "ab", .int 2])]), ("Codec.encode", [.ok (V.list [bz "ab", .int 2])]), ("binascii.b2a_hex", [.ok (bz "6162")]), ("BytesIO", [o 40, o 41]), ("quopri.encode", [.ok .none]), ("quopri.decode", [.ok .none]),
   ("getvalue", [.ok (bz "q")]), ("Codec", [o 50, o 51]), ("codecs.CodecInfo", [o 60]), ("read", [.ok (st "ab")]), ("codecs.encode", [.ok (st "no")]), ("write", [.ok (.int 2)]), ("codecs.IncrementalEncoder.__init__", [.ok .none])]
def kcI : ChcInit := { self := me1, errors := some (st "ignore"), mapping := some (st "m") }
abbrev kcE := "codecs.IncrementalEncoder"
/-- The mapping is not kept. -/
theorem chcInit_wrong1 : ¬Law (ChcInitAt kcE) (fun a => chcInit kcE { a with mapping := none }) := refutedBy chcInit_iff kcI kcW
theorem chcInit_wrong2 : ¬Law (ChcInitAt kcE) (fun a => chcInit kcE { a with errors := none }) := refutedBy chcInit_iff kcI kcW
/-- The mapping is set first. -/
theorem chcInit_wrong3 : ¬Law (ChcInitAt kcE) (fun a => do let _ ← sets a.self "mapping" (dflt a.mapping .none); let _ ← fn (kcE ++ ".__init__") [a.self, dflt a.errors (st "strict")] []; return V.none) := refutedBy chcInit_iff kcI kcW
theorem chcInit_wrong4 : ¬Law (ChcInitAt kcE) (fun a => andV a.self (chcInit kcE a)) := refutedBy chcInit_iff kcI kcW
theorem chcStep_wrong1 : ¬Law (ChcStep "codecs.charmap_encode") (fun a => do let e ← rd a.1 "errors"; let m ← rd a.1 "mapping"; let r ← fn "codecs.charmap_encode" [a.2.1, m, e] []; lift (itemAt r 0)) := refutedBy chcStep_iff (me1, st "ab", none) kcW
/-- The pair is the answer. -/
theorem chcStep_wrong2 : ¬Law (ChcStep "codecs.charmap_encode") (fun a => do let e ← rd a.1 "errors"; let m ← rd a.1 "mapping"; fn "codecs.charmap_encode" [a.2.1, e, m] []) := refutedBy chcStep_iff (me1, st "ab", none) kcW
theorem chcStep_wrong3 : ¬Law (ChcStep "codecs.charmap_encode") (fun a => do let m ← rd a.1 "mapping"; let r ← fn "codecs.charmap_encode" [a.2.1, st "strict", m] []; lift (itemAt r 0)) := refutedBy chcStep_iff (me1, st "ab", none) (kcW "ignore")
theorem chcStep_wrong4 : ¬Law (ChcStep "codecs.charmap_encode") (fun a => do let e ← rd a.1 "errors"; let m ← rd a.1 "mapping"; let r ← fn "codecs.charmap_encode" [a.2.1, e, m] []; lift (itemAt r 1)) := refutedBy chcStep_iff (me1, st "ab", none) kcW
/-- Nothing is done until final is true. -/
theorem chcStep_wrong5 : ¬Law (ChcStep "codecs.charmap_encode") (fun a => if a.2.2 = none then return bz "" else chcStep "codecs.charmap_encode" a) := refutedBy chcStep_iff (me1, st "ab", none) kcW
theorem chcStream_wrong1 : ¬Law (ChcStream "Codec.encode") (fun a => chcStream "Codec.encode" (a.1, a.2.1, none)) := refutedBy chcStream_iff (me1, st "ab", some (st "ignore")) kcW
theorem chcStream_wrong2 : ¬Law (ChcStream "Codec.encode") (fun a => do let r ← chcStream "Codec.encode" a; lift (itemAt r 0)) := refutedBy chcStream_iff (me1, st "ab", none) kcW
/-- The errors of self are taken. -/
theorem chcStream_wrong3 : ¬Law (ChcStream "Codec.encode") (fun a => do let e ← rd a.1 "errors"; chcStream "Codec.encode" (a.1, a.2.1, some e)) := refutedBy chcStream_iff (me1, st "ab", none) (kcW "ignore")
/-- There is no assert. -/
theorem chcWhole_wrong1 : ¬Law (ChcWhole "binascii.b2a_hex") (fun a => do let _ ← rd a.1 "errors"; fn "binascii.b2a_hex" [a.2.1] []) := refutedBy chcWhole_iff (me1, bz "ab", none) (kcW "ignore")
theorem chcWhole_wrong2 : ¬Law (ChcWhole "binascii.b2a_hex") (fun a => do let e ← rd a.1 "errors"; zcoCode "binascii.b2a_hex" (a.2.1, some e)) := refutedBy chcWhole_iff (me1, bz "ab", none) kcW
/-- The assert comes behind the work. -/
theorem chcWhole_wrong3 : ¬Law (ChcWhole "binascii.b2a_hex") (fun a => do let e ← rd a.1 "errors"; let r ← fn "binascii.b2a_hex" [a.2.1] []; let _ ← zcoStrict e; return r) := refutedBy chcWhole_iff (me1, bz "ab", none) (kcW "ignore")
/-- final is looked at, and given on. -/
theorem chcWhole_wrong4 : ¬Law (ChcWhole "binascii.b2a_hex") (fun a => do let e ← rd a.1 "errors"; let _ ← zcoStrict e; fn "binascii.b2a_hex" [a.2.1, dflt a.2.2 (.bool false)] []) := refutedBy chcWhole_iff (me1, bz "ab", some (.bool true)) kcW
/-- Without quotetabs=True -/
theorem chqCode_wrong1 : ¬Law (ChqCode true) (fun a => do let _ ← zcoStrict (dflt a.2 (st "strict")); let f ← fn "BytesIO" [a.1] []; let g ← fn "BytesIO" [] []; let _ ← fn "quopri.encode" [f, g] []; let r ← me g "getvalue" [] []; let n ← lift (lenZ a.1); return V.list [r, .int n]) := refutedBy chqCode_iff (bz "ab", none) kcW
/-- The number is that of the answer. -/
theorem chqCode_wrong2 : ¬Law (ChqCode true) (fun a => do let r ← chqCode true a; let x ← lift (itemAt r 0); let n ← lift (lenZ x); return V.list [x, .int n]) := refutedBy chqCode_iff (bz "ab", none) kcW
theorem chqCode_wrong3 : ¬Law (ChqCode true) (fun a => chqCode true (a.1, none)) := refutedBy chqCode_iff (bz "ab", some (st "ignore")) kcW
theorem chqCode_wrong4 : ¬Law (ChqCode true) (chqCode false) := refutedBy chqCode_iff (bz "ab", none) kcW
theorem chqMethod_wrong1 : ¬Law (ChqMethod true) (fun a => chqMethod true (a.1, a.2.1, none)) := refutedBy chqMethod_iff (me1, bz "ab", some (st "ignore")) kcW
theorem chqMethod_wrong2 : ¬Law (ChqMethod true) (chqMethod false) := refutedBy chqMethod_iff (me1, bz "ab", none) kcW
theorem chqMethod_wrong3 : ¬Law (ChqMethod true) (fun a => do let r ← chqMethod true a; lift (itemAt r 0)) := refutedBy chqMethod_iff (me1, bz "ab", none) kcW
theorem chqWhole_wrong1 : ¬Law (ChqWhole true) (fun a => do let e ← rd a.1 "errors"; chqCode true (a.2.1, some e)) := refutedBy chqWhole_iff (me1, bz "ab", none) kcW
theorem chqWhole_wrong2 : ¬Law (ChqWhole true) (fun a => do let r ← chqCode true (a.2.1, none); lift (itemAt r 0)) := refutedBy chqWhole_iff (me1, bz "ab", none) (kcW "ignore")
theorem chqWhole_wrong3 : ¬Law (ChqWhole true) (chqWhole false) := refutedBy chqWhole_iff (me1, bz "ab", none) kcW
/-- Nothing is done until final is true. -/
theorem chqWhole_wrong4 : ¬Law (ChqWhole true) (fun a => if a.2.2 = none then return bz "" else chqWhole true a) := refutedBy chqWhole_iff (me1, bz "ab", none) kcW
/-- Nothing is done. -/
theorem rotCode_wrong1 : ¬RotCode (fun s i e => match i with | .text t => .ok (t, t.length) | i => rotCode s i e) := fun l => absurd ((l Unit Unit () none).1 [97]) (by decide +kernel)
/-- Behind Z comes no A. -/
theorem rotCode_wrong2 : ¬RotCode (fun s i e => match i with | .text t => .ok (t.map fun c => if 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 then c + 13 else c, t.length) | i => rotCode s i e) := fun l => absurd ((l Unit Unit () none).1 [90]) (by decide +kernel)
/-- Another input goes through as an empty one. -/
theorem rotCode_wrong3 : ¬RotCode (fun s i e => match i with | .other _ => .ok ([], 0) | i => rotCode s i e) := fun l => absurd ((l Unit Unit () none).2 "bytes") (by decide +kernel)
/-- With errors given the text stays. -/
theorem rotCode_wrong4 : ¬RotCode (fun s i e => match i, e with | .text t, some _ => .ok (t, t.length) | i, e => rotCode s i e) := fun l => absurd ((l Unit Unit () (some ())).1 [97]) (by decide +kernel)
theorem rotStep_wrong1 : ¬RotStep (fun s i e => match i with | .text t => .ok t | i => rotStep s i e) := fun l => absurd ((l Unit Unit () none).1 [97]) (by decide +kernel)
/-- Only the small letters -/
theorem rotStep_wrong2 : ¬RotStep (fun s i e => match i with | .text t => .ok (t.map fun c => if c < 97 then c else rotated c) | i => rotStep s i e) := fun l => absurd ((l Unit Unit () none).1 [65]) (by decide +kernel)
/-- The name of the class is not cut. -/
theorem rotStep_wrong3 : ¬RotStep (fun s i e => match i with | .other c => .error (.typeError ("descriptor 'translate' for 'str' objects doesn't apply to a '" ++ c ++ "' object")) | i => rotStep s i e) := fun l => absurd ((l Unit Unit () none).2 (String.ofList (List.replicate 101 'a'))) (by decide +kernel)
theorem rotEntry_wrong1 : ¬Law RotEntry (fun a => argK "codecs.CodecInfo" (·.take 7) (rotEntry a)) := refutedBy rotEntry_iff () kcW
theorem rotEntry_wrong2 : ¬Law RotEntry (fun a => hear "Codec" (o 50) (rotEntry a)) := refutedBy rotEntry_iff () kcW
theorem rotEntry_wrong3 : ¬Law RotEntry (fun a => andV .none (rotEntry a)) := refutedBy rotEntry_iff () kcW
/-- write is looked up behind the work. -/
theorem rotFile_wrong1 : ¬Law RotFile (fun a => do let t ← me a.1 "read" [] []; let r ← fn "codecs.encode" [t, st "rot-13"] []; let _ ← me a.2 "write" [r] []; return V.none) := refutedBy rotFile_iff (me1, .obj 7) kcW
/-- What was read is written. -/
theorem rotFile_wrong2 : ¬Law RotFile (fun a => do let f ← rd a.2 "write"; let t ← me a.1 "read" [] []; let _ ← fn "codecs.encode" [t, st "rot-13"] []; let _ ← app f [t] []; return V.none) := refutedBy rotFile_iff (me1, .obj 7) kcW
theorem rotFile_wrong3 : ¬Law RotFile (fun a => do let f ← rd a.2 "write"; let t ← me a.1 "read" [] []; let r ← fn "codecs.encode" [t, st "rot-13"] []; app f [r] []) := refutedBy rotFile_iff (me1, .obj 7) kcW
theorem undefBody_wrong1 : ¬Law UndefBody (fun _ => return V.none) := refutedBy undefBody_iff (me1, st "", none) kcW
theorem undefBody_wrong2 : ¬Law UndefBody (fun _ => fail (builtinX "UnicodeError" ["ValueError"] (cs "undefined"))) := refutedBy undefBody_iff (me1, st "", none) kcW
/-- An empty input gives an empty answer. -/
theorem undefBody_wrong3 : ¬Law UndefBody (fun a => if a.2.1 = st "" then return st "" else undefBody a) := refutedBy undefBody_iff (me1, st "", none) kcW

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
