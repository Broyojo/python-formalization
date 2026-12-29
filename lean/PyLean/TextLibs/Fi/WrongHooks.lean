import PyLean.TextLibs.Fi.Hooks
import PyLean.TextLibs.Fi.WrongSmall

/-! Lib/fileinput.py: the laws of Fi/Hooks.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi

open PyLean PyLean.CoreLibs.Cli 
open PyLean.TextLibs.Bd (T)

/-- A file whose name ends in x -/
def hW (x : String) (r : List (String × List A) := []) : World := slW [] (r ++ [("os.path.splitext", [.ok (V.list [st "a", st x])]), ("import", [o 5]), ("open", [o 6]), ("BZ2File", [o 7]), ("io.TextIOWrapper", [o 8])])
def rt (m : String := "r") : HookArgs := (st "a.gz", st m, none, none)
def ec : (V × Option V) × V × V := ((st "utf-8", none), st "a", st "r")

def CompressedL (p : HookArgs → M V) : Prop := Obeys CompressedAt p
theorem compressed_wrong {p : HookArgs → M V} (a w) (d : look [] (p a w s0) ≠ look [] (compressed a w s0)) : ¬CompressedL p := not_obeys (f := compressed) (fun _ _ _ _ => compressed_iff) [] a w s0 d
/-- No "locale" -/
theorem compressed_wrong1 : ¬CompressedL (fun a => byExt a.1 a.2.1 (dflt a.2.2.1 .none) (dflt a.2.2.2 .none)) := compressed_wrong rt (hW ".txt") (by decide +kernel)
/-- "locale" for a binary mode too -/
theorem compressed_wrong2 : ¬CompressedL (fun a => compressed (a.1, a.2.1, some (dflt a.2.2.1 (st "locale")), a.2.2.2)) := compressed_wrong (rt "rb") (hW ".txt") (by decide +kernel)
/-- Another default -/
theorem compressed_wrong3 : ¬CompressedL (fun a => compressed (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (st "strict")))) := compressed_wrong rt (hW ".txt") (by decide +kernel)
theorem compressed_wrong4 : ¬CompressedL (fun a => noKw "io.TextIOWrapper" (compressed a)) := compressed_wrong rt (hW ".gz") (by decide +kernel)
/-- A text mode gives the binary stream. -/
theorem compressed_wrong5 : ¬CompressedL (fun a => skip "io.TextIOWrapper" (compressed a)) := compressed_wrong rt (hW ".gz") (by decide +kernel)
/-- A binary mode is wrapped too. -/
theorem compressed_wrong6 : ¬CompressedL (fun a => do call "io.TextIOWrapper" [← compressed a] (kws [("encoding", .none), ("errors", .none)])) := compressed_wrong (rt "rb") (hW ".gz") (by decide +kernel)
/-- bz2 is no special case. -/
theorem compressed_wrong7 : ¬CompressedL (fun a => do let r ← call "open" [a.1, a.2.1] (kws [("encoding", st "locale"), ("errors", .none)]); return r) := compressed_wrong rt (hW ".bz2") (by decide +kernel)
theorem compressed_wrong8 : ¬CompressedL (fun a => passes "ImportError" (compressed a)) := compressed_wrong rt (hW ".gz" [("import", [oops "ImportError"])]) (by decide +kernel)
theorem compressed_wrong9 : ¬CompressedL (fun a => passes "OSError" (compressed a)) := compressed_wrong rt (hW ".txt" [("open", [ose])]) (by decide +kernel)
/-- A mode of bytes is taken for a text. -/
theorem compressed_wrong10 : ¬CompressedL (fun a => compressed (a.1, .str ((bytesIn a.2.1).getD (cs "r")), a.2.2)) := compressed_wrong (st "a", bytesV (cs "rb"), none, none) (hW ".txt") (by decide +kernel)

def EncodedL (p : V × Option V → M V) : Prop := Obeys EncodedAt p
theorem encoded_wrong {p : V × Option V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (encoded a w s0)) : ¬EncodedL p := not_obeys (f := encoded) (fun _ _ _ _ => encoded_iff) [] a w s0 d
/-- Another default -/
theorem encoded_wrong1 : ¬EncodedL (fun a => return openhook a.1 (dflt a.2 (st "strict"))) := encoded_wrong (st "utf-8", none) (hW "") (by decide +kernel)
/-- errors is dropped. -/
theorem encoded_wrong2 : ¬EncodedL (fun a => return openhook a.1 .none) := encoded_wrong (st "utf-8", some (st "x")) (hW "") (by decide +kernel)
theorem encoded_wrong3 : ¬EncodedL (fun a => return openhook (dflt a.2 .none) a.1) := encoded_wrong (st "utf-8", some (st "x")) (hW "") (by decide +kernel)
/-- open() is called at once. -/
theorem encoded_wrong4 : ¬EncodedL (fun a => do let _ ← call "open" []; encoded a) := encoded_wrong (st "utf-8", none) (hW "") (by decide +kernel)

def HookedL (p : (V × Option V) × V × V → M V) : Prop := Obeys HookedAt p
theorem hooked_wrong {p : (V × Option V) × V × V → M V} (a w) (d : look [] (p a w s0) ≠ look [] (hooked a w s0)) : ¬HookedL p := not_obeys (f := hooked) (fun _ _ _ _ => hooked_iff) [] a w s0 d
theorem hooked_wrong1 : ¬HookedL (fun a => noKw "open" (hooked a)) := hooked_wrong ec (hW "") (by decide +kernel)
/-- mode is not used. -/
theorem hooked_wrong2 : ¬HookedL (fun a => call "open" [a.2.1, st "rb"] (kws [("encoding", a.1.1), ("errors", dflt a.1.2 .none)])) := hooked_wrong ec (hW "") (by decide +kernel)
theorem hooked_wrong3 : ¬HookedL (fun a => hooked ((a.1.1, some (dflt a.1.2 (st "strict"))), a.2)) := hooked_wrong ec (hW "") (by decide +kernel)
theorem hooked_wrong4 : ¬HookedL (fun a => passes "OSError" (hooked a)) := hooked_wrong ec (hW "" [("open", [ose])]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Fi
