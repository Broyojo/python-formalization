import PyLean.TextLibs.Mf.Scan
import PyLean.TextLibs.Mf.WrongCode

/-! Lib/modulefinder.py: wrong functions that the laws of Mf/Scan.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ScanOpcodesL (p : V → M V) : Prop := Obeys ScanOpcodesAt p
def soW (names : A := lst [st "x"]) (level : Int := 0) : World := slW [] [("dis._find_store_names", [names]), ("dis._find_imports", [lst [V.list [st "m", .int level, V.list [st "f"]]]])]
/-- The imports come first. -/
theorem scanOpcodes_wrong1 : ¬ScanOpcodesL (fun a => onAnswer (fun v => match v.members with | some l => V.list l.reverse | none => v) (scanOpcodes a)) := wr scanOpcodes_iff (.obj 3) soW (by decide +kernel)
/-- An absolute import is a relative one of level 0. -/
theorem scanOpcodes_wrong2 : ¬ScanOpcodesL (fun a => onAnswer (fun _ => V.list [storeOf (st "x"), V.list [st "relative_import", V.list [.int 0, V.list [st "f"], st "m"]]]) (scanOpcodes a)) := wr scanOpcodes_iff (.obj 3) soW (by decide +kernel)
/-- The level of a relative import is dropped. -/
theorem scanOpcodes_wrong3 : ¬ScanOpcodesL (fun a => heard "dis._find_imports" (lst [V.list [st "m", .int 0, V.list [st "f"]]]) (scanOpcodes a)) := wr scanOpcodes_iff (.obj 3) (soW (level := 2)) (by decide +kernel)
/-- A StopIteration ends the scan. -/
theorem scanOpcodes_wrong4 : ¬ScanOpcodesL (fun a => passes "RuntimeError" (scanOpcodes a)) := wr scanOpcodes_iff (.obj 3) (soW (oops "StopIteration")) (by decide +kernel)

def ScanCodeL (p : V × V × V → M V) : Prop := Obeys ScanCodeAt p
def scA : V × V × V := (me1, .obj 3, .obj 4)
/-- The pairs of the scanner; get() of the modules in turn; __path__ and __code__; the constants -/
def scW (l : List V) (get : List A := [.ok .none]) (path code : A := .ok .none) (consts : A := lst []) : World :=
  slW [("__name__", txt "p"), ("__path__", path), ("__code__", code), ("globalnames", o 5), ("starimports", o 6), ("modules", o 7), ("co_consts", consts)] [("scan_opcodes", [lst l]), ("get", get), ("type", [o 8]), ("isinstance", [yes]), ("determine_parent", [o 9])]
def absV (f : V) : V := V.list [st "absolute_import", V.list [f, st "m"]]
def relV (n : String) : V := V.list [st "relative_import", V.list [.int 1, V.list [st "f"], st n]]
/-- The names that are assigned to are not kept. -/
theorem scanCode_wrong1 : ¬ScanCodeL (fun a => skip "[]=" (scanCode a)) := wr scanCode_iff scA (scW [storeOf (st "x")]) (by decide +kernel)
/-- '*' stays in the list. -/
theorem scanCode_wrong2 : ¬ScanCodeL (fun a => altered (fun c => if c.args.length = 4 ∧ c.args[1]? = some (st "m") then { c with args := c.args.take 3 ++ [V.list [st "*"]] } else c) (scanCode a)) := wr scanCode_iff scA (scW [absV (V.list [st "*"])]) (by decide +kernel)
/-- `import *` leaves no trace when the module is unknown. -/
theorem scanCode_wrong3 : ¬ScanCodeL (fun a => skip "[]=" (scanCode a)) := wr scanCode_iff scA (scW [absV (V.list [st "*"])]) (by decide +kernel)
/-- The submodule is not looked for first. -/
theorem scanCode_wrong4 : ¬ScanCodeL (fun a => seenAs "__path__" (.ok .none) (scanCode a)) := wr scanCode_iff scA (scW [absV (V.list [st "*"])] [o 10] (o 11)) (by decide +kernel)
/-- The names of a module without code are taken as complete. -/
theorem scanCode_wrong5 : ¬ScanCodeL (fun a => seenAs "__code__" (o 12) (scanCode a)) := wr scanCode_iff scA (scW [absV (V.list [st "*"])] [o 10]) (by decide +kernel)
/-- The level of a relative import is dropped. -/
theorem scanCode_wrong6 : ¬ScanCodeL (fun a => noKw "_safe_import_hook" (scanCode a)) := wr scanCode_iff scA (scW [relV "m"]) (by decide +kernel)
/-- `from . import f` looks for a module without a name. -/
theorem scanCode_wrong7 : ¬ScanCodeL (fun a => do let _ ← meth a.1 "scan_opcodes" [a.2.1]; safely a.1 (st "") a.2.2 (V.list [st "f"]) (.int 1); let _ ← readP a.2.1 "co_consts"; return .none) := wr scanCode_iff scA (scW [relV ""]) (by decide +kernel)
/-- The code of the functions in it is not scanned. -/
theorem scanCode_wrong8 : ¬ScanCodeL (fun a => seenAs "co_consts" (lst []) (scanCode a)) := wr scanCode_iff scA (scW [] (consts := lst [.obj 13])) (by decide +kernel)
/-- Another word of the scanner is passed over. -/
theorem scanCode_wrong9 : ¬ScanCodeL (fun a => passes "RuntimeError" (scanCode a)) := wr scanCode_iff scA (scW [V.list [st "x", .none]]) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
