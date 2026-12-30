import PyLean.TextLibs.Mf.Code
import PyLean.TextLibs.Mf.WrongHook

/-! Lib/modulefinder.py: wrong functions that the laws of Mf/Code.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def FindModule_L (p : V × Option V → M V) : Prop := Obeys FindModule_At p
/-- The spec 5 with its loader 6 and the answers of isinstance() in turn -/
def fmW (inst : List A := [no, yes]) (pkg : A := no) (loader : A := o 6) (spec : A := o 5) : World :=
  slW [("loader", loader), ("origin", txt "/m.py"), ("submodule_search_locations", o 7)] [("importlib.machinery.PathFinder.find_spec", [spec]), ("isinstance", inst), ("is_package", [pkg]), ("os.path.dirname", [txt "/"]), ("io.open_code", [o 9]), ("os.path.splitext", [tuple [st "/m", st ".py"]])]
/-- The caches are kept. -/
theorem findModule__wrong1 : ¬FindModule_L (fun a => skip "importlib.machinery.PathFinder.invalidate_caches" (findModule_ a)) := wr findModule__iff (st "m", none) fmW (by decide +kernel)
/-- path is dropped. -/
theorem findModule__wrong2 : ¬FindModule_L (fun a => findModule_ (a.1, none)) := wr findModule__iff (st "m", some (.obj 3)) fmW (by decide +kernel)
/-- A module that is not found is None. -/
theorem findModule__wrong3 : ¬FindModule_L (fun a => passes "ImportError" (findModule_ a)) := wr findModule__iff (st "m", none) (fmW (spec := .ok .none)) (by decide +kernel)
/-- A built-in module is taken for a frozen one. -/
theorem findModule__wrong4 : ¬FindModule_L (fun a => seenAs "loader" (.ok (mach "FrozenImporter")) (findModule_ a)) := wr findModule__iff (st "m", none) (fmW (loader := .ok (mach "BuiltinImporter"))) (by decide +kernel)
/-- An ordinary package gives its file, not its directory. -/
theorem findModule__wrong5 : ¬FindModule_L (fun a => heard "os.path.dirname" (txt "/m.py") (findModule_ a)) := wr findModule__iff (st "m", none) (fmW (pkg := yes)) (by decide +kernel)
/-- An extension is taken for a source; an unknown loader, too. -/
theorem findModule__wrong6 : ¬FindModule_L (fun a => onAnswer (fun v => if v = V.list [.obj 9, st "/m.py", V.list [st ".py", st "rb", .int 3]] then V.list [.obj 9, st "/m.py", V.list [st ".py", st "rb", .int 1]] else v) (findModule_ a)) := wr findModule__iff (st "m", none) (fmW [no, no, yes]) (by decide +kernel)
theorem findModule__wrong7 : ¬FindModule_L (fun a => faked (fun c => decide (c.fn = cs "isinstance") && decide (c.args.drop 1 = [mach "SourcelessFileLoader"])) yes (findModule_ a)) := wr findModule__iff (st "m", none) (fmW [no, no, no, no]) (by decide +kernel)

def LoadModuleL (p : V × LoadArgs → M V) : Prop := Obeys LoadModuleAt p
def lmW (replace : A := no) (classify : A := .ok .none) (co : A := o 8) : World :=
  slW [("replace_paths", replace)] [("read", [.ok (bytesV (cs "abc"))]), ("compile", [co]), ("importlib._bootstrap_external._classify_pyc", [classify]), ("memoryview", [o 10]), ("[16:]", [o 11]), ("marshal.loads", [co]), ("replace_paths_in_code", [o 12]), ("add_module", [o 7]), ("load_package", [o 13])]
def lmA (k : Int) : V × LoadArgs := (me1, ⟨st "m", .obj 9, st "/m.py", V.list [st ".py", st "rb", .int k]⟩)
/-- module= is not given to compile(). -/
theorem loadModule_wrong1 : ¬LoadModuleL (fun a => noKw "compile" (loadModule a)) := wr loadModule_iff (lmA 1) lmW (by decide +kernel)
/-- The code is not scanned. -/
theorem loadModule_wrong2 : ¬LoadModuleL (fun a => skip "scan_code" (loadModule a)) := wr loadModule_iff (lmA 1) lmW (by decide +kernel)
/-- The paths are not replaced. -/
theorem loadModule_wrong3 : ¬LoadModuleL (fun a => seenAs "replace_paths" no (loadModule a)) := wr loadModule_iff (lmA 1) (lmW yes) (by decide +kernel)
/-- A bad header of compiled code is passed over. -/
theorem loadModule_wrong4 : ¬LoadModuleL (fun a => heard "importlib._bootstrap_external._classify_pyc" (.ok .none) (loadModule a)) := wr loadModule_iff (lmA 2) (lmW (classify := oops "ImportError")) (by decide +kernel)
/-- The header is given to marshal.loads(), too. -/
theorem loadModule_wrong5 : ¬LoadModuleL (fun a => heard "[16:]" (o 10) (loadModule a)) := wr loadModule_iff (lmA 2) lmW (by decide +kernel)
/-- An extension is read as a source. -/
theorem loadModule_wrong6 : ¬LoadModuleL (fun a => loadModule (a.1, { a.2 with info := V.list [st ".py", st "rb", .int 1] })) := wr loadModule_iff (lmA 3) lmW (by decide +kernel)
/-- A package is loaded as a module. -/
theorem loadModule_wrong7 : ¬LoadModuleL (fun a => loadModule (a.1, { a.2 with info := V.list [st ".py", st "rb", .int 0] })) := wr loadModule_iff (lmA 5) lmW (by decide +kernel)
/-- __file__ is not set. -/
theorem loadModule_wrong8 : ¬LoadModuleL (fun a => noSet "__file__" (loadModule a)) := wr loadModule_iff (lmA 3) lmW (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
