import PyLean.TextLibs.Mf.Load
import PyLean.TextLibs.Mf.Wrong

/-! Lib/modulefinder.py: wrong functions that the laws of Mf/Load.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def ImportModuleL (p : V × V × V × V → M V) : Prop := Obeys ImportModuleAt p
/-- The module is not known; it is found, with the file 9. -/
def imW (known : A := oops "KeyError" ["LookupError"]) (bad : A := no) (path : A := .ok (st "/p")) (found : A := tuple [.obj 9, st "/m", .obj 8]) (load : A := o 7) : World :=
  slW [("modules", o 5), ("badmodules", o 6), ("__path__", path)] [("[]", [known]), ("in", [bad]), ("find_module", [found]), ("load_module", [load]), ("close", [.ok .none])]
def imA : V × V × V × V := (me1, st "b", st "a.b", .obj 4)
/-- A module that is known is loaded again. -/
theorem importModule_wrong1 : ¬ImportModuleL (fun a => heard "[]" (oops "KeyError" ["LookupError"]) (importModule a)) := wr importModule_iff imA (imW (known := o 3)) (by decide +kernel)
/-- A module that was not found before is looked for again. -/
theorem importModule_wrong2 : ¬ImportModuleL (fun a => heard "in" no (importModule a)) := wr importModule_iff imA (imW (bad := yes)) (by decide +kernel)
/-- It is looked for in a module that is no package. -/
theorem importModule_wrong3 : ¬ImportModuleL (fun a => seenAs "__path__" (.ok (st "/p")) (importModule a)) := wr importModule_iff imA (imW (path := .ok .none)) (by decide +kernel)
/-- The ImportError goes on. -/
theorem importModule_wrong4 : ¬ImportModuleL (fun a => heard "find_module" (tuple []) (importModule a)) := wr importModule_iff imA (imW (found := oops "ImportError")) (by decide +kernel)
/-- The file is left open, always or when load_module() raises. -/
theorem importModule_wrong5 : ¬ImportModuleL (fun a => skip "close" (importModule a)) := wr importModule_iff imA imW (by decide +kernel)
theorem importModule_wrong6 : ¬ImportModuleL (fun a => skip "close" (importModule a)) := wr importModule_iff imA (imW (load := oops "SyntaxError")) (by decide +kernel)
/-- The module does not become an attribute of its package. -/
theorem importModule_wrong7 : ¬ImportModuleL (fun a => noSet "b" (importModule a)) := wr importModule_iff imA imW (by decide +kernel)
/-- The full name is looked for. -/
theorem importModule_wrong8 : ¬ImportModuleL (fun a => giving "find_module" (fun l => a.2.2.1 :: l.drop 1) (importModule a)) := wr importModule_iff imA imW (by decide +kernel)

def LoadPackageL (p : V × V × V → M V) : Prop := Obeys LoadPackageAt p
def lpW (new : A := .ok .none) (space : A := no) (load : A := o 7) : World :=
  slW [("__path__", lst [st "/p"])] [("get", [new, lst [st "/q"]]), ("add_module", [o 5]), ("isinstance", [space]), ("find_module", [tuple [.obj 9, st "/p/__init__.py", .obj 8]]), ("load_module", [load]), ("close", [.ok .none])]
def lpA : V × V × V := (me1, st "p", st "/p")
/-- ReplacePackage() has no effect. -/
theorem loadPackage_wrong1 : ¬LoadPackageL (fun a => do tell a.1 "msgin" 2 "load_package" [a.2.1, a.2.2]; let _ ← meth (cls "replacePackageMap") "get" [a.2.1]; giving "add_module" (fun _ => [a.2.1]) (skip "msgin" (loadPackage a))) := wr loadPackage_iff lpA (lpW (new := .ok (st "q"))) (by decide +kernel)
/-- AddPackagePath() has no effect. -/
theorem loadPackage_wrong2 : ¬LoadPackageL (fun a => faked (fun c => decide (c.args.length = 3) && decide (c.args[1]? = some (st "p"))) (lst []) (loadPackage a)) := wr loadPackage_iff lpA lpW (by decide +kernel)
/-- A namespace package is taken for an ordinary one. -/
theorem loadPackage_wrong3 : ¬LoadPackageL (fun a => heard "isinstance" no (loadPackage a)) := wr loadPackage_iff lpA (lpW (space := yes)) (by decide +kernel)
/-- The file is left open when load_module() raises. -/
theorem loadPackage_wrong4 : ¬LoadPackageL (fun a => skip "close" (loadPackage a)) := wr loadPackage_iff lpA (lpW (load := oops "SyntaxError")) (by decide +kernel)
/-- __path__ is the text, not a list of it. -/
theorem loadPackage_wrong5 : ¬LoadPackageL (fun a => do
    tell a.1 "msgin" 2 "load_package" [a.2.1, a.2.2]; let _ ← meth (cls "replacePackageMap") "get" [a.2.1]; let m ← meth a.1 "add_module" [a.2.1]; let _ ← isA "isinstance" [a.2.2, spaceV]; let _ ← setV m "__file__" a.2.2; let _ ← setV m "__path__" a.2.2; return m) :=
  wr loadPackage_iff lpA lpW (by decide +kernel)
/-- The answer is None. -/
theorem loadPackage_wrong6 : ¬LoadPackageL (fun a => give0 (loadPackage a)) := wr loadPackage_iff lpA lpW (by decide +kernel)

def EnsureFromlistL (p : V × V × V × Option V → M V) : Prop := Obeys EnsureFromlistAt p
def efW (attr : A := oops "AttributeError") (sub : A := o 7) (all : A := lst [st "b"]) : World := slW [("__name__", txt "a"), ("b", attr)] [("import_module", [sub]), ("find_all_submodules", [all]), ("ensure_fromlist", [.ok .none])]
/-- A name that the module has is imported. -/
theorem ensureFromlist_wrong1 : ¬EnsureFromlistL (fun a => seenAs "b" (oops "AttributeError") (ensureFromlist a)) := wr ensureFromlist_iff (me1, .obj 4, listV [st "b"], none) (efW (attr := o 3)) (by decide +kernel)
/-- A submodule that is not found is passed over. -/
theorem ensureFromlist_wrong2 : ¬EnsureFromlistL (fun a => passes "ImportError" (ensureFromlist a)) := wr ensureFromlist_iff (me1, .obj 4, listV [st "b"], none) (efW (sub := .ok .none)) (by decide +kernel)
/-- recursive is dropped, at the entry and in the inner call. -/
theorem ensureFromlist_wrong3 : ¬EnsureFromlistL (fun a => ensureFromlist (a.1, a.2.1, a.2.2.1, none)) := wr ensureFromlist_iff (me1, .obj 4, listV [st "*"], some (.int 1)) efW (by decide +kernel)
theorem ensureFromlist_wrong4 : ¬EnsureFromlistL (fun a => giving "ensure_fromlist" (·.take 2) (ensureFromlist a)) := wr ensureFromlist_iff (me1, .obj 4, listV [st "*"], none) efW (by decide +kernel)
/-- The short name is imported. -/
theorem ensureFromlist_wrong5 : ¬EnsureFromlistL (fun a => giving "import_module" (fun l => l.take 1 ++ (l.take 1 ++ l.drop 2)) (ensureFromlist a)) := wr ensureFromlist_iff (me1, .obj 4, listV [st "b"], none) efW (by decide +kernel)
/-- Only the first name of the list is looked at. -/
theorem ensureFromlist_wrong6 : ¬EnsureFromlistL (fun a => do ensureFromlist (a.1, a.2.1, listV ((← iterM a.2.2.1).take 1), a.2.2.2)) := wr ensureFromlist_iff (me1, .obj 4, listV [st "b", st "c"], none) efW (by decide +kernel)
/-- None has no attribute: __doc__ is imported; or an int has only what every object has. -/
theorem ensureFromlist_wrong7 : ¬EnsureFromlistL (fun a => if a.2.1 = .none then raise (noAttrOf .none "__name__") else ensureFromlist a) := wr ensureFromlist_iff (me1, .none, listV [st "__doc__"], none) efW (by decide +kernel)
theorem ensureFromlist_wrong8 : ¬EnsureFromlistL (fun a => if a.2.1 = .int 5 then raise (noAttrOf (.int 5) "__name__") else ensureFromlist a) := wr ensureFromlist_iff (me1, .int 5, listV [st "real"], none) efW (by decide +kernel)
/-- None has each name that is asked for. -/
theorem ensureFromlist_wrong9 : ¬EnsureFromlistL (fun a => if a.2.1 = .none then return .none else ensureFromlist a) := wr ensureFromlist_iff (me1, .none, listV [st "b"], none) efW (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
