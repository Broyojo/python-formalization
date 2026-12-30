import PyLean.TextLibs.Mf.Find
import PyLean.TextLibs.Wh.WrongStart2

/-! Lib/modulefinder.py: the laws of Mf/Base.lean and Mf/Find.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### AddPackagePath, ReplacePackage, Module -/
def AddPackagePathL (p : V × V → M V) : Prop := Obeys AddPackagePathAt p
/-- The path takes the place of the paths that are there. -/
theorem addPackagePath_wrong1 : ¬AddPackagePathL (fun a => do let _ ← call "[]=" [cls "packagePathMap", a.1, ← newM 0 (V.list [a.2])]; return .none) := wr addPackagePath_iff (st "p", st "/a") (slW [] [("setdefault", [o 5])]) (by decide +kernel)
/-- The path is not kept. -/
theorem addPackagePath_wrong2 : ¬AddPackagePathL (fun a => skip "append" (addPackagePath a)) := wr addPackagePath_iff (st "p", st "/a") (slW [] [("setdefault", [o 5])]) (by decide +kernel)
/-- The path and the name are the other way round. -/
theorem addPackagePath_wrong3 : ¬AddPackagePathL (fun a => addPackagePath (a.2, a.1)) := wr addPackagePath_iff (st "p", st "/a") (slW [] [("setdefault", [o 5])]) (by decide +kernel)
def ReplacePackageL (p : V × V → M V) : Prop := Obeys ReplacePackageAt p
theorem replacePackage_wrong1 : ¬ReplacePackageL (fun a => replacePackage (a.2, a.1)) := wr replacePackage_iff (st "p", st "q") (slW []) (by decide +kernel)
/-- The map of the paths -/
theorem replacePackage_wrong2 : ¬ReplacePackageL (fun a => reArg "[]=" (fun l => cls "packagePathMap" :: l.drop 1) (replacePackage a)) := wr replacePackage_iff (st "p", st "q") (slW []) (by decide +kernel)
/-- A name that cannot be hashed is passed over. -/
theorem replacePackage_wrong3 : ¬ReplacePackageL (fun a => passes "TypeError" (replacePackage a)) := wr replacePackage_iff (st "p", st "q") (slW [] [("[]=", [oops "TypeError"])]) (by decide +kernel)
def ModuleInitL (p : V × V × Option V × Option V → M V) : Prop := Obeys ModuleInitAt p
/-- file is dropped, path is dropped, an empty list is the default of path. -/
theorem moduleInit_wrong1 : ¬ModuleInitL (fun a => moduleInit (a.1, a.2.1, none, a.2.2.2)) := wr moduleInit_iff (me1, st "m", some (st "/m.py"), none) (slW []) (by decide +kernel)
theorem moduleInit_wrong2 : ¬ModuleInitL (fun a => moduleInit (a.1, a.2.1, a.2.2.1, none)) := wr moduleInit_iff (me1, st "m", none, some (st "/m")) (slW []) (by decide +kernel)
theorem moduleInit_wrong3 : ¬ModuleInitL (fun a => moduleInit (a.1, a.2.1, a.2.2.1, some (dflt a.2.2.2 (listV [])))) := wr moduleInit_iff (me1, st "m", none, none) (slW []) (by decide +kernel)
/-- One dict for both -/
theorem moduleInit_wrong4 : ¬ModuleInitL (fun a => do
    let _ ← setV a.1 "__name__" a.2.1; let _ ← setV a.1 "__file__" (dflt a.2.2.1 .none); let _ ← setV a.1 "__path__" (dflt a.2.2.2 .none); let _ ← setV a.1 "__code__" .none
    let d ← newM 0 noItems; let _ ← setV a.1 "globalnames" d; let _ ← setV a.1 "starimports" d; return .none) := wr moduleInit_iff (me1, st "m", none, none) (slW []) (by decide +kernel)
def ModuleReprL (p : V → M V) : Prop := Obeys ModuleReprAt p
def mdW (f p : A) : World := slW [("__name__", txt "m"), ("__file__", f), ("__path__", p)]
/-- None is shown. -/
theorem moduleRepr_wrong1 : ¬ModuleReprL (fun a => do let r ← repA (← readP a "__name__"); let f ← repA (← readP a "__file__"); let p ← repA (← readP a "__path__"); return .str (cs "Module(" ++ (r ++ (cs ", " ++ (f ++ (cs ", " ++ (p ++ cs ")"))))))) := wr moduleRepr_iff me1 (mdW (.ok .none) (.ok .none)) (by decide +kernel)
/-- The path is left out. -/
theorem moduleRepr_wrong2 : ¬ModuleReprL (fun a => seenAs "__path__" (.ok .none) (moduleRepr a)) := wr moduleRepr_iff me1 (mdW (txt "/m") (txt "/p")) (by decide +kernel)
/-- An empty name of a file is left out, too. -/
theorem moduleRepr_wrong3 : ¬ModuleReprL (fun a => seenAs "__file__" (.ok .none) (moduleRepr a)) := wr moduleRepr_iff me1 (mdW (txt "") (.ok .none)) (by decide +kernel)

/-! ### ModuleFinder.__init__, msg, msgin, msgout -/
def FinderInitL (p : V × FindArgs → M V) : Prop := Obeys FinderInitAt p
def fiW : World := slW [("path", o 9)]
/-- An empty list as path is replaced by sys.path. -/
theorem finderInit_wrong1 : ¬FinderInitL (fun a => finderInit (a.1, { a.2 with path := none })) := wr finderInit_iff (me1, { path := some (listV []) }) fiW (by decide +kernel)
/-- debug is 1, excludes is dropped, replace_paths is dropped. -/
theorem finderInit_wrong2 : ¬FinderInitL (fun a => finderInit (a.1, { a.2 with debug := some (dflt a.2.debug (.int 1)) })) := wr finderInit_iff (me1, {}) fiW (by decide +kernel)
theorem finderInit_wrong3 : ¬FinderInitL (fun a => finderInit (a.1, { a.2 with excludes := none })) := wr finderInit_iff (me1, { excludes := some (.obj 5) }) fiW (by decide +kernel)
theorem finderInit_wrong4 : ¬FinderInitL (fun a => finderInit (a.1, { a.2 with replaces := none })) := wr finderInit_iff (me1, { replaces := some (.obj 5) }) fiW (by decide +kernel)
/-- processed_paths is not there. -/
theorem finderInit_wrong5 : ¬FinderInitL (fun a => noSet "processed_paths" (finderInit a)) := wr finderInit_iff (me1, {}) fiW (by decide +kernel)
def MsgL (p : V × V × V × List V → M V) : Prop := Obeys MsgAt p
def dbW (d i : Int) : World := slW [("debug", int d), ("indent", int i)]
/-- It is printed always. -/
theorem msg_wrong1 : ¬MsgL (fun a => seenAs "debug" (int 9) (msg a)) := wr msg_iff (me1, .int 2, st "m", []) (dbW 1 0) (by decide +kernel)
/-- A level that is debug itself is not printed. -/
theorem msg_wrong2 : ¬MsgL (fun a => seenAs "debug" (int 1) (msg a)) := wr msg_iff (me1, .int 2, st "m", []) (dbW 2 0) (by decide +kernel)
/-- The lines are not indented. -/
theorem msg_wrong3 : ¬MsgL (fun a => without "x" (seenAs "indent" (int 0) (msg a))) := wr msg_iff (me1, .int 2, st "m", []) (dbW 2 1) (by decide +kernel)
/-- The other arguments are printed as they are. -/
theorem msg_wrong4 : ¬MsgL (fun a => reArg "print" (fun l => if l = [st "'a'"] then [st "a"] else l) (msg a)) := wr msg_iff (me1, .int 2, st "m", [st "a"]) (dbW 2 0) (by decide +kernel)
/-- They are left out. -/
theorem msg_wrong5 : ¬MsgL (fun a => msg (a.1, a.2.1, a.2.2.1, [])) := wr msg_iff (me1, .int 2, st "m", [st "a"]) (dbW 2 0) (by decide +kernel)
def MsginL (p : V × List V → M V) : Prop := Obeys MsginAt p
def MsgoutL (p : V × List V → M V) : Prop := Obeys MsgoutAt p
/-- The message comes before the step to the right. -/
theorem msgin_wrong1 : ¬MsginL (fun a => do let _ ← meth a.1 "msg" a.2; let i ← plusM "+" (← readP a.1 "indent") (.int 1); let _ ← setV a.1 "indent" i; return .none) := wr msgin_iff (me1, [.int 2, st "m"]) (dbW 2 0) (by decide +kernel)
/-- The indent changes always. -/
theorem msgin_wrong2 : ¬MsginL (fun a => seenAs "debug" (int 9) (msgin a)) := wr msgin_iff (me1, [.int 2, st "m"]) (dbW 1 0) (by decide +kernel)
/-- To the left -/
theorem msgin_wrong3 : ¬MsginL msgout := wr msgin_iff (me1, [.int 2, st "m"]) (dbW 2 0) (by decide +kernel)
/-- A call without arguments does nothing. -/
theorem msgin_wrong4 : ¬MsginL (fun a => passes "IndexError" (msgin a)) := wr msgin_iff (me1, []) (dbW 2 0) (by decide +kernel)
theorem msgout_wrong1 : ¬MsgoutL msgin := wr msgout_iff (me1, [.int 2, st "m"]) (dbW 2 1) (by decide +kernel)
/-- The indent never goes below 0. -/
theorem msgout_wrong2 : ¬MsgoutL (fun a => setAs "indent" (.int 0) (msgout a)) := wr msgout_iff (me1, [.int 2, st "m"]) (dbW 2 0) (by decide +kernel)
/-- Only the first two arguments are handed on. -/
theorem msgout_wrong3 : ¬MsgoutL (fun a => msgout (a.1, a.2.take 2)) := wr msgout_iff (me1, [.int 2, st "m", st "a"]) (dbW 2 1) (by decide +kernel)
theorem msgout_wrong4 : ¬MsgoutL (fun a => passes "IndexError" (msgout a)) := wr msgout_iff (me1, []) (dbW 2 0) (by decide +kernel)

/-! ### run_script, load_file, import_hook -/
def RunScriptL (p : V × V → M V) : Prop := Obeys RunScriptAt p
def lfW (r : A := .ok .none) : World := slW [] [("io.open_code", [o 5]), ("with", [o 6]), ("os.path.split", [tuple [st "/a", st "b.py"]]), ("os.path.splitext", [tuple [st "b", st ".py"]]), ("load_module", [r])]
/-- The module has the name of the file. -/
theorem runScript_wrong1 : ¬RunScriptL (fun a => giving "load_module" (fun l => a.2 :: l.drop 1) (runScript a)) := wr runScript_iff (me1, st "/s.py") lfW (by decide +kernel)
/-- The file is taken for a compiled one. -/
theorem runScript_wrong2 : ¬RunScriptL (fun a => giving "load_module" (fun l => l.take 3 ++ [V.list [st "", st "rb", .int 2]]) (runScript a)) := wr runScript_iff (me1, st "/s.py") lfW (by decide +kernel)
/-- The file is left open. -/
theorem runScript_wrong3 : ¬RunScriptL (fun a => without "with end" (runScript a)) := wr runScript_iff (me1, st "/s.py") lfW (by decide +kernel)
/-- A syntax error of the script is lost. -/
theorem runScript_wrong4 : ¬RunScriptL (fun a => passes "SyntaxError" (runScript a)) := wr runScript_iff (me1, st "/s.py") (lfW (oops "SyntaxError")) (by decide +kernel)
def LoadFileL (p : V × V → M V) : Prop := Obeys LoadFileAt p
/-- The suffix is left out, and so is the cutting off of it. -/
theorem loadFile_wrong1 : ¬LoadFileL (fun a => giving "load_module" (fun l => l.take 3 ++ [V.list [st "", st "rb", .int 1]]) (loadFile a)) := wr loadFile_iff (me1, st "/a/b.py") lfW (by decide +kernel)
theorem loadFile_wrong2 : ¬LoadFileL (fun a => giving "load_module" (fun l => st "b.py" :: l.drop 1) (loadFile a)) := wr loadFile_iff (me1, st "/a/b.py") lfW (by decide +kernel)
/-- It gives the module. -/
theorem loadFile_wrong3 : ¬LoadFileL (fun a => do let _ ← loadFile a; return .obj 7) := wr loadFile_iff (me1, st "/a/b.py") (lfW (o 7)) (by decide +kernel)
def ImportHookL (p : (V × V) × HookArgs → M V) : Prop := Obeys ImportHookAt p
def ihW (p : A := o 8) : World := slW [("__path__", p)] [("determine_parent", [o 5]), ("find_head_package", [tuple [.obj 6, st "b"]]), ("load_tail", [o 7])]
/-- level is 0 when it is left out, and it is dropped. -/
theorem importHook_wrong1 : ¬ImportHookL (fun a => importHook (a.1, { a.2 with level := some (dflt a.2.level (.int 0)) })) := wr importHook_iff ((me1, st "a.b"), {}) ihW (by decide +kernel)
theorem importHook_wrong2 : ¬ImportHookL (fun a => noKw "determine_parent" (importHook a)) := wr importHook_iff ((me1, st "a.b"), { level := some (.int 1) }) ihW (by decide +kernel)
/-- The last module, not the first, is given. -/
theorem importHook_wrong3 : ¬ImportHookL (fun a => do let _ ← importHook a; return .obj 7) := wr importHook_iff ((me1, st "a.b"), {}) ihW (by decide +kernel)
/-- The names are looked for in a module that is no package, too. -/
theorem importHook_wrong4 : ¬ImportHookL (fun a => seenAs "__path__" (o 8) (importHook a)) := wr importHook_iff ((me1, st "a.b"), { fromlist := some (listV [st "c"]) }) (ihW (.ok .none)) (by decide +kernel)
/-- caller is dropped. -/
theorem importHook_wrong5 : ¬ImportHookL (fun a => importHook (a.1, { a.2 with caller := none })) := wr importHook_iff ((me1, st "a.b"), { caller := some (.obj 4) }) ihW (by decide +kernel)

/-! ### find_head_package, load_tail -/
def FindHeadL (p : V × V × V → M V) : Prop := Obeys FindHeadAt p
def fhW (l : List A) : World := slW [("__name__", txt "p")] [("import_module", l)]
/-- The name is cut at its last point. -/
theorem findHead_wrong1 : ¬FindHeadL (fun a => findHead (a.1, a.2.1, st "a.x")) := wr findHead_iff (me1, .none, st "a.b.c") (fhW [o 5]) (by decide +kernel)
/-- An absolute import is not tried after the one in the package. -/
theorem findHead_wrong2 : ¬FindHeadL (fun a => do let q ← findHead a; if a.2.1 = .none then return q else raise (importX (cs "p.a"))) := wr findHead_iff (me1, .obj 4, st "a") (fhW [.ok .none, o 5]) (by decide +kernel)
/-- The error is lost. -/
theorem findHead_wrong3 : ¬FindHeadL (fun a => passes "ImportError" (findHead a)) := wr findHead_iff (me1, .none, st "a") (fhW [.ok .none]) (by decide +kernel)
/-- The package is dropped. -/
theorem findHead_wrong4 : ¬FindHeadL (fun a => findHead (a.1, .none, a.2.2)) := wr findHead_iff (me1, .obj 4, st "a") (fhW [o 5]) (by decide +kernel)
/-- Only the module is given. -/
theorem findHead_wrong5 : ¬FindHeadL (fun a => onAnswer (fun v => match v with | .cons q _ => q | v => v) (findHead a)) := wr findHead_iff (me1, .none, st "a.b") (fhW [o 5]) (by decide +kernel)
def LoadTailL (p : V × V × V → M V) : Prop := Obeys LoadTailAt p
/-- Only the first part is loaded. -/
theorem loadTail_wrong1 : ¬LoadTailL (fun a => loadTail (a.1, a.2.1, st "b")) := wr loadTail_iff (me1, .obj 4, st "b.c") (fhW [o 5, o 6]) (by decide +kernel)
/-- Each part is looked for in the first module. -/
theorem loadTail_wrong2 : ¬LoadTailL (fun a => giving "import_module" (fun l => l.take 2 ++ [a.2.1]) (loadTail a)) := wr loadTail_iff (me1, .obj 4, st "b.c") (fhW [o 5, o 6]) (by decide +kernel)
/-- The error is lost. -/
theorem loadTail_wrong3 : ¬LoadTailL (fun a => passes "ImportError" (loadTail a)) := wr loadTail_iff (me1, .obj 4, st "b") (fhW [.ok .none]) (by decide +kernel)
/-- The first module is given. -/
theorem loadTail_wrong4 : ¬LoadTailL (fun a => do let _ ← loadTail a; return a.2.1) := wr loadTail_iff (me1, .obj 4, st "b") (fhW [o 5]) (by decide +kernel)
/-- An empty part at the end is loaded, too. -/
theorem loadTail_wrong5 : ¬LoadTailL (fun a => do tell a.1 "msgin" 4 "load_tail" [a.2.1, a.2.2]; tailLoop a.1 a.2.1 [cs "b", []]) := wr loadTail_iff (me1, .obj 4, st "b.") (fhW [o 5, o 6]) (by decide +kernel)

/-! ### _add_badmodule, add_module, find_module, any_missing -/
def AddBadL (p : V × V × V → M V) : Prop := Obeys AddBadAt p
def abW (i : A) : World := slW [("badmodules", o 5), ("modules", o 5), ("excludes", o 6), ("path", o 7), ("__name__", txt "p"), ("builtin_module_names", o 8)] [("in", [i]), ("[]", [o 9]), ("Module", [o 4])]
/-- What is known of the module is thrown away. -/
theorem addBad_wrong1 : ¬AddBadL (fun a => heard "in" no (addBad a)) := wr addBad_iff (me1, st "m", .none) (abW yes) (by decide +kernel)
/-- The caller is not kept. -/
theorem addBad_wrong2 : ¬AddBadL (fun a => addBad (a.1, a.2.1, .none)) := wr addBad_iff (me1, st "m", .obj 3) (abW yes) (by decide +kernel)
/-- Without a caller nothing is kept. -/
theorem addBad_wrong3 : ¬AddBadL (fun a => do (if (← inM a.2.1 (← readP a.1 "badmodules")) = true then return () else do let d ← readP a.1 "badmodules"; let _ ← itemSet d a.2.1 (← newM 0 noItems); return ()); return .none) := wr addBad_iff (me1, st "m", .none) (abW no) (by decide +kernel)
def AddModuleL (p : V × V → M V) : Prop := Obeys AddModuleAt p
/-- A module that is there is made anew. -/
theorem addModule_wrong1 : ¬AddModuleL (fun a => heard "in" no (addModule a)) := wr addModule_iff (me1, st "m") (abW yes) (by decide +kernel)
/-- The new module is not kept. -/
theorem addModule_wrong2 : ¬AddModuleL (fun a => skip "[]=" (addModule a)) := wr addModule_iff (me1, st "m") (abW no) (by decide +kernel)
/-- It is not given. -/
theorem addModule_wrong3 : ¬AddModuleL (fun a => give0 (addModule a)) := wr addModule_iff (me1, st "m") (abW no) (by decide +kernel)
def FindModuleL (p : V × V × V × Option V → M V) : Prop := Obeys FindModuleAt p
/-- parent is dropped, so the short name is looked for in excludes. -/
theorem findModule_wrong1 : ¬FindModuleL (fun a => findModule (a.1, a.2.1, a.2.2.1, none)) := wr findModule_iff (me1, st "m", .none, some (.obj 3)) (abW no) (by decide +kernel)
/-- excludes is not looked at. -/
theorem findModule_wrong2 : ¬FindModuleL (fun a => heard "in" no (findModule a)) := wr findModule_iff (me1, st "m", st "/a", none) (abW yes) (by decide +kernel)
/-- path is dropped. -/
theorem findModule_wrong3 : ¬FindModuleL (fun a => findModule (a.1, a.2.1, .none, a.2.2.2)) := wr findModule_iff (me1, st "m", st "/a", none) (abW no) (by decide +kernel)
def biW : World := slW [("excludes", o 6), ("builtin_module_names", o 8)] [("in", [no, yes])]
/-- A module of the interpreter is no built-in one but a frozen one. -/
theorem findModule_wrong4 : ¬FindModuleL (fun a => onAnswer (fun _ => V.list [.none, .none, V.list [st "", st "", .int 7]]) (findModule a)) := wr findModule_iff (me1, st "m", .none, none) biW (by decide +kernel)
/-- A list of excludes is not looked at when it is a real one. -/
theorem findModule_wrong6 : ¬FindModuleL (fun a => seenAs "excludes" (lst []) (findModule a)) := wr findModule_iff (me1, st "m", st "/a", none) (slW [("excludes", lst [st "m"])]) (by decide +kernel)
/-- The error has the full name. -/
theorem findModule_wrong5 : ¬FindModuleL (fun a => tryX (findModule a) ["ImportError"] fun _ => raise (builtinX "ImportError" [] (cs "p.m"))) := wr findModule_iff (me1, st "m", .none, some (.obj 3)) (abW yes) (by decide +kernel)
def AnyMissingL (p : V → M V) : Prop := Obeys AnyMissingAt p
def amW : World := slW [] [("any_missing_maybe", [tuple [listV [st "a"], listV [st "b"]]])]
/-- Only what is missing for certain; only the others; two lists -/
theorem anyMissing_wrong1 : ¬AnyMissingL (fun a => do let (x, _) ← unpackTwo (← meth a "any_missing_maybe"); return x) := wr anyMissing_iff me1 amW (by decide +kernel)
theorem anyMissing_wrong2 : ¬AnyMissingL (fun a => do let (_, x) ← unpackTwo (← meth a "any_missing_maybe"); return x) := wr anyMissing_iff me1 amW (by decide +kernel)
theorem anyMissing_wrong3 : ¬AnyMissingL (fun a => meth a "any_missing_maybe") := wr anyMissing_iff me1 amW (by decide +kernel)
/-- The first list grows. -/
theorem anyMissing_wrong4 : ¬AnyMissingL (fun a => do let (x, y) ← unpackTwo (← meth a "any_missing_maybe"); plusM "+=" x y) := wr anyMissing_iff me1 amW (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
