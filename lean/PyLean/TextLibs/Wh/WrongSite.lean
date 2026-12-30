import PyLean.TextLibs.Wh.Site

/-! Lib/site.py: the laws of Wh/Site.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- The attribute n is v. -/
def seenAs (n : String) (v : A) (m : M V) : M V := faked (isAttr n) v m
def TraceL (p : V × Option V → M V) : Prop := Obeys TraceAt p
def trW (v : A) : World := slW [("flags", o 5), ("verbose", v)] []
/-- It is printed always. -/
theorem trace_wrong1 : ¬TraceL (fun a => seenAs "verbose" yes (traceM a)) := wr trace_iff (st "m", none) (trW no) (by decide +kernel)
/-- exc is dropped. -/
theorem trace_wrong2 : ¬TraceL (fun a => traceM (a.1, none)) := wr trace_iff (st "m", some (.obj 6)) (trW yes) (by decide +kernel)
/-- An error of _print_error is lost. -/
theorem trace_wrong3 : ¬TraceL (fun a => passes "OSError" (traceM a)) := wr trace_iff (st "m", none) (slW [("flags", o 5), ("verbose", yes)] [("_print_error", [ose])]) (by decide +kernel)
def PrintErrorL (p : V × Option V → M V) : Prop := Obeys PrintErrorAt p
def peW : World := slW [("stderr", o 5)] [("traceback.format_exception", [.ok (listV [st "a\nb\n"])])]
/-- The lines have no blanks in front. -/
theorem printError_wrong1 : ¬PrintErrorL (fun a => reArg "print" (fun l => match l with | [.str t] => [.str (if t.take 2 = cs "  " then t.drop 2 else t)] | l => l) (printError a)) := wr printError_iff (st "m", some (.obj 6)) peW (by decide +kernel)
/-- It goes to stdout. -/
theorem printError_wrong2 : ¬PrintErrorL (fun a => altered (renamed "print" fun c => { c with kw := [] }) (printError a)) := wr printError_iff (st "m", none) peW (by decide +kernel)
/-- The exception is dropped. -/
theorem printError_wrong3 : ¬PrintErrorL (fun a => printError (a.1, none)) := wr printError_iff (st "m", some (.obj 6)) peW (by decide +kernel)
/-- Each record is one line. -/
theorem printError_wrong4 : ¬PrintErrorL (fun a => do let _ ← printError (a.1, none); if dflt a.2 .none = .none then return .none else do let _ ← Ut.eachM lineOut (← iterM (← call "traceback.format_exception" [dflt a.2 .none])); return .none) := wr printError_iff (st "m", some (.obj 6)) peW (by decide +kernel)
def WarnL (p : List V × Names → M V) : Prop := Obeys WarnAt p
/-- The keywords are dropped. -/
theorem warn_wrong1 : ¬WarnL (fun a => warnM (a.1, [])) := wr warn_iff ([st "m"], [(cs "stacklevel", .int 2)]) (slW []) (by decide +kernel)
/-- Only the message is handed on. -/
theorem warn_wrong2 : ¬WarnL (fun a => warnM (a.1.take 1, a.2)) := wr warn_iff ([st "m", cls "RuntimeWarning"], []) (slW []) (by decide +kernel)
/-- An error, as a filter makes one of a warning, is lost. -/
theorem warn_wrong3 : ¬WarnL (fun a => passes "RuntimeWarning" (warnM a)) := wr warn_iff ([st "m"], []) (slW [] [("warnings.warn", [oops "RuntimeWarning"])]) (by decide +kernel)
def WarnFutureL (p : V × Int × Int → M V) : Prop := Obeys WarnFutureAt p
def verW (m n : Int) (r : String) : World := slW [("version_info", tuple [.int m, .int n, .int 0, st r, .int 1])]
/-- Also the alpha of that version warns. -/
theorem warnFuture_wrong1 : ¬WarnFutureL (fun a => seenAs "version_info" (tuple [.int 3, .int 20, .int 0, st "beta", .int 1]) (warnFuture a)) := wr warnFuture_iff (st "m", 3, 20) (verW 3 20 "alpha") (by decide +kernel)
/-- That version itself does not warn. -/
theorem warnFuture_wrong2 : ¬WarnFutureL (fun a => warnFuture (a.1, a.2.1, a.2.2 + 1)) := wr warnFuture_iff (st "m", 3, 20) (verW 3 20 "final") (by decide +kernel)
/-- Only the minor number is looked at. -/
theorem warnFuture_wrong3 : ¬WarnFutureL (fun a => seenAs "version_info" (tuple [.int 3, .int 0, .int 0, st "final", .int 1]) (warnFuture a)) := wr warnFuture_iff (st "m", 3, 20) (verW 4 0 "final") (by decide +kernel)
/-- remove is dropped. -/
theorem warnFuture_wrong4 : ¬WarnFutureL (fun a => altered (renamed "warnings._deprecated" fun c => { c with kw := [] }) (warnFuture a)) := wr warnFuture_iff (st "m", 3, 20) (verW 4 0 "final") (by decide +kernel)
def shortW (l : List V) : World := slW [("version_info", tuple l)] [("!=", [no])]
/-- A version of fewer than four members is an error always. -/
theorem warnFuture_wrong5 : ¬WarnFutureL (fun a => do let v ← readP sysV "version_info"; if (v.members.getD []).length < 4 then raise (Ut.indexX "tuple") else warnFuture a) := wr warnFuture_iff (st "m", 3, 20) (shortW [.int 3, .int 15]) (by decide +kernel)
/-- It never is. -/
theorem warnFuture_wrong6 : ¬WarnFutureL (fun a => passes "IndexError" (warnFuture a)) := wr warnFuture_iff (st "m", 3, 20) (shortW [.int 3, .int 20]) (by decide +kernel)
/-- An object in the place of 'alpha' is not asked. -/
theorem warnFuture_wrong7 : ¬WarnFutureL (fun a => heard "!=" yes (warnFuture a)) := wr warnFuture_iff (st "m", 3, 20) (shortW [.int 3, .int 20, .int 0, .obj 5]) (by decide +kernel)
def MakepathL (p : List V → M V) : Prop := Obeys MakepathAt p
def mpW (a : A := o 6) : World := slW [] [("os.path.join", [o 5]), ("os.path.abspath", [a]), ("os.path.normcase", [o 7])]
/-- An OSError of abspath() goes on. -/
theorem makepath_wrong1 : ¬MakepathL (fun l => do let d ← call "os.path.abspath" [← call "os.path.join" l]; return V.list [d, ← call "os.path.normcase" [d]]) := wr makepath_iff [st "a"] (mpW ose) (by decide +kernel)
/-- The path is not made absolute. -/
theorem makepath_wrong2 : ¬MakepathL (fun l => do let d ← call "os.path.join" l; return V.list [d, ← call "os.path.normcase" [d]]) := wr makepath_iff [st "a"] mpW (by decide +kernel)
/-- The two answers are the other way round. -/
theorem makepath_wrong3 : ¬MakepathL (fun l => onAnswer (fun v => match v with | .cons a (.cons b .nil) => V.list [b, a] | v => v) (makepath l)) := wr makepath_iff [st "a"] mpW (by decide +kernel)
/-- Only the first path counts. -/
theorem makepath_wrong4 : ¬MakepathL (fun l => makepath (l.take 1)) := wr makepath_iff [st "a", st "b"] mpW (by decide +kernel)

/-! ### StartupState and the functions that use it -/
def StateInitL (p : V × Option V → M V) : Prop := Obeys StateInitAt p
def siW : World := slW [] [("_init_pathinfo", [o 5])]
/-- An empty set for None -/
theorem stateInit_wrong1 : ¬StateInitL (fun a => stateInit (a.1, some (if dflt a.2 .none = .none then V.list [cls "set"] else dflt a.2 .none))) := wr stateInit_iff (me1, none) siW (by decide +kernel)
/-- sys.path is read, too, when known_paths is given. -/
theorem stateInit_wrong2 : ¬StateInitL (fun a => stateInit (a.1, none)) := wr stateInit_iff (me1, some (.obj 6)) siW (by decide +kernel)
/-- _entrypoints is not there. -/
theorem stateInit_wrong3 : ¬StateInitL (fun a => noSet "_entrypoints" (stateInit a)) := wr stateInit_iff (me1, none) siW (by decide +kernel)
/-- _importexecs is a list. -/
theorem stateInit_wrong4 : ¬StateInitL (fun a => setAs "_importexecs" (listV []) (stateInit a)) := wr stateInit_iff (me1, none) siW (by decide +kernel)
def StateAddL (p : V × V → M V) : Prop := Obeys StateAddAt p
/-- The other flag, no flag, no call -/
theorem stateAdd_wrong1 : ¬StateAddL (fun a => do let _ ← methK a.1 "_addsitedir" [a.2] [(cs "process_known_sitedirs", .bool false)]; return .none) := wr stateAdd_iff (me1, st "a") (slW []) (by decide +kernel)
theorem stateAdd_wrong2 : ¬StateAddL (fun a => do let _ ← meth a.1 "_addsitedir" [a.2]; return .none) := wr stateAdd_iff (me1, st "a") (slW []) (by decide +kernel)
theorem stateAdd_wrong3 : ¬StateAddL (fun _ => return .none) := wr stateAdd_iff (me1, st "a") (slW []) (by decide +kernel)
/-- The answer of the method -/
theorem stateAdd_wrong4 : ¬StateAddL (fun a => methK a.1 "_addsitedir" [a.2] [(cs "process_known_sitedirs", .bool true)]) := wr stateAdd_iff (me1, st "a") (slW [] [("_addsitedir", [o 5])]) (by decide +kernel)
/-- ENABLE_USER_SITE, USER_BASE, USER_SITE and PREFIXES are these. -/
def gS (e b u p : V := .none) : S := have_ [("site.ENABLE_USER_SITE", e), ("site.USER_BASE", b), ("site.USER_SITE", u), ("site.PREFIXES", p)]
abbrev gN : List String := ["site.ENABLE_USER_SITE", "site.USER_BASE", "site.USER_SITE", "site.PREFIXES"]
theorem wg {α : Type} {At : α → World → S → R V → Prop} {f p : α → M V} (h : ∀ {a w s y}, At a w s y ↔ y = f a w s) (a w s) (d : look gN (p a w s) ≠ look gN (f a w s)) : ¬Obeys At p := not_obeys (f := f) (fun _ _ _ _ => h) gN a w s d
def StateUserL (p : V → M V) : Prop := Obeys StateUserAt p
def sgW (d : A := yes) : World := slW [] [("getusersitepackages", [o 5]), ("getsitepackages", [.ok (listV [st "a", st "b"])]), ("os.path.isdir", [d])]
/-- A directory that is not there is added. -/
theorem stateUser_wrong1 : ¬StateUserL (fun a => faked (isFn "os.path.isdir") yes (stateUser a)) := wg stateUser_iff me1 (sgW no) (gS (.bool true)) (by decide +kernel)
/-- It is added also where it is disabled. -/
theorem stateUser_wrong2 : ¬StateUserL (fun a => do let _ ← call "_trace" [st "Processing user site-packages"]; let _ ← addIfDir a (← call "getusersitepackages"); return .none) := wg stateUser_iff me1 sgW (gS (.bool false)) (by decide +kernel)
/-- The user site is asked for only where it is enabled, so USER_SITE stays None. -/
theorem stateUser_wrong3 : ¬StateUserL (fun a => without "getusersitepackages" (stateUser a)) := wg stateUser_iff me1 sgW (gS (.bool false)) (by decide +kernel)
/-- Nothing is traced. -/
theorem stateUser_wrong4 : ¬StateUserL (fun a => without "_trace" (stateUser a)) := wg stateUser_iff me1 sgW (gS (.bool false)) (by decide +kernel)
def StateSitesL (p : V × Option V → M V) : Prop := Obeys StateSitesAt p
/-- prefixes is dropped. -/
theorem stateSites_wrong1 : ¬StateSitesL (fun a => stateSites (a.1, none)) := wr stateSites_iff (me1, some (.obj 6)) sgW (by decide +kernel)
/-- A directory that is not there is added. -/
theorem stateSites_wrong2 : ¬StateSitesL (fun a => faked (isFn "os.path.isdir") yes (stateSites a)) := wr stateSites_iff (me1, none) (sgW no) (by decide +kernel)
/-- Only the first directory is added. -/
theorem stateSites_wrong3 : ¬StateSitesL (fun a => faked (isFn "getsitepackages") (.ok (listV [st "a"])) (stateSites a)) := wr stateSites_iff (me1, none) sgW (by decide +kernel)
/-- The other trace -/
theorem stateSites_wrong4 : ¬StateSitesL (fun a => reArg "_trace" (fun _ => [st "Processing user site-packages"]) (stateSites a)) := wr stateSites_iff (me1, none) sgW (by decide +kernel)
def ProcessL (p : V → M V) : Prop := Obeys ProcessAt p
/-- The entry points are run before the import lines, one step is left out, and an error of a step is lost. -/
theorem process_wrong1 : ¬ProcessL (fun a => do let _ ← meth a "_extend_syspath"; let _ ← meth a "_execute_start_entrypoints"; let _ ← meth a "_exec_imports"; return .none) := wr process_iff me1 (slW []) (by decide +kernel)
theorem process_wrong2 : ¬ProcessL (fun a => skip "_exec_imports" (processM a)) := wr process_iff me1 (slW []) (by decide +kernel)
theorem process_wrong3 : ¬ProcessL (fun a => passes "OSError" (processM a)) := wr process_iff me1 (slW [] [("_extend_syspath", [ose])]) (by decide +kernel)
def baW : World := slW [] [("_init_pathinfo", [o 5]), ("StartupState", [o 6])]
def AddpackageL (p : V × V × V → M V) : Prop := Obeys AddpackageAt p
/-- The new set is the answer. -/
theorem addpackage_wrong1 : ¬AddpackageL (fun a => do if a.2.2 = .none then do let k ← call "_init_pathinfo"; batch k "_read_pth_file" [a.1, a.2.1] [] k else addpackage a) := wr addpackage_iff (st "a", st "b.pth", .none) baW (by decide +kernel)
/-- What is given is not the answer. -/
theorem addpackage_wrong2 : ¬AddpackageL (fun a => give0 (addpackage a)) := wr addpackage_iff (st "a", st "b.pth", .obj 7) baW (by decide +kernel)
/-- Nothing is applied. -/
theorem addpackage_wrong3 : ¬AddpackageL (fun a => skip "process" (addpackage a)) := wr addpackage_iff (st "a", st "b.pth", .obj 7) baW (by decide +kernel)
/-- The whole directory is read. -/
theorem addpackage_wrong4 : ¬AddpackageL (fun a => batch a.2.2 "addsitedir" [a.1] [] a.2.2) := wr addpackage_iff (st "a", st "b.pth", .obj 7) baW (by decide +kernel)
def AddsitedirL (p : V × Option V → M V) : Prop := Obeys AddsitedirAt p
/-- A directory that is known is read again. -/
theorem addsitedir_wrong1 : ¬AddsitedirL (fun a => do let r ← repA a.1; let _ ← call "_trace" [.str (cs "Adding directory: " ++ r)]; let k := dflt a.2 .none; batch k "addsitedir" [a.1] [] k) := wr addsitedir_iff (st "a", some (.obj 7)) baW (by decide +kernel)
/-- known_paths is dropped. -/
theorem addsitedir_wrong2 : ¬AddsitedirL (fun a => addsitedir (a.1, none)) := wr addsitedir_iff (st "a", some (.obj 7)) baW (by decide +kernel)
/-- An empty set for None: what is on sys.path is added again. -/
theorem addsitedir_wrong3 : ¬AddsitedirL (fun a => faked (isFn "_init_pathinfo") (tuple [cls "set"]) (addsitedir a)) := wr addsitedir_iff (st "a", none) baW (by decide +kernel)
/-- The directory is traced without quotes. -/
theorem addsitedir_wrong4 : ¬AddsitedirL (fun a => reArg "_trace" (fun _ => [st "Adding directory: a"]) (addsitedir a)) := wr addsitedir_iff (st "a", none) baW (by decide +kernel)
def AddUserL (p : V → M V) : Prop := Obeys AddUserAt p
/-- The answer is None, nothing is applied, the global directories are added. -/
theorem addUser_wrong1 : ¬AddUserL (fun a => give0 (addUser a)) := wr batch_iff (.obj 7) baW (by decide +kernel)
theorem addUser_wrong2 : ¬AddUserL (fun a => skip "process" (addUser a)) := wr batch_iff (.obj 7) baW (by decide +kernel)
theorem addUser_wrong3 : ¬AddUserL (fun a => batch a "addsitepackages" [] [] a) := wr batch_iff (.obj 7) baW (by decide +kernel)
def AddSitesL (p : V × Option V → M V) : Prop := Obeys AddSitesAt p
theorem addSites_wrong1 : ¬AddSitesL (fun a => addSites (a.1, none)) := wr addSites_iff (.obj 7, some (.obj 8)) baW (by decide +kernel)
theorem addSites_wrong2 : ¬AddSitesL (fun a => give0 (addSites a)) := wr addSites_iff (.obj 7, none) baW (by decide +kernel)
theorem addSites_wrong3 : ¬AddSitesL (fun a => skip "process" (addSites a)) := wr addSites_iff (.obj 7, none) baW (by decide +kernel)
def VenvL (p : V → M V) : Prop := Obeys VenvAt p
theorem venv_wrong1 : ¬VenvL (fun a => give0 (venvM a)) := wr venv_iff (.obj 7) baW (by decide +kernel)
theorem venv_wrong2 : ¬VenvL (fun a => skip "process" (venvM a)) := wr venv_iff (.obj 7) baW (by decide +kernel)
/-- _venv gets the paths and not the state. -/
theorem venv_wrong3 : ¬VenvL (fun a => reArg "_venv" (fun _ => [a]) (venvM a)) := wr venv_iff (.obj 7) baW (by decide +kernel)

/-! ### The user base and the user site -/
def EnableUserL (p : Unit → M V) : Prop := Obeys EnableUserAt p
def euW (off : A := no) (g : Int := 5) (e : Int := 5) (u : List (String × A) := []) : World := slW (u ++ [("flags", o 9), ("no_user_site", off)]) [("getuid", [int 5]), ("geteuid", [int 5]), ("getgid", [int g]), ("getegid", [int e])]
/-- None for the option -/
theorem enableUser_wrong1 : ¬EnableUserL (fun a => swap (.bool false) .none (enableUser a)) := wr enableUser_iff () (euW yes) (by decide +kernel)
/-- The group is not looked at. -/
theorem enableUser_wrong2 : ¬EnableUserL (fun a => swap .none (.bool true) (enableUser a)) := wr enableUser_iff () (euW no 5 6) (by decide +kernel)
/-- Without getuid() it is an error. -/
theorem enableUser_wrong3 : ¬EnableUserL (fun a => do let _ ← readP osV "getuid"; enableUser a) := wr enableUser_iff () (euW no 5 5 [("getuid", oops "AttributeError")]) (by decide +kernel)
/-- The option is not looked at. -/
theorem enableUser_wrong4 : ¬EnableUserL (fun a => seenAs "no_user_site" no (enableUser a)) := wr enableUser_iff () (euW yes) (by decide +kernel)
def ImplL (p : Unit → M V) : Prop := Obeys ImplAt p
theorem impl_wrong1 : ¬ImplL (fun _ => return st "python") := wr (f := implM) Iff.rfl () (slW []) (by decide +kernel)
theorem impl_wrong2 : ¬ImplL (fun _ => return .none) := wr (f := implM) Iff.rfl () (slW []) (by decide +kernel)
theorem impl_wrong3 : ¬ImplL (fun _ => readP sysV "implementation") := wr (f := implM) Iff.rfl () (slW [("implementation", txt "Python")]) (by decide +kernel)
def FindBaseL (p : Unit → M V) : Prop := Obeys FindBaseAt p
def fbW (env : List A) (plat name : String) (fw : A := txt "Python") : World := slW [("platform", txt plat), ("name", txt name), ("_framework", fw), ("version_info", tuple [.int 3, .int 15])] [("os.environ.get", env), ("os.path.join", [o 5]), ("os.path.expanduser", [o 6]), ("_get_implementation", [txt "Python"])]
/-- An empty PYTHONUSERBASE counts. -/
theorem findBase_wrong1 : ¬FindBaseL (fun a => do let e ← call "os.environ.get" [st "PYTHONUSERBASE", .none]; if e = .none then findBase a else return e) := wr findBase_iff () (fbW [txt ""] "linux" "posix") (by decide +kernel)
/-- '~' in PYTHONUSERBASE is expanded. -/
theorem findBase_wrong2 : ¬FindBaseL (fun a => do let e ← findBase a; call "os.path.expanduser" [e]) := wr findBase_iff () (fbW [txt "~/x"] "linux" "posix") (by decide +kernel)
/-- WASI has a home. -/
theorem findBase_wrong3 : ¬FindBaseL (fun a => seenAs "platform" (txt "linux") (findBase a)) := wr findBase_iff () (fbW [ok] "wasi" "posix") (by decide +kernel)
/-- On macOS without a framework it is the framework directory. -/
theorem findBase_wrong4 : ¬FindBaseL (fun a => seenAs "_framework" (txt "Python") (findBase a)) := wr findBase_iff () (fbW [ok] "darwin" "posix" (txt "")) (by decide +kernel)
/-- '.python' and not '.local' -/
theorem findBase_wrong5 : ¬FindBaseL (fun a => reArg "os.path.join" (fun l => if l = [st "~", st ".local"] then [st "~", st ".python"] else l) (findBase a)) := wr findBase_iff () (fbW [ok] "linux" "posix") (by decide +kernel)
/-- The home of Windows without APPDATA is an error. -/
theorem findBase_wrong6 : ¬FindBaseL (fun a => reArg "os.path.join" (fun l => if l.take 1 = [st "~"] then .none :: l.drop 1 else l) (findBase a)) := wr findBase_iff () (fbW [ok, txt ""] "win32" "nt") (by decide +kernel)
def GetPathL (p : V → M V) : Prop := Obeys GetPathAt p
def gpW (plat name : String) (abi : String := "") (fw : A := txt "Python") : World := slW [("platform", txt plat), ("name", txt name), ("abiflags", txt abi), ("_framework", fw), ("version_info", tuple [.int 3, .int 15]), ("winver", txt "3.15-32")] [("_get_implementation", [txt "Python"])]
/-- The 't' of free threading is left out. -/
theorem getPath_wrong1 : ¬GetPathL (fun a => seenAs "abiflags" (txt "") (getPath a)) := wr getPath_iff (st "/b") (gpW "linux" "posix" "t") (by decide +kernel)
/-- The version of Windows keeps its point. -/
theorem getPath_wrong2 : ¬GetPathL (fun a => swap (st "/b\\Python315-32\\site-packages") (st "/b\\Python3.15-32\\site-packages") (getPath a)) := wr getPath_iff (st "/b") (gpW "win32" "nt") (by decide +kernel)
/-- A framework has the version in its path. -/
theorem getPath_wrong3 : ¬GetPathL (fun a => seenAs "_framework" (txt "") (getPath a)) := wr getPath_iff (st "/b") (gpW "darwin" "posix") (by decide +kernel)
/-- The name is not in lower case. -/
theorem getPath_wrong4 : ¬GetPathL (fun a => swap (st "/b/lib/python3.15/site-packages") (st "/b/lib/Python3.15/site-packages") (getPath a)) := wr getPath_iff (st "/b") (gpW "linux" "posix") (by decide +kernel)
/-- The base is dropped. -/
theorem getPath_wrong5 : ¬GetPathL (fun _ => getPath (st "~/.local")) := wr getPath_iff (st "/b") (gpW "linux" "posix") (by decide +kernel)
def UserBaseL (p : Unit → M V) : Prop := Obeys UserBaseAt p
def ubW (a : A := o 5) : World := slW [] [("_getuserbase", [a]), ("getuserbase", [a]), ("_get_path", [o 6])]
/-- It is found again each time. -/
theorem userBase_wrong1 : ¬UserBaseL (fun _ => do let b ← call "_getuserbase"; set "site.USER_BASE" b; return b) := wg userBase_iff () ubW (gS .none (st "/b")) (by decide +kernel)
/-- It is not kept. -/
theorem userBase_wrong2 : ¬UserBaseL (fun _ => do let v ← globalM "USER_BASE"; if v = .none then call "_getuserbase" else return v) := wg userBase_iff () ubW gS (by decide +kernel)
/-- An empty base counts as none. -/
theorem userBase_wrong3 : ¬UserBaseL (fun a => do let v ← globalM "USER_BASE"; if v = st "" then do let b ← call "_getuserbase"; set "site.USER_BASE" b; return b else userBase a) := wg userBase_iff () ubW (gS .none (st "")) (by decide +kernel)
def UserSiteL (p : Unit → M V) : Prop := Obeys UserSiteAt p
/-- Without a base the user site stays enabled. -/
theorem userSite_wrong1 : ¬UserSiteL (fun a => do let e ← globalM "ENABLE_USER_SITE"; let r ← userSite a; set "site.ENABLE_USER_SITE" e; return r) := wg userSite_iff () (ubW ok) (gS (.bool true)) (by decide +kernel)
/-- USER_SITE is not kept. -/
theorem userSite_wrong2 : ¬UserSiteL (fun a => do let v ← globalM "USER_SITE"; let r ← userSite a; set "site.USER_SITE" v; return r) := wg userSite_iff () ubW gS (by decide +kernel)
/-- The base is asked for only when it is needed. -/
theorem userSite_wrong3 : ¬UserSiteL (fun a => do let v ← globalM "USER_SITE"; if v = .none then userSite a else return v) := wg userSite_iff () ubW (gS .none .none (st "/s")) (by decide +kernel)
/-- The path is made also without a base. -/
theorem userSite_wrong4 : ¬UserSiteL (fun _ => do let b ← call "getuserbase"; let p ← call "_get_path" [b]; set "site.USER_SITE" p; return p) := wg userSite_iff () (ubW ok) gS (by decide +kernel)

/-! ### getsitepackages -/
def GetSitesL (p : Kinds × Option V → M V) : Prop := Obeys GetSitesAt p
def gsW (sep lib : String) (abi : String := "") : World := slW [("sep", txt sep), ("platlibdir", txt lib), ("abiflags", txt abi), ("version_info", tuple [.int 3, .int 15])] [("_get_implementation", [txt "Python"]), ("os.path.join", [o 5, o 6, o 7])]
/-- The loop without the test of the empty prefix (e) or of the prefixes seen (d) -/
def sitesBad (k : Kinds) (e d : Bool) : List V → List V → List V → M V
  | [], _, out => newM 0 (V.list out)
  | p :: l, seen, out => do
    if e = true ∨ (← truthM p) = true then do Hs.hashed k p; if d = false ∧ seen.any (sameKey k p) = true then sitesBad k e d l seen out else do sitesBad k e d l (p :: seen) (← ofPrefix p out)
    else sitesBad k e d l seen out
/-- A prefix that comes twice counts twice. -/
theorem getSites_wrong1 : ¬GetSitesL (fun a => do sitesBad a.1 false true (← iterM (dflt a.2 .none)) [] []) := wg getSites_iff (k0, some (V.list [st "/a", st "/a"])) (gsW "/" "lib") gS (by decide +kernel)
/-- An empty prefix counts. -/
theorem getSites_wrong2 : ¬GetSitesL (fun a => do sitesBad a.1 true false (← iterM (dflt a.2 .none)) [] []) := wg getSites_iff (k0, some (V.list [st ""])) (gsW "/" "lib") gS (by decide +kernel)
/-- It is always 'lib': the lib64 of sys.platlibdir is left out. -/
theorem getSites_wrong3 : ¬GetSitesL (fun a => seenAs "platlibdir" (txt "lib") (getSites a)) := wg getSites_iff (k0, some (V.list [st "/a"])) (gsW "/" "lib64") gS (by decide +kernel)
/-- prefixes is dropped. -/
theorem getSites_wrong4 : ¬GetSitesL (fun a => getSites (a.1, none)) := wg getSites_iff (k0, some (V.list [])) (gsW "/" "lib") (gS .none .none .none (V.list [st "/a"])) (by decide +kernel)
/-- The 't' of free threading is left out. -/
theorem getSites_wrong5 : ¬GetSitesL (fun a => seenAs "abiflags" (txt "") (getSites a)) := wg getSites_iff (k0, some (V.list [st "/a"])) (gsW "/" "lib" "t") gS (by decide +kernel)
/-- Windows has the paths of the others. -/
theorem getSites_wrong6 : ¬GetSitesL (fun a => seenAs "sep" (txt "/") (getSites a)) := wg getSites_iff (k0, some (V.list [st "/a"])) (gsW "\\" "lib") gS (by decide +kernel)
/-- A prefix that cannot be hashed is passed over. -/
theorem getSites_wrong7 : ¬GetSitesL (fun a => passes "TypeError" (getSites a)) := wg getSites_iff (k0, some (V.list [listV [st "a"]])) (slW [] [("bool", [yes])]) gS (by decide +kernel)

/-! ### The builtins, the history file, the hook and the custom modules -/
def UnitL (At : Unit → World → S → R V → Prop) (p : Unit → M V) : Prop := Obeys At p
def sqW (sep : String) : World := slW [("sep", txt sep)] [("_sitebuiltins.Quitter", [o 5, o 6])]
/-- The other hint -/
theorem setQuit_wrong1 : ¬UnitL SetQuitAt (fun a => seenAs "sep" (txt "/") (setQuit a)) := wr setQuit_iff () (sqW "\\") (by decide +kernel)
/-- exit is quit. -/
theorem setQuit_wrong2 : ¬UnitL SetQuitAt (fun a => setAs "exit" (.obj 5) (setQuit a)) := wr setQuit_iff () (sqW "/") (by decide +kernel)
theorem setQuit_wrong3 : ¬UnitL SetQuitAt (fun a => noSet "exit" (setQuit a)) := wr setQuit_iff () (sqW "/") (by decide +kernel)
/-- exit has the name quit. -/
theorem setQuit_wrong4 : ¬UnitL SetQuitAt (fun a => reArg "_sitebuiltins.Quitter" (fun l => st "quit" :: l.drop 1) (setQuit a)) := wr setQuit_iff () (sqW "/") (by decide +kernel)
def scW (d : A) (f : A := txt "/f/os.py") : World := slW [("_stdlib_dir", d), ("__file__", f), ("pardir", txt ".."), ("curdir", txt ".")] [("os.path.join", [o 5]), ("os.path.dirname", [txt "/f"])]
/-- The directory of os is not asked for. -/
theorem setCopyright_wrong1 : ¬UnitL SetCopyrightAt (fun a => seenAs "__file__" (oops "AttributeError") (setCopyright a)) := wr setCopyright_iff () (scW ok) (by decide +kernel)
/-- credits is not set. -/
theorem setCopyright_wrong2 : ¬UnitL SetCopyrightAt (fun a => noSet "credits" (setCopyright a)) := wr setCopyright_iff () (scW ok) (by decide +kernel)
/-- The files are looked for without a directory, too. -/
theorem setCopyright_wrong3 : ¬UnitL SetCopyrightAt (fun a => altered (renamed "_sitebuiltins._Printer" fun c => { c with args := c.args.take 2 }) (setCopyright a)) := wr setCopyright_iff () (scW (txt "/l")) (by decide +kernel)
/-- A missing _stdlib_dir is an error. -/
theorem setCopyright_wrong4 : ¬UnitL SetCopyrightAt (fun a => do let r ← setCopyright a; let _ ← readP sysV "_stdlib_dir"; return r) := wr setCopyright_iff () (scW (oops "AttributeError")) (by decide +kernel)
/-- The address is another one. -/
theorem setCopyright_wrong5 : ¬UnitL SetCopyrightAt (fun a => altered (fun c => if c.args.take 1 = [st "license"] then { c with args := st "license" :: st "See https://www.python.org/license/" :: c.args.drop 2 } else c) (setCopyright a)) := wr setCopyright_iff () (scW ok) (by decide +kernel)
/-- One list is in the place of the files and of the directories. -/
theorem setCopyright_wrong6 : ¬UnitL SetCopyrightAt (fun a => altered (renamed "_sitebuiltins._Printer" fun c => match c.args with | [n, t, f, _] => { c with args := [n, t, f, f] } | _ => c) (setCopyright a)) := wr setCopyright_iff () (slW [("_stdlib_dir", ok), ("__file__", oops "AttributeError")]) (by decide +kernel)
def shW (a : A := o 5) : World := slW [] [("_sitebuiltins._Helper", [a])]
theorem setHelper_wrong1 : ¬UnitL SetHelperAt (fun a => noSet "help" (setHelper a)) := wr setHelper_iff () shW (by decide +kernel)
/-- The class and no object of it -/
theorem setHelper_wrong2 : ¬UnitL SetHelperAt (fun a => setAs "help" (cls "_Helper") (setHelper a)) := wr setHelper_iff () shW (by decide +kernel)
theorem setHelper_wrong3 : ¬UnitL SetHelperAt (fun a => passes "OSError" (setHelper a)) := wr setHelper_iff () (shW ose) (by decide +kernel)
def hfW (ign : A) (h : A) : World := slW [("flags", o 9), ("ignore_environment", ign)] [("os.environ.get", [h]), ("os.path.expanduser", [txt "/h"]), ("os.path.join", [o 5])]
/-- The variable counts under -E, an empty one counts, and the file has another name. -/
theorem history_wrong1 : ¬UnitL HistoryFileAt (fun a => seenAs "ignore_environment" no (historyFile a)) := wr historyFile_iff () (hfW yes (txt "/x")) (by decide +kernel)
theorem history_wrong2 : ¬UnitL HistoryFileAt (fun a => do let h ← call "os.environ.get" [st "PYTHON_HISTORY"]; if h = .none then historyFile a else return h) := wr historyFile_iff () (hfW no (txt "")) (by decide +kernel)
theorem history_wrong3 : ¬UnitL HistoryFileAt (fun a => reArg "os.path.join" (fun l => l.take 1 ++ [st ".pyhistory"]) (historyFile a)) := wr historyFile_iff () (hfW no ok) (by decide +kernel)
/-- The function is called and not kept, None is kept, or nothing. -/
theorem enableRl_wrong1 : ¬UnitL EnableRlAt (fun _ => do let _ ← call "register_readline"; return .none) := wr enableRl_iff () (slW []) (by decide +kernel)
theorem enableRl_wrong2 : ¬UnitL EnableRlAt (fun a => setAs "__interactivehook__" .none (enableRl a)) := wr enableRl_iff () (slW []) (by decide +kernel)
theorem enableRl_wrong3 : ¬UnitL EnableRlAt (fun a => noSet "__interactivehook__" (enableRl a)) := wr enableRl_iff () (slW []) (by decide +kernel)
def cuW (e : A) (name : A) (v : A := no) : World := slW [("flags", o 9), ("verbose", v), ("stderr", o 8), ("excepthook", o 7)] [("import", [e]), ("exc.name", [name]), ("sys.exc_info", [tuple [.int 1, .int 2, .int 3]])]
def lacks (n : String) : A := oops "ImportError" [] ("No module named '" ++ n ++ "'")
/-- For both modules: an ImportError of another module is passed over; a module that is missing is reported; the traceback comes always; an exception that is no Exception is held back. -/
theorem custom_wrong1 : ¬UnitL (CustomAt "sitecustomize") (fun a => heard "exc.name" (txt "sitecustomize") (custom "sitecustomize" a)) ∧ ¬UnitL (CustomAt "usercustomize") (fun a => heard "exc.name" (txt "usercustomize") (custom "usercustomize" a)) :=
  ⟨wr custom_iff () (cuW (lacks "x") (txt "x")) (by decide +kernel), wr custom_iff () (cuW (lacks "x") (txt "x")) (by decide +kernel)⟩
theorem custom_wrong2 : ¬UnitL (CustomAt "sitecustomize") (fun a => heard "exc.name" (txt "x") (custom "sitecustomize" a)) ∧ ¬UnitL (CustomAt "usercustomize") (fun a => heard "exc.name" (txt "x") (custom "usercustomize" a)) :=
  ⟨wr custom_iff () (cuW (lacks "sitecustomize") (txt "sitecustomize")) (by decide +kernel), wr custom_iff () (cuW (lacks "usercustomize") (txt "usercustomize")) (by decide +kernel)⟩
theorem custom_wrong3 : ¬UnitL (CustomAt "sitecustomize") (fun a => seenAs "verbose" yes (custom "sitecustomize" a)) ∧ ¬UnitL (CustomAt "usercustomize") (fun a => seenAs "verbose" yes (custom "usercustomize" a)) :=
  ⟨wr custom_iff () (cuW ose ok) (by decide +kernel), wr custom_iff () (cuW ose ok) (by decide +kernel)⟩
theorem custom_wrong4 : ¬UnitL (CustomAt "sitecustomize") (fun a => passes "SystemExit" (custom "sitecustomize" a)) ∧ ¬UnitL (CustomAt "usercustomize") (fun a => passes "SystemExit" (custom "usercustomize" a)) :=
  ⟨wr custom_iff () (cuW (.error ⟨[cs "SystemExit", cs "BaseException", cs "object"], cs "1"⟩) ok) (by decide +kernel), wr custom_iff () (cuW (.error ⟨[cs "SystemExit", cs "BaseException", cs "object"], cs "1"⟩) ok) (by decide +kernel)⟩
/-- The message names the other module. -/
theorem custom_wrong5 : ¬UnitL (CustomAt "sitecustomize") (fun _ => tryX (tryImport "sitecustomize") ["Exception"] (reported "usercustomize")) ∧ ¬UnitL (CustomAt "usercustomize") (fun _ => tryX (tryImport "usercustomize") ["Exception"] (reported "sitecustomize")) :=
  ⟨wr custom_iff () (cuW ose ok) (by decide +kernel), wr custom_iff () (cuW ose ok) (by decide +kernel)⟩

/-- What the hook gets is asked for behind the handler, or the hook is called there: no exception is being handled then. -/
theorem custom_wrong6 : ¬UnitL (CustomAt "sitecustomize") (fun a => altered (renamed "sys.exc_info" fun c => { c with kw := [] }) (custom "sitecustomize" a)) ∧ ¬UnitL (CustomAt "usercustomize") (fun a => altered (renamed "sys.exc_info" fun c => { c with kw := [] }) (custom "usercustomize" a)) :=
  ⟨wr custom_iff () (cuW ose ok yes) (by decide +kernel), wr custom_iff () (cuW ose ok yes) (by decide +kernel)⟩
theorem custom_wrong7 : ¬UnitL (CustomAt "sitecustomize") (fun a => altered (renamed "()" fun c => { c with kw := [] }) (custom "sitecustomize" a)) ∧ ¬UnitL (CustomAt "usercustomize") (fun a => altered (renamed "()" fun c => { c with kw := [] }) (custom "usercustomize" a)) :=
  ⟨wr custom_iff () (cuW ose ok yes) (by decide +kernel), wr custom_iff () (cuW ose ok yes) (by decide +kernel)⟩
/-- The hook is told the exception that import raised, where the reading of its name raised another one. -/
theorem custom_wrong8 : ¬UnitL (CustomAt "sitecustomize") (fun _ => tryX (tryImport "sitecustomize") ["Exception"] fun _ => reported "sitecustomize" (builtinX "ImportError" [] (cs "No module named 'x'"))) ∧ ¬UnitL (CustomAt "usercustomize") (fun _ => tryX (tryImport "usercustomize") ["Exception"] fun _ => reported "usercustomize" (builtinX "ImportError" [] (cs "No module named 'x'"))) :=
  ⟨wr custom_iff () (cuW (lacks "x") ose yes) (by decide +kernel), wr custom_iff () (cuW (lacks "x") ose yes) (by decide +kernel)⟩

def SiteTellHere : Prop := TraceL traceM ∧ PrintErrorL printError ∧ WarnL warnM ∧ WarnFutureL warnFuture ∧ MakepathL makepath
theorem siteTellHere : SiteTellHere := ⟨obeys fun _ _ _ _ => trace_iff, obeys fun _ _ _ _ => printError_iff, obeys fun _ _ _ _ => warn_iff, obeys fun _ _ _ _ => warnFuture_iff, obeys fun _ _ _ _ => makepath_iff⟩
def SiteStateHere : Prop := StateInitL stateInit ∧ StateAddL stateAdd ∧ StateUserL stateUser ∧ StateSitesL stateSites ∧ ProcessL processM ∧ AddpackageL addpackage ∧ AddsitedirL addsitedir ∧ AddUserL addUser ∧ AddSitesL addSites ∧ VenvL venvM
theorem siteStateHere : SiteStateHere := ⟨obeys fun _ _ _ _ => stateInit_iff, obeys fun _ _ _ _ => stateAdd_iff, obeys fun _ _ _ _ => stateUser_iff, obeys fun _ _ _ _ => stateSites_iff, obeys fun _ _ _ _ => process_iff, obeys fun _ _ _ _ => addpackage_iff, obeys fun _ _ _ _ => addsitedir_iff, obeys fun _ _ _ _ => batch_iff, obeys fun _ _ _ _ => addSites_iff, obeys fun _ _ _ _ => venv_iff⟩
def SiteUserHere : Prop := EnableUserL enableUser ∧ ImplL implM ∧ FindBaseL findBase ∧ GetPathL getPath ∧ UserBaseL userBase ∧ UserSiteL userSite ∧ GetSitesL getSites
theorem siteUserHere : SiteUserHere := ⟨obeys fun _ _ _ _ => enableUser_iff, obeys fun _ _ _ _ => Iff.rfl, obeys fun _ _ _ _ => findBase_iff, obeys fun _ _ _ _ => getPath_iff, obeys fun _ _ _ _ => userBase_iff, obeys fun _ _ _ _ => userSite_iff, obeys fun _ _ _ _ => getSites_iff⟩
def SiteBuiltinsHere : Prop := UnitL SetQuitAt setQuit ∧ UnitL SetCopyrightAt setCopyright ∧ UnitL SetHelperAt setHelper ∧ UnitL HistoryFileAt historyFile ∧ UnitL EnableRlAt enableRl ∧ UnitL (CustomAt "sitecustomize") (custom "sitecustomize") ∧ UnitL (CustomAt "usercustomize") (custom "usercustomize")
theorem siteBuiltinsHere : SiteBuiltinsHere := ⟨obeys fun _ _ _ _ => setQuit_iff, obeys fun _ _ _ _ => setCopyright_iff, obeys fun _ _ _ _ => setHelper_iff, obeys fun _ _ _ _ => historyFile_iff, obeys fun _ _ _ _ => enableRl_iff, obeys fun _ _ _ _ => custom_iff, obeys fun _ _ _ _ => custom_iff⟩
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
