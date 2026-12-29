import PyLean.TextLibs.Ut.LoaderNameWrong
import PyLean.TextLibs.Ut.LoaderDiscover

/-! The laws of _find_test_path, _find_tests and discover, and wrong functions that do not have them -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def fiNs : List String := ["self.errors", "self._loading_packages", "self._top_level_dir", "sys.path"]
def fiS (more : List (String × V) := []) : S := have_ (more ++ [("self.errors", named 0 []), ("self._loading_packages", named 1 [cls "set"]), ("sys.path", named 2 [st "/q"]), ("sys.builtin_module_names", V.list [st "sys"])])
abbrev FArgs := (V × V) × Option V

/-! ### _find_test_path -/
def FindPathL (p : FArgs → M V) : Prop := Obeys (fun a => FindPathAt a.1.1 a.1.2 a.2) p
theorem findPath_law : FindPathL fun a => findPath a.1.1 a.1.2 a.2 := obeys fun _ _ _ _ => findPath_iff
theorem findPath_wrong {p} (n w) (d : look fiNs (p ((st "/p/f", st "t*"), n) w fiS) ≠ look fiNs (findPath (st "/p/f") (st "t*") n w fiS)) : ¬FindPathL p := not_obeys (f := fun a : FArgs => findPath a.1.1 a.1.2 a.2) (fun _ _ _ _ => findPath_iff) fiNs _ w fiS d
/-- A file or a directory; what the import of its module gives, where its file is, and what is there for load_tests -/
def fpW (file : Bool) (module : A) (real : String := "/p/f") (load : A := ok) (match' init : A := yes) : World := ⟨fun c s =>
  (if c.fn = cs "os.path.basename" then .ok (st "f.py") else if c.fn = cs "os.path.isfile" then (if c.args = [st "/p/f"] then .ok (.bool file) else init) else if c.fn = cs "os.path.isdir" then .ok (.bool (!file))
   else if c.fn = cs "os.path.join" then .ok (st "/p/f/__init__.py") else if c.fn = cs "self._match_path" then match' else if c.fn = cs "self._get_name_from_path" then .ok (st "f") else if c.fn = cs "self._get_module_from_name" then module
   else if c.fn = cs "getattr" then (if c.args.drop 1 = [st "load_tests"] then load else .ok (st "/m")) else if c.fn = cs "os.path.abspath" then .ok (st "/m") else if c.fn = cs "os.path.realpath" then .ok (if c.args = [st "/m"] then st real else st "/p/f")
   else if c.fn = cs "os.path.splitext" then .ok (V.list [c.args.headD .none, st ""]) else if c.fn = cs "os.path.dirname" then .ok (st "/d") else if c.fn = cs "self.loadTestsFromModule" then o 8
   else if c.fn = cs "traceback.format_exc" then .ok (st "tb") else o 9, s.attrs), fun _ _ => ([], none)⟩
/-- A module that skips itself is an error. -/
theorem findPath_wrong1 : ¬FindPathL (fun a => altered (renamed "case.skip" fun c => { c with fn := cs "traceback.format_exc" }) (findPath a.1.1 a.1.2 a.2)) := findPath_wrong none (fpW true (.error SK)) (by decide +kernel)
/-- A KeyboardInterrupt of the import goes on; in truth each exception makes a test that fails. -/
theorem findPath_wrong2 : ¬FindPathL (fun a => do let r ← findPath a.1.1 a.1.2 a.2; if (← sf (cs "TestLoader") "errors") = named 0 [] then return r else raise KI) := findPath_wrong none (fpW true (.error KI)) (by decide +kernel)
/-- A module from another place is taken. -/
theorem findPath_wrong3 : ¬FindPathL (fun a => altered (renamed "os.path.realpath" fun c => { c with args := [st "/p/f"] }) (findPath a.1.1 a.1.2 a.2)) := findPath_wrong none (fpW true (o 1) "/other/f") (by decide +kernel)
/-- Only a difference in capital letters makes it another place. -/
theorem findPath_wrong4 : ¬FindPathL (fun a => do let r ← findPath a.1.1 a.1.2 a.2; let _ ← call "os.path.dirname" [st "/P/F"]; return r) := findPath_wrong none (fpW true (o 1) "/P/F") (by decide +kernel)
/-- A package with a load_tests is searched all the same. -/
theorem findPath_wrong5 : ¬FindPathL (fun a => do let r ← pairU (← findPath a.1.1 a.1.2 a.2); return V.list [r.1, .bool true]) := findPath_wrong none (fpW false (o 1) "" (o 2)) (by decide +kernel)
/-- A directory without an __init__.py is a package. -/
theorem findPath_wrong6 : ¬FindPathL (fun a => findPath a.1.1 a.1.2 (some (.bool true))) := findPath_wrong none (fpW false (o 1) "" ok yes no) (by decide +kernel)
/-- The name stays in the set. -/
theorem findPath_wrong7 : ¬FindPathL (fun a => do let r ← findPath a.1.1 a.1.2 a.2; packsAdd (st "f"); return r) := findPath_wrong none (fpW false (o 1)) (by decide +kernel)
/-- The pattern is dropped. -/
theorem findPath_wrong8 : ¬FindPathL (fun a => altered (renamed "self.loadTestsFromModule" fun c => { c with kw := [] }) (findPath a.1.1 a.1.2 a.2)) := findPath_wrong none (fpW true (o 1)) (by decide +kernel)
/-- Which names are those of modules: these are, and those are not. -/
theorem names_yes : ∀ n ∈ ["a.py", "_.py", "TEST_1.PY", "k9.pY", "a.py\n"], ValidName (cs n) := by simp only [validName_iff]; decide +kernel
theorem names_no : ∀ n ∈ ["1a.py", "a b.py", "a.b.py", "a.pyc", ".py", "", "a", "a-b.py", "a.py\n\n"], ¬ValidName (cs n) := by simp only [validName_iff]; decide +kernel

/-! ### _find_tests -/
def FindTestsL (p : FArgs → M V) : Prop := Obeys (fun a => FindTestsAt a.1.1 a.1.2 a.2) p
theorem findTests_law : FindTestsL fun a => findTests a.1.1 a.1.2 a.2 := obeys fun _ _ _ _ => findTests_iff
theorem findTests_wrong {p} (n w s) (d : look fiNs (p ((st "/p", st "t*"), n) w s) ≠ look fiNs (findTests (st "/p") (st "t*") n w s)) : ¬FindTestsL p := not_obeys (f := fun a : FArgs => findTests a.1.1 a.1.2 a.2) (fun _ _ _ _ => findTests_iff) fiNs _ w s d
/-- The name of the directory, what _find_test_path gives, and two files -/
def ftW (name : String) (found : A) (inner : A := .ok (V.list [.obj 5])) : World := by_ [("self._get_name_from_path", .ok (st name)), ("self._find_test_path", found), ("self._find_tests", inner), ("os.listdir", .ok (V.list [st "b", st "a"])), ("os.path.join", .ok (st "/p/x"))]
def pr (t : V) (b : Bool) : A := .ok (V.list [t, .bool b])
/-- As listdir gives them -/
theorem findTests_wrong1 : ¬FindTestsL (fun a => do let _ ← call "self._get_name_from_path" [a.1.1]; let l ← textsAll (← iterM (← call "os.listdir" [a.1.1])); inside a.1.1 a.1.2 l []) := findTests_wrong none (ftW "." (pr .none false)) fiS (by decide +kernel)
/-- The top directory is looked at as a package. -/
theorem findTests_wrong2 : ¬FindTestsL (fun a => do let r ← lookAt a.1.1 a.1.2 (.bool false) []; allOf a.1.1 a.1.2 r.1) := findTests_wrong none (ftW "." (pr .none false)) fiS (by decide +kernel)
/-- The directory of a package with load_tests is searched all the same. -/
theorem findTests_wrong3 : ¬FindTestsL (fun a => do let _ ← call "self._get_name_from_path" [a.1.1]; let r ← lookAt a.1.1 a.1.2 (dflt a.2 (.bool false)) []; allOf a.1.1 a.1.2 r.1) := findTests_wrong none (ftW "a" (pr (.obj 4) false)) fiS (by decide +kernel)
/-- `namespace` is dropped. -/
theorem findTests_wrong4 : ¬FindTestsL (fun a => findTests a.1.1 a.1.2 none) := findTests_wrong (some (.bool true)) (ftW "a" (pr .none false)) fiS (by decide +kernel)
/-- A package whose load_tests is running is looked at again. -/
theorem findTests_wrong5 : ¬FindTestsL (fun a => do setIn "self._loading_packages" (V.list [cls "set"]); findTests a.1.1 a.1.2 a.2) := findTests_wrong none (ftW "a" (pr .none false)) (fiS [("self._loading_packages", named 1 [cls "set", st "a"])]) (by decide +kernel)
/-- What is found in the packages below is lost. -/
theorem findTests_wrong6 : ¬FindTestsL (fun a => altered (renamed "self._find_tests" fun c => { c with fn := cs "None" }) (findTests a.1.1 a.1.2 a.2)) := findTests_wrong none (ftW "." (pr .none true)) fiS (by decide +kernel)
/-- A StopIteration of the file system is the end of the tests. -/
theorem findTests_wrong7 : ¬FindTestsL (fun a => tryX (findBody a.1.1 a.1.2 (dflt a.2 (.bool false))) ["StopIteration"] fun _ => return .nil) := findTests_wrong none (tell [.error (builtinX "StopIteration" [])]) fiS (by decide +kernel)
/-- After an exception below, the name stays in the set. -/
theorem findTests_wrong8 : ¬FindTestsL (fun a => fun w s => match findTests a.1.1 a.1.2 a.2 w s with | (.error e, s) => (.error e, (packsAdd (st ".") w s).2) | r => r) := findTests_wrong none (ftW "." (pr .none true) (.error RT)) fiS (by decide +kernel)

/-! ### discover -/
abbrev DArgs := V × Option V × Option V
def DiscoverL (p : DArgs → M V) : Prop := Obeys (fun a => DiscoverAt a.1 a.2.1 a.2.2) p
theorem discover_law : DiscoverL fun a => discover a.1 a.2.1 a.2.2 := obeys fun _ _ _ _ => discover_iff
theorem discover_wrong {p} (q t w s) (d : look fiNs (p (st "a.b", q, t) w s) ≠ look fiNs (discover (st "a.b") q t w s)) : ¬DiscoverL p := not_obeys (f := fun a : DArgs => discover a.1 a.2.1 a.2.2) (fun _ _ _ _ => discover_iff) fiNs _ w s d
/-- Where things are: the start is a directory or a module, whose file is f -/
def dcW (isdir isfile : A) (f : A := .ok (st "/p/a/b.py")) (imp : A := o 1) (abs : List (String × String) := []) (spec : A := ok) : World := ⟨fun c s =>
  (if c.fn = cs "os.path.abspath" then .ok (match abs.find? fun x => c.args = [st x.1] with | some x => st x.2 | none => c.args.headD .none) else if c.fn = cs "os.path.isdir" then isdir else if c.fn = cs "os.path.isfile" then isfile
   else if c.fn = cs "__import__" then imp else if c.fn = cs "sys.modules.__getitem__" then o 1 else if c.fn = cs "getattr" then (match c.args with | [_, .str n] => if n = cs "__file__" then f else if n = cs "__spec__" then spec else if n = cs "__name__" then .ok (st "a.b") else if n = cs "__path__" then .ok (V.list [st "/x/a/b", st "/top/a/b"]) else o 6 | _ => ok) else if c.fn = cs "bool" then yes
   else if c.fn = cs "os.path.dirname" then .ok (st "/p/a") else if c.fn = cs "self._get_directory_containing_module" then .ok (st "/p") else if c.fn = cs "self._find_tests" then .ok (V.list [.obj 5]) else if c.fn = cs "()" then o 8 else ok, s.attrs), fun _ _ => ([], none)⟩
/-- Another default for the pattern -/
theorem discover_wrong1 : ¬DiscoverL (fun a => discover a.1 (some (dflt a.2.1 (st "*.py"))) a.2.2) := discover_wrong none none (dcW yes yes) fiS (by decide +kernel)
/-- The top directory is dropped. -/
theorem discover_wrong2 : ¬DiscoverL (fun a => discover a.1 a.2.1 none) := discover_wrong none (some (st "/top")) (dcW yes yes) fiS (by decide +kernel)
/-- The top directory of a discover that is still running is not used. -/
theorem discover_wrong3 : ¬DiscoverL (fun a => do let old ← topDir; let r ← discover a.1 a.2.1 (some (dflt a.2.2 a.1)); set "self._top_level_dir" old; return r) := discover_wrong none none (dcW yes yes) (fiS [("self._top_level_dir", st "/old")]) (by decide +kernel)
/-- The top directory of this one stays. -/
theorem discover_wrong4 : ¬DiscoverL (fun a => do let r ← discover a.1 a.2.1 a.2.2; set "self._top_level_dir" (st "a.b"); return r) := discover_wrong none none (dcW yes yes) fiS (by decide +kernel)
/-- sys.path is left as it was. -/
theorem discover_wrong5 : ¬DiscoverL (fun a => do let r ← discover a.1 a.2.1 a.2.2; setIn "sys.path" (V.list [st "/q"]); return r) := discover_wrong none none (dcW yes yes) fiS (by decide +kernel)
/-- A start below the top directory without an __init__.py is searched. -/
theorem discover_wrong6 : ¬DiscoverL (fun a => tryX (discover a.1 a.2.1 a.2.2) ["ImportError"] fun _ => call "self._find_tests" [a.1, dflt a.2.1 (st "test*.py")]) := discover_wrong none (some (st "/top")) (dcW yes no) fiS (by decide +kernel)
/-- A module that cannot be imported is a test that fails. -/
theorem discover_wrong7 : ¬DiscoverL (fun a => tryX (discover a.1 a.2.1 a.2.2) ["ImportError"] fun e => do callV (← suiteC) [V.list [excObj e]]) := discover_wrong none none (dcW no no ok (.error IE)) fiS (by decide +kernel)
/-- The name of the start stays in sys.path. -/
theorem discover_wrong8 : ¬DiscoverL (fun a => do let r ← discover a.1 a.2.1 a.2.2; pathFirst a.1; return r) := discover_wrong none none (dcW no no) fiS (by decide +kernel)
/-- Of a namespace package also the directories outside of the top directory are searched. -/
theorem discover_wrong9 : ¬DiscoverL (fun a => do let _ ← call "self._find_tests" [st "/x/a/b", dflt a.2.1 (st "test*.py")] [(cs "namespace", .bool true)]; discover a.1 a.2.1 a.2.2) := discover_wrong none (some (st "/top")) (dcW no no ok (o 1) [] (o 7)) fiS (by decide +kernel)
def LoaderFindHere : Prop := (FindPathL fun a => findPath a.1.1 a.1.2 a.2) ∧ FindTestsL fun a => findTests a.1.1 a.1.2 a.2
theorem loaderFindHere : LoaderFindHere := ⟨findPath_law, findTests_law⟩
def LoaderDiscoverHere : Prop := DiscoverL fun a => discover a.1 a.2.1 a.2.2
theorem loaderDiscoverHere : LoaderDiscoverHere := discover_law
end PyLean.TextLibs.Pdb.Out.Dt.Ut
