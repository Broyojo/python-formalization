import PyLean.TextLibs.Mf.Report
import PyLean.TextLibs.Mf.WrongScan

/-! Lib/modulefinder.py: wrong functions that the laws of Mf/Report.lean refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- A list of texts -/
def ls (l : List String) : A := lst (l.map st)
def pairOf (a b : String) : V := V.list [st a, st b]

/-! ### any_missing_maybe -/
def AnyMaybeL (p : V → M V) : Prop := Obeys AnyMaybeAt p
def bnW (names : List String) (excl : List String := []) (pkg : A := o 4) (ins : List A := [no, no]) (star : A := no) : World :=
  slW [("badmodules", o 2), ("excludes", ls excl), ("modules", o 3), ("globalnames", o 5), ("starimports", star)] [("iter", [ls names]), ("get", [pkg]), ("[]", [o 6]), ("in", ins)]
/-- self.excludes is not looked at. -/
theorem anyMaybe_wrong1 : ¬AnyMaybeL (fun a => seenAs "excludes" (ls []) (anyMaybe a)) := wr anyMaybe_iff me1 (bnW ["a"] ["a"]) (by decide +kernel)
/-- The two lists are given in the other order. -/
theorem anyMaybe_wrong2 : ¬AnyMaybeL (fun a => onAnswer (fun v => match v.members with | some [a, b] => V.list [b, a] | _ => v) (anyMaybe a)) := wr anyMaybe_iff me1 (bnW ["a"]) (by decide +kernel)
/-- The names are not put in order. -/
theorem anyMaybe_wrong3 : ¬AnyMaybeL (fun a => do let r ← Tm.eachM (placeOf a) (← iterM (← readP a "badmodules")); return V.list [← newM 0 (V.list ((picked true r).map .str)), ← newM 1 (V.list ((picked false r).map .str))]) := wr anyMaybe_iff me1 (bnW ["b", "a"]) (by decide +kernel)
/-- The name is cut at the first point, as find() would do. -/
theorem anyMaybe_wrong4 : ¬AnyMaybeL (fun a => giving "get" (fun _ => [st "a"]) (anyMaybe a)) := wr anyMaybe_iff me1 (bnW ["a.b.c"]) (by decide +kernel)
/-- A star import of the package is not looked at: the name is missing for sure. -/
theorem anyMaybe_wrong5 : ¬AnyMaybeL (fun a => seenAs "starimports" no (anyMaybe a)) := wr anyMaybe_iff me1 (bnW ["p.x"] (star := yes)) (by decide +kernel)
/-- A global of the package is reported as missing. -/
theorem anyMaybe_wrong6 : ¬AnyMaybeL (fun a => heard "in" no (anyMaybe a)) := wr anyMaybe_iff me1 (bnW ["p.x"] (ins := [no, yes])) (by decide +kernel)
/-- A name without a point is passed over. -/
theorem anyMaybe_wrong7 : ¬AnyMaybeL (fun a => do let r ← Tm.eachM (placeOf a) (← iterM (← readP a "badmodules")); let r := r.filter fun x => match x with | some (_, t) => (46 : Nat) ∈ t | none => true; return V.list [← newM 0 (V.list ((sortNames (picked true r)).map .str)), ← newM 1 (V.list ((sortNames (picked false r)).map .str))]) := wr anyMaybe_iff me1 (bnW ["a"]) (by decide +kernel)

/-! ### report -/
def ReportL (p : V → M V) : Prop := Obeys ReportAt p
def rpW (mods : List String) (miss maybe : List String := []) (path : A := .ok .none) (file : A := txt "/a.py") (by_ : List String := ["b", "a"]) : World :=
  slW [("modules", o 2), ("badmodules", o 3), ("__path__", path), ("__file__", file)] [("keys", [ls mods, ls by_, ls by_]), ("[]", [o 4]), ("any_missing_maybe", [.ok (V.list [listV (miss.map st), listV (maybe.map st)])])]
def heads : M Unit := do let _ ← call "print"; let _ ← call "print" [st "  Name                      File"]; let _ ← call "print" [st "  ----                      ----"]
/-- The modules are printed as they come. -/
theorem report_wrong1 : ¬ReportL (fun a => do
    heads; let l ← iterM (← meth (← readP a "modules") "keys"); Ut.eachM (reportOne a) l
    let (x, y) ← unpackTwo (← meth a "any_missing_maybe"); badPart a x missHead; badPart a y maybeHead; return .none) := wr report_iff me1 (rpW ["b", "a"]) (by decide +kernel)
/-- A package has the mark of a module. -/
theorem report_wrong2 : ¬ReportL (fun a => seenAs "__path__" (.ok .none) (report a)) := wr report_iff me1 (rpW ["a"] (path := ls ["/p"])) (by decide +kernel)
/-- The column of the names is 20 wide. -/
theorem report_wrong3 : ¬ReportL (fun a => reArg "print" (fun l => match l with | [.str t, f] => [.str (t.take 20), f] | l => l) (report a)) := wr report_iff me1 (rpW ["a"]) (by decide +kernel)
/-- A module without a file has the word None. -/
theorem report_wrong4 : ¬ReportL (fun a => reArg "print" (fun l => match l with | [t, .str []] => [t, .none] | l => l) (report a)) := wr report_iff me1 (rpW ["a"] (file := .ok .none)) (by decide +kernel)
/-- `end=' '` is dropped. -/
theorem report_wrong5 : ¬ReportL (fun a => noKw "print" (report a)) := wr report_iff me1 (rpW ["a"]) (by decide +kernel)
/-- The modules that may be missing are left out. -/
theorem report_wrong6 : ¬ReportL (fun a => do
    heads; let l ← sortedM (← meth (← readP a "modules") "keys"); Ut.eachM (reportOne a) l; let (x, _) ← unpackTwo (← meth a "any_missing_maybe"); badPart a x missHead; return .none) := wr report_iff me1 (rpW [] [] ["p.x"]) (by decide +kernel)
/-- The importers are not in order; or not all of them are named. -/
theorem report_wrong7 : ¬ReportL (fun a => reArg "print" (fun l => match l with | [q, n, i, _] => [q, n, i, st "b, a"] | l => l) (report a)) := wr report_iff me1 (rpW [] ["x"]) (by decide +kernel)
theorem report_wrong8 : ¬ReportL (fun a => reArg "print" (fun l => match l with | [q, n, i, .str t] => [q, n, i, .str (t.take 1)] | l => l) (report a)) := wr report_iff me1 (rpW [] ["x"]) (by decide +kernel)

/-! ### find_all_submodules -/
def FindAllL (p : V × V → M V) : Prop := Obeys FindAllAt p
def faW (names : A := ls ["a.py", "__init__.py", "x.txt"]) (path : A := ls ["/p"]) (ext : List String := [".so"]) : World := slW [("__path__", path), ("EXTENSION_SUFFIXES", ls ext), ("SOURCE_SUFFIXES", ls [".py"]), ("BYTECODE_SUFFIXES", ls [".pyc"])] [("os.listdir", [names])]
/-- __init__ is a submodule. -/
theorem findAll_wrong1 : ¬FindAllL (fun a => onAnswer (fun _ => keysV [cs "a", cs "__init__"]) (findAll a)) := wr findAll_iff (me1, .obj 2) faW (by decide +kernel)
/-- An OSError of os.listdir() is not told; or it ends the search. -/
theorem findAll_wrong2 : ¬FindAllL (fun a => skip "msg" (findAll a)) := wr findAll_iff (me1, .obj 2) (faW (oops "OSError")) (by decide +kernel)
theorem findAll_wrong3 : ¬FindAllL (fun a => skip "msg" (give0 (findAll a))) := wr findAll_iff (me1, .obj 2) (faW (oops "PermissionError" ["OSError"])) (by decide +kernel)
/-- Extension modules are not found. -/
theorem findAll_wrong4 : ¬FindAllL (fun a => seenAs "EXTENSION_SUFFIXES" (ls []) (findAll a)) := wr findAll_iff (me1, .obj 2) (faW (ls ["c.so"])) (by decide +kernel)
/-- The shortest suffix is cut off, not the first one of the list. -/
theorem findAll_wrong5 : ¬FindAllL (fun a => seenAs "EXTENSION_SUFFIXES" (ls [".so", ".abi3.so"]) (findAll a)) := wr findAll_iff (me1, .obj 2) (faW (ls ["c.abi3.so"]) (ext := [".abi3.so", ".so"])) (by decide +kernel)
/-- A module that is no package has no submodules: an empty view, not None. -/
theorem findAll_wrong6 : ¬FindAllL (fun a => onAnswer (fun v => if v = .none then keysV [] else v) (findAll a)) := wr findAll_iff (me1, .obj 2) (faW (path := .ok .none)) (by decide +kernel)
/-- The answer is a list. -/
theorem findAll_wrong7 : ¬FindAllL (fun a => onAnswer (fun v => match v.members with | some [_, l] => l | _ => v) (findAll a)) := wr findAll_iff (me1, .obj 2) faW (by decide +kernel)
/-- A module that has a source and compiled code is there twice. -/
theorem findAll_wrong8 : ¬FindAllL (fun a => onAnswer (fun _ => keysV [cs "a", cs "a"]) (findAll a)) := wr findAll_iff (me1, .obj 2) (faW (ls ["a.py", "a.pyc"])) (by decide +kernel)

/-! ### replace_paths_in_code -/
def ReplacePathsL (p : Kinds × V × V → M V) : Prop := Obeys ReplacePathsAt p
def rcW (pairs : List V := [pairOf "/a" "/b"]) (debug : A := no) (seen : A := no) (code : A := no) : World :=
  slW [("co_filename", txt "/a/x.py"), ("debug", debug), ("replace_paths", lst pairs), ("processed_paths", o 5), ("co_consts", lst [.obj 6, .int 1])] [("os.path.normpath", [txt "/a/x.py"]), ("in", [seen]), ("type", [o 7]), ("isinstance", [code, no]), ("replace_paths_in_code", [o 8]), ("replace", [o 9])]
def rcA : Kinds × V × V := (k0, me1, .obj 2)
/-- Each pair is applied to what the last one gave. -/
theorem replacePaths_wrong1 : ¬ReplacePathsL (fun a => seenAs "replace_paths" (lst [pairOf "/a" "/c"]) (replacePaths a)) := wr replacePaths_iff rcA (rcW [pairOf "/a" "/b", pairOf "/b" "/c"]) (by decide +kernel)
/-- The last pair that fits is taken. -/
theorem replacePaths_wrong2 : ¬ReplacePathsL (fun a => seenAs "replace_paths" (lst [pairOf "/a/x" "/c", pairOf "/a" "/b"]) (replacePaths a)) := wr replacePaths_iff rcA (rcW [pairOf "/a" "/b", pairOf "/a/x" "/c"]) (by decide +kernel)
/-- A file is told again. -/
theorem replacePaths_wrong3 : ¬ReplacePathsL (fun a => heard "in" no (replacePaths a)) := wr replacePaths_iff rcA (rcW (debug := yes) (seen := yes)) (by decide +kernel)
/-- That a file was told is not written down. -/
theorem replacePaths_wrong4 : ¬ReplacePathsL (fun a => skip "append" (replacePaths a)) := wr replacePaths_iff rcA (rcW (debug := yes)) (by decide +kernel)
/-- The code in the constants stays as it is. -/
theorem replacePaths_wrong5 : ¬ReplacePathsL (fun a => heard "isinstance" no (replacePaths a)) := wr replacePaths_iff rcA (rcW (code := yes)) (by decide +kernel)
/-- co_filename is not given to replace(). -/
theorem replacePaths_wrong6 : ¬ReplacePathsL (fun a => altered (fun c => if target c = cs "replace" then { c with kw := c.kw.take 1 } else c) (replacePaths a)) := wr replacePaths_iff rcA rcW (by decide +kernel)
/-- The messages are given without self.debug, or for a changed name only. -/
theorem replacePaths_wrong7 : ¬ReplacePathsL (fun a => seenAs "debug" yes (replacePaths a)) := wr replacePaths_iff rcA rcW (by decide +kernel)
theorem replacePaths_wrong8 : ¬ReplacePathsL (fun a => skip "msgout" (replacePaths a)) := wr replacePaths_iff rcA (rcW [] (debug := yes)) (by decide +kernel)

/-! ### test() -/
def TestL (p : Unit → M V) : Prop := Obeys TestAt p
def teW (opts : List V := []) (args : List String := []) (found : Option A := none) : World :=
  slW [("argv", ls ["p", "-d"]), ("path", ls ["", "/l"]), ("pathsep", txt ":")] [("getopt.getopt", [found.getD (.ok (V.list [listV opts, listV (args.map st)]))]), ("os.path.dirname", [txt "d"]), ("ModuleFinder", [o 9])]
/-- The option p takes no value; or the name of the program is a part of what is parsed. -/
theorem testM_wrong1 : ¬TestL (fun a => reArg "getopt.getopt" (fun l => l.take 1 ++ [st "dmpqx:"]) (testM a)) := wr testM_iff () teW (by decide +kernel)
theorem testM_wrong2 : ¬TestL (fun a => reArg "getopt.getopt" (fun l => newV s0 0 (V.list [st "p", st "-d"]) :: l.drop 1) (testM a)) := wr testM_iff () teW (by decide +kernel)
/-- debug is always 1; or the excluded names are dropped. -/
theorem testM_wrong3 : ¬TestL (fun a => reArg "ModuleFinder" (fun l => l.take 1 ++ .int 1 :: l.drop 2) (testM a)) := wr testM_iff () (teW [pairOf "-d" ""]) (by decide +kernel)
theorem testM_wrong4 : ¬TestL (fun a => reArg "ModuleFinder" (List.take 2) (testM a)) := wr testM_iff () (teW [pairOf "-x" "os"]) (by decide +kernel)
/-- The first entry of the path is not the directory of the script. -/
theorem testM_wrong5 : ¬TestL (fun a => heard "os.path.dirname" (txt "") (testM a)) := wr testM_iff () teW (by decide +kernel)
/-- The value of -p is one directory. -/
theorem testM_wrong6 : ¬TestL (fun a => seenAs "pathsep" (txt ";") (testM a)) := wr testM_iff () (teW [pairOf "-p" "/a:/b"]) (by decide +kernel)
/-- Another script is the default. -/
theorem testM_wrong7 : ¬TestL (fun a => giving "run_script" (fun _ => [st "main.py"]) (testM a)) := wr testM_iff () teW (by decide +kernel)
/-- A wrong option is not told; or its exception leaves. -/
theorem testM_wrong8 : ¬TestL (fun a => without "print" (testM a)) := wr testM_iff () (teW (found := some (oops "GetoptError"))) (by decide +kernel)
theorem testM_wrong9 : ¬TestL (fun a => do let v ← without "print" (testM a); if v = .none then raise (builtinX "GetoptError" [] (cs "x")) else return v) := wr testM_iff () (teW (found := some (oops "GetoptError"))) (by decide +kernel)
/-- `-m` among the arguments is a script; or `p.*` is imported without its names. -/
theorem testM_wrong10 : ¬TestL (fun a => altered (fun c => if c.args = [.obj 9, st "import_hook"] then { c with args := [.obj 9, st "load_file"] } else c) (testM a)) := wr testM_iff () (teW [] ["a.py", "-m", "m"]) (by decide +kernel)
theorem testM_wrong11 : ¬TestL (fun a => giving "import_hook" (List.take 2) (testM a)) := wr testM_iff () (teW [pairOf "-m" ""] ["a.py", "p.*"]) (by decide +kernel)
/-- There is no report; or the finder is not given back. -/
theorem testM_wrong12 : ¬TestL (fun a => skip "report" (testM a)) := wr testM_iff () teW (by decide +kernel)
theorem testM_wrong13 : ¬TestL (fun a => give0 (testM a)) := wr testM_iff () teW (by decide +kernel)

/-! ### A SyntaxError of a name of the from list -/
/-- `_safe_import_hook` lets no SyntaxError of import_hook() out: when no other call raises one, none comes out. -/
def SyntaxHeard : Prop := ∀ (a : V × SafeArgs) (w : World) (s : S), (∀ c t x, (w.run c t).1 = .error x → cs "SyntaxError" ∈ x.mro → target c = cs "import_hook") → ∀ x t, safeHook a w s = (.error x, t) → cs "SyntaxError" ∉ x.mro
/-- `from p import bad`: import_hook('p', caller) is well, and import_hook('p', caller, ['bad']) finds the syntax error. -/
def badW : World := ⟨fun c s => (if target c = cs "import_hook" ∧ c.args.length = 4 then oops "SyntaxError" else if c.fn = cs "getattr" then .ok (V.list (c.args.drop 1)) else if c.fn = cs "in" then no else .ok .none, s.attrs), fun _ _ => ([], none)⟩
def badA : V × SafeArgs := (me1, ⟨st "p", .obj 4, listV [st "bad"], some (.int 0)⟩)
theorem syntaxHeard_refuted : ¬SyntaxHeard := fun L => by
  have r : ∃ x, (safeHook badA badW s0).1 = .error x ∧ cs "SyntaxError" ∈ x.mro := ⟨builtinX "SyntaxError" [] (cs "x"), by decide +kernel, by decide +kernel⟩
  obtain ⟨x, e, m⟩ := r
  refine L badA badW s0 (fun c t x h _ => ?_) x (safeHook badA badW s0).2 (by rw [← e]) m
  by_cases p : target c = cs "import_hook" ∧ c.args.length = 4
  · exact p.1
  · simp only [badW, ite_eq_right p] at h; split at h
    · cases h
    · split at h <;> cases h
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf
