import PyLean.TextLibs.Wh.Start3

/-! Lib/site.py: the laws of Wh/Start.lean and Wh/Start2.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

def lst (l : List V) : A := .ok (listV l)
/-- An exception that `except Exception` takes -/
def bad' (c : String := "KeyError") : A := oops c ["Exception"]

/-! ### abs_paths -/
def AbsPathsL (p : Kinds → M V) : Prop := Obeys AbsPathsAt p
def apW (n : String) (a : A := txt "/a") : World := slW [("__module__", txt n)] [("set", [lst [.obj 2]]), ("os.path.abspath", [a])]
/-- The modules of _frozen_importlib_external are passed over. -/
theorem absPaths_wrong1 : ¬AbsPathsL (fun k => seenAs "__module__" (txt "zipimport") (absPaths k)) := wr absPaths_iff k0 (apW "_frozen_importlib_external") (by decide +kernel)
/-- Each module is changed. -/
theorem absPaths_wrong2 : ¬AbsPathsL (fun k => seenAs "__module__" (txt "_frozen_importlib") (absPaths k)) := wr absPaths_iff k0 (apW "zipimport") (by decide +kernel)
/-- An OSError of abspath() goes on. -/
theorem absPaths_wrong3 : ¬AbsPathsL (fun _ => do
    let v ← meth (← readP sysV "modules") "values"; let l ← iterM (← call "set" [v])
    Ut.eachM (fun m => do let _ ← readP (← readP m "__loader__") "__module__"; let _ ← setV m "__file__" (← call "os.path.abspath" [← readP m "__file__"]); return ()) l; return .none) := wr absPaths_iff k0 (apW "_frozen_importlib" ose) (by decide +kernel)
/-- __file__ stays as it is. -/
theorem absPaths_wrong4 : ¬AbsPathsL (fun k => noSet "__file__" (absPaths k)) := wr absPaths_iff k0 (apW "_frozen_importlib") (by decide +kernel)

/-! ### removeduppaths, _init_pathinfo -/
def RemoveDupsL (p : Kinds → M V) : Prop := Obeys RemoveDupsAt p
/-- Two directories with one normal form -/
def dupW : World := slW [("path", lst [st "a", st "b"])] [("makepath", [tuple [st "/A", st "/a"], tuple [st "/B", st "/a"]])]
def allDirs : List V → M (List V × List V) | [] => return ([], []) | v :: l => do let (d, c) ← dirOf [v]; let (x, y) ← allDirs l; return (d :: x, c :: y)
/-- What comes twice stays. -/
theorem removeDups_wrong1 : ¬RemoveDupsL (fun _ => do let (o, c) ← allDirs (← iterM (← readP sysV "path")); let _ ← call "[]=" [← readP sysV "path", cls "slice(None, None, None)", ← newM 0 (V.list o)]; newM 0 (setOf c)) := wr removeDups_iff k0 dupW (by decide +kernel)
/-- sys.path is another list then. -/
theorem removeDups_wrong2 : ¬RemoveDupsL (fun k => altered (renamed "[]=" fun c => { c with fn := cs "setattr", args := [sysV, st "path", c.args.getD 2 .none] }) (removeDups k)) := wr removeDups_iff k0 dupW (by decide +kernel)
/-- The set is not given. -/
theorem removeDups_wrong3 : ¬RemoveDupsL (fun k => give0 (removeDups k)) := wr removeDups_iff k0 dupW (by decide +kernel)
/-- The normal forms are put into sys.path. -/
theorem removeDups_wrong4 : ¬RemoveDupsL (fun k => faked (isFn "makepath") (tuple [st "/a", st "/a"]) (removeDups k)) := wr removeDups_iff k0 dupW (by decide +kernel)
def InitInfoL (p : Kinds → M V) : Prop := Obeys InitInfoAt p
def infoW (e : A := yes) : World := slW [("path", lst [st "a"])] [("makepath", [tuple [st "/A", st "/a"]]), ("os.path.exists", [e])]
/-- A path that is not there is in the set. -/
theorem initInfo_wrong1 : ¬InitInfoL (fun k => faked (isFn "os.path.exists") yes (initInfo k)) := wr initInfo_iff k0 (infoW no) (by decide +kernel)
/-- The set has the directories as they are written. -/
theorem initInfo_wrong2 : ¬InitInfoL (fun k => faked (isFn "makepath") (tuple [st "/A", st "/A"]) (initInfo k)) := wr initInfo_iff k0 infoW (by decide +kernel)
/-- A TypeError, as for a path that is no path, goes on. -/
theorem initInfo_wrong3 : ¬InitInfoL (fun k => do Ut.eachM (fun v => do let _ ← call "os.path.exists" [v]; return ()) (← iterM (← readP sysV "path")); initInfo k) := wr initInfo_iff k0 (infoW (oops "TypeError")) (by decide +kernel)
/-- Any error is passed over. -/
theorem initInfo_wrong4 : ¬InitInfoL (fun k => tryX (initInfo k) ["OSError"] fun _ => newM 0 (setOf [])) := wr initInfo_iff k0 (infoW ose) (by decide +kernel)

/-! ### _read_pthstart_file -/
def ReadStartL (p : V × V × V → M V) : Prop := Obeys ReadStartAt p
def noUtf : A := oops "UnicodeDecodeError" ["ValueError"]
def rsW (fl at_ : Int := 0) (l : A := o 5) (d : List A := [txt "a\nb"]) : World := slW [("st_flags", int fl), ("st_file_attributes", int at_)]
  [("os.path.join", [txt "/a/x.pth"]), ("os.lstat", [l]), ("io.open_code", [o 6]), ("with", [o 7]), ("read", [.ok (rawV "bytes" (cs "z"))]), ("bytes.decode", d), ("locale.getencoding", [txt "latin-1"])]
def rsA : V × V × V := (st "/a", st "x.pth", st ".pth")
/-- A hidden file is read: UF_HIDDEN, and FILE_ATTRIBUTE_HIDDEN. -/
theorem readStart_wrong1 : ¬ReadStartL (fun a => seenAs "st_flags" (int 0) (readStart a)) := wr readStart_iff rsA (rsW 32768) (by decide +kernel)
theorem readStart_wrong2 : ¬ReadStartL (fun a => seenAs "st_file_attributes" (int 0) (readStart a)) := wr readStart_iff rsA (rsW 0 2) (by decide +kernel)
/-- A byte order mark stays. -/
theorem readStart_wrong3 : ¬ReadStartL (fun a => reArg "bytes.decode" (fun l => l.take 1 ++ [st "utf-8"]) (readStart a)) := wr readStart_iff rsA rsW (by decide +kernel)
/-- No lines, in the place of None, for a file that cannot be read -/
theorem readStart_wrong4 : ¬ReadStartL (fun a => onAnswer (fun v => match v with | .cons .none l => .cons (listV []) l | v => v) (readStart a)) := wr readStart_iff rsA (rsW 0 0 ose) (by decide +kernel)
/-- The name of the file is not given. -/
theorem readStart_wrong5 : ¬ReadStartL (fun a => onAnswer (fun v => match v with | .cons l _ => l | v => v) (readStart a)) := wr readStart_iff rsA rsW (by decide +kernel)
/-- A .start file is read with the encoding of the locale, too. -/
theorem readStart_wrong6 : ¬ReadStartL (fun a => altered (fun c => if c.args.head? = some (st "Processing .pth file: '/a/x.pth'") then { c with args := [st "Processing .start file: '/a/x.pth'"] } else c) (readStart (a.1, a.2.1, st ".pth"))) := wr readStart_iff (st "/a", st "x.start", st ".start") (rsW 0 0 (o 5) [noUtf, txt "a"]) (by decide +kernel)
/-- An error of the file at the lstat() goes on. -/
theorem readStart_wrong7 : ¬ReadStartL (fun a => do let _ ← call "os.lstat" [← call "os.path.join" [a.1, a.2.1]]; readStart a) := wr readStart_iff rsA (rsW 0 0 ose) (by decide +kernel)

/-! ### _addsitedir, _record_sitedir -/
def AddDirL (p : V × V × V → M V) : Prop := Obeys AddDirAt p
def adirW (r : A := txt "/s") (l : A := lst [st "b.start", st ".h.pth", st "a.pth"]) : World := slW [] [("_record_sitedir", [r]), ("os.listdir", [l]), ("sorted", [lst [st "a.pth"], lst [st "b.start"]])]
def adirA : V × V × V := (me1, st "s", .bool true)
/-- A hidden name is read, too. -/
theorem addDir_wrong1 : ¬AddDirL (fun a => altered (fun c => if c.fn = cs "sorted" ∧ c.args = [V.list [st "a.pth"]] then { c with args := [V.list [st ".h.pth", st "a.pth"]] } else c) (addDir a)) := wr addDir_iff adirA adirW (by decide +kernel)
/-- The .start files come first. -/
theorem addDir_wrong2 : ¬AddDirL (fun a => do
    let r ← methK a.1 "_record_sitedir" [a.2.1] [(cs "process_known_sitedirs", a.2.2)]; let l ← call "os.listdir" [r]
    readKind a.1 r l ".start" "_read_start_file"; readKind a.1 r l ".pth" "_read_pth_file"; return .none) := wr addDir_iff adirA adirW (by decide +kernel)
/-- process_known_sitedirs is dropped. -/
theorem addDir_wrong3 : ¬AddDirL (fun a => noKw "_record_sitedir" (addDir a)) := wr addDir_iff adirA adirW (by decide +kernel)
/-- An OSError of listdir() goes on. -/
theorem addDir_wrong4 : ¬AddDirL (fun a => do
    let r ← methK a.1 "_record_sitedir" [a.2.1] [(cs "process_known_sitedirs", a.2.2)]; let l ← call "os.listdir" [r]
    readKind a.1 r l ".pth" "_read_pth_file"; readKind a.1 r l ".start" "_read_start_file"; return .none) := wr addDir_iff adirA (adirW (txt "/s") ose) (by decide +kernel)
/-- A directory that is known already is listed. -/
theorem addDir_wrong5 : ¬AddDirL (fun a => heard "_record_sitedir" (txt "/s") (addDir a)) := wr addDir_iff adirA (adirW (.ok .none)) (by decide +kernel)
def RecordDirL (p : V × V × Option V → M V) : Prop := Obeys RecordDirAt p
def rcW (l : List A) : World := slW [("_processed_sitedirs", o 5), ("_known_paths", o 6), ("_path_entries", o 7)] [("makepath", [tuple [st "/S", st "/s"]]), ("in", l)]
/-- False as the default -/
theorem recordDir_wrong1 : ¬RecordDirL (fun a => recordDir (a.1, a.2.1, some (dflt a.2.2 (.bool false)))) := wr recordDir_iff (me1, st "s", none) (rcW [no, yes]) (by decide +kernel)
/-- process_known_sitedirs is dropped. -/
theorem recordDir_wrong2 : ¬RecordDirL (fun a => recordDir (a.1, a.2.1, none)) := wr recordDir_iff (me1, st "s", some (.bool false)) (rcW [no, yes]) (by decide +kernel)
/-- The directory itself stands for the file in the entry. -/
theorem recordDir_wrong3 : ¬RecordDirL (fun a => giving "append" (fun _ => [V.list [st "/S", st "/S"]]) (recordDir a)) := wr recordDir_iff (me1, st "s", none) (rcW [no]) (by decide +kernel)
/-- It is not noted that the directory was read. -/
theorem recordDir_wrong4 : ¬RecordDirL (fun a => skip "add" (recordDir a)) := wr recordDir_iff (me1, st "s", none) (rcW [no]) (by decide +kernel)
/-- The directory is read once more. -/
theorem recordDir_wrong5 : ¬RecordDirL (fun a => heard "in" no (recordDir a)) := wr recordDir_iff (me1, st "s", none) (rcW [yes]) (by decide +kernel)

/-! ### _read_pth_file, _read_start_file -/
def ReadPthL (p : V × V × V → M V) : Prop := Obeys ReadPthAt p
def rpA : V × V × V := (me1, st "/s", st "x.pth")
def rpW (l : List V) (m : A := tuple [st "/S/l", st "/s/l"]) (i : A := no) : World := slW [("_known_paths", o 6), ("_path_entries", o 7), ("_importexecs", o 8), ("_entrypoints", o 9)] [("_read_pthstart_file", [tuple [listV l, st "/s/x.pth"]]), ("makepath", [m]), ("in", [i]), ("setdefault", [o 4])]
/-- The first line has the number 0. -/
theorem readPth_wrong1 : ¬ReadPthL (fun a => do let (l, file) ← unpackTwo (← call "_read_pthstart_file" [a.2.1, a.2.2, st ".pth"]); numbered (pthLine (a.1, a.2.1) file) 0 (← iterM l); return .none) := wr readPth_iff rpA (rpW [st "l"] (bad' "OSError")) (by decide +kernel)
/-- Comments and empty lines are not counted. -/
theorem readPth_wrong2 : ¬ReadPthL (fun a => faked (isFn "_read_pthstart_file") (tuple [listV [st "l"], st "/s/x.pth"]) (readPth a)) := wr readPth_iff rpA (rpW [st "# c", st " ", st "l"] (bad' "OSError")) (by decide +kernel)
/-- The two versions are the other way round. -/
theorem readPth_wrong3 : ¬ReadPthL (fun a => altered (renamed "_warn_future_us" fun c => { c with kw := [(cs "remove", V.list [.int 3, .int 20])] }) (readPth a)) := wr readPth_iff rpA (rpW [st "import a"]) (by decide +kernel)
/-- The path as it is written is kept as known. -/
theorem readPth_wrong4 : ¬ReadPthL (fun a => giving "add" (fun _ => [st "/S/l"]) (readPth a)) := wr readPth_iff rpA (rpW [st "l"]) (by decide +kernel)
/-- An error of a line is lost. -/
theorem readPth_wrong5 : ¬ReadPthL (fun a => without "_trace" (readPth a)) := wr readPth_iff rpA (rpW [st "l"] (bad' "OSError")) (by decide +kernel)
/-- A path that is known comes in once more. -/
theorem readPth_wrong6 : ¬ReadPthL (fun a => heard "in" no (readPth a)) := wr readPth_iff rpA (rpW [st "l"] (tuple [st "/S/l", st "/s/l"]) yes) (by decide +kernel)
/-- "import" with a tab is taken for a path. -/
theorem readPth_wrong7 : ¬ReadPthL (fun a => faked (isFn "_read_pthstart_file") (tuple [listV [st "importa"], st "/s/x.pth"]) (readPth a)) := wr readPth_iff rpA (rpW [st "import\ta"]) (by decide +kernel)
def ReadStartFileL (p : V × V × V → M V) : Prop := Obeys ReadStartFileAt p
/-- A file without an entry point is not noted; then its .pth file would run its import lines. -/
theorem readStartFile_wrong1 : ¬ReadStartFileL (fun a => do let (l, file) ← unpackTwo (← call "_read_pthstart_file" [a.2.1, a.2.2, st ".start"]); if (← iterM l) = [] then return .none else do let e ← listFor (← readP a.1 "_entrypoints") file; Ut.eachM (startLine e) (← iterM l); return .none) := wr readStartFile_iff rpA (rpW []) (by decide +kernel)
/-- A comment is an entry point. -/
theorem readStartFile_wrong2 : ¬ReadStartFileL (fun a => do let (l, file) ← unpackTwo (← call "_read_pthstart_file" [a.2.1, a.2.2, st ".start"]); let e ← listFor (← readP a.1 "_entrypoints") file; Ut.eachM (fun v => do let _ ← meth e "append" [v]; return ()) (← iterM l); return .none) := wr readStartFile_iff rpA (rpW [st "# c"]) (by decide +kernel)
/-- The blanks around an entry point stay. -/
theorem readStartFile_wrong3 : ¬ReadStartFileL (fun a => giving "append" (fun _ => [st " a:b "]) (readStartFile a)) := wr readStartFile_iff rpA (rpW [st " a:b "]) (by decide +kernel)
/-- The suffix of the other files -/
theorem readStartFile_wrong4 : ¬ReadStartFileL (fun a => reArg "_read_pthstart_file" (fun l => l.take 2 ++ [st ".pth"]) (readStartFile a)) := wr readStartFile_iff rpA (rpW []) (by decide +kernel)

/-! ### _extend_syspath, _exec_imports, _execute_start_entrypoints -/
def ExtendPathL (p : V → M V) : Prop := Obeys ExtendPathAt p
def exW (f : V) (i e : A) : World := slW [("_path_entries", lst [V.list [f, st "/d"]]), ("path", o 5)] [("in", [i]), ("os.path.exists", [e])]
/-- A directory that is not there is added. -/
theorem extendPath_wrong1 : ¬ExtendPathL (fun a => faked (isFn "os.path.exists") yes (extendPath a)) := wr extendPath_iff me1 (exW (st "f") no no) (by decide +kernel)
/-- A directory that is on sys.path is added once more. -/
theorem extendPath_wrong2 : ¬ExtendPathL (fun a => heard "in" no (extendPath a)) := wr extendPath_iff me1 (exW (st "f") yes yes) (by decide +kernel)
/-- Nothing is said about a directory that is not there. -/
theorem extendPath_wrong3 : ¬ExtendPathL (fun a => without "_print_error" (extendPath a)) := wr extendPath_iff me1 (exW (st "f") no no) (by decide +kernel)
/-- A site directory itself, which has no file, is looked for, too. -/
theorem extendPath_wrong4 : ¬ExtendPathL (fun a => do let r ← extendPath a; let _ ← call "os.path.exists" [st "/d"]; return r) := wr extendPath_iff me1 (exW .none no no) (by decide +kernel)
/-- It comes first on sys.path. -/
theorem extendPath_wrong5 : ¬ExtendPathL (fun a => giving "append" (fun l => .int 0 :: l) (extendPath a)) := wr extendPath_iff me1 (exW (st "f") no yes) (by decide +kernel)
def ExecImportsL (p : V → M V) : Prop := Obeys ExecImportsAt p
def eiW (f : String) (i : A) (e : A := .ok .none) : World := slW [("_importexecs", o 5), ("_entrypoints", o 6)] [("items", [lst [V.list [st f, listV [st "import a", st "import b"]]]]), ("os.path.dirname", [txt "/a"]), ("in", [i]), ("exec", [e])]
/-- The lines run although there is a .start file. -/
theorem execImports_wrong1 : ¬ExecImportsL (fun a => heard "in" no (execImports a)) := wr execImports_iff me1 (eiW "/a/x.pth" yes) (by decide +kernel)
/-- An error of a line is lost. -/
theorem execImports_wrong2 : ¬ExecImportsL (fun a => without "_print_error" (execImports a)) := wr execImports_iff me1 (eiW "/a/x.pth" no bad') (by decide +kernel)
/-- The lines cannot see sitedir and fullname. -/
theorem execImports_wrong3 : ¬ExecImportsL (fun a => noKw "exec" (execImports a)) := wr execImports_iff me1 (eiW "/a/x.pth" no) (by decide +kernel)
/-- x.pth and not x.start is looked for. -/
theorem execImports_wrong4 : ¬ExecImportsL (fun a => reArg "in" (fun l => st "/a/x.pth" :: l.drop 1) (execImports a)) := wr execImports_iff me1 (eiW "/a/x.pth" no) (by decide +kernel)
/-- A file with another suffix is passed over. -/
theorem execImports_wrong5 : ¬ExecImportsL (fun a => passes "AssertionError" (execImports a)) := wr execImports_iff me1 (eiW "/a/x.txt" no) (by decide +kernel)
def StartPointsL (p : V → M V) : Prop := Obeys StartPointsAt p
def spW (r : A := o 8) (c : A := .ok .none) : World := slW [("_entrypoints", o 6)] [("items", [lst [V.list [st "/a/x.start", listV [st "a:b", st "c:d"]]]]), ("pkgutil.resolve_name", [r]), ("", [c])]
/-- A name without a colon is taken, too. -/
theorem startPoints_wrong1 : ¬StartPointsL (fun a => noKw "pkgutil.resolve_name" (startPoints a)) := wr startPoints_iff me1 spW (by decide +kernel)
/-- The entry point is imported and not called. -/
theorem startPoints_wrong2 : ¬StartPointsL (fun a => skip "" (startPoints a)) := wr startPoints_iff me1 spW (by decide +kernel)
/-- An error of an entry point is lost. -/
theorem startPoints_wrong3 : ¬StartPointsL (fun a => without "_print_error" (startPoints a)) := wr startPoints_iff me1 (spW (o 8) bad') (by decide +kernel)
/-- One report for a wrong syntax and for a failed import -/
theorem startPoints_wrong4 : ¬StartPointsL (fun a => faked (isFn "pkgutil.resolve_name") (bad' "ImportError") (startPoints a)) := wr startPoints_iff me1 (spW (bad' "ValueError")) (by decide +kernel)
/-- An exception that is no Exception, as SystemExit, is passed over. -/
theorem startPoints_wrong5 : ¬StartPointsL (fun a => passes "SystemExit" (startPoints a)) := wr startPoints_iff me1 (spW (o 8) (.error ⟨[cs "SystemExit", cs "BaseException", cs "object"], []⟩)) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
