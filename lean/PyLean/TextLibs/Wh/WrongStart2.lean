import PyLean.TextLibs.Wh.WrongStart

/-! Lib/site.py: the laws of Wh/Start3.lean as statements about a function, and wrong functions that they refuse -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-! ### write_history -/
def WriteHistoryL (p : V × V → M V) : Prop := Obeys WriteHistoryAt p
def whW' (a : A) : World := slW [] [("write_history_file", [a])]
/-- What the comments of the source say: only a file that is not there and one that may not be written are passed over. -/
theorem writeHistory_wrong1 : ¬WriteHistoryL (fun a => do let _ ← tryX (meth a.1 "write_history_file" [a.2]) ["FileNotFoundError", "PermissionError"] fun _ => return .none; return .none) := wr writeHistory_iff (.obj 5, st "/h") (whW' ose) (by decide +kernel)
/-- The answer of the module is given. -/
theorem writeHistory_wrong2 : ¬WriteHistoryL (fun a => tryX (meth a.1 "write_history_file" [a.2]) ["OSError", "FileNotFoundError", "PermissionError"] fun _ => return .none) := wr writeHistory_iff (.obj 5, st "/h") (whW' (o 6)) (by decide +kernel)
/-- Any exception is passed over. -/
theorem writeHistory_wrong3 : ¬WriteHistoryL (fun a => passes "Exception" (writeHistory a)) := wr writeHistory_iff (.obj 5, st "/h") (whW' (oops "ValueError")) (by decide +kernel)
/-- The file is that of the module. -/
theorem writeHistory_wrong4 : ¬WriteHistoryL (fun a => giving "write_history_file" (fun _ => []) (writeHistory a)) := wr writeHistory_iff (.obj 5, st "/h") (whW' (o 6)) (by decide +kernel)
/-- Only ENOENT, EACCES, EPERM and EROFS are passed over: an OSError of write_history_file() that is no FileNotFoundError and no PermissionError, and whose text does not begin with the number of EROFS, comes out of write_history(). -/
def OtherErrorsHeard : Prop := ∀ (m h : V) (w : World) (s : S) (e : X) (t : S), meth m "write_history_file" [h] w s = (.error e, t) → e.is "OSError" = true → ¬e.is "FileNotFoundError" = true → ¬e.is "PermissionError" = true → ¬cs "[Errno 30]" <+: e.text → (writeHistory (m, h) w s).1 = .error e
def fullX : X := builtinX "OSError" [] (cs "[Errno 28] No space left on device")
def isNone : Except X V → Bool | .ok .none => true | _ => false
theorem otherErrorsHeard_refuted : ¬OtherErrorsHeard := fun L => by
  have e : meth (.obj 5) "write_history_file" [st "/h"] (whW' (.error fullX)) s0 = (.error fullX, (meth (.obj 5) "write_history_file" [st "/h"] (whW' (.error fullX)) s0).2) := rfl
  have h := congrArg isNone (L (.obj 5) (st "/h") (whW' (.error fullX)) s0 fullX _ e (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  exact absurd h (by decide +kernel)

/-! ### register_readline -/
def RegisterReadlineL (p : Unit → M V) : Prop := Obeys RegisterReadlineAt p
/-- basic: PYTHON_BASIC_REPL; n: the length of the history; h: what read_history_file() gives -/
def readlineW (basic : A := txt "1") (back : String := "readline") (n : Int := 0) (h : A := .ok .none) (ign : A := no) (imp : List A := [o 10, o 11, o 12, o 13, o 14, yes]) : World :=
  slW [("flags", o 5), ("ignore_environment", ign), ("backend", txt back), ("path", lst [st "", st "/a"]), ("name", txt "posix"), ("readline", o 15), ("unix_console", o 16), ("_error", tuple [cls "ValueError"])]
    [("os.getenv", [basic]), ("import", imp), ("get_current_history_length", [int n]), ("gethistoryfile", [txt "/h"]), ("read_history_file", [h])]
/-- The history is never written. -/
theorem registerReadline_wrong1 : ¬RegisterReadlineL (fun _ => skip "register" (registerReadline ())) := wr registerReadline_iff () readlineW (by decide +kernel)
/-- The file is read on top of a history that is there. -/
theorem registerReadline_wrong2 : ¬RegisterReadlineL (fun _ => heard "get_current_history_length" (int 0) (registerReadline ())) := wr registerReadline_iff () (readlineW (txt "1") "readline" 3) (by decide +kernel)
/-- One key for both kinds of readline -/
theorem registerReadline_wrong3 : ¬RegisterReadlineL (fun _ => seenAs "backend" (txt "readline") (registerReadline ())) := wr registerReadline_iff () (readlineW (txt "1") "editline") (by decide +kernel)
/-- Each exception of the reading is passed over. -/
theorem registerReadline_wrong4 : ¬RegisterReadlineL (fun _ => passes "KeyError" (registerReadline ())) := wr registerReadline_iff () (readlineW (txt "1") "readline" 0 (oops "KeyError")) (by decide +kernel)
/-- PYTHON_BASIC_REPL counts for nothing. -/
theorem registerReadline_wrong5 : ¬RegisterReadlineL (fun _ => faked (isFn "os.getenv") (.ok .none) (registerReadline ())) := wr registerReadline_iff () readlineW (by decide +kernel)
/-- It counts under -E, too. -/
theorem registerReadline_wrong6 : ¬RegisterReadlineL (fun _ => seenAs "ignore_environment" no (registerReadline ())) := wr registerReadline_iff () (readlineW (txt "1") "readline" 0 (.ok .none) yes) (by decide +kernel)
/-- sys.path keeps the empty name while _pyrepl is imported. -/
theorem registerReadline_wrong7 : ¬RegisterReadlineL (fun _ => noSet "path" (registerReadline ())) := wr registerReadline_iff () (readlineW (.ok .none)) (by decide +kernel)
/-- A Python without readline is an error. -/
theorem registerReadline_wrong8 : ¬RegisterReadlineL (fun _ => do let _ ← importM "readline"; registerReadline ()) := wr registerReadline_iff () (readlineW (txt "1") "readline" 0 (.ok .none) no [oops "ImportError"]) (by decide +kernel)

/-! ### _venv -/
def VenvStateL (p : V → M V) : Prop := Obeys VenvStateAt p
def cfgW (l : List V) (pre : String := "/v") (plat : String := "linux") : World := slW [("environ", o 5), ("platform", txt plat), ("executable", txt "/v/bin/python"), ("prefix", txt pre), ("exec_prefix", txt "/v"), ("base_prefix", txt "/b"), ("base_exec_prefix", txt "/b")]
  [("os.path.abspath", [txt "/v/bin/python"]), ("os.path.dirname", [txt "/v/bin", txt "/v"]), ("os.path.join", [txt "/v/bin/pyvenv.cfg", txt "/v/pyvenv.cfg"]), ("os.path.isfile", [no, yes]), ("open", [o 6]), ("with", [lst l]), ("in", [yes]), ("[]", [txt "/l/python"])]
def vS : S := gS (.bool true) .none .none (listV [st "/v"])
/-- Without a line about it the packages of the system are left out. -/
theorem venvState_wrong1 : ¬VenvStateL (fun a => heard "with" (lst [st "include-system-site-packages = false"]) (venvState a)) := wg venvState_iff me1 (cfgW [st "x = 1"]) vS (by decide +kernel)
/-- The key and the value have to be in small letters. -/
theorem venvState_wrong2 : ¬VenvStateL (fun a => heard "with" (lst []) (venvState a)) := wg venvState_iff me1 (cfgW [st "Include-System-Site-Packages = FALSE"]) vS (by decide +kernel)
/-- Another sys.prefix is no warning. -/
theorem venvState_wrong3 : ¬VenvStateL (fun a => without "_warn" (venvState a)) := wg venvState_iff me1 (cfgW [] "/x") vS (by decide +kernel)
/-- The prefixes of the base are left out. -/
theorem venvState_wrong4 : ¬VenvStateL (fun a => do let r ← venvState a; set "site.PREFIXES" (listV [st "/v"]); return r) := wg venvState_iff me1 (cfgW []) vS (by decide +kernel)
/-- The launcher of macOS is looked for on each system. -/
theorem venvState_wrong5 : ¬VenvStateL (fun a => seenAs "platform" (txt "darwin") (venvState a)) := wg venvState_iff me1 (cfgW []) vS (by decide +kernel)
/-- home is not kept. -/
theorem venvState_wrong6 : ¬VenvStateL (fun a => heard "with" (lst []) (venvState a)) := wg venvState_iff me1 (cfgW [st "home = /h = i"]) vS (by decide +kernel)
/-- Only the file beside the executable is looked for. -/
theorem venvState_wrong7 : ¬VenvStateL (fun a => faked (isFn "os.path.isfile") no (venvState a)) := wg venvState_iff me1 (cfgW []) vS (by decide +kernel)

/-! ### main -/
def MainL (p : Unit → M V) : Prop := Obeys MainAt p
def mnW (ne : A := no) (iso : A := no) (v : A := .ok .none) : World := slW [("path", lst [st "a"]), ("flags", o 6), ("isolated", iso)] [("!=", [ne]), ("StartupState", [o 5]), ("_venv", [v]), ("check_enableusersite", [yes])]
/-- One step is left out. -/
theorem main_wrong1 : ¬MainL (fun _ => without "setquit" (mainM ())) := wg main_iff () mnW gS (by decide +kernel)
/-- abs_paths() runs always. -/
theorem main_wrong2 : ¬MainL (fun _ => heard "!=" yes (mainM ())) := wg main_iff () mnW gS (by decide +kernel)
/-- What _venv() set ENABLE_USER_SITE to is asked anew. -/
theorem main_wrong3 : ¬MainL (fun _ => do set "site.ENABLE_USER_SITE" .none; mainM ()) := wg main_iff () mnW (gS (.bool false)) (by decide +kernel)
/-- The completer is set up under -I, too. -/
theorem main_wrong4 : ¬MainL (fun _ => seenAs "isolated" no (mainM ())) := wg main_iff () (mnW no yes) gS (by decide +kernel)
/-- usercustomize is imported although the user's site is disabled. -/
theorem main_wrong5 : ¬MainL (fun _ => do let r ← mainM (); let _ ← call "execusercustomize"; return r) := wg main_iff () mnW (gS (.bool false)) (by decide +kernel)
/-- An error of a step is lost. -/
theorem main_wrong6 : ¬MainL (fun _ => passes "OSError" (mainM ())) := wg main_iff () (mnW no no ose) gS (by decide +kernel)

/-! ### _script, and its inner function exists -/
def ScriptMainL (p : Kinds → M V) : Prop := Obeys ScriptMainAt p
def scW' (l : List V) (d : A := yes) : World := slW [("argv", lst (st "s" :: l)), ("pathsep", txt ":"), ("path", lst [st "/a"])] [("getuserbase", [txt "/b"]), ("getusersitepackages", [txt "/u"]), ("os.path.isdir", [d]), ("textwrap.dedent", [txt "help"]), ("sys.exit", [oops "SystemExit"])]
def scS (e : V) : S := gS e (st "/b") (st "/u")
def exitAs (n : Int) (m : M V) : M V := reArg "sys.exit" (fun _ => [.int n]) m
/-- The codes for a user site that is disabled: by the user, and for security -/
theorem script_wrong1 : ¬ScriptMainL (fun k => exitAs 2 (scriptMain k)) := wg scriptMain_iff k0 (scW' [st "--user-base"]) (scS (.bool false)) (by decide +kernel)
theorem script_wrong2 : ¬ScriptMainL (fun k => exitAs 1 (scriptMain k)) := wg scriptMain_iff k0 (scW' [st "--user-base"]) (scS .none) (by decide +kernel)
theorem script_wrong3 : ¬ScriptMainL (fun k => exitAs 1 (scriptMain k)) := wg scriptMain_iff k0 (scW' [st "--user-base"]) (scS (.bool true)) (by decide +kernel)
/-- An option that is not known ends with 0. -/
theorem script_wrong4 : ¬ScriptMainL (fun k => exitAs 0 (scriptMain k)) := wg scriptMain_iff k0 (scW' [st "--help"]) (scS (.bool true)) (by decide +kernel)
/-- The two are separated by a comma. -/
theorem script_wrong5 : ¬ScriptMainL (fun k => seenAs "pathsep" (txt ",") (scriptMain k)) := wg scriptMain_iff k0 (scW' [st "--user-site", st "--user-base"]) (scS (.bool true)) (by decide +kernel)
/-- Their order is that of the arguments. -/
theorem script_wrong6 : ¬ScriptMainL (fun k => reArg "print" (fun _ => [st "/u:/b"]) (scriptMain k)) := wg scriptMain_iff k0 (scW' [st "--user-site", st "--user-base"]) (scS (.bool true)) (by decide +kernel)
/-- A directory that is not there is shown as one that is. -/
theorem script_wrong7 : ¬ScriptMainL (fun k => faked (isFn "os.path.isdir") yes (scriptMain k)) := wg scriptMain_iff k0 (scW' [] no) (scS (.bool true)) (by decide +kernel)
def existsV (v : V) : M V := do let t ← existsM v; return .str t
def ExistsV (v : V) (w : World) (s : S) (y : R V) : Prop := ExistsAt v w s y fun t s => y = (.ok (.str t), s)
theorem existsV_iff {v w s y} : ExistsV v w s y ↔ y = existsV v w s := by unfold ExistsV existsV; rw [bind_run]; exact exists_iff fun _ _ => Iff.rfl
def ExistsL (p : V → M V) : Prop := Obeys ExistsV p
def isW (d : A) : World := slW [] [("os.path.isdir", [d])]
/-- None is asked for, too. -/
theorem exists_wrong1 : ¬ExistsL (fun v => do if (← truthM (← call "os.path.isdir" [v])) = true then return st "exists" else return st "doesn't exist") := wr existsV_iff .none (isW no) (by decide +kernel)
/-- Each path exists. -/
theorem exists_wrong2 : ¬ExistsL (fun v => faked (isFn "os.path.isdir") yes (existsV v)) := wr existsV_iff (st "a") (isW no) (by decide +kernel)
/-- An error of isdir() means that it does not exist. -/
theorem exists_wrong3 : ¬ExistsL (fun v => tryX (existsV v) ["OSError"] fun _ => return st "doesn't exist") := wr existsV_iff (st "a") (isW ose) (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh
