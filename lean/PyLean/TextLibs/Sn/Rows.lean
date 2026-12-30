import PyLean.TextLibs.Sn.Spawn
import PyLean.TextLibs.Pf.Rows

/-! The statements of the entries for Lib/multiprocessing/spawn.py, and wrong functions for each row -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sn

open PyLean PyLean.CoreLibs.Cli Cn Ct Rs Rd Pf
open PyLean.TextLibs.Bd (T)

def SpawnLineLaws : Prop := Law SetExecutableAt setExecutable ∧ Law GetExecutableAt getExecutable ∧ Law IsForkingAt isForking ∧ Law FreezeSupportAt freezeSupport ∧ Law GetCommandLineAt getCommandLine
theorem spawnLineLaws : SpawnLineLaws := ⟨fun _ _ _ _ => setExecutable_iff, fun _ _ _ _ => getExecutable_iff, fun _ _ _ _ => isForking_iff, fun _ _ _ _ => freezeSupport_iff, fun _ _ _ _ => getCommandLine_iff⟩
def SpawnDataLaws : Prop := Law CheckMainAt checkMain ∧ Law GetPreparationDataAt getPreparationData
theorem spawnDataLaws : SpawnDataLaws := ⟨fun _ _ _ _ => checkMain_iff, fun _ _ _ _ => getPreparationData_iff⟩
def SpawnChildLaws : Prop := Law SpawnMainAt spawnMain ∧ Law MainFAt mainF ∧ (∀ d w s y, PrepareAt d w s y ↔ Gives (prepare d) w s y)
theorem spawnChildLaws : SpawnChildLaws := ⟨fun _ _ _ _ => spawnMain_iff, fun _ _ _ _ => mainF_iff, fun _ _ _ _ => prepare_iff⟩
def SpawnFixLaws : Prop := Law FixupNameAt fixupName ∧ Law FixupPathAt fixupPath ∧ Law ImportMainAt importMain
theorem spawnFixLaws : SpawnFixLaws := ⟨fun _ _ _ _ => fixupName_iff, fun _ _ _ _ => fixupPath_iff, fun _ _ _ _ => importMain_iff⟩

/-! ### The command line -/
theorem setExecutable_wrong1 : ¬Law SetExecutableAt (fun e => do let _ ← sets (cls "spawn") "_python_exe" e; return .none) := refutedBy setExecutable_iff (st "py") (slW [] [("os.fsencode", [o 5])])
theorem setExecutable_wrong2 : ¬Law SetExecutableAt (fun e => do let v ← fn "os.fsencode" [e]; let _ ← sets (cls "spawn") "_python_exe" v; return .none) := refutedBy setExecutable_iff V.none (slW [])
theorem setExecutable_wrong3 : ¬Law SetExecutableAt (fun e => ns "_python_exe" (setExecutable e)) := refutedBy setExecutable_iff (st "py") (slW [] [("os.fsencode", [o 5])])
theorem getExecutable_wrong1 : ¬Law GetExecutableAt (fun _ => rd (cls "sys") "executable") := refutedBy getExecutable_iff () (slW [("_python_exe", o 5), ("executable", o 6)])
theorem getExecutable_wrong2 : ¬Law GetExecutableAt (fun _ => return .none) := refutedBy getExecutable_iff () (slW [("_python_exe", o 5)])
theorem getExecutable_wrong3 : ¬Law GetExecutableAt (fun a => do let v ← getExecutable a; fn "os.fsdecode" [v]) := refutedBy getExecutable_iff () (slW [("_python_exe", o 5)] [("os.fsdecode", [txt "py"])])
def frk : V := st "--multiprocessing-fork"
theorem isForking_wrong1 : ¬Law IsForkingAt (fun a => do let b ← isForking a; return .bool (b = .bool false)) := refutedBy isForking_iff (V.list [st "p", frk]) (slW [])
/-- The word at another place -/
theorem isForking_wrong2 : ¬Law IsForkingAt (fun a => match kdOf a with | .tup l => return .bool (decide (frk ∈ l)) | _ => isForking a) := refutedBy isForking_iff (V.list [st "p", st "-x", frk]) (slW [])
/-- A line of one word raises. -/
theorem isForking_wrong3 : ¬Law IsForkingAt (fun a => do let x ← lift (memberM a (.int 1)); let b ← lift (eqM x frk); return .bool (b = .bool true)) := refutedBy isForking_iff (V.list [st "p"]) (slW [])
def fzW (l : List String) (i : A := int 5) (m : A := .ok .none) : World := slW [("argv", .ok (V.list (st "p" :: l.map st)))] [("int", [i]), ("spawn_main", [m])]
def fzG : World := fzW ["--multiprocessing-fork", "a=None", "b=5"]
/-- An argument that is None is left out. -/
theorem freeze_wrong1 : ¬Law FreezeSupportAt (fun u => seeA "argv" (.ok (V.list [st "p", frk, st "b=5"])) (freezeSupport u)) := refutedBy freezeSupport_iff () fzG
/-- The numbers are not passed on. -/
theorem freeze_wrong2 : ¬Law FreezeSupportAt (fun u => post (noKw "spawn_main") (freezeSupport u)) := refutedBy freezeSupport_iff () fzG
/-- The program goes on when the child is done. -/
theorem freeze_wrong3 : ¬Law FreezeSupportAt (fun u => sk "sys.exit" (freezeSupport u)) := refutedBy freezeSupport_iff () fzG
/-- The child's work is done in every process. -/
theorem freeze_wrong4 : ¬Law FreezeSupportAt (fun u => seeA "argv" (.ok (V.list [st "p", frk])) (freezeSupport u)) := refutedBy freezeSupport_iff () (fzW [])
/-- An error of int() is passed over. -/
theorem freeze_wrong5 : ¬Law FreezeSupportAt (fun u => passL "ValueError" (freezeSupport u)) := refutedBy freezeSupport_iff () (fzW ["--multiprocessing-fork", "b=x"] (err "ValueError"))
/-- A word with two signs is cut at the first. -/
theorem freeze_wrong6 : ¬Law FreezeSupportAt (fun u => seeA "argv" (.ok (V.list [st "p", frk, st "a=b"])) (freezeSupport u)) := refutedBy freezeSupport_iff () (fzW ["--multiprocessing-fork", "a=b=c"])
def clW (f : A := no) (x : A := .ok (V.dict (V.dict (V.list [st "-E"])))) : World := slW [("frozen", f), ("executable", txt "exe"), ("_python_exe", txt "py")] [("util._args_from_interpreter_flags", [x])]
def clA : Names := [(cs "a", .int 5), (cs "b", .none)]
theorem commandLine_wrong1 : ¬Law GetCommandLineAt (fun a => getCommandLine (a.drop 1)) := refutedBy getCommandLine_iff clA clW
/-- The options of the interpreter are left out. -/
theorem commandLine_wrong2 : ¬Law GetCommandLineAt (fun a => hear "util._args_from_interpreter_flags" (.ok (V.dict (V.dict (V.list [])))) (getCommandLine a)) := refutedBy getCommandLine_iff clA clW
/-- sys.executable is taken, not the one that was set. -/
theorem commandLine_wrong3 : ¬Law GetCommandLineAt (fun a => asA "_python_exe" "executable" (getCommandLine a)) := refutedBy getCommandLine_iff clA clW
/-- A frozen program gets `-c`. -/
theorem commandLine_wrong4 : ¬Law GetCommandLineAt (fun a => seeA "frozen" no (getCommandLine a)) := refutedBy getCommandLine_iff clA (clW yes)
theorem commandLine_wrong5 : ¬Law GetCommandLineAt (fun a => getCommandLine a.reverse) := refutedBy getCommandLine_iff clA (clW yes)
/-- StopIteration leaves the generator expression as it is. -/
theorem commandLine_wrong6 : ¬Law GetCommandLineAt (fun a => do match ← tryL (getCommandLine a) ["RuntimeError"] with | .inl _ => fail (builtinX "StopIteration" [] []) | .inr v => return v) := refutedBy getCommandLine_iff [(cs "a", .obj 5)] (slW [("frozen", no)] [("repr", [err "StopIteration"])])

/-! ### The data for the child -/
def gpW (i : A := no) (p : List V := [st "/a", st "", st ""]) (n : A := .ok .none) (g : A := .ok .none) (f : A := txt "x.py") (c : A := txt "/here") : World :=
  slW [("_inheriting", i), ("_log_to_stderr", no), ("authkey", o 21), ("_logger", g), ("path", .ok (V.dict (V.dict (V.list p)))), ("argv", o 22), ("ORIGINAL_DIR", txt "/o"), ("modules", o 23), ("__spec__", o 24), ("name", n), ("__file__", f)]
    [("process.current_process", [o 20]), ("getEffectiveLevel", [int 10]), ("os.getcwd", [c]), ("get_start_method", [txt "spawn"]), ("[]", [o 25]), ("os.path.isabs", [no]), ("os.path.join", [txt "/o/x.py"]), ("os.path.normpath", [txt "/o/x.py"])]
theorem checkMain_wrong1 : ¬Law CheckMainAt (fun _ => return .none) := refutedBy checkMain_iff () (gpW yes)
theorem checkMain_wrong2 : ¬Law CheckMainAt (fun u => do let _ ← checkMain u; fail (builtinX "RuntimeError" [] (cs "x"))) := refutedBy checkMain_iff () gpW
/-- A process without the attribute is no child: AttributeError does not come out. -/
theorem checkMain_wrong3 : ¬Law CheckMainAt (fun _ => do let p ← fn "process.current_process"; let b ← rd p "_inheriting"; if (← is b) = true then fail (builtinX "RuntimeError" [] (cs "x")) else return .none) := refutedBy checkMain_iff () (gpW (err "AttributeError"))
/-- A child in the making makes data. -/
theorem data_wrong1 : ¬Law GetPreparationDataAt (fun n => seeA "_inheriting" no (getPreparationData n)) := refutedBy getPreparationData_iff (st "P") (gpW yes)
/-- The empty text stays in sys.path. -/
theorem data_wrong2 : ¬Law GetPreparationDataAt (fun n => seeA "path" (.ok (V.dict (V.dict (V.list [st "/a", st "/o", st "/o"])))) (getPreparationData n)) := refutedBy getPreparationData_iff (st "P") gpW
theorem data_wrong3 : ¬Law GetPreparationDataAt (fun n => seeA "path" (.ok (V.dict (V.dict (V.list [st "/a"])))) (getPreparationData n)) := refutedBy getPreparationData_iff (st "P") gpW
/-- The level of the logger is forgotten. -/
theorem data_wrong4 : ¬Law GetPreparationDataAt (fun n => seeA "_logger" (.ok .none) (getPreparationData n)) := refutedBy getPreparationData_iff (st "P") (gpW (g := o 30))
/-- The path of the main module is given although it has a name. -/
theorem data_wrong5 : ¬Law GetPreparationDataAt (fun n => seeA "name" (.ok .none) (getPreparationData n)) := refutedBy getPreparationData_iff (st "P") (gpW (n := txt "m"))
theorem data_wrong6 : ¬Law GetPreparationDataAt (fun n => seeA "__file__" (.ok .none) (getPreparationData n)) := refutedBy getPreparationData_iff (st "P") gpW
theorem data_wrong7 : ¬Law GetPreparationDataAt (fun n => post (noKw "get_start_method") (getPreparationData n)) := refutedBy getPreparationData_iff (st "P") gpW
/-- A folder that is gone is passed over. -/
theorem data_wrong8 : ¬Law GetPreparationDataAt (fun n => passL "FileNotFoundError" (getPreparationData n)) := refutedBy getPreparationData_iff (st "P") (gpW (c := err "FileNotFoundError" ["OSError"]))
/-- A ValueError of the `==` of a member goes on. -/
theorem data_wrong9 : ¬Law GetPreparationDataAt (fun n => do let v ← getPreparationData n; let _ ← fail (α := V) (builtinX "ValueError" [] []); return v) := refutedBy getPreparationData_iff (st "P") (slW [("_inheriting", no), ("path", .ok (V.dict (V.dict (V.list [.obj 40, st ""])))), ("name", txt "m")] [("process.current_process", [o 20]), ("[]", [o 25]), ("==", [err "ValueError"])])

/-! ### The child -/
/-- h: what is in the data; l: what pickle.load() gives; v: a member of the data -/
def chW (h : A := no) (l : List A := [o 31, o 32]) (v : A := txt "mod") (n : A := txt "other") (argv : A := .ok (V.list [st "p", frk])) (r : A := o 34) : World :=
  slW [("argv", argv), ("modules", o 23), ("__spec__", o 24), ("name", n), ("__file__", txt "/x.py"), ("__dict__", o 35)]
    [("in", [h]), ("[]", [v]), ("reduction.pickle.load", l), ("os.fdopen", [o 33]), ("with", [o 33]), ("process.current_process", [o 20]), ("os.dup", [int 9]), ("_bootstrap", [int 3]), ("util.get_logger", [o 36]), ("os.path.basename", [txt "mod"]), ("os.path.splitext", [tuple [st "mod", st ""]]), ("types.ModuleType", [o 37]), ("runpy.run_module", [r]), ("runpy.run_path", [r])]
def smA (t : Option V := some (.int 4)) : V × Option V × Option V := (.int 5, none, t)
theorem spawnMain_wrong1 : ¬Law SpawnMainAt (fun a => spawnMain (a.1, a.2.1, none)) := refutedBy spawnMain_iff smA chW
theorem spawnMain_wrong2 : ¬Law SpawnMainAt (fun a => spawnMain (a.1, a.2.1, some (a.2.2.getD (.int 0)))) := refutedBy spawnMain_iff (smA none) chW
/-- The parent's end is not copied. -/
theorem spawnMain_wrong3 : ¬Law SpawnMainAt (fun a => hear "os.dup" (.ok a.1) (spawnMain a)) := refutedBy spawnMain_iff smA chW
/-- The exit code is dropped. -/
theorem spawnMain_wrong4 : ¬Law SpawnMainAt (fun a => argF "sys.exit" (fun _ => []) (spawnMain a)) := refutedBy spawnMain_iff smA chW
theorem spawnMain_wrong5 : ¬Law SpawnMainAt (fun a => seeA "argv" (.ok (V.list [st "p", frk])) (spawnMain a)) := refutedBy spawnMain_iff smA (chW (argv := .ok (V.list [st "p"])))
def mnA : V × V := (.int 5, .int 9)
/-- The mark stays when the data cannot be read. -/
theorem mainF_wrong1 : ¬Law MainFAt (fun a => sk "delattr" (mainF a)) := refutedBy mainF_iff mnA (chW (l := [err "EOFError"]))
theorem mainF_wrong2 : ¬Law MainFAt (fun a => ns "_inheriting" (mainF a)) := refutedBy mainF_iff mnA chW
theorem mainF_wrong3 : ¬Law MainFAt (fun a => mainF (a.1, .none)) := refutedBy mainF_iff mnA chW
theorem mainF_wrong4 : ¬Law MainFAt (fun a => andV .none (mainF a)) := refutedBy mainF_iff mnA chW
/-- The object that is run is the first one of the pipe. -/
theorem mainF_wrong5 : ¬Law MainFAt (fun a => hear "reduction.pickle.load" (o 31) (mainF a)) := refutedBy mainF_iff mnA chW
def prW : World := chW yes (v := txt "p.__main__")
theorem prepare_wrong1 : ¬Law PrepareAt (fun d => ns "ORIGINAL_DIR" (prepare d)) := refutedBy prepare_iff (.obj 1) prW
theorem prepare_wrong2 : ¬Law PrepareAt (fun d => sk "os.chdir" (prepare d)) := refutedBy prepare_iff (.obj 1) prW
theorem prepare_wrong3 : ¬Law PrepareAt (fun d => post (noKw "set_start_method") (prepare d)) := refutedBy prepare_iff (.obj 1) prW
/-- A key that is missing is asked for. -/
theorem prepare_wrong4 : ¬Law PrepareAt (fun d => hear "in" yes (prepare d)) := refutedBy prepare_iff (.obj 1) chW
theorem prepare_wrong5 : ¬Law PrepareAt (fun d => ns "authkey" (prepare d)) := refutedBy prepare_iff (.obj 1) prW
theorem prepare_wrong6 : ¬Law PrepareAt (fun d => sk "setLevel" (prepare d)) := refutedBy prepare_iff (.obj 1) prW
/-- Both the name and the path are used. -/
theorem prepare_wrong7 : ¬Law PrepareAt (fun d => do let r ← prepare d; prepFile d; return r) := refutedBy prepare_iff (.obj 1) prW

/-! ### The main module -/
theorem fixupName_wrong1 : ¬Law FixupNameAt (fun n => sk "runpy.run_module" (fixupName n)) := refutedBy fixupName_iff (st "mod") (chW (v := o 25))
/-- A package's __main__ is run again. -/
theorem fixupName_wrong2 : ¬Law FixupNameAt (fun n => if n = st "p.__main__" then do let _ ← fixupName n; let c ← fn "[]" [cls "x"]; nameRun c n else fixupName n) := refutedBy fixupName_iff (st "p.__main__") (chW (v := o 25))
/-- The module that is there already is run again. -/
theorem fixupName_wrong3 : ¬Law FixupNameAt (fun n => seeA "name" (txt "other") (fixupName n)) := refutedBy fixupName_iff (st "mod") (chW (v := o 25) (n := txt "mod"))
theorem fixupName_wrong4 : ¬Law FixupNameAt (fun n => post (noKw "runpy.run_module") (fixupName n)) := refutedBy fixupName_iff (st "mod") (chW (v := o 25))
/-- The old main module is let go. -/
theorem fixupName_wrong5 : ¬Law FixupNameAt (fun n => sk "append" (fixupName n)) := refutedBy fixupName_iff (st "mod") (chW (v := o 25))
theorem fixupPath_wrong1 : ¬Law FixupPathAt (fun p => sk "runpy.run_path" (fixupPath p)) := refutedBy fixupPath_iff (st "/m.py") (chW (v := o 25))
/-- ipython is run again. -/
theorem fixupPath_wrong2 : ¬Law FixupPathAt (fun p => hear "os.path.splitext" (tuple [st "mod", st ""]) (fixupPath p)) := refutedBy fixupPath_iff (st "/ipython.py") (slW [("modules", o 23), ("__file__", txt "/x.py"), ("__dict__", o 35)] [("[]", [o 25]), ("os.path.basename", [txt "ipython.py"]), ("os.path.splitext", [tuple [st "ipython", st ".py"]]), ("types.ModuleType", [o 37])])
/-- The file that is the main module already is run again. -/
theorem fixupPath_wrong3 : ¬Law FixupPathAt (fun p => seeA "__file__" (txt "/m.py") (fixupPath p)) := refutedBy fixupPath_iff (st "/x.py") (chW (v := o 25))
theorem fixupPath_wrong4 : ¬Law FixupPathAt (fun p => post (noKw "runpy.run_path") (fixupPath p)) := refutedBy fixupPath_iff (st "/m.py") (chW (v := o 25))
theorem fixupPath_wrong5 : ¬Law FixupPathAt (fun p => passL "OSError" (fixupPath p)) := refutedBy fixupPath_iff (st "/m.py") (chW (v := o 25) (r := ose))
theorem importMain_wrong1 : ¬Law ImportMainAt fixupName := refutedBy importMain_iff (st "/m.py") (chW (v := o 25))
theorem importMain_wrong2 : ¬Law ImportMainAt (fun _ => return .none) := refutedBy importMain_iff (st "/m.py") (chW (v := o 25))
theorem importMain_wrong3 : ¬Law ImportMainAt (fun p => passL "OSError" (importMain p)) := refutedBy importMain_iff (st "/m.py") (chW (v := o 25) (r := ose))
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cs.Sn
