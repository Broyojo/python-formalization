import PyLean.TextLibs.Sc.SchemesWrong

/-! The laws of Sc/Paths.lean for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb

/-! ### The files of the build -/
def MakefileNameLaw (p : M V) : Prop := ∀ w s, MakefileNameAt w s (p w s)
theorem makefileNameLaw : MakefileNameLaw makefileName := fun _ _ => makefileName_iff.2 rfl
theorem mf_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (makefileName w s)) : ¬MakefileNameLaw p := fun L => law_wrong (fun _ _ _ => makefileName_iff) nsc w s dif (L w s)
/-- _PYTHON_PROJECT_BASE is not looked at. -/
theorem mf_wrong1 : ¬MakefileNameLaw (seen "os.environ" (dictV []) makefileName) := mf_wrong (tell []) (envS [("_PYTHON_PROJECT_BASE", "/c")]) (by decide +kernel)
/-- The source tree is not looked at. -/
theorem mf_wrong2 : ¬MakefileNameLaw (seen "_PYTHON_BUILD" (.bool false) makefileName) := mf_wrong (tell []) (state [("_PYTHON_BUILD", .bool true)]) (by decide +kernel)
/-- Without abiflags the version stays. -/
theorem mf_wrong3 : ¬MakefileNameLaw (arg1 "os.path.join" "config-x" "config-3.15-x" makefileName) := mf_wrong (tell []) { sc0 with attrs := fun k => if k = cs "sys.abiflags" then none else sc0.attrs k } (by decide +kernel)
/-- The architecture is left out. -/
theorem mf_wrong4 : ¬MakefileNameLaw (blind (cs "sys.implementation._multiarch") makefileName) := mf_wrong (tell []) sc0 (by decide +kernel)
/-- makefile for Makefile -/
theorem mf_wrong5 : ¬MakefileNameLaw (arg1 "os.path.join" "Makefile" "makefile" makefileName) := mf_wrong (tell []) sc0 (by decide +kernel)
def ImportFromLaw (p : V → V → M V) : Prop := ∀ (a : V) (b : V), ∀ w s, Usual w s → ImportFromAt a b w s (p a b w s)
theorem importFromLaw : ImportFromLaw importFrom := fun _ _ _ _ _ => importFrom_iff.2 rfl
theorem if_wrong {p : V → V → M V} (a : V) (b : V) (w : World) (s : S) (dif : look nsc (p a b w s) ≠ look nsc (importFrom a b w s)) (u : Usual w s := by usual) : ¬ImportFromLaw p := fun L => law_wrong (fun _ _ _ => importFrom_iff) nsc w s dif (L a b w s u)
/-- A module that is there is loaded again. -/
theorem if_wrong1 : ¬ImportFromLaw (fun a b => seen "object 3" (dictV []) (importFrom a b)) := if_wrong (st "/d") (st "m") (tell [okN, okN, .ok (.obj 1), .ok (.obj 2), .ok (.obj 3), okN]) sc0 (by decide +kernel)
/-- The new module is not put into sys.modules. -/
theorem if_wrong2 : ¬ImportFromLaw (fun a b => unsaved "object 3" (importFrom a b)) := if_wrong (st "/d") (st "k") (tell [okN, okN, .ok (.obj 1), .ok (.obj 2), .ok (.obj 3), okN]) sc0 (by decide +kernel)
/-- The module is not run. -/
theorem if_wrong3 : ¬ImportFromLaw (fun a b => without "exec_module" (importFrom a b)) := if_wrong (st "/d") (st "k") (tell [okN, okN, .ok (.obj 1), .ok (.obj 2), .ok (.obj 3), okN]) sc0 (by decide +kernel)
/-- The path is no list. -/
theorem if_wrong4 : ¬ImportFromLaw (fun a b => withArgs "importlib.machinery.PathFinder.find_spec" (fun _ => [b, a]) (importFrom a b)) := if_wrong (st "/d") (st "k") (tell [okN, okN, .ok (.obj 1), .ok (.obj 2), .ok (.obj 3), okN]) sc0 (by decide +kernel)
/-- No spec is None. -/
theorem if_wrong5 : ¬ImportFromLaw (fun a b => calm "AttributeError" .none (importFrom a b)) := if_wrong (st "/d") (st "k") (tell [okN, okN, okN, osX "AttributeError"]) sc0 (by decide +kernel)
def DataNameLaw (p : M V) : Prop := ∀ w s, DataNameAt w s (p w s)
theorem dataNameLaw : DataNameLaw dataName := fun _ _ => dataName_iff.2 rfl
theorem dn_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (dataName w s)) : ¬DataNameLaw p := fun L => law_wrong (fun _ _ _ => dataName_iff) nsc w s dif (L w s)
/-- The environment is not looked at. -/
theorem dn_wrong1 : ¬DataNameLaw (seen "os.environ" (dictV []) dataName) := dn_wrong (tell []) (envS [("_PYTHON_SYSCONFIGDATA_NAME", "x")]) (by decide +kernel)
/-- The architecture is left out. -/
theorem dn_wrong2 : ¬DataNameLaw (seen "sys.implementation._multiarch" (st "") dataName) := dn_wrong (tell []) sc0 (by decide +kernel)
/-- Without the lines between the parts -/
theorem dn_wrong3 : ¬DataNameLaw (turn (st "_sysconfigdata_t_linux_x") (st "_sysconfigdata_tlinuxx") dataName) := dn_wrong (tell []) sc0 (by decide +kernel)
/-- No abiflags is the empty text. -/
theorem dn_wrong4 : ¬DataNameLaw (calm "AttributeError" (st "_sysconfigdata__linux_x") dataName) := dn_wrong (tell []) { sc0 with attrs := fun k => if k = cs "sys.abiflags" then none else sc0.attrs k } (by decide +kernel)
def SysDataLaw (p : M V) : Prop := ∀ w s, SysDataAt w s (p w s)
theorem sysDataLaw : SysDataLaw sysData := fun _ _ => sysData_iff.2 rfl
theorem sd_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (sysData w s)) : ¬SysDataLaw p := fun L => law_wrong (fun _ _ _ => sysData_iff) nsc w s dif (L w s)
/-- The directory of the environment is not looked at. -/
theorem sd_wrong1 : ¬SysDataLaw (seen "os.environ" (dictV []) sysData) := sd_wrong (tell []) (envS [("_PYTHON_SYSCONFIGDATA_PATH", "/d")]) (by decide +kernel)
/-- The module itself -/
theorem sd_wrong2 : ¬SysDataLaw (without ".build_time_vars" sysData) := sd_wrong (tell [okN, okS "n", .ok (.obj 1), .ok (.obj 2)]) sc0 (by decide +kernel)
/-- The name is lost. -/
theorem sd_wrong3 : ¬SysDataLaw (withArgs "importlib.import_module" (fun _ => []) sysData) := sd_wrong (tell [okN, okS "n", .ok (.obj 1), .ok (.obj 2)]) sc0 (by decide +kernel)
/-- No module has no variables. -/
theorem sd_wrong4 : ¬SysDataLaw (calm "ImportError" (dictV []) sysData) := sd_wrong (tell [okN, okS "n", osX "ImportError"]) sc0 (by decide +kernel)
def RelocatedLaw (p : M V) : Prop := ∀ w s, Usual w s → RelocatedAt w s (p w s)
theorem relocatedLaw : RelocatedLaw relocated := fun _ _ _ => relocated_iff.2 rfl
theorem rl_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (relocated w s)) (u : Usual w s := by usual) : ¬RelocatedLaw p := fun L => law_wrong (fun _ _ _ => relocated_iff) nsc w s dif (L w s u)
/-- Windows is no error. -/
theorem rl_wrong1 : ¬RelocatedLaw (seen "os.name" (st "posix") relocated) := rl_wrong (tell [.ok (env1 [("prefix", "/p"), ("exec_prefix", "/p")])]) (state [("os.name", st "nt")]) (by decide +kernel)
/-- exec_prefix is not looked at. -/
theorem rl_wrong2 : ¬RelocatedLaw (do let _ ← relocated; return .bool false) := rl_wrong (tell [.ok (env1 [("prefix", "/p"), ("exec_prefix", "/q")])]) sc0 (by decide +kernel)
/-- The present prefix instead of the base -/
theorem rl_wrong3 : ¬RelocatedLaw (do let p ← sysA "prefix"; seen "sys.base_prefix" p relocated) := rl_wrong (tell [.ok (env1 [("prefix", "/p"), ("exec_prefix", "/p")])]) (state [("sys.prefix", st "/v")]) (by decide +kernel)
/-- A build without a prefix is not relocated. -/
theorem rl_wrong4 : ¬RelocatedLaw (calm "KeyError" (.bool false) relocated) := rl_wrong (tell [.ok (dictV [])]) sc0 (by decide +kernel)
def InitPosixLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → InitPosixAt a w s (p a w s)
theorem initPosixLaw : InitPosixLaw initPosix := fun _ _ _ _ => initPosix_iff.2 rfl
theorem ip_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsc (p a w s) ≠ look nsc (initPosix a w s)) (u : Usual w s := by usual) : ¬InitPosixLaw p := fun L => law_wrong (fun _ _ _ => initPosix_iff) nsc w s dif (L a w s u)
/-- The values of the build win. -/
theorem ip_wrong1 : ¬InitPosixLaw (fun a => do let d ← call "_get_sysconfigdata"; let _ ← updateAt a d; return .none) := ip_wrong (refV 2) (tell [.ok (dictV [(st "a", .int 9)])]) sc0 (by decide +kernel)
/-- vars itself is not changed. -/
theorem ip_wrong2 : ¬InitPosixLaw (fun a => unsaved "object 2" (initPosix a)) := ip_wrong (refV 2) (tell [.ok (dictV [(st "z", .int 9)])]) sc0 (by decide +kernel)
/-- The answer is vars. -/
theorem ip_wrong3 : ¬InitPosixLaw (fun a => do let _ ← initPosix a; return a) := ip_wrong (refV 2) (tell [.ok (dictV [(st "z", .int 9)])]) sc0 (by decide +kernel)
/-- No variables of the build are an empty dict. -/
theorem ip_wrong4 : ¬InitPosixLaw (fun a => calm "ImportError" .none (initPosix a)) := ip_wrong (refV 2) (tell [osX "ImportError"]) sc0 (by decide +kernel)
/-- vars has to be a dict. -/
theorem ip_wrong5 : ¬InitPosixLaw (fun a => onlyDict a (initPosix a)) := ip_wrong (.obj 5) (tell [.ok (.obj 6), .ok (dictV [(st "z", .int 9)]), .ok (.obj 7), okN]) sc0 (by decide +kernel)
/-- The update of an object is looked up after `|`. -/
theorem ip_wrong6 : ¬InitPosixLaw (fun a => do let d ← call "_get_sysconfigdata"; let n ← orDicts d a; let u ← method ".update" a []; let _ ← callK u [n] []; return .none) := ip_wrong (.obj 5) (tell [.ok (.obj 6), .ok (dictV [(st "z", .int 9)]), .ok (.obj 7), okN]) sc0 (by decide +kernel)
def InitNonPosixLaw (p : V → M V) : Prop := ∀ (a : V), ∀ w s, Usual w s → InitNonPosixAt a w s (p a w s)
theorem initNonPosixLaw : InitNonPosixLaw initNonPosix := fun _ _ _ _ => initNonPosix_iff.2 rfl
theorem nx_wrong {p : V → M V} (a : V) (w : World) (s : S) (dif : look nsc (p a w s) ≠ look nsc (initNonPosix a w s)) (u : Usual w s := by usual) : ¬InitNonPosixLaw p := fun L => law_wrong (fun _ _ _ => initNonPosix_iff) nsc w s dif (L a w s u)
/-- ABIFLAGS has no mark of a debug build. -/
theorem nx_wrong1 : ¬InitNonPosixLaw (fun a => do let r ← initNonPosix a; let _ ← setAt a (st "ABIFLAGS") (st "t"); return r) := nx_wrong (refV 2) (tell [okN, okN, okS "1", okS "2", okS "3", .ok (dictV [(st "Py_GIL_DISABLED", .int 1), (st "Py_DEBUG", .int 1)]), okS "/i", okS "/i/libs", okS "/r", okS "C:/python.dll", okS "C:/python.dll", okS "python.dll", okS "/e", okS "/b", okS "/z", yes_]) (state [("os.name", st "nt"), ("sys.dllhandle", .int 5)]) (by decide +kernel)
/-- vars itself is not changed. -/
theorem nx_wrong2 : ¬InitNonPosixLaw (fun a => unsaved "object 2" (initNonPosix a)) := nx_wrong (refV 2) (tell [okN, okN, okS "1", okS "2", okS "3", .ok (dictV [(st "Py_GIL_DISABLED", .int 1), (st "Py_DEBUG", .int 1)]), okS "/i", okS "/i/libs", okS "/r", okS "C:/python.dll", okS "C:/python.dll", okS "python.dll", okS "/e", okS "/b", okS "/z", yes_]) (state [("os.name", st "nt"), ("sys.dllhandle", .int 5)]) (by decide +kernel)
/-- The library is not looked for. -/
theorem nx_wrong3 : ¬InitNonPosixLaw (fun a => blind (cs "sys.dllhandle") (initNonPosix a)) := nx_wrong (refV 2) (tell [okN, okN, okS "1", okS "2", okS "3", .ok (dictV [(st "Py_GIL_DISABLED", .int 1), (st "Py_DEBUG", .int 1)]), okS "/i", okS "/i/libs", okS "/r", okS "C:/python.dll", okS "C:/python.dll", okS "python.dll", okS "/e", okS "/b", okS "/z", yes_]) (state [("os.name", st "nt"), ("sys.dllhandle", .int 5)]) (by decide +kernel)
/-- TZPATH is set although the directory is not there. -/
theorem nx_wrong4 : ¬InitNonPosixLaw (fun a => hears (fun v => if v = .bool false then .bool true else v) (initNonPosix a)) := nx_wrong (refV 2) (tell [okN, okN, okS "1", okS "2", okS "3", .ok (dictV [(st "Py_GIL_DISABLED", .int 1), (st "Py_DEBUG", .int 1)]), okS "/i", okS "/i/libs", okS "/r", okS "C:/python.dll", okS "C:/python.dll", okS "python.dll", okS "/e", okS "/b", okS "/z", no_]) (state [("os.name", st "nt"), ("sys.dllhandle", .int 5)]) (by decide +kernel)
/-- A build that says nothing of Py_DEBUG is no error. -/
theorem nx_wrong5 : ¬InitNonPosixLaw (fun a => calm "KeyError" .none (initNonPosix a)) := nx_wrong (refV 2) (tell [okN, okN, okS "1", okS "2", okS "3", .ok (dictV [(st "Py_GIL_DISABLED", .int 1)])]) (state [("os.name", st "nt"), ("sys.dllhandle", .int 5)]) (by decide +kernel)
/-- The directory of the stdlib twice -/
theorem nx_wrong6 : ¬InitNonPosixLaw (fun a => arg1 "get_path" "platstdlib" "stdlib" (initNonPosix a)) := nx_wrong (refV 2) (tell [okN, okN, okS "1", okS "2", okS "3", .ok (dictV [(st "Py_GIL_DISABLED", .int 1), (st "Py_DEBUG", .int 1)]), okS "/i", okS "/i/libs", okS "/r", okS "C:/python.dll", okS "C:/python.dll", okS "python.dll", okS "/e", okS "/b", okS "/z", yes_]) (state [("os.name", st "nt"), ("sys.dllhandle", .int 5)]) (by decide +kernel)
def ParseHLaw (p : Nat → V → O → M V) : Prop := ∀ (a : V) (b : O), (∀ n w s, Usual w s → ParseHAt n a b w s (p n a b w s)) ∧ Settled fun n => p n a b
theorem parseHLaw : ParseHLaw parseH := fun _ _ => ⟨fun _ _ _ _ => parseH_iff.2 rfl, parseH_settled _ _⟩
theorem ph_wrong {p : Nat → V → O → M V} (a : V) (b : O) (w : World) (s : S) (dif : look nsc (p 9 a b w s) ≠ look nsc (parseH 9 a b w s)) (u : Usual w s := by usual) : ¬ParseHLaw p := fun L => law_wrong (fun _ _ _ => parseH_iff) nsc w s dif ((L a b).1 9 w s u)
/-- A number stays a text. -/
theorem ph_wrong1 : ¬ParseHLaw (fun n a b => thenPut "AB" (st "1") (parseH n a b)) := ph_wrong (.obj 1) none (tell [okS "#define AB 1\n", okS ""]) sc0 (by decide +kernel)
/-- #undef is not read. -/
theorem ph_wrong2 : ¬ParseHLaw (fun n a b => hears (fun v => if v = st "/* #undef BC */\n" then st "\n" else v) (parseH n a b)) := ph_wrong (.obj 1) none (tell [okS "/* #undef BC */\n", okS ""]) sc0 (by decide +kernel)
/-- The deployment target is a number. -/
theorem ph_wrong3 : ¬ParseHLaw (fun n a b => thenPut "MACOSX_DEPLOYMENT_TARGET" (.int 1) (parseH n a b)) := ph_wrong (.obj 1) none (tell [okS "#define MACOSX_DEPLOYMENT_TARGET 1\n", okS ""]) sc0 (by decide +kernel)
/-- The quotes stay. -/
theorem ph_wrong4 : ¬ParseHLaw (fun n a b => thenPut "CD" (st "\"x\"") (parseH n a b)) := ph_wrong (.obj 1) none (tell [okS "#define CD \"x\"\n", okS ""]) sc0 (by decide +kernel)
/-- The dict that is given is not used. -/
theorem ph_wrong5 : ¬ParseHLaw (fun n a b => parseH n a none) := ph_wrong (.obj 1) (some (refV 2)) (tell [okS "#define AB 1\n", okS ""]) sc0 (by decide +kernel)
/-- Left out, it is a dict of the module. -/
theorem ph_wrong6 : ¬ParseHLaw (fun n a b => parseH n a (some (dflt b (refV 2)))) := ph_wrong (.obj 1) none (tell [okS "#define AB 1\n", okS ""]) sc0 (by decide +kernel)
/-- The answer is None. -/
theorem ph_wrong7 : ¬ParseHLaw (fun n a b => thenNone (parseH n a b)) := ph_wrong (.obj 1) none (tell [okS ""]) sc0 (by decide +kernel)
/-- A line of bytes is passed over. -/
theorem ph_wrong8 : ¬ParseHLaw (fun n a b => calm "TypeError" (refV 4) (parseH n a b)) := ph_wrong (.obj 1) none (tell [.ok (bytesV (cs "#define AB 1\n"))]) sc0 (by decide +kernel)
/-- A line that is an instance of a subclass of str is refused. -/
theorem ph_wrong9 : ¬ParseHLaw (fun n a b => do let r ← parseH n a b; raise (typeX (cs "expected string or bytes-like object, got 'S'"))) := ph_wrong (.obj 1) none (tell [.ok (.obj 6), yes_, okS ""]) (subS "#define AB 1\n") (by decide +kernel)
def ConfigHNameLaw (p : M V) : Prop := ∀ w s, ConfigHNameAt w s (p w s)
theorem configHNameLaw : ConfigHNameLaw configHName := fun _ _ => configHName_iff.2 rfl
theorem ch_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (configHName w s)) : ¬ConfigHNameLaw p := fun L => law_wrong (fun _ _ _ => configHName_iff) nsc w s dif (L w s)
/-- PC is left out on Windows. -/
theorem ch_wrong1 : ¬ConfigHNameLaw (seen "os.name" (st "posix") configHName) := ch_wrong (tell []) (state [("os.name", st "nt"), ("_PYTHON_BUILD", .bool true)]) (by decide +kernel)
/-- The source tree is not looked at. -/
theorem ch_wrong2 : ¬ConfigHNameLaw (seen "_PYTHON_BUILD" (.bool false) configHName) := ch_wrong (tell []) (state [("_PYTHON_BUILD", .bool true)]) (by decide +kernel)
/-- The other directory of headers -/
theorem ch_wrong3 : ¬ConfigHNameLaw (arg1 "get_path" "platinclude" "include" configHName) := ch_wrong (tell []) sc0 (by decide +kernel)
/-- Another name of the file -/
theorem ch_wrong4 : ¬ConfigHNameLaw (arg1 "os.path.join" "pyconfig.h" "config.h" configHName) := ch_wrong (tell []) sc0 (by decide +kernel)
/-- get_makefile_filename, _import_from_directory, _get_sysconfigdata_name, _get_sysconfigdata, _installation_is_relocated, _init_posix, _init_non_posix, parse_config_h, get_config_h_filename -/
def SysFiles : Prop := MakefileNameLaw makefileName ∧ ImportFromLaw importFrom ∧ DataNameLaw dataName ∧ SysDataLaw sysData ∧ RelocatedLaw relocated ∧ InitPosixLaw initPosix ∧ InitNonPosixLaw initNonPosix ∧ ParseHLaw parseH ∧ ConfigHNameLaw configHName
theorem sysFiles : SysFiles := ⟨makefileNameLaw, importFromLaw, dataNameLaw, sysDataLaw, relocatedLaw, initPosixLaw, initNonPosixLaw, parseHLaw, configHNameLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc
