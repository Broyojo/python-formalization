import PyLean.TextLibs.Sc.FilesWrong

/-! The laws of Sc/Vars.lean for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb

/-! ### The variables and the platform -/
def InitVarsLaw (p : M V) : Prop := ∀ w s, Usual w s → InitVarsAt w s (p w s)
theorem initVarsLaw : InitVarsLaw initVars := fun _ _ _ => initVars_iff.2 rfl
theorem iv_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (initVars w s)) (u : Usual w s := by usual) : ¬InitVarsLaw p := fun L => law_wrong (fun _ _ _ => initVars_iff) nsc w s dif (L w s u)
/-- The variables do not count as there. -/
theorem iv_wrong1 : ¬InitVarsLaw (unsaved "_CONFIG_VARS_INITIALIZED" initVars) := iv_wrong (tell [okS "/p", okS "/p", okN, okS "Python", okS "Python", okS "/s/Makefile", okS "/s", okS "/s"]) (state [("_CONFIG_VARS_INITIALIZED", .bool false)]) (by decide +kernel)
/-- They count as there after an error too. -/
theorem iv_wrong2 : ¬InitVarsLaw (tryX initVars ["OSError"] fun e => do let _ ← keep [("_CONFIG_VARS_INITIALIZED", .bool true)]; raise e) := iv_wrong (tell [okS "/p", okS "/p", osX "OSError"]) (state [("_CONFIG_VARS_INITIALIZED", .bool false)]) (by decide +kernel)
/-- The prefixes of a cross build are not looked at. -/
theorem iv_wrong3 : ¬InitVarsLaw (seen "os.environ" (dictV []) initVars) := iv_wrong (tell [okS "/p", okS "/p", okN, okS "Python", okS "Python", okS "/s/Makefile", okS "/s", okS "/s"]) (envS [("_PYTHON_PROJECT_BASE", "/c")]) (by decide +kernel)
/-- userbase without a home directory -/
theorem iv_wrong4 : ¬InitVarsLaw (seen "_HAS_USER_BASE" (.bool true) initVars) := iv_wrong (tell [okS "/p", okS "/p", okN, okS "Python", okS "Python", okS "/s/Makefile", okS "/s", okS "/s"]) sc0 (by decide +kernel)
/-- A missing sys.winver is an error. -/
theorem iv_wrong5 : ¬InitVarsLaw (do let _ ← sysA "winver"; initVars) := iv_wrong (tell [okS "/p", okS "/p", okN, okS "Python", okS "Python", okS "/s/Makefile", okS "/s", okS "/s"]) sc0 (by decide +kernel)
/-- macOS has no changes of its own. -/
theorem iv_wrong6 : ¬InitVarsLaw (seen "sys.platform" (st "linux") initVars) := iv_wrong (tell [okS "/p", okS "/p", okN, okS "Python", okS "Python", okS "/s/Makefile", okS "/s", okS "/s"]) (state [("sys.platform", st "darwin")]) (by decide +kernel)
/-- implementation in small letters -/
theorem iv_wrong7 : ¬InitVarsLaw (do let r ← initVars; let _ ← setAt (refV 4) (st "implementation") (st "python"); return r) := iv_wrong (tell [okS "/p", okS "/p", okN, okS "Python", okS "Python", okS "/s/Makefile", okS "/s", okS "/s"]) sc0 (by decide +kernel)
/-- The dict that was there is used again. -/
theorem iv_wrong8 : ¬InitVarsLaw (do let r ← initVars; let _ ← keep [("_CONFIG_VARS", refV 2)]; return r) := iv_wrong (tell [okS "/p", okS "/p", okN, okS "Python", okS "Python", okS "/s/Makefile", okS "/s", okS "/s"]) sc0 (by decide +kernel)
/-- A capital sigma at the end of a word has the small form that it has elsewhere. -/
theorem iv_wrong9 : ¬InitVarsLaw (do let r ← initVars; let _ ← setAt (refV 4) (st "implementation_lower") (.str [120, 0x3C3]); return r) := iv_wrong (tell [okS "/p", okS "/p", okN, .ok (.str [120, 0x3A3]), .ok (.str [120, 0x3A3]), okS "/s/Makefile", okS "/s", okS "/s"]) sc0 (by decide +kernel)
def ConfigVarsLaw (p : List V → M V) : Prop := ∀ (a : List V), ∀ w s, Usual w s → ConfigVarsAt a w s (p a w s)
theorem configVarsLaw : ConfigVarsLaw configVars := fun _ _ _ _ => configVars_iff.2 rfl
theorem cs_wrong {p : List V → M V} (a : List V) (w : World) (s : S) (dif : look nsc (p a w s) ≠ look nsc (configVars a w s)) (u : Usual w s := by usual) : ¬ConfigVarsLaw p := fun L => law_wrong (fun _ _ _ => configVars_iff) nsc w s dif (L a w s u)
/-- A prefix that has changed is not looked at. -/
theorem cs_wrong1 : ¬ConfigVarsLaw (fun a => if a = [] then glob' "_CONFIG_VARS" else valsFor a) := cs_wrong [] (tell [okS "/q", okS "/p"]) sc0 (by decide +kernel)
/-- A copy of the dict -/
theorem cs_wrong2 : ¬ConfigVarsLaw (fun a => copied (configVars a)) := cs_wrong [] (tell [okS "/p", okS "/p"]) sc0 (by decide +kernel)
/-- A name that is not there is left out. -/
theorem cs_wrong3 : ¬ConfigVarsLaw (fun a => do let r ← configVars a; return V.list (((listOf r).getD []).filter (· ≠ .none))) := cs_wrong [st "a", st "z"] (tell [okS "/p", okS "/p"]) sc0 (by decide +kernel)
/-- No lock -/
theorem cs_wrong4 : ¬ConfigVarsLaw (fun a => without "__enter__" (configVars a)) := cs_wrong [] (tell []) (state [("_CONFIG_VARS_INITIALIZED", .bool false), ("_CONFIG_VARS", .none)]) (by decide +kernel)
/-- A dict that is not full is made anew. -/
theorem cs_wrong5 : ¬ConfigVarsLaw (fun a => seen "_CONFIG_VARS" .none (configVars a)) := cs_wrong [] (tell []) (state [("_CONFIG_VARS_INITIALIZED", .bool false)]) (by decide +kernel)
/-- An error of _init_config_vars is passed over. -/
theorem cs_wrong6 : ¬ConfigVarsLaw (fun a => tryX (configVars a) ["OSError"] fun _ => glob' "_CONFIG_VARS") := cs_wrong [] (tell [okN, osX "OSError"]) (state [("_CONFIG_VARS_INITIALIZED", .bool false), ("_CONFIG_VARS", .none)]) (by decide +kernel)
def PlatformNameLaw (p : M V) : Prop := ∀ w s, Usual w s → PlatformNameAt w s (p w s)
theorem platformNameLaw : PlatformNameLaw platformName := fun _ _ _ => platformName_iff.2 rfl
theorem gn_wrong {p : M V} (w : World) (s : S) (dif : look nsc (p w s) ≠ look nsc (platformName w s)) (u : Usual w s := by usual) : ¬PlatformNameLaw p := fun L => law_wrong (fun _ _ _ => platformName_iff) nsc w s dif (L w s u)
/-- _PYTHON_HOST_PLATFORM is not looked at. -/
theorem gn_wrong1 : ¬PlatformNameLaw (seen "os.environ" (dictV []) platformName) := gn_wrong (tell [.ok (Dt.tupleV [st "Linux", st "n", st "6.1", st "v", st "x86_64"])]) (envS [("_PYTHON_HOST_PLATFORM", "linux-arm")]) (by decide +kernel)
/-- Linux with its release -/
theorem gn_wrong2 : ¬PlatformNameLaw (turn (st "linux-x86_64") (st "linux-6.1-x86_64") platformName) := gn_wrong (tell [.ok (Dt.tupleV [st "Linux", st "n", st "6.1", st "v", st "x86_64"])]) sc0 (by decide +kernel)
/-- A system without uname is an error. -/
theorem gn_wrong3 : ¬PlatformNameLaw (do let _ ← glob "os.uname"; platformName) := gn_wrong (tell []) { sc0 with attrs := fun k => if k = cs "os.uname" then none else sc0.attrs k } (by decide +kernel) ⟨fun n => by show (if hashSlot n = cs "os.uname" then none else sc0.attrs (hashSlot n)) = none; split; rfl; exact lookup_none (by decide +kernel) n, fun _ _ h => h⟩
/-- Solaris keeps its number. -/
theorem gn_wrong4 : ¬PlatformNameLaw (turn (st "solaris-2.10-i86pc.64bit") (st "solaris-5.10-i86pc.64bit") platformName) := gn_wrong (tell [.ok (Dt.tupleV [st "SunOS", st "n", st "5.10", st "v", st "i86pc"])]) sc0 (by decide +kernel)
/-- A machine that Android does not have is given as it is. -/
theorem gn_wrong5 : ¬PlatformNameLaw (calm "KeyError" (st "android-21-mips") platformName) := gn_wrong (tell [.ok (Dt.tupleV [st "Linux", st "n", st "6.1", st "v", st "mips"]), .ok (.int 21)]) (state [("sys.platform", st "android")]) (by decide +kernel)
/-- The whole release of cygwin -/
theorem gn_wrong6 : ¬PlatformNameLaw (turn (st "cygwin-3.4-x") (st "cygwin-3.4(0)-x") platformName) := gn_wrong (tell [.ok (Dt.tupleV [st "CYGWIN_NT-10.0", st "n", st "3.4(0)", st "v", st "x"])]) sc0 (by decide +kernel)
/-- Windows does not ask _sysconfig. -/
theorem gn_wrong7 : ¬PlatformNameLaw (seen "os.name" (st "java") platformName) := gn_wrong (tell [okN, okS "win-amd64"]) (state [("os.name", st "nt")]) (by decide +kernel)
/-- A blank in the machine stays. -/
theorem gn_wrong8 : ¬PlatformNameLaw (turn (st "b-1-Power_Mac") (st "b-1-Power Mac") platformName) := gn_wrong (tell [.ok (Dt.tupleV [st "B", st "n", st "1", st "v", st "Power Mac"])]) sc0 (by decide +kernel)
/-- A capital sigma at the end of a word has the small form that it has elsewhere. -/
theorem gn_wrong9 : ¬PlatformNameLaw (turn (.str (120 :: 0x3C2 :: cs "-1-m")) (.str (120 :: 0x3C3 :: cs "-1-m")) platformName) := gn_wrong (tell [.ok (Dt.tupleV [.str [120, 0x3A3], st "n", st "1", st "v", st "m"])]) sc0 (by decide +kernel)
/-- _init_config_vars, get_config_vars, get_platform -/
def SysVars : Prop := InitVarsLaw initVars ∧ ConfigVarsLaw configVars ∧ PlatformNameLaw platformName
theorem sysVars : SysVars := ⟨initVarsLaw, configVarsLaw, platformNameLaw⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc
