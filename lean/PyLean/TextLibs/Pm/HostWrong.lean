import PyLean.TextLibs.Pm.Sysv
import PyLean.TextLibs.Sx.Usual

/-! The laws of Pm/Proc.lean, Pm/Vers.lean, Pm/Win.lean, Pm/Plat.lean and Pm/Sysv.lean (Lib/platform.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### The laws -/
def Law3 (At : O → O → O → World → S → R V → Prop) (p : O → O → O → M V) : Prop := ∀ a b c, L0 (At a b c) (p a b c)
def Law4 (At : O → O → O → O → World → S → R V → Prop) (p : O → O → O → O → M V) : Prop := ∀ a b c d, L0 (At a b c d) (p a b c d)
def WmiLaw (p : V → List V → M V) : Prop := ∀ t k, L0 (WmiQueryAt t k) (p t k)
def WmiListLaw (p : V → List V → M V) : Prop := ∀ t k, L0 (WmiListAt t k) (p t k)
def InLaw (p : V → V → V → M V) : Prop := ∀ v c t, L0 (Win32VerInAt v c t) (p v c t)
def IosLaw (p : Nat → O → O → O → O → M V) : Prop := ∀ a b c d, Loops (fun n => IosVerAt n a b c d) fun n => p n a b c d
def AndroidLaw (p : O → O → O → O → O → O → M V) : Prop := ∀ r a m o d e, L0 (AndroidVerAt r a m o d e) (p r a m o d e)
def PropLaw (p : V → String → V → M V) : Prop := ∀ g n d, L0 (GetPropAt g n d) (p g n d)
def JoinLaw (p : List V → M V) : Prop := ∀ l, L0 (PlatformOfAt l) (p l)
def MakeLaw (p : Nat → V → M V) : Prop := ∀ v, Loops (fun n => MakeUAt n v) fun n => p n v
def SysLaw (p : O → M V) : Prop := ∀ v, L0 (SysVersionAt v) (p v)
def PlatformLaw (p : O → O → M V) : Prop := ∀ a t, L0 (PlatformAt a t) (p a t)
def LinesLaw (p : Nat → V → M V) : Prop := ∀ l, Loops (fun n => ParseReleaseAt n l) fun n => p n l
def VerLaw (p : O → O → O → O → M V) : Prop := ∀ a b c d, U0 (SyscmdVerAt a b c d) (p a b c d)
def MainLaw (p : O → M V) : Prop := ∀ a, U0 (MainAt a) (p a)

/-- _syscmd_ver; _wmi_query, and what its generator gives; _win32_ver; win32_ver; _mac_ver_xml; mac_ver; ios_ver; android_ver, and the function getprop in it; _platform -/
def SystemsHere : Prop := VerLaw syscmdVer ∧ (WmiLaw wmiQuery ∧ WmiListLaw wmiList) ∧ InLaw win32VerIn ∧ Law4 Win32VerAt win32Ver ∧ L0 MacXmlAt macXml ∧ Law3 MacVerAt macVer ∧ IosLaw iosVer ∧ (AndroidLaw androidVer ∧ PropLaw getprop) ∧ JoinLaw platformOf
theorem systemsHere : SystemsHere := ⟨fun _ _ _ _ _ _ _ => syscmdVer_iff.2 rfl, ⟨fun _ _ _ _ => wmiQuery_iff.2 rfl, fun _ _ _ _ => wmiList_iff.2 rfl⟩, fun _ _ _ _ _ => win32VerIn_iff.2 rfl, fun _ _ _ _ _ _ => win32Ver_iff.2 rfl, fun _ _ => macXml_iff.2 rfl,
  fun _ _ _ _ _ => macVer_iff.2 rfl, fun _ _ _ _ => ⟨fun _ _ _ => iosVer_iff.2 rfl, iosVer_settled _ _ _ _⟩, ⟨fun _ _ _ _ _ _ _ _ => androidVer_iff.2 rfl, fun _ _ _ _ _ => getprop_iff.2 rfl⟩, fun _ _ _ => platformOf_iff.2 rfl⟩
/-- _get_machine_win32; get, get_win32, get_OpenVMS, get_ios and from_subprocess of _Processor; processor, __iter__, _make, __getitem__, __len__ and __reduce__ of uname_result -/
def MachineHere : Prop := Loops Machine32At machine32 ∧ L0 GetProcAt getProc ∧ L0 GetWin32At getWin32 ∧ L0 GetVMSAt getVMS ∧ L0 GetIosAt getIos ∧ L0 FromSubAt fromSub ∧
  L0 ProcAt proc ∧ L0 IterUAt iterU ∧ MakeLaw makeU ∧ L1 ItemUAt itemU ∧ L0 LenUAt lenU ∧ L0 ReduceUAt reduceU
theorem machineHere : MachineHere := ⟨⟨fun _ _ _ => machine32_iff.2 rfl, machine32_settled⟩, fun _ _ => getProc_iff.2 rfl, fun _ _ => getWin32_iff.2 rfl, fun _ _ => getVMS_iff.2 rfl, fun _ _ => getIos_iff.2 rfl, fun _ _ => fromSub_iff.2 rfl,
  fun _ _ => proc_iff.2 rfl, fun _ _ => iterU_iff.2 rfl, fun v => ⟨fun _ _ _ => makeU_iff.2 rfl, makeU_settled v⟩, fun _ _ _ => itemU_iff.2 rfl, fun _ _ => lenU_iff.2 rfl, fun _ _ => reduceU_iff.2 rfl⟩
/-- uname, _sys_version, platform, _parse_os_release, freedesktop_os_release, _parse_args, _main -/
def WholeHere : Prop := Loops UnameAt uname ∧ SysLaw sysVersion ∧ PlatformLaw platformM ∧ LinesLaw parseRelease ∧ L0 OsReleaseAt osRelease ∧ L1 ParseArgsAt parseArgs ∧ MainLaw mainP
theorem wholeHere : WholeHere := ⟨⟨fun _ _ _ => uname_iff.2 rfl, uname_settled⟩, fun _ _ _ => sysVersion_iff.2 rfl, fun _ _ _ _ => platformM_iff.2 rfl, fun l => ⟨fun _ _ _ => parseRelease_iff.2 rfl, parseRelease_settled l⟩, fun _ _ => osRelease_iff.2 rfl,
  fun _ _ _ => parseArgs_iff.2 rfl, fun _ _ _ _ => mainP_iff.2 rfl⟩

/-! ### What the wrong functions are made of -/
/-- b for the answer a -/
def turn (a b : V) (m : M V) : M V := do let r ← m; if r = a then return b else return r
/-- An error where m has an answer -/
def failed (n : String) (m : M V) : M V := do let _ ← m; raise (builtinX n [] (cs "m"))
/-- What m does to the name n is undone. -/
def unsaved (n : String) (m : M V) : M V := fun w s => match m w s with | (r, t) => (r, { t with attrs := fun k => if k = cs n then s.attrs k else t.attrs k })
def tu (l : List V) : V := Dt.tupleV l
def tx (l : List String) : V := tu (l.map st)
def okT (l : List String) : A := .ok (tx l)
def okS (t : String) : A := .ok (st t)
/-- The names of the state that are looked at -/
def ns : List String := ["_uname_cache", "_wmi", "_os_release_cache", "_sys_version_cache", "_platform_cache", "object 0", "object 1", "self.processor"]
def on (p : String) : S := have_ [("_uname_cache", .none), ("sys.platform", st p), ("os.environ", dictV [(st "PROCESSOR_ARCHITEW6432", st "A"), (st "PROCESSOR_ARCHITECTURE", st "B"), (st "PROCESSOR_IDENTIFIER", st "I")]), ("the next object", .int 0), ("_wmi", .obj 9),
  ("sys.version", st "3.15 (main, Dec  6 2026, 15:11:52) [GCC 15.2.0]"), ("_sys_version_cache", refV 0), ("_platform_cache", refV 0), ("object 0", dictV []), ("sys.executable", st "py"), ("sys.implementation._multiarch", st "arm64-iphonesimulator")]

/-! ### _syscmd_ver, _wmi_query, _win32_ver and win32_ver -/
theorem scm_wrong {p : O → O → O → O → M V} (a b c d l s) (h : look ns (p a b c d (tell l) s) ≠ look ns (syscmdVer a b c d (tell l) s)) (u : Usual (tell l) s := by usual) : ¬VerLaw p := fun L => nu0 (At := SyscmdVerAt a b c d) syscmdVer_iff ns _ _ h u (L a b c d)
def verA : List A := [okN, okS "Microsoft Windows XP [Version 5.1.2600]", okS "5.1.2600"]
/-- dos is not among the systems. -/
theorem scm_wrong1 : ¬VerLaw (fun a b c d => syscmdVer a b c (some (dflt d (tx ["win32", "win16"])))) := scm_wrong none none none none verA (on "dos") (by decide +kernel)
/-- The given system is not given back. -/
theorem scm_wrong2 : ¬VerLaw (fun _ b c d => syscmdVer none b c d) := scm_wrong (some (st "S")) none none none [] (on "linux") (by decide +kernel)
/-- The version is not made normal. -/
theorem scm_wrong3 : ¬VerLaw (fun a b c d => without "_norm_version" (syscmdVer a b c d)) := scm_wrong none none none none verA (on "win32") (by decide +kernel)
/-- An OSError of the last command goes out. -/
theorem scm_wrong4 : ¬VerLaw (fun a b c d => failed "OSError" (syscmdVer a b c d)) := scm_wrong none none none none [okN, osA, osA, osA] (on "win32") (by decide +kernel)
/-- The dot at the end of the release stays. -/
theorem scm_wrong5 : ¬VerLaw (fun a b c d => turn (tx ["Microsoft Windows", "2000", "5"]) (tx ["Microsoft Windows", "2000.", "5"]) (syscmdVer a b c d)) :=
  scm_wrong none none none none [okN, okS "Microsoft Windows 2000. [Version 5.]", okS "5"] (on "win32") (by decide +kernel)
/-- A dict has no container for `in`: its keys are not looked at. -/
theorem scm_wrong6 : ¬VerLaw (fun a b c d => match d.bind pairsOf with | some _ => raise (Xs.noBox (dflt d .none)) | none => syscmdVer a b c d) := scm_wrong none none none (some (dictV [(st "linux", .int 1)])) [okN, osA, osA, osA] (on "linux") (by decide +kernel)
/-- A text is not in bytes, or is in them as its bytes; a float is empty. -/
def rawIn (r : Bool) (d : O) (m : M V) : M V := match d.bind rawOf with | some _ => (if r = true then m else return tx ["", "", ""]) | none => m
theorem scm_wrong7 : ¬VerLaw (fun a b c d => rawIn false d (syscmdVer a b c d)) := scm_wrong none none none (some (bytesV (cs "linux win32"))) [] (on "linux") (by decide +kernel)
theorem scm_wrong8 : ¬VerLaw (fun a b c d => syscmdVer a b c (some (match d.bind rawOf with | some t => .str t | none => dflt d (tx ["win32", "win16", "dos"])))) := scm_wrong none none none (some (bytesV (cs "linux win32"))) [okN, osA, osA, osA] (on "linux") (by decide +kernel)
theorem scm_wrong9 : ¬VerLaw (fun a b c d => syscmdVer a b c (if (d.bind Dt.Ut.fltOf).isSome = true then some (tu []) else d)) := scm_wrong none none none (some (Dt.Ut.fltV (Binary64.F64.ofBits 0))) [] (on "linux") (by decide +kernel)
/-- A StopIteration of the hash of a key leaves the generator as it is. -/
theorem wml_stop : ¬WmiListLaw (fun t k w s => match wmiList t k w s with | (.error e, s) => (.error (if e.text = cs "generator raised StopIteration" then builtinX "StopIteration" [] else e), s) | r => r) := fun L =>
  no0 (At := WmiListAt (st "OS") [.obj 5]) wmiList_iff ns (tell [yes_, okS "Version=1", .error (builtinX "StopIteration" [])]) ((on "win32").put [(cs "text of 5", st "Version")]) (by decide +kernel) (L (st "OS") [.obj 5])
theorem wmi_wrong {p : V → List V → M V} (t k l s) (h : look ns (p t k (tell l) s) ≠ look ns (wmiQuery t k (tell l) s)) : ¬WmiLaw p := fun L => no0 (At := WmiQueryAt t k) wmiQuery_iff ns _ _ h (L t k)
def wmiA : List A := [yes_, okS "Version=1=2\x00ProductType=3"]
def K2 : List V := [st "Version", st "ProductType"]
/-- An error is None; the table is always that of the system; the names of the columns are left out; _wmi stays after an OSError. -/
theorem wmi_wrong1 : ¬WmiLaw (fun t k => orNone (wmiQuery t k)) := wmi_wrong (st "OS") K2 [no_] (on "win32") (by decide +kernel)
theorem wmi_wrong2 : ¬WmiLaw (fun _ k => wmiQuery (st "OS") k) := wmi_wrong (st "CPU") K2 wmiA (on "win32") (by decide +kernel)
theorem wmi_wrong3 : ¬WmiLaw (fun t _ => wmiQuery t []) := wmi_wrong (st "OS") K2 wmiA (on "win32") (by decide +kernel)
theorem wmi_wrong4 : ¬WmiLaw (fun t k => unsaved "_wmi" (wmiQuery t k)) := wmi_wrong (st "OS") K2 [yes_, osA] (on "win32") (by decide +kernel)
theorem wml_wrong {p : V → List V → M V} (t k l s) (h : look ns (p t k (tell l) s) ≠ look ns (wmiList t k (tell l) s)) : ¬WmiListLaw p := fun L => no0 (At := WmiListAt t k) wmiList_iff ns _ _ h (L t k)
/-- A key that is not there gives None; a value ends at the second =; the values stand in the order of the answer. -/
theorem wml_wrong1 : ¬WmiListLaw (fun t k => orNone (wmiList t k)) := wml_wrong (st "OS") [st "x"] wmiA (on "win32") (by decide +kernel)
theorem wml_wrong2 : ¬WmiListLaw (fun t k => turn (V.list [st "1=2", st "3"]) (V.list [st "1", st "3"]) (wmiList t k)) := wml_wrong (st "OS") K2 wmiA (on "win32") (by decide +kernel)
theorem wml_wrong3 : ¬WmiListLaw (fun t k => turn (V.list [st "3", st "1=2"]) (V.list [st "1=2", st "3"]) (wmiList t k)) := wml_wrong (st "OS") K2.reverse wmiA (on "win32") (by decide +kernel)
theorem win_wrong {p : V → V → V → M V} (a b c l s) (h : look ns (p a b c (tell l) s) ≠ look ns (win32VerIn a b c (tell l) s)) : ¬InLaw p := fun L => no0 (At := Win32VerInAt a b c) win32VerIn_iff ns _ _ h (L a b c)
/-- Each version is one of a client; the minor number of the service pack is left out; the type is dropped without getwindowsversion; an OSError of _wmi_query goes out; the service pack is taken from getwindowsversion for another version too; the key stays open. -/
theorem win_wrong1 : ¬InLaw (fun a b c => do let r ← win32VerIn a b c; match Dt.tupleOf r with | some [v, x, t, _] => return tu [v, x, t, .bool true] | _ => return r) := win_wrong .none .none .none [okT ["10.0.1", "3", "t", "2", "0"]] (on "win32") (by decide +kernel)
theorem win_wrong2 : ¬InLaw (fun a b c => turn (tu [st "10.0.1", st "SP2.1", st "t", .bool true]) (tu [st "10.0.1", st "SP2", st "t", .bool true]) (win32VerIn a b c)) := win_wrong .none .none .none [okT ["10.0.1", "1", "t", "2", "1"]] (on "win32") (by decide +kernel)
theorem win_wrong3 : ¬InLaw (fun a b _ => win32VerIn a b .none) := win_wrong (st "a") (st "b") (st "c") [osA, impA] (on "win32") (by decide +kernel)
theorem win_wrong4 : ¬InLaw (fun a b c => failed "OSError" (win32VerIn a b c)) := win_wrong (st "a") (st "b") (st "c") [osA, impA] (on "win32") (by decide +kernel)
/-- _wmi_query, import, getwindowsversion, product_type, _syscmd_ver, [:2], (service_pack_major,) import of winreg, OpenKeyEx, __enter__, QueryValueEx, __exit__ -/
def oldA (major : Int) (pack : List A) : List A := [osA, okN, ob 1, .ok (.int 1), okT ["a", "b", "10.0.7"], .ok (tu [.int major, .int 0])] ++ pack ++ [okN, ob 2, ob 3, okT ["Multi", "1"], okN]
theorem win_wrong5 : ¬InLaw (fun a b c => turn (tu [st "10.0.7", st "x", st "Multi", .bool true]) (tu [st "10.0.7", st "SP3", st "Multi", .bool true]) (win32VerIn a b c)) := win_wrong (st "a") (st "x") (st "c") (oldA 6 []) (on "win32") (by decide +kernel)
theorem win_wrong6 : ¬InLaw (fun a b c => without "__exit__" (win32VerIn a b c)) := win_wrong (st "a") (st "x") (st "c") (oldA 10 [.ok (.int 3)]) (on "win32") (by decide +kernel)
theorem wiv_wrong {p : O → O → O → O → M V} (a b c d l s) (h : look ns (p a b c d (tell l) s) ≠ look ns (win32Ver a b c d (tell l) s)) : ¬Law4 Win32VerAt p := fun L => no0 (At := Win32VerAt a b c d) win32Ver_iff ns _ _ h (L a b c d)
def inA (v : String) (client : Bool) : List A := [.ok (tu [st v, st "SP0", st "t", .bool client])]
/-- Another default of release; ptype is not handed on; an error is None; the first row that is not above the version is not taken; a server has the name of a client. -/
theorem wiv_wrong1 : ¬Law4 Win32VerAt (fun a b c d => win32Ver (some (dflt a (st "unknown"))) b c d) := wiv_wrong none none none none (inA "" true) (on "win32") (by decide +kernel)
theorem wiv_wrong2 : ¬Law4 Win32VerAt (fun a b c _ => win32Ver a b c none) := wiv_wrong none none none (some (st "x")) (inA "" true) (on "win32") (by decide +kernel)
theorem wiv_wrong3 : ¬Law4 Win32VerAt (fun a b c d => orNone (win32Ver a b c d)) := wiv_wrong none none none none [boom] (on "win32") (by decide +kernel)
theorem wiv_wrong4 : ¬Law4 Win32VerAt (fun a b c d => turn (tx ["11", "10.0.22631", "SP0", "t"]) (tx ["10", "10.0.22631", "SP0", "t"]) (win32Ver a b c d)) := wiv_wrong none none none none (inA "10.0.22631" true) (on "win32") (by decide +kernel)
theorem wiv_wrong5 : ¬Law4 Win32VerAt (fun a b c d => turn (tx ["2016Server", "10.0.14393", "SP0", "t"]) (tx ["10", "10.0.14393", "SP0", "t"]) (win32Ver a b c d)) := wiv_wrong none none none none (inA "10.0.14393" false) (on "win32") (by decide +kernel)

/-! ### _mac_ver_xml, mac_ver, ios_ver, android_ver -/
theorem xml_wrong {p : M V} (l s) (h : look ns (p (tell l) s) ≠ look ns (macXml (tell l) s)) : ¬L0 MacXmlAt p := no0 macXml_iff ns _ _ h
/-- exists, import, open, __enter__, load, __exit__, os.uname(), its machine -/
def xmlA (m : String) : List A := [yes_, okN, ob 1, ob 2, .ok (dictV [(st "ProductVersion", st "26.1")]), okN, ob 3, okS m]
/-- An error is None; the file is read as text; the name of a PowerPC is left; the file is not looked for. -/
theorem xml_wrong1 : ¬L0 MacXmlAt (orNone macXml) := xml_wrong [yes_, okN, boom] (on "darwin") (by decide +kernel)
theorem xml_wrong2 : ¬L0 MacXmlAt (relog "open" (fun c => { c with args := c.args.take 1 }) macXml) := xml_wrong (xmlA "arm64") (on "darwin") (by decide +kernel)
theorem xml_wrong3 : ¬L0 MacXmlAt (turn (tu [st "26.1", tx ["", "", ""], st "PowerPC"]) (tu [st "26.1", tx ["", "", ""], st "ppc"]) macXml) := xml_wrong (xmlA "ppc") (on "darwin") (by decide +kernel)
theorem xml_wrong4 : ¬L0 MacXmlAt (without "os.path.exists" macXml) := xml_wrong [no_] (on "darwin") (by decide +kernel)
theorem mac_wrong {p : O → O → O → M V} (a b c l s) (h : look ns (p a b c (tell l) s) ≠ look ns (macVer a b c (tell l) s)) : ¬Law3 MacVerAt p := fun L => no0 (At := MacVerAt a b c) macVer_iff ns _ _ h (L a b c)
/-- Another default of versioninfo; machine is dropped; an error is None; only a true answer of _mac_ver_xml counts. -/
theorem mac_wrong1 : ¬Law3 MacVerAt (fun a b c => macVer a (some (dflt b (st ""))) c) := mac_wrong none none none [] (on "darwin") (by decide +kernel)
theorem mac_wrong2 : ¬Law3 MacVerAt (fun a b _ => macVer a b none) := mac_wrong none none (some (st "x")) [] (on "darwin") (by decide +kernel)
theorem mac_wrong3 : ¬Law3 MacVerAt (fun a b c => orNone (macVer a b c)) := mac_wrong none none none [boom] (on "darwin") (by decide +kernel)
theorem mac_wrong4 : ¬Law3 MacVerAt (fun a b c => turn (.bool false) (tu [st "", tx ["", "", ""], st ""]) (macVer a b c)) := mac_wrong none none none [no_] (on "darwin") (by decide +kernel)
theorem ios_wrong {p : Nat → O → O → O → O → M V} (a b c d l s) (h : look ns (p 9 a b c d (tell l) s) ≠ look ns (iosVer 9 a b c d (tell l) s)) : ¬IosLaw p := fun L => no0 (At := IosVerAt 9 a b c d) iosVer_iff ns _ _ h ((L a b c d).1 9)
/-- Another default of is_simulator; model is dropped; an error is None; the four that are given are taken on iOS too. -/
theorem ios_wrong1 : ¬IosLaw (fun n a b c d => iosVer n a b c (some (dflt d (.bool true)))) := ios_wrong none none none none [] (on "linux") (by decide +kernel)
theorem ios_wrong2 : ¬IosLaw (fun n a b _ d => iosVer n a b none d) := ios_wrong none none (some (st "x")) none [] (on "linux") (by decide +kernel)
theorem ios_wrong3 : ¬IosLaw (fun n a b c d => orNone (iosVer n a b c d)) := ios_wrong none none none none [boom] (on "ios") (by decide +kernel)
theorem ios_wrong4 : ¬IosLaw (fun n a b c d => seen "sys.platform" (st "linux") (iosVer n a b c d)) := ios_wrong none none none none [okN, okT ["iOS", "26", "iPhone", "x"]] (on "ios") (by decide +kernel)
theorem and_wrong {p : O → O → O → O → O → O → M V} (r a m o d e l s) (h : look ns (p r a m o d e (tell l) s) ≠ look ns (androidVer r a m o d e (tell l) s)) : ¬AndroidLaw p := fun L => no0 (At := AndroidVerAt r a m o d e) androidVer_iff ns _ _ h (L r a m o d e)
/-- import, CDLL, its function, argtypes, and six times a buffer and the length 0 -/
def andA : List A := [okN, ob 1, ob 2, okN] ++ (List.replicate 6 [ob 3, .ok (.int 0)]).flatten
/-- Another default of api_level; device is dropped; an ImportError goes out; another error is None; the device is asked under another name; api_level stays a text. -/
theorem and_wrong1 : ¬AndroidLaw (fun r a m o d e => androidVer r (some (dflt a (.int 1))) m o d e) := and_wrong none none none none none none [] (on "linux") (by decide +kernel)
theorem and_wrong2 : ¬AndroidLaw (fun r a m o _ e => androidVer r a m o none e) := and_wrong none none none none (some (st "x")) none andA (on "android") (by decide +kernel)
theorem and_wrong3 : ¬AndroidLaw (fun r a m o d e => failed "ImportError" (androidVer r a m o d e)) := and_wrong none none none none none none [impA] (on "android") (by decide +kernel)
theorem and_wrong4 : ¬AndroidLaw (fun r a m o d e => orNone (androidVer r a m o d e)) := and_wrong none none none none none none [okN, boom] (on "android") (by decide +kernel)
theorem and_wrong5 : ¬AndroidLaw (fun r a m o d e => relog "call" (fun c => if c.args = [.obj 2, bk "ro.product.device", .obj 3] then { c with args := [.obj 2, bk "ro.product.name", .obj 3] } else c) (androidVer r a m o d e)) :=
  and_wrong none none none none none none andA (on "android") (by decide +kernel)
theorem and_wrong6 : ¬AndroidLaw (fun r a m o d e => do let v ← androidVer r a m o d e; if a = some (st "34") then return a.getD v else return v) := and_wrong none (some (st "34")) none none none none andA (on "android") (by decide +kernel)
theorem pro_wrong {p : V → String → V → M V} (d l s) (h : look ns (p (.obj 2) "x" d (tell l) s) ≠ look ns (getprop (.obj 2) "x" d (tell l) s)) : ¬PropLaw p := fun L => no0 (At := GetPropAt (.obj 2) "x" d) getprop_iff ns _ _ h (L (.obj 2) "x" d)
/-- A buffer of 91 bytes; the default is dropped; an error is None; a byte that is no UTF-8 is replaced by U+FFFD. -/
theorem pro_wrong1 : ¬PropLaw (fun g n d => relog "create_string_buffer" (fun c => { c with args := [.int 91] }) (getprop g n d)) := pro_wrong .none [ob 3, .ok (.int 0)] e0 (by decide +kernel)
theorem pro_wrong2 : ¬PropLaw (fun g n _ => getprop g n .none) := pro_wrong (st "d") [ob 3, .ok (.int 0)] e0 (by decide +kernel)
theorem pro_wrong3 : ¬PropLaw (fun g n d => orNone (getprop g n d)) := pro_wrong .none [boom] e0 (by decide +kernel)
theorem pro_wrong4 : ¬PropLaw (fun g n d => turn (st "a\\xff") (.str [97, 65533]) (getprop g n d)) := pro_wrong .none [ob 3, .ok (.int 2), .ok (bytesV [97, 255])] e0 (by decide +kernel)

/-! ### _platform -/
theorem joi_wrong {p : List V → M V} (a) (h : look ns (p a (tell []) e0) ≠ look ns (platformOf a (tell []) e0)) : ¬JoinLaw p := fun L => no0 (At := PlatformOfAt a) platformOf_iff ns _ _ h (L a)
/-- Only two parts; the dash at the end stays; 'unknown' stays; an error is None; blanks around a part become underscores. -/
theorem joi_wrong1 : ¬JoinLaw (fun l => platformOf (l.take 2)) := joi_wrong [st "a", st "b", st "c"] (by decide +kernel)
theorem joi_wrong2 : ¬JoinLaw (fun l => turn (st "a") (st "a-") (platformOf l)) := joi_wrong [st "a", st "-"] (by decide +kernel)
theorem joi_wrong3 : ¬JoinLaw (fun l => turn (st "a-b") (st "a-unknown-b") (platformOf l)) := joi_wrong [st "a", st "unknown", st "b"] (by decide +kernel)
theorem joi_wrong4 : ¬JoinLaw (fun l => orNone (platformOf l)) := joi_wrong [.int 5] (by decide +kernel)
theorem joi_wrong5 : ¬JoinLaw (fun l => turn (st "a") (st "_a_") (platformOf l)) := joi_wrong [st " a "] (by decide +kernel)

/-! ### _get_machine_win32 and _Processor -/
theorem m32_wrong {p : Nat → M V} (l s) (h : look ns (p 9 (tell l) s) ≠ look ns (machine32 9 (tell l) s)) : ¬Loops Machine32At p := fun L => no0 (At := Machine32At 9) machine32_iff ns _ _ h (L.1 9)
/-- Another name for 9; an OSError goes out; another error is None; the architecture behind WOW64 is not looked at; a number without a name is None. -/
theorem m32_wrong1 : ¬Loops Machine32At (fun n => turn (st "AMD64") (st "x86_64") (machine32 n)) := m32_wrong [okT ["9"]] (on "win32") (by decide +kernel)
theorem m32_wrong2 : ¬Loops Machine32At (fun n => failed "OSError" (machine32 n)) := m32_wrong [osA] (on "win32") (by decide +kernel)
theorem m32_wrong3 : ¬Loops Machine32At (fun n => orNone (machine32 n)) := m32_wrong [boom] (on "win32") (by decide +kernel)
theorem m32_wrong4 : ¬Loops Machine32At (fun n => turn (st "A") (st "B") (machine32 n)) := m32_wrong [osA] (on "win32") (by decide +kernel)
theorem m32_wrong5 : ¬Loops Machine32At (fun n => turn (st "A") .none (machine32 n)) := m32_wrong [okT ["4"]] (on "win32") (by decide +kernel)
theorem gpr_wrong {p : M V} (l s) (h : look ns (p (tell l) s) ≠ look ns (getProc (tell l) s)) : ¬L0 GetProcAt p := no0 getProc_iff ns _ _ h
/-- uname is asked on Windows too; None stays; an error is None. -/
theorem gpr_wrong1 : ¬L0 GetProcAt (seen "sys.platform" (st "linux") getProc) := gpr_wrong [] (on "win32") (by decide +kernel)
theorem gpr_wrong2 : ¬L0 GetProcAt (turn (st "") .none getProc) := gpr_wrong [] (on "linux") (by decide +kernel)
theorem gpr_wrong3 : ¬L0 GetProcAt (orNone getProc) := gpr_wrong [boom] (on "ios") (by decide +kernel)
theorem gwi_wrong {p : M V} (l s) (h : look ns (p (tell l) s) ≠ look ns (getWin32 (tell l) s)) : ¬L0 GetWin32At p := no0 getWin32_iff ns _ _ h
/-- The manufacturer comes first; _get_machine_win32 is not called when the variable is there; an OSError goes out; another error is None. -/
theorem gwi_wrong1 : ¬L0 GetWin32At (turn (st "c, m") (st "m, c") getWin32) := gwi_wrong [okT ["m", "c"]] (on "win32") (by decide +kernel)
theorem gwi_wrong2 : ¬L0 GetWin32At (without "_get_machine_win32" getWin32) := gwi_wrong [osA, okS "x"] (on "win32") (by decide +kernel)
theorem gwi_wrong3 : ¬L0 GetWin32At (failed "OSError" getWin32) := gwi_wrong [osA, okS "x"] (on "win32") (by decide +kernel)
theorem gwi_wrong4 : ¬L0 GetWin32At (orNone getWin32) := gwi_wrong [boom] (on "win32") (by decide +kernel)
theorem gvm_wrong {p : M V} (l) (h : look ns (p (tell l) e0) ≠ look ns (getVMS (tell l) e0)) : ¬L0 GetVMSAt p := no0 getVMS_iff ns _ _ h
/-- 128 is a VAX; an ImportError goes out; another error is None; another item is asked. -/
theorem gvm_wrong1 : ¬L0 GetVMSAt (turn (st "Alpha") (st "VAX") getVMS) := gvm_wrong [okN, .ok (tu [.none, .int 128])] (by decide +kernel)
theorem gvm_wrong2 : ¬L0 GetVMSAt (failed "ImportError" getVMS) := gvm_wrong [impA] (by decide +kernel)
theorem gvm_wrong3 : ¬L0 GetVMSAt (orNone getVMS) := gvm_wrong [okN, boom] (by decide +kernel)
theorem gvm_wrong4 : ¬L0 GetVMSAt (relog "vms_lib.getsyi" (fun c => { c with args := [st "SYI$_CPU"] }) getVMS) := gvm_wrong [okN, .ok (tu [.none, .int 1])] (by decide +kernel)
theorem gio_wrong {p : M V} (l s) (h : look ns (p (tell l) s) ≠ look ns (getIos (tell l) s)) : ¬L0 GetIosAt p := no0 getIos_iff ns _ _ h
/-- The simulator is a device; another name; an error is None. -/
theorem gio_wrong1 : ¬L0 GetIosAt (return st "arm64") := gio_wrong [ob 1, okS "x86_64"] (on "ios") (by decide +kernel)
theorem gio_wrong2 : ¬L0 GetIosAt (turn (st "arm64") (st "arm64e") getIos) := gio_wrong [] (have_ [("sys.implementation._multiarch", st "arm64-iphoneos")]) (by decide +kernel)
theorem gio_wrong3 : ¬L0 GetIosAt (orNone getIos) := gio_wrong [boom] (on "ios") (by decide +kernel)
theorem fro_wrong {p : M V} (l) (h : look ns (p (tell l) e0) ≠ look ns (fromSub (tell l) e0)) : ¬L0 FromSubAt p := no0 fromSub_iff ns _ _ h
/-- uname -m; the newline stays; an OSError goes out; another error is None. -/
theorem fro_wrong1 : ¬L0 FromSubAt (relog "subprocess.check_output" (fun c => { c with args := [V.list [st "uname", st "-m"]] }) fromSub) := fro_wrong [okN, okS "x\n"] (by decide +kernel)
theorem fro_wrong2 : ¬L0 FromSubAt (turn (st "x") (st "x\n") fromSub) := fro_wrong [okN, okS "x\n"] (by decide +kernel)
theorem fro_wrong3 : ¬L0 FromSubAt (failed "OSError" fromSub) := fro_wrong [okN, osA] (by decide +kernel)
theorem fro_wrong4 : ¬L0 FromSubAt (orNone fromSub) := fro_wrong [okN, boom] (by decide +kernel)

/-! ### uname_result -/
def fiveS : V := V.list (["s", "n", "r", "v", "m"].map st)
def me : S := have_ [("self", fiveS)]
def meP : S := have_ [("self", fiveS), ("self.processor", st "p")]
theorem prc_wrong {p : M V} (l s) (h : look ns (p (tell l) s) ≠ look ns (proc (tell l) s)) : ¬L0 ProcAt p := no0 proc_iff ns _ _ h
/-- It is asked each time; it is not kept; 'unknown' stays; an error is None. -/
theorem prc_wrong1 : ¬L0 ProcAt (blind (cs "self.processor") proc) := prc_wrong [] meP (by decide +kernel)
theorem prc_wrong2 : ¬L0 ProcAt (unsaved "self.processor" proc) := prc_wrong [okS "x"] me (by decide +kernel)
theorem prc_wrong3 : ¬L0 ProcAt (turn (st "") (st "unknown") proc) := prc_wrong [okS "unknown"] me (by decide +kernel)
theorem prc_wrong4 : ¬L0 ProcAt (orNone proc) := prc_wrong [boom] me (by decide +kernel)
theorem itr_wrong {p : M V} (l s) (h : look ns (p (tell l) s) ≠ look ns (iterU (tell l) s)) : ¬L0 IterUAt p := no0 iterU_iff ns _ _ h
/-- Without the processor; the processor is asked again; an error is None. -/
theorem itr_wrong1 : ¬L0 IterUAt (return iterV (["s", "n", "r", "v", "m"].map st)) := itr_wrong [] meP (by decide +kernel)
theorem itr_wrong2 : ¬L0 IterUAt (blind (cs "self.processor") iterU) := itr_wrong [] meP (by decide +kernel)
theorem itr_wrong3 : ¬L0 IterUAt (orNone iterU) := itr_wrong [boom] me (by decide +kernel)
theorem mak_wrong {p : Nat → V → M V} (v l) (h : look ns (p 9 v (tell l) e0) ≠ look ns (makeU 9 v (tell l) e0)) : ¬MakeLaw p := fun L => no0 (At := MakeUAt 9 v) makeU_iff ns _ _ h ((L v).1 9)
/-- More than five members are cut; an error is None; the processor is not looked for. -/
theorem mak_wrong1 : ¬MakeLaw (fun n v => makeU n (V.list (((listOf v).getD []).take 5))) := mak_wrong (V.list (List.replicate 6 (st "a"))) [] (by decide +kernel)
theorem mak_wrong2 : ¬MakeLaw (fun n v => orNone (makeU n v)) := mak_wrong (V.list [st "a"]) [] (by decide +kernel)
theorem mak_wrong3 : ¬MakeLaw (fun n v => without "_Processor.get" (makeU n v)) := mak_wrong fiveS [okS "x"] (by decide +kernel)
theorem ite_wrong {p : V → M V} (k l s) (h : look ns (p k (tell l) s) ≠ look ns (itemU k (tell l) s)) : ¬L1 ItemUAt p := no1 itemU_iff k ns _ _ h
/-- The key is not looked at; an error is None; the processor is asked only for the last member; a slice has no processor. -/
theorem ite_wrong1 : ¬L1 ItemUAt (fun _ => itemU (.int 0)) := ite_wrong (.int 5) [] meP (by decide +kernel)
theorem ite_wrong2 : ¬L1 ItemUAt (fun k => orNone (itemU k)) := ite_wrong (.int 6) [] meP (by decide +kernel)
theorem ite_wrong3 : ¬L1 ItemUAt (fun k => if k = .int 0 then return st "s" else itemU k) := ite_wrong (.int 0) [okS "x"] me (by decide +kernel)
theorem ite_wrong4 : ¬L1 ItemUAt (fun k => turn (tx ["m", "p"]) (tx ["m"]) (itemU k)) := ite_wrong (V.list [cls "slice", .int (-2), .none, .none]) [] meP (by decide +kernel)
theorem len_wrong {p : M V} (l s) (h : look ns (p (tell l) s) ≠ look ns (lenU (tell l) s)) : ¬L0 LenUAt p := no0 lenU_iff ns _ _ h
/-- 5; 6 without asking for the processor; an error is None. -/
theorem len_wrong1 : ¬L0 LenUAt (turn (.int 6) (.int 5) lenU) := len_wrong [] meP (by decide +kernel)
theorem len_wrong2 : ¬L0 LenUAt (return .int 6) := len_wrong [okS "x"] me (by decide +kernel)
theorem len_wrong3 : ¬L0 LenUAt (orNone lenU) := len_wrong [boom] me (by decide +kernel)
theorem red_wrong {p : M V} (l s) (h : look ns (p (tell l) s) ≠ look ns (reduceU (tell l) s)) : ¬L0 ReduceUAt p := no0 reduceU_iff ns _ _ h
/-- All six members; the processor is not asked; an error is None. -/
theorem red_wrong1 : ¬L0 ReduceUAt (do let _ ← reduceU; return tu [cls "uname_result", tx ["s", "n", "r", "v", "m", "p"]]) := red_wrong [] meP (by decide +kernel)
theorem red_wrong2 : ¬L0 ReduceUAt (return tu [cls "uname_result", tx ["s", "n", "r", "v", "m"]]) := red_wrong [okS "x"] me (by decide +kernel)
theorem red_wrong3 : ¬L0 ReduceUAt (orNone reduceU) := red_wrong [boom] me (by decide +kernel)

/-! ### uname -/
theorem una_wrong {p : Nat → M V} (l s) (h : look ns (p 9 (tell l) s) ≠ look ns (uname 9 (tell l) s)) : ¬Loops UnameAt p := fun L => no0 (At := UnameAt 9) uname_iff ns _ _ h (L.1 9)
/-- os.uname(), and the five members as _unknown_as_blank gives them -/
def unaA (l : List String) : List A := okT l :: l.map okS
def kept : S := (on "linux").put [(cs "_uname_cache", st "c")]
def attA : A := .error (builtinX "AttributeError" [] (cs "m"))
/-- The cache is not used; it is not filled; the kernel's name stays on Android; without os.uname there is an error; Vista has no name; release and version of OpenVMS stay as they are; a new Windows has no 32bit. -/
theorem una_wrong1 : ¬Loops UnameAt (fun n => seen "_uname_cache" .none (uname n)) := una_wrong (unaA ["a", "b", "c", "d", "e"]) kept (by decide +kernel)
theorem una_wrong2 : ¬Loops UnameAt (fun n => unsaved "_uname_cache" (uname n)) := una_wrong (unaA ["a", "b", "c", "d", "e"]) (on "linux") (by decide +kernel)
theorem una_wrong3 : ¬Loops UnameAt (fun n => seen "sys.platform" (st "linux") (uname n)) := una_wrong (unaA ["a", "b", "c", "d", "e"]) (on "android") (by decide +kernel)
theorem una_wrong4 : ¬Loops UnameAt (fun n => failed "AttributeError" (uname n)) := una_wrong [attA, okS "n", okT ["r", "v", "c", "t"], okS "m"] (on "win32") (by decide +kernel)
theorem una_wrong5 : ¬Loops UnameAt (fun n => relog "_unknown_as_blank" (fun c => if c.args = [st "Vista"] then { c with args := [st "Windows"] } else c) (uname n)) := una_wrong (unaA ["Microsoft", "b", "Windows", "d", "e"]) (on "linux") (by decide +kernel)
theorem una_wrong6 : ¬Loops UnameAt (fun n => relog "_unknown_as_blank" (fun c => if c.args = [st "V8"] then { c with args := [st "0"] } else c) (uname n)) := una_wrong (unaA ["OpenVMS", "b", "0", "V8", "e"]) (on "linux") (by decide +kernel)
theorem una_wrong7 : ¬Loops UnameAt (fun n => relog "_unknown_as_blank" (fun c => if c.args = [st "32bit"] then { c with args := [st ""] } else c) (uname n)) := una_wrong [attA, okS "n", okT ["r", "", "c", "t"], okS "m", okT ["win32", "r", ""]] (on "win32") (by decide +kernel)

/-! ### _sys_version and platform -/
theorem sve_wrong {p : O → M V} (v l s) (h : look ns (p v (tell l) s) ≠ look ns (sysVersion v (tell l) s)) : ¬SysLaw p := fun L => no0 (At := SysVersionAt v) sysVersion_iff ns _ _ h (L v)
def hist : S := (on "linux").put [(cs "sys._git", tx ["CPython", "b", "r"])]
/-- The answer is not kept; .0 is not put behind 3.15; the time of the build is left out; the argument is dropped; a text that is no version gives None; the branch of _git is left out. -/
theorem sve_wrong1 : ¬SysLaw (fun v => unsaved "object 0" (sysVersion v)) := sve_wrong none [] (on "linux") (by decide +kernel)
theorem sve_wrong2 : ¬SysLaw (fun v => turn (tx ["CPython", "3.15.0", "", "", "main", "", "GCC"]) (tx ["CPython", "3.15", "", "", "main", "", "GCC"]) (sysVersion v)) := sve_wrong (some (st "3.15 (main) [GCC]")) [] (on "linux") (by decide +kernel)
theorem sve_wrong3 : ¬SysLaw (fun v => turn (tx ["CPython", "3.15.0", "", "", "main", "Dec 6 15:11", "GCC"]) (tx ["CPython", "3.15.0", "", "", "main", "Dec 6", "GCC"]) (sysVersion v)) := sve_wrong (some (st "3.15 (main, Dec 6, 15:11) [GCC]")) [] (on "linux") (by decide +kernel)
theorem sve_wrong4 : ¬SysLaw (fun _ => sysVersion none) := sve_wrong (some (st "3 (a) [b]")) [] (on "linux") (by decide +kernel)
theorem sve_wrong5 : ¬SysLaw (fun v => orNone (sysVersion v)) := sve_wrong (some (st "x")) [] (on "linux") (by decide +kernel)
theorem sve_wrong6 : ¬SysLaw (fun v => blind (cs "sys._git") (sysVersion v)) := sve_wrong (some (st "3 (a) [b]")) [] hist (by decide +kernel)
theorem pla_wrong {p : O → O → M V} (a t l s) (h : look ns (p a t (tell l) s) ≠ look ns (platformM a t (tell l) s)) : ¬PlatformLaw p := fun L => no0 (At := PlatformAt a t) platformM_iff ns _ _ h (L a t)
def linA : List A := [okT ["Linux", "n", "6", "v", "x86", "x86"], okT ["glibc", "2"], okS "r"]
def sunA : List A := [okT ["SunOS", "n", "6", "v", "x86", "p"], okT ["64bit", "ELF"], okS "r"]
/-- The answer is not kept; a processor that is the machine stays; terse is dropped; aliased is dropped; an error is None; aliased is True by default. -/
theorem pla_wrong1 : ¬PlatformLaw (fun a t => unsaved "object 0" (platformM a t)) := pla_wrong none none linA (on "linux") (by decide +kernel)
theorem pla_wrong2 : ¬PlatformLaw (fun a t => relog "_platform" (fun c => { c with args := c.args.map fun v => if v = st "" then st "x86" else v }) (platformM a t)) := pla_wrong none none linA (on "linux") (by decide +kernel)
theorem pla_wrong3 : ¬PlatformLaw (fun a _ => platformM a none) := pla_wrong none (some (.bool true)) sunA (on "linux") (by decide +kernel)
theorem pla_wrong4 : ¬PlatformLaw (fun _ t => platformM none t) := pla_wrong (some (.bool true)) none sunA (on "linux") (by decide +kernel)
theorem pla_wrong5 : ¬PlatformLaw (fun a t => orNone (platformM a t)) := pla_wrong none none [boom] (on "linux") (by decide +kernel)
theorem pla_wrong6 : ¬PlatformLaw (fun a t => platformM (some (dflt a (.bool true))) t) := pla_wrong none none sunA (on "linux") (by decide +kernel)

/-! ### _parse_os_release and freedesktop_os_release -/
def new0 : S := have_ [("the next object", .int 0)]
theorem lin_wrong {p : Nat → V → M V} (v l) (h : look ns (p 9 v (tell l) new0) ≠ look ns (parseRelease 9 v (tell l) new0)) : ¬LinesLaw p := fun L => no0 (At := ParseReleaseAt 9 v) parseRelease_iff ns _ _ h ((L v).1 9)
/-- What m has made of the new dict, by f -/
def remade (f : List (V × V) → List (V × V)) (m : M V) : M V := fun w s => match m w s with | (r, t) => (r, t.put [(cs "object 0", dictV (f (((t.attrs (cs "object 0")).bind pairsOf).getD [])))])
/-- The three defaults are missing; the last line is left out; an error is None; a line that does not match is an error; an escaped character keeps its backslash. -/
theorem lin_wrong1 : ¬LinesLaw (fun n v => remade (·.drop 3) (parseRelease n v)) := lin_wrong (V.list []) [] (by decide +kernel)
theorem lin_wrong2 : ¬LinesLaw (fun n v => parseRelease n (V.list ((listOf v).getD []).dropLast)) := lin_wrong (V.list [st "ID=\"a\"\n"]) [] (by decide +kernel)
theorem lin_wrong3 : ¬LinesLaw (fun n v => orNone (parseRelease n v)) := lin_wrong (V.list [.int 5]) [] (by decide +kernel)
theorem lin_wrong4 : ¬LinesLaw (fun n v => failed "ValueError" (parseRelease n v)) := lin_wrong (V.list [st "# x"]) [] (by decide +kernel)
theorem lin_wrong5 : ¬LinesLaw (fun n v => remade (fun l => l.map fun p => if p.2 = st "a$b" then (p.1, st "a\\$b") else p) (parseRelease n v)) := lin_wrong (V.list [st "X=\"a\\$b\""]) [] (by decide +kernel)
theorem fre_wrong {p : M V} (l s) (h : look ns (p (tell l) s) ≠ look ns (osRelease (tell l) s)) : ¬L0 OsReleaseAt p := no0 osRelease_iff ns _ _ h
def etcS : S := have_ [("the next object", .int 1), ("object 0", dictV [(st "ID", st "a")]), ("_os_release_cache", refV 0)]
/-- open, __enter__, _parse_os_release, __exit__ -/
def etcA : List A := [ob 1, ob 2, .ok (refV 0), okN]
def etcN : S := have_ [("_os_release_cache", .none), ("the next object", .int 1), ("object 0", dictV [(st "ID", st "a")])]
/-- The cache itself is given; the cache is not filled; the second file is not tried; an error of both files is None; the file stays open. -/
theorem fre_wrong1 : ¬L0 OsReleaseAt (do let _ ← osRelease; return refV 0) := fre_wrong [] etcS (by decide +kernel)
theorem fre_wrong2 : ¬L0 OsReleaseAt (unsaved "_os_release_cache" osRelease) := fre_wrong etcA etcN (by decide +kernel)
theorem fre_wrong3 : ¬L0 OsReleaseAt (failed "OSError" osRelease) := fre_wrong (osA :: etcA) etcN (by decide +kernel)
theorem fre_wrong4 : ¬L0 OsReleaseAt (orNone osRelease) := fre_wrong [osA, osA] etcN (by decide +kernel)
theorem fre_wrong5 : ¬L0 OsReleaseAt (without "__exit__" osRelease) := fre_wrong etcA etcN (by decide +kernel)

/-! ### _parse_args and _main -/
theorem arg_wrong {p : V → M V} (v l) (h : look ns (p v (tell l) e0) ≠ look ns (parseArgs v (tell l) e0)) : ¬L1 ParseArgsAt p := no1 parseArgs_iff v ns _ _ h
def argA : List A := [okN, ob 1, okN, okN, okN, ob 2]
/-- The arguments are not handed on; --nonaliased stores under its own name; one of args is wanted; an error is None. -/
theorem arg_wrong1 : ¬L1 ParseArgsAt (fun _ => parseArgs .none) := arg_wrong (V.list [st "terse"]) argA (by decide +kernel)
theorem arg_wrong2 : ¬L1 ParseArgsAt (fun v => relog "add_argument" (fun c => { c with kw := c.kw.filter fun p => p.1 != cs "dest" }) (parseArgs v)) := arg_wrong .none argA (by decide +kernel)
theorem arg_wrong3 : ¬L1 ParseArgsAt (fun v => relog "add_argument" (fun c => { c with kw := c.kw.filter fun p => p.1 != cs "nargs" }) (parseArgs v)) := arg_wrong .none argA (by decide +kernel)
theorem arg_wrong4 : ¬L1 ParseArgsAt (fun v => orNone (parseArgs v)) := arg_wrong .none [boom] (by decide +kernel)
theorem mai_wrong {p : O → M V} (a l) (h : look ns (p a (tell l) e0) ≠ look ns (mainP a (tell l) e0)) (u : Usual (tell l) e0 := by usual) : ¬MainLaw p := fun L => nu0 (At := MainAt a) mainP_iff ns _ _ h u (L a)
/-- _parse_args, terse, args, aliased, args, platform, print -/
def maiA : List A := [ob 1, no_, .ok (V.list [st "terse"]), yes_, .ok (V.list [st "terse"]), okS "p"]
/-- The arguments are not handed on; platform has the two in the other order; nothing is printed; an error is None; the word nonaliased does not count. -/
theorem mai_wrong1 : ¬MainLaw (fun _ => mainP none) := mai_wrong (some (V.list [])) maiA (by decide +kernel)
theorem mai_wrong2 : ¬MainLaw (fun a => relog "platform" (fun c => { c with args := c.args.reverse }) (mainP a)) := mai_wrong none ([ob 1, no_, .ok (V.list []), yes_, .ok (V.list []), okS "p"]) (by decide +kernel)
theorem mai_wrong3 : ¬MainLaw (fun a => without "print" (mainP a)) := mai_wrong none maiA (by decide +kernel)
theorem mai_wrong4 : ¬MainLaw (fun a => orNone (mainP a)) := mai_wrong none [boom] (by decide +kernel)
theorem mai_wrong5 : ¬MainLaw (fun a => relog "platform" (fun c => { c with args := .bool true :: c.args.drop 1 }) (mainP a)) := mai_wrong none ([ob 1, yes_, yes_, .ok (V.list [st "nonaliased"]), okS "p"]) (by decide +kernel)
/-- The words are not looked for in the keys of a dict; bytes are read as a text; a float is empty. -/
theorem mai_wrong6 : ¬MainLaw (fun a => relog "platform" (fun c => { c with args := c.args.take 1 ++ [.bool false] }) (mainP a)) := mai_wrong none [ob 1, no_, .ok (dictV [(st "terse", .int 1)]), no_, okS "p"] (by decide +kernel)
theorem mai_wrong7 : ¬MainLaw (fun a => tryX (mainP a) ["TypeError"] fun _ => return .none) := mai_wrong none [ob 1, no_, .ok (bytesV (cs "terse"))] (by decide +kernel)
theorem mai_wrong8 : ¬MainLaw (fun a => tryX (mainP a) ["TypeError"] fun _ => return .none) := mai_wrong none [ob 1, yes_, yes_, .ok (Dt.Ut.fltV (Binary64.F64.ofBits 0))] (by decide +kernel)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
