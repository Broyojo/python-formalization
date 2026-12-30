import PyLean.TextLibs.Pm.HostWrong
import PyLean.TextLibs.Pm.Web2

/-! The laws of Pm/Web.lean and Pm/Web2.lean (Lib/webbrowser.py) for any function, and wrong functions that they refute -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### The laws. n is the number of turns of a loop: the law holds for each, and more turns change nothing when some are enough. -/
def RegLaw (p : V → V → O → O → M V) : Prop := ∀ a b i f, U0 (RegisterAt a b i f) (p a b i f)
def GetLaw (p : Nat → O → M V) : Prop := ∀ u, ULoops (fun n => GetAt n u) fun n => p n u
/-- f(url, new=0, autoraise=True) with a loop, and without -/
def TurnLaw (At : Nat → V → O → O → World → S → R V → Prop) (p : Nat → V → O → O → M V) : Prop := ∀ u a b, Loops (fun n => At n u a b) fun n => p n u a b
def UrlLaw (At : V → O → O → World → S → R V → Prop) (p : V → O → O → M V) : Prop := ∀ u a b, L0 (At u a b) (p u a b)
def LeftLaw (At : O → World → S → R V → Prop) (p : O → M V) : Prop := ∀ a, L0 (At a) (p a)
def SynLaw (p : V → O → M V) : Prop := ∀ b f, U0 (SynthesizeAt b f) (p b f)
def InvokeLaw (p : V → V → V → O → M V) : Prop := ∀ a r b u, L0 (InvokeAt a r b u) (p a r b u)

/-- register; get; open, open_new, open_new_tab; _synthesize -/
def RegistryHere : Prop := RegLaw register ∧ GetLaw getB ∧ (TurnLaw OpenAt openB ∧ L1 OpenNewAt openNew ∧ L1 OpenTabAt openTab) ∧ SynLaw synthesize
theorem registryHere : RegistryHere := ⟨fun _ _ _ _ _ _ _ => register_iff.2 rfl, fun u => ⟨fun _ _ _ _ => getB_iff.2 rfl, getB_settled u⟩, ⟨fun u a b => ⟨fun _ _ _ => openB_iff.2 rfl, openB_settled u a b⟩, fun _ _ _ => openNew_iff.2 rfl, fun _ _ _ => openTab_iff.2 rfl⟩, fun _ _ _ _ _ => synthesize_iff.2 rfl⟩
/-- __init__, open, open_new, open_new_tab and _check_url of BaseBrowser; __init__ and open of GenericBrowser; open of BackgroundBrowser; _invoke and open of UnixBrowser; open of Konqueror -/
def BrowsersHere : Prop := (LeftLaw BaseInitAt baseInit ∧ UrlLaw BaseOpenAt baseOpen ∧ L1 BaseNewAt baseNew ∧ L1 BaseTabAt baseTab ∧ L1 CheckUrlAt checkUrl) ∧ (L1 GenericInitAt genericInit ∧ TurnLaw GenericOpenAt genericOpen) ∧ TurnLaw BackgroundOpenAt backgroundOpen ∧
  (InvokeLaw invoke ∧ TurnLaw UnixOpenAt unixOpen) ∧ UrlLaw KonqOpenAt konqOpen
theorem browsersHere : BrowsersHere := ⟨⟨fun _ _ _ => baseInit_iff.2 rfl, fun _ _ _ _ _ => baseOpen_iff.2 rfl, fun _ _ _ => baseNew_iff.2 rfl, fun _ _ _ => baseTab_iff.2 rfl, fun _ _ _ => checkUrl_iff.2 rfl⟩,
  ⟨fun _ _ _ => genericInit_iff.2 rfl, fun u a b => ⟨fun _ _ _ => genericOpen_iff.2 rfl, genericOpen_settled u a b⟩⟩, fun u a b => ⟨fun _ _ _ => backgroundOpen_iff.2 rfl, backgroundOpen_settled u a b⟩,
  ⟨fun _ _ _ _ _ _ => invoke_iff.2 rfl, fun u a b => ⟨fun _ _ _ => unixOpen_iff.2 rfl, unixOpen_settled u a b⟩⟩, fun _ _ _ _ _ => konqOpen_iff.2 rfl⟩
/-- register_X_browsers; register_standard_browsers; WindowsDefault.open; _macos_default_browser_bundle_id and MacOS.open; __init__ and open of MacOSXOSAScript; IOSBrowser.open; parse_args and main -/
def SystemsWeb : Prop := L0 XBrowsersAt xBrowsers ∧ U0 StandardAt standard ∧ UrlLaw WindowsOpenAt windowsOpen ∧ (Loops BundleIdAt bundleId ∧ UrlLaw MacOpenAt macOpen) ∧ (LeftLaw OsaInitAt osaInit ∧ UrlLaw OsaOpenAt osaOpen) ∧ UrlLaw IosOpenAt iosOpen ∧ L1 ParseWAt parseW ∧ LeftLaw MainWAt mainW
theorem systemsWeb : SystemsWeb := ⟨fun _ _ => xBrowsers_iff.2 rfl, fun _ _ _ => standard_iff.2 rfl, fun _ _ _ _ _ => windowsOpen_iff.2 rfl, ⟨⟨fun _ _ _ => bundleId_iff.2 rfl, bundleId_settled⟩, fun _ _ _ _ _ => macOpen_iff.2 rfl⟩,
  ⟨fun _ _ _ => osaInit_iff.2 rfl, fun _ _ _ _ _ => osaOpen_iff.2 rfl⟩, fun _ _ _ _ _ => iosOpen_iff.2 rfl, fun _ _ _ => parseW_iff.2 rfl, fun _ _ _ => mainW_iff.2 rfl⟩

/-! ### What the wrong functions are made of -/
def nw : List String := ["_tryorder", "_browsers", "_os_preferred_browser", "object 0", "object 1", "object 2", "self.name", "self.args", "self.basename"]
/-- Another function is called in the place of f. -/
def rename (f g : String) (m : M V) : M V := relog f (fun c => { c with fn := cs g }) m
/-- f gets no arguments by name. -/
def noKw (f : String) (m : M V) : M V := relog f (fun c => { c with kw := [] }) m
/-- The arguments of f are changed. -/
def withArgs (f : String) (g : List V → List V) (m : M V) : M V := relog f (fun c => { c with args := g c.args }) m
def calm (c : String) (v : V) (m : M V) : M V := tryX m [c] fun _ => return v
def held (l : List (String × V)) : S := have_ (l ++ [("_tryorder", refV 0), ("_browsers", refV 1), ("object 0", V.list [st "a", st "b"]), ("object 1", dictV [(st "a", V.list [.none, .obj 7]), (st "b", V.list [.obj 8, .none])]), ("_lock", .obj 9), ("_os_preferred_browser", .none), ("the next object", .int 2),
  ("sys.platform", st "linux"), ("os.pathsep", st ":"), ("os.environ", dictV []), ("self.name", st "n"), ("self.args", V.list [st "%s"]), ("self.remote_args", V.list [st "%action", st "%s"]), ("self.remote_action", st ""), ("self.remote_action_newwin", st "-w"), ("self.remote_action_newtab", .none),
  ("self.raise_opts", V.list [st "-noraise", st ""]), ("self.background", .bool true), ("self.redirect_stdout", .bool true), ("self._BUNDLE_IDS", dictV [(st "safari", st "com.S")]), ("objc", .obj 6)])
def h0 : S := held []
def int_ (n : Int) : A := .ok (.int n)
def timeoutA : A := .error (builtinX "TimeoutExpired" [])
def http : V := st "http:x"


/-! ### register -/
/-- The instance is not kept. -/
theorem reg_wrong1 : ¬RegLaw (fun a b _ p => register a b none p) := fun L =>
  nu0 (At := RegisterAt (st "A") .none (some (.obj 3)) none) register_iff nw (tell []) (h0) (by decide +kernel) (by usual) (L (st "A") .none (some (.obj 3)) none)
/-- The order gets the small name. -/
theorem reg_wrong2 : ¬RegLaw (fun a b i p => register (if a = st "A" then st "a" else a) b i p) := fun L =>
  nu0 (At := RegisterAt (st "A") .none none none) register_iff nw (tell []) (h0) (by decide +kernel) (by usual) (L (st "A") .none none none)
/-- A preferred browser goes to the end. -/
theorem reg_wrong3 : ¬RegLaw (fun a b i _ => register a b i none) := fun L =>
  nu0 (At := RegisterAt (st "A") .none none (some (.bool true))) register_iff nw (tell []) (h0) (by decide +kernel) (by usual) (L (st "A") .none none (some (.bool true)))
/-- The browser of the system is not looked at. -/
theorem reg_wrong4 : ¬RegLaw (fun a b i p => seen "_os_preferred_browser" .none (register a b i p)) := fun L =>
  nu0 (At := RegisterAt (st "f") .none none none) register_iff nw (tell []) ((held [("_os_preferred_browser", st "f.desktop")])) (by decide +kernel) (by usual) (L (st "f") .none none none)
/-- The browsers of the system are not registered first. -/
theorem reg_wrong5 : ¬RegLaw (fun a b i p => without "register_standard_browsers" (register a b i p)) := fun L =>
  nu0 (At := RegisterAt (st "A") .none none none) register_iff nw (tell []) ((held [("_tryorder", .none)])) (by decide +kernel) (by usual) (L (st "A") .none none none)
/-- No lock is taken. -/
theorem reg_wrong6 : ¬RegLaw (fun a b i p => without "__enter__" (register a b i p)) := fun L =>
  nu0 (At := RegisterAt (st "A") .none none none) register_iff nw (tell []) (h0) (by decide +kernel) (by usual) (L (st "A") .none none none)

/-! ### get -/
/-- The argument is not looked at. -/
theorem get_wrong1 : ¬GetLaw (fun n _ => getB n none) := fun L =>
  nu0 (At := GetAt 5 (some (st "b"))) getB_iff nw (tell [ob 5]) (h0) (by decide +kernel) (by usual) ((L (some (st "b"))).1 5)
/-- A command that ends with & runs in the foreground. -/
theorem get_wrong2 : ¬GetLaw (fun n u => rename "BackgroundBrowser" "GenericBrowser" (getB n u)) := fun L =>
  nu0 (At := GetAt 5 (some (st "a %s &"))) getB_iff nw (tell [.ok (V.list [st "a", st "%s", st "&"])]) (h0) (by decide +kernel) (by usual) ((L (some (st "a %s &"))).1 5)
/-- None in the place of the Error -/
theorem get_wrong3 : ¬GetLaw (fun n u => calm "Error" .none (getB n u)) := fun L =>
  nu0 (At := GetAt 5 none) getB_iff nw (tell []) ((held [("object 0", V.list [])])) (by decide +kernel) (by usual) ((L none).1 5)
/-- An unknown name is not made from another browser. -/
theorem get_wrong4 : ¬GetLaw (fun n u => without "_synthesize" (getB n u)) := fun L =>
  nu0 (At := GetAt 5 (some (st "x"))) getB_iff nw (tell [.ok (V.list [.none, .obj 5])]) (h0) (by decide +kernel) (by usual) ((L (some (st "x"))).1 5)
/-- The class is given and not called. -/
theorem get_wrong5 : ¬GetLaw (fun n u => turn (.obj 5) (.obj 8) (getB n u)) := fun L =>
  nu0 (At := GetAt 5 (some (st "b"))) getB_iff nw (tell [ob 5]) (h0) (by decide +kernel) (by usual) ((L (some (st "b"))).1 5)

/-! ### open -/
/-- new is 1 when it is left out. -/
theorem opn_wrong1 : ¬TurnLaw OpenAt (fun n u a b => openB n u (some (dflt a (.int 1))) b) := fun L =>
  no0 (At := OpenAt 5 http none none) openB_iff nw (tell [ob 5, yes_]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- autoraise is dropped. -/
theorem opn_wrong2 : ¬TurnLaw OpenAt (fun n u a _ => openB n u a none) := fun L =>
  no0 (At := OpenAt 5 http none (some (.bool false))) openB_iff nw (tell [ob 5, yes_]) (h0) (by decide +kernel) ((L http none (some (.bool false))).1 5)
/-- True when no browser has opened the url -/
theorem opn_wrong3 : ¬TurnLaw OpenAt (fun n u a b => turn (.bool false) (.bool true) (openB n u a b)) := fun L =>
  no0 (At := OpenAt 5 http none none) openB_iff nw (tell [ob 5, no_, ob 5, no_]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- Only the first browser is tried. -/
theorem opn_wrong4 : ¬TurnLaw OpenAt (fun n u a b => blind (cs "object 0") (openB n u a b)) := fun L =>
  no0 (At := OpenAt 5 http none none) openB_iff nw (tell [ob 5, no_, ob 5, yes_]) (h0) (by decide +kernel) ((L http none none).1 5)

/-! ### open_new -/
/-- Another place -/
theorem onw_wrong1 : ¬L1 OpenNewAt (fun u => call "open" [u, .int 2]) := fun L =>
  no0 (At := OpenNewAt http) openNew_iff nw (tell []) (h0) (by decide +kernel) (L http)
/-- The place is left out. -/
theorem onw_wrong2 : ¬L1 OpenNewAt (fun u => call "open" [u]) := fun L =>
  no0 (At := OpenNewAt http) openNew_iff nw (tell []) (h0) (by decide +kernel) (L http)
/-- The answer is not given back. -/
theorem onw_wrong3 : ¬L1 OpenNewAt (fun u => do let _ ← call "open" [u, .int 1]; return .none) := fun L =>
  no0 (At := OpenNewAt http) openNew_iff nw (tell [yes_]) (h0) (by decide +kernel) (L http)

/-! ### open_new_tab -/
/-- Another place -/
theorem otb_wrong1 : ¬L1 OpenTabAt (fun u => call "open" [u, .int 1]) := fun L =>
  no0 (At := OpenTabAt http) openTab_iff nw (tell []) (h0) (by decide +kernel) (L http)
/-- The place is left out. -/
theorem otb_wrong2 : ¬L1 OpenTabAt (fun u => call "open" [u]) := fun L =>
  no0 (At := OpenTabAt http) openTab_iff nw (tell []) (h0) (by decide +kernel) (L http)
/-- The answer is not given back. -/
theorem otb_wrong3 : ¬L1 OpenTabAt (fun u => do let _ ← call "open" [u, .int 2]; return .none) := fun L =>
  no0 (At := OpenTabAt http) openTab_iff nw (tell [yes_]) (h0) (by decide +kernel) (L http)

/-! ### BaseBrowser.open_new -/
/-- Another place -/
theorem bnw_wrong1 : ¬L1 BaseNewAt (fun u => call "self.open" [u, .int 2]) := fun L =>
  no0 (At := BaseNewAt http) baseNew_iff nw (tell []) (h0) (by decide +kernel) (L http)
/-- The place is left out. -/
theorem bnw_wrong2 : ¬L1 BaseNewAt (fun u => call "self.open" [u]) := fun L =>
  no0 (At := BaseNewAt http) baseNew_iff nw (tell []) (h0) (by decide +kernel) (L http)
/-- The answer is not given back. -/
theorem bnw_wrong3 : ¬L1 BaseNewAt (fun u => do let _ ← call "self.open" [u, .int 1]; return .none) := fun L =>
  no0 (At := BaseNewAt http) baseNew_iff nw (tell [yes_]) (h0) (by decide +kernel) (L http)

/-! ### BaseBrowser.open_new_tab -/
/-- Another place -/
theorem btb_wrong1 : ¬L1 BaseTabAt (fun u => call "self.open" [u, .int 1]) := fun L =>
  no0 (At := BaseTabAt http) baseTab_iff nw (tell []) (h0) (by decide +kernel) (L http)
/-- The place is left out. -/
theorem btb_wrong2 : ¬L1 BaseTabAt (fun u => call "self.open" [u]) := fun L =>
  no0 (At := BaseTabAt http) baseTab_iff nw (tell []) (h0) (by decide +kernel) (L http)
/-- The answer is not given back. -/
theorem btb_wrong3 : ¬L1 BaseTabAt (fun u => do let _ ← call "self.open" [u, .int 2]; return .none) := fun L =>
  no0 (At := BaseTabAt http) baseTab_iff nw (tell [yes_]) (h0) (by decide +kernel) (L http)

/-! ### _synthesize -/
/-- preferred is dropped. -/
theorem syn_wrong1 : ¬SynLaw (fun b _ => synthesize b none) := fun L =>
  nu0 (At := SynthesizeAt (st "/a") (some (.bool true))) synthesize_iff nw (tell [.ok (st "/a"), .ok (st "a"), yes_, .ok (st "a"), okN, ob 4, okN, .ok (st "a"), okN, okN]) (h0) (by decide +kernel) (by usual) (L (st "/a") (some (.bool true)))
/-- A program that is not there is taken too. -/
theorem syn_wrong2 : ¬SynLaw (fun b f => without "shutil.which" (synthesize b f)) := fun L =>
  nu0 (At := SynthesizeAt (st "/a") none) synthesize_iff nw (tell [.ok (st "/a"), .ok (st "a"), yes_, .ok (st "a"), okN, ob 4, okN, .ok (st "a"), okN, okN]) (h0) (by decide +kernel) (by usual) (L (st "/a") none)
/-- The browser that is there is changed, not a copy. -/
theorem syn_wrong3 : ¬SynLaw (fun b f => without "copy.copy" (synthesize b f)) := fun L =>
  nu0 (At := SynthesizeAt (st "/a") none) synthesize_iff nw (tell [.ok (st "/a"), .ok (st "a"), yes_, .ok (st "a"), okN, ob 4, okN, .ok (st "a"), okN, okN]) (h0) (by decide +kernel) (by usual) (L (st "/a") none)
/-- The pair is turned around. -/
theorem syn_wrong4 : ¬SynLaw (fun b f => turn (V.list [.none, .obj 4]) (V.list [.obj 4, .none]) (synthesize b f)) := fun L =>
  nu0 (At := SynthesizeAt (st "/a") none) synthesize_iff nw (tell [.ok (st "/a"), .ok (st "a"), yes_, .ok (st "a"), okN, ob 4, okN, .ok (st "a"), okN, okN]) (h0) (by decide +kernel) (by usual) (L (st "/a") none)
/-- The new browser is not registered. -/
theorem syn_wrong5 : ¬SynLaw (fun b f => without "register" (synthesize b f)) := fun L =>
  nu0 (At := SynthesizeAt (st "/a") none) synthesize_iff nw (tell [.ok (st "/a"), .ok (st "a"), yes_, .ok (st "a"), okN, ob 4, okN, .ok (st "a"), okN, okN]) (h0) (by decide +kernel) (by usual) (L (st "/a") none)
/-- A browser with another basename is taken too. -/
theorem syn_wrong6 : ¬SynLaw (fun b f => turn noPair (V.list [.none, .obj 7]) (synthesize b f)) := fun L =>
  nu0 (At := SynthesizeAt (st "/a") none) synthesize_iff nw (tell [.ok (st "/a"), .ok (st "a"), yes_, .ok (st "x")]) (h0) (by decide +kernel) (by usual) (L (st "/a") none)

/-! ### BaseBrowser.__init__ -/
/-- None is the default. -/
theorem bin_wrong1 : ¬LeftLaw BaseInitAt (fun a => baseInit (some (dflt a .none))) := fun L =>
  no0 (At := BaseInitAt none) baseInit_iff nw (tell []) (h0) (by decide +kernel) (L none)
/-- basename is not set. -/
theorem bin_wrong2 : ¬LeftLaw BaseInitAt (fun a => keep [("self.name", dflt a (st ""))]) := fun L =>
  no0 (At := BaseInitAt none) baseInit_iff nw (tell []) (h0) (by decide +kernel) (L none)
/-- The name is dropped. -/
theorem bin_wrong3 : ¬LeftLaw BaseInitAt (fun _ => baseInit none) := fun L =>
  no0 (At := BaseInitAt (some (st "x"))) baseInit_iff nw (tell []) (h0) (by decide +kernel) (L (some (st "x")))

/-! ### BaseBrowser.open -/
/-- False in the place of the error -/
theorem bop_wrong1 : ¬UrlLaw BaseOpenAt (fun _ _ _ => return .bool false) := fun L =>
  no0 (At := BaseOpenAt http none none) baseOpen_iff nw (tell []) (h0) (by decide +kernel) (L http none none)
/-- The error has a text. -/
theorem bop_wrong2 : ¬UrlLaw BaseOpenAt (fun _ _ _ => raise (builtinX "NotImplementedError" ["RuntimeError"] (cs "open"))) := fun L =>
  no0 (At := BaseOpenAt http none none) baseOpen_iff nw (tell []) (h0) (by decide +kernel) (L http none none)
/-- An empty url is let through. -/
theorem bop_wrong3 : ¬UrlLaw BaseOpenAt (fun u _ _ => ifV u (raise (builtinX "NotImplementedError" ["RuntimeError"])) (return .none)) := fun L =>
  no0 (At := BaseOpenAt (st "") none none) baseOpen_iff nw (tell []) (h0) (by decide +kernel) (L (st "") none none)

/-! ### BaseBrowser._check_url -/
/-- Blanks before the dash are not looked over. -/
theorem chk_wrong1 : ¬L1 CheckUrlAt (fun u => do let b ← startsT "-" u; ifV b (checkUrl u) (return .none)) := fun L =>
  no0 (At := CheckUrlAt (st " -a")) checkUrl_iff nw (tell []) (h0) (by decide +kernel) (L (st " -a"))
/-- A dash is let through. -/
theorem chk_wrong2 : ¬L1 CheckUrlAt (fun u => calm "ValueError" .none (checkUrl u)) := fun L =>
  no0 (At := CheckUrlAt (st "-a")) checkUrl_iff nw (tell []) (h0) (by decide +kernel) (L (st "-a"))
/-- The url is in the text without quotation marks. -/
theorem chk_wrong3 : ¬L1 CheckUrlAt (fun u => tryX (checkUrl u) ["ValueError"] fun _ => do let t ← fmt u; raise (builtinX "ValueError" [] (cs "Invalid URL (leading dash disallowed): " ++ t))) := fun L =>
  no0 (At := CheckUrlAt (st "-a")) checkUrl_iff nw (tell []) (h0) (by decide +kernel) (L (st "-a"))
/-- A %action at the head is refused too. -/
theorem chk_wrong4 : ¬L1 CheckUrlAt (fun u => do let b ← startsT "%" u; ifV b (raise (builtinX "ValueError" [])) (checkUrl u)) := fun L =>
  no0 (At := CheckUrlAt (st "%action")) checkUrl_iff nw (tell []) (h0) (by decide +kernel) (L (st "%action"))
/-- The url is given back. -/
theorem chk_wrong5 : ¬L1 CheckUrlAt (fun u => do let _ ← checkUrl u; return u) := fun L =>
  no0 (At := CheckUrlAt http) checkUrl_iff nw (tell []) (h0) (by decide +kernel) (L http)

/-! ### GenericBrowser.__init__ -/
/-- The arguments keep the name. -/
theorem gin_wrong1 : ¬L1 GenericInitAt (fun a => do let r ← genericInit a; let _ ← keep [("self.args", a)]; return r) := fun L =>
  no0 (At := GenericInitAt (V.list [st "a", st "b"])) genericInit_iff nw (tell []) (h0) (by decide +kernel) (L (V.list [st "a", st "b"]))
/-- A text has no arguments. -/
theorem gin_wrong2 : ¬L1 GenericInitAt (fun a => do let r ← genericInit a; let _ ← keep [("self.args", V.list [])]; return r) := fun L =>
  no0 (At := GenericInitAt (st "a")) genericInit_iff nw (tell []) (h0) (by decide +kernel) (L (st "a"))
/-- The basename is the whole name. -/
theorem gin_wrong3 : ¬L1 GenericInitAt (fun a => do let r ← genericInit a; let n ← ownA "self.name" "GenericBrowser"; let _ ← keep [("self.basename", n)]; return r) := fun L =>
  no0 (At := GenericInitAt (st "/a")) genericInit_iff nw (tell [.ok (st "a")]) (h0) (by decide +kernel) (L (st "/a"))
/-- An empty list is let through. -/
theorem gin_wrong4 : ¬L1 GenericInitAt (fun a => calm "IndexError" .none (genericInit a)) := fun L =>
  no0 (At := GenericInitAt (V.list [])) genericInit_iff nw (tell []) (h0) (by decide +kernel) (L (V.list []))

/-! ### GenericBrowser.open -/
/-- False for a success -/
theorem gop_wrong1 : ¬TurnLaw GenericOpenAt (fun n u a b => turn (.bool true) (.bool false) (genericOpen n u a b)) := fun L =>
  no0 (At := GenericOpenAt 5 http none none) genericOpen_iff nw (tell [okN, okN, ob 5, int_ 0]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- An OSError goes out. -/
theorem gop_wrong2 : ¬TurnLaw GenericOpenAt (fun n u a b => do let r ← genericOpen n u a b; if r = .bool false then raise (builtinX "OSError" []) else return r) := fun L =>
  no0 (At := GenericOpenAt 5 http none none) genericOpen_iff nw (tell [okN, okN, osA]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- The url is not checked. -/
theorem gop_wrong3 : ¬TurnLaw GenericOpenAt (fun n u a b => without "self._check_url" (genericOpen n u a b)) := fun L =>
  no0 (At := GenericOpenAt 5 http none none) genericOpen_iff nw (tell [okN, okN, ob 5, int_ 0]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- close_fds is left out. -/
theorem gop_wrong4 : ¬TurnLaw GenericOpenAt (fun n u a b => noKw "subprocess.Popen" (genericOpen n u a b)) := fun L =>
  no0 (At := GenericOpenAt 5 http none none) genericOpen_iff nw (tell [okN, okN, ob 5, int_ 0]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- The program is not waited for. -/
theorem gop_wrong5 : ¬TurnLaw GenericOpenAt (fun n u a b => rename "wait" "poll" (genericOpen n u a b)) := fun L =>
  no0 (At := GenericOpenAt 5 http none none) genericOpen_iff nw (tell [okN, okN, ob 5, int_ 0]) (h0) (by decide +kernel) ((L http none none).1 5)

/-! ### BackgroundBrowser.open -/
/-- The program is waited for. -/
theorem bgo_wrong1 : ¬TurnLaw BackgroundOpenAt (fun n u a b => rename "poll" "wait" (backgroundOpen n u a b)) := fun L =>
  no0 (At := BackgroundOpenAt 5 http none none) backgroundOpen_iff nw (tell [okN, okN, ob 5, okN]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- start_new_session is left out. -/
theorem bgo_wrong2 : ¬TurnLaw BackgroundOpenAt (fun n u a b => relog "subprocess.Popen" (fun c => { c with kw := c.kw.take 1 }) (backgroundOpen n u a b)) := fun L =>
  no0 (At := BackgroundOpenAt 5 http none none) backgroundOpen_iff nw (tell [okN, okN, ob 5, okN]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- False for a program that runs -/
theorem bgo_wrong3 : ¬TurnLaw BackgroundOpenAt (fun n u a b => turn (.bool true) (.bool false) (backgroundOpen n u a b)) := fun L =>
  no0 (At := BackgroundOpenAt 5 http none none) backgroundOpen_iff nw (tell [okN, okN, ob 5, okN]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- The check comes before the command is made. -/
theorem bgo_wrong4 : ¬TurnLaw BackgroundOpenAt (fun n u a b => do let _ ← audited u; backgroundOpen n u a b) := fun L =>
  no0 (At := BackgroundOpenAt 5 (.int 5) none none) backgroundOpen_iff nw (tell [okN, okN, ob 5, okN]) (h0) (by decide +kernel) ((L (.int 5) none none).1 5)
/-- An OSError goes out. -/
theorem bgo_wrong5 : ¬TurnLaw BackgroundOpenAt (fun n u a b => do let r ← backgroundOpen n u a b; if r = .bool false then raise (builtinX "OSError" []) else return r) := fun L =>
  no0 (At := BackgroundOpenAt 5 http none none) backgroundOpen_iff nw (tell [okN, okN, osA]) (h0) (by decide +kernel) ((L http none none).1 5)

/-! ### UnixBrowser._invoke -/
/-- Ten seconds -/
theorem inv_wrong1 : ¬InvokeLaw (fun a r b u => withArgs "wait" (fun l => l.take 1 ++ [.int 10]) (invoke a r b u)) := fun L =>
  no0 (At := InvokeAt (V.list [st "u"]) (.bool true) (.bool false) none) invoke_iff nw (tell [ob 5, int_ 0]) (h0) (by decide +kernel) (L (V.list [st "u"]) (.bool true) (.bool false) none)
/-- A call that lasts longer has failed. -/
theorem inv_wrong2 : ¬InvokeLaw (fun a r b u => turn (.bool true) (.bool false) (invoke a r b u)) := fun L =>
  no0 (At := InvokeAt (V.list [st "u"]) (.bool true) (.bool false) none) invoke_iff nw (tell [ob 5, timeoutA]) (h0) (by decide +kernel) (L (V.list [st "u"]) (.bool true) (.bool false) none)
/-- The window is raised in each case. -/
theorem inv_wrong3 : ¬InvokeLaw (fun a r _ u => invoke a r (.bool true) u) := fun L =>
  no0 (At := InvokeAt (V.list [st "u"]) (.bool true) (.bool false) none) invoke_iff nw (tell [ob 5, int_ 0]) (h0) (by decide +kernel) (L (V.list [st "u"]) (.bool true) (.bool false) none)
/-- redirect_stdout is not looked at. -/
theorem inv_wrong4 : ¬InvokeLaw (fun a r b u => seen "self.redirect_stdout" (.bool true) (invoke a r b u)) := fun L =>
  no0 (At := InvokeAt (V.list [st "u"]) (.bool true) (.bool false) none) invoke_iff nw (tell [ob 5, int_ 0]) ((held [("self.redirect_stdout", .bool false)])) (by decide +kernel) (L (V.list [st "u"]) (.bool true) (.bool false) none)
/-- A browser of the terminal gets no input. -/
theorem inv_wrong5 : ¬InvokeLaw (fun a r b u => relog "subprocess.Popen" (fun c => { c with kw := quiet4 }) (invoke a r b u)) := fun L =>
  no0 (At := InvokeAt (V.list [st "u"]) (.bool false) (.bool false) none) invoke_iff nw (tell [ob 5, int_ 0]) ((held [("self.background", .bool false)])) (by decide +kernel) (L (V.list [st "u"]) (.bool false) (.bool false) none)
/-- False for a browser that runs in the background -/
theorem inv_wrong6 : ¬InvokeLaw (fun a r b u => turn (.bool true) (.bool false) (invoke a r b u)) := fun L =>
  no0 (At := InvokeAt (V.list [st "u"]) (.bool false) (.bool false) none) invoke_iff nw (tell [ob 5, okN]) (h0) (by decide +kernel) (L (V.list [st "u"]) (.bool false) (.bool false) none)

/-- int() refuses each text with a character beyond ASCII, or does not say which text it was. -/
def inv7 (f : V → M V) : V → V → V → O → M V := fun a r b u => match textOf b with | some t => (if t.any (fun c => decide (128 ≤ c)) = true then f b else invoke a r b u) | none => invoke a r b u
theorem inv_wrong7 : ¬InvokeLaw (inv7 fun _ => raise badShape) := fun L =>
  no0 (At := InvokeAt (V.list [st "u"]) (.bool true) (.str [65297]) none) invoke_iff nw (tell [ob 5, int_ 0]) (h0) (by decide +kernel) (L (V.list [st "u"]) (.bool true) (.str [65297]) none)
theorem inv_wrong8 : ¬InvokeLaw (inv7 fun _ => raise (Ft.valueT (cs "invalid literal for int() with base 10: '?'"))) := fun L =>
  no0 (At := InvokeAt (V.list [st "u"]) (.bool true) (.str [233]) none) invoke_iff nw (tell [ob 5, int_ 0]) (h0) (by decide +kernel) (L (V.list [st "u"]) (.bool true) (.str [233]) none)
/-- The number is not used: the first of raise_opts is taken for the digit 1 of another script. -/
theorem inv_wrong9 : ¬InvokeLaw (inv7 fun _ => invoke (V.list [st "u"]) (.bool true) (.int 0) none) := fun L =>
  no0 (At := InvokeAt (V.list [st "u"]) (.bool true) (.str [8195, 1633]) none) invoke_iff nw (tell [ob 5, int_ 0]) (h0) (by decide +kernel) (L (V.list [st "u"]) (.bool true) (.str [8195, 1633]) none)

/-! ### UnixBrowser.open -/
/-- A new window when new is left out -/
theorem uop_wrong1 : ¬TurnLaw UnixOpenAt (fun n u a b => unixOpen n u (some (dflt a (.int 1))) b) := fun L =>
  no0 (At := UnixOpenAt 5 http none none) unixOpen_iff nw (tell [okN, okN, yes_]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- autoraise is dropped. -/
theorem uop_wrong2 : ¬TurnLaw UnixOpenAt (fun n u a _ => unixOpen n u a none) := fun L =>
  no0 (At := UnixOpenAt 5 http none (some (.bool false))) unixOpen_iff nw (tell [okN, okN, yes_]) (h0) (by decide +kernel) ((L http none (some (.bool false))).1 5)
/-- The url is checked as it was given. -/
theorem uop_wrong3 : ¬TurnLaw UnixOpenAt (fun n u a b => withArgs "self._check_url" (fun _ => [u]) (unixOpen n u a b)) := fun L =>
  no0 (At := UnixOpenAt 5 (st "%action-x") none none) unixOpen_iff nw (tell [okN, okN, yes_]) (h0) (by decide +kernel) ((L (st "%action-x") none none).1 5)
/-- A new of 3 is a new page. -/
theorem uop_wrong4 : ¬TurnLaw UnixOpenAt (fun n u a b => unixOpen n u (if a = some (.int 3) then some (.int 2) else a) b) := fun L =>
  no0 (At := UnixOpenAt 5 http (some (.int 3)) none) unixOpen_iff nw (tell [okN, okN, yes_]) (h0) (by decide +kernel) ((L http (some (.int 3)) none).1 5)
/-- No second try -/
theorem uop_wrong5 : ¬TurnLaw UnixOpenAt (fun n u a b => without "self._invoke" (unixOpen n u a b)) := fun L =>
  no0 (At := UnixOpenAt 5 http none none) unixOpen_iff nw (tell [okN, okN, no_, yes_]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- False when the second try has succeeded -/
theorem uop_wrong6 : ¬TurnLaw UnixOpenAt (fun n u a b => turn (.bool true) (.bool false) (unixOpen n u a b)) := fun L =>
  no0 (At := UnixOpenAt 5 http none none) unixOpen_iff nw (tell [okN, okN, no_, yes_]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- An empty argument stays. -/
theorem uop_wrong7 : ¬TurnLaw UnixOpenAt (fun n u a b => withArgs "self._invoke" (fun l => V.list [st "", u] :: l.drop 1) (unixOpen n u a b)) := fun L =>
  no0 (At := UnixOpenAt 5 http none none) unixOpen_iff nw (tell [okN, okN, yes_]) (h0) (by decide +kernel) ((L http none none).1 5)
/-- Without an action for a new page the plain one is taken. -/
theorem uop_wrong8 : ¬TurnLaw UnixOpenAt (fun n u a b => unixOpen n u (if a = some (.int 2) then some (.int 0) else a) b) := fun L =>
  no0 (At := UnixOpenAt 5 http (some (.int 2)) none) unixOpen_iff nw (tell [okN, okN, yes_]) (h0) (by decide +kernel) ((L http (some (.int 2)) none).1 5)

/-! ### Konqueror.open -/
/-- A new window is a new page. -/
theorem kon_wrong1 : ¬UrlLaw KonqOpenAt (fun u a b => konqOpen u (if a = some (.int 1) then some (.int 2) else a) b) := fun L =>
  no0 (At := KonqOpenAt http (some (.int 1)) none) konqOpen_iff nw (tell [okN, okN, ob 5]) (h0) (by decide +kernel) (L http (some (.int 1)) none)
/-- new is dropped. -/
theorem kon_wrong2 : ¬UrlLaw KonqOpenAt (fun u _ b => konqOpen u none b) := fun L =>
  no0 (At := KonqOpenAt http (some (.int 2)) none) konqOpen_iff nw (tell [okN, okN, ob 5]) (h0) (by decide +kernel) (L http (some (.int 2)) none)
/-- kfmclient is not waited for. -/
theorem kon_wrong3 : ¬UrlLaw KonqOpenAt (fun u a b => without "wait" (konqOpen u a b)) := fun L =>
  no0 (At := KonqOpenAt http none none) konqOpen_iff nw (tell [okN, okN, ob 5]) (h0) (by decide +kernel) (L http none none)
/-- konqueror is asked and not kfm, when it has ended. -/
theorem kon_wrong4 : ¬UrlLaw KonqOpenAt (fun u a b => turn (.bool true) (.bool false) (konqOpen u a b)) := fun L =>
  no0 (At := KonqOpenAt http none none) konqOpen_iff nw (tell [okN, okN, osA, ob 5, int_ 1, ob 5, okN]) (h0) (by decide +kernel) (L http none none)
/-- False is an OSError. -/
theorem kon_wrong5 : ¬UrlLaw KonqOpenAt (fun u a b => do let r ← konqOpen u a b; if r = .bool false then raise (builtinX "OSError" []) else return r) := fun L =>
  no0 (At := KonqOpenAt http none none) konqOpen_iff nw (tell [okN, okN, osA, osA, osA]) (h0) (by decide +kernel) (L http none none)

/-! ### register_X_browsers -/
/-- gio gets the url without --. -/
theorem xbr_wrong1 : ¬L0 XBrowsersAt (withArgs "BackgroundBrowser" (fun l => if l = [V.list [st "gio", st "open", st "--", st "%s"]] then [V.list [st "gio", st "open", st "%s"]] else l) xBrowsers) := fun L =>
  no0 (At := XBrowsersAt) xBrowsers_iff nw (tell [okN, yes_]) (h0) (by decide +kernel) (L)
/-- konqueror is looked for beside kfm. -/
theorem xbr_wrong2 : ¬L0 XBrowsersAt (do let r ← xBrowsers; let _ ← call "shutil.which" [st "konqueror"]; return r) := fun L =>
  no0 (At := XBrowsersAt) xBrowsers_iff nw (tell [okN, okN, .ok (st ""), okN, okN, okN, okN, okN, okN, yes_]) (h0) (by decide +kernel) (L)
/-- GNOME is not looked for in the list of desktops. -/
theorem xbr_wrong3 : ¬L0 XBrowsersAt (withArgs "os.getenv" (fun _ => [st "XDG_CURRENT_DESKTOP"]) xBrowsers) := fun L =>
  no0 (At := XBrowsersAt) xBrowsers_iff nw (tell [okN, okN, .ok (st "KDE:GNOME")]) (h0) (by decide +kernel) (L)
/-- kfmclient has no class. -/
theorem xbr_wrong4 : ¬L0 XBrowsersAt (withArgs "register" (fun l => if l.head? = some (st "kfmclient") then l.set 1 .none else l) xBrowsers) := fun L =>
  no0 (At := XBrowsersAt) xBrowsers_iff nw (tell [okN, okN, .ok (st "KDE"), yes_, ob 5]) (h0) (by decide +kernel) (L)
/-- Edge is a Chrome. -/
theorem xbr_wrong5 : ¬L0 XBrowsersAt (rename "Edge" "Chrome" xBrowsers) := fun L =>
  no0 (At := XBrowsersAt) xBrowsers_iff nw (tell [okN, okN, .ok (st ""), okN, okN, okN, okN, okN, okN, okN, okN, okN, okN, okN, okN, okN, okN, yes_]) (h0) (by decide +kernel) (L)
/-- A failure of register is hidden. -/
theorem xbr_wrong6 : ¬L0 XBrowsersAt (calm "ValueError" .none xBrowsers) := fun L =>
  no0 (At := XBrowsersAt) xBrowsers_iff nw (tell [yes_, ob 5, boom]) (h0) (by decide +kernel) (L)

/-! ### register_standard_browsers -/
/-- The order that was there stays. -/
theorem std_wrong1 : ¬U0 StandardAt (do let t ← glob "_tryorder"; let r ← standard; let _ ← keep [("_tryorder", t)]; return r) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell []) (h0) (by decide +kernel) (by usual) (L)
/-- X is asked on macOS too. -/
theorem std_wrong2 : ¬U0 StandardAt (do let r ← standard; let _ ← call "register_X_browsers"; return r) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell []) ((held [("sys.platform", st "darwin"), ("os.environ", dictV [(st "DISPLAY", st ":0")])])) (by decide +kernel) (by usual) (L)
/-- The answer of xdg-settings keeps its end of line. -/
theorem std_wrong3 : ¬U0 StandardAt (do let r ← standard; let o ← glob "_os_preferred_browser"; if o = st "f" then (do let _ ← keep [("_os_preferred_browser", st "f\n")]; return r) else return r) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell [.ok (bytesV (cs "f\n"))]) ((held [("os.environ", dictV [(st "DISPLAY", st ":0")])])) (by decide +kernel) (by usual) (L)
/-- An OSError of xdg-settings that is none of the four is caught. -/
theorem std_wrong4 : ¬U0 StandardAt (calm "OSError" .none standard) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell [osA]) ((held [("os.environ", dictV [(st "DISPLAY", st ":0")])])) (by decide +kernel) (by usual) (L)
/-- Wayland is not looked at. -/
theorem std_wrong5 : ¬U0 StandardAt (without "register_X_browsers" standard) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell [.ok (bytesV [])]) ((held [("os.environ", dictV [(st "WAYLAND_DISPLAY", st "w")])])) (by decide +kernel) (by usual) (L)
/-- links is an Elinks. -/
theorem std_wrong6 : ¬U0 StandardAt (rename "GenericBrowser" "Elinks" standard) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell [okN, yes_]) ((held [("os.environ", dictV [(st "TERM", st "x")])])) (by decide +kernel) (by usual) (L)
/-- The first choice of BROWSER ends at the back. -/
theorem std_wrong7 : ¬U0 StandardAt (do let r ← standard; let _ ← keep [("object 2", V.list [st "b", st "a"])]; return r) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell []) ((held [("os.environ", dictV [(st "BROWSER", st "a:b")])])) (by decide +kernel) (by usual) (L)
/-- A choice is not preferred. -/
theorem std_wrong8 : ¬U0 StandardAt (noKw "register" standard) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell [.ok noPair, ob 5]) ((held [("os.environ", dictV [(st "BROWSER", st "x y")])])) (by decide +kernel) (by usual) (L)
/-- A program at a path that is there is not taken from _synthesize. -/
theorem std_wrong9 : ¬U0 StandardAt (without "_synthesize" standard) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell [.ok (V.list [.none, .obj 5])]) ((held [("os.environ", dictV [(st "BROWSER", st "x")])])) (by decide +kernel) (by usual) (L)
/-- Windows has its default browser at the end. -/
theorem std_wrong10 : ¬U0 StandardAt (do let r ← standard; let _ ← call "register" [st "windows-default", classV "WindowsDefault"]; return r) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell []) ((held [("sys.platform", st "win32")])) (by decide +kernel) (by usual) (L)
/-- On Windows os.environ has its names in capitals: PROGRAMFILES(x86) is not found there. -/
theorem std_wrong11 : ¬U0 StandardAt (seen "os.environ folds names" (.bool false) standard) := fun L =>
  nu0 (At := StandardAt) standard_iff nw (tell []) ((held [("sys.platform", st "win32"), ("os.environ folds names", .bool true), ("os.environ", dictV [(st "PROGRAMFILES(X86)", st "D:")])])) (by decide +kernel) (by usual) (L)

/-! ### WindowsDefault.open -/
/-- An OSError goes out. -/
theorem win_wrong1 : ¬UrlLaw WindowsOpenAt (fun u a b => do let r ← windowsOpen u a b; if r = .bool false then raise (builtinX "OSError" []) else return r) := fun L =>
  no0 (At := WindowsOpenAt http none none) windowsOpen_iff nw (tell [okN, okN, osA]) (h0) (by decide +kernel) (L http none none)
/-- The answer of startfile is given back. -/
theorem win_wrong2 : ¬UrlLaw WindowsOpenAt (fun u _ _ => do let _ ← audited u; calm "OSError" (.bool false) (call "os.startfile" [u])) := fun L =>
  no0 (At := WindowsOpenAt http none none) windowsOpen_iff nw (tell []) (h0) (by decide +kernel) (L http none none)
/-- The url is not checked. -/
theorem win_wrong3 : ¬UrlLaw WindowsOpenAt (fun u a b => without "self._check_url" (windowsOpen u a b)) := fun L =>
  no0 (At := WindowsOpenAt http none none) windowsOpen_iff nw (tell []) (h0) (by decide +kernel) (L http none none)
/-- A ValueError of startfile is hidden. -/
theorem win_wrong4 : ¬UrlLaw WindowsOpenAt (fun u a b => calm "ValueError" (.bool false) (windowsOpen u a b)) := fun L =>
  no0 (At := WindowsOpenAt http none none) windowsOpen_iff nw (tell [okN, okN, boom]) (h0) (by decide +kernel) (L http none none)

/-! ### _macos_default_browser_bundle_id -/
/-- Safari when the handler has no role -/
theorem bun_wrong1 : ¬Loops BundleIdAt (fun n => turn .none (st "com.apple.Safari") (bundleId n)) := fun L =>
  no0 (At := BundleIdAt 5) bundleId_iff nw (tell [.ok (st "p"), ob 5, ob 6, .ok (dictV [(st "LSHandlers", V.list [dictV [(st "LSHandlerURLScheme", st "https")]])])]) (h0) (by decide +kernel) (L.1 5)
/-- The role for viewers is not looked at. -/
theorem bun_wrong2 : ¬Loops BundleIdAt (fun n => turn (st "v") .none (bundleId n)) := fun L =>
  no0 (At := BundleIdAt 5) bundleId_iff nw (tell [.ok (st "p"), ob 5, ob 6, .ok (dictV [(st "LSHandlers", V.list [dictV [(st "LSHandlerURLScheme", st "https"), (st "LSHandlerRoleViewer", st "v")]])])]) (h0) (by decide +kernel) (L.1 5)
/-- None when there is no file -/
theorem bun_wrong3 : ¬Loops BundleIdAt (fun n => turn (st "com.apple.Safari") .none (bundleId n)) := fun L =>
  no0 (At := BundleIdAt 5) bundleId_iff nw (tell [.ok (st "p"), osA]) (h0) (by decide +kernel) (L.1 5)
/-- A TypeError is caught too. -/
theorem bun_wrong4 : ¬Loops BundleIdAt (fun n => calm "TypeError" (st "com.apple.Safari") (bundleId n)) := fun L =>
  no0 (At := BundleIdAt 5) bundleId_iff nw (tell [.ok (st "p"), ob 5, ob 6, .ok (dictV [(st "LSHandlers", .int 5)])]) (h0) (by decide +kernel) (L.1 5)
/-- The last handler wins. -/
theorem bun_wrong5 : ¬Loops BundleIdAt (fun n => turn (st "a") (st "b") (bundleId n)) := fun L =>
  no0 (At := BundleIdAt 5) bundleId_iff nw (tell [.ok (st "p"), ob 5, ob 6, .ok (dictV [(st "LSHandlers", V.list [dictV [(st "LSHandlerURLScheme", st "https"), (st "LSHandlerRoleAll", st "a")], dictV [(st "LSHandlerURLScheme", st "https"), (st "LSHandlerRoleAll", st "b")]])])]) (h0) (by decide +kernel) (L.1 5)
/-- The file is read as text. -/
theorem bun_wrong6 : ¬Loops BundleIdAt (fun n => withArgs "builtins.open" (List.take 1) (bundleId n)) := fun L =>
  no0 (At := BundleIdAt 5) bundleId_iff nw (tell [.ok (st "p"), ob 5, ob 6, .ok (dictV [(st "LSHandlers", V.list [dictV [(st "LSHandlerURLScheme", st "https")]])])]) (h0) (by decide +kernel) (L.1 5)

/-! ### MacOS.open -/
/-- A file goes to the system for the default browser. -/
theorem mac_wrong1 : ¬UrlLaw MacOpenAt (fun u a b => withArgs "subprocess.run" (fun _ => [V.list [st "/usr/bin/open", u]]) (macOpen u a b)) := fun L =>
  no0 (At := MacOpenAt (st "file:///a") none none) macOpen_iff nw (tell [okN, okN, .ok (st "com.B"), ob 5, int_ 0]) ((held [("self.name", st "default")])) (by decide +kernel) (L (st "file:///a") none none)
/-- The scheme is compared as it is. -/
theorem mac_wrong2 : ¬UrlLaw MacOpenAt (fun u a b => withArgs "subprocess.run" (fun _ => [V.list [st "/usr/bin/open", st "-b", .none, u]]) (macOpen u a b)) := fun L =>
  no0 (At := MacOpenAt (st "HTTP:x") none none) macOpen_iff nw (tell [okN, okN, ob 5, int_ 0]) ((held [("self.name", st "default")])) (by decide +kernel) (L (st "HTTP:x") none none)
/-- A name that is unknown goes to -b. -/
theorem mac_wrong3 : ¬UrlLaw MacOpenAt (fun u a b => withArgs "subprocess.run" (fun _ => [V.list [st "/usr/bin/open", st "-b", st "n", u]]) (macOpen u a b)) := fun L =>
  no0 (At := MacOpenAt http none none) macOpen_iff nw (tell [okN, okN, ob 5, int_ 0]) (h0) (by decide +kernel) (L http none none)
/-- A known name goes to -a. -/
theorem mac_wrong4 : ¬UrlLaw MacOpenAt (fun u a b => seen "self._BUNDLE_IDS" (dictV []) (macOpen u a b)) := fun L =>
  no0 (At := MacOpenAt http none none) macOpen_iff nw (tell [okN, okN, ob 5, int_ 0]) ((held [("self.name", st "Safari")])) (by decide +kernel) (L http none none)
/-- The errors of open are shown. -/
theorem mac_wrong5 : ¬UrlLaw MacOpenAt (fun u a b => noKw "subprocess.run" (macOpen u a b)) := fun L =>
  no0 (At := MacOpenAt http none none) macOpen_iff nw (tell [okN, okN, ob 5, int_ 0]) (h0) (by decide +kernel) (L http none none)
/-- True for each return code -/
theorem mac_wrong6 : ¬UrlLaw MacOpenAt (fun u a b => turn (.bool false) (.bool true) (macOpen u a b)) := fun L =>
  no0 (At := MacOpenAt http none none) macOpen_iff nw (tell [okN, okN, ob 5, int_ 1]) (h0) (by decide +kernel) (L http none none)

/-! ### MacOSXOSAScript.__init__ -/
/-- An empty name is the default. -/
theorem osi_wrong1 : ¬LeftLaw OsaInitAt (fun a => osaInit (some (dflt a (st "")))) := fun L =>
  no0 (At := OsaInitAt none) osaInit_iff nw (tell []) (h0) (by decide +kernel) (L none)
/-- It is removed in 3.18. -/
theorem osi_wrong2 : ¬LeftLaw OsaInitAt (fun a => relog "warnings._deprecated" (fun c => { c with kw := [(cs "remove", Dt.tupleV [.int 3, .int 18])] }) (osaInit a)) := fun L =>
  no0 (At := OsaInitAt none) osaInit_iff nw (tell []) (h0) (by decide +kernel) (L none)
/-- No warning -/
theorem osi_wrong3 : ¬LeftLaw OsaInitAt (fun a => without "warnings._deprecated" (osaInit a)) := fun L =>
  no0 (At := OsaInitAt none) osaInit_iff nw (tell []) (h0) (by decide +kernel) (L none)
/-- The name is dropped. -/
theorem osi_wrong4 : ¬LeftLaw OsaInitAt (fun _ => osaInit none) := fun L =>
  no0 (At := OsaInitAt (some (st "x"))) osaInit_iff nw (tell []) (h0) (by decide +kernel) (L (some (st "x")))

/-! ### MacOSXOSAScript.open -/
/-- A quotation mark stays in the script. -/
theorem osa_wrong1 : ¬UrlLaw OsaOpenAt (fun u a b => withArgs "write" (fun l => [l.headD .none, .str (cs "open location \"" ++ ((textOf u).getD [] ++ cs "\""))]) (osaOpen u a b)) := fun L =>
  no0 (At := OsaOpenAt (st "http:\"") none none) osaOpen_iff nw (tell [okN, okN, ob 5, okN, okN]) ((held [("self.name", st "default")])) (by decide +kernel) (L (st "http:\"") none none)
/-- False for a success -/
theorem osa_wrong2 : ¬UrlLaw OsaOpenAt (fun u a b => turn (.bool true) (.bool false) (osaOpen u a b)) := fun L =>
  no0 (At := OsaOpenAt http none none) osaOpen_iff nw (tell [okN, okN, ob 5, okN, okN]) ((held [("self.name", st "default")])) (by decide +kernel) (L http none none)
/-- A pipe that is None is an error. -/
theorem osa_wrong3 : ¬UrlLaw OsaOpenAt (fun u a b => do let r ← osaOpen u a b; if r = .bool false then raise (builtinX "AttributeError" []) else return r) := fun L =>
  no0 (At := OsaOpenAt http none none) osaOpen_iff nw (tell [okN, okN, okN]) ((held [("self.name", st "default")])) (by decide +kernel) (L http none none)
/-- The pipe is not closed. -/
theorem osa_wrong4 : ¬UrlLaw OsaOpenAt (fun u a b => without "close" (osaOpen u a b)) := fun L =>
  no0 (At := OsaOpenAt http none none) osaOpen_iff nw (tell [okN, okN, ob 5, okN, okN]) ((held [("self.name", st "default")])) (by decide +kernel) (L http none none)
/-- The name is not in the script. -/
theorem osa_wrong5 : ¬UrlLaw OsaOpenAt (fun u a b => seen "self.name" (st "default") (osaOpen u a b)) := fun L =>
  no0 (At := OsaOpenAt http none none) osaOpen_iff nw (tell [okN, okN, ob 5, okN, okN]) (h0) (by decide +kernel) (L http none none)

/-! ### IOSBrowser.open -/
/-- True without ctypes -/
theorem ios_wrong1 : ¬UrlLaw IosOpenAt (fun u a b => turn (.bool false) (.bool true) (iosOpen u a b)) := fun L =>
  no0 (At := IosOpenAt http none none) iosOpen_iff nw (tell []) ((held [("objc", .none)])) (by decide +kernel) (L http none none)
/-- The url is not checked. -/
theorem ios_wrong2 : ¬UrlLaw IosOpenAt (fun u a b => without "self._check_url" (iosOpen u a b)) := fun L =>
  no0 (At := IosOpenAt http none none) iosOpen_iff nw (tell []) ((held [("objc", .none)])) (by decide +kernel) (L http none none)
/-- A url that is no text is let through. -/
theorem ios_wrong3 : ¬UrlLaw IosOpenAt (fun u a b => calm "AttributeError" (.bool false) (iosOpen u a b)) := fun L =>
  no0 (At := IosOpenAt (.int 5) none none) iosOpen_iff nw (tell [ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6]) (h0) (by decide +kernel) (L (.int 5) none none)
/-- The encoding is 1. -/
theorem ios_wrong4 : ¬UrlLaw IosOpenAt (fun u a b => withArgs "call" (fun l => if l.getLast? = some (.int 4) then l.dropLast ++ [.int 1] else l) (iosOpen u a b)) := fun L =>
  no0 (At := IosOpenAt http none none) iosOpen_iff nw (tell [ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6]) (h0) (by decide +kernel) (L http none none)
/-- The types are not set. -/
theorem ios_wrong5 : ¬UrlLaw IosOpenAt (fun u a b => without "setattr" (iosOpen u a b)) := fun L =>
  no0 (At := IosOpenAt http none none) iosOpen_iff nw (tell [ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6]) (h0) (by decide +kernel) (L http none none)
/-- The answer of the last message is given back. -/
theorem ios_wrong6 : ¬UrlLaw IosOpenAt (fun u a b => turn (.bool true) (.obj 6) (iosOpen u a b)) := fun L =>
  no0 (At := IosOpenAt http none none) iosOpen_iff nw (tell [ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6, ob 6]) (h0) (by decide +kernel) (L http none none)

/-! ### parse_args -/
/-- -t is 1 too. -/
theorem prs_wrong1 : ¬L1 ParseWAt (fun a => relog "add_argument" (fun c => if c.args.contains (st "-t") then { c with kw := optKw 1 "open new tab" } else c) (parseW a)) := fun L =>
  no0 (At := ParseWAt .none) parseW_iff nw (tell [okN, ob 5, okN, ob 6]) (h0) (by decide +kernel) (L .none)
/-- Both options may be given. -/
theorem prs_wrong2 : ¬L1 ParseWAt (fun a => without "add_mutually_exclusive_group" (parseW a)) := fun L =>
  no0 (At := ParseWAt .none) parseW_iff nw (tell [okN, ob 5, okN, ob 6]) (h0) (by decide +kernel) (L .none)
/-- The arguments are dropped. -/
theorem prs_wrong3 : ¬L1 ParseWAt (fun a => withArgs "parse_args" (List.take 1) (parseW a)) := fun L =>
  no0 (At := ParseWAt .none) parseW_iff nw (tell [okN, ob 5, okN, ob 6]) (h0) (by decide +kernel) (L .none)
/-- The parser has no description. -/
theorem prs_wrong4 : ¬L1 ParseWAt (fun a => noKw "argparse.ArgumentParser" (parseW a)) := fun L =>
  no0 (At := ParseWAt .none) parseW_iff nw (tell [okN, ob 5, okN, ob 6]) (h0) (by decide +kernel) (L .none)

/-! ### main -/
/-- new is dropped. -/
theorem man_wrong1 : ¬LeftLaw MainWAt (fun a => withArgs "open" (List.take 1) (mainW a)) := fun L =>
  no0 (At := MainWAt none) mainW_iff nw (tell [ob 5, .ok http, int_ 2]) (h0) (by decide +kernel) (L none)
/-- The arguments are dropped. -/
theorem man_wrong2 : ¬LeftLaw MainWAt (fun _ => mainW none) := fun L =>
  no0 (At := MainWAt (some (V.list [http]))) mainW_iff nw (tell [ob 5, .ok http, int_ 2]) (h0) (by decide +kernel) (L (some (V.list [http])))
/-- No bell -/
theorem man_wrong3 : ¬LeftLaw MainWAt (fun a => withArgs "print" (fun _ => []) (mainW a)) := fun L =>
  no0 (At := MainWAt none) mainW_iff nw (tell [ob 5, .ok http, int_ 2]) (h0) (by decide +kernel) (L none)
/-- The answer of open is given back. -/
theorem man_wrong4 : ¬LeftLaw MainWAt (fun a => turn .none (.bool true) (mainW a)) := fun L =>
  no0 (At := MainWAt none) mainW_iff nw (tell [ob 5, .ok http, int_ 2, yes_]) (h0) (by decide +kernel) (L none)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
