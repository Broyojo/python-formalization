import PyLean.TextLibs.Pm.Web

/-! Lib/webbrowser.py: the browsers of each system, and the command line -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### register_X_browsers (:433-488) -/
/-- `if shutil.which(prog): register(name, klass, C(arg))` -/
def found (prog name klass : V) (c : String) (arg : V) : M V := do let p ← call "shutil.which" [prog]; ifV p (do let b ← call c [arg]; call "register" [name, klass, b]) (return .none)
def Found (prog name klass : V) (c : String) (arg : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "shutil.which" [prog] s) y fun p s => IfV p w s y (fun s => On (w.ask c [arg] s) y fun b s => y = w.ask "register" [name, klass, b] s) fun s => y = (.ok .none, s)
theorem found_iff {a b c d e w s y} : Found a b c d e w s y ↔ y = found a b c d e w s := by unfold Found found; wb
/-- The same for one program after the other, each under its own name -/
def foundAll (c : String) : List V → M V | [] => return .none | p :: l => do let _ ← found p p .none c p; foundAll c l
def FoundAll (c : String) (w : World) (y : R V) : List V → S → Prop | [], s => y = (.ok .none, s) | p :: l, s => Got (Found p p .none c p w s) y fun _ s => FoundAll c w y l s
theorem foundAll_iff {c w y} : ∀ l s, FoundAll c w y l s ↔ y = foundAll c l w s
  | [], _ => Iff.rfl
  | _ :: l, _ => by unfold FoundAll foundAll; rw [bind_run]; exact got_iff (fun _ => found_iff) fun _ _ => foundAll_iff l _
/-- `name in os.environ`, for a dict of texts -/
def envHas (n : String) : M V := do let e ← glob "os.environ"; onSome (pairsOf e) (fun l => fun _ s => (.ok (.bool (decide (∃ p ∈ l, p.1 = envName n s))), s)) (raise badShape)
def EnvHas (n : String) (s : S) (y : R V) : Prop := Glob s "os.environ" y fun e => OnSome (pairsOf e) (fun l => ∀ k, EnvName n s k → ((∃ p ∈ l, p.1 = k) → y = (.ok (.bool true), s)) ∧ (¬(∃ p ∈ l, p.1 = k) → y = (.ok (.bool false), s))) (y = (.error badShape, s))
theorem envHas_iff {n w s y} : EnvHas n s y ↔ y = envHas n w s := by
  unfold EnvHas envHas; rw [bind_run]
  refine glob_iff fun _ => onSome_iff (fun l => ?_) Iff.rfl
  simp only [envName_iff, forall_eq]; exact Xs.yes_no
/-- `v.split(sep)` for a text; another thing is asked. -/
def splitBy (sep : T) (v : V) : M V := onSome (textOf v) (fun t => return V.list ((Dt.Pd.splitS sep t.length t).map .str)) (if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else method "split" v [.str sep])
def SplitBy (sep : T) (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => ∀ l, Dt.Pd.Split sep t l → y = (.ok (V.list (l.map .str)), s)) (((rawOf v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(rawOf v).isSome = true → Method "split" v [.str sep] [] w s y))
theorem splitBy_iff {sep v w s y} (h : sep ≠ []) : SplitBy sep v w s y ↔ y = splitBy sep v w s := onSome_iff (fun t => by simp only [Dt.Pd.splitS_iff h _ t (Nat.le_refl _), forall_eq]; exact Iff.rfl) (by wb)
/-- `if (name in desktop or var in os.environ) and shutil.which(prog)` -/
def desktop (d : V) (name var prog : String) (reg : M V) : M V := do
  let b ← Xs.inM (st name) d
  let b ← ifV b (return b) (envHas var)
  let b ← ifV b (call "shutil.which" [st prog]) (return .bool false)
  ifV b reg (return .none)
def Desktop (d : V) (name var prog : String) (Reg : S → R V → Prop) (w : World) (s : S) (y : R V) : Prop := Got (Xs.InAt (st name) d w s) y fun b s => Got (fun z => IfV b w s z (fun s => z = (.ok b, s)) fun s => EnvHas var s z) y fun b s =>
  Got (fun z => IfV b w s z (fun s => z = w.ask "shutil.which" [st prog] s) fun s => z = (.ok (.bool false), s)) y fun b s => IfV b w s y (Reg · y) fun s => y = (.ok .none, s)
theorem desktop_iff {d a b c Reg reg w s y} (h : ∀ s y, Reg s y ↔ y = reg w s) : Desktop d a b c Reg w s y ↔ y = desktop d a b c reg w s := by
  unfold Desktop desktop
  repeat' (first | wb1 | exact h _ _)
def xBrowsers : M V := do
  let _ ← found (st "xdg-open") (st "xdg-open") .none "BackgroundBrowser" (st "xdg-open")
  let _ ← found (st "gio") (st "gio") .none "BackgroundBrowser" (V.list [st "gio", st "open", st "--", st "%s"])
  let d ← call "os.getenv" [st "XDG_CURRENT_DESKTOP", st ""]
  let d ← splitBy (cs ":") d
  let _ ← desktop d "GNOME" "GNOME_DESKTOP_SESSION_ID" "gvfs-open" (do let b ← call "BackgroundBrowser" [st "gvfs-open"]; call "register" [st "gvfs-open", .none, b])
  let _ ← desktop d "KDE" "KDE_FULL_SESSION" "kfmclient" (do let b ← call "Konqueror" [st "kfmclient"]; call "register" [st "kfmclient", classV "Konqueror", b])
  let _ ← found (st "x-www-browser") (st "x-www-browser") .none "BackgroundBrowser" (st "x-www-browser")
  let _ ← foundAll "Mozilla" [st "firefox", st "iceweasel", st "seamonkey", st "mozilla-firefox", st "mozilla"]
  let p ← call "shutil.which" [st "kfm"]
  let _ ← ifV p (do let b ← call "Konqueror" [st "kfm"]; call "register" [st "kfm", classV "Konqueror", b]) (found (st "konqueror") (st "konqueror") (classV "Konqueror") "Konqueror" (st "konqueror"))
  let _ ← found (st "epiphany") (st "epiphany") .none "Epiphany" (st "epiphany")
  let _ ← foundAll "Chrome" [st "google-chrome", st "chrome", st "chromium", st "chromium-browser"]
  let _ ← found (st "opera") (st "opera") .none "Opera" (st "opera")
  let _ ← found (st "microsoft-edge") (st "microsoft-edge") .none "Edge" (st "microsoft-edge")
  return .none
/-- The programs in the order of the body, each with its class and what that gets; konqueror only when there is no kfm -/
def XBrowsersAt (w : World) (s : S) (y : R V) : Prop := Got (Found (st "xdg-open") (st "xdg-open") .none "BackgroundBrowser" (st "xdg-open") w s) y fun _ s => Got (Found (st "gio") (st "gio") .none "BackgroundBrowser" (V.list [st "gio", st "open", st "--", st "%s"]) w s) y fun _ s =>
  On (w.ask "os.getenv" [st "XDG_CURRENT_DESKTOP", st ""] s) y fun d s => Got (SplitBy (cs ":") d w s) y fun d s =>
  Got (Desktop d "GNOME" "GNOME_DESKTOP_SESSION_ID" "gvfs-open" (fun s y => On (w.ask "BackgroundBrowser" [st "gvfs-open"] s) y fun b s => y = w.ask "register" [st "gvfs-open", .none, b] s) w s) y fun _ s =>
  Got (Desktop d "KDE" "KDE_FULL_SESSION" "kfmclient" (fun s y => On (w.ask "Konqueror" [st "kfmclient"] s) y fun b s => y = w.ask "register" [st "kfmclient", classV "Konqueror", b] s) w s) y fun _ s =>
  Got (Found (st "x-www-browser") (st "x-www-browser") .none "BackgroundBrowser" (st "x-www-browser") w s) y fun _ s => Got (fun z => FoundAll "Mozilla" w z [st "firefox", st "iceweasel", st "seamonkey", st "mozilla-firefox", st "mozilla"] s) y fun _ s =>
  On (w.ask "shutil.which" [st "kfm"] s) y fun p s => Got (fun z => IfV p w s z (fun s => On (w.ask "Konqueror" [st "kfm"] s) z fun b s => z = w.ask "register" [st "kfm", classV "Konqueror", b] s) fun s => Found (st "konqueror") (st "konqueror") (classV "Konqueror") "Konqueror" (st "konqueror") w s z) y fun _ s =>
  Got (Found (st "epiphany") (st "epiphany") .none "Epiphany" (st "epiphany") w s) y fun _ s => Got (fun z => FoundAll "Chrome" w z [st "google-chrome", st "chrome", st "chromium", st "chromium-browser"] s) y fun _ s =>
  Got (Found (st "opera") (st "opera") .none "Opera" (st "opera") w s) y fun _ s => Got (Found (st "microsoft-edge") (st "microsoft-edge") .none "Edge" (st "microsoft-edge") w s) y fun _ s => y = (.ok .none, s)
theorem xBrowsers_iff {w s y} : XBrowsersAt w s y ↔ y = xBrowsers w s := by
  unfold XBrowsersAt xBrowsers
  repeat' (first | wb1 | exact found_iff | exact foundAll_iff _ _ | exact splitBy_iff (by decide) | (refine desktop_iff fun _ _ => ?_))

/-! ### register_standard_browsers (:491-595) -/
def platIs (t : String) : M V := do let p ← glob "sys.platform"; eqT p t
def PlatIs (t : String) (w : World) (s : S) (y : R V) : Prop := Glob s "sys.platform" y fun p => EqT p t w s y
theorem platIs_iff {t w s y} : PlatIs t w s y ↔ y = platIs t w s := by unfold PlatIs platIs; wb
/-- `register(name, None, C(arg))` -/
def direct (name : String) (c arg : String) : M V := do let b ← call c [st arg]; call "register" [st name, .none, b]
def Direct (name : String) (c arg : String) (w : World) (s : S) (y : R V) : Prop := On (w.ask c [st arg] s) y fun b s => y = w.ask "register" [st name, .none, b] s
theorem direct_iff {a b c w s y} : Direct a b c w s y ↔ y = direct a b c w s := by unfold Direct direct; wb
def macs : List (String × String) → M V | [] => return .none | (n, a) :: l => do let _ ← direct n "MacOS" a; macs l
def Macs (w : World) (y : R V) : List (String × String) → S → Prop | [], s => y = (.ok .none, s) | (n, a) :: l, s => Got (Direct n "MacOS" a w s) y fun _ s => Macs w y l s
theorem macs_iff {w y} : ∀ l s, Macs w y l s ↔ y = macs l w s
  | [], _ => Iff.rfl
  | (_, _) :: l, _ => by unfold Macs macs; rw [bind_run]; exact got_iff (fun _ => direct_iff) fun _ _ => macs_iff l _
def edgeAt (var dir : String) : M V := do let d ← envGet var (st dir); call "os.path.join" [d, st "Microsoft\\Edge\\Application\\msedge.exe"]
def EdgeAt (var dir : String) (w : World) (s : S) (y : R V) : Prop := Got (EnvGet var (st dir) s) y fun d s => y = w.ask "os.path.join" [d, st "Microsoft\\Edge\\Application\\msedge.exe"] s
theorem edgeAt_iff {a b w s y} : EdgeAt a b w s y ↔ y = edgeAt a b w s := by unfold EdgeAt edgeAt; wb
def winBrowsers : M V := do
  let _ ← call "register" [st "windows-default", classV "WindowsDefault"]
  let a ← edgeAt "PROGRAMFILES(x86)" "C:\\Program Files (x86)"
  let b ← edgeAt "PROGRAMFILES" "C:\\Program Files"
  let _ ← foundAll "BackgroundBrowser" [st "firefox", st "seamonkey", st "mozilla", st "chrome", st "opera", a, b]
  found (st "MicrosoftEdge.exe") (st "microsoft-edge") .none "Edge" (st "MicrosoftEdge.exe")
def WinBrowsers (w : World) (s : S) (y : R V) : Prop := On (w.ask "register" [st "windows-default", classV "WindowsDefault"] s) y fun _ s => Got (EdgeAt "PROGRAMFILES(x86)" "C:\\Program Files (x86)" w s) y fun a s => Got (EdgeAt "PROGRAMFILES" "C:\\Program Files" w s) y fun b s =>
  Got (fun z => FoundAll "BackgroundBrowser" w z [st "firefox", st "seamonkey", st "mozilla", st "chrome", st "opera", a, b] s) y fun _ s => Found (st "MicrosoftEdge.exe") (st "microsoft-edge") .none "Edge" (st "MicrosoftEdge.exe") w s y
theorem winBrowsers_iff {w s y} : WinBrowsers w s y ↔ y = winBrowsers w s := by
  unfold WinBrowsers winBrowsers
  repeat' (first | wb1 | exact found_iff | exact foundAll_iff _ _ | exact edgeAt_iff)
/-- `raw_result.decode().strip()` -/
def decodeE (v : V) : M V := onSome (rawOf v) fromUtf8 (method "decode" v [])
def DecodeE (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (rawOf v) (fun t => FromUtf8 t s y) (Method "decode" v [] [] w s y)
theorem decodeE_iff {v w s y} : DecodeE v w s y ↔ y = decodeE v w s := by unfold DecodeE decodeE; wb
def askXdg : M V := do
  let r ← tryX (do
    let r ← call "subprocess.check_output" [V.list [st "xdg-settings", st "get", st "default-web-browser"]] [(cs "stderr", devnull)]
    let t ← decodeE r
    let t ← stripE t
    return some t) ["FileNotFoundError", "CalledProcessError", "PermissionError", "NotADirectoryError"] fun _ => return none
  onSome r (fun t => keep [("_os_preferred_browser", t)]) (return .none)
def AskXdg (w : World) (s : S) (y : R V) : Prop := Got (fun z => Tried (fun x : R (Option V) => On (w.ask "subprocess.check_output" [V.list [st "xdg-settings", st "get", st "default-web-browser"]] s [(cs "stderr", cls "subprocess.DEVNULL")]) x fun r s => Got (DecodeE r w s) x fun t s => Got (StripE t w s) x fun t s => x = (.ok (some t), s))
    ["FileNotFoundError", "CalledProcessError", "PermissionError", "NotADirectoryError"] z (fun _ s => z = (.ok none, s)) fun v s => z = (.ok v, s)) y fun r s => OnSome r (fun t => y = (.ok .none, told [("_os_preferred_browser", t)] s)) (y = (.ok .none, s))
theorem askXdg_iff {w s y} : AskXdg w s y ↔ y = askXdg w s := by
  unfold AskXdg askXdg
  repeat' (first | wb1 | exact decodeE_iff)
def unixBrowsers : M V := do
  let m ← platIs "darwin"
  let d ← ifV m (return .bool false) (do let a ← envGet "DISPLAY" .none; ifV a (return a) (envGet "WAYLAND_DISPLAY" .none))
  let _ ← ifV d (do let _ ← askXdg; call "register_X_browsers") (return .none)
  let t ← envGet "TERM" .none
  ifV t (do
    let _ ← found (st "www-browser") (st "www-browser") .none "GenericBrowser" (st "www-browser")
    let _ ← found (st "links") (st "links") .none "GenericBrowser" (st "links")
    let _ ← found (st "elinks") (st "elinks") .none "Elinks" (st "elinks")
    let _ ← found (st "lynx") (st "lynx") .none "GenericBrowser" (st "lynx")
    found (st "w3m") (st "w3m") .none "GenericBrowser" (st "w3m")) (return .none)
def UnixBrowsers (w : World) (s : S) (y : R V) : Prop := Got (PlatIs "darwin" w s) y fun m s => Got (fun z => IfV m w s z (fun s => z = (.ok (.bool false), s)) fun s => Got (EnvGet "DISPLAY" .none s) z fun a s => IfV a w s z (fun s => z = (.ok a, s)) fun s => EnvGet "WAYLAND_DISPLAY" .none s z) y fun d s =>
  Got (fun z => IfV d w s z (fun s => Got (AskXdg w s) z fun _ s => z = w.ask "register_X_browsers" [] s) fun s => z = (.ok .none, s)) y fun _ s => Got (EnvGet "TERM" .none s) y fun t s => IfV t w s y
    (fun s => Got (Found (st "www-browser") (st "www-browser") .none "GenericBrowser" (st "www-browser") w s) y fun _ s => Got (Found (st "links") (st "links") .none "GenericBrowser" (st "links") w s) y fun _ s => Got (Found (st "elinks") (st "elinks") .none "Elinks" (st "elinks") w s) y fun _ s =>
      Got (Found (st "lynx") (st "lynx") .none "GenericBrowser" (st "lynx") w s) y fun _ s => Found (st "w3m") (st "w3m") .none "GenericBrowser" (st "w3m") w s y) fun s => y = (.ok .none, s)
theorem unixBrowsers_iff {w s y} : UnixBrowsers w s y ↔ y = unixBrowsers w s := by
  unfold UnixBrowsers unixBrowsers
  repeat' (first | wb1 | exact found_iff | exact platIs_iff | exact askXdg_iff)
/-- `_synthesize(cmdline, preferred=True)`, and a GenericBrowser when this gives no browser -/
def chooseNew (c : T) : M V := if c = [] then return .none else do
  let r ← call "_synthesize" [.str c] [(cs "preferred", .bool true)]
  let i ← nthM r 1
  if i = .none then (do let b ← call "GenericBrowser" [.str c]; call "register" [.str c, .none, b] [(cs "preferred", .bool true)]) else return .none
def ChooseNew (c : T) (w : World) (s : S) (y : R V) : Prop := (c = [] → y = (.ok .none, s)) ∧ (¬c = [] → On (w.ask "_synthesize" [.str c] s [(cs "preferred", .bool true)]) y fun r s => Got (NthAt r 1 w s) y fun i s =>
  (i = .none → On (w.ask "GenericBrowser" [.str c] s) y fun b s => y = w.ask "register" [.str c, .none, b] s [(cs "preferred", .bool true)]) ∧ (¬i = .none → y = (.ok .none, s)))
theorem chooseNew_iff {c w s y} : ChooseNew c w s y ↔ y = chooseNew c w s := by unfold ChooseNew chooseNew; wb
/-- One command of BROWSER: without a blank or a tab it may be the name of a browser that is registered and no GenericBrowser, and then its small form goes to the front. -/
def choose (c : T) : M V := if 32 ∈ c ∨ 9 ∈ c then chooseNew c else do
  let r ← tryX (do let v ← brow (.str c); return some v) ["KeyError"] fun _ => return none
  onSome r (fun v => do
    let i ← nthM v 1
    let g ← call "isinstance" [i, classV "GenericBrowser"]
    ifV g (chooseNew c) (do let l ← lowerM (.str c); orderPut true l)) (chooseNew c)
def Choose (c : T) (w : World) (s : S) (y : R V) : Prop := (32 ∈ c ∨ 9 ∈ c → ChooseNew c w s y) ∧ (¬(32 ∈ c ∨ 9 ∈ c) → Got (fun z => Tried (fun x : R (Option V) => Got (Brow (.str c) w s) x fun v s => x = (.ok (some v), s)) ["KeyError"] z (fun _ s => z = (.ok none, s)) fun v s => z = (.ok v, s)) y fun r s =>
  OnSome r (fun v => Got (NthAt v 1 w s) y fun i s => On (w.ask "isinstance" [i, classV "GenericBrowser"] s) y fun g s => IfV g w s y (fun s => ChooseNew c w s y) fun s => Got (LowerAt (.str c) w s) y fun l s => OrderPut true l s y) (ChooseNew c w s y))
theorem choose_iff {c w s y} : Choose c w s y ↔ y = choose c w s := by
  unfold Choose choose
  repeat' (first | wb1 | exact chooseNew_iff | exact orderPut_iff | exact brow_iff)
def chooseAll : List T → M V | [] => return .none | c :: l => do let _ ← choose c; chooseAll l
def ChooseAll (w : World) (y : R V) : List T → S → Prop | [], s => y = (.ok .none, s) | c :: l, s => Got (Choose c w s) y fun _ s => ChooseAll w y l s
theorem chooseAll_iff {w y} : ∀ l s, ChooseAll w y l s ↔ y = chooseAll l w s
  | [], _ => Iff.rfl
  | _ :: l, _ => by unfold ChooseAll chooseAll; rw [bind_run]; exact got_iff (fun _ => choose_iff) fun _ _ => chooseAll_iff l _
/-- The commands of BROWSER from the last to the first, so that the first is at the front of the order in the end -/
def fromEnv : M V := do
  let h ← envHas "BROWSER"
  ifV h (do
    let v ← envGet "BROWSER" .none
    let p ← glob "os.pathsep"
    onSome (textOf v) (fun t => onSome (textOf p) (fun p => if p = [] then raise badShape else chooseAll (Dt.Pd.splitS p t.length t).reverse) (raise badShape)) (raise badShape)) (return .none)
def FromEnv (w : World) (s : S) (y : R V) : Prop := Got (EnvHas "BROWSER" s) y fun h s => IfV h w s y (fun s => Got (EnvGet "BROWSER" .none s) y fun v s => Glob s "os.pathsep" y fun p => OnSome (textOf v) (fun t => OnSome (textOf p) (fun p => (p = [] → y = (.error badShape, s)) ∧
  (¬p = [] → ∀ l, Dt.Pd.Split p t l → ChooseAll w y l.reverse s)) (y = (.error badShape, s))) (y = (.error badShape, s))) fun s => y = (.ok .none, s)
theorem fromEnv_iff {w s y} : FromEnv w s y ↔ y = fromEnv w s := by
  unfold FromEnv fromEnv
  wb1
  · exact envHas_iff
  wb1
  · wb1
    · wb1
    · wb1; wb1
      · wb1
        · rw [ite_run]
          refine if_iff2 (fun _ => Iff.rfl) fun h => ?_
          simp only [Dt.Pd.splitS_iff h _ _ (Nat.le_refl _), forall_eq]
          exact chooseAll_iff _ _
        · wb1
      · wb1
  · wb1
def macNames : List (String × String) := [("MacOS", "default"), ("MacOSX", "default"), ("chrome", "google chrome"), ("chromium", "chromium"), ("firefox", "firefox"), ("safari", "safari"), ("opera", "opera"), ("microsoft-edge", "microsoft edge"), ("brave", "brave browser")]
def standard : M V := do
  let r ← fresh (V.list [])
  let _ ← keep [("_tryorder", r)]
  let b ← platIs "darwin"
  let _ ← ifV b (macs macNames) (return .none)
  let b ← platIs "ios"
  let _ ← ifV b (do let i ← call "IOSBrowser"; call "register" [st "iosbrowser", .none, i] [(cs "preferred", .bool true)]) (return .none)
  let b ← platIs "serenityos"
  let _ ← ifV b (direct "Browser" "BackgroundBrowser" "Browser") (return .none)
  let p ← glob "sys.platform"
  let _ ← onSome (textOf p) (fun t => if t.take 3 = cs "win" then winBrowsers else unixBrowsers) (raise badShape)
  let _ ← fromEnv
  return .none
/-- A new empty order first; then the browsers of the system, where a system other than Windows has those of X, when there is a display and it is not macOS, before those of a terminal; then the choice of the user -/
def StandardAt (w : World) (s : S) (y : R V) : Prop := Fresh (V.list []) s y fun r s => Got (fun z => z = ((.ok .none, told [("_tryorder", r)] s) : R V)) y fun _ s => Got (PlatIs "darwin" w s) y fun b s =>
  Got (fun z => IfV b w s z (fun s => Macs w z [("MacOS", "default"), ("MacOSX", "default"), ("chrome", "google chrome"), ("chromium", "chromium"), ("firefox", "firefox"), ("safari", "safari"), ("opera", "opera"), ("microsoft-edge", "microsoft edge"), ("brave", "brave browser")] s) fun s => z = (.ok .none, s)) y fun _ s =>
  Got (PlatIs "ios" w s) y fun b s => Got (fun z => IfV b w s z (fun s => On (w.ask "IOSBrowser" [] s) z fun i s => z = w.ask "register" [st "iosbrowser", .none, i] s [(cs "preferred", .bool true)]) fun s => z = (.ok .none, s)) y fun _ s =>
  Got (PlatIs "serenityos" w s) y fun b s => Got (fun z => IfV b w s z (fun s => Direct "Browser" "BackgroundBrowser" "Browser" w s z) fun s => z = (.ok .none, s)) y fun _ s =>
  Glob s "sys.platform" y fun p => Got (fun z => OnSome (textOf p) (fun t => (t.take 3 = cs "win" → WinBrowsers w s z) ∧ (¬t.take 3 = cs "win" → UnixBrowsers w s z)) (z = (.error badShape, s))) y fun _ s => Got (FromEnv w s) y fun _ s => y = (.ok .none, s)
theorem standard_iff {w s y} : StandardAt w s y ↔ y = standard w s := by
  unfold StandardAt standard; rw [bind_run]
  refine fresh_iff fun _ _ => ?_
  repeat' (first | wb1 | exact platIs_iff | exact macs_iff _ _ | exact direct_iff | exact winBrowsers_iff | exact unixBrowsers_iff | exact fromEnv_iff)

/-! ### WindowsDefault.open (:606-616) and _macos_default_browser_bundle_id (:623-646) -/
def windowsOpen (url : V) (_ _ : O) : M V := do let _ ← audited url; tryX (do let _ ← call "os.startfile" [url]; return .bool true) ["OSError"] fun _ => return .bool false
def WindowsOpenAt (url : V) (_ _ : O) (w : World) (s : S) (y : R V) : Prop := Got (Audited url w s) y fun _ s => Tried (fun z : R V => On (w.ask "os.startfile" [url] s) z fun _ s => z = (.ok (.bool true), s)) ["OSError"] y (fun _ s => y = (.ok (.bool false), s)) fun r s => y = (.ok r, s)
theorem windowsOpen_iff {u a b w s y} : WindowsOpenAt u a b w s y ↔ y = windowsOpen u a b w s := by
  unfold WindowsOpenAt windowsOpen
  repeat' (first | wb1 | exact audited_iff)
/-- `v.get(key, d)`, with the default as it stands in the call; a dict with keys that are no objects -/
def getK (v : V) (key : String) (d : Option V) : M V := onSome (pairsOf v) (fun l => match findBy (fun q => decide (q = st key)) l with | some x => return x | none => return d.getD .none) (method "get" v (st key :: d.toList))
def GetK (v : V) (key : String) (d : Option V) (w : World) (s : S) (y : R V) : Prop := OnSome (pairsOf v) (fun l => FindBy (· = st key) l (fun x => y = (.ok x, s)) (y = (.ok (d.getD .none), s))) (Method "get" v (st key :: d.toList) [] w s y)
theorem getK_iff {v k d w s y} : GetK v k d w s y ↔ y = getK v k d w s := onSome_iff (fun l => by
    refine (findBy_iff (fun _ => decide_eq_true_iff.symm) (p := fun x => (.ok x, s)) (q := (.ok (d.getD .none), s)) (fun _ => Iff.rfl) Iff.rfl l).trans (iff_of_eq (congrArg (y = ·) ?_))
    cases findBy (fun q => decide (q = st k)) l <;> rfl) method_iff
def handlerOf (h : V) : M (Option V) := do
  let u ← getK h "LSHandlerURLScheme" none
  let e ← eqT u "https"
  ifV e (do let a ← getK h "LSHandlerRoleAll" none; ifV a (return some a) (do let b ← getK h "LSHandlerRoleViewer" none; return some b)) (return none)
def HandlerOf (h : V) (w : World) (s : S) (y : R (Option V)) : Prop := Got (GetK h "LSHandlerURLScheme" none w s) y fun u s => Got (EqT u "https" w s) y fun e s => IfV e w s y
  (fun s => Got (GetK h "LSHandlerRoleAll" none w s) y fun a s => IfV a w s y (fun s => y = (.ok (some a), s)) fun s => Got (GetK h "LSHandlerRoleViewer" none w s) y fun b s => y = (.ok (some b), s)) fun s => y = (.ok none, s)
theorem handlerOf_iff {h w s y} : HandlerOf h w s y ↔ y = handlerOf h w s := by
  unfold HandlerOf handlerOf
  repeat' (first | wb1 | exact getK_iff)
def unboundX : X := builtinX "UnboundLocalError" ["NameError"] (cs "cannot access local variable 'data' where it is not associated with a value")
def plistPath : V := st "~/Library/Preferences/com.apple.LaunchServices/com.apple.launchservices.secure.plist"
def bundleId (n : Nat) : M V := do
  let p ← call "os.path.expanduser" [plistPath]
  let r ← tryX (do
    let f ← call "builtins.open" [p, st "rb"]
    let data ← withM (raise unboundX) f fun f => call "plistlib.load" [f]
    let l ← getK data "LSHandlers" (some (V.list []))
    firstA l handlerOf n) ["OSError", "KeyError", "ValueError"] fun _ => return none
  onSome r (fun v => return v) (return st "com.apple.Safari")
/-- The first handler for https gives the answer, its role for all or else that for viewers, None too; Safari without such a handler and for an OSError, KeyError or ValueError of any step behind the first -/
def BundleIdAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.expanduser" [st "~/Library/Preferences/com.apple.LaunchServices/com.apple.launchservices.secure.plist"] s) y fun p s =>
  Got (fun z => Tried (fun x => On (w.ask "builtins.open" [p, st "rb"] s) x fun f s => Got (WithM (fun s x => x = (.error unboundX, s)) f (fun f s x => x = w.ask "plistlib.load" [f] s) w s) x fun data s => Got (GetK data "LSHandlers" (some (V.list [])) w s) x fun l s =>
    FirstA l (HandlerOf · w) n w s x) ["OSError", "KeyError", "ValueError"] z (fun _ s => z = (.ok none, s)) fun r s => z = (.ok r, s)) y fun r s => OnSome r (fun v => y = (.ok v, s)) (y = (.ok (st "com.apple.Safari"), s))
theorem bundleId_iff {n w s y} : BundleIdAt n w s y ↔ y = bundleId n w s := by
  unfold BundleIdAt bundleId
  repeat' (first | wb1 | exact getK_iff | exact firstA_iff (w := w) (body := handlerOf) (fun _ _ _ => handlerOf_iff))
theorem bundleId_settled : Settled bundleId := settled fun _ => le_bind (le_refl _) fun _ => le_bind (le_try (by decide) (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => firstA_le) fun _ => le_refl _) fun _ => le_refl _

/-! ### MacOS.open (:674-691) and MacOSXOSAScript (:694-744) -/
/-- `a, sep, b = v.partition(':')` -/
def colonIn (t : T) : V × V × V := if 58 ∈ t then (.str (t.takeWhile (· ≠ 58)), st ":", .str ((t.dropWhile (· ≠ 58)).drop 1)) else (.str t, st "", st "")
def ColonIn (t : T) (r : V × V × V) : Prop := (∃ a b, t = a ++ 58 :: b ∧ 58 ∉ a ∧ r = (.str a, st ":", .str b)) ∨ (58 ∉ t ∧ r = (.str t, st "", st ""))
theorem colonIn_iff {t r} : ColonIn t r ↔ r = colonIn t := by
  unfold ColonIn colonIn
  by_cases h : 58 ∈ t
  · rw [if_pos h]
    constructor
    · rintro (⟨a, b, rfl, n, rfl⟩ | ⟨n, _⟩)
      · have e : ∀ c ∈ a, decide (c ≠ 58) = true := fun c m => by simpa using fun e : c = 58 => n (e ▸ m)
        rw [List.takeWhile_append_of_pos e, List.dropWhile_append_of_pos e]; simp
      · exact absurd h n
    · rintro rfl
      refine .inl ⟨t.takeWhile (· ≠ 58), (t.dropWhile (· ≠ 58)).drop 1, ?_, fun m => by simpa using List.all_eq_true.1 (List.all_takeWhile (p := fun c => decide (c ≠ 58)) (l := t)) 58 m, rfl⟩
      have k : ∀ l : T, 58 ∈ l → l = l.takeWhile (· ≠ 58) ++ 58 :: (l.dropWhile (· ≠ 58)).drop 1 := by
        intro l; induction l with
        | nil => intro m; cases m
        | cons c l ih =>
          intro m
          by_cases e : c = 58
          · subst e; simp
          · have m' : 58 ∈ l := by rcases List.mem_cons.1 m with q | q; exact absurd q.symm e; exact q
            simpa [e] using ih m'
      exact k t h
  · rw [if_neg h]; exact ⟨fun q => by rcases q with ⟨a, b, rfl, _⟩ | ⟨_, q⟩; exact absurd (by simp) h; exact q, fun q => .inr ⟨h, q⟩⟩
def partition (v : V) : M (V × V × V) := onSome (textOf v) (fun t => return colonIn t) (if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else do let r ← method "partition" v [st ":"]; unpack3 r)
def Partition (v : V) (w : World) (s : S) (y : R V) (K : V → V → V → S → Prop) : Prop := OnSome (textOf v) (fun t => ∀ a b c, ColonIn t (a, b, c) → K a b c s) (((rawOf v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧
  (¬(rawOf v).isSome = true → Got (Method "partition" v [st ":"] [] w s) y fun r s => Unpack3 r w s y K))
theorem partition_iff {v w s y} {K : V → V → V → S → Prop} {k : V × V × V → S → R V} (h : ∀ a b c s, K a b c s ↔ y = k (a, b, c) s) : Partition v w s y K ↔ y = Then (partition v w s) k := onSome_then (fun t => by
    simp only [colonIn_iff]
    exact ⟨fun q => (h _ _ _ _).1 (q _ _ _ rfl), fun q a b c e => (h _ _ _ _).2 (e ▸ q)⟩) (by
    rw [ite_run, then_ite]; refine if_iff Iff.rfl ?_
    rw [bind_run, then_then]; exact got_iff (fun _ => method_iff) fun _ _ => unpack3_iff h)
/-- `sep and proto.lower() in {'http', 'https'}` -/
def isHttp (sep proto : V) : M V := ifV sep (do let l ← lowerM proto; inSet ["http", "https"] l) (return .bool false)
def IsHttp (sep proto : V) (w : World) (s : S) (y : R V) : Prop := IfV sep w s y (fun s => Got (LowerAt proto w s) y fun l s => InSet ["http", "https"] l w s y) fun s => y = (.ok (.bool false), s)
theorem isHttp_iff {a b w s y} : IsHttp a b w s y ↔ y = isHttp a b w s := by unfold IsHttp isHttp; wb
/-- `self._BUNDLE_IDS.get(self.name.lower())`, for a dict of texts -/
def known? (c : String) : M V := do
  let d ← ownA "self._BUNDLE_IDS" c
  let n ← ownA "self.name" c
  let k ← lowerM n
  let _ ← hashK k
  onSome (pairsOf d) (fun l _ s => (.ok ((findBy (sameKey s k) l).getD .none), s)) (raise badShape)
def Known (c : String) (w : World) (s : S) (y : R V) : Prop := Own s "self._BUNDLE_IDS" c y fun d => Own s "self.name" c y fun n => Got (LowerAt n w s) y fun k s => Got (HashK k w s) y fun _ s => OnSome (pairsOf d) (fun l => FindBy (SameKey s k) l (fun v => y = (.ok v, s)) (y = (.ok .none, s))) (y = (.error badShape, s))
theorem known_iff {c w s y} : Known c w s y ↔ y = known? c w s := by
  unfold Known known?
  repeat' (first | wb1 | (refine onSome_iff (fun l => ?_) Iff.rfl))
  rename_i l _
  refine (findBy_iff sameKey_iff (p := fun v => (.ok v, _)) (q := (.ok .none, _)) (fun _ => Iff.rfl) Iff.rfl _).trans (iff_of_eq (congrArg (_ = ·) ?_))
  split <;> simp_all
def macCmd (url : V) : M V := do
  let n ← ownA "self.name" "MacOS"
  let e ← eqT n "default"
  ifV e (do
    let (p, q, _) ← partition url
    let h ← isHttp q p
    ifV h (return V.list [st "/usr/bin/open", url]) (do let b ← call "_macos_default_browser_bundle_id"; return V.list [st "/usr/bin/open", st "-b", b, url])) (do
    let b ← known? "MacOS"
    ifV b (return V.list [st "/usr/bin/open", st "-b", b, url]) (do let n ← ownA "self.name" "MacOS"; return V.list [st "/usr/bin/open", st "-a", n, url]))
def MacCmd (url : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.name" "MacOS" y fun n => Got (EqT n "default" w s) y fun e s => IfV e w s y (fun s => Partition url w s y fun p q _ s => Got (IsHttp q p w s) y fun h s => IfV h w s y (fun s => y = (.ok (V.list [st "/usr/bin/open", url]), s)) fun s =>
    On (w.ask "_macos_default_browser_bundle_id" [] s) y fun b s => y = (.ok (V.list [st "/usr/bin/open", st "-b", b, url]), s)) fun s =>
  Got (Known "MacOS" w s) y fun b s => IfV b w s y (fun s => y = (.ok (V.list [st "/usr/bin/open", st "-b", b, url]), s)) fun s => Own s "self.name" "MacOS" y fun n => y = (.ok (V.list [st "/usr/bin/open", st "-a", n, url]), s)
theorem macCmd_iff {u w s y} : MacCmd u w s y ↔ y = macCmd u w s := by
  unfold MacCmd macCmd
  repeat' (first | wb1 | exact known_iff | exact isHttp_iff | (simp only [bind_run]; refine partition_iff fun _ _ _ _ => ?_))
def macOpen (url : V) (_ _ : O) : M V := do
  let _ ← audited url
  let c ← macCmd url
  let p ← call "subprocess.run" [c] [(cs "stderr", devnull)]
  let r ← method ".returncode" p []
  eqI r 0
/-- An http or https url goes to /usr/bin/open alone for the default browser, another one to the bundle of the default browser, and for a named browser to its bundle or its name -/
def MacOpenAt (url : V) (_ _ : O) (w : World) (s : S) (y : R V) : Prop := Got (Audited url w s) y fun _ s => Got (MacCmd url w s) y fun c s => On (w.ask "subprocess.run" [c] s [(cs "stderr", cls "subprocess.DEVNULL")]) y fun p s => Got (Method ".returncode" p [] [] w s) y fun r s => EqI r 0 w s y
theorem macOpen_iff {u a b w s y} : MacOpenAt u a b w s y ↔ y = macOpen u a b w s := by
  unfold MacOpenAt macOpen
  repeat' (first | wb1 | exact audited_iff | exact macCmd_iff)
def osaInit (name : O) : M V := do
  let _ ← call "import" [st "warnings"]
  let _ ← call "warnings._deprecated" [st "webbrowser.MacOSXOSAScript"] [(cs "remove", Dt.tupleV [.int 3, .int 17])]
  let _ ← call "super().__init__" [dflt name (st "default")]
  return .none
def OsaInitAt (name : O) (w : World) (s : S) (y : R V) : Prop := ∀ n, Arg name (st "default") n → On (w.ask "import" [st "warnings"] s) y fun _ s => On (w.ask "warnings._deprecated" [st "webbrowser.MacOSXOSAScript"] s [(cs "remove", Dt.tupleV [.int 3, .int 17])]) y fun _ s =>
  On (w.ask "super().__init__" [n] s) y fun _ s => y = (.ok .none, s)
theorem osaInit_iff {a w s y} : OsaInitAt a w s y ↔ y = osaInit a w s := by unfold OsaInitAt osaInit; simp only [arg_all]; wb
def scriptHead : T := cs "\n                        use framework \"AppKit\"\n                        use AppleScript version \"2.4\"\n                        use scripting additions\n\n                        property NSWorkspace : a reference to current application's NSWorkspace\n                        property NSURL : a reference to current application's NSURL\n\n                        set http_url to NSURL's URLWithString:\"https://python.org\"\n                        set browser_url to (NSWorkspace's sharedWorkspace)'s ¬\n                            URLForApplicationToOpenURL:http_url\n                        set app_path to browser_url's relativePath as text -- NSURL to absolute path '/Applications/Safari.app'\n\n                        tell application app_path\n                            activate\n                            open location \""
def scriptTail : T := cs "\"\n                        end tell\n                    "
def osaScript (url : V) : M V := do
  let n ← ownA "self.name" "MacOSXOSAScript"
  let e ← eqT n "default"
  ifV e (do
    let (p, q, _) ← partition url
    let h ← isHttp q p
    ifV h (do let t ← fmt url; return .str (cs "open location \"" ++ (t ++ cs "\""))) (do let t ← fmt url; return .str (scriptHead ++ (t ++ scriptTail)))) (do
    let n ← ownA "self.name" "MacOSXOSAScript"
    let n ← fmt n
    let t ← fmt url
    return .str (cs "\n                   tell application \"" ++ (n ++ (cs "\"\n                       activate\n                       open location \"" ++ (t ++ cs "\"\n                   end\n                   ")))))
def OsaScript (url : V) (w : World) (s : S) (y : R V) : Prop := Own s "self.name" "MacOSXOSAScript" y fun n => Got (EqT n "default" w s) y fun e s => IfV e w s y (fun s => Partition url w s y fun p q _ s => Got (IsHttp q p w s) y fun h s => IfV h w s y
    (fun s => Fmt url w s y fun t s => y = (.ok (.str (cs "open location \"" ++ (t ++ cs "\""))), s)) fun s => Fmt url w s y fun t s => y = (.ok (.str (scriptHead ++ (t ++ scriptTail))), s)) fun s =>
  Own s "self.name" "MacOSXOSAScript" y fun n => Fmt n w s y fun n s => Fmt url w s y fun t s => y = (.ok (.str (cs "\n                   tell application \"" ++ (n ++ (cs "\"\n                       activate\n                       open location \"" ++ (t ++ cs "\"\n                   end\n                   "))))), s)
theorem osaScript_iff {u w s y} : OsaScript u w s y ↔ y = osaScript u w s := by
  unfold OsaScript osaScript
  repeat' (first | wb1 | exact isHttp_iff | (simp only [bind_run]; refine partition_iff fun _ _ _ _ => ?_))
def osaOpen (url : V) (_ _ : O) : M V := do
  let _ ← audited url
  let u ← replaceAny url (st "\"") (st "%22")
  let t ← osaScript u
  let p ← call "os.popen" [st "/usr/bin/osascript", st "w"]
  if p = .none then return .bool false else do
    let _ ← method "write" p [t]
    let r ← method "close" p []
    notV r
/-- A quotation mark of the url is %22 in the script that osascript reads; what close() gives is false for a success. -/
def OsaOpenAt (url : V) (_ _ : O) (w : World) (s : S) (y : R V) : Prop := Got (Audited url w s) y fun _ s => Got (ReplaceAny url (st "\"") (st "%22") w s) y fun u s => Got (OsaScript u w s) y fun t s => On (w.ask "os.popen" [st "/usr/bin/osascript", st "w"] s) y fun p s =>
  (p = .none → y = (.ok (.bool false), s)) ∧ (¬p = .none → Got (Method "write" p [t] [] w s) y fun _ s => Got (Method "close" p [] [] w s) y fun r s => NotV r w s y)
theorem osaOpen_iff {u a b w s y} : OsaOpenAt u a b w s y ↔ y = osaOpen u a b w s := by
  unfold OsaOpenAt osaOpen
  repeat' (first | wb1 | exact audited_iff | exact osaScript_iff)

/-! ### IOSBrowser.open (:756-809) -/
/-- `objc.objc_msgSend.name = v` -/
def setSend (name : String) (v : V) : M V := do let o ← glob "objc"; let m ← method ".objc_msgSend" o []; call "setattr" [m, st name, v]
def SetSend (name : String) (v : V) (w : World) (s : S) (y : R V) : Prop := Glob s "objc" y fun o => Got (Method ".objc_msgSend" o [] [] w s) y fun m s => y = w.ask "setattr" [m, st name, v] s
theorem setSend_iff {a b w s y} : SetSend a b w s y ↔ y = setSend a b w s := by unfold SetSend setSend; wb
/-- `objc.objc_msgSend(*args)` -/
def send (args : List V) : M V := do let o ← glob "objc"; let m ← method ".objc_msgSend" o []; callK m args []
def Send (args : List V) (w : World) (s : S) (y : R V) : Prop := Glob s "objc" y fun o => Got (Method ".objc_msgSend" o [] [] w s) y fun m s => CallK m args [] w s y
theorem send_iff {a w s y} : Send a w s y ↔ y = send a w s := by unfold Send send; wb
/-- `objc.f(name)`, for a name that is bytes -/
def objcOf (f name : String) : M V := do let o ← glob "objc"; method f o [bytesV (cs name)]
def ObjcOf (f name : String) (w : World) (s : S) (y : R V) : Prop := Glob s "objc" y fun o => Method f o [bytesV (cs name)] [] w s y
theorem objcOf_iff {a b w s y} : ObjcOf a b w s y ↔ y = objcOf a b w s := by unfold ObjcOf objcOf; wb
def voidP : V := cls "c_void_p"
def iosOpen (url : V) (_ _ : O) : M V := do
  let _ ← audited url
  let o ← glob "objc"
  if o = .none then return .bool false else do
    let _ ← setSend "restype" voidP
    let str ← objcOf "objc_getClass" "NSString"
    let mk ← objcOf "sel_registerName" "stringWithCString:encoding:"
    let _ ← setSend "argtypes" (V.list [voidP, voidP, cls "c_char_p", cls "c_ulong"])
    let o ← glob "objc"
    let m ← method ".objc_msgSend" o []
    let b ← utf8Of url
    let text ← callK m [str, mk, b, .int 4] []
    let nsurl ← objcOf "objc_getClass" "NSURL"
    let sel ← objcOf "sel_registerName" "URLWithString:"
    let _ ← setSend "argtypes" (V.list [voidP, voidP, voidP])
    let u ← send [nsurl, sel, text]
    let app ← objcOf "objc_getClass" "UIApplication"
    let sel ← objcOf "sel_registerName" "sharedApplication"
    let _ ← setSend "argtypes" (V.list [voidP, voidP])
    let app ← send [app, sel]
    let sel ← objcOf "sel_registerName" "openURL:options:completionHandler:"
    let _ ← setSend "argtypes" (V.list [voidP, voidP, voidP, voidP, voidP])
    let _ ← setSend "restype" .none
    let _ ← send [app, sel, u, .none, .none]
    return .bool true
/-- False without ctypes. Else a text of the bytes of the url in UTF-8, a url of this text, the application, and its message to open the url, each with the types that are set before; the answer is True whatever the last message gives. -/
def IosOpenAt (url : V) (_ _ : O) (w : World) (s : S) (y : R V) : Prop := Got (Audited url w s) y fun _ s => Glob s "objc" y fun o => (o = .none → y = (.ok (.bool false), s)) ∧ (¬o = .none → Got (SetSend "restype" (cls "c_void_p") w s) y fun _ s =>
  Got (ObjcOf "objc_getClass" "NSString" w s) y fun str s => Got (ObjcOf "sel_registerName" "stringWithCString:encoding:" w s) y fun mk s => Got (SetSend "argtypes" (V.list [cls "c_void_p", cls "c_void_p", cls "c_char_p", cls "c_ulong"]) w s) y fun _ s =>
  Glob s "objc" y fun o => Got (Method ".objc_msgSend" o [] [] w s) y fun m s => Got (Utf8Of url w s) y fun b s => Got (CallK m [str, mk, b, .int 4] [] w s) y fun text s =>
  Got (ObjcOf "objc_getClass" "NSURL" w s) y fun nsurl s => Got (ObjcOf "sel_registerName" "URLWithString:" w s) y fun sel s => Got (SetSend "argtypes" (V.list [cls "c_void_p", cls "c_void_p", cls "c_void_p"]) w s) y fun _ s => Got (Send [nsurl, sel, text] w s) y fun u s =>
  Got (ObjcOf "objc_getClass" "UIApplication" w s) y fun app s => Got (ObjcOf "sel_registerName" "sharedApplication" w s) y fun sel s => Got (SetSend "argtypes" (V.list [cls "c_void_p", cls "c_void_p"]) w s) y fun _ s => Got (Send [app, sel] w s) y fun app s =>
  Got (ObjcOf "sel_registerName" "openURL:options:completionHandler:" w s) y fun sel s => Got (SetSend "argtypes" (V.list [cls "c_void_p", cls "c_void_p", cls "c_void_p", cls "c_void_p", cls "c_void_p"]) w s) y fun _ s => Got (SetSend "restype" .none w s) y fun _ s =>
  Got (Send [app, sel, u, .none, .none] w s) y fun _ s => y = (.ok (.bool true), s))
theorem iosOpen_iff {u a b w s y} : IosOpenAt u a b w s y ↔ y = iosOpen u a b w s := by
  unfold IosOpenAt iosOpen
  repeat' (first | wb1 | exact audited_iff | exact setSend_iff | exact objcOf_iff | exact send_iff)

/-! ### parse_args (:812-829) and main (:832-837) -/
def optKw (n : Int) (h : String) : List (T × V) := [(cs "action", st "store_const"), (cs "const", .int n), (cs "default", .int 0), (cs "dest", st "new_win"), (cs "help", st h)]
def parseW (args : V) : M V := do
  let _ ← call "import" [st "argparse"]
  let p ← call "argparse.ArgumentParser" [] [(cs "description", st "Open URL in a web browser.")]
  let _ ← method "add_argument" p [st "url"] [(cs "help", st "URL to open")]
  let g ← method "add_mutually_exclusive_group" p []
  let _ ← method "add_argument" g [st "-n", st "--new-window"] (optKw 1 "open new window")
  let _ ← method "add_argument" g [st "-t", st "--new-tab"] (optKw 2 "open new tab")
  method "parse_args" p [args]
def ParseWAt (args : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "argparse"] s) y fun _ s => On (w.ask "argparse.ArgumentParser" [] s [(cs "description", st "Open URL in a web browser.")]) y fun p s => Got (Method "add_argument" p [st "url"] [(cs "help", st "URL to open")] w s) y fun _ s =>
  Got (Method "add_mutually_exclusive_group" p [] [] w s) y fun g s => Got (Method "add_argument" g [st "-n", st "--new-window"] [(cs "action", st "store_const"), (cs "const", .int 1), (cs "default", .int 0), (cs "dest", st "new_win"), (cs "help", st "open new window")] w s) y fun _ s =>
  Got (Method "add_argument" g [st "-t", st "--new-tab"] [(cs "action", st "store_const"), (cs "const", .int 2), (cs "default", .int 0), (cs "dest", st "new_win"), (cs "help", st "open new tab")] w s) y fun _ s => Method "parse_args" p [args] [] w s y
theorem parseW_iff {a w s y} : ParseWAt a w s y ↔ y = parseW a w s := by unfold ParseWAt parseW; wb
def mainW (args : O) : M V := do
  let a ← call "parse_args" [dflt args .none]
  let u ← method ".url" a []
  let n ← method ".new_win" a []
  let _ ← call "open" [u, n]
  let _ ← call "print" [.str [7]]
  return .none
def MainWAt (args : O) (w : World) (s : S) (y : R V) : Prop := ∀ g, Arg args .none g → On (w.ask "parse_args" [g] s) y fun a s => Got (Method ".url" a [] [] w s) y fun u s => Got (Method ".new_win" a [] [] w s) y fun n s => On (w.ask "open" [u, n] s) y fun _ s => On (w.ask "print" [.str [7]] s) y fun _ s => y = (.ok .none, s)
theorem mainW_iff {a w s y} : MainWAt a w s y ↔ y = mainW a w s := by unfold MainWAt mainW; simp only [arg_all]; wb
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
