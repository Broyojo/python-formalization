import PyLean.TextLibs.Sc.Body

/-! Lib/sysconfig/__init__.py:278-505: schemes, the Makefile, the module of build variables, config.h and the paths -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
/-! ### _get_preferred_schemes (:278-296), get_preferred_scheme (:299-308), get_default_scheme (:311-312) -/
/-- A new dict of the scheme for prefix, home and user, by the system -/
def preferredSchemes : M V := do
  let n ← glob "os.name"
  if n = st "nt" then newDict [(st "prefix", st "nt"), (st "home", st "posix_home"), (st "user", st "nt_user")] else (do let p ← sysA "platform"; if p = st "darwin" then (do let f ← sysA "_framework"; ifV f (newDict [(st "prefix", st "posix_prefix"), (st "home", st "posix_home"), (st "user", st "osx_framework_user")]) (newDict [(st "prefix", st "posix_prefix"), (st "home", st "posix_home"), (st "user", st "posix_user")])) else newDict [(st "prefix", st "posix_prefix"), (st "home", st "posix_home"), (st "user", st "posix_user")])
def PreferredSchemesAt  (w : World) (s : S) (y : R V) : Prop := Glob s "os.name" y fun n =>
  (n = st "nt" → NewDict [(st "prefix", st "nt"), (st "home", st "posix_home"), (st "user", st "nt_user")] w s y) ∧ (¬(n = st "nt") → SysA s "platform" y fun p =>
  (p = st "darwin" → SysA s "_framework" y fun f =>
  IfV f w s y (fun s => NewDict [(st "prefix", st "posix_prefix"), (st "home", st "posix_home"), (st "user", st "osx_framework_user")] w s y) fun s => NewDict [(st "prefix", st "posix_prefix"), (st "home", st "posix_home"), (st "user", st "posix_user")] w s y) ∧ (¬(p = st "darwin") → NewDict [(st "prefix", st "posix_prefix"), (st "home", st "posix_home"), (st "user", st "posix_user")] w s y))
theorem preferredSchemes_iff  {w s y} : PreferredSchemesAt  w s y ↔ y = preferredSchemes  w s := by
  unfold PreferredSchemesAt preferredSchemes
  sc
def noScheme (k v : T) : X := builtinX "ValueError" [] (k ++ cs " returned " ++ v ++ cs ", which is not a valid scheme on this platform")
/-- 'venv' for prefix in a virtual environment, else what _get_preferred_schemes has for the key, which has to be a scheme of _INSTALL_SCHEMES -/
def preferredScheme (key : V) : M V := do
  let e ← eqT key "prefix"
  let b ← ifV e (do let a ← sysA "prefix"; let b ← sysA "base_prefix"; neV a b) (return (V.bool false))
  ifV b (return st "venv") (do let d ← call "_get_preferred_schemes" []; let v ← itemAt d key; let i ← glob "_INSTALL_SCHEMES"; let h ← hasIn v i; ifV h (return v) (do let k ← reprV key; let r ← reprV v; raise (noScheme k r)))
def PreferredSchemeAt (key : V) (w : World) (s : S) (y : R V) : Prop := Got (EqT key "prefix" w s) y fun e s =>
  Got (fun z => IfV e w s z (fun s => SysA s "prefix" z fun a =>
  SysA s "base_prefix" z fun b =>
  NeV a b w s z) fun s => z = (.ok (V.bool false), s)) y fun b s =>
  IfV b w s y (fun s => y = (.ok (st "venv"), s)) fun s => On (w.ask "_get_preferred_schemes" [] s) y fun d s =>
  Got (ItemAt d key w s) y fun v s =>
  Glob s "_INSTALL_SCHEMES" y fun i =>
  Got (HasIn v i w s) y fun h s =>
  IfV h w s y (fun s => y = (.ok v, s)) fun s => ReprV w y key s fun k s =>
  ReprV w y v s fun r s =>
  y = (.error (noScheme k r), s)
theorem preferredScheme_iff {key : V} {w s y} : PreferredSchemeAt key w s y ↔ y = preferredScheme key w s := by
  unfold PreferredSchemeAt preferredScheme
  sc
/-- get_preferred_scheme('prefix') -/
def defaultScheme : M V := do
  call "get_preferred_scheme" [st "prefix"]
def DefaultSchemeAt  (w : World) (s : S) (y : R V) : Prop := y = w.ask "get_preferred_scheme" [st "prefix"] s
theorem defaultScheme_iff  {w s y} : DefaultSchemeAt  w s y ↔ y = defaultScheme  w s := by
  unfold DefaultSchemeAt defaultScheme
  sc
/-! ### get_makefile_filename (:315-333), _import_from_directory (:336-345), _get_sysconfigdata_name (:348-353), _get_sysconfigdata (:356-363), _installation_is_relocated (:366-375), _init_posix (:378-381) -/
/-- The Makefile of the target of a cross build, that of the source tree, or that of the installation -/
def makefileName : M V := do
  let c ← envGet "_PYTHON_PROJECT_BASE" .none
  ifV c (call "os.path.join" [c, st "Makefile"]) (do let b ← glob "_PYTHON_BUILD"; ifV b (do let p ← glob "_PROJECT_BASE"; call "os.path.join" [p, st "Makefile"]) (do let a ← hasA "sys.abiflags"; let t ← (if a = .bool true then (do let v ← glob "_PY_VERSION_SHORT"; let v ← fmt v; let f ← sysA "abiflags"; let f ← fmt f; return V.str (cs "config-" ++ (v ++ f))) else return st "config"); let m ← hasA "sys.implementation._multiarch"; let t ← (if m = .bool true then (do let m ← glob "sys.implementation._multiarch"; let m ← fmt m; addM t (.str (45 :: m))) else return t); let p ← call "get_path" [st "stdlib"]; call "os.path.join" [p, t, st "Makefile"]))
def MakefileNameAt  (w : World) (s : S) (y : R V) : Prop := Got (EnvGet "_PYTHON_PROJECT_BASE" .none s) y fun c s =>
  IfV c w s y (fun s => y = w.ask "os.path.join" [c, st "Makefile"] s) fun s => Glob s "_PYTHON_BUILD" y fun b =>
  IfV b w s y (fun s => Glob s "_PROJECT_BASE" y fun p =>
  y = w.ask "os.path.join" [p, st "Makefile"] s) fun s => Got (HasA "sys.abiflags" w s) y fun a s =>
  Got (fun z => (a = .bool true → Glob s "_PY_VERSION_SHORT" z fun v =>
  Fmt v w s z fun v s =>
  SysA s "abiflags" z fun f =>
  Fmt f w s z fun f s =>
  z = (.ok (V.str (cs "config-" ++ (v ++ f))), s)) ∧ (¬(a = .bool true) → z = (.ok (st "config"), s))) y fun t s =>
  Got (HasA "sys.implementation._multiarch" w s) y fun m s =>
  Got (fun z => (m = .bool true → Glob s "sys.implementation._multiarch" z fun m =>
  Fmt m w s z fun m s =>
  AddAt t (.str (45 :: m)) w s z) ∧ (¬(m = .bool true) → z = (.ok t, s))) y fun t s =>
  On (w.ask "get_path" [st "stdlib"] s) y fun p s =>
  y = w.ask "os.path.join" [p, t, st "Makefile"] s
theorem makefileName_iff  {w s y} : MakefileNameAt  w s y ↔ y = makefileName  w s := by
  unfold MakefileNameAt makefileName
  sc
/-- The module of this name, which is loaded from the one directory path and put into sys.modules when it is not there -/
def importFrom (path name : V) : M V := do
  let m ← glob "sys.modules"
  let b ← hasIn name m
  let _ ← ifV b (return V.none) (do let _ ← call "import" [st "importlib.machinery"]; let _ ← call "import" [st "importlib.util"]; let p ← call "importlib.machinery.PathFinder.find_spec" [name, V.list [path]]; let m ← call "importlib.util.module_from_spec" [p]; let l ← method ".loader" p []; let _ ← method "exec_module" l [m]; let d ← glob "sys.modules"; setAt d name m)
  let m ← glob "sys.modules"
  itemAt m name
def ImportFromAt (path name : V) (w : World) (s : S) (y : R V) : Prop := Glob s "sys.modules" y fun m =>
  Got (HasIn name m w s) y fun b s =>
  Got (fun z => IfV b w s z (fun s => z = (.ok V.none, s)) fun s => On (w.ask "import" [st "importlib.machinery"] s) z fun _ s =>
  On (w.ask "import" [st "importlib.util"] s) z fun _ s =>
  On (w.ask "importlib.machinery.PathFinder.find_spec" [name, V.list [path]] s) z fun p s =>
  On (w.ask "importlib.util.module_from_spec" [p] s) z fun m s =>
  Got (Method ".loader" p [] [] w s) z fun l s =>
  Got (Method "exec_module" l [m] [] w s) z fun _ s =>
  Glob s "sys.modules" z fun d =>
  SetAt d name m w s z) y fun _ s =>
  Glob s "sys.modules" y fun m =>
  ItemAt m name w s y
theorem importFrom_iff {path name : V} {w s y} : ImportFromAt path name w s y ↔ y = importFrom path name w s := by
  unfold ImportFromAt importFrom
  sc
/-- The name from the environment, or one of the flags, the platform and the architecture -/
def dataName : M V := do
  let m ← attrOr "sys.implementation._multiarch" (st "")
  let a ← sysA "abiflags"
  let a ← fmt a
  let p ← sysA "platform"
  let p ← fmt p
  let m ← fmt m
  envGet "_PYTHON_SYSCONFIGDATA_NAME" (.str (cs "_sysconfigdata_" ++ (a ++ 95 :: (p ++ 95 :: m))))
def DataNameAt  (w : World) (s : S) (y : R V) : Prop := Got (AttrOr "sys.implementation._multiarch" (st "") w s) y fun m s =>
  SysA s "abiflags" y fun a =>
  Fmt a w s y fun a s =>
  SysA s "platform" y fun p =>
  Fmt p w s y fun p s =>
  Fmt m w s y fun m s =>
  EnvGet "_PYTHON_SYSCONFIGDATA_NAME" (.str (cs "_sysconfigdata_" ++ (a ++ 95 :: (p ++ 95 :: m)))) s y
theorem dataName_iff  {w s y} : DataNameAt  w s y ↔ y = dataName  w s := by
  unfold DataNameAt dataName
  sc
/-- build_time_vars of the module of that name, from the directory of the environment when that is not empty -/
def sysData : M V := do
  let _ ← call "import" [st "importlib"]
  let n ← call "_get_sysconfigdata_name" []
  let p ← envGet "_PYTHON_SYSCONFIGDATA_PATH" .none
  let m ← ifV p (call "_import_from_directory" [p, n]) (call "importlib.import_module" [n])
  method ".build_time_vars" m []
def SysDataAt  (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "importlib"] s) y fun _ s =>
  On (w.ask "_get_sysconfigdata_name" [] s) y fun n s =>
  Got (EnvGet "_PYTHON_SYSCONFIGDATA_PATH" .none s) y fun p s =>
  Got (fun z => IfV p w s z (fun s => z = w.ask "_import_from_directory" [p, n] s) fun s => z = w.ask "importlib.import_module" [n] s) y fun m s =>
  Method ".build_time_vars" m [] [] w s y
theorem sysData_iff  {w s y} : SysDataAt  w s y ↔ y = sysData  w s := by
  unfold SysDataAt sysData
  sc
/-- Whether prefix or, asked only when that is the same, exec_prefix of the build differs from that of sys; on POSIX only -/
def relocated : M V := do
  let n ← glob "os.name"
  if n ≠ st "posix" then raise (builtinX "NotImplementedError" ["RuntimeError"] (cs "sysconfig._installation_is_relocated() is currently only supported on POSIX")) else (do let d ← call "_get_sysconfigdata" []; let a ← itemAt d (st "prefix"); let b ← attrOr "sys.base_prefix" (st ""); let r ← neV a b; ifV r (return r) (do let a ← itemAt d (st "exec_prefix"); let b ← attrOr "sys.base_exec_prefix" (st ""); neV a b))
def RelocatedAt  (w : World) (s : S) (y : R V) : Prop := Glob s "os.name" y fun n =>
  (n ≠ st "posix" → y = (.error (builtinX "NotImplementedError" ["RuntimeError"] (cs "sysconfig._installation_is_relocated() is currently only supported on POSIX")), s)) ∧ (¬(n ≠ st "posix") → On (w.ask "_get_sysconfigdata" [] s) y fun d s =>
  Got (ItemAt d (st "prefix") w s) y fun a s =>
  Got (AttrOr "sys.base_prefix" (st "") w s) y fun b s =>
  Got (NeV a b w s) y fun r s =>
  IfV r w s y (fun s => y = (.ok r, s)) fun s => Got (ItemAt d (st "exec_prefix") w s) y fun a s =>
  Got (AttrOr "sys.base_exec_prefix" (st "") w s) y fun b s =>
  NeV a b w s y)
theorem relocated_iff  {w s y} : RelocatedAt  w s y ↔ y = relocated  w s := by
  unfold RelocatedAt relocated
  sc
/-- The build variables are put into vars; what vars had stays, in its place and with its value. The update of an object is looked up first, and called with what `|` gave. -/
def initPosix (vars : V) : M V := do
  onPairs vars (fun _ => (do let d ← call "_get_sysconfigdata" []; let n ← orDicts d vars; let _ ← updateAt vars n; return .none)) (do let u ← method ".update" vars []; let d ← call "_get_sysconfigdata" []; let n ← orDicts d vars; let _ ← callK u [n] []; return .none)
def InitPosixAt (vars : V) (w : World) (s : S) (y : R V) : Prop := OnPairs vars s (fun _ => On (w.ask "_get_sysconfigdata" [] s) y fun d s =>
  Got (OrDicts d vars w s) y fun n s =>
  Got (UpdateAt vars n w s) y fun _ s =>
  y = (.ok .none, s)) (Got (Method ".update" vars [] [] w s) y fun u s => On (w.ask "_get_sysconfigdata" [] s) y fun d s =>
  Got (OrDicts d vars w s) y fun n s =>
  Got (CallK u [n] [] w s) y fun _ s =>
  y = (.ok .none, s))
theorem initPosix_iff {vars : V} {w s y} : InitPosixAt vars w s y ↔ y = initPosix vars w s := by
  unfold InitPosixAt initPosix
  sc
/-! ### _init_non_posix (:384-421) -/
/-- Up to ABIFLAGS (:387-407) -/
def nonPosix1 (vars : V) : M V := do
  let _ ← call "import" [st "_winapi"]
  let _ ← call "import" [st "_sysconfig"]
  let v ← call "get_path" [st "stdlib"]
  let _ ← setAt vars (st "LIBDEST") v
  let v ← call "get_path" [st "platstdlib"]
  let _ ← setAt vars (st "BINLIBDEST") v
  let v ← call "get_path" [st "include"]
  let _ ← setAt vars (st "INCLUDEPY") v
  let c ← call "_sysconfig.config_vars" []
  let _ ← updateAt vars c
  let g ← itemAt vars (st "Py_GIL_DISABLED")
  let t ← ifV g (return cs "t") (return [])
  let g ← itemAt vars (st "Py_DEBUG")
  let d ← ifV g (return cs "_d") (return [])
  setAt vars (st "ABIFLAGS") (.str (t ++ d))
def NonPosix1  (vars : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "_winapi"] s) y fun _ s =>
  On (w.ask "import" [st "_sysconfig"] s) y fun _ s =>
  On (w.ask "get_path" [st "stdlib"] s) y fun v s =>
  Got (SetAt vars (st "LIBDEST") v w s) y fun _ s =>
  On (w.ask "get_path" [st "platstdlib"] s) y fun v s =>
  Got (SetAt vars (st "BINLIBDEST") v w s) y fun _ s =>
  On (w.ask "get_path" [st "include"] s) y fun v s =>
  Got (SetAt vars (st "INCLUDEPY") v w s) y fun _ s =>
  On (w.ask "_sysconfig.config_vars" [] s) y fun c s =>
  Got (UpdateAt vars c w s) y fun _ s =>
  Got (ItemAt vars (st "Py_GIL_DISABLED") w s) y fun g s =>
  Got (fun z => IfV g w s z (fun s => z = (.ok (cs "t"), s)) fun s => z = (.ok [], s)) y fun t s =>
  Got (ItemAt vars (st "Py_DEBUG") w s) y fun g s =>
  Got (fun z => IfV g w s z (fun s => z = (.ok (cs "_d"), s)) fun s => z = (.ok [], s)) y fun d s =>
  SetAt vars (st "ABIFLAGS") (.str (t ++ d)) w s y
theorem nonPosix1_iff {vars : V} {w s y} : NonPosix1  vars w s y ↔ y = nonPosix1 vars w s := by
  unfold NonPosix1  nonPosix1
  sc
/-- From LIBDIR on (:409-421) -/
def nonPosix2 (vars : V) : M V := do
  let b ← call "get_config_var" [st "installed_base"]
  let p ← call "os.path.join" [b, st "libs"]
  let v ← call "_safe_realpath" [p]
  let _ ← setAt vars (st "LIBDIR") v
  let h ← hasA "sys.dllhandle"
  let _ ← (if h = .bool true then (do let h ← sysA "dllhandle"; let h ← call "_winapi.GetModuleFileName" [h]; let h ← call "_safe_realpath" [h]; let v ← call "os.path.basename" [h]; let _ ← setAt vars (st "LIBRARY") v; let v ← itemAt vars (st "LIBRARY"); setAt vars (st "LDLIBRARY") v) else return V.none)
  let _ ← setAt vars (st "EXE") (st ".exe")
  let v ← glob "_PY_VERSION_SHORT_NO_DOT"
  let _ ← setAt vars (st "VERSION") v
  let e ← sysA "executable"
  let e ← call "_safe_realpath" [e]
  let v ← call "os.path.dirname" [e]
  let _ ← setAt vars (st "BINDIR") v
  let p ← itemAt vars (st "prefix")
  let tz ← call "os.path.join" [p, st "share", st "zoneinfo"]
  let b ← call "os.path.exists" [tz]
  let _ ← ifV b (setAt vars (st "TZPATH") tz) (setAt vars (st "TZPATH") (st ""))
  return .none
def NonPosix2  (vars : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "get_config_var" [st "installed_base"] s) y fun b s =>
  On (w.ask "os.path.join" [b, st "libs"] s) y fun p s =>
  On (w.ask "_safe_realpath" [p] s) y fun v s =>
  Got (SetAt vars (st "LIBDIR") v w s) y fun _ s =>
  Got (HasA "sys.dllhandle" w s) y fun h s =>
  Got (fun z => (h = .bool true → SysA s "dllhandle" z fun h =>
  On (w.ask "_winapi.GetModuleFileName" [h] s) z fun h s =>
  On (w.ask "_safe_realpath" [h] s) z fun h s =>
  On (w.ask "os.path.basename" [h] s) z fun v s =>
  Got (SetAt vars (st "LIBRARY") v w s) z fun _ s =>
  Got (ItemAt vars (st "LIBRARY") w s) z fun v s =>
  SetAt vars (st "LDLIBRARY") v w s z) ∧ (¬(h = .bool true) → z = (.ok V.none, s))) y fun _ s =>
  Got (SetAt vars (st "EXE") (st ".exe") w s) y fun _ s =>
  Glob s "_PY_VERSION_SHORT_NO_DOT" y fun v =>
  Got (SetAt vars (st "VERSION") v w s) y fun _ s =>
  SysA s "executable" y fun e =>
  On (w.ask "_safe_realpath" [e] s) y fun e s =>
  On (w.ask "os.path.dirname" [e] s) y fun v s =>
  Got (SetAt vars (st "BINDIR") v w s) y fun _ s =>
  Got (ItemAt vars (st "prefix") w s) y fun p s =>
  On (w.ask "os.path.join" [p, st "share", st "zoneinfo"] s) y fun tz s =>
  On (w.ask "os.path.exists" [tz] s) y fun b s =>
  Got (fun z => IfV b w s z (fun s => SetAt vars (st "TZPATH") tz w s z) fun s => SetAt vars (st "TZPATH") (st "") w s z) y fun _ s =>
  y = (.ok .none, s)
theorem nonPosix2_iff {vars : V} {w s y} : NonPosix2  vars w s y ↔ y = nonPosix2 vars w s := by
  unfold NonPosix2  nonPosix2
  sc
/-- Fourteen names are set in vars, each at its step, with those of _sysconfig.config_vars() behind the first three; LIBRARY and LDLIBRARY only where sys has a dllhandle. -/
def initNonPosix (vars : V) : M V := do
  let _ ← nonPosix1 vars
  nonPosix2 vars
def InitNonPosixAt (vars : V) (w : World) (s : S) (y : R V) : Prop := Got (NonPosix1 vars w s) y fun _ s =>
  NonPosix2 vars w s y
theorem initNonPosix_iff {vars : V} {w s y} : InitNonPosixAt vars w s y ↔ y = initNonPosix vars w s := by
  unfold InitNonPosixAt initNonPosix
  sc
/-! ### parse_config_h (:428-463) -/
def wordC (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || (48 ≤ c && c ≤ 57) || c = 95
/-- (?:[A-Z]|_Py_)[A-Za-z0-9_]+ -/
def isName (n : T) : Bool := n.all wordC && match n with | c :: d :: r => (65 ≤ c && c ≤ 90) || (c = 95 && d = 80 && match r with | 121 :: 95 :: _ :: _ => true | _ => false) | _ => false
def IsName (n : T) : Prop := (∀ c ∈ n, (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95) ∧ ((∃ c d r, n = c :: d :: r ∧ 65 ≤ c ∧ c ≤ 90) ∨ ∃ d r, n = cs "_Py_" ++ d :: r)
theorem wordC_iff {c} : wordC c = true ↔ (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95 := by unfold wordC; simp [or_assoc]
theorem isName_iff {n} : IsName n ↔ isName n = true := by
  unfold IsName isName
  rw [Bool.and_eq_true, List.all_eq_true]
  refine and_congr (forall_congr' fun _ => forall_congr' fun _ => wordC_iff.symm) ?_
  rcases n with _ | ⟨c, _ | ⟨d, r⟩⟩
  · simp [cs]
  · simp [cs]
  · constructor
    · rintro (⟨_, _, _, e, h1, h2⟩ | ⟨x, u, e⟩)
      · cases e; simp [h1, h2]
      · have e' : c :: d :: r = 95 :: 80 :: 121 :: 95 :: x :: u := e
        cases e'; rfl
    · intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨rfl, rfl⟩, h⟩
      · exact .inl ⟨c, d, r, rfl, h.1, h.2⟩
      · split at h
        · rename_i x u; exact .inr ⟨x, u, rfl⟩
        · cases h
/-- t is a, a name, b, and then rest -/
def Named (a b t : T) (x : T × T) : Prop := t = a ++ (x.1 ++ (b ++ x.2)) ∧ IsName x.1
/-- What is behind a at the start of t -/
def cutOff : T → T → Option T | [], t => some t | _ :: _, [] => none | c :: a, d :: t => if c = d then cutOff a t else none
/-- `a(name)b` at the start of t, where b begins with a character that no name has -/
def named? (a b t : T) : Option (T × T) := match cutOff a t with
  | none => none
  | some u => let n := u.takeWhile wordC
    match cutOff b (u.dropWhile wordC) with | none => none | some r => if isName n = true then some (n, r) else none
theorem cutOff_iff : ∀ {a t u : T}, cutOff a t = some u ↔ t = a ++ u
  | [], t, u => ⟨fun h => (by cases h; rfl), fun h => by rw [h]; rfl⟩
  | c :: a, [], u => ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | c :: a, d :: t, u => by
    unfold cutOff
    by_cases h : c = d
    · subst h; rw [if_pos rfl, cutOff_iff]; exact ⟨fun h => (by rw [h]; rfl), fun h => (List.cons.inj h).2⟩
    · rw [if_neg h]; exact ⟨fun e => (by cases e), fun e => absurd (List.cons.inj e).1.symm h⟩
theorem named_iff {a c b t x} (hc : wordC c = false) : Named a (c :: b) t x ↔ named? a (c :: b) t = some x := by
  unfold Named named?
  constructor
  · rintro ⟨rfl, h⟩
    rw [cutOff_iff.2 rfl]; dsimp only
    have w : ∀ d ∈ x.1, wordC d = true := fun d m => wordC_iff.2 (h.1 d m)
    have s := run_split wordC (a := x.1) (b := c :: b ++ x.2) w (fun e h => by cases h; exact hc)
    rw [s.1, s.2, cutOff_iff.2 rfl]; dsimp only; rw [if_pos (isName_iff.1 h)]
  · intro h
    split at h
    · cases h
    · rename_i u e
      dsimp only at h
      split at h
      · cases h
      · rename_i r e2
        split at h
        · rename_i n; cases h
          refine ⟨?_, isName_iff.2 n⟩
          rw [cutOff_iff.1 e, ← cutOff_iff.1 e2, List.takeWhile_append_dropWhile]
        · cases h
/-- `#define (name) (.*)\n`: the name and the rest of its line -/
def defined? (t : T) : Option (T × T) := (named? (cs "#define ") [32] t).bind fun x => if 10 ∈ x.2 then some (x.1, x.2.takeWhile (· != 10)) else none
def Defined (t : T) (x : T × T) : Prop := ∃ r, t = cs "#define " ++ (x.1 ++ (32 :: (x.2 ++ 10 :: r))) ∧ IsName x.1 ∧ 10 ∉ x.2
theorem defined_iff {t x} : Defined t x ↔ defined? t = some x := by
  unfold Defined defined?
  constructor
  · rintro ⟨r, e, h, n⟩
    rw [(named_iff (by decide)).1 (show Named (cs "#define ") [32] t (x.1, x.2 ++ 10 :: r) from ⟨e, h⟩)]
    dsimp only [Option.bind_some]
    rw [if_pos (List.mem_append_right _ (List.mem_cons_self ..)), ← (before_iff (c := 10)).1 ⟨10 :: r, rfl, n, .inr ⟨r, rfl⟩⟩]
  · intro h
    obtain ⟨y, e, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i m; cases h
      obtain ⟨e, hn⟩ := (named_iff (by decide)).2 e
      obtain ⟨r, e2, n, q⟩ := (before_iff (c := 10) (t := y.2)).2 rfl
      rcases q with rfl | ⟨u, rfl⟩
      · rw [List.append_nil] at e2; rw [e2] at m; exact absurd m n
      · exact ⟨u, by rw [e]; dsimp only; rw [← e2]; rfl, hn, n⟩
    · cases h
/-- `/[*] #undef (name) [*]/\n` -/
def undefined? (t : T) : Option T := (named? (cs "/* #undef ") (cs " */\n") t).map Prod.fst
def Undefined (t n : T) : Prop := ∃ r, t = cs "/* #undef " ++ (n ++ (cs " */\n" ++ r)) ∧ IsName n
theorem undefined_iff {t n} : Undefined t n ↔ undefined? t = some n := by
  unfold Undefined undefined?; rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨r, e, h⟩; exact ⟨(n, r), (named_iff (b := cs "*/\n") (c := 32) (by decide)).1 ⟨e, h⟩, rfl⟩
  · rintro ⟨x, e, rfl⟩; obtain ⟨e, h⟩ := (named_iff (b := cs "*/\n") (c := 32) (by decide)).2 e; exact ⟨_, e, h⟩
/-- A value between two \" is what is between them; the value has no newline. -/
def unquoted (t : T) : T := match t with | 34 :: r => (match r.getLast? with | some 34 => r.dropLast | _ => t) | _ => t
def Unquoted (t u : T) : Prop := t = 34 :: (u ++ [34]) ∨ ((∀ v, t ≠ 34 :: (v ++ [34])) ∧ u = t)
theorem unquoted_iff {t u} : Unquoted t u ↔ u = unquoted t := by
  have h1 : ∀ v : T, unquoted (34 :: (v ++ [34])) = v := fun v => by show (match (v ++ [34]).getLast? with | some 34 => (v ++ [34]).dropLast | _ => 34 :: (v ++ [34])) = v; rw [List.getLast?_concat]; exact List.dropLast_concat
  have h2 : ∀ t : T, (∀ v, t ≠ 34 :: (v ++ [34])) → unquoted t = t := fun t n => by
    unfold unquoted; split
    · rename_i r
      split
      · rename_i e
        rcases List.eq_nil_or_concat r with rfl | ⟨a, c, rfl⟩
        · cases e
        · rw [List.concat_eq_append] at *; rw [List.getLast?_concat] at e; cases e; exact absurd rfl (n a)
      · rfl
    · rfl
  constructor
  · rintro (rfl | ⟨n, rfl⟩)
    · exact (h1 u).symm
    · exact (h2 _ n).symm
  · rintro rfl
    by_cases h : ∃ v, t = 34 :: (v ++ [34])
    · obtain ⟨v, rfl⟩ := h; rw [h1]; exact .inl rfl
    · exact .inr ⟨fun v e => h ⟨v, e⟩, h2 _ fun v e => h ⟨v, e⟩⟩
/-- The two names that stay texts; else int(v), or the text when that is a ValueError. -/
def valueOf (n v : T) : M V := tryX (if n = cs "IPHONEOS_DEPLOYMENT_TARGET" ∨ n = cs "MACOSX_DEPLOYMENT_TARGET" then raise (builtinX "ValueError" []) else intE (.str v)) ["ValueError"] fun _ => return .str v
def ValueOf (n v : T) (w : World) (s : S) (y : R V) : Prop := Tried (fun z => (n = cs "IPHONEOS_DEPLOYMENT_TARGET" ∨ n = cs "MACOSX_DEPLOYMENT_TARGET" → z = (.error (builtinX "ValueError" []), s)) ∧ (¬(n = cs "IPHONEOS_DEPLOYMENT_TARGET" ∨ n = cs "MACOSX_DEPLOYMENT_TARGET") → IntE (.str v) w s z)) ["ValueError"] y (fun _ s => y = (.ok (.str v), s)) fun r s => y = (.ok r, s)
theorem valueOf_iff {n v w s y} : ValueOf n v w s y ↔ y = valueOf n v w s := by unfold ValueOf valueOf; sc
/-- What a pattern of texts says to a value that is no text -/
def noLine (l : V) (s : S) : X := if (rawOf l).isSome = true then typeX (cs "cannot use a string pattern on a bytes-like object") else noString l s
/-- One line that is not empty; an instance of a subclass of str is taken by its text. -/
def lineIn (vars l : V) : M V := fun w s => onSome (textOf (keyText s l)) (fun t => onSome (defined? t) (fun x => do let v ← valueOf x.1 (unquoted x.2); setAt vars (.str x.1) v) (onSome (undefined? t) (fun n => setAt vars (.str n) (.int 0)) (return .none))) (fun _ s => (.error (noLine l s), s)) w s
def LineIn (vars l : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf (keyText s l)) (fun t => (∀ n v, Defined t (n, v) → ∀ u, Unquoted v u → Got (ValueOf n u w s) y fun v s => SetAt vars (.str n) v w s y) ∧ ((∀ x, ¬Defined t x) → (∀ n, Undefined t n → SetAt vars (.str n) (.int 0) w s y) ∧ ((∀ n, ¬Undefined t n) → y = (.ok .none, s)))) (y = (.error (noLine l s), s))
theorem lineIn_iff {d l w s y} : LineIn d l w s y ↔ y = lineIn d l w s := onSome_iff (fun t => by
  have h := found_iff (y := y) (o := defined? t) (P := Defined t) (K := fun x => ∀ u, Unquoted x.2 u → Got (ValueOf x.1 u w s) y fun v s => SetAt d (.str x.1) v w s y) (k := fun x => do let v ← valueOf x.1 (unquoted x.2); setAt d (.str x.1) v)
    (Q := (∀ n, Undefined t n → SetAt d (.str n) (.int 0) w s y) ∧ ((∀ n, ¬Undefined t n) → y = (.ok .none, s))) (q := onSome (undefined? t) (fun n => setAt d (.str n) (.int 0)) (return .none)) (w := w) (s := s) (fun _ => defined_iff) (fun x => by simp only [unquoted_iff, forall_eq, bind_run]; exact got_iff (fun _ => valueOf_iff) fun _ _ => setAt_iff)
    (found_iff (fun _ => undefined_iff) (fun _ => setAt_iff) Iff.rfl)
  exact Iff.trans (and_congr ⟨fun q (x : T × T) => q x.1 x.2, fun q n v => q (n, v)⟩ Iff.rfl) h) Iff.rfl
def readAll (fp vars : V) : Nat → M V
  | 0 => raise fuelX
  | n + 1 => do let l ← method "readline" fp []; ifV l (do let _ ← lineIn vars l; readAll fp vars n) (return vars)
def ReadAll (fp vars : V) (w : World) (y : R V) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Got (Method "readline" fp [] [] w s) y fun l s => IfV l w s y (fun s => Got (LineIn vars l w s) y fun _ s => ReadAll fp vars w y n s) fun s => y = (.ok vars, s)
theorem readAll_iff {f d w y} : ∀ n s, ReadAll f d w y n s ↔ y = readAll f d n w s
  | 0, _ => Iff.rfl
  | n + 1, s => by
    unfold ReadAll readAll; rw [bind_run]
    exact got_iff (fun _ => method_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => lineIn_iff) fun _ _ => readAll_iff n _) fun _ => Iff.rfl
theorem readAll_le {f d} : ∀ n, Le (readAll f d n) (readAll f d (n + 1))
  | 0 => le_none _
  | n + 1 => le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => readAll_le n) (le_refl _)
def readTo (n : Nat) (fp vars : V) : M V := readAll fp vars n
def ReadTo (n : Nat) (fp vars : V) (w : World) (s : S) (y : R V) : Prop := ReadAll fp vars w y n s
theorem readTo_iff {n f d w s y} : ReadTo n f d w s y ↔ y = readTo n f d w s := readAll_iff _ _
/-- Line by line up to an empty answer: `#define NAME VALUE` sets NAME to int(VALUE), or to the text, without the quotes around it, when it is no number or for the two names of deployment targets; `/* #undef NAME */` sets NAME to 0; other lines do nothing. The answer is vars itself, or a new dict; n is the number of turns. -/
def parseH (n : Nat) (fp : V) (vars0 : O) : M V := do
  let vars := dflt vars0 .none
  let d ← (if vars = .none then newDict [] else return vars)
  readTo n fp d
def ParseHAt (n : Nat) (fp : V) (vars0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ vars, Arg vars0 .none vars → Got (fun z => (vars = .none → NewDict [] w s z) ∧ (¬(vars = .none) → z = (.ok vars, s))) y fun d s =>
  ReadTo n fp d w s y
theorem parseH_iff {n : Nat} {fp : V} {vars0 : O} {w s y} : ParseHAt n fp vars0 w s y ↔ y = parseH n fp vars0 w s := by
  unfold ParseHAt parseH; simp only [arg_all]
  sc
theorem parseH_settled (f : V) (d : O) : Settled fun n => parseH n f d := settled fun n => le_bind (le_refl _) fun _ => readAll_le n

/-! ### get_config_h_filename (:466-475), get_scheme_names (:478-480), get_path_names (:483-485), get_paths (:488-497), get_path (:500-505) -/
def glob' (n : String) : M V := glob n
def Glob' (n : String) (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs n)) (fun v => y = (.ok v, s)) (y = (.error badShape, s))
theorem glob'_iff {n w s y} : Glob' n w s y ↔ y = glob' n w s := by
  unfold Glob' glob' glob; cases s.attrs (cs n) with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- pyconfig.h in the source tree, on Windows in its directory PC, or in the platinclude of the installation -/
def configHName : M V := do
  let b ← glob "_PYTHON_BUILD"
  let d ← ifV b (do let n ← glob "os.name"; if n = st "nt" then (do let p ← glob "_PROJECT_BASE"; call "os.path.join" [p, st "PC"]) else glob' "_PROJECT_BASE") (call "get_path" [st "platinclude"])
  call "os.path.join" [d, st "pyconfig.h"]
def ConfigHNameAt  (w : World) (s : S) (y : R V) : Prop := Glob s "_PYTHON_BUILD" y fun b =>
  Got (fun z => IfV b w s z (fun s => Glob s "os.name" z fun n =>
  (n = st "nt" → Glob s "_PROJECT_BASE" z fun p =>
  z = w.ask "os.path.join" [p, st "PC"] s) ∧ (¬(n = st "nt") → Glob' "_PROJECT_BASE" w s z)) fun s => z = w.ask "get_path" [st "platinclude"] s) y fun d s =>
  y = w.ask "os.path.join" [d, st "pyconfig.h"] s
theorem configHName_iff  {w s y} : ConfigHNameAt  w s y ↔ y = configHName  w s := by
  unfold ConfigHNameAt configHName
  sc
/-- `tuple(sorted(d))` for a dict whose keys are texts -/
def schemeNames : M V := do let d ← glob "_INSTALL_SCHEMES"; onPairs d (fun l => onSome (l.mapM fun p => textOf p.1) (fun t => return Dt.tupleV ((Op.sortT t).map .str)) (raise badShape)) (raise badShape)
def SchemeNamesAt (_ : World) (s : S) (y : R V) : Prop := Glob s "_INSTALL_SCHEMES" y fun d => OnPairs d s (fun l => OnSome (l.mapM fun p => textOf p.1) (fun t => ∀ r : List T, r.Perm t → r.Pairwise (· ≤ ·) → y = (.ok (Dt.tupleV (r.map .str)), s)) (y = (.error badShape, s))) (y = (.error badShape, s))
theorem schemeNames_iff {w s y} : SchemeNamesAt w s y ↔ y = schemeNames w s := by
  unfold schemeNames; rw [bind_run]
  exact glob_iff fun _ => onPairs_iff (fun _ => onSome_iff (fun t => Iff.trans ⟨fun q => q _ (ordered_iff.2 rfl).1 (ordered_iff.2 rfl).2, fun q r a b => by rw [ordered_iff.1 ⟨a, b⟩]; exact q⟩ Iff.rfl) Iff.rfl) Iff.rfl
/-- The tuple of the module itself -/
def pathNames : M V := glob' "_SCHEME_KEYS"
def PathNamesAt (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs "_SCHEME_KEYS")) (fun v => y = (.ok v, s)) (y = (.error badShape, s))
theorem pathNames_iff {w s y} : PathNamesAt w s y ↔ y = pathNames w s := glob'_iff
/-- A left out scheme is what get_default_scheme() gave when the module was loaded, which the state has. -/
def schemeArg (x : O) : M V := match x with | some v => return v | none => glob' "the default scheme"
def SchemeArg (x : O) (w : World) (s : S) (y : R V) : Prop := OnSome x (fun v => y = (.ok v, s)) (Glob' "the default scheme" w s y)
theorem schemeArg_iff {x w s y} : SchemeArg x w s y ↔ y = schemeArg x w s := by
  cases x with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ glob'_iff
/-- _expand_vars(scheme, vars), or with a false expand the dict of the module itself -/
def getPaths (scheme0 vars0 expand0 : O) : M V := do
  let vars := dflt vars0 .none
  let expand := dflt expand0 (.bool true)
  let c ← schemeArg scheme0
  ifV expand (call "_expand_vars" [c, vars]) (do let i ← glob "_INSTALL_SCHEMES"; itemAt i c)
def GetPathsAt (scheme0 vars0 expand0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ vars, Arg vars0 .none vars → ∀ expand, Arg expand0 (.bool true) expand → Got (SchemeArg scheme0 w s) y fun c s =>
  IfV expand w s y (fun s => y = w.ask "_expand_vars" [c, vars] s) fun s => Glob s "_INSTALL_SCHEMES" y fun i =>
  ItemAt i c w s y
theorem getPaths_iff {scheme0 vars0 expand0 : O} {w s y} : GetPathsAt scheme0 vars0 expand0 w s y ↔ y = getPaths scheme0 vars0 expand0 w s := by
  unfold GetPathsAt getPaths; simp only [arg_all]
  sc
/-- What get_paths(scheme, vars, expand) has for the name -/
def getPath (name : V) (scheme0 vars0 expand0 : O) : M V := do
  let vars := dflt vars0 .none
  let expand := dflt expand0 (.bool true)
  let c ← schemeArg scheme0
  let d ← call "get_paths" [c, vars, expand]
  itemAt d name
def GetPathAt (name : V) (scheme0 vars0 expand0 : O) (w : World) (s : S) (y : R V) : Prop := ∀ vars, Arg vars0 .none vars → ∀ expand, Arg expand0 (.bool true) expand → Got (SchemeArg scheme0 w s) y fun c s =>
  On (w.ask "get_paths" [c, vars, expand] s) y fun d s =>
  ItemAt d name w s y
theorem getPath_iff {name : V} {scheme0 vars0 expand0 : O} {w s y} : GetPathAt name scheme0 vars0 expand0 w s y ↔ y = getPath name scheme0 vars0 expand0 w s := by
  unfold GetPathAt getPath; simp only [arg_all]
  sc
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc
