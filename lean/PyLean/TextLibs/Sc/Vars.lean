import PyLean.TextLibs.Sc.Paths

/-! Lib/sysconfig/__init__.py:508-797: the variables, the name of the platform, the version, and expand_makefile_vars -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Wb
/-! ### _init_config_vars (:508-590) -/
/-- `_CONFIG_VARS[k] = v` -/
def cfgSet (k : String) (v : V) : M V := do
  let d ← glob "_CONFIG_VARS"
  setAt d (st k) v
def CfgSet  (k : String) (v : V) (w : World) (s : S) (y : R V) : Prop := Glob s "_CONFIG_VARS" y fun d =>
  SetAt d (st k) v w s y
theorem cfgSet_iff {k : String} {v : V} {w s y} : CfgSet  k v w s y ↔ y = cfgSet k v w s := by
  unfold CfgSet  cfgSet
  sc
/-- `_CONFIG_VARS[k]` -/
def cfgItem (k : String) : M V := do
  let d ← glob "_CONFIG_VARS"
  itemAt d (st k)
def CfgItem  (k : String) (w : World) (s : S) (y : R V) : Prop := Glob s "_CONFIG_VARS" y fun d =>
  ItemAt d (st k) w s y
theorem cfgItem_iff {k : String} {w s y} : CfgItem  k w s y ↔ y = cfgItem k w s := by
  unfold CfgItem  cfgItem
  sc
/-- The four prefixes and the flags -/
structure Pre where
  prefix_ : V
  exec : V
  base : V
  baseExec : V
  flags : V
/-- A new empty dict is _CONFIG_VARS; the prefixes of sys, or in a cross build those of the Makefile (:510-535) -/
def prefixes : M (Pre) := do
  let d ← newDict []
  let _ ← keep [("_CONFIG_VARS", d)]
  let p ← sysA "prefix"
  let p ← call "os.path.normpath" [p]
  let e ← sysA "exec_prefix"
  let e ← call "os.path.normpath" [e]
  let b ← glob "_BASE_PREFIX"
  let c ← glob "_BASE_EXEC_PREFIX"
  let a ← attrOr "sys.abiflags" (st "")
  let n ← glob "os.name"
  if n = st "posix" then (do let d ← glob "_CONFIG_VARS"; let _ ← call "_init_posix" [d]; let h ← envHas "_PYTHON_PROJECT_BASE"; if h = .bool true then (do let p ← cfgItem "host_prefix"; let e ← cfgItem "host_exec_prefix"; let b ← cfgItem "host_prefix"; let c ← cfgItem "host_exec_prefix"; let a ← cfgItem "ABIFLAGS"; return (⟨p, e, b, c, a⟩ : Pre)) else return (⟨p, e, b, c, a⟩ : Pre)) else return (⟨p, e, b, c, a⟩ : Pre)
def Prefixes   (w : World) (s : S) (y : R (Pre)) : Prop := Got (NewDict [] w s) y fun d s =>
  Got (fun z : R V => z = (.ok .none, told [("_CONFIG_VARS", d)] s)) y fun _ s =>
  SysA s "prefix" y fun p =>
  On (w.ask "os.path.normpath" [p] s) y fun p s =>
  SysA s "exec_prefix" y fun e =>
  On (w.ask "os.path.normpath" [e] s) y fun e s =>
  Glob s "_BASE_PREFIX" y fun b =>
  Glob s "_BASE_EXEC_PREFIX" y fun c =>
  Got (AttrOr "sys.abiflags" (st "") w s) y fun a s =>
  Glob s "os.name" y fun n =>
  (n = st "posix" → Glob s "_CONFIG_VARS" y fun d =>
  On (w.ask "_init_posix" [d] s) y fun _ s =>
  Got (EnvHas "_PYTHON_PROJECT_BASE" s) y fun h s =>
  (h = .bool true → Got (CfgItem "host_prefix" w s) y fun p s =>
  Got (CfgItem "host_exec_prefix" w s) y fun e s =>
  Got (CfgItem "host_prefix" w s) y fun b s =>
  Got (CfgItem "host_exec_prefix" w s) y fun c s =>
  Got (CfgItem "ABIFLAGS" w s) y fun a s =>
  y = (.ok (⟨p, e, b, c, a⟩ : Pre), s)) ∧ (¬(h = .bool true) → y = (.ok (⟨p, e, b, c, a⟩ : Pre), s))) ∧ (¬(n = st "posix") → y = (.ok (⟨p, e, b, c, a⟩ : Pre), s))
theorem prefixes_iff  {w s y} : Prefixes   w s y ↔ y = prefixes  w s := by
  unfold Prefixes  prefixes
  sc
/-- The names that come from the module and from sys (:540-553) -/
def named14 (p : Pre) : M V := do
  let _ ← cfgSet "prefix" p.prefix_
  let _ ← cfgSet "exec_prefix" p.exec
  let v ← glob "_PY_VERSION"
  let _ ← cfgSet "py_version" v
  let v ← glob "_PY_VERSION_SHORT"
  let _ ← cfgSet "py_version_short" v
  let v ← glob "_PY_VERSION_SHORT_NO_DOT"
  let _ ← cfgSet "py_version_nodot" v
  let _ ← cfgSet "installed_base" p.base
  let _ ← cfgSet "base" p.prefix_
  let _ ← cfgSet "installed_platbase" p.baseExec
  let _ ← cfgSet "platbase" p.exec
  let v ← glob "_PROJECT_BASE"
  let _ ← cfgSet "projectbase" v
  let v ← sysA "platlibdir"
  let _ ← cfgSet "platlibdir" v
  let v ← call "_get_implementation" []
  let _ ← cfgSet "implementation" v
  let v ← call "_get_implementation" []
  let v ← lowerM v
  let _ ← cfgSet "implementation_lower" v
  cfgSet "abiflags" p.flags
def Named14  (p : Pre) (w : World) (s : S) (y : R V) : Prop := Got (CfgSet "prefix" p.prefix_ w s) y fun _ s =>
  Got (CfgSet "exec_prefix" p.exec w s) y fun _ s =>
  Glob s "_PY_VERSION" y fun v =>
  Got (CfgSet "py_version" v w s) y fun _ s =>
  Glob s "_PY_VERSION_SHORT" y fun v =>
  Got (CfgSet "py_version_short" v w s) y fun _ s =>
  Glob s "_PY_VERSION_SHORT_NO_DOT" y fun v =>
  Got (CfgSet "py_version_nodot" v w s) y fun _ s =>
  Got (CfgSet "installed_base" p.base w s) y fun _ s =>
  Got (CfgSet "base" p.prefix_ w s) y fun _ s =>
  Got (CfgSet "installed_platbase" p.baseExec w s) y fun _ s =>
  Got (CfgSet "platbase" p.exec w s) y fun _ s =>
  Glob s "_PROJECT_BASE" y fun v =>
  Got (CfgSet "projectbase" v w s) y fun _ s =>
  SysA s "platlibdir" y fun v =>
  Got (CfgSet "platlibdir" v w s) y fun _ s =>
  On (w.ask "_get_implementation" [] s) y fun v s =>
  Got (CfgSet "implementation" v w s) y fun _ s =>
  On (w.ask "_get_implementation" [] s) y fun v s =>
  Got (LowerAt v w s) y fun v s =>
  Got (CfgSet "implementation_lower" v w s) y fun _ s =>
  CfgSet "abiflags" p.flags w s y
theorem named14_iff {p : Pre} {w s y} : Named14  p w s y ↔ y = named14 p w s := by
  unfold Named14  named14
  sc
/-- sys.winver without its dots, or '' (:554-557) -/
def winver : M V := do
  tryX (do let v ← sysA "winver"; let v ← replaceAny v (st ".") (st ""); cfgSet "py_version_nodot_plat" v) ["AttributeError"] (fun _ => cfgSet "py_version_nodot_plat" (st ""))
def Winver   (w : World) (s : S) (y : R V) : Prop := Tried (fun x : R V => SysA s "winver" x fun v =>
  Got (ReplaceAny v (st ".") (st "") w s) x fun v s =>
  CfgSet "py_version_nodot_plat" v w s x) ["AttributeError"] y (fun _ s => CfgSet "py_version_nodot_plat" (st "") w s y) fun v s => y = (.ok v, s)
theorem winver_iff  {w s y} : Winver   w s y ↔ y = winver  w s := by
  unfold Winver  winver
  sc
/-- What Windows adds, the directory of the user, and the mark of a free-threaded build (:559-570) -/
def systemVars : M V := do
  let n ← glob "os.name"
  let _ ← (if n = st "nt" then (do let d ← glob "_CONFIG_VARS"; let _ ← call "_init_non_posix" [d]; let v ← sysA "_vpath"; cfgSet "VPATH" v) else return V.none)
  let h ← glob "_HAS_USER_BASE"
  let _ ← ifV h (do let v ← call "_getuserbase" []; cfgSet "userbase" v) (return V.none)
  let d ← glob "_CONFIG_VARS"
  let g ← getOf d (st "Py_GIL_DISABLED") []
  let v ← ifV g (return st "t") (return st "")
  cfgSet "abi_thread" v
def SystemVars   (w : World) (s : S) (y : R V) : Prop := Glob s "os.name" y fun n =>
  Got (fun z => (n = st "nt" → Glob s "_CONFIG_VARS" z fun d =>
  On (w.ask "_init_non_posix" [d] s) z fun _ s =>
  SysA s "_vpath" z fun v =>
  CfgSet "VPATH" v w s z) ∧ (¬(n = st "nt") → z = (.ok V.none, s))) y fun _ s =>
  Glob s "_HAS_USER_BASE" y fun h =>
  Got (fun z => IfV h w s z (fun s => On (w.ask "_getuserbase" [] s) z fun v s =>
  CfgSet "userbase" v w s z) fun s => z = (.ok V.none, s)) y fun _ s =>
  Glob s "_CONFIG_VARS" y fun d =>
  Got (GetOf d (st "Py_GIL_DISABLED") [] w s) y fun g s =>
  Got (fun z => IfV g w s z (fun s => z = (.ok (st "t"), s)) fun s => z = (.ok (st ""), s)) y fun v s =>
  CfgSet "abi_thread" v w s y
theorem systemVars_iff  {w s y} : SystemVars   w s y ↔ y = systemVars  w s := by
  unfold SystemVars  systemVars
  sc
/-- srcdir (:572-588) -/
def sourceDir : M V := do
  let d ← glob "_CONFIG_VARS"
  let b ← glob "_PROJECT_BASE"
  let r ← getOf d (st "srcdir") [b]
  let n ← glob "os.name"
  let r ← (if n = st "posix" then (do let b ← glob "_PYTHON_BUILD"; ifV b (do let m ← call "get_makefile_filename" []; let b ← call "os.path.dirname" [m]; call "os.path.join" [b, r]) (do let m ← call "get_makefile_filename" []; call "os.path.dirname" [m])) else return r)
  let r ← call "_safe_realpath" [r]
  cfgSet "srcdir" r
def SourceDir   (w : World) (s : S) (y : R V) : Prop := Glob s "_CONFIG_VARS" y fun d =>
  Glob s "_PROJECT_BASE" y fun b =>
  Got (GetOf d (st "srcdir") [b] w s) y fun r s =>
  Glob s "os.name" y fun n =>
  Got (fun z => (n = st "posix" → Glob s "_PYTHON_BUILD" z fun b =>
  IfV b w s z (fun s => On (w.ask "get_makefile_filename" [] s) z fun m s =>
  On (w.ask "os.path.dirname" [m] s) z fun b s =>
  z = w.ask "os.path.join" [b, r] s) fun s => On (w.ask "get_makefile_filename" [] s) z fun m s =>
  z = w.ask "os.path.dirname" [m] s) ∧ (¬(n = st "posix") → z = (.ok r, s))) y fun r s =>
  On (w.ask "_safe_realpath" [r] s) y fun r s =>
  CfgSet "srcdir" r w s y
theorem sourceDir_iff  {w s y} : SourceDir   w s y ↔ y = sourceDir  w s := by
  unfold SourceDir  sourceDir
  sc
/-- All steps in order; only after the last one the variables count as there, so that an error leaves a dict that is not full. -/
def initVars : M V := do
  let p ← prefixes
  let _ ← named14 p
  let _ ← winver
  let _ ← systemVars
  let _ ← sourceDir
  let p ← sysA "platform"
  let _ ← (if p = st "darwin" then (do let _ ← call "import" [st "_osx_support"]; let d ← glob "_CONFIG_VARS"; call "_osx_support.customize_config_vars" [d]) else return V.none)
  keep [("_CONFIG_VARS_INITIALIZED", .bool true)]
def InitVarsAt  (w : World) (s : S) (y : R V) : Prop := Got (Prefixes w s) y fun p s =>
  Got (Named14 p w s) y fun _ s =>
  Got (Winver w s) y fun _ s =>
  Got (SystemVars w s) y fun _ s =>
  Got (SourceDir w s) y fun _ s =>
  SysA s "platform" y fun p =>
  Got (fun z => (p = st "darwin" → On (w.ask "import" [st "_osx_support"] s) z fun _ s =>
  Glob s "_CONFIG_VARS" z fun d =>
  z = w.ask "_osx_support.customize_config_vars" [d] s) ∧ (¬(p = st "darwin") → z = (.ok V.none, s))) y fun _ s =>
  y = (.ok .none, told [("_CONFIG_VARS_INITIALIZED", .bool true)] s)
theorem initVars_iff  {w s y} : InitVarsAt  w s y ↔ y = initVars  w s := by
  unfold InitVarsAt initVars
  sc
/-! ### get_config_vars (:593-630), get_config_var (:633-639) -/
/-- `[_CONFIG_VARS.get(name) for name in args]`, step by step -/
def valsOf : List V → List V → M V | [], a => return V.list a | n :: l, a => do let d ← glob "_CONFIG_VARS"; let v ← getOf d n []; valsOf l (a ++ [v])
def ValsOf (w : World) (y : R V) : List V → List V → S → Prop | [], a, s => y = (.ok (V.list a), s) | n :: l, a, s => Glob s "_CONFIG_VARS" y fun d => Got (GetOf d n [] w s) y fun v s => ValsOf w y l (a ++ [v]) s
theorem valsOf_iff {w y} : ∀ l a s, ValsOf w y l a s ↔ y = valsOf l a w s
  | [], _, _ => Iff.rfl
  | _ :: l, _, _ => by unfold ValsOf valsOf; simp only [bind_run]; exact glob_iff fun _ => got_iff (fun _ => getOf_iff) fun _ _ => valsOf_iff l _ _
def valsFor (l : List V) : M V := valsOf l []
def ValsFor (l : List V) (w : World) (s : S) (y : R V) : Prop := ValsOf w y l [] s
theorem valsFor_iff {l w s y} : ValsFor l w s y ↔ y = valsFor l w s := valsOf_iff _ _ _
/-- The variables are made once, or anew when sys.prefix or sys.exec_prefix has changed, under the lock. Without arguments the answer is the dict of the module itself, else a new list with the value of each name, or None. -/
def configVars (args : List V) : M V := do
  let b ← glob "_CONFIG_VARS_INITIALIZED"
  let _ ← ifV b (do let p ← sysA "prefix"; let p ← call "os.path.normpath" [p]; let e ← sysA "exec_prefix"; let e ← call "os.path.normpath" [e]; let a ← cfgItem "prefix"; let n ← neV a p; let n ← ifV n (return (V.bool true)) (do let a ← cfgItem "exec_prefix"; let n ← neV a e; ifV n (return (V.bool true)) (return (V.bool false))); ifV n (do let k ← glob "_CONFIG_VARS_LOCK"; withM (return .none) k (fun _ => (do let _ ← keep [("_CONFIG_VARS_INITIALIZED", .bool false)]; call "_init_config_vars" []))) (return V.none)) (do let k ← glob "_CONFIG_VARS_LOCK"; withM (return .none) k (fun _ => (do let d ← glob "_CONFIG_VARS"; if d = .none then call "_init_config_vars" [] else return V.none)))
  if args = [] then glob' "_CONFIG_VARS" else valsFor args
def ConfigVarsAt (args : List V) (w : World) (s : S) (y : R V) : Prop := Glob s "_CONFIG_VARS_INITIALIZED" y fun b =>
  Got (fun z => IfV b w s z (fun s => SysA s "prefix" z fun p =>
  On (w.ask "os.path.normpath" [p] s) z fun p s =>
  SysA s "exec_prefix" z fun e =>
  On (w.ask "os.path.normpath" [e] s) z fun e s =>
  Got (CfgItem "prefix" w s) z fun a s =>
  Got (NeV a p w s) z fun n s =>
  Got (fun z' => IfV n w s z' (fun s => z' = (.ok (V.bool true), s)) fun s => Got (CfgItem "exec_prefix" w s) z' fun a s =>
  Got (NeV a e w s) z' fun n s =>
  IfV n w s z' (fun s => z' = (.ok (V.bool true), s)) fun s => z' = (.ok (V.bool false), s)) z fun n s =>
  IfV n w s z (fun s => Glob s "_CONFIG_VARS_LOCK" z fun k =>
  WithM (fun s x' => x' = (.ok .none, s)) k (fun _ s x' => Got (fun z'' : R V => z'' = (.ok .none, told [("_CONFIG_VARS_INITIALIZED", .bool false)] s)) x' fun _ s =>
  x' = w.ask "_init_config_vars" [] s) w s z) fun s => z = (.ok V.none, s)) fun s => Glob s "_CONFIG_VARS_LOCK" z fun k =>
  WithM (fun s x' => x' = (.ok .none, s)) k (fun _ s x' => Glob s "_CONFIG_VARS" x' fun d =>
  (d = .none → x' = w.ask "_init_config_vars" [] s) ∧ (¬(d = .none) → x' = (.ok V.none, s))) w s z) y fun _ s =>
  (args = [] → Glob' "_CONFIG_VARS" w s y) ∧ (¬(args = []) → ValsFor args w s y)
theorem configVars_iff {args : List V} {w s y} : ConfigVarsAt args w s y ↔ y = configVars args w s := by
  unfold ConfigVarsAt configVars
  sc
/-- get_config_vars().get(name) -/
def configVar (name : V) : M V := do
  let d ← call "get_config_vars" []
  getOf d name []
def ConfigVarAt (name : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "get_config_vars" [] s) y fun d s =>
  GetOf d name [] w s y
theorem configVar_iff {name : V} {w s y} : ConfigVarAt name w s y ↔ y = configVar name w s := by
  unfold ConfigVarAt configVar
  sc
/-! ### get_platform (:642-751) -/
/-- osname, release and machine -/
structure Plat where
  os : V
  rel : V
  mach : V
/-- `v.partition('-')`: what is before the first dash, and behind it -/
def dash (v : V) : M (V × V) := onSome (textOf v) (fun t => return (.str (t.takeWhile (· != 45)), .str ((t.dropWhile (· != 45)).drop 1))) (raise badShape)
def Dash (v : V) (_ : World) (s : S) (y : R (V × V)) : Prop := OnSome (textOf v) (fun t => ∀ a b, (t = a ++ 45 :: b ∧ 45 ∉ a) ∨ (45 ∉ t ∧ a = t ∧ b = []) → y = (.ok (.str a, .str b), s)) (y = (.error badShape, s))
theorem dash_unique {t a b : T} : (t = a ++ 45 :: b ∧ 45 ∉ a) ∨ (45 ∉ t ∧ a = t ∧ b = []) ↔ a = t.takeWhile (· != 45) ∧ b = (t.dropWhile (· != 45)).drop 1 := by
  obtain ⟨r, e, n, q⟩ := (before_iff (c := 45) (t := t)).2 rfl
  have d : t.dropWhile (· != 45) = r := by
    have := List.takeWhile_append_dropWhile (p := (· != 45)) (l := t)
    exact List.append_cancel_left (this.trans e)
  rw [d]
  constructor
  · rintro (⟨h, m⟩ | ⟨m, rfl, rfl⟩)
    · have h1 := before_iff.1 ⟨45 :: b, h, m, .inr ⟨b, rfl⟩⟩
      refine ⟨h1, ?_⟩
      have : r = 45 :: b := List.append_cancel_left (e.symm.trans (h.trans (by rw [← h1])))
      rw [this]; rfl
    · have h1 := before_iff.1 ⟨[], (List.append_nil a).symm, m, .inl rfl⟩
      refine ⟨h1, ?_⟩
      have : r = [] := List.append_cancel_left (e.symm.trans ((List.append_nil a).symm.trans (by rw [← h1])))
      rw [this]; rfl
  · rintro ⟨rfl, rfl⟩
    rcases q with rfl | ⟨u, rfl⟩
    · refine .inr ⟨?_, ?_, rfl⟩
      · rw [e, List.append_nil]; exact n
      · conv => rhs; rw [e, List.append_nil]
    · exact .inl ⟨e, n⟩
theorem dash_iff {v w s y} : Dash v w s y ↔ y = dash v w s := onSome_iff (fun t => by
  simp only [dash_unique]
  exact ⟨fun q => q _ _ ⟨rfl, rfl⟩, fun q a b e => by rw [e.1, e.2]; exact q⟩) Iff.rfl
def machines : List (V × V) := [(st "aarch64", st "arm64_v8a"), (st "arm", st "armeabi_v7a"), (st "armv7l", st "armeabi_v7a"), (st "armv8l", st "armeabi_v7a"), (st "i686", st "x86"), (st "x86_64", st "x86_64")]
def sizes : List (V × V) := [(.int 2147483647, st "32bit"), (.int 9223372036854775807, st "64bit")]
/-- A pattern of texts at a value that is no text -/
def noMatch (v : V) : M V := fun _ s => (.error (noLine v s), s)
def NoMatch (v : V) (_ : World) (s : S) (y : R V) : Prop := y = (.error (noLine v s), s)
theorem noMatch_iff {v w s y} : NoMatch v w s y ↔ y = noMatch v w s := Iff.rfl
/-- `[\\d.]+` at the start of a release: as many digits, of any script, and dots as there are; without one the release stays. -/
def numbers (v : V) : M V := onSome (textOf v) (fun t => return .str (if t.takeWhile (fun c => digitC c || c = 46) = [] then t else t.takeWhile (fun c => digitC c || c = 46))) (noMatch v)
def Numbers (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf v) (fun t => ∀ a r, t = a ++ r → (∀ c ∈ a, 0 ≤ UnicodeObj.toDecimalDigit c ∨ c = 46) → (∀ c, r.head? = some c → ¬(0 ≤ UnicodeObj.toDecimalDigit c ∨ c = 46)) → (a = [] → y = (.ok (.str t), s)) ∧ (¬a = [] → y = (.ok (.str a), s))) (NoMatch v w s y)
theorem numbers_iff {v w s y} : Numbers v w s y ↔ y = numbers v w s := onSome_iff (fun t => by
  have dg : ∀ c, (digitC c || decide (c = 46)) = true ↔ (0 ≤ UnicodeObj.toDecimalDigit c ∨ c = 46) := fun c => by unfold digitC; simp
  obtain ⟨a, r, e, h1, h2⟩ := run_has (fun c => digitC c || decide (c = 46)) t
  have k := run_split (fun c => digitC c || decide (c = 46)) (a := a) (b := r) h1 h2
  subst e
  rw [pure_run, k.1]
  constructor
  · intro q
    have q := q a r rfl (fun c m => (dg c).1 (h1 c m)) (fun c m n => by have := h2 c m; rw [(dg c).2 n] at this; cases this)
    by_cases h : a = []
    · rw [if_pos h]; exact q.1 h
    · rw [if_neg h]; exact q.2 h
  · intro q a' r' e' h1' h2'
    have k' := run_split (fun c => digitC c || decide (c = 46)) (a := a') (b := r') (fun c m => (dg c).2 (h1' c m)) (fun c m => by have := h2' c m; rw [← dg c] at this; simpa using this)
    have : a' = a := by rw [← k'.1, ← e', k.1]
    subst this
    exact ⟨fun h => by rw [if_pos h] at q; exact q, fun h => by rw [if_neg h] at q; exact q⟩) noMatch_iff
def strRange : X := rangeX "string"
/-- The release is compared by its first character with '5' (:717-726). -/
def solaris (p : Plat) : M (Plat) := do
  onSome (textOf p.rel) (fun t => onSome t.head? (fun c => if 53 ≤ c then (do let i ← intE (.str [c]); onSome (numOf i) (fun i => (do let z ← sysA "maxsize"; let b ← itemAt (dictV sizes) z; let b ← fmt b; let m ← addM p.mach (.str (46 :: b)); return (⟨st "solaris", .str (Bd.num (i - 3) ++ 46 :: t.drop 2), m⟩ : Plat))) (raise badShape)) else return p) (raise strRange)) (if p.rel = .none then raise (typeX (cs "'NoneType' object is not subscriptable")) else raise badShape)
def Solaris  (p : Plat) (w : World) (s : S) (y : R (Plat)) : Prop := OnSome (textOf p.rel) (fun t => OnSome t.head? (fun c => (53 ≤ c → Got (IntE (.str [c]) w s) y fun i s =>
  OnSome (numOf i) (fun i => SysA s "maxsize" y fun z =>
  Got (ItemAt (dictV sizes) z w s) y fun b s =>
  Fmt b w s y fun b s =>
  Got (AddAt p.mach (.str (46 :: b)) w s) y fun m s =>
  y = (.ok (⟨st "solaris", .str (Bd.num (i - 3) ++ 46 :: t.drop 2), m⟩ : Plat), s)) (y = (.error badShape, s))) ∧ (¬(53 ≤ c) → y = (.ok p, s))) (y = (.error strRange, s))) ((p.rel = .none → y = (.error (typeX (cs "'NoneType' object is not subscriptable")), s)) ∧ (¬(p.rel = .none) → y = (.error badShape, s)))
theorem solaris_iff {p : Plat} {w s y} : Solaris  p w s y ↔ y = solaris p w s := by
  unfold Solaris  solaris
  sc
/-- The name of the system, the release and the machine: from the environment, without a release, or from os.uname() (:685-697) -/
def host : M (Plat) := do
  let h ← envHas "_PYTHON_HOST_PLATFORM"
  if h = .bool true then (do let v ← envGet "_PYTHON_HOST_PLATFORM" .none; let q ← dash v; return (⟨q.1, .none, q.2⟩ : Plat)) else (do let u ← call "os.uname" []; let u ← fives u; let o ← lowerM u.s; let o ← replaceAny o (st "/") (st ""); let m ← replaceAny u.m (st " ") (st "_"); let m ← replaceAny m (st "/") (st "-"); return (⟨o, u.r, m⟩ : Plat))
def Host   (w : World) (s : S) (y : R (Plat)) : Prop := Got (EnvHas "_PYTHON_HOST_PLATFORM" s) y fun h s =>
  (h = .bool true → Got (EnvGet "_PYTHON_HOST_PLATFORM" .none s) y fun v s =>
  Got (Dash v w s) y fun q s =>
  y = (.ok (⟨q.1, .none, q.2⟩ : Plat), s)) ∧ (¬(h = .bool true) → On (w.ask "os.uname" [] s) y fun u s =>
  Unpack5 u w s y fun u s =>
  Got (LowerAt u.s w s) y fun o s =>
  Got (ReplaceAny o (st "/") (st "") w s) y fun o s =>
  Got (ReplaceAny u.m (st " ") (st "_") w s) y fun m s =>
  Got (ReplaceAny m (st "/") (st "-") w s) y fun m s =>
  y = (.ok (⟨o, u.r, m⟩ : Plat), s))
theorem host_iff  {w s y} : Host   w s y ↔ y = host  w s := by
  unfold Host  host
  sc
/-- One step of `map(str, filter(None, l))`: nothing for a false value, the text of a true one; a StopIteration of the two, or of a subclass of it, ends the row (Objects/listobject.c, list_extend). -/
def partOf (v : V) : M (Option (Option T)) := tryX (ifV v (do let t ← strN v; return some (some t)) (return some none)) ["StopIteration"] fun _ => return none
def PartOf (v : V) (w : World) (s : S) (y : R (Option (Option T))) : Prop := Tried (fun z => IfV v w s z (fun s => StrN v w s z fun t s => z = (.ok (some (some t)), s)) (fun s => z = (.ok (some none), s))) ["StopIteration"] y (fun _ s => y = (.ok none, s)) fun a s => y = (.ok a, s)
theorem partOf_iff {v w s y} : PartOf v w s y ↔ y = partOf v w s := by
  unfold partOf; rw [try_run]
  exact tried_iff (fun _ => ifV_iff (fun _ => by rw [bind_run]; exact strN_iff fun _ _ => Iff.rfl) fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- `'-'.join(map(str, filter(None, l)))`: each is asked for its truth, and then for its text. -/
def trueTexts : List V → List T → M V | [], a => return .str (Im.joined [45] a) | v :: l, a => do match ← partOf v with | none => return .str (Im.joined [45] a) | some t => trueTexts l (a ++ t.toList)
def TrueTexts (w : World) (y : R V) : List V → List T → S → Prop
  | [], a, s => y = (.ok (.str (Im.joined [45] a)), s)
  | v :: l, a, s => Got (PartOf v w s) y fun o s => (o = none → y = (.ok (.str (Im.joined [45] a)), s)) ∧ ∀ t, o = some t → TrueTexts w y l (a ++ t.toList) s
theorem trueTexts_iff {w y} : ∀ l a s, TrueTexts w y l a s ↔ y = trueTexts l a w s
  | [], _, _ => Iff.rfl
  | _ :: l, _, _ => by
    unfold TrueTexts trueTexts; rw [bind_run]
    refine got_iff (fun _ => partOf_iff) fun o _ => ?_
    cases o with
    | none => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ e => (by cases e)⟩⟩
    | some t => exact ⟨fun q => (trueTexts_iff l _ _).1 (q.2 t rfl), fun q => ⟨fun e => (by cases e), fun _ e => (by cases e; exact (trueTexts_iff l _ _).2 q)⟩⟩
def onSomeS (n : String) (e : Except X V) : M V := fun _ s => match s.attrs (cs n) with | some v => (.ok v, s) | none => (e, s)
/-- `sys.implementation._multiarch` -/
def multi : M V := onSomeS "sys.implementation._multiarch" (.error (builtinX "AttributeError" [] (cs "'types.SimpleNamespace' object has no attribute '_multiarch'")))
def Multi (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs "sys.implementation._multiarch")) (fun v => y = (.ok v, s)) (y = (.error (builtinX "AttributeError" [] (cs "'types.SimpleNamespace' object has no attribute '_multiarch'")), s))
theorem multi_iff {w s y} : Multi w s y ↔ y = multi w s := by
  unfold Multi multi onSomeS; cases s.attrs (cs "sys.implementation._multiarch") with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
def dashed (p : Plat) : M V := trueTexts [p.os, p.rel, p.mach] []
def Dashed (p : Plat) (w : World) (s : S) (y : R V) : Prop := TrueTexts w y [p.os, p.rel, p.mach] [] s
theorem dashed_iff {p w s y} : Dashed p w s y ↔ y = dashed p w s := trueTexts_iff _ _ _
/-- By the name of the system (:711-751) -/
def bySystem (p : Plat) : M V := do
  onSome (textOf p.os) (fun t => if t = cs "linux" then (do let m ← fmt p.mach; return .str (cs "linux-" ++ m)) else if t.take 5 = cs "sunos" then (do let q ← solaris p; dashed q) else if t.take 3 = cs "aix" then (do let _ ← call "import" [st "_aix_support"]; call "_aix_support.aix_platform" []) else if t.take 6 = cs "cygwin" then (do let r ← numbers p.rel; dashed (⟨st "cygwin", r, p.mach⟩ : Plat)) else if t.take 6 = cs "darwin" then (do let o ← sysA "platform"; if o = st "ios" then (do let d ← call "get_config_vars" []; let r ← getOf d (st "IPHONEOS_DEPLOYMENT_TARGET") [st "13.0"]; let o ← sysA "platform"; let m ← multi; dashed (⟨o, r, m⟩ : Plat)) else (do let _ ← call "import" [st "_osx_support"]; let d ← call "get_config_vars" []; let q ← call "_osx_support.get_platform_osx" [d, p.os, p.rel, p.mach]; let q ← unpack3 q; let a := q.1; let b := q.2.1; let c := q.2.2; dashed (⟨a, b, c⟩ : Plat))) else dashed p) (raise badShape)
def BySystem  (p : Plat) (w : World) (s : S) (y : R V) : Prop := OnSome (textOf p.os) (fun t => (t = cs "linux" → Fmt p.mach w s y fun m s =>
  y = (.ok (.str (cs "linux-" ++ m)), s)) ∧ (¬(t = cs "linux") → (t.take 5 = cs "sunos" → Got (Solaris p w s) y fun q s =>
  Dashed q w s y) ∧ (¬(t.take 5 = cs "sunos") → (t.take 3 = cs "aix" → On (w.ask "import" [st "_aix_support"] s) y fun _ s =>
  y = w.ask "_aix_support.aix_platform" [] s) ∧ (¬(t.take 3 = cs "aix") → (t.take 6 = cs "cygwin" → Got (Numbers p.rel w s) y fun r s =>
  Dashed (⟨st "cygwin", r, p.mach⟩ : Plat) w s y) ∧ (¬(t.take 6 = cs "cygwin") → (t.take 6 = cs "darwin" → SysA s "platform" y fun o =>
  (o = st "ios" → On (w.ask "get_config_vars" [] s) y fun d s =>
  Got (GetOf d (st "IPHONEOS_DEPLOYMENT_TARGET") [st "13.0"] w s) y fun r s =>
  SysA s "platform" y fun o =>
  Got (Multi w s) y fun m s =>
  Dashed (⟨o, r, m⟩ : Plat) w s y) ∧ (¬(o = st "ios") → On (w.ask "import" [st "_osx_support"] s) y fun _ s =>
  On (w.ask "get_config_vars" [] s) y fun d s =>
  On (w.ask "_osx_support.get_platform_osx" [d, p.os, p.rel, p.mach] s) y fun q s =>
  Unpack3 q w s y fun a b c s =>
  Dashed (⟨a, b, c⟩ : Plat) w s y)) ∧ (¬(t.take 6 = cs "darwin") → Dashed p w s y)))))) (y = (.error badShape, s))
theorem bySystem_iff {p : Plat} {w s y} : BySystem  p w s y ↔ y = bySystem p w s := by
  unfold BySystem  bySystem
  sc
def sys' (n : String) : M V := sysA n
def Sys' (n : String) (_ : World) (s : S) (y : R V) : Prop := OnSome (s.attrs (cs ("sys." ++ n))) (fun v => y = (.ok v, s)) (y = (.error (noAttr "sys" n), s))
theorem sys'_iff {n w s y} : Sys' n w s y ↔ y = sys' n w s := by
  unfold Sys' sys' sysA; cases s.attrs (cs ("sys." ++ n)) with
  | some v => exact ⟨fun q => q.1 v rfl, fun q => ⟨fun _ e => (by cases e; exact q), fun e => by cases e⟩⟩
  | none => exact ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
/-- The platform of Windows from _sysconfig; sys.platform on a system without uname; else the system, the release and the machine, without the false ones, with dashes between them -/
def platformName : M V := do
  let n ← glob "os.name"
  if n = st "nt" then (do let _ ← call "import" [st "_sysconfig"]; let p ← call "_sysconfig.get_platform" []; ifV p (return p) (sys' "platform")) else (do let u ← hasA "os.uname"; if n ≠ st "posix" ∨ u = .bool false then sys' "platform" else (do let p ← host; let q ← sysA "platform"; if p.os = st "android" ∨ q = st "android" then (do let r ← call "get_config_var" [st "ANDROID_API_LEVEL"]; let m ← itemAt (dictV machines) p.mach; dashed (⟨st "android", r, m⟩ : Plat)) else bySystem p))
def PlatformNameAt  (w : World) (s : S) (y : R V) : Prop := Glob s "os.name" y fun n =>
  (n = st "nt" → On (w.ask "import" [st "_sysconfig"] s) y fun _ s =>
  On (w.ask "_sysconfig.get_platform" [] s) y fun p s =>
  IfV p w s y (fun s => y = (.ok p, s)) fun s => Sys' "platform" w s y) ∧ (¬(n = st "nt") → Got (HasA "os.uname" w s) y fun u s =>
  (n ≠ st "posix" ∨ u = .bool false → Sys' "platform" w s y) ∧ (¬(n ≠ st "posix" ∨ u = .bool false) → Got (Host w s) y fun p s =>
  SysA s "platform" y fun q =>
  (p.os = st "android" ∨ q = st "android" → On (w.ask "get_config_var" [st "ANDROID_API_LEVEL"] s) y fun r s =>
  Got (ItemAt (dictV machines) p.mach w s) y fun m s =>
  Dashed (⟨st "android", r, m⟩ : Plat) w s y) ∧ (¬(p.os = st "android" ∨ q = st "android") → BySystem p w s y)))
theorem platformName_iff  {w s y} : PlatformNameAt  w s y ↔ y = platformName  w s := by
  unfold PlatformNameAt platformName
  sc
/-! ### get_python_version (:754-755), _get_python_version_abi (:758-759), expand_makefile_vars (:762-797) -/
/-- The two numbers of the version, as the module has them -/
def pythonVersion : M V := do
  glob' "_PY_VERSION_SHORT"
def PythonVersionAt  (w : World) (s : S) (y : R V) : Prop := Glob' "_PY_VERSION_SHORT" w s y
theorem pythonVersion_iff  {w s y} : PythonVersionAt  w s y ↔ y = pythonVersion  w s := by
  unfold PythonVersionAt pythonVersion
  sc
/-- The version, and behind it the mark of a free-threaded build -/
def versionAbi : M V := do
  let v ← glob "_PY_VERSION_SHORT"
  let a ← call "get_config_var" [st "abi_thread"]
  addM v a
def VersionAbiAt  (w : World) (s : S) (y : R V) : Prop := Glob s "_PY_VERSION_SHORT" y fun v =>
  On (w.ask "get_config_var" [st "abi_thread"] s) y fun a s =>
  AddAt v a w s y
theorem versionAbi_iff  {w s y} : VersionAbiAt  w s y ↔ y = versionAbi  w s := by
  unfold VersionAbiAt versionAbi
  sc
/-- `o([A-Za-z][A-Za-z0-9_]*)e` at the start of a text, where e is no character of a name: the name, and what is behind e -/
def letterC (c : Nat) : Bool := (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122)
def makeName (n : T) : Bool := n.all wordC && match n with | c :: _ => letterC c | [] => false
def refAt (o e : Nat) (t : T) : Option (T × T) := match t with
  | 36 :: c :: u => if c = o then (match u.dropWhile wordC with | d :: r => if d = e ∧ makeName (u.takeWhile wordC) = true then some (u.takeWhile wordC, r) else none | [] => none) else none
  | _ => none
def RefAt (o e : Nat) (t : T) (x : T × T) : Prop := t = 36 :: o :: (x.1 ++ e :: x.2) ∧ (∀ c ∈ x.1, (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95) ∧ ∃ c r, x.1 = c :: r ∧ ((65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122))
theorem makeName_iff {n : T} : makeName n = true ↔ (∀ c ∈ n, (65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122) ∨ (48 ≤ c ∧ c ≤ 57) ∨ c = 95) ∧ ∃ c r, n = c :: r ∧ ((65 ≤ c ∧ c ≤ 90) ∨ (97 ≤ c ∧ c ≤ 122)) := by
  unfold makeName; rw [Bool.and_eq_true, List.all_eq_true]
  refine and_congr (forall_congr' fun _ => forall_congr' fun _ => wordC_iff) ?_
  cases n with
  | nil => simp
  | cons c r => simp [letterC]
theorem refAt_iff {o e t x} (he : wordC e = false) : RefAt o e t x ↔ refAt o e t = some x := by
  unfold RefAt; rw [← makeName_iff]
  constructor
  · rintro ⟨rfl, h⟩
    have w : ∀ c ∈ x.1, wordC c = true := fun c m => wordC_iff.2 ((makeName_iff.1 h).1 c m)
    have s := run_split wordC (a := x.1) (b := e :: x.2) w (fun c m => by cases m; exact he)
    show (if o = o then (match (x.1 ++ e :: x.2).dropWhile wordC with | d :: r => if d = e ∧ makeName ((x.1 ++ e :: x.2).takeWhile wordC) = true then some ((x.1 ++ e :: x.2).takeWhile wordC, r) else none | [] => none) else none) = some x
    rw [if_pos rfl, s.1, s.2]; (try dsimp only); rw [if_pos ⟨rfl, h⟩]
  · intro h
    unfold refAt at h
    split at h
    · rename_i c u
      split at h
      · rename_i hc; subst hc
        split at h
        · rename_i d r k
          split at h
          · rename_i q; cases h
            refine ⟨?_, q.2⟩
            (try dsimp only); rw [← q.1, ← k, List.takeWhile_append_dropWhile]
          · cases h
        · cases h
      · cases h
    · cases h
/-- The first place of `o...e`: what is before it, the name, and what is behind it -/
def spot (o e : Nat) : T → Option (T × T × T) | [] => none | c :: t => match refAt o e (c :: t) with | some x => some ([], x) | none => (spot o e t).map fun q => (c :: q.1, q.2)
def Spot (o e : Nat) (t : T) (q : T × T × T) : Prop := ∃ u, t = q.1 ++ u ∧ RefAt o e u q.2 ∧ ∀ a u', t = a ++ u' → a.length < q.1.length → ∀ x, ¬RefAt o e u' x
theorem spot_iff {o e} (he : wordC e = false) : ∀ {t q}, Spot o e t q ↔ spot o e t = some q
  | [], q => ⟨fun ⟨u, h, k, _⟩ => (by have := (List.append_eq_nil_iff.1 h.symm).2; subst this; cases k.1), fun h => by cases h⟩
  | c :: t, q => by
    unfold spot
    cases k : refAt o e (c :: t) with
    | some x =>
      constructor
      · rintro ⟨u, h, h1, h2⟩
        obtain ⟨a, b⟩ := q
        cases a with
        | nil => dsimp only at *; rw [List.nil_append] at h; subst h; have z := (refAt_iff he).1 h1; rw [k] at z; cases z; rfl
        | cons d a => exact absurd ((refAt_iff he).2 k) (h2 [] _ rfl (by simp) x)
      · intro h; cases h; exact ⟨_, rfl, (refAt_iff he).2 k, fun _ _ _ n => by cases n⟩
    | none =>
      dsimp only; rw [Option.map_eq_some_iff]
      constructor
      · rintro ⟨u, h, h1, h2⟩
        obtain ⟨a, b⟩ := q
        cases a with
        | nil => dsimp only at *; rw [List.nil_append] at h; subst h; rw [(refAt_iff he).1 h1] at k; cases k
        | cons d a =>
          have h3 : t = a ++ u := (List.cons.inj h).2
          have h4 : c = d := (List.cons.inj h).1
          subst h4
          exact ⟨(a, b), (spot_iff he).1 ⟨u, h3, h1, fun a' u' e' n x => h2 (c :: a') u' (by rw [e']; rfl) (by simpa using n) x⟩, rfl⟩
      · rintro ⟨p, h, rfl⟩
        obtain ⟨u, h, h1, h2⟩ := (spot_iff he).2 h
        refine ⟨u, by rw [h]; rfl, h1, fun a u' e' n x hx => ?_⟩
        cases a with
        | nil => rw [List.nil_append] at e'; subst e'; rw [(refAt_iff he).1 hx] at k; cases k
        | cons d a => obtain ⟨_, e'⟩ := List.cons.inj e'; exact h2 a u' e' (by simpa using n) x hx
/-- `$(name)` first, anywhere in the text, and `${name}` only when there is none -/
def refIn (t : T) : Option (T × T × T) := match spot 40 41 t with | some q => some q | none => spot 123 125 t
def RefIn (t : T) (q : T × T × T) : Prop := Spot 40 41 t q ∨ ((∀ q, ¬Spot 40 41 t q) ∧ Spot 123 125 t q)
theorem refIn_iff {t q} : RefIn t q ↔ refIn t = some q := by
  unfold RefIn refIn; simp only [spot_iff (show wordC 41 = false by decide), spot_iff (show wordC 125 = false by decide)]
  cases spot 40 41 t with
  | some x => simp
  | none => simp
/-- Value for name, until none is left; the value is looked at again. -/
def expandM (vars : V) : Nat → V → M V
  | 0, _ => raise fuelX
  | n + 1, v => fun w s => onSome (textOf (keyText s v)) (fun t => onSome (refIn t) (fun q => do let x ← getOf vars (.str q.2.1) []; let a ← addM (.str q.1) x; let b ← addM a (.str q.2.2); expandM vars n b) (return v)) (noMatch v) w s
def ExpandM (vars : V) (w : World) (y : R V) : Nat → V → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | n + 1, v, s => OnSome (textOf (keyText s v)) (fun t => (∀ q, RefIn t q → Got (GetOf vars (.str q.2.1) [] w s) y fun x s => Got (AddAt (.str q.1) x w s) y fun a s => Got (AddAt a (.str q.2.2) w s) y fun b s => ExpandM vars w y n b s) ∧ ((∀ q, ¬RefIn t q) → y = (.ok v, s))) (NoMatch v w s y)
theorem expandM_iff {d w y} : ∀ n v s, ExpandM d w y n v s ↔ y = expandM d n v w s
  | 0, _, _ => Iff.rfl
  | n + 1, v, s => onSome_iff (fun t => found_iff (fun _ => refIn_iff) (fun _ => by simp only [bind_run]; exact got_iff (fun _ => getOf_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => got_iff (fun _ => add_iff) fun _ _ => expandM_iff n _ _) Iff.rfl) noMatch_iff
theorem expandM_le {d} : ∀ n v, Le (expandM d n v) (expandM d (n + 1) v)
  | 0, _ => le_none _
  | n + 1, v => fun w s => le_onSome (o := textOf (keyText s v)) (fun _ => le_onSome (fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => expandM_le n _) (le_refl _)) (le_refl _) w s
def expandN (n : Nat) (v vars : V) : M V := expandM vars n v
def ExpandN (n : Nat) (v vars : V) (w : World) (s : S) (y : R V) : Prop := ExpandM vars w y n v s
theorem expandN_iff {n v d w s y} : ExpandN n v d w s y ↔ y = expandN n v d w s := expandM_iff _ _ _
/-- After the warning, each $(name) and then each ${name} gives way to vars.get(name), also in what came from there; n is the number of turns. -/
def expandMake (n : Nat) (v vars : V) : M V := do
  let _ ← call "import" [st "warnings"]
  let _ ← call "warnings.warn" [st "sysconfig.expand_makefile_vars is deprecated and will be removed in Python 3.16. Use sysconfig.get_paths(vars=...) instead.", cls "DeprecationWarning"] [(cs "stacklevel", .int 2)]
  expandN n v vars
def ExpandMakeAt (n : Nat) (v vars : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "import" [st "warnings"] s) y fun _ s =>
  On (w.ask "warnings.warn" [st "sysconfig.expand_makefile_vars is deprecated and will be removed in Python 3.16. Use sysconfig.get_paths(vars=...) instead.", cls "DeprecationWarning"] s [(cs "stacklevel", .int 2)]) y fun _ s =>
  ExpandN n v vars w s y
theorem expandMake_iff {n : Nat} {v vars : V} {w s y} : ExpandMakeAt n v vars w s y ↔ y = expandMake n v vars w s := by
  unfold ExpandMakeAt expandMake
  sc
theorem expandMake_settled (v d : V) : Settled fun n => expandMake n v d := settled fun n => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => expandM_le n _
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm.Sc
