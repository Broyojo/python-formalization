import PyLean.TextLibs.Pm.Libc

/-! Lib/platform.py: _norm_version, system_alias, _node, _follow_symlinks, _syscmd_file, architecture, _unknown_as_blank and invalidate_caches, in the frame of Pdb/Out.lean

An import is a call, whose ImportError the body may catch. A function of a module is a call under its name. -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### What the functions share -/
/-- `str(i)` for an int: 4300 digits at most -/
def NumT (i : Int) (s : S) (y : R T) : Prop := (Long i → y = (.error Dt.limitX, s)) ∧ (¬Long i → y = (.ok (Bd.num i), s))
theorem numT_iff {i w s y} : NumT i s y ↔ y = Dt.numT i w s := by unfold Dt.numT; rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `str(int(v))` -/
def strInt (v : V) : M T := do let i ← intE v; onSome (numOf i) Dt.numT (raise badShape)
def StrInt (v : V) (w : World) (s : S) (y : R T) : Prop := Got (IntE v w s) y fun i s => OnSome (numOf i) (fun i => NumT i s y) (y = (.error badShape, s))
theorem strInt_iff {v w s y} : StrInt v w s y ↔ y = strInt v w s := by unfold strInt; rw [bind_run]; exact got_iff (fun _ => intE_iff) fun _ _ => onSome_iff (fun _ => numT_iff) Iff.rfl
/-- `import n`, in a try with `except ImportError` -/
def importing {β : Type} (n : String) (no yes : M β) : M β := fun w s => Else (w.ask "import" [st n] s) ["ImportError"] (fun _ s => no w s) fun _ s => yes w s
def Importing {β : Type} (n : String) (w : World) (s : S) (y : R β) (No Yes : S → Prop) : Prop := Tried (· = w.ask "import" [st n] s) ["ImportError"] y (fun _ s => No s) fun _ s => Yes s
theorem importing_iff {β : Type} {n w s} {y : R β} {No Yes : S → Prop} {no yes : M β} (h1 : ∀ s, No s ↔ y = no w s) (h2 : ∀ s, Yes s ↔ y = yes w s) : Importing n w s y No Yes ↔ y = importing n no yes w s := tried_iff (fun _ => Iff.rfl) (fun _ _ => h1 _) fun _ _ => h2 _

/-- `v.split('.')`: a list of texts. Bytes and a bytearray want bytes. -/
def dotParts (v : V) : M (List T) := if known v = true ∧ textOf v = none ∧ rawOf v = none then raise (attrX v "split") else if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else Dt.nameParts v
def DotParts {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : List T → S → Prop) : Prop := (known v = true ∧ textOf v = none ∧ rawOf v = none → y = (.error (attrX v "split"), s)) ∧ (¬(known v = true ∧ textOf v = none ∧ rawOf v = none) →
  ((rawOf v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(rawOf v).isSome = true → Dt.NameParts v w s y K))
theorem dotParts_iff {β : Type} {v w s} {y : R β} {K} {k : List T → S → R β} (h : ∀ l s, K l s ↔ y = k l s) : DotParts v w s y K ↔ y = Then (dotParts v w s) k := by
  unfold dotParts DotParts; rw [ite_run, ite_run]
  by_cases a : known v = true ∧ textOf v = none ∧ rawOf v = none
  · rw [if_pos a]; exact ⟨fun q => q.1 a, fun q => ⟨fun _ => q, fun n => absurd a n⟩⟩
  rw [if_neg a]; refine Iff.trans ⟨fun q => q.2 a, fun q => ⟨fun h => absurd h a, fun _ => q⟩⟩ ?_
  by_cases b : (rawOf v).isSome = true
  · rw [if_pos b]; exact ⟨fun q => q.1 b, fun q => ⟨fun _ => q, fun n => absurd b n⟩⟩
  rw [if_neg b]; exact Iff.trans ⟨fun q => q.2 b, fun q => ⟨fun h => absurd h b, fun _ => q⟩⟩ (Dt.nameParts_iff h)

/-! ### _norm_version (:256-269) -/
/-- `list(map(str, map(int, l)))`: a StopIteration of a member ends the list without an error. -/
def strInts : List V → List V → M (List V)
  | [], a => return a
  | v :: l, a => fun w s => Else (strInt v w s) ["StopIteration"] (fun _ s => (.ok a, s)) fun t s => strInts l (a ++ [.str t]) w s
def StrInts (w : World) (y : R (List V)) : List V → List V → S → Prop
  | [], a, s => y = (.ok a, s)
  | v :: l, a, s => Tried (StrInt v w s) ["StopIteration"] y (fun _ s => y = (.ok a, s)) fun t s => StrInts w y l (a ++ [.str t]) s
theorem strInts_iff {w y} : ∀ l a s, StrInts w y l a s ↔ y = strInts l a w s
  | [], _, _ => Iff.rfl
  | v :: l, a, s => tried_iff (fun _ => strInt_iff) (fun _ _ => Iff.rfl) fun _ _ => strInts_iff l _ _
def normVersion (version build : V) : M V := do
  let l ← dotParts version
  let l ← (ifV build (return l.map .str ++ [build]) (return l.map .str) : M (List V))
  let l ← tryX (strInts l []) ["ValueError"] fun _ => return l
  let t ← joinS (cs ".") 0 (l.take 3) []
  return .str t
/-- The parts, each as str(int(part)), or all as they are when one of them is no number; the first three of them with dots -/
def NormVersionAt (version build : V) (w : World) (s : S) (y : R V) : Prop := DotParts version w s y fun l s => Got (fun z : R (List V) => IfV build w s z (fun s => z = (.ok (l.map .str ++ [build]), s)) fun s => z = (.ok (l.map .str), s)) y fun l s =>
  Got (fun z : R (List V) => Tried (fun x => StrInts w x l [] s) ["ValueError"] z (fun _ s => z = (.ok l, s)) fun l s => z = (.ok l, s)) y fun l s => Got (JoinS (cs ".") s · 0 (l.take 3) []) y fun t s => y = (.ok (.str t), s)
theorem normVersion_iff {v b w s y} : NormVersionAt v b w s y ↔ y = normVersion v b w s := by
  unfold normVersion; simp only [bind_run]
  exact dotParts_iff fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => by rw [try_run]; exact tried_iff (fun _ => strInts_iff _ _ _) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ _ =>
    got_iff (fun _ => joinS_iff _ _ _) fun _ _ => Iff.rfl

/-! ### system_alias (:581-619) -/
def trio (a b c : V) : V := Dt.tupleV [a, b, c]
def solaris (release version : V) : M V := do
  let l ← dotParts release
  let r ← (match l with
    | [] => return release
    | a :: l => fun w s => Else (intE (.str a) w s) ["ValueError"] (fun _ s => (.ok release, s)) fun i s => (onSome (numOf i) (fun i => do let t ← Dt.numT (i - 3); return .str (Im.joined (cs ".") (t :: l))) (raise badShape) : M V) w s : M V)
  let e ← cmpM .lt r (st "6")
  ifV e (return trio (st "Solaris") r version) (return trio (st "Solaris") r version)
/-- The first part of the release less 3, when it is a number; the comparison with '6' decides nothing. -/
def Solaris (release version : V) (w : World) (s : S) (y : R V) : Prop := DotParts release w s y fun l s => Got (fun z : R V => (l = [] → z = (.ok release, s)) ∧
  ∀ a r, l = a :: r → Tried (fun x => IntE (.str a) w s x) ["ValueError"] z (fun _ s => z = (.ok release, s)) fun i s => OnSome (numOf i) (fun i => Got (NumT (i - 3) s) z fun t s => z = (.ok (.str (Im.joined (cs ".") (t :: r))), s)) (z = (.error badShape, s))) y fun r s =>
  Got (CmpAt .lt r (st "6") w s) y fun e s => IfV e w s y (fun s => y = (.ok (trio (st "Solaris") r version), s)) fun s => y = (.ok (trio (st "Solaris") r version), s)
theorem solaris_iff {r v w s y} : Solaris r v w s y ↔ y = solaris r v w s := by
  unfold solaris; simp only [bind_run]
  refine dotParts_iff fun l _ => got_iff (fun _ => ?_) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
  cases l with
  | nil => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ _ e => by cases e⟩⟩
  | cons a l =>
    refine Iff.trans ⟨fun q => q.2 a l rfl, fun q => ⟨fun e => (by cases e), fun _ _ e => (by cases e; exact q)⟩⟩ ?_
    exact tried_iff (fun _ => intE_iff) (fun _ _ => Iff.rfl) fun _ _ => onSome_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => numT_iff) fun _ _ => Iff.rfl) Iff.rfl
/-- `system in ('win32', 'win16')` -/
def alias (system release version : V) : M V := do
  let e ← cmpM .eq system (st "SunOS")
  ifV e (do let old ← cmpM .lt release (st "5"); ifV old (return trio system release version) (solaris release version)) do
    let e ← cmpM .eq (st "win32") system
    ifV e (return trio (st "Windows") release version) do
      let e ← cmpM .eq (st "win16") system
      ifV e (return trio (st "Windows") release version) (return trio system release version)
def AliasAt (system release version : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq system (st "SunOS") w s) y fun e s => IfV e w s y
  (fun s => Got (CmpAt .lt release (st "5") w s) y fun old s => IfV old w s y (fun s => y = (.ok (trio system release version), s)) (Solaris release version w · y)) fun s =>
  Got (CmpAt .eq (st "win32") system w s) y fun e s => IfV e w s y (fun s => y = (.ok (trio (st "Windows") release version), s)) fun s =>
  Got (CmpAt .eq (st "win16") system w s) y fun e s => IfV e w s y (fun s => y = (.ok (trio (st "Windows") release version), s)) fun s => y = (.ok (trio system release version), s)
theorem alias_iff {a r v w s y} : AliasAt a r v w s y ↔ y = alias a r v w s := by
  unfold alias; simp only [bind_run]
  exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => solaris_iff) fun _ => by
    rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl

/-! ### _node (:643-656), _follow_symlinks (:658-667), _unknown_as_blank (:870-871), invalidate_caches (:1386-1395) -/
def nodeOf (default : V) : M V := importing "socket" (return default) (tryX (call "socket.gethostname") ["OSError"] fun _ => return default)
def NodeAt (default : V) (w : World) (s : S) (y : R V) : Prop := Importing "socket" w s y (fun s => y = (.ok default, s)) fun s => TryAt (· = w.ask "socket.gethostname" [] s) ["OSError"] (fun _ s z => z = (.ok default, s)) y
theorem nodeOf_iff {d w s y} : NodeAt d w s y ↔ y = nodeOf d w s := importing_iff (fun _ => Iff.rfl) fun _ => try_iff (fun _ => Iff.rfl) fun _ _ _ => Iff.rfl
def links : Nat → V → M V
  | 0, _ => raise fuelX
  | n + 1, p => do
    let l ← call "os.path.islink" [p]
    ifV l (do
      let d ← call "os.path.dirname" [p]
      let t ← call "os.readlink" [p]
      let j ← call "os.path.join" [d, t]
      let q ← call "os.path.normpath" [j]
      links n q) (return p)
def Links (w : World) (y : R V) : Nat → V → S → Prop
  | 0, _, s => y = (.error fuelX, s)
  | n + 1, p, s => On (w.ask "os.path.islink" [p] s) y fun l s => IfV l w s y (fun s => On (w.ask "os.path.dirname" [p] s) y fun d s => On (w.ask "os.readlink" [p] s) y fun t s => On (w.ask "os.path.join" [d, t] s) y fun j s =>
    On (w.ask "os.path.normpath" [j] s) y fun q s => Links w y n q s) fun s => y = (.ok p, s)
theorem links_iff {w y} : ∀ n p s, Links w y n p s ↔ y = links n p w s
  | 0, _, _ => Iff.rfl
  | n + 1, p, s => by
    unfold Links links; rw [bind_run]
    exact on_iff fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => on_iff fun _ _ => links_iff n _ _) fun _ => Iff.rfl
theorem links_le : ∀ n p, Le (links n p) (links (n + 1) p)
  | 0, _ => le_none _
  | n + 1, p => by
    rw [links, links.eq_2 p (n + 1)]
    exact le_bind (le_refl _) fun _ => le_ifV (le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => le_bind (le_refl _) fun _ => links_le n _) (le_refl _)
def follow (n : Nat) (p : V) : M V := do let p ← call "os.path.abspath" [p]; links n p
def FollowAt (n : Nat) (p : V) (w : World) (s : S) (y : R V) : Prop := On (w.ask "os.path.abspath" [p] s) y fun p s => Links w y n p s
theorem follow_iff {n p w s y} : FollowAt n p w s y ↔ y = follow n p w s := by unfold follow; rw [bind_run]; exact on_iff fun _ _ => links_iff _ _ _
theorem follow_settled (p : V) : Settled fun n => follow n p := settled fun _ => le_bind (le_refl _) fun _ => links_le _ _
def blankOf (v : V) : M V := do let e ← cmpM .eq v (st "unknown"); ifV e (return st "") (return v)
def BlankAt (v : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq v (st "unknown") w s) y fun e s => IfV e w s y (fun s => y = (.ok (st ""), s)) fun s => y = (.ok v, s)
theorem blankOf_iff {v w s y} : BlankAt v w s y ↔ y = blankOf v w s := by unfold blankOf; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
/-- The two dicts have a number each (Sx/Xml.lean), so that a dict that is emptied is told from a new one. -/
def forget : M V := do
  let _ ← keep [("_uname_cache", .none)]
  let _ ← keep [("_os_release_cache", .none)]
  let a ← glob "_sys_version_cache"
  let _ ← writeTo a (dictV [])
  let b ← glob "_platform_cache"
  writeTo b (dictV [])
def ForgetAt (_ : World) (s : S) (y : R V) : Prop := ∀ s1, s1 = told [("_os_release_cache", .none)] (told [("_uname_cache", .none)] s) → Glob s1 "_sys_version_cache" y fun a => Got (WriteTo a (dictV []) s1) y fun _ s => Glob s "_platform_cache" y fun b => WriteTo b (dictV []) s y
theorem forget_iff {w s y} : ForgetAt w s y ↔ y = forget w s := by
  unfold forget ForgetAt; simp only [bind_run, keep_run, then_ok, forall_eq]
  exact glob_iff fun _ => got_iff (fun _ => writeTo_iff) fun _ _ => glob_iff fun _ => writeTo_iff

/-! ### _syscmd_file (:670-702) -/
def noFile : List V := ["dos", "win32", "win16", "ios", "tvos", "watchos"].map st
/-- `dict(l, LC_ALL='C')`: on the place where LC_ALL is, or at the end -/
def withC : List (V × V) → List (V × V)
  | [] => [(st "LC_ALL", st "C")]
  | p :: l => if p.1 = st "LC_ALL" then (p.1, st "C") :: l else p :: withC l
def WithC (l r : List (V × V)) : Prop := (∃ a k b, l = a ++ (st "LC_ALL", k) :: b ∧ (∀ p ∈ a, p.1 ≠ st "LC_ALL") ∧ r = a ++ (st "LC_ALL", st "C") :: b) ∨ ((∀ p ∈ l, p.1 ≠ st "LC_ALL") ∧ r = l ++ [(st "LC_ALL", st "C")])
theorem withC_iff : ∀ {l r}, WithC l r ↔ r = withC l
  | [], r => ⟨fun h => by rcases h with ⟨a, k, b, e, _⟩ | ⟨_, h⟩; · cases a <;> cases e
                          · exact h, fun h => .inr ⟨fun _ h => (by cases h), h⟩⟩
  | (k, v) :: l, r => by
    unfold withC
    by_cases h : k = st "LC_ALL"
    · subst h; simp only [if_true]
      constructor
      · rintro (⟨a, k, b, e, n, rfl⟩ | ⟨n, _⟩)
        · cases a with
          | nil => cases e; rfl
          | cons p a => cases e; exact absurd rfl (n (st "LC_ALL", v) (by simp))
        · exact absurd rfl (n (st "LC_ALL", v) (by simp))
      · rintro rfl; exact .inl ⟨[], v, l, rfl, by simp, rfl⟩
    · simp only [h, if_false]
      constructor
      · rintro (⟨a, k', b, e, n, rfl⟩ | ⟨n, rfl⟩)
        · cases a with
          | nil => cases e; exact absurd rfl h
          | cons p a => cases e; exact congrArg (List.cons (k, v)) (withC_iff.1 (.inl ⟨a, k', b, rfl, fun p hp => n p (by simp [hp]), rfl⟩))
        · exact congrArg (List.cons (k, v)) (withC_iff.1 (.inr ⟨fun p hp => n p (by simp [hp]), rfl⟩))
      · rintro rfl
        rcases withC_iff.2 (rfl : withC l = withC l) with ⟨a, k', b, e, n, q⟩ | ⟨n, q⟩
        · exact .inl ⟨(k, v) :: a, k', b, by rw [e]; rfl, fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; exact h; exact n p hp, by rw [q]; rfl⟩
        · exact .inr ⟨fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; exact h; exact n p hp, by rw [q]; rfl⟩
def fileArgs (t : V) (l : List (V × V)) : List V × List (T × V) := ([V.list [st "file", st "-b", t]], [(cs "stderr", cls "subprocess.DEVNULL"), (cs "env", dictV l)])
def syscmdFile (target default : V) : M V := do
  let p ← glob "sys.platform"
  if p ∈ noFile then return default else importing "subprocess" (return default) do
    let t ← call "_follow_symlinks" [target]
    let e ← glob "os.environ"
    onSome (pairsOf e) (fun l => fun w s => Else (w.ask "subprocess.check_output" (fileArgs t (withC l)).1 s (fileArgs t (withC l)).2) ["OSError", "CalledProcessError"] (fun _ s => (.ok default, s)) fun o s =>
      (ifV o (onSome (rawOf o) (fun t => return .str t) (method "decode" o [st "latin-1"])) (return default) : M V) w s) (raise badShape)
/-- The bytes of the answer are the code points of the text (latin-1). -/
def SyscmdFileAt (target default : V) (w : World) (s : S) (y : R V) : Prop := Glob s "sys.platform" y fun p => (p ∈ noFile → y = (.ok default, s)) ∧ (¬p ∈ noFile → Importing "subprocess" w s y (fun s => y = (.ok default, s)) fun s =>
  On (w.ask "_follow_symlinks" [target] s) y fun t s => Glob s "os.environ" y fun e => OnSome (pairsOf e) (fun l => ∀ r, WithC l r → Tried (· = w.ask "subprocess.check_output" [V.list [st "file", st "-b", t]] s [(cs "stderr", cls "subprocess.DEVNULL"), (cs "env", dictV r)])
    ["OSError", "CalledProcessError"] y (fun _ s => y = (.ok default, s)) fun o s => IfV o w s y (fun s => OnSome (rawOf o) (fun t => y = (.ok (.str t), s)) (Method "decode" o [st "latin-1"] [] w s y)) fun s => y = (.ok default, s)) (y = (.error badShape, s)))
theorem syscmdFile_iff {t d w s y} : SyscmdFileAt t d w s y ↔ y = syscmdFile t d w s := by
  unfold syscmdFile; rw [bind_run]
  exact glob_iff fun _ => by
    rw [ite_run]; exact if_iff Iff.rfl (importing_iff (fun _ => Iff.rfl) fun _ => by
      simp only [bind_run]; exact on_iff fun _ _ => glob_iff fun _ => onSome_iff (fun _ => by
        simp only [withC_iff, forall_eq]; exact tried_iff (fun _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ => ifV_iff (fun _ => onSome_iff (fun _ => Iff.rfl) method_iff) fun _ => Iff.rfl) Iff.rfl)

/-! ### architecture (:714-789) -/
/-- What the output of `file` says of the bits and of the format, with the two that were there -/
def archOf (t : T) (bits linkage : V) : V × V :=
  if ¬cs "executable" <:+: t ∧ ¬cs "shared object" <:+: t then (bits, linkage) else
  (if cs "32-bit" <:+: t then st "32bit" else if cs "64-bit" <:+: t then st "64bit" else bits,
   if cs "ELF" <:+: t then st "ELF" else if cs "Mach-O" <:+: t then st "Mach-O" else if cs "PE" <:+: t then (if cs "Windows" <:+: t then st "WindowsPE" else st "PE") else
   if cs "COFF" <:+: t then st "COFF" else if cs "MS-DOS" <:+: t then st "MSDOS" else linkage)
/-- One of the names in the text, in this order -/
def FirstName (t : T) (d z : V) : List (String × String) → Prop
  | [] => z = d
  | (n, r) :: l => (cs n <:+: t → z = st r) ∧ (¬cs n <:+: t → FirstName t d z l)
def ArchOf (t : T) (bits linkage : V) (z : V × V) : Prop := (¬(cs "executable" <:+: t ∨ cs "shared object" <:+: t) → z = (bits, linkage)) ∧ ((cs "executable" <:+: t ∨ cs "shared object" <:+: t) →
  FirstName t bits z.1 [("32-bit", "32bit"), ("64-bit", "64bit")] ∧ (¬(cs "ELF" <:+: t ∨ cs "Mach-O" <:+: t) ∧ cs "PE" <:+: t ∧ cs "Windows" <:+: t → z.2 = st "WindowsPE") ∧
  (¬(¬(cs "ELF" <:+: t ∨ cs "Mach-O" <:+: t) ∧ cs "PE" <:+: t ∧ cs "Windows" <:+: t) → FirstName t linkage z.2 [("ELF", "ELF"), ("Mach-O", "Mach-O"), ("PE", "PE"), ("COFF", "COFF"), ("MS-DOS", "MSDOS")]))
def named (t : T) (d : V) : List (String × String) → V | [] => d | (n, r) :: l => if cs n <:+: t then st r else named t d l
theorem firstName_iff {t : T} {d z : V} : ∀ {l}, FirstName t d z l ↔ z = named t d l
  | [] => Iff.rfl
  | (n, r) :: l => by
    unfold FirstName named
    by_cases h : cs n <:+: t
    · simp only [h, true_implies, not_true, false_implies, and_true, if_true]
    · simp only [h, false_implies, not_false_iff, true_implies, true_and, if_false]; exact firstName_iff
theorem archOf_iff {t b l z} : ArchOf t b l z ↔ z = archOf t b l := by
  obtain ⟨z1, z2⟩ := z
  unfold ArchOf archOf
  simp only [firstName_iff, named, Prod.mk.injEq, ← not_or]
  by_cases h : cs "executable" <:+: t ∨ cs "shared object" <:+: t
  · simp only [h, not_true, false_implies, true_and, true_implies, if_false, Prod.mk.injEq]
    refine and_congr Iff.rfl ?_
    by_cases h5 : cs "ELF" <:+: t
    · simp only [h5, true_or, not_true, false_and, false_implies, true_and, not_false_iff, true_implies, if_true]
    by_cases h6 : cs "Mach-O" <:+: t
    · simp only [h5, h6, or_true, not_true, false_and, false_implies, true_and, not_false_iff, true_implies, if_true, if_false]
    by_cases h7 : cs "PE" <:+: t
    · by_cases h8 : cs "Windows" <:+: t <;>
      simp only [h5, h6, h7, h8, or_self, not_false_iff, true_and, and_true, and_false, true_implies, not_true, false_implies, if_true, if_false]
    · simp only [h5, h6, h7, or_self, not_false_iff, false_and, and_false, false_implies, true_and, true_implies, if_false]
  · simp only [h, not_false_iff, true_implies, false_implies, and_true, if_true, Prod.mk.injEq]
def defaultLinks : List (String × String) := [("win32", "WindowsPE"), ("win16", "Windows"), ("dos", "MSDOS")]
/-- For an executable that is the one of Python, of which `file` says nothing -/
def linkOf (p linkage : V) : V := if p = st "win32" then st "WindowsPE" else if p = st "win16" then st "Windows" else if p = st "dos" then st "MSDOS" else linkage
/-- executable, when it is left out, is what sys.executable was when the function was made. -/
def exeOf (e : O) : M V := match e with | some v => return v | none => glob "the default executable"
def ExeOf (e : O) (s : S) (y : R V) (K : V → Prop) : Prop := (∀ v, e = some v → K v) ∧ (e = none → Glob s "the default executable" y K)
def architecture (executable : O) (bits linkage : V) : M V := do
  let exe ← exeOf executable
  let bits ← (ifV bits (return bits) do
    let _ ← call "import" [st "struct"]
    let n ← call "struct.calcsize" [st "P"]
    onSome (numOf n) (fun i => do let t ← Dt.numT (i * 8); return .str (t ++ cs "bit")) (raise badShape) : M V)
  let out ← (ifV exe (call "_syscmd_file" [exe, st ""]) (return st "") : M V)
  let known : M V := onSome (textOf out) (fun t => return Dt.tupleV [(archOf t bits linkage).1, (archOf t bits linkage).2]) (raise badShape)
  ifV out known do
    let x ← glob "sys.executable"
    let e ← cmpM .eq exe x
    ifV e (do let p ← glob "sys.platform"; return Dt.tupleV [bits, linkOf p linkage]) known
def ArchitectureAt (executable : O) (bits linkage : V) (w : World) (s : S) (y : R V) : Prop := ExeOf executable s y fun exe =>
  Got (fun z : R V => IfV bits w s z (fun s => z = (.ok bits, s)) fun s => On (w.ask "import" [st "struct"] s) z fun _ s => On (w.ask "struct.calcsize" [st "P"] s) z fun n s =>
    OnSome (numOf n) (fun i => Got (NumT (i * 8) s) z fun t s => z = (.ok (.str (t ++ cs "bit")), s)) (z = (.error badShape, s))) y fun bits s =>
  Got (fun z : R V => IfV exe w s z (fun s => z = w.ask "_syscmd_file" [exe, st ""] s) fun s => z = (.ok (st ""), s)) y fun out s =>
  let Known (s : S) : Prop := OnSome (textOf out) (fun t => ∀ z, ArchOf t bits linkage z → y = (.ok (Dt.tupleV [z.1, z.2]), s)) (y = (.error badShape, s))
  IfV out w s y Known fun s => Glob s "sys.executable" y fun x => Got (CmpAt .eq exe x w s) y fun e s => IfV e w s y (fun s => Glob s "sys.platform" y fun p =>
    (∀ q ∈ defaultLinks, p = st q.1 → y = (.ok (Dt.tupleV [bits, st q.2]), s)) ∧ ((∀ q ∈ defaultLinks, p ≠ st q.1) → y = (.ok (Dt.tupleV [bits, linkage]), s))) Known
theorem exeOf_iff {e s y w} {K : V → Prop} {k : V → S → R V} (h : ∀ v, K v ↔ y = k v s) : ExeOf e s y K ↔ y = Then (exeOf e w s) k := by
  cases e with
  | some v => exact ⟨fun q => (h v).1 (q.1 v rfl), fun q => ⟨fun _ e => (by cases e; exact (h v).2 q), fun e => by cases e⟩⟩
  | none => exact Iff.trans ⟨fun q => q.2 rfl, fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩ (glob_iff (w := w) h)
theorem linkOf_iff {p l} {f : V → R V} {y : R V} : ((∀ q ∈ defaultLinks, p = st q.1 → y = f (st q.2)) ∧ ((∀ q ∈ defaultLinks, p ≠ st q.1) → y = f l)) ↔ y = f (linkOf p l) := by
  unfold linkOf defaultLinks
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  have d1 : st "win32" ≠ st "win16" := by decide
  have d2 : st "win32" ≠ st "dos" := by decide
  have d3 : st "win16" ≠ st "dos" := by decide
  by_cases h1 : p = st "win32"
  · subst h1; simp [d1, d2]
  · by_cases h2 : p = st "win16"
    · subst h2; simp [d1.symm, d3]
    · by_cases h3 : p = st "dos"
      · subst h3; simp [d2.symm, d3.symm]
      · simp [h1, h2, h3]
theorem architecture_iff {e b l w s y} : ArchitectureAt e b l w s y ↔ y = architecture e b l w s := by
  unfold architecture; simp only [bind_run]
  refine exeOf_iff fun exe => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => by
    simp only [bind_run]; exact on_iff fun _ _ => on_iff fun _ _ => onSome_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => numT_iff) fun _ _ => Iff.rfl) Iff.rfl) fun bits _ =>
    got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun out _ => ?_
  have known : ∀ s, OnSome (textOf out) (fun t => ∀ z, ArchOf t bits l z → y = (.ok (Dt.tupleV [z.1, z.2]), s)) (y = (.error badShape, s)) ↔
      y = (onSome (textOf out) (fun t => return Dt.tupleV [(archOf t bits l).1, (archOf t bits l).2]) (raise badShape) : M V) w s := fun _ => onSome_iff (fun _ => by simp only [archOf_iff, forall_eq]; exact Iff.rfl) Iff.rfl
  exact ifV_iff known fun _ => by
    simp only [bind_run]; exact glob_iff fun _ => got_iff (fun _ => cmp_iff) fun _ s => ifV_iff (fun s => by rw [bind_run]; exact glob_iff fun _ => linkOf_iff (f := fun l => (.ok (Dt.tupleV [bits, l]), s))) known
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
