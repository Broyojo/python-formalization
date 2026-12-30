import PyLean.TextLibs.Pm.Plat

/-! Lib/platform.py: _sys_version, platform, _parse_os_release and freedesktop_os_release -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### _sys_version (:1076-1178) -/
def verC (w : Nat → Bool) (c : Nat) : Bool := w c || (c == 46 || c == 43)
def notC (l : List Nat) (c : Nat) : Bool := !l.contains c
/-- `(?:,\s*([\w ]*)(?:,\s*([\w :]*))?)?` with the groups 3 and 4 -/
def dateRx : Rx := .opt (.all [.one 44, .star spaceA, .grp 3 (.star fun c => wordB c || c == 32), .opt (.all [.one 44, .star spaceA, .grp 4 (.star fun c => wordB c || (c == 32 || c == 58))])])
/-- `\[([^\]]+)\]?` -/
def compilerRx : Rx := .all [.one 91, .grp 5 (.plus (notC [93])), .opt (.one 93)]
/-- `([\w.+]+)\s*\(#?([^,]+)(?:,\s*([\w ]*)(?:,\s*([\w :]*))?)?\)\s*\[([^\]]+)\]?`, with re.ASCII -/
def jythonRx : Rx := .all [.grp 1 (.plus (verC wordB)), .star spaceA, .one 40, .opt (.one 35), .grp 2 (.plus (notC [44])), dateRx, .one 41, .star spaceA, compilerRx]
/-- `([\w.+]+)\s*(?:free-threading build\s+)?\(#?([^,]+)(?:,\s*([\w ]*)(?:,\s*([\w :]*))?)?\)\s*\[([^\]]+)\]?`, with re.ASCII -/
def cpythonRx : Rx := .all [.grp 1 (.plus (verC wordB)), .star spaceA, .opt (.seq (.text "free-threading build") (.plus spaceA)), .one 40, .opt (.one 35), .grp 2 (.plus (notC [44])), dateRx, .one 41, .star spaceA, compilerRx]
/-- `([\w.+]+)\s*\(#?([^,]+),\s*([\w ]+),\s*([\w :]+)\)\s*\[PyPy [^\]]+\]?` -/
def pypyRx : Rx := .all [.grp 1 (.plus (verC wordU)), .star blankT, .one 40, .opt (.one 35), .grp 2 (.plus (notC [44])), .one 44, .star blankT, .grp 3 (.plus fun c => wordU c || c == 32), .one 44, .star blankT, .grp 4 (.plus fun c => wordU c || (c == 32 || c == 58)),
  .one 41, .star blankT, .text "[PyPy ", .plus (notC [93]), .opt (.one 93)]
/-- name, version, buildno, builddate, compiler -/
structure Pv where
  name : V
  version : T
  buildno : V
  builddate : V
  compiler : V
def notParsed (who : String) (r : T) : X := builtinX "ValueError" [] (cs ("failed to parse " ++ who ++ " sys.version: ") ++ r)
/-- The match of the pattern, or the ValueError, whose text has the repr of the value -/
def parsed (r : Rx) (who : String) (v : V) : M Gs := do
  let t ← subject v
  onSome (r.match_ t) (fun g => return g) (do let u ← reprV v; raise (notParsed who u))
def Parsed {β : Type} (r : Rx) (who : String) (v : V) (w : World) (s : S) (y : R β) (K : Gs → Prop) : Prop := Subject v s y fun t => ∀ m, Matched r t m → OnSome m K (ReprV w y v s fun u s => y = (.error (notParsed who u), s))
theorem parsed_iff {β : Type} {r who v w s} {y : R β} {K : Gs → Prop} {k : Gs → S → R β} (h : ∀ g, K g ↔ y = k g s) : Parsed r who v w s y K ↔ y = Then (parsed r who v w s) k := by
  unfold parsed Parsed; rw [bind_run, then_then]; simp only [matched_iff, forall_eq]
  exact subject_iff fun _ => onSome_then h (by rw [bind_run, then_then]; exact reprV_iff _ _ _ _ fun _ _ => Iff.rfl)
/-- `"PyPy" in v`: of a text; bytes want bytes; a float is no container. -/
def pypyIn (v : V) : M V := fun w s => (onSome (textIn v s) (fun t => return .bool (decide (cs "PyPy" <:+: t))) (if (rawOf v).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else
  if (Dt.Ut.fltOf v).isSome = true then raise (typeX (cs "argument of type 'float' is not a container or iterable")) else Xs.inM (st "PyPy") v) : M V) w s
def PypyIn (v : V) (w : World) (s : S) (y : R V) : Prop := OnSome (textIn v s) (fun t => (cs "PyPy" <:+: t → y = (.ok (.bool true), s)) ∧ (¬cs "PyPy" <:+: t → y = (.ok (.bool false), s))) (((rawOf v).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧
  (¬(rawOf v).isSome = true → ((Dt.Ut.fltOf v).isSome = true → y = (.error (typeX (cs "argument of type 'float' is not a container or iterable")), s)) ∧ (¬(Dt.Ut.fltOf v).isSome = true → Xs.InAt (st "PyPy") v w s y)))
theorem pypyIn_iff {v w s y} : PypyIn v w s y ↔ y = pypyIn v w s :=
  onSome_iff (fun t => by show _ ↔ y = (.ok (.bool (decide (cs "PyPy" <:+: t))), s); by_cases h : cs "PyPy" <:+: t <;> simp [h]) (by simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Xs.in_iff))
def orBlankV (o : Option T) : V := .str (o.getD [])
/-- The date, and with a blank between them the time when there is one that is not empty -/
def dateTime (d t : Option T) : V := match d with | none => st "" | some d => match t with | none => .str d | some [] => .str d | some t => .str (d ++ 32 :: t)
def DateTime (d t : Option T) (r : V) : Prop := (d = none → r = st "") ∧ ∀ a, d = some a → (∀ b, t = some b → b ≠ [] → r = .str (a ++ (cs " " ++ b))) ∧ ((∀ b, t = some b → b = []) → r = .str a)
theorem dateTime_iff {d t r} : DateTime d t r ↔ r = dateTime d t := by
  unfold DateTime dateTime
  cases d with
  | none => exact ⟨fun q => q.1 rfl, fun q => ⟨fun _ => q, fun _ e => by cases e⟩⟩
  | some a =>
    refine Iff.trans ⟨fun q => q.2 a rfl, fun q => ⟨fun e => (by cases e), fun _ e => (by cases e; exact q)⟩⟩ ?_
    rcases t with _ | _ | ⟨c, b⟩
    · exact ⟨fun q => q.2 fun _ e => (by cases e), fun q => ⟨fun _ e => (by cases e), fun _ => q⟩⟩
    · exact ⟨fun q => q.2 fun _ e => (by cases e; rfl), fun q => ⟨fun _ e n => (by cases e; exact absurd rfl n), fun _ => q⟩⟩
    · exact ⟨fun q => q.1 _ rfl (by simp), fun q => ⟨fun _ e _ => (by cases e; exact q), fun n => by cases n _ rfl⟩⟩
def fields (v : V) : M Pv := do
  let p ← glob "sys.platform"
  onSome (textOf p) (fun t => if cs "java" <+: t then do
      let g ← parsed jythonRx "Jython" v
      let c ← glob "sys.platform"
      return ⟨st "Jython", (group g 1).getD [], groupV g 2, orBlankV (group g 3), c⟩
    else do
      let i ← pypyIn v
      ifV i (do let g ← parsed pypyRx "PyPy" v; return ⟨st "PyPy", (group g 1).getD [], groupV g 2, groupV g 3, st ""⟩)
        (do let g ← parsed cpythonRx "CPython" v; return ⟨st "CPython", (group g 1).getD [], groupV g 2, dateTime (group g 3) (group g 4), groupV g 5⟩)) (raise badShape)
/-- Jython by the beginning of sys.platform, PyPy by a part of the text, else CPython. Only for CPython is the time put behind the date; the compiler of Jython is sys.platform and that of PyPy the empty text. -/
def Fields (v : V) (w : World) (s : S) (y : R Pv) : Prop := Glob s "sys.platform" y fun p => OnSome (textOf p) (fun t => (cs "java" <+: t → Parsed jythonRx "Jython" v w s y fun g => Glob s "sys.platform" y fun c =>
    y = (.ok ⟨st "Jython", (group g 1).getD [], groupV g 2, orBlankV (group g 3), c⟩, s)) ∧
  (¬cs "java" <+: t → Got (PypyIn v w s) y fun i s => IfV i w s y (fun s => Parsed pypyRx "PyPy" v w s y fun g => y = (.ok ⟨st "PyPy", (group g 1).getD [], groupV g 2, groupV g 3, st ""⟩, s))
    fun s => Parsed cpythonRx "CPython" v w s y fun g => ∀ d, DateTime (group g 3) (group g 4) d → y = (.ok ⟨st "CPython", (group g 1).getD [], groupV g 2, d, groupV g 5⟩, s))) (y = (.error badShape, s))
theorem fields_iff {v w s y} : Fields v w s y ↔ y = fields v w s := by
  unfold fields; rw [bind_run]
  refine glob_iff fun _ => onSome_iff (fun t => ?_) Iff.rfl
  rw [ite_run]
  refine if_iff ?_ ?_
  · simp only [bind_run]; exact parsed_iff fun _ => glob_iff fun _ => Iff.rfl
  · rw [bind_run]
    exact got_iff (fun _ => pypyIn_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact parsed_iff fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact parsed_iff fun _ => by simp only [dateTime_iff, forall_eq]; exact Iff.rfl
/-- The branch and the revision: from sys._git, or without it from sys._mercurial, or two empty texts -/
def branchOf : M (V × V) := do
  let a ← (fun _ s => (.ok (s.attrs (cs "sys._git")), s) : M (Option V))
  onSome a (fun g => do let q ← unpack3 g; return q.2) do
    let b ← (fun _ s => (.ok (s.attrs (cs "sys._mercurial")), s) : M (Option V))
    onSome b (fun g => do let q ← unpack3 g; return q.2) (return (st "", st ""))
def BranchOf (w : World) (s : S) (y : R (V × V)) : Prop := OnSome (s.attrs (cs "sys._git")) (fun g => Unpack3 g w s y fun _ b r s => y = (.ok (b, r), s)) (OnSome (s.attrs (cs "sys._mercurial")) (fun g => Unpack3 g w s y fun _ b r s => y = (.ok (b, r), s)) (y = (.ok (st "", st ""), s)))
theorem branchOf_iff {w s y} : BranchOf w s y ↔ y = branchOf w s := by
  unfold branchOf; rw [bind_run, then_ok]
  refine onSome_iff (fun _ => by rw [bind_run]; exact unpack3_iff fun _ _ _ _ => Iff.rfl) ?_
  rw [bind_run, then_ok]
  exact onSome_iff (fun _ => by rw [bind_run]; exact unpack3_iff fun _ _ _ _ => Iff.rfl) Iff.rfl
/-- A version of two parts gets '0' as the third. -/
def patched (t : T) : T := let l := Dt.Pd.splitS [46] t.length t; if l.length = 2 then Dt.Pd.joinS [46] (l ++ [[48]]) else t
def Patched (t r : T) : Prop := ∀ l, Dt.Pd.Split [46] t l → (l.length = 2 → r = Dt.Pd.joinS (cs ".") (l ++ [cs "0"])) ∧ (l.length ≠ 2 → r = t)
theorem patched_iff {t r} : Patched t r ↔ r = patched t := by
  unfold Patched patched; simp only [Dt.Pd.splitS_iff (by decide : ([46] : T) ≠ []) _ t (Nat.le_refl _), forall_eq]
  by_cases h : (Dt.Pd.splitS [46] t.length t).length = 2
  · rw [if_pos h]; exact ⟨fun q => q.1 h, fun q => ⟨fun _ => q, fun n => absurd h n⟩⟩
  · rw [if_neg h]; exact ⟨fun q => q.2 h, fun q => ⟨fun e => absurd e h, fun _ => q⟩⟩
/-- `d.get(k, None)`, for a dict with a number -/
def cacheGet (n : String) (k : V) : M V := do
  let c ← glob n
  let _ ← hashK k
  let d ← heldAs pairsOf c
  fun _ s => (.ok ((findBy (sameKey s k) d).getD .none), s)
def CacheGet (n : String) (k : V) (w : World) (s : S) (y : R V) : Prop := Glob s n y fun c => Got (HashK k w s) y fun _ s => HeldAs pairsOf c s y fun d => FindBy (SameKey s k) d (fun v => y = (.ok v, s)) (y = (.ok .none, s))
theorem cacheGet_iff {n k w s y} : CacheGet n k w s y ↔ y = cacheGet n k w s := by
  unfold cacheGet; simp only [bind_run]
  refine glob_iff fun _ => got_iff (fun _ => hashK_iff) fun _ s => heldAs_iff fun d => ?_
  refine (findBy_iff sameKey_iff (p := fun v => (.ok v, s)) (q := (.ok .none, s)) (fun _ => Iff.rfl) Iff.rfl d).trans (iff_of_eq (congrArg (y = ·) ?_))
  cases findBy (sameKey s k) d <;> rfl
/-- `d[k] = v`, for a dict with a number, which is taken before the key is hashed -/
def cachePut (n : String) (k v : V) : M V := do
  let c ← glob n
  let _ ← hashK k
  let d ← heldAs pairsOf c
  fun w s => writeTo c (dictV (storeBy (sameKey s k) k v d)) w s
def CachePut (n : String) (k v : V) (w : World) (s : S) (y : R V) : Prop := Glob s n y fun c => Got (HashK k w s) y fun _ s => HeldAs pairsOf c s y fun d => ∀ r, StoreBy (SameKey s k) d k v r → WriteTo c (dictV r) s y
theorem cachePut_iff {n k v w s y} : CachePut n k v w s y ↔ y = cachePut n k v w s := by
  unfold cachePut; simp only [bind_run]
  exact glob_iff fun _ => got_iff (fun _ => hashK_iff) fun _ _ => heldAs_iff fun _ => by rw [all_storeBy]; exact writeTo_iff
def sysVersion (sys_version : O) : M V := do
  let a := dflt sys_version .none
  let v ← (if a = .none then glob "sys.version" else return a)
  let c ← cacheGet "_sys_version_cache" v
  if c ≠ .none then return c else do
    let p ← fields v
    let q ← branchOf
    let r := Dt.tupleV [p.name, .str (patched p.version), q.1, q.2, p.buildno, p.builddate, p.compiler]
    let _ ← cachePut "_sys_version_cache" v r
    return r
/-- None, given or not, stands for sys.version. What the cache has for the text is the answer when it is not None; else the seven are made, are put in the cache under the text that was given, and are the answer. -/
def SysVersionAt (sys_version : O) (w : World) (s : S) (y : R V) : Prop := ∀ a, Arg sys_version .none a → Got (fun z => (a = .none → Glob s "sys.version" z fun v => z = (.ok v, s)) ∧ (¬a = .none → z = (.ok a, s))) y fun v s => Got (CacheGet "_sys_version_cache" v w s) y fun c s =>
  (c ≠ .none → y = (.ok c, s)) ∧ (¬c ≠ .none → Got (Fields v w s) y fun p s => Got (BranchOf w s) y fun q s => ∀ t, Patched p.version t → ∀ r, r = Dt.tupleV [p.name, .str t, q.1, q.2, p.buildno, p.builddate, p.compiler] →
    Got (CachePut "_sys_version_cache" v r w s) y fun _ s => y = (.ok r, s))
theorem globV {n w s y} : Glob s n y (fun v => y = (.ok v, s)) ↔ y = glob n w s := (glob_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) (by unfold glob; cases s.attrs (cs n) <;> rfl)))
theorem sysVersion_iff {v w s y} : SysVersionAt v w s y ↔ y = sysVersion v w s := by
  unfold SysVersionAt sysVersion; simp only [arg_all, bind_run, patched_iff, forall_eq]
  exact got_iff (fun _ => by rw [ite_run]; exact if_iff globV Iff.rfl) fun _ _ => got_iff (fun _ => cacheGet_iff) fun _ _ => by
    rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => fields_iff) fun _ _ => got_iff (fun _ => branchOf_iff) fun _ _ => got_iff (fun _ => cachePut_iff) fun _ _ => Iff.rfl)

/-! ### platform (:1260-1326) -/
/-- system, release, version, machine and processor -/
structure Pl where
  s : V
  r : V
  v : V
  m : V
  p : V
def sixes (v : V) : M Pl := do let l ← unpack 6 v; match l with | [a, _, c, d, e, f] => return ⟨a, c, d, e, f⟩ | _ => raise badShape
/-- `system, node, release, version, machine, processor = v` -/
def Unpack6 {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : Pl → S → Prop) : Prop := Got (UnpackAt 6 v w s) y fun l s => (∀ a b c d e f, l = [a, b, c, d, e, f] → K ⟨a, c, d, e, f⟩ s) ∧ ((∀ a b c d e f, l ≠ [a, b, c, d, e, f]) → y = (.error badShape, s))
theorem unpack6_iff {β : Type} {v w s} {y : R β} {K : Pl → S → Prop} {k : Pl → S → R β} (h : ∀ u s, K u s ↔ y = k u s) : Unpack6 v w s y K ↔ y = Then (sixes v w s) k := by
  unfold sixes; rw [bind_run, then_then]
  refine got_iff (fun _ => unpack_iff) fun l s => ?_
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, t⟩⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.cons.nil => exact ⟨fun q => (h _ s).1 (q.1 a b c d e f rfl), fun q => ⟨fun _ _ _ _ _ _ e => (by cases e; exact (h _ s).2 q), fun n => absurd rfl (n a b c d e f)⟩⟩
  all_goals exact ⟨fun q => q.2 fun _ _ _ _ _ _ e => (by cases e), fun q => ⟨fun _ _ _ _ _ _ e => (by cases e), fun _ => q⟩⟩
/-- Of uname(): the processor is blank when it is that of the machine; the alias of the system when one is wanted -/
def known6 (aliased : V) : M Pl := do
  let u ← call "uname"
  let u ← sixes u
  let e ← cmpM .eq u.m u.p
  let p ← ifV e (return st "") (return u.p)
  ifV aliased (do let a ← call "system_alias" [u.s, u.r, u.v]; let q ← unpack3 a; return ⟨q.1, q.2.1, q.2.2, u.m, p⟩) (return ⟨u.s, u.r, u.v, u.m, p⟩)
def Known6 (aliased : V) (w : World) (s : S) (y : R Pl) : Prop := On (w.ask "uname" [] s) y fun u s => Unpack6 u w s y fun u s => Got (CmpAt .eq u.m u.p w s) y fun e s => Got (fun z => IfV e w s z (fun s => z = (.ok (st ""), s)) fun s => z = (.ok u.p, s)) y fun p s =>
  IfV aliased w s y (fun s => On (w.ask "system_alias" [u.s, u.r, u.v] s) y fun a s => Unpack3 a w s y fun a b c s => y = (.ok ⟨a, b, c, u.m, p⟩, s)) fun s => y = (.ok ⟨u.s, u.r, u.v, u.m, p⟩, s)
theorem known6_iff {a w s y} : Known6 a w s y ↔ y = known6 a w s := by
  unfold known6; simp only [bind_run]
  exact on_iff fun _ _ => unpack6_iff fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => unpack3_iff fun _ _ _ _ => Iff.rfl) fun _ => Iff.rfl
def darwin (u : Pl) : M Pl := do
  let e ← cmpM .eq u.s (st "Darwin")
  ifV e (do
    let p ← glob "sys.platform"
    if p = st "ios" then do let g ← call "ios_ver"; let q ← quads g; return { u with s := q.1, r := q.2.1 }
    else do
      let g ← call "mac_ver"
      let r ← nthM g 0
      ifV r (return { u with s := st "macOS", r := r }) (return u)) (return u)
def DarwinAt (u : Pl) (w : World) (s : S) (y : R Pl) : Prop := Got (CmpAt .eq u.s (st "Darwin") w s) y fun e s => IfV e w s y (fun s => Glob s "sys.platform" y fun p =>
  (p = st "ios" → On (w.ask "ios_ver" [] s) y fun g s => Unpack4 g w s y fun a r _ _ s => y = (.ok ⟨a, r, u.v, u.m, u.p⟩, s)) ∧
  (¬p = st "ios" → On (w.ask "mac_ver" [] s) y fun g s => Got (NthAt g 0 w s) y fun r s => IfV r w s y (fun s => y = (.ok ⟨st "macOS", r, u.v, u.m, u.p⟩, s)) fun s => y = (.ok u, s))) fun s => y = (.ok u, s)
theorem darwin_iff {u w s y} : DarwinAt u w s y ↔ y = darwin u w s := by
  unfold darwin; rw [bind_run]
  exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by
    rw [bind_run]; exact glob_iff fun _ => by
      rw [ite_run]
      exact if_iff (by simp only [bind_run]; exact on_iff fun _ _ => unpack4_iff fun _ _ _ _ _ => Iff.rfl) (by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => nth_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl)) fun _ => Iff.rfl
def put_ (u : Pl) (terse : V) : M V := do
  let e ← cmpM .eq u.s (st "Windows")
  ifV e (do
    let g ← call "win32_ver" [u.v]
    let q ← quads g
    ifV terse (call "_platform" [u.s, u.r]) (call "_platform" [u.s, u.r, u.v, q.2.2.1])) do
    let e ← cmpM .eq u.s (st "Linux")
    ifV e (do
      let g ← call "libc_ver"
      let (a, b) ← unpack2 g
      let l ← addM a b
      call "_platform" [u.s, u.r, u.m, u.p, st "with", l])
      (ifV terse (call "_platform" [u.s, u.r]) do
        let x ← glob "sys.executable"
        let g ← call "architecture" [x]
        let (a, b) ← unpack2 g
        call "_platform" [u.s, u.r, u.m, u.p, a, b])
def PutAt (u : Pl) (terse : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq u.s (st "Windows") w s) y fun e s => IfV e w s y (fun s => On (w.ask "win32_ver" [u.v] s) y fun g s => Unpack4 g w s y fun _ _ csd _ s =>
    IfV terse w s y (fun s => y = w.ask "_platform" [u.s, u.r] s) fun s => y = w.ask "_platform" [u.s, u.r, u.v, csd] s) fun s =>
  Got (CmpAt .eq u.s (st "Linux") w s) y fun e s => IfV e w s y (fun s => On (w.ask "libc_ver" [] s) y fun g s => Unpack2 g w s y fun a b s => Got (AddAt a b w s) y fun l s => y = w.ask "_platform" [u.s, u.r, u.m, u.p, st "with", l] s) fun s =>
    IfV terse w s y (fun s => y = w.ask "_platform" [u.s, u.r] s) fun s => Glob s "sys.executable" y fun x => On (w.ask "architecture" [x] s) y fun g s => Unpack2 g w s y fun a b s => y = w.ask "_platform" [u.s, u.r, u.m, u.p, a, b] s
theorem put_iff {u t w s y} : PutAt u t w s y ↔ y = put_ u t w s := by
  unfold put_; rw [bind_run]
  refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => unpack4_iff fun _ _ _ _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => ?_
  rw [bind_run]
  refine got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  · simp only [bind_run]; exact on_iff fun _ _ => unpack2_iff fun _ _ _ => got_iff (fun _ => add_iff) fun _ _ => Iff.rfl
  · simp only [bind_run]; exact glob_iff fun _ => on_iff fun _ _ => unpack2_iff fun _ _ _ => Iff.rfl
def platformM (aliased terse : O) : M V := do
  let a := dflt aliased (.bool false); let t := dflt terse (.bool false)
  let c ← cacheGet "_platform_cache" (Dt.tupleV [a, t])
  if c ≠ .none then return c else do
    let u ← known6 a
    let u ← darwin u
    let p ← put_ u t
    let _ ← cachePut "_platform_cache" (Dt.tupleV [a, t]) p
    return p
/-- The key of the cache is the pair of the two arguments as they are, so that 1 and True have one place and 'a' and True have two. -/
def PlatformAt (aliased terse : O) (w : World) (s : S) (y : R V) : Prop := ∀ a, Arg aliased (.bool false) a → ∀ t, Arg terse (.bool false) t → Got (CacheGet "_platform_cache" (Dt.tupleV [a, t]) w s) y fun c s => (c ≠ .none → y = (.ok c, s)) ∧
  (¬c ≠ .none → Got (Known6 a w s) y fun u s => Got (DarwinAt u w s) y fun u s => Got (PutAt u t w s) y fun p s => Got (CachePut "_platform_cache" (Dt.tupleV [a, t]) p w s) y fun _ s => y = (.ok p, s))
theorem platformM_iff {a t w s y} : PlatformAt a t w s y ↔ y = platformM a t w s := by
  unfold PlatformAt platformM; simp only [arg_all, bind_run]
  exact got_iff (fun _ => cacheGet_iff) fun _ _ => by
    rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => known6_iff) fun _ _ => got_iff (fun _ => darwin_iff) fun _ _ => got_iff (fun _ => put_iff) fun _ _ => got_iff (fun _ => cachePut_iff) fun _ _ => Iff.rfl)

/-! ### _parse_os_release (:1336-1360) -/
def nameC (c : Nat) : Bool := decide (97 ≤ c ∧ c ≤ 122) || (decide (65 ≤ c ∧ c ≤ 90) || (decide (48 ≤ c ∧ c ≤ 57) || c == 95))
/-- `^(?P<name>[a-zA-Z0-9_]+)=(?P<quote>["']?)(?P<value>.*)(?P=quote)$` -/
def osRx : Rx := .all [.grp 1 (.plus nameC), .one 61, .grp 2 (.opt (.cls fun c => c == 34 || c == 39)), .grp 3 (.star dotC), .back 2, .eol]
def specialC (c : Nat) : Prop := c ∈ cs "\\$\"'`"
instance (c : Nat) : Decidable (specialC c) := by unfold specialC; exact inferInstance
/-- `re.sub(r"\\([\\\$\"\'`])", r"\1", t)`: from the left on, a backslash before one of the five goes. -/
def unesc : T → T
  | [] => []
  | [c] => [c]
  | c :: d :: t => if c = 92 ∧ specialC d then d :: unesc t else c :: unesc (d :: t)
/-- t in pieces: a pair of a backslash and one of the five, or one character that begins no such pair; u has the second character of a pair. -/
def Unesc (t u : T) : Prop := ∃ l : List (Bool × Nat), Good l ∧ t = flat l ∧ u = l.map Prod.snd
where
  flat : List (Bool × Nat) → T | [] => [] | (true, c) :: l => 92 :: c :: flat l | (false, c) :: l => c :: flat l
  Good : List (Bool × Nat) → Prop | [] => True | (true, c) :: l => c ∈ cs "\\$\"'`" ∧ Good l | (false, c) :: l => (c = 92 → ∀ d r, flat l = d :: r → d ∉ cs "\\$\"'`") ∧ Good l
theorem unesc_flat : ∀ l, Unesc.Good l → unesc (Unesc.flat l) = l.map Prod.snd
  | [], _ => rfl
  | (true, c) :: l, h => by unfold Unesc.flat unesc; rw [if_pos ⟨rfl, h.1⟩, unesc_flat l h.2]; rfl
  | (false, c) :: l, h => by
    unfold Unesc.flat
    have ih := unesc_flat l h.2
    cases e : Unesc.flat l with
    | nil => rw [e] at ih; unfold unesc; rw [List.map_cons, ← ih]; rfl
    | cons d r => rw [e] at ih; unfold unesc; rw [if_neg fun q => h.1 q.1 d r e q.2, ih]; rfl
theorem unesc_some : ∀ t, Unesc t (unesc t) := by
  intro t; fun_induction unesc t with
  | case1 => exact ⟨[], trivial, rfl, rfl⟩
  | case2 c => 
    have g : Unesc.Good [(false, c)] := by
      unfold Unesc.Good
      refine ⟨fun _ d r e => ?_, trivial⟩
      rw [show Unesc.flat [] = [] from rfl] at e; cases e
    exact ⟨[(false, c)], g, rfl, rfl⟩
  | case3 c d t h ih => obtain ⟨l, g, e1, e2⟩ := ih; exact ⟨(true, d) :: l, ⟨h.2, g⟩, by rw [h.1, e1]; rfl, by rw [e2]; rfl⟩
  | case4 c d t h ih => obtain ⟨l, g, e1, e2⟩ := ih; exact ⟨(false, c) :: l, ⟨fun a x r e q => h ⟨a, by rw [← e1] at e; cases e; exact q⟩, g⟩, by rw [e1]; rfl, by rw [e2]; rfl⟩
theorem unesc_iff {t u} : Unesc t u ↔ u = unesc t := ⟨fun ⟨l, g, e1, e2⟩ => by rw [e1, e2, unesc_flat l g], fun e => by rw [e]; exact unesc_some t⟩
def oneLine (line : V) (d : List (V × V)) : M (List (V × V)) := do
  let t ← subject line
  onSome (osRx.match_ t) (fun g => return storeBy (fun q => decide (q = orBlankV (group g 1))) (orBlankV (group g 1)) (.str (unesc ((group g 3).getD []))) d) (return d)
def OneLine (line : V) (d : List (V × V)) (s : S) (y : R (List (V × V))) : Prop := Subject line s y fun t => ∀ m, Matched osRx t m → OnSome m (fun g => ∀ u, Unesc ((group g 3).getD []) u → ∀ r, StoreBy (· = orBlankV (group g 1)) d (orBlankV (group g 1)) (.str u) r → y = (.ok r, s)) (y = (.ok d, s))
theorem oneLine_iff {l d w s y} : OneLine l d s y ↔ y = oneLine l d w s := by
  unfold oneLine OneLine; rw [bind_run]; simp only [matched_iff, unesc_iff, storeBy_iff (fun _ => decide_eq_true_iff.symm), forall_eq]
  exact subject_iff fun _ => onSome_iff (fun _ => Iff.rfl) Iff.rfl
def linux : List (V × V) := [(st "NAME", st "Linux"), (st "ID", st "linux"), (st "PRETTY_NAME", st "Linux")]
def parseRelease (n : Nat) (lines : V) : M V := do let d ← forA lines oneLine n linux; fresh (dictV d)
/-- The three defaults, then for each line with a match its name and the value without its quotes and backslashes; the answer is a new dict. -/
def ParseReleaseAt (n : Nat) (lines : V) (w : World) (s : S) (y : R V) : Prop := Got (ForA lines (fun l d s y => OneLine l d s y) n [(st "NAME", st "Linux"), (st "ID", st "linux"), (st "PRETTY_NAME", st "Linux")] w s) y fun d s => Fresh (dictV d) s y fun r s => y = (.ok r, s)
theorem parseRelease_iff {n l w s y} : ParseReleaseAt n l w s y ↔ y = parseRelease n l w s := by
  unfold parseRelease; rw [bind_run]
  refine got_iff (fun _ => forA_iff fun _ _ _ _ => oneLine_iff) fun d s => (fresh_iff (w := w) (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
  rcases fresh (dictV d) w s with ⟨_ | _, _⟩ <;> rfl
theorem parseRelease_settled (l : V) : Settled fun n => parseRelease n l := settled fun _ => le_bind (forA_le fun _ _ => le_refl _) fun _ => le_refl _

/-! ### freedesktop_os_release (:1363-1383) -/
def enc : List (T × V) := [(cs "encoding", st "utf-8")]
/-- One file: what _parse_os_release gives is the cache from then on, also when __exit__ raises. -/
def oneFile (c : String) : M V := do
  let f ← call "open" [st c] enc
  withM (return .none) f fun f => do let r ← call "_parse_os_release" [f]; keep [("_os_release_cache", r)]
def OneFile (c : String) (w : World) (s : S) (y : R V) : Prop := On (w.ask "open" [st c] s [(cs "encoding", st "utf-8")]) y fun f s => WithM (fun s x => x = (.ok .none, s)) f (fun f s x => On (w.ask "_parse_os_release" [f] s) x fun r s => x = (.ok .none, told [("_os_release_cache", r)] s)) w s y
theorem oneFile_iff {c w s y} : OneFile c w s y ↔ y = oneFile c w s := by
  unfold oneFile; rw [bind_run]; exact on_iff fun _ _ => withM_iff (fun _ _ => Iff.rfl) fun _ _ _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl
/-- The class of `OSError(n, text)`, for the numbers of Linux -/
def osClass (n : V) : String × List String := match numOf n with
  | some 1 => ("PermissionError", ["OSError"]) | some 13 => ("PermissionError", ["OSError"]) | some 2 => ("FileNotFoundError", ["OSError"]) | some 3 => ("ProcessLookupError", ["OSError"]) | some 4 => ("InterruptedError", ["OSError"]) | some 10 => ("ChildProcessError", ["OSError"])
  | some 11 => ("BlockingIOError", ["OSError"]) | some 114 => ("BlockingIOError", ["OSError"]) | some 115 => ("BlockingIOError", ["OSError"]) | some 17 => ("FileExistsError", ["OSError"]) | some 20 => ("NotADirectoryError", ["OSError"]) | some 21 => ("IsADirectoryError", ["OSError"])
  | some 32 => ("BrokenPipeError", ["ConnectionError", "OSError"]) | some 108 => ("BrokenPipeError", ["ConnectionError", "OSError"]) | some 103 => ("ConnectionAbortedError", ["ConnectionError", "OSError"]) | some 104 => ("ConnectionResetError", ["ConnectionError", "OSError"])
  | some 111 => ("ConnectionRefusedError", ["ConnectionError", "OSError"]) | some 110 => ("TimeoutError", ["OSError"]) | _ => ("OSError", [])
def unread : T := cs "Unable to read files /etc/os-release, /usr/lib/os-release"
def osError (n : V) (t : T) : M V := do let e ← strN n; raise (builtinX (osClass n).1 (osClass n).2 (cs "[Errno " ++ (e ++ (cs "] " ++ t))))
def files : List String → V → M V
  | [], n => osError n unread
  | c :: l, _ => fun w s => Else (oneFile c w s) ["OSError"] (fun _ s => files l (ofError "errno" .none s) w s) fun _ s => (.ok .none, s)
/-- The files in their order until one is read; the errno of the last OSError is that of the error in the end. The state has it under error.errno. -/
def Files (w : World) (y : R V) : List String → V → S → Prop
  | [], n, s => StrN n w s y fun e s => y = (.error (builtinX (osClass n).1 (osClass n).2 (cs "[Errno " ++ (e ++ (cs "] " ++ cs "Unable to read files /etc/os-release, /usr/lib/os-release")))), s)
  | c :: l, _, s => Tried (OneFile c w s) ["OSError"] y (fun _ s => Files w y l (ofError "errno" .none s) s) fun _ s => y = (.ok .none, s)
theorem files_iff {w y} : ∀ l n s, Files w y l n s ↔ y = files l n w s
  | [], n, s => by unfold Files files osError; rw [bind_run]; exact strN_iff fun _ _ => Iff.rfl
  | c :: l, n, s => tried_iff (fun _ => oneFile_iff) (fun _ _ => files_iff l _ _) fun _ _ => Iff.rfl
/-- `d.copy()`: a new dict with the pairs of d; an object is asked. -/
def copyOf (d : V) : M V := onSome (refOf d) (fun _ => do let l ← heldAs pairsOf d; fresh (dictV l)) (method "copy" d [])
def CopyOf (d : V) (w : World) (s : S) (y : R V) : Prop := OnSome (refOf d) (fun _ => HeldAs pairsOf d s y fun l => Fresh (dictV l) s y fun r s => y = (.ok r, s)) (Method "copy" d [] [] w s y)
theorem copyOf_iff {d w s y} : CopyOf d w s y ↔ y = copyOf d w s := onSome_iff (fun _ => by
    rw [bind_run]
    refine heldAs_iff fun l => (fresh_iff (w := w) (k := fun r s => (.ok r, s)) fun _ _ => Iff.rfl).trans (iff_of_eq (congrArg (y = ·) ?_))
    rcases fresh (dictV l) w s with ⟨_ | _, _⟩ <;> rfl) method_iff
def osRelease : M V := do
  let c ← glob "_os_release_cache"
  let _ ← (if c = .none then files ["/etc/os-release", "/usr/lib/os-release"] .none else return .none)
  let c ← glob "_os_release_cache"
  copyOf c
def OsReleaseAt (w : World) (s : S) (y : R V) : Prop := Glob s "_os_release_cache" y fun c => Got (fun z => (c = .none → Files w z ["/etc/os-release", "/usr/lib/os-release"] .none s) ∧ (¬c = .none → z = (.ok .none, s))) y fun _ s => Glob s "_os_release_cache" y fun c => CopyOf c w s y
theorem osRelease_iff {w s y} : OsReleaseAt w s y ↔ y = osRelease w s := by
  unfold osRelease; simp only [bind_run]; exact glob_iff fun _ => got_iff (fun _ => by rw [ite_run]; exact if_iff (files_iff _ _ _) Iff.rfl) fun _ _ => glob_iff fun _ => copyOf_iff
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
