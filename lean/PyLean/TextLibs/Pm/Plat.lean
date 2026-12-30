import PyLean.TextLibs.Pm.Win

/-! Lib/platform.py: uname, _sys_version, platform, _parse_os_release and freedesktop_os_release -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### uname (:923-1010) -/
/-- The local variables system, node, release, version and machine -/
structure U where
  s : V
  n : V
  r : V
  v : V
  m : V
def quads (v : V) : M (V × V × V × V) := do let l ← unpack 4 v; match l with | [a, b, c, d] => return (a, b, c, d) | _ => raise badShape
/-- `a, b, c, d = v` -/
def Unpack4 {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : V → V → V → V → S → Prop) : Prop := Got (UnpackAt 4 v w s) y fun l s => (∀ a b c d, l = [a, b, c, d] → K a b c d s) ∧ ((∀ a b c d, l ≠ [a, b, c, d]) → y = (.error badShape, s))
theorem unpack4_iff {β : Type} {v w s} {y : R β} {K : V → V → V → V → S → Prop} {k : V × V × V × V → S → R β} (h : ∀ a b c d s, K a b c d s ↔ y = k (a, b, c, d) s) : Unpack4 v w s y K ↔ y = Then (quads v w s) k := by
  unfold quads; rw [bind_run, then_then]
  refine got_iff (fun _ => unpack_iff) fun l s => ?_
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.nil => exact ⟨fun q => (h a b c d s).1 (q.1 a b c d rfl), fun q => ⟨fun _ _ _ _ e => (by cases e; exact (h a b c d s).2 q), fun n => absurd rfl (n a b c d)⟩⟩
  all_goals exact ⟨fun q => q.2 fun _ _ _ _ e => (by cases e), fun q => ⟨fun _ _ _ _ e => (by cases e), fun _ => q⟩⟩
def fives (v : V) : M U := do let l ← unpack 5 v; match l with | [a, b, c, d, e] => return ⟨a, b, c, d, e⟩ | _ => raise badShape
def Unpack5 {β : Type} (v : V) (w : World) (s : S) (y : R β) (K : U → S → Prop) : Prop := Got (UnpackAt 5 v w s) y fun l s => (∀ a b c d e, l = [a, b, c, d, e] → K ⟨a, b, c, d, e⟩ s) ∧ ((∀ a b c d e, l ≠ [a, b, c, d, e]) → y = (.error badShape, s))
theorem unpack5_iff {β : Type} {v w s} {y : R β} {K : U → S → Prop} {k : U → S → R β} (h : ∀ u s, K u s ↔ y = k u s) : Unpack5 v w s y K ↔ y = Then (fives v w s) k := by
  unfold fives; rw [bind_run, then_then]
  refine got_iff (fun _ => unpack_iff) fun l s => ?_
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, t⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.nil => exact ⟨fun q => (h _ s).1 (q.1 a b c d e rfl), fun q => ⟨fun _ _ _ _ _ e => (by cases e; exact (h _ s).2 q), fun n => absurd rfl (n a b c d e)⟩⟩
  all_goals exact ⟨fun q => q.2 fun _ _ _ _ _ e => (by cases e), fun q => ⟨fun _ _ _ _ _ e => (by cases e), fun _ => q⟩⟩
def firstInfos : M (U × V) := tryX (do let g ← call "os.uname"; let u ← fives g; return (u, g)) ["AttributeError"] fun _ => do
  let p ← glob "sys.platform"
  let n ← call "_node"
  return (⟨p, n, st "", st "", st ""⟩, Dt.tupleV [])
def FirstInfos (w : World) (s : S) (y : R (U × V)) : Prop := Tried (fun z => On (w.ask "os.uname" [] s) z fun g s => Unpack5 g w s z fun u s => z = (.ok (u, g), s)) ["AttributeError"] y
  (fun _ s => Glob s "sys.platform" y fun p => On (w.ask "_node" [] s) y fun n s => y = (.ok (⟨p, n, st "", st "", st ""⟩, Dt.tupleV []), s)) fun r s => y = (.ok r, s)
theorem firstInfos_iff {w s y} : FirstInfos w s y ↔ y = firstInfos w s := by
  unfold firstInfos; rw [try_run]
  exact tried_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => unpack5_iff fun _ _ => Iff.rfl) (fun _ _ => by simp only [bind_run]; exact glob_iff fun _ => on_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- `any(v)`: the members up to the first true one -/
def anyT : List V → M Bool | [] => return false | x :: l => ifV x (return true) (anyT l)
def AnyT (w : World) (y : R Bool) : List V → S → Prop | [], s => y = (.ok false, s) | x :: l, s => IfV x w s y (fun s => y = (.ok true, s)) fun s => AnyT w y l s
theorem anyT_iff {w y} : ∀ l s, AnyT w y l s ↔ y = anyT l w s | [], _ => Iff.rfl | _ :: l, _ => ifV_iff (fun _ => Iff.rfl) fun s => anyT_iff l s
def anyNext (it : V) : Nat → M Bool
  | 0 => raise fuelX
  | n + 1 => fun w s => Else (w.ask "next" [it] s) ["StopIteration"] (fun _ s => (.ok false, s)) fun x s => ifV x (return true) (anyNext it n) w s
def AnyNext (it : V) (w : World) (y : R Bool) : Nat → S → Prop
  | 0, s => y = (.error fuelX, s)
  | n + 1, s => Or (w.ask "next" [it] s) ["StopIteration"] y (fun _ s => y = (.ok false, s)) fun x s => IfV x w s y (fun s => y = (.ok true, s)) fun s => AnyNext it w y n s
theorem anyNext_iff {it w y} : ∀ n s, AnyNext it w y n s ↔ y = anyNext it n w s
  | 0, _ => Iff.rfl
  | n + 1, s => or_iff (g := fun _ s => (.ok false, s)) (fun _ _ => Iff.rfl) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun s => anyNext_iff n s
theorem anyNext_le {it} : ∀ n, Le (anyNext it n) (anyNext it (n + 1))
  | 0 => le_none _
  | n + 1 => le_else (p := call "next" [it]) (p' := call "next" [it]) (by decide) (le_refl _) (fun _ => le_refl _) fun _ => le_ifV (le_refl _) (anyNext_le n)
def anyOf (n : Nat) (v : V) : M Bool := onSome (seqOf v) anyT (if known v = true then raise (noIter v) else do let it ← call "iter" [v]; anyNext it n)
def AnyOf (n : Nat) (v : V) (w : World) (s : S) (y : R Bool) : Prop := OnSome (seqOf v) (fun l => AnyT w y l s) ((known v = true → y = (.error (noIter v), s)) ∧ (¬known v = true → On (w.ask "iter" [v] s) y fun it s => AnyNext it w y n s))
theorem anyOf_iff {n v w s y} : AnyOf n v w s y ↔ y = anyOf n v w s := onSome_iff (fun _ => anyT_iff _ _) (by rw [ite_run]; exact if_iff Iff.rfl (by rw [bind_run]; exact on_iff fun _ _ => anyNext_iff _ _))
def onWin32 (u : U) : M U := do
  let e ← cmpM .eq u.s (st "win32")
  ifV e (do
    let g ← call "win32_ver"
    let q ← quads g
    let m ← ifV u.m (return u.m) (call "_get_machine_win32")
    return { u with r := q.1, v := q.2.1, m := m }) (return u)
def OnWin32 (u : U) (w : World) (s : S) (y : R U) : Prop := Got (CmpAt .eq u.s (st "win32") w s) y fun e s => IfV e w s y (fun s => On (w.ask "win32_ver" [] s) y fun g s => Unpack4 g w s y fun r v _ _ s =>
  Got (fun z => IfV u.m w s z (fun s => z = (.ok u.m, s)) fun s => z = w.ask "_get_machine_win32" [] s) y fun m s => y = (.ok ⟨u.s, u.n, r, v, m⟩, s)) fun s => y = (.ok u, s)
theorem onWin32_iff {u w s y} : OnWin32 u w s y ↔ y = onWin32 u w s := by
  unfold onWin32; rw [bind_run]
  exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by simp only [bind_run]; exact on_iff fun _ _ => unpack4_iff fun _ _ _ _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- `system == 'Microsoft' and release == 'Windows'` as a condition: a first part that is not true is not asked for its truth a second time. -/
def isVista (s r : V) : M V := do let e ← cmpM .eq s (st "Microsoft"); ifV e (cmpM .eq r (st "Windows")) (return .bool false)
def IsVista (s' r : V) (w : World) (s : S) (y : R V) : Prop := Got (CmpAt .eq s' (st "Microsoft") w s) y fun e s => IfV e w s y (fun s => CmpAt .eq r (st "Windows") w s y) fun s => y = (.ok (.bool false), s)
theorem isVista_iff {a b w s y} : IsVista a b w s y ↔ y = isVista a b w s := by unfold isVista; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => cmp_iff) fun _ => Iff.rfl
def byVer (u : U) : M U := do
  let b ← ifV u.r (return u.v) (return .bool false)
  ifV b (return u) do
    let g ← call "_syscmd_ver" [u.s]
    let q ← unpack3 g
    let e ← cmpM .eq q.1 (st "Microsoft Windows")
    ifV e (return ⟨st "Windows", u.n, q.2.1, q.2.2, u.m⟩) do
      let i ← isVista q.1 q.2.1
      ifV i (do
        let h ← sliceD q.2.2 "[:3]" "slice(None, 3, None)" fun l => l.take 3
        let six ← cmpM .eq (st "6.0") h
        ifV six (return ⟨st "Windows", u.n, st "Vista", q.2.2, u.m⟩) (return ⟨st "Windows", u.n, st "", q.2.2, u.m⟩)) (return ⟨q.1, u.n, q.2.1, q.2.2, u.m⟩)
def ByVer (u : U) (w : World) (s : S) (y : R U) : Prop := Got (fun z => IfV u.r w s z (fun s => z = (.ok u.v, s)) fun s => z = (.ok (.bool false), s)) y fun b s => IfV b w s y (fun s => y = (.ok u, s)) fun s => On (w.ask "_syscmd_ver" [u.s] s) y fun g s => Unpack3 g w s y fun a r v s =>
  Got (CmpAt .eq a (st "Microsoft Windows") w s) y fun e s => IfV e w s y (fun s => y = (.ok ⟨st "Windows", u.n, r, v, u.m⟩, s)) fun s => Got (IsVista a r w s) y fun i s => IfV i w s y (fun s => Got (SliceD v "[:3]" "slice(None, 3, None)" (fun l => l.take 3) w s) y fun h s =>
    Got (CmpAt .eq (st "6.0") h w s) y fun six s => IfV six w s y (fun s => y = (.ok ⟨st "Windows", u.n, st "Vista", v, u.m⟩, s)) fun s => y = (.ok ⟨st "Windows", u.n, st "", v, u.m⟩, s)) fun s => y = (.ok ⟨a, u.n, r, v, u.m⟩, s)
theorem byVer_iff {u w s y} : ByVer u w s y ↔ y = byVer u w s := by
  unfold byVer; rw [bind_run]
  refine got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  simp only [bind_run]
  refine on_iff fun _ _ => unpack3_iff fun _ _ _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => ?_
  rw [bind_run]
  refine got_iff (fun _ => isVista_iff) fun _ _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
  simp only [bind_run]
  exact got_iff (fun _ => sliceD_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def bits (u : U) : M U := do
  let i ← Xs.inM u.s (Dt.tupleV [st "win32", st "win16"])
  ifV i (do
    let v ← (ifV u.v (return u.v) (do let e ← cmpM .eq u.s (st "win32"); ifV e (return st "32bit") (return st "16bit")) : M V)
    return ⟨st "Windows", u.n, u.r, v, u.m⟩) (return u)
def Bits (u : U) (w : World) (s : S) (y : R U) : Prop := Got (Xs.InAt u.s (Dt.tupleV [st "win32", st "win16"]) w s) y fun i s => IfV i w s y (fun s => Got (fun z => IfV u.v w s z (fun s => z = (.ok u.v, s)) fun s => Got (CmpAt .eq u.s (st "win32") w s) z fun e s =>
  IfV e w s z (fun s => z = (.ok (st "32bit"), s)) fun s => z = (.ok (st "16bit"), s)) y fun v s => y = (.ok ⟨st "Windows", u.n, u.r, v, u.m⟩, s)) fun s => y = (.ok u, s)
theorem bits_iff {u w s y} : Bits u w s y ↔ y = bits u w s := by
  unfold bits; rw [bind_run]
  exact got_iff (fun _ => Xs.in_iff) fun _ _ => ifV_iff (fun _ => by
    rw [bind_run]; exact got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => by rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ => Iff.rfl
/-- What is done when os.uname() has given nothing: win32_ver, `ver` and the number of bits -/
def guess (u : U) : M U := do let u ← onWin32 u; let u ← byVer u; bits u
def Guess (u : U) (w : World) (s : S) (y : R U) : Prop := Got (OnWin32 u w s) y fun u s => Got (ByVer u w s) y fun u s => Bits u w s y
theorem guess_iff {u w s y} : Guess u w s y ↔ y = guess u w s := by unfold guess; simp only [bind_run]; exact got_iff (fun _ => onWin32_iff) fun _ _ => got_iff (fun _ => byVer_iff) fun _ _ => bits_iff
def vms (u : U) : M U := do
  let e ← cmpM .eq u.s (st "OpenVMS")
  ifV e (do let b ← (ifV u.r (cmpM .eq u.r (st "0")) (return .bool true) : M V); ifV b (return ⟨u.s, u.n, u.v, st "", u.m⟩) (return u)) (return u)
def Vms (u : U) (w : World) (s : S) (y : R U) : Prop := Got (CmpAt .eq u.s (st "OpenVMS") w s) y fun e s => IfV e w s y (fun s => Got (fun z => IfV u.r w s z (fun s => CmpAt .eq u.r (st "0") w s z) fun s => z = (.ok (.bool true), s)) y fun b s =>
  IfV b w s y (fun s => y = (.ok ⟨u.s, u.n, u.v, st "", u.m⟩, s)) fun s => y = (.ok u, s)) fun s => y = (.ok u, s)
theorem vms_iff {u w s y} : Vms u w s y ↔ y = vms u w s := by
  unfold vms; rw [bind_run]; exact got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => ifV_iff (fun _ => cmp_iff) fun _ => Iff.rfl) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl
def vista (u : U) : M U := do let i ← isVista u.s u.r; ifV i (return ⟨st "Windows", u.n, st "Vista", u.v, u.m⟩) (return u)
def Vista (u : U) (w : World) (s : S) (y : R U) : Prop := Got (IsVista u.s u.r w s) y fun i s => IfV i w s y (fun s => y = (.ok ⟨st "Windows", u.n, st "Vista", u.v, u.m⟩, s)) fun s => y = (.ok u, s)
theorem vista_iff {u w s y} : Vista u w s y ↔ y = vista u w s := by unfold vista; rw [bind_run]; exact got_iff (fun _ => isVista_iff) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl
def android (u : U) : M U := do let p ← glob "sys.platform"; if p = st "android" then do let a ← call "android_ver"; let r ← method ".release" a []; return ⟨st "Android", u.n, r, u.v, u.m⟩ else return u
def Android (u : U) (w : World) (s : S) (y : R U) : Prop := Glob s "sys.platform" y fun p => (p = st "android" → On (w.ask "android_ver" [] s) y fun a s => Got (Method ".release" a [] [] w s) y fun r s => y = (.ok ⟨st "Android", u.n, r, u.v, u.m⟩, s)) ∧ (¬p = st "android" → y = (.ok u, s))
theorem android_iff {u w s y} : Android u w s y ↔ y = android u w s := by
  unfold android; rw [bind_run]; exact glob_iff fun _ => by rw [ite_run]; exact if_iff (by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => method_iff) fun _ _ => Iff.rfl) Iff.rfl
def ios (u : U) : M U := do let p ← glob "sys.platform"; if p = st "ios" then do let g ← call "ios_ver"; let q ← quads g; return ⟨q.1, u.n, q.2.1, u.v, u.m⟩ else return u
def Ios (u : U) (w : World) (s : S) (y : R U) : Prop := Glob s "sys.platform" y fun p => (p = st "ios" → On (w.ask "ios_ver" [] s) y fun g s => Unpack4 g w s y fun a r _ _ s => y = (.ok ⟨a, u.n, r, u.v, u.m⟩, s)) ∧ (¬p = st "ios" → y = (.ok u, s))
theorem ios_iff {u w s y} : Ios u w s y ↔ y = ios u w s := by
  unfold ios; rw [bind_run]; exact glob_iff fun _ => by rw [ite_run]; exact if_iff (by simp only [bind_run]; exact on_iff fun _ _ => unpack4_iff fun _ _ _ _ _ => Iff.rfl) Iff.rfl
/-- `*map(_unknown_as_blank, vals)`: a StopIteration of a call ends the arguments. -/
def blanks : List V → List V → M (List V)
  | [], a => return a
  | v :: l, a => fun w s => Else (w.ask "_unknown_as_blank" [v] s) ["StopIteration"] (fun _ s => (.ok a, s)) fun b s => blanks l (a ++ [b]) w s
def Blanks (w : World) (y : R (List V)) : List V → List V → S → Prop
  | [], a, s => y = (.ok a, s)
  | v :: l, a, s => Or (w.ask "_unknown_as_blank" [v] s) ["StopIteration"] y (fun _ s => y = (.ok a, s)) fun b s => Blanks w y l (a ++ [b]) s
theorem blanks_iff {w y} : ∀ l a s, Blanks w y l a s ↔ y = blanks l a w s
  | [], _, _ => Iff.rfl
  | _ :: l, a, _ => or_iff (g := fun _ s => (.ok a, s)) (fun _ _ => Iff.rfl) fun _ _ => blanks_iff l _ _
def finish (u : U) : M V := do
  let u ← vms u; let u ← vista u; let u ← android u; let u ← ios u
  let l ← blanks [u.s, u.n, u.r, u.v, u.m] []
  let _ ← record "uname_result_base" unameFields l .none
  let r ← fresh (unameV l none)
  let _ ← keep [("_uname_cache", r)]
  return r
def Finish (u : U) (w : World) (s : S) (y : R V) : Prop := Got (Vms u w s) y fun u s => Got (Vista u w s) y fun u s => Got (Android u w s) y fun u s => Got (Ios u w s) y fun u s => Got (fun z => Blanks w z [u.s, u.n, u.r, u.v, u.m] [] s) y fun l s =>
  Got (Record "uname_result_base" ["system", "node", "release", "version", "machine"] l .none s) y fun _ s => Fresh (unameV l none) s y fun r s => y = (.ok r, told [("_uname_cache", r)] s)
theorem finish_iff' {u w s y} : Finish u w s y ↔ y = finish u w s := by
  unfold finish; simp only [bind_run]
  exact got_iff (fun _ => vms_iff) fun _ _ => got_iff (fun _ => vista_iff) fun _ _ => got_iff (fun _ => android_iff) fun _ _ => got_iff (fun _ => ios_iff) fun _ _ => got_iff (fun _ => blanks_iff _ _ _) fun _ _ => got_iff (fun _ => record_iff) fun _ _ => fresh_iff fun _ _ => Iff.rfl
def uname (n : Nat) : M V := do
  let c ← glob "_uname_cache"
  if c ≠ .none then return c else do
    let q ← firstInfos
    let b ← anyOf n q.2
    let u ← (if b = true then return q.1 else guess q.1)
    finish u
/-- The cache when it is not None. Else the five of os.uname(), or without one sys.platform, _node() and three empty texts; when no member is true the other sources are asked; then the rules for one system each; the new uname_result, whose processor is not looked for, is the cache and the answer. -/
def UnameAt (n : Nat) (w : World) (s : S) (y : R V) : Prop := Glob s "_uname_cache" y fun c => (c ≠ .none → y = (.ok c, s)) ∧ (¬c ≠ .none → Got (FirstInfos w s) y fun q s => Got (AnyOf n q.2 w s) y fun b s =>
  Got (fun z => (b = true → z = (.ok q.1, s)) ∧ (¬b = true → Guess q.1 w s z)) y fun u s => Finish u w s y)
theorem uname_iff {n w s y} : UnameAt n w s y ↔ y = uname n w s := by
  unfold uname; rw [bind_run]
  exact glob_iff fun _ => by
    rw [ite_run]
    exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => firstInfos_iff) fun _ _ => got_iff (fun _ => anyOf_iff) fun _ _ => got_iff (fun _ => by rw [ite_run]; exact if_iff Iff.rfl guess_iff) fun _ _ => finish_iff')
theorem uname_settled : Settled uname := settled fun _ => le_glob fun _ => le_ite (le_refl _) (le_bind (le_refl _) fun q => le_bind (by unfold anyOf; exact le_onSome (fun _ => le_refl _) (le_ite (le_refl _) (le_bind (le_refl _) fun _ => anyNext_le _))) fun _ => le_refl _)
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
