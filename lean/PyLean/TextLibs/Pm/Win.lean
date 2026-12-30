import PyLean.TextLibs.Pm.Rx

/-! Lib/platform.py: _syscmd_ver, _wmi_query, _win32_ver and win32_ver -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Os
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Xs
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Po
open PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sv

/-! ### _syscmd_ver (:281-332) -/
/-- `(?:([\w ]+) ([\w.]+) .*\[.* ([\d.]+)\])` -/
def verRx : Rx := .all [.grp 1 (.plus fun c => wordU c || c == 32), .one 32, .grp 2 (.plus fun c => wordU c || c == 46), .one 32, .star dotC, .one 91, .star dotC, .one 32, .grp 3 (.plus fun c => digitU c || c == 46), .one 93]
def verKw : List (T × V) := [(cs "stdin", cls "subprocess.DEVNULL"), (cs "stderr", cls "subprocess.DEVNULL"), (cs "text", .bool true), (cs "encoding", st "locale"), (cs "shell", .bool true)]
/-- The first of the commands that does not fail with one of the two errors -/
def tryCmds : List V → M (Option V)
  | [] => return none
  | c :: l => fun w s => Else (w.ask "subprocess.check_output" [c] s verKw) ["OSError", "CalledProcessError"] (fun _ s => tryCmds l w s) fun v s => (.ok (some v), s)
def TryCmds {β : Type} (w : World) (y : R β) (K : Option V → S → Prop) : List V → S → Prop
  | [], s => K none s
  | c :: l, s => Or (w.ask "subprocess.check_output" [c] s [(cs "stdin", cls "subprocess.DEVNULL"), (cs "stderr", cls "subprocess.DEVNULL"), (cs "text", .bool true), (cs "encoding", st "locale"), (cs "shell", .bool true)]) ["OSError", "CalledProcessError"] y
      (fun _ s => TryCmds w y K l s) fun v s => K (some v) s
theorem tryCmds_iff {β : Type} {w} {y : R β} {K : Option V → S → Prop} {k : Option V → S → R β} (h : ∀ o s, K o s ↔ y = k o s) : ∀ l s, TryCmds w y K l s ↔ y = Then (tryCmds l w s) k
  | [], _ => h _ _
  | c :: l, s => by
    refine (or_iff (fun _ s => tryCmds_iff h l s) fun a s => h (some a) s).trans (iff_of_eq (congrArg (y = ·) ?_))
    show _ = Then (Else (w.ask "subprocess.check_output" [c] s verKw) _ (fun _ s => tryCmds l w s) _) k
    unfold verKw
    rcases w.ask "subprocess.check_output" [c] s _ with ⟨e | a, s⟩
    · show _ = Then (Else _ _ _ _) k; unfold Else; dsimp only; split <;> rfl
    · rfl
def dropDot (t : T) : T := if t.getLast? = some 46 then t.dropLast else t
/-- A text without its last character, when this is a dot -/
def DropDot (t u : T) : Prop := (∀ a, t = a ++ [46] → u = a) ∧ ((∀ a, t ≠ a ++ [46]) → u = t)
theorem dropDot_iff {t u} : DropDot t u ↔ u = dropDot t := by
  unfold DropDot dropDot
  by_cases h : t.getLast? = some 46
  · obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.1 h
    rw [if_pos h, List.dropLast_concat]
    exact ⟨fun q => q.1 a rfl, fun q => ⟨fun b e => by rw [q]; exact List.append_cancel_right e, fun n => absurd rfl (n a)⟩⟩
  · rw [if_neg h]
    exact ⟨fun q => q.2 fun a e => h (by rw [e]; simp), fun q => ⟨fun a e => absurd (by rw [e]; simp) h, fun _ => q⟩⟩
def platforms3 : V := Dt.tupleV [st "win32", st "win16", st "dos"]
/-- The output of a command, stripped and matched -/
def verOf (info old : V) : M V := do
  let info ← stripE info
  let t ← subject info
  onSome (verRx.match_ t) (fun g => do
    let v ← call "_norm_version" [.str (dropDot ((group g 3).getD []))]
    return trio (groupV g 1) (.str (dropDot ((group g 2).getD []))) v) (return old)
def VerOf (info old : V) (w : World) (s : S) (y : R V) : Prop := Got (StripE info w s) y fun info s => Subject info s y fun t => ∀ m, Matched verRx t m → OnSome m (fun g => ∀ r, DropDot ((group g 2).getD []) r → ∀ v, DropDot ((group g 3).getD []) v →
  On (w.ask "_norm_version" [.str v] s) y fun v s => y = (.ok (trio (groupV g 1) (.str r) v), s)) (y = (.ok old, s))
theorem verOf_iff {i o w s y} : VerOf i o w s y ↔ y = verOf i o w s := by
  unfold verOf VerOf; simp only [bind_run, matched_iff, dropDot_iff, forall_eq]
  exact got_iff (fun _ => stripE_iff) fun _ _ => subject_iff fun _ => onSome_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => Iff.rfl) Iff.rfl
def syscmdVer (system release version supported : O) : M V := do
  let old := trio (dflt system (st "")) (dflt release (st "")) (dflt version (st ""))
  let p ← glob "sys.platform"
  let i ← Xs.inM p (dflt supported platforms3)
  ifV i (do
    let _ ← call "import" [st "subprocess"]
    let o ← tryCmds [st "ver", st "command /c ver", st "cmd /c ver"]
    onSome o (fun info => verOf info old) (return old)) (return old)
/-- The output of the first command that does not fail is stripped and matched; the three groups are the system, the release and the version, the last two without one dot at the end, and the version through _norm_version. In all other cases the three that are given come back. -/
def SyscmdVerAt (system release version supported : O) (w : World) (s : S) (y : R V) : Prop := ∀ a, Arg system (st "") a → ∀ b, Arg release (st "") b → ∀ c, Arg version (st "") c → ∀ d, Arg supported (Dt.tupleV [st "win32", st "win16", st "dos"]) d →
  Glob s "sys.platform" y fun p => Got (Xs.InAt p d w s) y fun i s => IfV i w s y (fun s => On (w.ask "import" [st "subprocess"] s) y fun _ s => TryCmds w y (fun o s => OnSome o (fun info => VerOf info (trio a b c) w s y) (y = (.ok (trio a b c), s)))
    [st "ver", st "command /c ver", st "cmd /c ver"] s) fun s => y = (.ok (trio a b c), s)
theorem syscmdVer_iff {a b c d w s y} : SyscmdVerAt a b c d w s y ↔ y = syscmdVer a b c d w s := by
  unfold SyscmdVerAt syscmdVer; simp only [arg_all, bind_run]
  exact glob_iff fun _ => got_iff (fun _ => Xs.in_iff) fun _ _ => ifV_iff (fun _ => by
    simp only [bind_run]
    exact on_iff fun _ s => tryCmds_iff (w := w) (k := fun o s => onSome o (fun info => verOf info (trio (dflt a (st "")) (dflt b (st "")) (dflt c (st "")))) (return trio (dflt a (st "")) (dflt b (st "")) (dflt c (st ""))) w s) (fun o s => onSome_iff (fun _ => verOf_iff) Iff.rfl) _ s) fun _ => Iff.rfl

/-! ### _wmi_query (:335-353) -/
def noWmi : X := builtinX "OSError" [] (cs "not supported")
def tables : List (String × String) := [("OS", "Win32_OperatingSystem"), ("CPU", "Win32_Processor")]
/-- `.split("\0")` of what exec_query gives: a text; None and a number have no such method, bytes want bytes. -/
def nulParts (d : V) : M (List T) := fun w s => (onSome (textIn d s) (fun t => return Dt.Pd.splitS [0] t.length t) (if (rawOf d).isSome = true then raise (typeX (cs "a bytes-like object is required, not 'str'")) else if known d = true then raise (attrX d "split") else raise badShape) : M (List T)) w s
def NulParts (d : V) (s : S) (y : R (List T)) : Prop := OnSome (textIn d s) (fun t => ∀ l, Dt.Pd.Split [0] t l → y = (.ok l, s)) (((rawOf d).isSome = true → y = (.error (typeX (cs "a bytes-like object is required, not 'str'")), s)) ∧ (¬(rawOf d).isSome = true →
  (known d = true → y = (.error (attrX d "split"), s)) ∧ (¬known d = true → y = (.error badShape, s))))
theorem nulParts_iff {d w s y} : NulParts d s y ↔ y = nulParts d w s := by
  unfold nulParts
  refine onSome_iff (fun t => ?_) (by simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl))
  simp only [Dt.Pd.splitS_iff (by decide : ([0] : T) ≠ []) _ t (Nat.le_refl _), forall_eq]; exact Iff.rfl
/-- `i.partition("=")`, without the middle -/
def cutEq (t : T) : T × T := (t.takeWhile (· != 61), (t.dropWhile (· != 61)).drop 1)
def CutEq (t : T) (x : T × T) : Prop := 61 ∉ x.1 ∧ (t = x.1 ++ 61 :: x.2 ∨ (t = x.1 ∧ x.2 = []))
theorem cutEq_iff {t x} : CutEq t x ↔ x = cutEq t := by
  have run : ∀ (a r : T), 61 ∉ a → (a ++ 61 :: r).takeWhile (· != 61) = a ∧ (a ++ 61 :: r).dropWhile (· != 61) = 61 :: r := by
    intro a r; induction a with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons c a ih =>
      intro n; have n1 : c ≠ 61 := fun e => n (by rw [e]; simp)
      have n2 : 61 ∉ a := fun e => n (List.mem_cons_of_mem _ e)
      have h : (c != 61) = true := by simpa using n1
      obtain ⟨i, j⟩ := ih n2
      exact ⟨by rw [List.cons_append, List.takeWhile_cons, if_pos h, i], by rw [List.cons_append, List.dropWhile_cons, if_pos h, j]⟩
  have no : ∀ a : T, 61 ∉ a → a.takeWhile (· != 61) = a ∧ a.dropWhile (· != 61) = [] := by
    intro a; induction a with
    | nil => intro _; exact ⟨rfl, rfl⟩
    | cons c a ih =>
      intro n; have n1 : c ≠ 61 := fun e => n (by rw [e]; simp)
      have n2 : 61 ∉ a := fun e => n (List.mem_cons_of_mem _ e)
      have h : (c != 61) = true := by simpa using n1
      obtain ⟨i, j⟩ := ih n2
      exact ⟨by rw [List.takeWhile_cons, if_pos h, i], by rw [List.dropWhile_cons, if_pos h, j]⟩
  have ex : ∀ l : T, 61 ∈ l → ∃ u r, l = u ++ 61 :: r ∧ 61 ∉ u := by
    intro l; induction l with
    | nil => intro h; cases h
    | cons c l ih =>
      intro h
      by_cases e : c = 61
      · exact ⟨[], l, by rw [e]; rfl, by simp⟩
      · obtain ⟨u, r, e1, e2⟩ := ih ((List.mem_cons.1 h).resolve_left (Ne.symm e))
        exact ⟨c :: u, r, by rw [e1]; rfl, fun q => (List.mem_cons.1 q).elim (fun h => e h.symm) e2⟩
  obtain ⟨a, b⟩ := x
  constructor
  · rintro ⟨n, h | ⟨h, e⟩⟩
    · dsimp only at h n; rw [h]; unfold cutEq; rw [(run a b n).1, (run a b n).2]; rfl
    · dsimp only at h n e; rw [h, e]; unfold cutEq; rw [(no a n).1, (no a n).2]; rfl
  · intro h
    by_cases m : 61 ∈ t
    · obtain ⟨u, r, rfl, n⟩ := ex t m
      rw [cutEq, (run u r n).1, (run u r n).2] at h; cases h; exact ⟨n, .inl rfl⟩
    · rw [cutEq, (no t m).1, (no t m).2] at h; cases h; exact ⟨m, .inr ⟨rfl, rfl⟩⟩
/-- `{i[0]: i[2] for i in ...}`: a name that comes twice keeps its place and has its last value. -/
def dataOf : List T → List (V × V) → List (V × V)
  | [], d => d
  | t :: l, d => dataOf l (storeBy (fun q => decide (q = .str (cutEq t).1)) (.str (cutEq t).1) (.str (cutEq t).2) d)
def DataOf : List T → List (V × V) → List (V × V) → Prop
  | [], d, r => r = d
  | t :: l, d, r => ∀ x, CutEq t x → ∀ d', StoreBy (· = .str x.1) d (.str x.1) (.str x.2) d' → DataOf l d' r
theorem dataOf_iff : ∀ {l d r}, DataOf l d r ↔ r = dataOf l d
  | [], _, _ => Iff.rfl
  | t :: l, d, r => by
    unfold DataOf dataOf
    simp only [cutEq_iff, forall_eq, storeBy_iff (fun _ => decide_eq_true_iff.symm), dataOf_iff]
/-- The generator `(dict_data[k] for k in keys)`, which has looked at no key yet -/
def genV (d : List (V × V)) (keys : List V) : V := V.list [cls "generator", dictV d, V.list keys]
def wmiText (t : T) (cols : T) : V := .str (cs "SELECT " ++ (cols ++ (cs " FROM " ++ t)))
def wmiQuery (table : V) (keys : List V) : M V := do
  let g ← glob "_wmi"
  ifV g (do
    let _ ← hashK table
    let t ← (fun w s => (if keyText s table = st "OS" then return cs "Win32_OperatingSystem" else if keyText s table = st "CPU" then return cs "Win32_Processor" else noKey table : M T) w s)
    let l ← tryX (do
      let g ← glob "_wmi"
      if known g = true then raise (attrX g "exec_query") else do
        let c ← joinS (cs ",") 0 keys []
        let d ← call "exec_query" [g, wmiText t c]
        nulParts d) ["OSError"] fun _ => do let _ ← keep [("_wmi", .none)]; raise noWmi
    return genV (dataOf l []) keys) (raise noWmi)
/-- An OSError of the query makes _wmi None for all later calls. No key is looked up before the generator is asked for it. -/
def WmiQueryAt (table : V) (keys : List V) (w : World) (s : S) (y : R V) : Prop := Glob s "_wmi" y fun g => IfV g w s y (fun s => Got (HashK table w s) y fun _ s =>
  Got (fun z : R T => (keyText s table = st "OS" → z = (.ok (cs "Win32_OperatingSystem"), s)) ∧ (¬keyText s table = st "OS" → (keyText s table = st "CPU" → z = (.ok (cs "Win32_Processor"), s)) ∧ (¬keyText s table = st "CPU" → NoKey table s z))) y fun t s =>
  Got (fun z : R (List T) => Tried (fun x => Glob s "_wmi" x fun g => (known g = true → x = (.error (attrX g "exec_query"), s)) ∧ (¬known g = true → Got (JoinS (cs ",") s · 0 keys []) x fun c s =>
    On (w.ask "exec_query" [g, .str (cs "SELECT " ++ (c ++ (cs " FROM " ++ t)))] s) x fun d s => NulParts d s x)) ["OSError"] z (fun _ s => z = (.error noWmi, told [("_wmi", .none)] s)) fun l s => z = (.ok l, s)) y fun l s =>
  ∀ d, DataOf l [] d → y = (.ok (genV d keys), s)) fun s => y = (.error noWmi, s)
theorem wmiQuery_iff {t k w s y} : WmiQueryAt t k w s y ↔ y = wmiQuery t k w s := by
  unfold wmiQuery; rw [bind_run]
  refine glob_iff fun _ => ifV_iff (fun _ => ?_) fun _ => Iff.rfl
  simp only [bind_run]
  exact got_iff (fun _ => hashK_iff) fun _ _ => got_iff (fun _ => by simp only [ite_run]; exact if_iff Iff.rfl (if_iff Iff.rfl Iff.rfl)) fun _ _ => got_iff (fun _ => by
    rw [try_run]
    refine tried_iff (fun _ => ?_) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
    rw [bind_run]
    exact glob_iff fun _ => by rw [ite_run]; exact if_iff Iff.rfl (by simp only [bind_run]; exact got_iff (fun _ => joinS_iff _ _ _) fun _ _ => on_iff fun _ _ => nulParts_iff)) fun _ _ => by simp only [dataOf_iff, forall_eq]; exact Iff.rfl
/-- `list(g)` for such a generator: the values of the keys in their order; the first one that is not there is a KeyError. A StopIteration of a hash in the generator comes out as a RuntimeError. -/
def genAll (d : List (V × V)) : List V → List V → M V
  | [], a => return V.list a
  | k :: l, a => do
    let _ ← tryX (hashK k) ["StopIteration"] fun _ => raise (builtinX "RuntimeError" [] (cs "generator raised StopIteration"))
    let r ← (fun _ s => (.ok (findBy (fun q => decide (q = keyText s k)) d), s) : M (Option V))
    onSome r (fun v => genAll d l (a ++ [v])) (noKey k)
def GenAll (d : List (V × V)) (w : World) (y : R V) : List V → List V → S → Prop
  | [], a, s => y = (.ok (V.list a), s)
  | k :: l, a, s => Got (fun z => Tried (HashK k w s) ["StopIteration"] z (fun _ s => z = (.error (builtinX "RuntimeError" [] (cs "generator raised StopIteration")), s)) fun v s => z = (.ok v, s)) y fun _ s => FindBy (· = keyText s k) d (fun v => GenAll d w y l (a ++ [v]) s) (NoKey k s y)
theorem genAll_iff {d w y} : ∀ l a s, GenAll d w y l a s ↔ y = genAll d l a w s
  | [], _, _ => Iff.rfl
  | k :: l, a, s => by
    unfold GenAll genAll; simp only [bind_run]
    refine got_iff (fun _ => by rw [try_run]; exact tried_iff (fun _ => hashK_iff) (fun _ _ => Iff.rfl) fun _ _ => Iff.rfl) fun _ s => ?_
    rw [then_ok]
    refine (findBy_iff (fun _ => decide_eq_true_iff.symm) (p := fun v => genAll d l (a ++ [v]) w s) (q := noKey k w s) (fun v => genAll_iff l (a ++ [v]) s) Iff.rfl d).trans (iff_of_eq (congrArg (y = ·) ?_))
    cases findBy (fun q => decide (q = keyText s k)) d <;> rfl
/-- The query and then all that its generator gives -/
def wmiList (table : V) (keys : List V) : M V := do let g ← wmiQuery table keys; onSome ((V.members g).bind fun l => l[1]?.bind pairsOf) (fun d => genAll d keys []) (raise badShape)
def WmiListAt (table : V) (keys : List V) (w : World) (s : S) (y : R V) : Prop := Got (WmiQueryAt table keys w s) y fun g s => OnSome ((V.members g).bind fun l => l[1]?.bind pairsOf) (fun d => GenAll d w y keys [] s) (y = (.error badShape, s))
theorem wmiList_iff {t k w s y} : WmiListAt t k w s y ↔ y = wmiList t k w s := by unfold wmiList; rw [bind_run]; exact got_iff (fun _ => wmiQuery_iff) fun _ _ => onSome_iff (fun _ => genAll_iff _ _ _) Iff.rfl

/-! ### _win32_ver (:402-459) -/
def quad (a b c d : V) : V := Dt.tupleV [a, b, c, d]
def wmiKeys : List V := [st "OS", st "Version", st "ProductType", st "BuildType", st "ServicePackMajorVersion", st "ServicePackMinorVersion"]
/-- The version, the service pack, the type and the kind of the machine as WMI gives them -/
def byWmi (v p t a b : V) : M V := do
  let i ← intE p
  let c ← cmpM .eq i (.int 1)
  let some_ ← ifV b (neC b (st "0")) (return .bool false)
  let x ← (ifV some_ (do let a ← fmt a; let b ← fmt b; return .str (cs "SP" ++ (a ++ (cs "." ++ b)))) (do let a ← fmt a; return .str (cs "SP" ++ a)) : M V)
  return quad v x t c
def ByWmi (v p t a b : V) (w : World) (s : S) (y : R V) : Prop := Got (IntE p w s) y fun i s => Got (CmpAt .eq i (.int 1) w s) y fun c s => Got (fun z => IfV b w s z (NeC b (st "0") w · z) fun s => z = (.ok (.bool false), s)) y fun m s =>
  Got (fun z : R V => IfV m w s z (fun s => Fmt a w s z fun a s => Fmt b w s z fun b s => z = (.ok (.str (cs "SP" ++ (a ++ (cs "." ++ b)))), s)) fun s => Fmt a w s z fun a s => z = (.ok (.str (cs "SP" ++ a)), s)) y fun x s => y = (.ok (quad v x t c), s)
theorem byWmi_iff {v p t a b w s y} : ByWmi v p t a b w s y ↔ y = byWmi v p t a b w s := by
  unfold byWmi; simp only [bind_run]
  exact got_iff (fun _ => intE_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => neC_iff) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => by simp only [bind_run]; exact fmt_iff fun _ _ => fmt_iff fun _ _ => Iff.rfl) fun _ => by
    rw [bind_run]; exact fmt_iff fun _ _ => Iff.rfl) fun _ _ => Iff.rfl
/-- `a, b, c = map(int, v.split('.'))`: the first four parts are made ints one after the other, the fourth to see that there are only three. -/
def intParts : List T → List V → M (List V) | [], a => return a | t :: l, a => do let i ← intE (.str t); intParts l (a ++ [i])
def IntParts (w : World) (y : R (List V)) : List T → List V → S → Prop | [], a, s => y = (.ok a, s) | t :: l, a, s => Got (IntE (.str t) w s) y fun i s => IntParts w y l (a ++ [i]) s
theorem intParts_iff {w y} : ∀ l a s, IntParts w y l a s ↔ y = intParts l a w s
  | [], _, _ => Iff.rfl
  | t :: l, a, s => by unfold IntParts intParts; rw [bind_run]; exact got_iff (fun _ => intE_iff) fun _ _ => intParts_iff l _ _
def three (v : V) : M V := do let l ← dotParts v; let m ← intParts (l.take 4) []; if m.length = 3 then return Dt.tupleV m else raise (if m.length < 3 then tooFew 3 m.length else tooMany 3)
def Three (v : V) (w : World) (s : S) (y : R V) : Prop := DotParts v w s y fun l s => Got (fun z => IntParts w z (l.take 4) [] s) y fun m s => (m.length = 3 → y = (.ok (Dt.tupleV m), s)) ∧ (¬m.length = 3 → y = (.error (if m.length < 3 then tooFew 3 m.length else tooMany 3), s))
theorem three_iff {v w s y} : Three v w s y ↔ y = three v w s := by
  unfold three; simp only [bind_run]; exact dotParts_iff fun _ _ => got_iff (fun _ => intParts_iff _ _ _) fun _ _ => by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl
/-- `a == b` for a tuple b: two tuples of plain values member by member, numbers by their values; a value of another type is not equal; an object is asked. -/
def eqTuple (a b : V) : M V := onSome (Dt.tupleOf a) (fun l => if (l.all plain && ((Dt.tupleOf b).getD []).all plain) = true then return .bool (Dt.Ut.keyEq a b) else raise badShape) (if known a = true then return .bool false else call "==" [a, b])
def EqTuple (a b : V) (w : World) (s : S) (y : R V) : Prop := OnSome (Dt.tupleOf a) (fun l => ((l.all plain && ((Dt.tupleOf b).getD []).all plain) = true → (Dt.Ut.KeyEq a b → y = (.ok (.bool true), s)) ∧ (¬Dt.Ut.KeyEq a b → y = (.ok (.bool false), s))) ∧
  (¬(l.all plain && ((Dt.tupleOf b).getD []).all plain) = true → y = (.error badShape, s))) ((known a = true → y = (.ok (.bool false), s)) ∧ (¬known a = true → y = w.ask "==" [a, b] s))
theorem eqTuple_iff {a b w s y} : EqTuple a b w s y ↔ y = eqTuple a b w s := onSome_iff (fun l => by
    rw [ite_run]; refine if_iff ?_ Iff.rfl
    show _ ↔ y = (.ok (.bool (Dt.Ut.keyEq a b)), s)
    rw [Dt.Ut.keyEq_iff]; cases Dt.Ut.keyEq a b <;> simp) (by rw [ite_run]; exact if_iff Iff.rfl Iff.rfl)
/-- The version, by `ver`, or for a ValueError by platform_version or the first three members of winver, and its three parts -/
def winVersion (winver : V) : M (V × V × V × V) := tryX (do
    let v ← call "_syscmd_ver"
    let v ← nthM v 2
    let t ← three v
    let (a, b, c) ← unpack3 t
    return (v, a, b, c)) ["ValueError"] fun _ => do
  let p ← method ".platform_version" winver []
  let p ← (ifV p (return p) (sliceD winver "[:3]" "slice(None, 3, None)" fun l => l.take 3) : M V)
  let (a, b, c) ← unpack3 p
  let x ← fmt a; let z ← fmt b; let u ← fmt c
  return (.str (x ++ (cs "." ++ (z ++ (cs "." ++ u)))), a, b, c)
def WinVersion (winver : V) (w : World) (s : S) (y : R (V × V × V × V)) : Prop := Tried (fun q => On (w.ask "_syscmd_ver" [] s) q fun v s => Got (NthAt v 2 w s) q fun v s => Got (Three v w s) q fun t s => Unpack3 t w s q fun a b c s => q = (.ok (v, a, b, c), s)) ["ValueError"] y
  (fun _ s => Got (Method ".platform_version" winver [] [] w s) y fun p s => Got (fun z => IfV p w s z (fun s => z = (.ok p, s)) fun s => SliceD winver "[:3]" "slice(None, 3, None)" (fun l => l.take 3) w s z) y fun p s => Unpack3 p w s y fun a b c s =>
    Fmt a w s y fun x s => Fmt b w s y fun z s => Fmt c w s y fun u s => y = (.ok (.str (x ++ (cs "." ++ (z ++ (cs "." ++ u)))), a, b, c), s)) fun r s => y = (.ok r, s)
theorem winVersion_iff {v w s y} : WinVersion v w s y ↔ y = winVersion v w s := by
  unfold winVersion; rw [try_run]
  refine tried_iff (fun _ => ?_) (fun _ _ => ?_) fun _ _ => Iff.rfl
  · simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => nth_iff) fun _ _ => got_iff (fun _ => three_iff) fun _ _ => unpack3_iff fun _ _ _ _ => Iff.rfl
  · simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => got_iff (fun _ => ifV_iff (fun _ => Iff.rfl) fun _ => sliceD_iff) fun _ _ => unpack3_iff fun _ _ _ _ => by
      simp only [bind_run]; exact fmt_iff fun _ _ => fmt_iff fun _ _ => fmt_iff fun _ _ => Iff.rfl
/-- The service pack of getwindowsversion(); without such an attribute 'Service Pack ' at the beginning of csd becomes 'SP'. -/
def packOf (winver csd : V) : M V := tryX (do let p ← method ".service_pack_major" winver []; let t ← fmt p; return .str (cs "SP" ++ t)) ["AttributeError"] fun _ => do
  let h ← sliceD csd "[:13]" "slice(None, 13, None)" fun l => l.take 13
  let e ← cmpM .eq h (st "Service Pack ")
  ifV e (do let r ← sliceD csd "[13:]" "slice(13, None, None)" fun l => l.drop 13; addM (st "SP") r) (return csd)
def PackOf (winver csd : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun q => Got (Method ".service_pack_major" winver [] [] w s) q fun p s => Fmt p w s q fun t s => q = (.ok (.str (cs "SP" ++ t)), s)) ["AttributeError"] y
  (fun _ s => Got (SliceD csd "[:13]" "slice(None, 13, None)" (fun l => l.take 13) w s) y fun h s => Got (CmpAt .eq h (st "Service Pack ") w s) y fun e s => IfV e w s y (fun s => Got (SliceD csd "[13:]" "slice(13, None, None)" (fun l => l.drop 13) w s) y fun r s => AddAt (st "SP") r w s y) fun s => y = (.ok csd, s)) fun r s => y = (.ok r, s)
theorem packOf_iff {v c w s y} : PackOf v c w s y ↔ y = packOf v c w s := by
  unfold packOf; rw [try_run]
  refine tried_iff (fun _ => by simp only [bind_run]; exact got_iff (fun _ => method_iff) fun _ _ => fmt_iff fun _ _ => Iff.rfl) (fun _ _ => ?_) fun _ _ => Iff.rfl
  simp only [bind_run]; exact got_iff (fun _ => sliceD_iff) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => ifV_iff (fun _ => by rw [bind_run]; exact got_iff (fun _ => sliceD_iff) fun _ _ => add_iff) fun _ => Iff.rfl
/-- The local variable ptype, which the state has under "the local ptype" while the key of the registry is open: what is assigned before an error of __exit__ stays. -/
def typeKey : M V := importing "winreg" (return .none) (tryX (do
  let f ← call "winreg.OpenKeyEx" [cls "winreg.HKEY_LOCAL_MACHINE", cvkey]
  withM (return .none) f fun k => do let v ← call "winreg.QueryValueEx" [k, st "CurrentType"]; let t ← nthM v 0; keep [("the local ptype", t)]) ["OSError"] fun _ => return .none)
def TypeKey (w : World) (s : S) (y : R V) : Prop := Importing "winreg" w s y (fun s => y = (.ok .none, s)) fun s => TryAt (fun x => On (w.ask "winreg.OpenKeyEx" [cls "winreg.HKEY_LOCAL_MACHINE", cvkey] s) x fun f s =>
  WithM (fun s x => x = (.ok .none, s)) f (fun k s x => On (w.ask "winreg.QueryValueEx" [k, st "CurrentType"] s) x fun v s => Got (NthAt v 0 w s) x fun t s => x = (.ok .none, told [("the local ptype", t)] s)) w s x) ["OSError"] (fun _ s z => z = (.ok .none, s)) y
theorem typeKey_iff {w s y} : TypeKey w s y ↔ y = typeKey w s := importing_iff (fun _ => Iff.rfl) fun _ =>
  try_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => withM_iff (fun _ _ => Iff.rfl) fun _ _ _ => by simp only [bind_run]; exact on_iff fun _ _ => got_iff (fun _ => nth_iff) fun _ _ => Iff.rfl) fun _ _ _ => Iff.rfl
/-- What follows when WMI has not answered: getwindowsversion, `ver` and the registry -/
def byVersion (version csd ptype : V) : M V := importing "sys.getwindowsversion" (return quad version csd ptype (.bool true)) do
  let winver ← call "getwindowsversion"
  let k ← tryX (method ".product_type" winver []) ["AttributeError"] fun _ => return .int 1
  let client ← cmpM .eq k (.int 1)
  let (v, a, b, _) ← winVersion winver
  let h ← sliceD winver "[:2]" "slice(None, 2, None)" fun l => l.take 2
  let e ← eqTuple h (Dt.tupleV [a, b])
  let csd ← ifV e (packOf winver csd) (return csd)
  let t ← (fun w s => (do let _ ← typeKey; glob "the local ptype") w (told [("the local ptype", ptype)] s) : M V)
  return quad v csd t client
def ByVersion (version csd ptype : V) (w : World) (s : S) (y : R V) : Prop := Importing "sys.getwindowsversion" w s y (fun s => y = (.ok (quad version csd ptype (.bool true)), s)) fun s => On (w.ask "getwindowsversion" [] s) y fun winver s =>
  Got (fun z => TryAt (Method ".product_type" winver [] [] w s) ["AttributeError"] (fun _ s z => z = (.ok (.int 1), s)) z) y fun k s => Got (CmpAt .eq k (.int 1) w s) y fun client s => Got (WinVersion winver w s) y fun r s =>
  Got (SliceD winver "[:2]" "slice(None, 2, None)" (fun l => l.take 2) w s) y fun h s => Got (EqTuple h (Dt.tupleV [r.2.1, r.2.2.1]) w s) y fun e s => Got (fun z => IfV e w s z (PackOf winver csd w · z) fun s => z = (.ok csd, s)) y fun csd s =>
  Got (fun z => Got (TypeKey w (told [("the local ptype", ptype)] s)) z fun _ s => Glob s "the local ptype" z fun t => z = (.ok t, s)) y fun t s => y = (.ok (quad r.1 csd t client), s)
theorem byVersion_iff {v c p w s y} : ByVersion v c p w s y ↔ y = byVersion v c p w s := importing_iff (fun _ => Iff.rfl) fun _ => by
  simp only [bind_run]
  exact on_iff fun _ _ => got_iff (fun _ => try_iff (fun _ => method_iff) fun _ _ _ => Iff.rfl) fun _ _ => got_iff (fun _ => cmp_iff) fun _ _ => got_iff (fun _ => winVersion_iff) fun _ _ => got_iff (fun _ => sliceD_iff) fun _ _ => got_iff (fun _ => eqTuple_iff) fun _ _ =>
    got_iff (fun _ => ifV_iff (fun _ => packOf_iff) fun _ => Iff.rfl) fun _ _ => got_iff (fun _ => got_iff (fun _ => typeKey_iff) fun _ s => (glob_iff (w := w) (k := fun v s => (.ok v, s)) fun _ => Iff.rfl).trans (iff_of_eq (congrArg (_ = ·) (by unfold glob; cases s.attrs (cs "the local ptype") <;> rfl)))) fun _ _ => Iff.rfl
def win32VerIn (version csd ptype : V) : M V := fun w s => Else ((do let g ← call "_wmi_query" wmiKeys; unpack 5 g : M (List V)) w s) ["OSError"] (fun _ s => byVersion version csd ptype w s) fun l s =>
  match l with
  | [v, p, t, a, b] => Else (byWmi v p t a b w s) ["OSError"] (fun _ s => byVersion v csd t w s) fun r s => (.ok r, s)
  | _ => (.error badShape, s)
/-- An OSError that comes after the five values of WMI are taken leaves the new version and the new type for what follows, and the old csd. -/
def Win32VerInAt (version csd ptype : V) (w : World) (s : S) (y : R V) : Prop := Tried (fun q => On (w.ask "_wmi_query" [st "OS", st "Version", st "ProductType", st "BuildType", st "ServicePackMajorVersion", st "ServicePackMinorVersion"] s) q fun g s => UnpackAt 5 g w s q) ["OSError"] y
  (fun _ s => ByVersion version csd ptype w s y) fun l s => (∀ v p t a b, l = [v, p, t, a, b] → Tried (ByWmi v p t a b w s) ["OSError"] y (fun _ s => ByVersion v csd t w s y) fun r s => y = (.ok r, s)) ∧ ((∀ v p t a b, l ≠ [v, p, t, a, b]) → y = (.error badShape, s))
theorem win32VerIn_iff {v c p w s y} : Win32VerInAt v c p w s y ↔ y = win32VerIn v c p w s := by
  refine tried_iff (fun _ => by rw [bind_run]; exact on_iff fun _ _ => unpack_iff) (fun _ _ => byVersion_iff) fun l s => ?_
  have five : ∀ v p t a b, l = [v, p, t, a, b] → ((∀ v p t a b, l = [v, p, t, a, b] → Tried (ByWmi v p t a b w s) ["OSError"] y (fun _ s => ByVersion v c t w s y) fun r s => y = (.ok r, s)) ∧ ((∀ v p t a b, l ≠ [v, p, t, a, b]) → y = (.error badShape, s)) ↔
      y = Else (byWmi v p t a b w s) ["OSError"] (fun _ s => byVersion v c t w s) fun r s => (.ok r, s)) := by
    rintro v p t a b rfl
    refine Iff.trans ⟨fun q => q.1 v p t a b rfl, fun q => ⟨fun _ _ _ _ _ e => (by cases e; exact q), fun n => absurd rfl (n v p t a b)⟩⟩ ?_
    exact tried_iff (fun _ => byWmi_iff) (fun _ _ => byVersion_iff) fun _ _ => Iff.rfl
  rcases l with _ | ⟨v, _ | ⟨p, _ | ⟨t, _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.nil => exact five v p t a b rfl
  all_goals exact ⟨fun q => q.2 fun _ _ _ _ _ e => (by cases e), fun q => ⟨fun _ _ _ _ _ e => (by cases e), fun _ => q⟩⟩

/-! ### win32_ver (:461-471) -/
def clients : List (List Int × String) := [([10, 1, 0], "post11"), ([10, 0, 22000], "11"), ([6, 4, 0], "10"), ([6, 3, 0], "8.1"), ([6, 2, 0], "8"), ([6, 1, 0], "7"), ([6, 0, 0], "Vista"), ([5, 2, 3790], "XP64"), ([5, 2, 0], "XPMedia"), ([5, 1, 0], "XP"), ([5, 0, 0], "2000")]
def servers : List (List Int × String) := [([10, 1, 0], "post2025Server"), ([10, 0, 26100], "2025Server"), ([10, 0, 20348], "2022Server"), ([10, 0, 17763], "2019Server"), ([6, 4, 0], "2016Server"), ([6, 3, 0], "2012ServerR2"), ([6, 2, 0], "2012Server"), ([6, 1, 0], "2008ServerR2"),
  ([6, 0, 0], "2008Server"), ([5, 2, 0], "2003Server"), ([5, 0, 0], "2000Server")]
/-- `v <= t` for two tuples of ints: v is the beginning of t, or the first member that is another one is less. -/
def UpTo (v t : List Int) : Prop := v <+: t ∨ ∃ p a b x y, v = p ++ a :: x ∧ t = p ++ b :: y ∧ a < b
def upTo : List Int → List Int → Bool | [], _ => true | _ :: _, [] => false | a :: x, b :: y => if a = b then upTo x y else decide (a < b)
theorem upTo_iff : ∀ {v t}, UpTo v t ↔ upTo v t = true
  | [], t => ⟨fun _ => rfl, fun _ => .inl (List.nil_prefix)⟩
  | a :: x, [] => ⟨fun h => by rcases h with ⟨r, h⟩ | ⟨p, _, _, _, _, _, h, _⟩ <;> simp at h, fun h => by cases h⟩
  | a :: x, b :: y => by
    unfold upTo
    by_cases e : a = b
    · subst e; rw [if_pos rfl, ← upTo_iff]
      constructor
      · rintro (h | ⟨p, c, d, u, v, h1, h2, h3⟩)
        · exact .inl (List.cons_prefix_cons.1 h).2
        · cases p with
          | nil => cases h1; cases h2; omega
          | cons q p => cases h1; cases h2; exact .inr ⟨p, c, d, u, v, rfl, rfl, h3⟩
      · rintro (h | ⟨p, c, d, u, v, h1, h2, h3⟩)
        · exact .inl (List.cons_prefix_cons.2 ⟨rfl, h⟩)
        · exact .inr ⟨a :: p, c, d, u, v, by rw [h1]; rfl, by rw [h2]; rfl, h3⟩
    · rw [if_neg e, decide_eq_true_iff]
      constructor
      · rintro (h | ⟨p, c, d, u, v, h1, h2, h3⟩)
        · exact absurd (List.cons_prefix_cons.1 h).1 e
        · cases p with
          | nil => cases h1; cases h2; exact h3
          | cons q p => cases h1; cases h2; exact absurd rfl e
      · intro h; exact .inr ⟨[], a, b, x, y, rfl, rfl, h⟩
/-- The name beside the first version in the table that is not above t, or d -/
def ReleaseOf (l : List (List Int × String)) (t : List Int) (d r : V) : Prop := (∀ a v n b, l = a ++ (v, n) :: b → (∀ x ∈ a, ¬UpTo x.1 t) → UpTo v t → r = st n) ∧ ((∀ x ∈ l, ¬UpTo x.1 t) → r = d)
def releaseOf (t : List Int) (d : V) : List (List Int × String) → V | [] => d | (v, n) :: l => if upTo v t = true then st n else releaseOf t d l
theorem releaseOf_iff {t d r} : ∀ {l}, ReleaseOf l t d r ↔ r = releaseOf t d l
  | [] => ⟨fun q => q.2 (by simp), fun q => ⟨fun a _ _ _ e => by simp at e, fun _ => q⟩⟩
  | (v, n) :: l => by
    unfold releaseOf
    by_cases h : upTo v t = true
    · rw [if_pos h]
      refine ⟨fun q => q.1 [] v n l rfl (by simp) (upTo_iff.2 h), fun q => ⟨fun a u m b e k _ => ?_, fun k => absurd (upTo_iff.2 h) (k (v, n) (by simp))⟩⟩
      cases a with
      | nil => cases e; exact q
      | cons x a => cases e; exact absurd (upTo_iff.2 h) (k (v, n) (by simp))
    · rw [if_neg h, ← releaseOf_iff]
      have no : ¬UpTo v t := fun q => h (upTo_iff.1 q)
      constructor
      · exact fun q => ⟨fun a u m b e k g => q.1 ((v, n) :: a) u m b (by rw [e]; rfl) (fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ no) (k x)) g, fun k => q.2 fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ no) (k x)⟩
      · refine fun q => ⟨fun a u m b e k g => ?_, fun k => q.2 fun x hx => k x (List.mem_cons_of_mem _ hx)⟩
        cases a with
        | nil => cases e; exact absurd g no
        | cons x a => cases e; exact q.1 a u m b rfl (fun x hx => k x (List.mem_cons_of_mem _ hx)) g
def intsIn (l : List V) : List Int := l.filterMap numOf
def win32Ver (release version csd ptype : O) : M V := do
  let r ← call "_win32_ver" [dflt version (st ""), dflt csd (st ""), dflt ptype (st "")]
  let l ← unpack 4 r
  match l with
  | [v, c, p, k] => ifV v (do
      let t ← dotParts v
      let m ← intParts t []
      ifV k (return quad (releaseOf (intsIn m) (dflt release (st "")) clients) v c p) (return quad (releaseOf (intsIn m) (dflt release (st "")) servers) v c p)) (return quad (dflt release (st "")) v c p)
  | _ => raise badShape
def Win32VerAt (release version csd ptype : O) (w : World) (s : S) (y : R V) : Prop := ∀ d, Arg release (st "") d → ∀ v, Arg version (st "") v → ∀ c, Arg csd (st "") c → ∀ p, Arg ptype (st "") p → On (w.ask "_win32_ver" [v, c, p] s) y fun r s => Got (UnpackAt 4 r w s) y fun l s =>
  (∀ v c p k, l = [v, c, p, k] → IfV v w s y (fun s => DotParts v w s y fun t s => Got (fun z => IntParts w z t [] s) y fun m s =>
    IfV k w s y (fun s => ∀ r, ReleaseOf [([10, 1, 0], "post11"), ([10, 0, 22000], "11"), ([6, 4, 0], "10"), ([6, 3, 0], "8.1"), ([6, 2, 0], "8"), ([6, 1, 0], "7"), ([6, 0, 0], "Vista"), ([5, 2, 3790], "XP64"), ([5, 2, 0], "XPMedia"), ([5, 1, 0], "XP"), ([5, 0, 0], "2000")] (intsIn m) d r →
      y = (.ok (quad r v c p), s)) fun s => ∀ r, ReleaseOf servers (intsIn m) d r → y = (.ok (quad r v c p), s)) fun s => y = (.ok (quad d v c p), s)) ∧ ((∀ v c p k, l ≠ [v, c, p, k]) → y = (.error badShape, s))
theorem win32Ver_iff {r v c p w s y} : Win32VerAt r v c p w s y ↔ y = win32Ver r v c p w s := by
  unfold Win32VerAt win32Ver; simp only [arg_all, bind_run, releaseOf_iff, forall_eq]
  refine on_iff fun _ _ => got_iff (fun _ => unpack_iff) fun l s => ?_
  rcases l with _ | ⟨v, _ | ⟨c, _ | ⟨p, _ | ⟨k, _ | ⟨b, l⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.nil =>
    refine Iff.trans ⟨fun q => q.1 v c p k rfl, fun q => ⟨fun _ _ _ _ e => (by cases e; exact q), fun n => absurd rfl (n v c p k)⟩⟩ ?_
    exact ifV_iff (fun _ => by simp only [bind_run]; exact dotParts_iff fun _ _ => got_iff (fun _ => intParts_iff _ _ _) fun _ _ => ifV_iff (fun _ => Iff.rfl) fun _ => Iff.rfl) fun _ => Iff.rfl
  all_goals exact ⟨fun q => q.2 fun _ _ _ _ e => (by cases e), fun q => ⟨fun _ _ _ _ e => (by cases e), fun _ => q⟩⟩
end PyLean.TextLibs.Pdb.Out.Dt.Pd.Xr.Im.Ft.Sx.Pm
