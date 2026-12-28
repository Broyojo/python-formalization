import PyLean.TextLibs.Rt.Places
import PyLean.TextLibs.Zm.ExtractSpec
import PyLean.TextLibs.Zf.ZipInfoSpec

/-!
The names of `zipfile` on actual texts: the entry that `ZipInfo.from_file` makes (Lib/zipfile/__init__.py:624-660) and the path at which `ZipFile._extract_member` writes (:1918-1975), both on POSIX.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace PyLean.TextLibs.Rt

open PyLean PyLean.TextLibs.Path PyLean.CoreLibs.Cli
open PyLean.TextLibs.Zm (splitAt joinWith)
open PyLean.TextLibs.Tb (T M)
open PyLean.TextLibs.Wv (low)

/-! ### `ZipInfo.from_file` -/

section
open PyLean.TextLibs.Zf
variable {U P Mt : Type}
/-- The outside, with the functions of posixpath: `splitdrive(p)[1]` is `p` (Lib/posixpath.py:130-133), `normpath` that of :345-371 -/
def realNames (W : FromW U P Mt) : FromW U P Mt := { W with dropDrive := fun p => pure p, normpath := fun p => pure (normpathPy p) }
/-- The parts of the entry for the path `a` -/
def entryParts (a : T) : List T := normParts a
/-- The name of the entry: the parts of the normal path with a slash between two of them, without the root; `.` for a relative path that has no parts; one slash more at the end for a directory. None for a path that is only a root. -/
def entryName (a : T) (dir : Bool) : Option T :=
  if entryParts a = [] then (if rootOf a = [] then some ([46] ++ if dir then [47] else []) else none) else some (joinWith 47 (entryParts a) ++ if dir then [47] else [])
abbrev Maker := ∀ {U P Mt : Type}, Os → FromW U P Mt → P → Option T → Bool → M U Info
/-- For a file that `os.stat` finds, with a time that `time.localtime` takes, from 1980 on: the entry has the name `entryName`, cut before the first NUL as `ZipInfo.__init__` does; a path that is only a root is an IndexError. Nothing else changes. -/
def EntryLaw (f : Maker) : Prop := ∀ (U P Mt : Type) (W : FromW U P Mt) (p : P) (arc : Option T) (strict : Bool) (u v w : U) (mode : Nat) (mt : Mt) (size y : Int) (r : List Int), W.isPathLike p = false →
  W.stat p u = (.ok (mode, mt, size), v) → W.localtime mt v = (.ok (y :: r), w) → 1980 ≤ y →
  match entryName (arc.getD (W.text p)) (isDirMode mode) with
  | some n => ∃ z, f posix (realNames W) p arc strict u = (.ok z, w) ∧ z.orig = n ∧ z.name = n.takeWhile (· ≠ 0)
  | none => f posix (realNames W) p arc strict u = (.error (.indexError "string index out of range"), w)

theorem join_head {l : List T} (h : ∀ c ∈ l, c ≠ [] ∧ 47 ∉ c) : (joinWith 47 l).head? ≠ some 47 := by
  rcases l with _ | ⟨p, _ | ⟨q, l⟩⟩
  · simp [joinWith]
  · have := h p (by simp); rcases p with _ | ⟨c, p⟩; exact absurd rfl this.1; simp [joinWith] at this ⊢; exact fun e => this.1 e.symm
  · have := h p (by simp); rcases p with _ | ⟨c, p⟩; exact absurd rfl this.1; simp [joinWith] at this ⊢; exact fun e => this.1 e.symm
theorem join_nil {l : List T} (h : ∀ c ∈ l, c ≠ []) : joinWith 47 l = [] ↔ l = [] := by
  rcases l with _ | ⟨p, _ | ⟨q, l⟩⟩ <;> simp [joinWith]
  exact h p (by simp)
theorem norm_parts (p : T) : ∀ c ∈ normParts p, c ≠ [] ∧ 47 ∉ c := by
  intro c m
  unfold normParts at m
  rcases List.mem_append.1 m with m | m
  · split at m
    · rw [(List.mem_replicate.1 m).2]; decide
    · simp at m
  · obtain ⟨h1, h2⟩ := right_plain _ c m
    exact ⟨h1.1, split_parts 47 _ c h2⟩
theorem root_slashes (p : T) : ∃ k, rootOf p = List.replicate k 47 := by
  unfold rootOf splitrootP; split
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩
theorem drop_root : ∀ (k : Nat) {x : T}, x.head? ≠ some 47 → dropSeps posix (List.replicate k 47 ++ x) = if x = [] then .error (.indexError "string index out of range") else .ok x
  | 0, [], _ => rfl
  | 0, c :: x, h => by simp at h; simp [dropSeps, posix, h]
  | k + 1, x, h => by rw [List.replicate_succ, List.cons_append, dropSeps, if_pos (.inl rfl)]; exact drop_root k h
theorem entry_drop (a : T) : dropSeps posix (norm a) = match entryName a false with | some n => .ok n | none => .error (.indexError "string index out of range") := by
  have hp := norm_parts a
  have hj := join_nil fun c m => (hp c m).1
  obtain ⟨k, hk⟩ := root_slashes a
  unfold norm entryName entryParts
  by_cases h : normParts a = []
  · simp only [h, joinWith, List.append_nil, if_true]
    by_cases hr : rootOf a = []
    · simp [hr, dropSeps, posix]
    · simp only [hr, if_false]; rw [hk]; have := drop_root k (x := []) (by simp); simpa using this
  · have hn : joinWith 47 (normParts a) ≠ [] := fun e => h (hj.1 e)
    simp only [h, if_false, List.append_eq_nil_iff, hn, and_false, List.append_nil]
    rw [hk, drop_root k (join_head hp), if_neg hn]; simp
theorem clamp_ok (strict : Bool) (y : Int) (r : List Int) (h : 1980 ≤ y) : ∃ y' r', clampDate strict (y :: r) = .ok (y' :: r') ∧ 1980 ≤ y' := by
  unfold clampDate
  cases strict
  · by_cases h2 : y > 2107
    · exact ⟨2107, [12, 31, 23, 59, 59], by simp [h2, show ¬y < 1980 by omega], by decide⟩
    · exact ⟨y, r, by simp [h2, show ¬y < 1980 by omega], h⟩
  · exact ⟨y, r, rfl, h⟩
theorem before_nul : ∀ n : T, beforeNul n = n.takeWhile (· ≠ 0)
  | [] => rfl
  | c :: n => by
    have ih := before_nul n
    unfold beforeNul at ih ⊢
    by_cases h : c = 0
    · simp [List.findIdx?_cons, h]
    · rw [List.takeWhile_cons_of_pos (by simpa using h), ← ih, List.findIdx?_cons]
      simp only [beq_iff_eq, h, if_false]
      cases n.findIdx? (· == 0) <;> simp
theorem sanitize_posix (n : T) : sanitize posix n = n.takeWhile (· ≠ 0) := by unfold sanitize; simp [posix, before_nul]
def EntryNames : Prop := EntryLaw fromFile
theorem entryNames_proven : EntryNames := by
  intro U P Mt W p arc strict u v w mode mt size y r h1 h2 h3 h4
  obtain ⟨y', r', hd, hy⟩ := clamp_ok strict y (r.take 5) h4
  have hd : clampDate strict ((y :: r).take 6) = .ok (y' :: r') := hd
  generalize ha : arc.getD (W.text p) = a
  have go := fun R => (from_only posix (realNames W) (p, arc, strict) u R).1
  have st : (realNames W).stat p u = (.ok (mode, mt, size), v) := h2
  have lt : (realNames W).localtime mt v = (.ok (y :: r), w) := h3
  have pl : (realNames W).isPathLike p = false := h1
  have dn : ∀ n, (realNames W).dropDrive n w = (.ok n, w) := fun _ => rfl
  have nn : ∀ n, (realNames W).normpath n w = (.ok (norm n), w) := fun n => by simp [realNames, pure_run, norm_is]
  have te : (realNames W).text p = W.text p := rfl
  have ed := entry_drop a
  have hy' : ¬y' < 1980 := by omega
  unfold FromSteps at go
  simp only [pl, Bool.false_eq_true, if_false, st, then_ok, lt, hd, reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq', te, ha, dn, nn] at go
  unfold entryName at ed ⊢
  simp only [Bool.false_eq_true, if_false, List.append_nil] at ed
  by_cases hn : entryParts a = []
  · by_cases hr : rootOf a = []
    · simp only [hn, hr, if_true] at ed ⊢
      simp only [ed, reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq', List.cons.injEq, and_imp, forall_apply_eq_imp_iff, hy', if_false] at go
      refine ⟨_, (go _ rfl).symm, ?_, ?_⟩
      · cases isDirMode mode <;> rfl
      · dsimp only; rw [sanitize_posix]; cases isDirMode mode <;> rfl
    · simp only [hn, hr, if_true, if_false] at ed ⊢
      refine (go _ ⟨fun e he => ?_, fun m hm => ?_⟩).symm
      · rw [ed] at he; cases he; rfl
      · rw [ed] at hm; cases hm
  · simp only [hn, if_false] at ed ⊢
    simp only [ed, reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq', List.cons.injEq, and_imp, forall_apply_eq_imp_iff, hy', if_false] at go
    refine ⟨_, (go _ rfl).symm, ?_, ?_⟩
    · cases isDirMode mode <;> simp
    · dsimp only; rw [sanitize_posix]; cases isDirMode mode <;> simp
end

/-! ### `ZipFile._extract_member` -/

section
open PyLean.TextLibs.Zm PyLean.TextLibs.Zf
open PyLean.TextLibs.Mb.Md (pj)
/-- The parts of the name of an entry that name something: an empty part, `.` and `..` are left out. -/
def nameParts (n : T) : List T := (splitAt 47 n).filter fun c => decide (Plain c)
/-- A root and parts as a path; `.` for nothing -/
def rooted (q : T) (l : List T) : T := if q ++ joinWith 47 l = [] then [46] else q ++ joinWith 47 l
/-- The outside on POSIX, with the functions of posixpath: `splitroot`, `join`, `dirname`, `normpath` -/
def realOs {U O P Mt : Type} (W : ZW U O P Mt) : ZW U O P Mt := { W with os := posix, paths := { W.paths with splitroot := splitrootP, join := pj, normpath := normpathPy, dirname := dirOf } }
abbrev Extractor := ∀ {U O P Mt : Type}, ZW U O P Mt → Nat → Nm → T → Pwd → Z U (Option T)
/-- For the entry `i` and the directory `t`: with `_ignore_invalid_names` a name with a root or with a part `..` gives None and nothing is done; if no part names something and the name does not end with a slash, it is None with that attribute and else ValueError. Any other entry that is extracted goes to the normal path of `t` with the parts of the name behind it, and this path is given back; for a directory that is there already nothing more happens. -/
def ExtractLaw (f : Extractor) : Prop := ∀ (U O P Mt : Type) (W : ZW U O P Mt) (fuel r : Nat) (t : T) (p : Pwd) (z : Zip) (u : U),
  let name := (z.objs.getD r {}).name
  let dir := name.getLast? = some 47
  let to := rooted (rootOf t) (normParts t ++ nameParts name)
  (z.skipBad = true ∧ (name.head? = some 47 ∨ dots ∈ splitAt 47 name) → f (realOs W) fuel (.info r) t p (z, u) = (.ok none, z, u)) ∧
  (¬(z.skipBad = true ∧ (name.head? = some 47 ∨ dots ∈ splitAt 47 name)) → nameParts name = [] → ¬dir → f (realOs W) fuel (.info r) t p (z, u) = (if z.skipBad = true then .ok none else .error (.valueError "Empty filename."), z, u)) ∧
  (¬(z.skipBad = true ∧ (name.head? = some 47 ∨ dots ∈ splitAt 47 name)) → (nameParts name ≠ [] ∨ dir) →
    (∀ v s, f (realOs W) fuel (.info r) t p (z, u) = (.ok v, s) → v = some to) ∧
    (dir → ∀ u1 u2, (if dirOf to = [] then u1 = u else W.paths.exists_ (dirOf to) u = (.ok true, u1)) → W.paths.isdir to u1 = (.ok true, u2) → f (realOs W) fuel (.info r) t p (z, u) = (.ok (some to), z, u2)))

theorem plain_parts (n : T) : ∀ c ∈ nameParts n, Plain c ∧ 47 ∉ c := fun c m => by
  have := List.mem_filter.1 m
  exact ⟨by simpa using this.2, split_parts 47 n c this.1⟩
theorem clean_join {l : List T} (h : ∀ c ∈ l, c ≠ [] ∧ 47 ∉ c) : clean (joinWith 47 l) = l := by
  by_cases e : l = []
  · subst e; rfl
  · unfold clean; rw [split_join 47 e fun c m => (h c m).2, List.filter_eq_self]; intro c m; simpa using (h c m).1
theorem root_slash_app : ∀ (k : Nat) {x : T}, x.head? ≠ some 47 → rootOf (List.replicate k 47 ++ x) = rootOf (List.replicate k 47)
  | 0, x, h => by show rootOf x = []; exact root_none h
  | 1, x, h => by
    show rootOf (47 :: x) = [47]
    unfold rootOf splitrootP; split <;> simp_all
  | 2, x, h => by
    show rootOf (47 :: 47 :: x) = [47, 47]
    unfold rootOf splitrootP; split <;> rename_i e <;> first | (simp_all; done) | (rename_i hh; simp only [List.cons.injEq, true_and] at e; exact absurd e.symm (hh _))
  | k + 3, x, h => rfl
theorem all_slashes {p : T} (h : Slashes p) : p = List.replicate p.length 47 := List.eq_replicate_iff.2 ⟨rfl, h⟩
/-- `normpath(join(t, a))` for parts that name something: they stand behind the normal path of `t`. -/
theorem norm_in (t : T) {l : List T} (h : ∀ c ∈ l, Plain c ∧ 47 ∉ c) : normpathPy (pj t (joinWith 47 l)) = rooted (rootOf t) (normParts t ++ l) := by
  have h' : ∀ c ∈ l, c ≠ [] ∧ 47 ∉ c := fun c m => ⟨(h c m).1.1, (h c m).2⟩
  have hd := join_head h'
  have hc := clean_join h'
  generalize ha : joinWith 47 l = a at hd hc
  have h1 : rootOf (pj t a) = rootOf t ∧ clean (pj t a) = clean t ++ l := by
    unfold pj; rw [if_neg hd]
    by_cases hs : Slashes t
    · have ht := all_slashes hs
      have : t = [] ∨ t.getLast? = some 47 := by
        rcases List.eq_nil_or_concat t with e | ⟨q, c, e⟩
        · exact .inl e
        · exact .inr (by rw [e] at hs ⊢; simp [hs c (by simp)])
      rw [if_pos this, ht, root_slash_app _ hd, clean_slashes, clean_of_slashes (List.eq_replicate_iff.1 rfl).2]; exact ⟨rfl, hc⟩
    · by_cases e : t = [] ∨ t.getLast? = some 47
      · rw [if_pos e, root_app _ hs]
        refine ⟨rfl, ?_⟩
        rcases List.eq_nil_or_concat t with e' | ⟨q, c, e'⟩
        · exact absurd (by rw [e']; intro c m; simp at m) hs
        · have : c = 47 := by rw [e'] at e; simpa using e
          rw [e', this, List.concat_eq_append, clean_end, List.append_assoc, List.singleton_append, clean_app, hc]
      · rw [if_neg e, root_app _ hs, clean_app, hc]; exact ⟨rfl, rfl⟩
  rw [norm_is, norm_place, h1.1, h1.2]
  have hn : dots ∉ l := fun m => (h _ m).1.2.2 rfl
  have hf : l.filter (fun c => decide (Plain c)) = l := List.filter_eq_self.2 fun c m => by simpa using (h c m).1
  unfold place rooted normParts
  rw [right_app _ _ hn, hf, show fromRight (clean t) = fromRight (splitAt 47 (restOf t)) by rw [← clean_rest t, clean, right_clean]]
  simp only [List.append_assoc]
theorem split_slashes : ∀ (k : Nat) (p : T), splitAt 47 (List.replicate k 47 ++ p) = List.replicate k [] ++ splitAt 47 p
  | 0, p => rfl
  | k + 1, p => by rw [List.replicate_succ, List.cons_append, splitAt, if_pos rfl, split_slashes k p]; rfl
theorem rest_parts (n : T) : nameParts (restOf n) = nameParts n ∧ (dots ∈ splitAt 47 (restOf n) ↔ dots ∈ splitAt 47 n) := by
  obtain ⟨k, h⟩ := root_rest n
  constructor
  · conv => rhs; rw [h]
    have : (List.replicate k ([] : T)).filter (fun c => decide (Plain c)) = [] := by
      rw [List.filter_eq_nil_iff]; intro c m; rw [(List.mem_replicate.1 m).2]; decide
    unfold nameParts; rw [split_slashes, List.filter_append, this]; rfl
  · conv => rhs; rw [h, split_slashes]
    rw [List.mem_append]; constructor
    · exact .inr
    · rintro (m | m); exact absurd (List.mem_replicate.1 m).2 (by decide); exact m
theorem root_head (n : T) : rootOf n ≠ [] ↔ n.head? = some 47 := by
  constructor
  · intro h; by_cases e : n.head? = some 47; exact e; exact absurd (root_none e) h
  · intro h
    rcases n with _ | ⟨c, n⟩
    · simp at h
    · have : c = 47 := by simpa using h
      subst this; unfold rootOf splitrootP; split <;> rename_i e <;> first | (simp; done) | (simp_all; done) | exact absurd rfl (e _)
theorem drive_nil (n : T) : (splitrootP n).1 = [] := by unfold splitrootP; split <;> rfl
theorem dir_posix (i : Info) : isDir posix i = decide (i.name.getLast? = some 47) := by unfold isDir endsWith; simp [posix]
theorem safe_parts (a : T) : safe 47 a = joinWith 47 (nameParts a) := by
  unfold safe nameParts; congr 2; funext c; simp only [Plain, not_or, dots]; rfl
/-- The name inside of the directory, on POSIX -/
theorem inner_real {U O P Mt : Type} (W : ZW U O P Mt) (i : Info) (z : Zip) (u : U) : innerName (realOs W) i (z, u) =
    if z.skipBad = true ∧ (i.name.head? = some 47 ∨ dots ∈ splitAt 47 i.name) then (.ok none, z, u)
    else if nameParts i.name = [] ∧ i.name.getLast? ≠ some 47 then (if z.skipBad = true then .ok none else .error (.valueError "Empty filename."), z, u)
    else (.ok (some (joinWith 47 (nameParts i.name))), z, u) := by
  have h := inner_proven (realOs W) i (z, u)
  have e1 : (realOs W).paths.splitroot (native (realOs W).os i.name) = ([], rootOf i.name, restOf i.name) := by
    show splitrootP (native posix i.name) = _
    have : native posix i.name = i.name := rfl
    rw [this, ← drive_nil i.name]; rfl
  have e2 : (realOs W).os = posix := rfl
  have e3 : posix.sep = 47 := rfl
  rw [e1] at h; dsimp only at h
  rw [e2, e3, safe_parts, (rest_parts i.name).1, dir_posix] at h
  simp only [show ¬(47 : Nat) = 92 by decide, if_false, ne_eq, not_true_eq_false, false_or, join_nil fun c m => (plain_parts i.name c m).1.1, decide_eq_false_iff_not] at h
  rw [h]
  have e4 : (cs ".." ∈ splitAt 47 (restOf i.name)) ↔ dots ∈ splitAt 47 i.name := (rest_parts i.name).2
  have e5 := root_head i.name
  rw [ne_eq] at e5
  simp only [e4, e5]
  by_cases a1 : z.skipBad = true <;> by_cases a2 : i.name.head? = some 47 ∨ dots ∈ splitAt 47 i.name <;> by_cases a3 : nameParts i.name = [] ∧ ¬i.name.getLast? = some 47 <;> simp only [a1, a2, a3, and_self, if_true, if_false, true_and, false_and, and_false, Bool.false_eq_true] <;> simp_all

/-- Every value that `m` gives is `v`. -/
def Ends {U α : Type} (v : α) (m : M U α) : Prop := ∀ s w s', m s = (.ok w, s') → w = v
theorem ends_pure {U α : Type} (v : α) : Ends v (pure v : M U α) := fun s w s' h => by rw [pure_run] at h; cases h; rfl
theorem ends_bind {U α β : Type} {v : α} {m : M U β} {f : β → M U α} (h : ∀ b, Ends v (f b)) : Ends v (m >>= f) := fun s w s' e => by
  rw [bind_run] at e; rcases hm : m s with ⟨x | b, s1⟩ <;> rw [hm] at e
  · cases e
  · exact h b _ _ _ e
theorem ends_ite {U α : Type} {v : α} {c : Prop} [Decidable c] {a b : M U α} (h1 : Ends v a) (h2 : Ends v b) : Ends v (if c then a else b) := by split <;> assumption
theorem extractTo_ends {U O P Mt : Type} (W : ZW U O P Mt) (fuel r : Nat) (i : Info) (t : T) (p : Pwd) (a : T) : Ends (some (W.paths.normpath (W.paths.join t a))) (extractTo W fuel r i t p (some a)) := by
  unfold extractTo
  repeat' first | exact ends_pure _ | apply ends_ite | (apply ends_bind; intro _)
def ExtractPlace : Prop := ExtractLaw extractMember
theorem extractPlace_proven : ExtractPlace := by
  intro U O P Mt W fuel r t p z u
  dsimp only
  have e : ∀ s : Zip × U, extractMember (realOs W) fuel (.info r) t p (z, u) = match innerName (realOs W) (z.objs.getD r {}) (z, u) with
      | (.ok n, s) => extractTo (realOs W) fuel r (z.objs.getD r {}) t p n s
      | (.error e, s) => (.error e, s) := fun s => by
    unfold extractMember; simp only [bind_run, pure_run, Wv.self_]
    rw [show z.obj r = z.objs.getD r {} from rfl]
    rcases innerName (realOs W) (z.objs.getD r {}) (z, u) with ⟨_ | _, _⟩ <;> rfl
  replace e := e (z, u)
  rw [inner_real] at e
  generalize z.objs.getD r {} = i at e ⊢
  have ht := norm_in t (plain_parts i.name)
  refine ⟨fun h => ?_, fun h h1 h2 => ?_, fun h h1 => ⟨fun v s hv => ?_, fun hd u1 u2 x1 x2 => ?_⟩⟩
  · show extractMember (realOs W) fuel (.info r) t p (z, u) = _
    rw [e, if_pos h]; rfl
  · show extractMember (realOs W) fuel (.info r) t p (z, u) = _
    rw [e, if_neg h, if_pos ⟨h1, h2⟩]; cases z.skipBad <;> rfl
  · have hv : extractMember (realOs W) fuel (.info r) t p (z, u) = _ := hv
    rw [e, if_neg h, if_neg (by rintro ⟨a, b⟩; exact h1.elim (fun x => x a) b)] at hv
    have := extractTo_ends (realOs W) fuel r i t p _ _ _ _ hv
    rw [this]; exact congrArg some ht
  · show extractMember (realOs W) fuel (.info r) t p (z, u) = _
    rw [e, if_neg h, if_neg (by rintro ⟨a, b⟩; exact b hd)]
    dsimp only
    have ht' : (realOs W).paths.normpath ((realOs W).paths.join t (joinWith 47 (nameParts i.name))) = rooted (rootOf t) (normParts t ++ nameParts i.name) := ht
    unfold extractTo; dsimp only
    rw [ht']
    generalize rooted (rootOf t) (normParts t ++ nameParts i.name) = q at x1 x2 ⊢
    have d1 : (realOs W).paths.dirname q = dirOf q := rfl
    have d2 : isDir (realOs W).os i = true := by show isDir posix i = true; rw [dir_posix]; simpa using hd
    have d3 : ∀ v v', W.paths.isdir q v = (.ok true, v') → (low (makeDir (realOs W) q) : Z U Unit) (z, v) = (.ok (), z, v') := by
      intro v v' hh
      have : (realOs W).paths.isdir q v = (.ok true, v') := hh
      simp [Wv.low, makeDir, bind_run, this, pure_run]
    rw [d1]
    by_cases hu : dirOf q = []
    · rw [if_pos hu] at x1; subst x1; simp only [hu, ne_eq, not_true_eq_false, if_false, bind_run, pure_run, d2, if_true, d3 _ _ x2]
    · rw [if_neg hu] at x1
      have x1' : (low ((realOs W).paths.exists_ (dirOf q)) : Z U Bool) (z, u) = (.ok true, z, u1) := by
        have : (realOs W).paths.exists_ (dirOf q) u = (.ok true, u1) := x1
        simp [Wv.low, this]
      simp only [hu, ne_eq, not_false_eq_true, if_true, bind_run, x1', Bool.true_eq_false, if_false, pure_run, d2, d3 _ _ x2]
end
end PyLean.TextLibs.Rt
