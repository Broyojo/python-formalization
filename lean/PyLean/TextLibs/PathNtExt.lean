import PyLean.TextLibs.PathPxExt

/-!
`ntpath.splitdrive` and `ntpath.splitext` (`Lib/ntpath.py:146-168`, `:245-250`, 3.15.2) for every argument, with the pure-Python
`splitroot` (`:174-216`) that they use where there is no `nt` module: the error of `os.fspath`, or the two parts of the `str` or `bytes`
it gives, of the same kind. `splitdrive_unique` and `splitextNt_unique` say that only the mirrors satisfy the statements, and the end
of the file refutes wrong functions.

Scope: a `str` or `bytes` is one that behaves as its text: an instance of a subclass that overrides something the bodies use
(`replace`, slicing, `==`, `upper`, `find`, `rfind`, `+`) is not modelled. `str.upper` in `:195` acts on eight characters; the only
character outside ASCII whose upper case contains `\`, `?`, `U`, `N` or `C` is U+0149, which becomes U+02BC and `N`, so `upperA` says
when the result is the prefix.
-/

namespace PyLean.TextLibs.Path

open PyLean

/-! ### The statements -/

def NoSep (l : List Nat) : Prop := ∀ c ∈ l, isSepN c = false

/-- `\\?\UNC\`, in any case and with either slash. -/
def ExtUnc (t : List Nat) : Prop := upperA (toBack t) = [92, 92, 63, 92, 85, 78, 67, 92]

/-- `s` is `pre ++ rest`, `pre` being `\\?\UNC\`, or else the two slashes that `s` begins with. -/
def NtPre (s pre rest : List Nat) : Prop :=
  s = pre ++ rest ∧ (ExtUnc pre ∨ ((∃ a b, pre = [a, b] ∧ isSepN a = true ∧ isSepN b = true) ∧ ¬∃ q r, s = q ++ r ∧ ExtUnc q))

/-- The drive, the root and the tail of a Windows path (`\` stands for either slash).
* `\\server\share\...`, `\\?\UNC\server\share\...`, `\\.\device\...`: the drive goes up to the second slash after the prefix, which is
  the root; it is the whole path when there is no such slash.
* One slash: the root is that slash.
* A character (no slash) and a colon: these two are the drive, and the root is the slash after them, if there is one.
* Otherwise all is the tail. -/
inductive NtRootShape : (s D R T : List Nat) → Prop where
  | share {s pre X Y Z : List Nat} {c d : Nat} : NtPre s pre (X ++ c :: (Y ++ d :: Z)) → NoSep X → isSepN c = true → NoSep Y → isSepN d = true →
    NtRootShape s (pre ++ X ++ c :: Y) [d] Z
  | noShare {s pre rest : List Nat} : NtPre s pre rest → (NoSep rest ∨ ∃ X c Y, rest = X ++ c :: Y ∧ NoSep X ∧ isSepN c = true ∧ NoSep Y) →
    NtRootShape s s [] []
  | rooted {c : Nat} {T : List Nat} : isSepN c = true → (∀ x r, T = x :: r → isSepN x = false) → NtRootShape (c :: T) [] [c] T
  | drive {c d : Nat} {T : List Nat} : isSepN c = false → isSepN d = true → NtRootShape (c :: 58 :: d :: T) [c, 58] [d] T
  | driveRel {c : Nat} {T : List Nat} : isSepN c = false → (∀ x r, T = x :: r → isSepN x = false) → NtRootShape (c :: 58 :: T) [c, 58] [] T
  | rel {s : List Nat} : (∀ x r, s = x :: r → isSepN x = false) → (∀ x r, s ≠ x :: 58 :: r) → NtRootShape s [] [] s

/-- `ntpath.splitdrive(p)`: the drive, and all that follows it. -/
def NtDriveShape (s D P : List Nat) : Prop := ∃ R T, NtRootShape s D R T ∧ P = R ++ T
def NtSplitdriveSpec : SplitFn → Prop := PairSpec NtDriveShape

/-- As `PxExtShape`, the last component beginning after the last `\` or `/`. -/
def NtExtShape (s R E : List Nat) : Prop :=
  R ++ E = s ∧ ∃ p T, s = p ++ T ∧ NoSep T ∧ (p = [] ∨ ∃ c, p.getLast? = some c ∧ isSepN c = true) ∧ ExtOf T E
def NtSplitextSpec : SplitFn → Prop := PairSpec NtExtShape

/-- `ntpath.splitdrive`, `:167-168`; `splitroot(p)` calls `os.fspath(p)`, `:178`. -/
def splitdriveNt (a : PathArg) : Py (PV × PV) := do
  let v ← fspath a
  let (drive, root, tail) := splitrootN v.s
  return (⟨v.isb, drive⟩, ⟨v.isb, root ++ tail⟩)
def splitdriveJ {σ : Type} : JArg σ → σ → Py (PV × PV) × σ := withPath splitdriveNt
/-- `ntpath.splitext`, `:245-250`: `splitextN` runs `:247-250` on the `str` or `bytes`. -/
def splitextNJ {σ : Type} : JArg σ → σ → Py (PV × PV) × σ := withPath splitextN

def NtSplitdriveAny : Prop :=
  NtSplitdriveSpec @splitdriveJ ∧ ∀ s D P, NtDriveShape s D P → D ++ P = s
def NtSplitextAny : Prop := NtSplitextSpec @splitextNJ

/-! ### `splitroot` -/

theorem findIdx_back (l : List Nat) : (toBack l).findIdx? (· == 92) = l.findIdx? isSepN := by
  rw [toBack, List.findIdx?_map]
  congr 1
  funext c
  by_cases h : c = 47
  · subst h; rfl
  · simp [isSepN, h]

theorem findFrom_back (l : List Nat) (n : Nat) : findFrom 92 (toBack l) n = ((l.drop n).findIdx? isSepN).map (· + n) := by
  rw [← findIdx_back, findFrom, toBack, toBack, List.map_drop]

theorem findIdx_noSep {l : List Nat} (h : NoSep l) : l.findIdx? isSepN = none := by
  rw [List.findIdx?_eq_none_iff]; exact h

theorem findIdx_cut {X Y : List Nat} {c : Nat} (h : NoSep X) (hc : isSepN c = true) : (X ++ c :: Y).findIdx? isSepN = some X.length := by
  rw [List.findIdx?_append, findIdx_noSep h]
  simp [List.findIdx?_cons, hc]

theorem back_sep {c : Nat} : (if c == 47 then 92 else c) = 92 ↔ isSepN c = true := by
  by_cases h : c = 47
  · subst h; simp [isSepN]
  · simp [h, isSepN]

theorem isSep_iff {c : Nat} : isSepN c = true ↔ c = 92 ∨ c = 47 := by simp [isSepN]
theorem notSep_iff {c : Nat} : isSepN c = false ↔ c ≠ 92 ∧ c ≠ 47 := by simp [isSepN]

/-- `splitroot` after two slashes. -/
theorem splitrootN_two {a b : Nat} {r : List Nat} (ha : isSepN a = true) (hb : isSepN b = true) {pre rest : List Nat}
    (h : NtPre (a :: b :: r) pre rest) :
    splitrootN (a :: b :: r) =
      match rest.findIdx? isSepN with
      | none => (a :: b :: r, [], [])
      | some i => match (rest.drop (i + 1)).findIdx? isSepN with
        | none => (a :: b :: r, [], [])
        | some j => (pre ++ rest.take (i + 1 + j), (rest.drop (i + 1 + j)).take 1, rest.drop (i + 1 + j + 1)) := by
  obtain ⟨e, hp⟩ := h
  have h0 : ((toBack (a :: b :: r)).head? == some 92) = true := by
    rcases isSep_iff.1 ha with rfl | rfl <;> rfl
  have h1 : (toBack (a :: b :: r)).getD 1 0 = 92 := by
    simp only [toBack, List.map_cons, List.getD_cons_succ, List.getD_cons_zero]; exact back_sep.2 hb
  have h2 : (toBack (a :: b :: r)).length > 1 := by simp [toBack]
  have hstart : (if (upperA ((toBack (a :: b :: r)).take 8) == [92, 92, 63, 92, 85, 78, 67, 92]) = true then 8 else 2) = pre.length := by
    rcases hp with hp | ⟨⟨x, y, rfl, _, _⟩, hn⟩
    · have hl : pre.length = 8 := by
        have := congrArg List.length hp
        simpa [upperA, toBack] using this
      have : (toBack (a :: b :: r)).take 8 = toBack pre := by
        rw [e, toBack, ← List.map_take, ← hl, List.take_left]; rfl
      rw [this, hp, hl]; rfl
    · rw [if_neg]
      · rfl
      · intro h
        refine hn ⟨(a :: b :: r).take 8, (a :: b :: r).drop 8, (List.take_append_drop _ _).symm, ?_⟩
        simp only [ExtUnc, toBack, List.map_take]
        simpa [toBack] using h
  unfold splitrootN
  simp only [h0, h1, ite_true, h2, and_self, beq_self_eq_true, hstart, findFrom_back]
  rw [e]
  have hd : ∀ n, (pre ++ rest).drop (pre.length + n) = rest.drop n := fun n => by
    rw [← List.drop_drop, List.drop_left]
  have hd0 : (pre ++ rest).drop pre.length = rest := List.drop_left
  rw [hd0]
  cases hi : rest.findIdx? isSepN with
  | none => rfl
  | some i =>
    simp only [Option.map_some]
    rw [show i + pre.length + 1 = pre.length + (i + 1) by omega, hd]
    cases hj : (rest.drop (i + 1)).findIdx? isSepN with
    | none => rfl
    | some j =>
      simp only [Option.map_some]
      rw [show j + (pre.length + (i + 1)) = pre.length + (i + 1 + j) by omega, hd, List.take_length_add_append,
        show pre.length + (i + 1 + j) + 1 = pre.length + (i + 1 + j + 1) by omega, hd]

/-- `NtPre` needs two slashes. -/
theorem ntPre_two {s pre rest : List Nat} (h : NtPre s pre rest) : ∃ a b r, s = a :: b :: r ∧ isSepN a = true ∧ isSepN b = true := by
  obtain ⟨e, hp | ⟨⟨a, b, rfl, ha, hb⟩, _⟩⟩ := h
  · match pre, hp with
    | [], hp => simp [ExtUnc, upperA, toBack] at hp
    | [_], hp => simp [ExtUnc, upperA, toBack] at hp
    | a :: b :: q, hp =>
      have key : ∀ c, (if 97 ≤ (if (c == 47) = true then 92 else c) ∧ (if (c == 47) = true then 92 else c) ≤ 122
          then (if (c == 47) = true then 92 else c) - 32 else (if (c == 47) = true then 92 else c)) = 92 → isSepN c = true := by
        intro c h
        by_cases h1 : c = 47
        · subst h1; rfl
        · have h1' : (c == 47) = false := by simpa using h1
          simp only [h1', Bool.false_eq_true, ite_false] at h
          split at h
          · have : c = 124 := by omega
            omega
          · simp [isSepN, h]
      simp only [ExtUnc, upperA, toBack, List.map_cons, List.cons.injEq] at hp
      exact ⟨a, b, q ++ rest, by rw [e]; rfl, key a hp.1, key b hp.2.1⟩
  · exact ⟨a, b, rest, by rw [e]; rfl, ha, hb⟩

theorem root_eq {s D R T : List Nat} (h : NtRootShape s D R T) : splitrootN s = (D, R, T) := by
  cases h with
  | @share _ pre X Y T c d hp hX hc hY hd =>
    obtain ⟨a, b, r, rfl, ha, hb⟩ := ntPre_two hp
    rw [splitrootN_two ha hb hp, findIdx_cut hX hc]
    have e1 : (X ++ c :: (Y ++ d :: T)).drop (X.length + 1) = Y ++ d :: T := by
      rw [show X ++ c :: (Y ++ d :: T) = (X ++ [c]) ++ (Y ++ d :: T) by simp, List.drop_left' (by simp)]
    have e2 : X ++ c :: (Y ++ d :: T) = (X ++ c :: Y) ++ d :: T := by simp
    have hl : (X ++ c :: Y).length = X.length + 1 + Y.length := by simp; omega
    simp only [e1, findIdx_cut hY hd]
    rw [e2, List.take_left' hl, List.drop_left' hl,
      show (X ++ c :: Y) ++ d :: T = ((X ++ c :: Y) ++ [d]) ++ T by simp, List.drop_left' (by simp; omega)]
    simp
  | @noShare _ pre rest hp hr =>
    obtain ⟨a, b, r, rfl, ha, hb⟩ := ntPre_two hp
    rw [splitrootN_two ha hb hp]
    rcases hr with h | ⟨X, c, Y, rfl, hX, hc, hY⟩
    · rw [findIdx_noSep h]
    · rw [findIdx_cut hX hc]
      have e1 : (X ++ c :: Y).drop (X.length + 1) = Y := by
        rw [show X ++ c :: Y = (X ++ [c]) ++ Y by simp, List.drop_left' (by simp)]
      simp only [e1, findIdx_noSep hY]
  | @rooted c _ hc hn =>
    cases T with
    | nil => rcases isSep_iff.1 hc with rfl | rfl <;> simp [splitrootN, toBack]
    | cons x r =>
      have h1 := notSep_iff.1 (hn x r rfl)
      rcases isSep_iff.1 hc with rfl | rfl <;> simp [splitrootN, toBack, h1.1, h1.2]
  | @drive c d _ hc hd =>
    have h0 : ¬(if c == 47 then 92 else c) = 92 := by rw [back_sep, hc]; simp
    have h1 : (if d == 47 then 92 else d) = 92 := back_sep.2 hd
    simp only [splitrootN, toBack, List.map_cons, List.head?_cons, List.getD_cons_succ, List.getD_cons_zero, h1]
    rw [if_neg (by simpa using h0)]
    simp
  | @driveRel c _ hc hn =>
    have h0 : ¬(if c == 47 then 92 else c) = 92 := by rw [back_sep, hc]; simp
    cases T with
    | nil =>
      simp only [splitrootN, toBack, List.map_cons, List.head?_cons, List.getD_cons_succ, List.getD_cons_zero]
      rw [if_neg (by simpa using h0)]
      simp
    | cons x r =>
      have h1 : ¬(if x == 47 then 92 else x) = 92 := by rw [back_sep, hn x r rfl]; simp
      simp only [splitrootN, toBack, List.map_cons, List.head?_cons, List.getD_cons_succ, List.getD_cons_zero]
      rw [if_neg (by simpa using h0)]
      simp only [beq_iff_eq] at h1
      simp [h1]
  | rel hn h58 =>
    match s, hn, h58 with
    | [], _, _ => simp [splitrootN, toBack]
    | c :: r, hn, h58 =>
      have h0 : ¬(if c == 47 then 92 else c) = 92 := by rw [back_sep, hn c r rfl]; simp
      simp only [splitrootN, toBack, List.map_cons, List.head?_cons]
      rw [if_neg (by simpa using h0)]
      rw [if_neg]
      cases r with
      | nil => simp
      | cons x r =>
        have hx : x ≠ 58 := fun e => h58 c r (by rw [e])
        simp only [List.map_cons, List.getD_cons_succ, List.getD_cons_zero, beq_iff_eq, not_and]
        intro _ h
        by_cases h47 : x = 47
        · subst h47; simp at h
        · simp [h47] at h; exact hx h

/-- A list has no separator, or is cut at the first one. -/
theorem sep_cut : ∀ l : List Nat, NoSep l ∨ ∃ X c Y, l = X ++ c :: Y ∧ NoSep X ∧ isSepN c = true
  | [] => .inl (by simp [NoSep])
  | c :: l => by
    cases hc : isSepN c with
    | true => exact .inr ⟨[], c, l, rfl, by simp [NoSep], hc⟩
    | false =>
      rcases sep_cut l with h | ⟨X, d, Y, rfl, hX, hd⟩
      · exact .inl (by simpa [NoSep, hc] using h)
      · exact .inr ⟨c :: X, d, Y, rfl, by simpa [NoSep, hc] using hX, hd⟩

theorem root_exists : ∀ s : List Nat, ∃ D R T, NtRootShape s D R T
  | [] => ⟨_, _, _, .rel (by simp) (by simp)⟩
  | c :: r => by
    cases hc : isSepN c with
    | true =>
      by_cases hx : ∀ x r', r = x :: r' → isSepN x = false
      · exact ⟨_, _, _, .rooted hc hx⟩
      · obtain ⟨x, r', rfl, hx2⟩ : ∃ x r', r = x :: r' ∧ isSepN x = true := by
          cases r with
          | nil => exact absurd (fun _ _ e => by cases e) hx
          | cons x r' =>
            refine ⟨x, r', rfl, ?_⟩
            cases h : isSepN x with
            | true => rfl
            | false => exact absurd (fun _ _ e => by cases e; exact h) hx
        obtain ⟨pre, rest, hp⟩ : ∃ pre rest, NtPre (c :: x :: r') pre rest := by
          by_cases h : ∃ q r, c :: x :: r' = q ++ r ∧ ExtUnc q
          · obtain ⟨q, r, e, h⟩ := h
            exact ⟨q, r, e, .inl h⟩
          · exact ⟨[c, x], r', rfl, .inr ⟨⟨c, x, rfl, hc, hx2⟩, h⟩⟩
        rcases sep_cut rest with h | ⟨X, d, Y, rfl, hX, hd⟩
        · exact ⟨_, _, _, .noShare hp (.inl h)⟩
        · rcases sep_cut Y with h | ⟨Y, d', Z, rfl, hY, hd'⟩
          · exact ⟨_, _, _, .noShare hp (.inr ⟨X, d, Y, rfl, hX, hd, h⟩)⟩
          · exact ⟨_, _, _, .share hp hX hd hY hd'⟩
    | false =>
      by_cases h : ∃ r', r = 58 :: r'
      · obtain ⟨r', rfl⟩ := h
        by_cases hx : ∀ x r, r' = x :: r → isSepN x = false
        · exact ⟨_, _, _, .driveRel hc hx⟩
        · simp only [Classical.not_forall] at hx
          obtain ⟨x, r, rfl, h⟩ := hx
          exact ⟨_, _, _, .drive hc (by simpa using h)⟩
      · refine ⟨_, _, _, .rel ?_ ?_⟩
        · intro x r' e; cases e; exact hc
        · intro x r' e; cases e; exact h ⟨r', rfl⟩

theorem root_shape (s : List Nat) : NtRootShape s (splitrootN s).1 (splitrootN s).2.1 (splitrootN s).2.2 := by
  obtain ⟨D, R, T, h⟩ := root_exists s
  rw [root_eq h]; exact h

theorem root_unique {s D R T D' R' T' : List Nat} (h : NtRootShape s D R T) (h' : NtRootShape s D' R' T') : D = D' ∧ R = R' ∧ T = T' := by
  have := (root_eq h).symm.trans (root_eq h')
  simpa using this

theorem root_concat {s D R T : List Nat} (h : NtRootShape s D R T) : D ++ R ++ T = s := by
  cases h with
  | share hp => rw [hp.1]; simp
  | noShare => simp
  | _ => simp

theorem ntSplitdriveAny_proven : NtSplitdriveAny := by
  refine ⟨pairSpec_withPath (Shape := NtDriveShape) (body := splitdriveNt) fun v => ⟨_, _, ?_, _, _, root_shape v.s, rfl⟩, ?_⟩
  · simp [splitdriveNt, fspath, bind, Except.bind, pure, Except.pure]
  · rintro s D P ⟨R, T, h, rfl⟩
    rw [← List.append_assoc]; exact root_concat h

theorem splitdrive_unique {F : SplitFn} (hF : NtSplitdriveSpec F) {σ : Type} (a : JArg σ) (s : σ) : F a s = splitdriveJ a s :=
  pair_unique (Shape := NtDriveShape) (fun _ _ _ _ _ h h' => by
    obtain ⟨R, T, h, rfl⟩ := h
    obtain ⟨R', T', h', rfl⟩ := h'
    obtain ⟨rfl, rfl, rfl⟩ := root_unique h h'
    exact ⟨rfl, rfl⟩) hF ntSplitdriveAny_proven.1 a s

/-! ### `splitext` -/

theorem nt_cut (s : List Nat) : ∃ p, s = p ++ s.drop (sepIdx s 92 (some 47) + 1).toNat ∧ NoSep (s.drop (sepIdx s 92 (some 47) + 1).toNat) ∧
    (p = [] ∨ ∃ c, p.getLast? = some c ∧ isSepN c = true) := by
  have g1 := rfind_ge 92 s
  have g2 := rfind_ge 47 s
  have l1 := rfind_lt 92 s
  have l2 := rfind_lt 47 s
  generalize hi : sepIdx s 92 (some 47) = i
  have hi' : i = max (rfind 92 s) (rfind 47 s) := hi.symm
  refine ⟨s.take (i + 1).toNat, (List.take_append_drop _ _).symm, fun c hc => ?_, ?_⟩
  · have a := not_mem_drop 92 s (i + 1).toNat (by omega)
    have b := not_mem_drop 47 s (i + 1).toNat (by omega)
    have h1 : c ≠ 92 := by rintro rfl; exact a hc
    have h2 : c ≠ 47 := by rintro rfl; exact b hc
    simp [isSepN, h1, h2]
  · by_cases h : i = -1
    · left; simp [h]
    · right
      obtain ⟨n, hn⟩ : ∃ n : Nat, i = n := ⟨i.toNat, by omega⟩
      have hnl : n < s.length := by omega
      refine ⟨s[n], ?_, ?_⟩
      · rw [show (i + 1).toNat = n + 1 by omega, List.getLast?_take]
        simp [List.getElem?_eq_getElem hnl]
      · have key : ∀ c, i = rfind c s → s[n] = c := by
          intro c e
          have := rfind_get c s (by omega)
          rw [← e, hn] at this
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hnl] using this
        rcases (show i = rfind 92 s ∨ i = rfind 47 s by omega) with e | e
        · rw [key 92 e]; rfl
        · rw [key 47 e]; rfl

theorem ntExt_shape (s : List Nat) : NtExtShape s (splitextL s 92 (some 47)).1 (splitextL s 92 (some 47)).2 := by
  obtain ⟨p, h1, h2, h3⟩ := nt_cut s
  have g1 := rfind_ge 92 s
  obtain ⟨a, b⟩ := ext_cases s 92 (some 47) (by simp only [sepIdx]; omega)
  exact ⟨a, p, _, h1, h2, h3, b⟩

/-- What follows the last separator is one list. -/
theorem ntTail_unique {p p' T T' : List Nat} (e : p ++ T = p' ++ T') (n : NoSep T) (n' : NoSep T')
    (l : p = [] ∨ ∃ c, p.getLast? = some c ∧ isSepN c = true) (l' : p' = [] ∨ ∃ c, p'.getLast? = some c ∧ isSepN c = true) : T = T' := by
  have key : ∀ {p p' T T' : List Nat}, p ++ T = p' ++ T' → NoSep T → (p' = [] ∨ ∃ c, p'.getLast? = some c ∧ isSepN c = true) → p'.length ≤ p.length := by
    intro p p' T T' e n l'
    rcases l' with rfl | ⟨c, l', hc⟩
    · simp
    · apply Nat.le_of_not_lt
      intro hlt
      obtain ⟨m, rfl⟩ : p <+: p' := List.prefix_of_prefix_length_le ⟨T, rfl⟩ ⟨T', e.symm⟩ (by omega)
      have hne : m ≠ [] := by rintro rfl; simp at hlt
      rw [List.append_assoc, List.append_cancel_left_eq] at e
      rw [getLast_app _ hne] at l'
      have := n c (e ▸ List.mem_append_left _ (List.mem_of_getLast? l'))
      rw [hc] at this; cases this
  have a := key e n l'
  have b := key e.symm n' l
  exact (List.append_inj e (by omega)).2

theorem ntExt_unique {s R E R' E' : List Nat} (h : NtExtShape s R E) (h' : NtExtShape s R' E') : R = R' ∧ E = E' := by
  obtain ⟨e, p, T, e1, n, l, c⟩ := h
  obtain ⟨e', p', T', e1', n', l', c'⟩ := h'
  obtain rfl := ntTail_unique (e1.symm.trans e1') n n' l l'
  obtain rfl := extOf_unique c c'
  exact ⟨List.append_cancel_right (e.trans e'.symm), rfl⟩

theorem ntSplitextAny_proven : NtSplitextAny := by
  refine pairSpec_withPath (Shape := NtExtShape) (body := splitextN) fun v => ⟨_, _, ?_, ntExt_shape v.s⟩
  simp [splitextN, fspath, bind, Except.bind, pure, Except.pure]

theorem splitextNt_unique {F : SplitFn} (hF : NtSplitextSpec F) {σ : Type} (a : JArg σ) (s : σ) : F a s = splitextNJ a s :=
  pair_unique (Shape := NtExtShape) (fun _ _ _ _ _ h h' => ntExt_unique h h') hF ntSplitextAny_proven a s

/-! ### Wrong functions -/

namespace WrongNt

open Wrong

/-- Always no drive, as `posixpath.splitdrive`. -/
def driveNone : SplitFn := onText fun s => ([], s)
/-- Drive letters only: no UNC share. -/
def driveNoUnc : SplitFn := onText fun s => match s with
  | a :: 58 :: r => ([a, 58], r)
  | s => ([], s)
/-- `\\?\UNC\` is not known, so `\\?\UNC` is taken for the share. -/
def driveNoExt : SplitFn := onText fun s =>
  match (s.drop 2).findIdx? isSepN with
  | some i => if (s.take 2).all isSepN then
      match (s.drop (i + 3)).findIdx? isSepN with
      | some j => (s.take (i + 3 + j), s.drop (i + 3 + j))
      | none => (s, [])
    else ((splitrootN s).1, s.drop (splitrootN s).1.length)
  | none => ((splitrootN s).1, s.drop (splitrootN s).1.length)
/-- The root is lost. -/
def driveNoRoot : SplitFn := onText fun s => ((splitrootN s).1, (splitrootN s).2.2)
/-- The root goes with the drive. -/
def driveRoot : SplitFn := onText fun s => ((splitrootN s).1 ++ (splitrootN s).2.1, (splitrootN s).2.2)

/-- `/` is no separator. -/
def extBackOnly : SplitFn := onText fun s => splitextL s 92 none

def back : JArg Nat := str [92, 92, 63, 92, 85, 110, 67, 92, 97, 92, 98, 92, 99]

theorem not_driveNone : ¬ NtSplitdriveSpec driveNone := fun h => by
  have := splitdrive_unique h (str [99, 58, 97]) 0; revert this; decide +kernel
theorem not_driveNoUnc : ¬ NtSplitdriveSpec driveNoUnc := fun h => by
  have := splitdrive_unique h (str [47, 47, 97, 47, 98, 47, 99]) 0; revert this; decide +kernel
theorem not_driveNoExt : ¬ NtSplitdriveSpec driveNoExt := fun h => by
  have := splitdrive_unique h back 0; revert this; decide +kernel
theorem not_driveNoRoot : ¬ NtSplitdriveSpec driveNoRoot := fun h => by
  have := splitdrive_unique h (str [47, 97]) 0; revert this; decide +kernel
theorem not_driveRoot : ¬ NtSplitdriveSpec driveRoot := fun h => by
  have := splitdrive_unique h (str [47, 97]) 0; revert this; decide +kernel
theorem not_driveStr : ¬ NtSplitdriveSpec (fun {σ} (a : JArg σ) s => match splitdriveJ a s with
    | (.ok (x, y), s) => (.ok (⟨false, x.s⟩, ⟨false, y.s⟩), s) | r => r) := fun h => by
  have := splitdrive_unique h (.val ⟨true, [97]⟩) 0; revert this; decide +kernel
theorem not_driveTypeError : ¬ NtSplitdriveSpec (splitTypeError @splitdriveJ) := fun h => by
  have := splitdrive_unique h (pl (.raised ⟨.valueError "x", false⟩)) 0; revert this; decide +kernel
theorem not_driveTwice : ¬ NtSplitdriveSpec (twice @splitdriveJ) := fun h => by
  have := splitdrive_unique h (pl (.path ⟨false, [97]⟩)) 0; revert this; decide +kernel

theorem not_ntExtNone : ¬ NtSplitextSpec extNone := fun h => by
  have := splitextNt_unique h (str [97, 46, 98]) 0; revert this; decide +kernel
theorem not_ntExtPx : ¬ NtSplitextSpec @splitextJ := fun h => by
  have := splitextNt_unique h (str [97, 46, 98, 92, 99]) 0; revert this; decide +kernel
theorem not_ntExtBackOnly : ¬ NtSplitextSpec extBackOnly := fun h => by
  have := splitextNt_unique h (str [97, 46, 98, 47, 99]) 0; revert this; decide +kernel
theorem not_ntExtFirst : ¬ NtSplitextSpec extFirst := fun h => by
  have := splitextNt_unique h (str [97, 46, 98, 46, 99]) 0; revert this; decide +kernel
theorem not_ntExtLeading : ¬ NtSplitextSpec extLeading := fun h => by
  have := splitextNt_unique h (str [46, 98]) 0; revert this; decide +kernel
theorem not_ntExtTypeError : ¬ NtSplitextSpec (splitTypeError @splitextNJ) := fun h => by
  have := splitextNt_unique h (pl (.raised ⟨.valueError "x", false⟩)) 0; revert this; decide +kernel

end WrongNt

end PyLean.TextLibs.Path
