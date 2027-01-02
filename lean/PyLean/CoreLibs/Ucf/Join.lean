import PyLean.CoreLibs.Ucf.Dec

/-! nfc_nfkc(): the loop with its places is the composition from left to right, and what is composed has the same decomposition. -/

namespace PyLean.CoreLibs.Ucf
open PyLean.CoreLibs PyLean.CoreLibs.Loop
variable (D : Db)

theorem find_cases (l : List Ucn.Reindex) (c : Nat) : Ucn.findIndex l c = -1 ∨ ∃ n : Nat, Ucn.findIndex l c = n := by
  induction l with
  | nil => exact .inl rfl
  | cons r l ih =>
    unfold Ucn.findIndex
    split
    · exact .inl rfl
    · split
      · exact .inl rfl
      · split
        · exact .inr ⟨_, rfl⟩
        · exact ih
theorem pair_eq (f : Nat) (c x : Nat) (h : Ucn.findIndex D.first c = f) :
    pair D c x = (let new := if Ucn.findIndex D.last x = -1 then 0 else composite D f (Ucn.findIndex D.last x).toNat; if new = 0 then none else some new) := by
  have e : ∀ n, composite D f n = D.compData (D.compIndex ((f * D.totalLast + n) / 4) * 4 + (f * D.totalLast + n) % 4) := by
    intro n
    unfold composite
    dsimp only
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold pair
  rw [h]
  by_cases a : Ucn.findIndex D.last x = -1
  · simp [a]
  · simp only [a, if_false, e, false_or, Int.toNat_natCast, show ¬ ((f : Int) = -1) by omega]
theorem pair_none (c x : Nat) (h : Ucn.findIndex D.first c = -1) : pair D c x = none := by unfold pair; simp [h]
theorem take_none (c : Nat) (h : Ucn.findIndex D.first c = -1) (l : List Nat) (comb : Nat) : take D c comb l = (c, l) := by
  induction l generalizing comb with
  | nil => rfl
  | cons x l ih =>
    unfold take
    rw [pair_none D c x h]
    simp only [ih]
    split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- The places of the characters that are marked, from i on -/
def places : Nat → List (Nat × Bool) → List Nat
  | _, [] => []
  | i, (_, b) :: l => if b then i :: places (i + 1) l else places (i + 1) l
def kept (l : List (Nat × Bool)) : List Nat := (l.filter fun p => !p.2).map (·.1)
theorem absorb_law (l : List Nat) (i f comb c : Nat) (sk : List Nat) (h : Ucn.findIndex D.first c = f) :
    ∃ (mk : List (Nat × Bool)) (tail : List Nat), l = mk.map (·.1) ++ tail ∧ take D c comb l = ((take D c comb l).1, kept mk ++ tail) ∧ absorb D l i f comb c sk = ((take D c comb l).1, sk ++ places i mk) ∧ ∀ p ∈ mk, p.2 = false → 0 < D.ccc p.1 := by
  induction l generalizing i f comb c sk with
  | nil => exact ⟨[], [], rfl, rfl, by simp [absorb, places, take], by simp⟩
  | cons x l ih =>
    have stop (t : take D c comb (x :: l) = (c, x :: l)) (a : absorb D (x :: l) i f comb c sk = (c, sk)) : ∃ (mk : List (Nat × Bool)) (tail : List Nat), x :: l = mk.map (·.1) ++ tail ∧ take D c comb (x :: l) = ((take D c comb (x :: l)).1, kept mk ++ tail) ∧ absorb D (x :: l) i f comb c sk = ((take D c comb (x :: l)).1, sk ++ places i mk) ∧ ∀ p ∈ mk, p.2 = false → 0 < D.ccc p.1 :=
      ⟨[], x :: l, rfl, by rw [t]; rfl, by rw [t, a]; simp [places], by simp⟩
    have keep (comb' : Nat) (z : 0 < D.ccc x) (t : take D c comb (x :: l) = ((take D c comb' l).1, x :: (take D c comb' l).2)) (a : absorb D (x :: l) i f comb c sk = absorb D l (i + 1) f comb' c sk) : ∃ (mk : List (Nat × Bool)) (tail : List Nat), x :: l = mk.map (·.1) ++ tail ∧ take D c comb (x :: l) = ((take D c comb (x :: l)).1, kept mk ++ tail) ∧ absorb D (x :: l) i f comb c sk = ((take D c comb (x :: l)).1, sk ++ places i mk) ∧ ∀ p ∈ mk, p.2 = false → 0 < D.ccc p.1 := by
      obtain ⟨mk, tail, e1, e2, e3, e4⟩ := ih (i + 1) f comb' c sk h
      have e2' : (take D c comb' l).2 = kept mk ++ tail := congrArg Prod.snd e2
      refine ⟨(x, false) :: mk, tail, by rw [e1]; rfl, by rw [t, e2']; rfl, by rw [t, a, e3]; rfl, ?_⟩
      intro p hp b; rw [List.mem_cons] at hp; rcases hp with rfl | hp
      · exact z
      · exact e4 p hp b
    by_cases a : comb ≠ 0 ∧ D.ccc x = 0
    · exact stop (by rw [take, if_pos a]) (by rw [absorb]; exact if_pos a)
    · by_cases b : comb ≠ 0 ∧ D.ccc x ≤ comb
      · exact keep comb (by omega) (by rw [take, if_neg a, if_pos b]) (by rw [absorb]; dsimp only; rw [if_neg a, if_pos b])
      · have p := pair_eq D f c x h
        have u : absorb D (x :: l) i f comb c sk = (let new := if Ucn.findIndex D.last x = -1 then 0 else composite D f (Ucn.findIndex D.last x).toNat
            if new = 0 then (if D.ccc x = 0 then (c, sk) else absorb D l (i + 1) f (D.ccc x) c sk)
            else if Ucn.findIndex D.first new = -1 then (new, sk ++ [i]) else absorb D l (i + 1) (Ucn.findIndex D.first new).toNat comb new (sk ++ [i])) := by
          rw [absorb]; dsimp only; rw [if_neg a, if_neg b]
        have v : take D c comb (x :: l) = (match pair D c x with | some z => take D z comb l | none => if D.ccc x = 0 then (c, x :: l) else ((take D c (D.ccc x) l).1, x :: (take D c (D.ccc x) l).2)) := by rw [take, if_neg a, if_neg b]; rfl
        generalize (if Ucn.findIndex D.last x = -1 then 0 else composite D f (Ucn.findIndex D.last x).toNat) = new at p u
        dsimp only at p u
        by_cases n : new = 0
        · rw [if_pos n] at p u
          rw [p] at v; dsimp only at v
          by_cases z : D.ccc x = 0
          · rw [if_pos z] at u v; exact stop v u
          · rw [if_neg z] at u v; exact keep (D.ccc x) (by omega) v u
        · rw [if_neg n] at p u
          rw [p] at v; dsimp only at v
          rcases find_cases D.first new with g | ⟨g, hg⟩
          · rw [if_pos g] at u
            rw [take_none D new g] at v
            exact ⟨[(x, true)], l, rfl, by rw [v]; rfl, by rw [u, v]; rfl, by simp⟩
          · rw [if_neg (by rw [hg]; omega), hg, Int.toNat_natCast] at u
            obtain ⟨mk, tail, e1, e2, e3, e4⟩ := ih (i + 1) g comb new (sk ++ [i]) hg
            have e2' : (take D new comb l).2 = kept mk ++ tail := congrArg Prod.snd e2
            refine ⟨(x, true) :: mk, tail, by rw [e1]; rfl, by rw [v]; exact Prod.ext rfl e2', by rw [u, v, e3]; simp [places], ?_⟩
            intro p hp b; rw [List.mem_cons] at hp; rcases hp with rfl | hp
            · simp at b
            · exact e4 p hp b
theorem places_ge (mk : List (Nat × Bool)) (i : Nat) : ∀ j ∈ places i mk, i ≤ j := by
  induction mk generalizing i with
  | nil => simp [places]
  | cons p mk ih =>
    obtain ⟨x, b⟩ := p
    intro j hj
    cases b with
    | true =>
      simp only [places, if_true, List.mem_cons] at hj
      rcases hj with rfl | hj
      · exact Nat.le_refl _
      · have := ih (i + 1) j hj; omega
    | false => simp only [places, Bool.false_eq_true, if_false] at hj; have := ih (i + 1) j hj; omega
theorem places_nodup (mk : List (Nat × Bool)) (i : Nat) : (places i mk).Nodup := by
  induction mk generalizing i with
  | nil => simp [places]
  | cons p mk ih =>
    obtain ⟨x, b⟩ := p
    cases b with
    | true =>
      simp only [places, if_true, List.nodup_cons]
      exact ⟨fun h => by have := places_ge mk (i + 1) i h; omega, ih _⟩
    | false => simp only [places, Bool.false_eq_true, if_false]; exact ih _
/-- The last one comes to the place of the one that is taken away. -/
theorem drop_perm (sk : List Nat) (i : Nat) (h : i ∈ sk) (nd : sk.Nodup) : ∃ n, sk.findIdx? (· == i) = some n ∧ ((sk.set n (sk.getD (sk.length - 1) 0)).dropLast).Nodup ∧ ∀ j, j ∈ (sk.set n (sk.getD (sk.length - 1) 0)).dropLast ↔ j ∈ sk ∧ j ≠ i := by
  obtain ⟨a, b, e, na⟩ : ∃ a b, sk = a ++ i :: b ∧ i ∉ a := by
    obtain ⟨a, b, e, n⟩ := List.append_of_mem h |>.elim fun a ⟨b, e⟩ => (⟨a, b, e, fun m => by rw [e] at nd; have := (List.nodup_append.1 nd).2.2 i m i (by simp); exact this rfl⟩ : ∃ a b, sk = a ++ i :: b ∧ i ∉ a)
    exact ⟨a, b, e, n⟩
  subst e
  have f : (a ++ i :: b).findIdx? (· == i) = some a.length := by
    rw [List.findIdx?_append]
    have : a.findIdx? (· == i) = none := by rw [List.findIdx?_eq_none_iff]; intro x hx; simp; rintro rfl; exact na hx
    rw [this]; simp [List.findIdx?_cons]
  refine ⟨a.length, f, ?_⟩
  rcases List.eq_nil_or_concat b with q | ⟨b', y, q⟩
  · subst q
    have : ((a ++ [i]).set a.length ((a ++ [i]).getD ((a ++ [i]).length - 1) 0)).dropLast = a := by simp
    rw [this]
    refine ⟨(List.nodup_append.1 nd).1, fun j => ?_⟩
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro m; exact ⟨.inl m, by rintro rfl; exact na m⟩
    · rintro ⟨m | m, n⟩
      · exact m
      · exact absurd m n
  · rw [List.concat_eq_append] at q; subst q
    have l : (a ++ i :: (b' ++ [y])).getD ((a ++ i :: (b' ++ [y])).length - 1) 0 = y := by
      rw [show a ++ i :: (b' ++ [y]) = (a ++ i :: b') ++ y :: [] by simp]; exact Ucn.getD_mid _ _ _ _ _ (by simp)
    have : ((a ++ i :: (b' ++ [y])).set a.length ((a ++ i :: (b' ++ [y])).getD ((a ++ i :: (b' ++ [y])).length - 1) 0)).dropLast = a ++ y :: b' := by
      rw [l, Ucn.set_mid _ _ _ _ _ rfl, show a ++ y :: (b' ++ [y]) = (a ++ y :: b') ++ [y] by simp, List.dropLast_concat]
    rw [this]
    have pm : (a ++ i :: (b' ++ [y])).Perm (i :: (a ++ y :: b')) := by
      refine List.perm_middle.trans (.cons i ?_)
      exact List.Perm.append_left a (List.perm_append_comm (l₁ := b') (l₂ := [y]))
    have nd' := pm.nodup_iff.1 nd
    rw [List.nodup_cons] at nd'
    refine ⟨nd'.2, fun j => ?_⟩
    rw [pm.mem_iff, List.mem_cons]
    constructor
    · intro m; exact ⟨.inr m, by rintro rfl; exact nd'.1 m⟩
    · rintro ⟨m | m, n⟩
      · exact absurd m n
      · exact m

/-! The composition -/
theorem take_length (l : List Nat) (c comb : Nat) : (take D c comb l).2.length ≤ l.length ∧ ((take D c comb l).2.length = l.length → take D c comb l = (c, l)) := by
  induction l generalizing c comb with
  | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | cons x l ih =>
    unfold take
    split
    · exact ⟨Nat.le_refl _, fun _ => rfl⟩
    · split
      · obtain ⟨a, b⟩ := ih c comb
        exact ⟨by simpa using a, fun h => by rw [b (by simpa using h)]⟩
      · split
        · rename_i z _
          obtain ⟨a, b⟩ := ih z comb
          exact ⟨by rw [List.length_cons]; omega, fun h => by rw [List.length_cons] at h; omega⟩
        · split
          · exact ⟨Nat.le_refl _, fun _ => rfl⟩
          · obtain ⟨a, b⟩ := ih c (D.ccc x)
            exact ⟨by simpa using a, fun h => by rw [b (by simpa using h)]⟩
/-- A leading consonant and a vowel -/
def LV (c v : Nat) : Prop := 0x1100 ≤ c ∧ c < 0x1113 ∧ 0x1161 ≤ v ∧ v < 0x1176
def Tail (t : Nat) : Prop := 0x11A7 < t ∧ t < 0x11C3
theorem compose_cases (n c : Nat) (l : List Nat) :
    (∃ v t l', l = v :: t :: l' ∧ LV c v ∧ Tail t ∧ composeN D (n + 1) (c :: l) = syllable (c - 0x1100) (v - 0x1161) (t - 0x11A7) :: composeN D n l') ∨
    (∃ v l', l = v :: l' ∧ LV c v ∧ (∀ t l'', l' = t :: l'' → ¬ Tail t) ∧ composeN D (n + 1) (c :: l) = syllable (c - 0x1100) (v - 0x1161) 0 :: composeN D n l') ∨
    ((∀ v l', l = v :: l' → ¬ LV c v) ∧ composeN D (n + 1) (c :: l) = (take D c 0 l).1 :: composeN D n (take D c 0 l).2) := by
  cases l with
  | nil => exact .inr (.inr ⟨by simp, rfl⟩)
  | cons v l =>
    by_cases a : LV c v
    · have a' : 0x1100 ≤ c ∧ c < 0x1113 ∧ 0x1161 ≤ v ∧ v < 0x1176 := a
      cases l with
      | nil => exact .inr (.inl ⟨v, [], rfl, a, by simp, by conv => lhs; unfold composeN
                                                            dsimp only; rw [if_pos a']; cases n <;> rfl⟩)
      | cons t l =>
        by_cases b : Tail t
        · have b' : 0x11A7 < t ∧ t < 0x11C3 := b
          exact .inl ⟨v, t, l, rfl, a, b, by rw [composeN]; dsimp only; rw [if_pos a', if_pos b']⟩
        · have b' : ¬ (0x11A7 < t ∧ t < 0x11C3) := b
          exact .inr (.inl ⟨v, t :: l, rfl, a, by rintro t' l' h; injection h with h; rw [← h]; exact b, by rw [composeN]; dsimp only; rw [if_pos a', if_neg b']⟩)
    · have a' : ¬ (0x1100 ≤ c ∧ c < 0x1113 ∧ 0x1161 ≤ v ∧ v < 0x1176) := a
      refine .inr (.inr ⟨by rintro v' l' h; injection h with h; rw [← h]; exact a, ?_⟩)
      conv => lhs; unfold composeN
      dsimp only; rw [if_neg a']
theorem compose_length (n : Nat) : ∀ l : List Nat, l.length ≤ n → (composeN D n l).length ≤ l.length ∧ ((composeN D n l).length = l.length → composeN D n l = l) := by
  induction n with
  | zero => intro l h; have : l = [] := List.length_eq_zero_iff.1 (by omega); subst this; exact ⟨Nat.le_refl _, fun _ => rfl⟩
  | succ n ih =>
    intro l h
    cases l with
    | nil => exact ⟨Nat.le_refl _, fun _ => rfl⟩
    | cons c l =>
      rw [List.length_cons] at h
      rcases compose_cases D n c l with ⟨v, t, l', rfl, _, _, e⟩ | ⟨v, l', rfl, _, _, e⟩ | ⟨_, e⟩ <;> rw [e]
      · simp only [List.length_cons] at h ⊢
        have := (ih l' (by omega)).1
        exact ⟨by omega, fun q => by omega⟩
      · simp only [List.length_cons] at h ⊢
        have := (ih l' (by omega)).1
        exact ⟨by omega, fun q => by omega⟩
      · obtain ⟨t1, t2⟩ := take_length D l c 0
        obtain ⟨i1, i2⟩ := ih (take D c 0 l).2 (by omega)
        simp only [List.length_cons]
        refine ⟨by omega, fun q => ?_⟩
        have e1 := t2 (by omega)
        rw [i2 (by omega), e1]

theorem turn_lvt (data : List Nat) (i : Nat) (out : List Nat) (over : Bool) (c v t : Nat) (h : i + 2 < data.length) (g : data.getD i 0 = c) (g2 : data.getD (i + 1) 0 = v) (g3 : data.getD (i + 2) 0 = t) (a : LV c v) (b : Tail t) :
    joinTurn D data (i, out, [], over) = .inl (i + 3, out ++ [syllable (c - 0x1100) (v - 0x1161) (t - 0x11A7)], [], over || decide (data.length ≤ out.length)) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2⟩ := b
  unfold joinTurn
  dsimp only
  rw [if_pos (show i < data.length by omega)]
  simp only [List.findIdx?_nil]
  rw [g, g2, g3, if_pos ⟨a1, by omega, by omega, a3, by omega⟩, if_pos ⟨h, b1, by omega⟩]
  unfold syllable; rfl
theorem syllable_zero (l v : Nat) : syllable l v 0 = 0xAC00 + (l * 21 + v) * 28 := Nat.add_zero _
theorem turn_lv (data : List Nat) (i : Nat) (out : List Nat) (over : Bool) (c v : Nat) (h : i + 1 < data.length) (g : data.getD i 0 = c) (g2 : data.getD (i + 1) 0 = v) (a : LV c v) (b : ¬ (i + 2 < data.length ∧ Tail (data.getD (i + 2) 0))) :
    joinTurn D data (i, out, [], over) = .inl (i + 2, out ++ [syllable (c - 0x1100) (v - 0x1161) 0], [], over || decide (data.length ≤ out.length)) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  rw [syllable_zero]
  unfold joinTurn
  dsimp only
  rw [if_pos (show i < data.length by omega)]
  simp only [List.findIdx?_nil]
  rw [g, g2, if_pos ⟨a1, by omega, h, a3, by omega⟩, if_neg fun q => b ⟨q.1, q.2.1, by have := q.2.2; omega⟩]
/-- The loop does it. -/
theorem join_law (st : Starts D) (data : List Nat) (m : Nat) : ∀ (pre : List Nat) (mk : List (Nat × Bool)) (tail out sk : List Nat) (over : Bool) (n : Nat), (mk.map (·.1) ++ tail).length ≤ m → data = pre ++ (mk.map (·.1) ++ tail) →
    (∀ p ∈ mk, p.2 = false → 0 < D.ccc p.1) → sk.Nodup → (∀ j, j ∈ sk ↔ j ∈ places pre.length mk) → (kept mk ++ tail).length ≤ n → ∃ o, Runs (joinTurn D data) (pre.length, out, sk, over) (out ++ composeN D n (kept mk ++ tail), o) := by
  induction m with
  | zero =>
    intro pre mk tail out sk over n h e _ _ _ _
    have : mk.map (·.1) ++ tail = [] := List.length_eq_zero_iff.1 (by omega)
    obtain ⟨a, b⟩ := List.append_eq_nil_iff.1 this
    have a := List.map_eq_nil_iff.1 a
    subst a b
    refine ⟨over, .stop ?_⟩
    subst e
    simp [joinTurn, kept]; cases n <;> rfl
  | succ m ih =>
    intro pre mk tail out sk over n h e h1 h2 h3 h4
    -- one character that goes to the output as it is
    have one (c : Nat) (l : List Nat) (e' : data = pre ++ c :: l) (no : sk.findIdx? (· == pre.length) = none) (nl : ∀ v l', l = v :: l' → ¬ LV c v) :
        joinTurn D data (pre.length, out, sk, over) = (let f := Ucn.findIndex D.first c; if f = -1 then .inl (pre.length + 1, out ++ [c], sk, over || decide (data.length ≤ out.length)) else .inl (pre.length + 1, out ++ [(absorb D l (pre.length + 1) f.toNat 0 c sk).1], (absorb D l (pre.length + 1) f.toNat 0 c sk).2, over || decide (data.length ≤ out.length))) := by
      have g : data.getD pre.length 0 = c := by rw [e']; exact Ucn.getD_mid _ _ _ _ _ rfl
      have lt : pre.length < data.length := by rw [e']; simp
      have dr : data.drop (pre.length + 1) = l := by rw [e', ← List.drop_drop, List.drop_left]; rfl
      unfold joinTurn
      dsimp only
      rw [if_pos lt, no]
      dsimp only
      rw [g, if_neg, dr]
      rintro ⟨a, b, c1, d, e1⟩
      cases l with
      | nil => rw [e'] at c1; simp at c1
      | cons v l' =>
        have g2 : data.getD (pre.length + 1) 0 = v := by rw [e', show pre ++ c :: v :: l' = (pre ++ [c]) ++ v :: l' by simp]; exact Ucn.getD_mid _ _ _ _ _ (by simp)
        rw [g2] at d e1
        exact nl v l' rfl ⟨a, by omega, d, by omega⟩
    cases mk with
    | cons p mk =>
      obtain ⟨x, b⟩ := p
      simp only [List.map_cons, List.cons_append, List.length_cons] at h e
      have e2 : data = (pre ++ [x]) ++ (mk.map (·.1) ++ tail) := by rw [e]; simp
      have len : (pre ++ [x]).length = pre.length + 1 := by simp
      cases b with
      | true =>
        have i : pre.length ∈ sk := by rw [h3]; simp [places]
        obtain ⟨k, a1, a2, a3⟩ := drop_perm sk _ i h2
        obtain ⟨o, r⟩ := ih (pre ++ [x]) mk tail out _ over n (by omega) e2 (fun p hp => h1 p (by simp [hp])) a2 (fun j => by
          rw [a3, h3, len]
          simp only [places, if_true, List.mem_cons]
          constructor
          · rintro ⟨q | q, ne⟩
            · exact absurd q ne
            · exact q
          · intro q; exact ⟨.inr q, by have := places_ge _ _ j q; omega⟩) (by simpa [kept] using h4)
        rw [len] at r
        refine ⟨o, .again ?_ (by simpa [kept] using r)⟩
        have lt : pre.length < data.length := by rw [e]; simp
        unfold joinTurn
        dsimp only
        rw [if_pos lt, a1]
        rfl
      | false =>
        have pos : 0 < D.ccc x := h1 (x, false) (by simp) rfl
        have no : sk.findIdx? (· == pre.length) = none := by
          rw [List.findIdx?_eq_none_iff]; intro j hj; rw [h3] at hj
          simp only [places, Bool.false_eq_true, if_false] at hj
          have := places_ge _ _ j hj; simp; omega
        have nj : ∀ v l', mk.map (·.1) ++ tail = v :: l' → ¬ LV x v := by
          rintro v l' _ ⟨a, b, _⟩
          have := st.jamo (x - 0x1100) (by omega)
          rw [show 0x1100 + (x - 0x1100) = x by omega] at this; omega
        have nf : Ucn.findIndex D.first x = -1 := by
          by_cases q : Ucn.findIndex D.first x = -1
          · exact q
          · have := st.first x q; omega
        have k4 : kept ((x, false) :: mk) = x :: kept mk := rfl
        rw [k4, List.cons_append, List.length_cons] at h4
        cases n with
        | zero => omega
        | succ n =>
          obtain ⟨o, r⟩ := ih (pre ++ [x]) mk tail (out ++ [x]) sk (over || decide (data.length ≤ out.length)) n (by omega) e2 (fun p hp => h1 p (by simp [hp])) h2 (fun j => by rw [h3, len]; simp [places]) (by omega)
          rw [len] at r
          refine ⟨o, .again (by rw [one x _ e no nj]; dsimp only; rw [if_pos nf]) ?_⟩
          have cc : composeN D (n + 1) (x :: (kept mk ++ tail)) = x :: composeN D n (kept mk ++ tail) := by
            rcases compose_cases D n x (kept mk ++ tail) with ⟨v, t, l', _, a, _⟩ | ⟨v, l', _, a, _⟩ | ⟨_, e⟩
            · exact absurd a (fun ⟨a, b, _⟩ => by have := st.jamo (x - 0x1100) (by omega); rw [show 0x1100 + (x - 0x1100) = x by omega] at this; omega)
            · exact absurd a (fun ⟨a, b, _⟩ => by have := st.jamo (x - 0x1100) (by omega); rw [show 0x1100 + (x - 0x1100) = x by omega] at this; omega)
            · rw [e, take_none D x nf]
          rw [k4, List.cons_append, cc]
          simpa using r
    | nil =>
      have sk0 : sk = [] := by
        cases sk with
        | nil => rfl
        | cons j sk => have := (h3 j).1 (by simp); simp [places] at this
      subst sk0
      simp only [List.map_nil, List.nil_append] at h e
      cases tail with
      | nil =>
        refine ⟨over, .stop ?_⟩
        subst e
        simp [joinTurn, kept]; cases n <;> rfl
      | cons c l =>
        simp only [kept, List.filter_nil, List.map_nil, List.nil_append, List.length_cons] at h4 h ⊢
        cases n with
        | zero => omega
        | succ n =>
          have g : data.getD pre.length 0 = c := by rw [e]; exact Ucn.getD_mid _ _ _ _ _ rfl
          have lt : pre.length < data.length := by rw [e]; simp
          rcases compose_cases D n c l with ⟨v, t, l', rfl, ⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, cc⟩ | ⟨v, l', rfl, ⟨a1, a2, a3, a4⟩, nt, cc⟩ | ⟨nl, cc⟩ <;> rw [cc]
          · have g2 : data.getD (pre.length + 1) 0 = v := by rw [e, show pre ++ c :: v :: t :: l' = (pre ++ [c]) ++ v :: (t :: l') by simp]; exact Ucn.getD_mid _ _ _ _ _ (by simp)
            have g3 : data.getD (pre.length + 2) 0 = t := by rw [e, show pre ++ c :: v :: t :: l' = (pre ++ [c, v]) ++ t :: l' by simp]; exact Ucn.getD_mid _ _ _ _ _ (by simp)
            simp only [List.length_cons] at h h4
            obtain ⟨o, r⟩ := ih (pre ++ [c, v, t]) [] l' (out ++ [syllable (c - 0x1100) (v - 0x1161) (t - 0x11A7)]) [] (over || decide (data.length ≤ out.length)) n (by simp; omega) (by rw [e]; simp) (by simp) (by simp) (by simp [places]) (by simp [kept]; omega)
            exact ⟨o, .again (turn_lvt D data _ out over c v t (by rw [e]; simp) g g2 g3 ⟨a1, a2, a3, a4⟩ ⟨b1, b2⟩) (by simpa [kept] using r)⟩
          · have g2 : data.getD (pre.length + 1) 0 = v := by rw [e, show pre ++ c :: v :: l' = (pre ++ [c]) ++ v :: l' by simp]; exact Ucn.getD_mid _ _ _ _ _ (by simp)
            simp only [List.length_cons] at h h4
            obtain ⟨o, r⟩ := ih (pre ++ [c, v]) [] l' (out ++ [syllable (c - 0x1100) (v - 0x1161) 0]) [] (over || decide (data.length ≤ out.length)) n (by simp; omega) (by rw [e]; simp) (by simp) (by simp) (by simp [places]) (by simp [kept]; omega)
            refine ⟨o, .again (turn_lv D data _ out over c v (by rw [e]; simp) g g2 ⟨a1, a2, a3, a4⟩ ?_) (by simpa [kept] using r)⟩
            rintro ⟨q1, q2⟩
            cases l' with
            | nil => rw [e] at q1; simp at q1
            | cons t l'' =>
              have g3 : data.getD (pre.length + 2) 0 = t := by rw [e, show pre ++ c :: v :: t :: l'' = (pre ++ [c, v]) ++ t :: l'' by simp]; exact Ucn.getD_mid _ _ _ _ _ (by simp)
              rw [g3] at q2; exact nt t l'' rfl q2
          · have step := one c l e (by simp) nl
            have tl := (take_length D l c 0).1
            rcases find_cases D.first c with f | ⟨f, hf⟩
            · obtain ⟨o, r⟩ := ih (pre ++ [c]) [] l (out ++ [c]) [] (over || decide (data.length ≤ out.length)) n (by simp; omega) (by rw [e]; simp) (by simp) (by simp) (by simp [places]) (by simp [kept]; omega)
              refine ⟨o, .again (by rw [step]; dsimp only; rw [if_pos f]) ?_⟩
              rw [take_none D c f]; simpa [kept] using r
            · obtain ⟨mk, tail, e1, e2, e3, e4⟩ := absorb_law D l (pre.length + 1) f 0 c [] hf
              have e2' : (take D c 0 l).2 = kept mk ++ tail := congrArg Prod.snd e2
              obtain ⟨o, r⟩ := ih (pre ++ [c]) mk tail (out ++ [(take D c 0 l).1]) (places (pre.length + 1) mk) (over || decide (data.length ≤ out.length)) n (by rw [← e1]; omega) (by rw [e, ← e1]; simp) e4 (places_nodup _ _) (by simp) (by rw [← e2']; omega)
              refine ⟨o, .again (by rw [step]; dsimp only; rw [if_neg (by rw [hf]; omega), hf, Int.toNat_natCast, e3]) ?_⟩
              rw [e2']; simpa using r
theorem join_over (data : List Nat) (p : Joining) (r : List Nat × Bool) (h : Runs (joinTurn D data) p r) (a : p.2.1.length ≤ p.1) (b : p.2.2.2 = false) : r.2 = false := by
  induction h with
  | @stop p r h =>
    obtain ⟨i, out, sk, over⟩ := p
    unfold joinTurn at h
    dsimp only at h a b
    split at h
    · exfalso
      split at h
      · simp at h
      · split at h
        · split at h <;> simp at h
        · split at h <;> simp at h
    · injection h with h; rw [← h]; exact b
  | @again p q r h _ ih =>
    obtain ⟨i, out, sk, over⟩ := p
    unfold joinTurn at h
    dsimp only at h a b
    subst b
    split at h
    · rename_i lt
      have no : ¬ data.length ≤ out.length := by omega
      split at h
      · injection h with h; subst h; exact ih (by dsimp only; omega) rfl
      · split at h
        · split at h <;> (injection h with h; subst h; exact ih (by simp; omega) (by simp [no]))
        · split at h <;> (injection h with h; subst h; exact ih (by simp; omega) (by simp [no]))
    · simp at h

/-! nfc_nfkc() -/
variable (self : Self) (k : Bool) (W : Env)
theorem nfc_cases (n : Nat) (s : List Nat) (r : Except Fail (List Nat)) (o : Bool) (log : List Ev) (h : nfc W D self k n s = some (r, o, log)) : Tidy W (r, o, log) ∧
    ∀ r', r = .ok r' → ∃ l out o', Full D self k s l ∧ Runs (joinTurn D (canon D l)) (0, [], [], false) (out, o') ∧ r' = if out.length = (canon D l).length then canon D l else out := by
  unfold nfc at h
  cases a : nfd W D self k n s with
  | none => rw [a] at h; simp at h
  | some q =>
    obtain ⟨r0, o0, log0⟩ := q
    rw [a] at h
    obtain ⟨rfl, c⟩ := nfd_cases D self k W n s r0 o0 log0 a
    rcases c with ⟨l, fl, rfl, lg, ns, _, m, all⟩ | ⟨e, rfl, f⟩
    · dsimp only at h
      have l1 := lg.ask (.new (canon D l).length) (fun _ => rfl) (fun _ => rfl) ⟨W log0 (.new (canon D l).length true), false, true⟩ rfl
      have n1 : NoStr (ask W log0 (.new (canon D l).length)).2 := ns.add (by simp)
      cases b : ask W log0 (.new (canon D l).length) with
      | mk ok log1 =>
        have o1 : W log0 (.new (canon D l).length true) = ok := congrArg Prod.fst b
        have o2 : log0 ++ [.new (canon D l).length ok] = log1 := by rw [← o1]; exact congrArg Prod.snd b
        rw [b] at h l1 n1
        rw [o1] at l1
        dsimp only at h l1 n1
        cases ok with
        | false =>
          simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨tidy_fail ⟨l1.give .drop rfl rfl, ?_⟩, by simp⟩
          have := n1.add (e := .drop) (by simp)
          exact ⟨fun h => by simp at h, fun ⟨x, h⟩ => absurd h (this x)⟩
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, if_false, Option.map_eq_some_iff] at h
          obtain ⟨⟨out, o'⟩, h1, h2⟩ := h
          have rn := (turns_iff _ _ _).1 ⟨n, h1⟩
          have ov : o' = false := join_over D _ _ _ rn (by simp) rfl
          dsimp only at h2
          split at h2 <;> rename_i eq
          · simp at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
            subst ov
            refine ⟨tidy_ok (l1.give .freeOut rfl rfl) ⟨m + 1, true, ?_⟩, fun r' hr => ⟨l, out, _, fl, rn, by injection hr with hr; rw [if_pos eq, hr]⟩⟩
            rw [← o2]; simp [all, Ev.answer, List.replicate_succ']
          · have l2 := l1.give .drop rfl rfl
            have l3 := l2.ask (.str out) (fun _ => rfl) (fun _ => rfl) ⟨true, false, W (log1 ++ [.drop]) (.str out true)⟩ rfl
            cases c : ask W (log1 ++ [.drop]) (.str out) with
            | mk ok log2 =>
              have p1 : W (log1 ++ [.drop]) (.str out true) = ok := congrArg Prod.fst c
              have p2 : (log1 ++ [.drop]) ++ [.str out ok] = log2 := by rw [← p1]; exact congrArg Prod.snd c
              rw [c] at h2 l3
              rw [p1] at l3
              dsimp only at h2 l3
              have l4 := l3.give .freeOut rfl rfl
              cases ok with
              | true =>
                simp at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
                subst ov
                refine ⟨tidy_ok l4 ⟨m + 2, true, ?_⟩, fun r' hr => ⟨l, out, _, fl, rn, by injection hr with hr; rw [if_neg eq, hr]⟩⟩
                rw [← p2, ← o2]; simp [all, Ev.answer, List.replicate_succ']; rfl
              | false =>
                simp at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
                subst ov
                exact ⟨tidy_fail ⟨l4, by simp only [true_iff]; exact ⟨out, by rw [← p2]; simp⟩⟩, by simp⟩
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨tidy_fail f, by simp⟩
theorem join_all (st : Starts D) (t : List Nat) : ∃ o, Runs (joinTurn D t) (0, [], [], false) (compose D t, o) := by
  obtain ⟨o, r⟩ := join_law D st t t.length [] [] t [] [] false t.length (by simp) (by simp) (by simp) (by simp) (by simp [places]) (by simp [kept])
  exact ⟨o, by simpa [kept, compose] using r⟩
theorem nfc_value (st : Starts D) (t out r : List Nat) (o : Bool) (h : Runs (joinTurn D t) (0, [], [], false) (out, o)) (e : r = if out.length = t.length then t else out) : r = compose D t := by
  obtain ⟨o', g⟩ := join_all D st t
  have := runs_det h g
  injection this with q _
  subst q
  rw [e]; split
  · rename_i z; exact ((compose_length D t.length t (Nat.le_refl _)).2 z).symm
  · rfl
/-- From the result of nfd_nfkd() on -/
theorem nfc_ends_of (s t : List Nat) (o o' : Bool) (log : List Ev) (n m : Nat) (out : List Nat) (h : nfd W D self k n s = some (.ok t, o, log)) (g : turns (joinTurn D t) m (0, [], [], o) = some (out, o')) (up : ∀ j, nfd W D self k (n + j) s = some (.ok t, o, log)) :
    ∃ r, nfc W D self k (n + m) s = some r := by
  unfold nfc
  rw [up m]
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · rw [Nat.add_comm, turns_more g]; exact ⟨_, rfl⟩
theorem nfd_more (n : Nat) (s : List Nat) (r : Result) (h : nfd W D self k n s = some r) (j : Nat) : nfd W D self k (n + j) s = some r := by
  unfold nfd at h ⊢
  dsimp only at h ⊢
  generalize (if s.length > 10 then (if s.length ≤ 2 ^ 63 - 1 - 10 then s.length + 10 else s.length) else s.length * 2) = space at h ⊢
  split at h
  · rename_i a; rw [if_pos a]; exact h
  · rename_i a
    rw [if_neg a]
    split at h
    · simp at h
    · rename_i b; rw [turns_more b]; exact h
    · rename_i b
      rw [turns_more b]
      dsimp only
      split at h
      · rename_i c; rw [if_pos c]; exact h
      · rename_i c
        rw [if_neg c]
        rw [Option.map_eq_some_iff] at h
        obtain ⟨q, c1, c2⟩ := h
        rw [turns_more c1]; exact congrArg some c2
theorem nfc_ends (st : Starts D) (s l : List Nat) (h : Full D self k s l) : ∃ n r, nfc W D self k n s = some r := by
  obtain ⟨n, ⟨r, o, log⟩, a⟩ := nfd_ends D self k W s l h
  cases r with
  | error e => exact ⟨n, _, by unfold nfc; rw [a]⟩
  | ok t =>
    have o0 : o = false := (nfd_cases D self k W n s _ o log a).1
    subst o0
    obtain ⟨o', r⟩ := join_all D st t
    obtain ⟨m, g⟩ := (turns_iff _ _ _).2 r
    obtain ⟨r, e⟩ := nfc_ends_of D self k W s t false o' log n m _ a g (nfd_more D self k W n s _ a)
    exact ⟨_, r, e⟩

/-! With memory for all -/
theorem no_fail {e : Fail} {log : List Ev} (h : Failed plenty e log) : False := by
  obtain ⟨n, a⟩ := h.1.asked
  have : false ∈ log.filterMap Ev.answer := by rw [a]; simp
  obtain ⟨v, v1, v2⟩ := List.mem_filterMap.1 this
  obtain ⟨p, q, e⟩ := List.append_of_mem v1
  have := h.1.honest p v q false e v2
  simp [plenty] at this
theorem nfd_plenty (s t : List Nat) : Gives nfd plenty D self k s t ↔ ∃ l, Full D self k s l ∧ t = canon D l := by
  constructor
  · exact nfd_ok D self k plenty s t
  · rintro ⟨l, a, rfl⟩
    obtain ⟨n, ⟨r, o, log⟩, b⟩ := nfd_ends D self k plenty s l a
    obtain ⟨_, ⟨l', c, rfl, _⟩ | ⟨e, _, f⟩⟩ := nfd_cases D self k plenty n s r o log b
    · rw [full_det D self k a c]; exact ⟨n, o, log, b⟩
    · exact (no_fail f).elim
theorem not_failed {r : Except Fail (List Nat)} {o : Bool} {log : List Ev} (h : Tidy plenty (r, o, log)) : ∃ t, r = .ok t := by
  cases r with
  | ok t => exact ⟨t, rfl⟩
  | error e =>
    obtain ⟨n, a⟩ := h.asked
    have : false ∈ log.filterMap Ev.answer := by
      have a : log.filterMap Ev.answer = List.replicate n true ++ [false] := a
      rw [a]; simp
    obtain ⟨v, v1, v2⟩ := List.mem_filterMap.1 this
    obtain ⟨p, q, e⟩ := List.append_of_mem v1
    have := h.honest p v q false e v2
    simp [plenty] at this
theorem nfc_plenty (s r : List Nat) : Gives nfc plenty D self k s r ↔ ∃ l out o, Full D self k s l ∧ Runs (joinTurn D (canon D l)) (0, [], [], false) (out, o) ∧ r = if out.length = (canon D l).length then canon D l else out := by
  constructor
  · rintro ⟨n, o, log, h⟩; exact (nfc_cases D self k plenty n s _ o log h).2 r rfl
  · rintro ⟨l, out, o, a, b, c⟩
    obtain ⟨n, o1, log, d⟩ := (nfd_plenty D self k s _).2 ⟨l, a, rfl⟩
    have o0 : o1 = false := (nfd_cases D self k plenty n s _ o1 log d).1
    subst o0
    obtain ⟨m, g⟩ := (turns_iff _ _ _).2 b
    obtain ⟨⟨r', o', log'⟩, e⟩ := nfc_ends_of D self k plenty s _ false o log n m out d g (nfd_more D self k plenty n s _ d)
    obtain ⟨t1, t2⟩ := nfc_cases D self k plenty _ s r' o' log' e
    obtain ⟨t, rfl⟩ := not_failed t1
    obtain ⟨l2, out2, o2, u1, u2, u3⟩ := t2 t rfl
    rw [← full_det D self k a u1] at u2 u3
    have := runs_det b u2; injection this with q _; subst q
    rw [← c] at u3; subst u3
    exact ⟨_, _, _, e⟩

/-! The same decomposition -/
theorem full_app {a b x y : List Nat} (h : Full D self k a x) (g : Full D self k b y) : Full D self k (a ++ b) (x ++ y) := by
  induction h with
  | nil => exact g
  | hangul p q r _ ih => have := Full.hangul p q r ih; simpa using this
  | change p q _ ih => exact .change p q ih
  | maps p q r _ ih => exact .maps p q r (by simpa using ih)
  | stays p q r _ ih => exact .stays p q r ih
theorem jamo_of (l v t : Nat) (a : l < 19) (b : v < 21) (c : t < 28) : ∀ x ∈ jamo l v t, Jamo x := by
  intro x h; unfold jamo at h; unfold Jamo
  split at h
  · simp at h; omega
  · simp at h; omega
/-- What is left has no decomposition. -/
theorem full_stays (j : JamoStay D self k) {a x : List Nat} (h : Full D self k a x) : ∀ c ∈ x, Full D self k [c] [c] := by
  induction h with
  | nil => simp
  | hangul p q r _ ih => intro c hc; rw [List.mem_append] at hc; exact hc.elim (fun z => j c (jamo_of _ _ _ p q r c z)) (ih c)
  | change _ _ _ ih => exact ih
  | maps _ _ _ _ ih => exact ih
  | stays p q r _ ih =>
    intro c hc; rw [List.mem_cons] at hc; rcases hc with rfl | hc
    · exact .stays p q r .nil
    · exact ih c hc
theorem full_self (x : List Nat) (h : ∀ c ∈ x, Full D self k [c] [c]) : Full D self k x x := by
  induction x with
  | nil => exact .nil
  | cons c x ih => exact full_app D self k (h c (by simp)) (ih fun d hd => h d (by simp [hd]))
theorem canon_mem (l : List Nat) (c : Nat) : c ∈ canon D l ↔ c ∈ l := by
  have i (c x : Nat) (l : List Nat) : x ∈ ins D c l ↔ x = c ∨ x ∈ l := by
    induction l with
    | nil => simp [ins]
    | cons y l ih => unfold ins; split <;> simp [ih, or_left_comm]
  induction l with
  | nil => simp
  | cons d l ih => rw [canon_cons, List.mem_cons]; exact (i d c _).trans (or_congr Iff.rfl ih)
theorem pass (x : Nat) (K : List Nat) (h : ∀ y ∈ K, 0 < D.ccc y ∧ D.ccc y < D.ccc x) (p q : List Nat) : canon D (p ++ (x :: (K ++ q))) = canon D (p ++ (K ++ x :: q)) := by
  apply canon_right
  induction K with
  | nil => rfl
  | cons y K ih =>
    have := ih fun z hz => h z (by simp [hz])
    rw [List.cons_append, List.cons_append, canon_cons, canon_cons, canon_cons, ← this, canon_cons]
    exact ins_swap D x y (h y (by simp)) _
theorem take_same (u : Undone D self k) (l : List Nat) (c comb : Nat) (lc K : List Nat) (hc : Full D self k [c] lc) (hl : ∀ x ∈ l, Full D self k [x] [x]) (h0 : comb = 0 → K = []) (hK : ∀ y ∈ K, 0 < D.ccc y ∧ D.ccc y ≤ comb) :
    ∃ lz, Full D self k [(take D c comb l).1] lz ∧ canon D (lz ++ (K ++ (take D c comb l).2)) = canon D (lc ++ (K ++ l)) ∧ ∀ x ∈ (take D c comb l).2, x ∈ l := by
  induction l generalizing c comb lc K with
  | nil => exact ⟨lc, hc, rfl, by simp [take]⟩
  | cons x l ih =>
    have hl' : ∀ x ∈ l, Full D self k [x] [x] := fun y hy => hl y (by simp [hy])
    have keep (comb' : Nat) (z : 0 < D.ccc x) (k1 : D.ccc x ≤ comb') (k2 : ∀ y ∈ K, D.ccc y ≤ comb') : ∃ lz, Full D self k [(take D c comb' l).1] lz ∧ canon D (lz ++ (K ++ x :: (take D c comb' l).2)) = canon D (lc ++ (K ++ x :: l)) ∧ ∀ y ∈ x :: (take D c comb' l).2, y ∈ x :: l := by
      obtain ⟨lz, a, b, d⟩ := ih c comb' lc (K ++ [x]) hc hl' (by omega) (by
        intro y hy; rw [List.mem_append, List.mem_singleton] at hy; rcases hy with hy | rfl
        · exact ⟨(hK y hy).1, k2 y hy⟩
        · exact ⟨z, k1⟩)
      refine ⟨lz, a, by simpa using b, ?_⟩
      intro y hy; rw [List.mem_cons] at hy ⊢; exact hy.imp id (d y)
    unfold take
    split
    · exact ⟨lc, hc, rfl, by simp⟩
    · rename_i n1
      split
      · rename_i n2; exact keep comb (by omega) n2.2 fun y hy => (hK y hy).2
      · rename_i n2
        split
        · rename_i z pz
          obtain ⟨lz, a, b, d⟩ := ih z comb (lc ++ [x]) K (u.pairs c x z lc pz hc (hl x (by simp))) hl' h0 hK
          refine ⟨lz, a, ?_, fun y hy => by rw [List.mem_cons]; exact .inr (d y hy)⟩
          rw [b, List.append_assoc]
          refine pass D x K (fun y hy => ?_) lc l
          have := hK y hy
          exact ⟨this.1, by
            by_cases q : comb = 0
            · rw [h0 q] at hy; simp at hy
            · omega⟩
        · split
          · exact ⟨lc, hc, rfl, by simp⟩
          · rename_i n3
            refine keep (D.ccc x) (by omega) (Nat.le_refl _) fun y hy => ?_
            have := hK y hy
            by_cases q : comb = 0
            · rw [h0 q] at hy; simp at hy
            · omega
theorem compose_same (u : Undone D self k) (n : Nat) : ∀ l : List Nat, l.length ≤ n → (∀ x ∈ l, Full D self k [x] [x]) → ∃ m, Full D self k (composeN D n l) m ∧ canon D m = canon D l := by
  induction n with
  | zero => intro l h _; have : l = [] := List.length_eq_zero_iff.1 (by omega); subst this; exact ⟨[], .nil, rfl⟩
  | succ n ih =>
    intro l h hl
    cases l with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons c l =>
      rw [List.length_cons] at h
      rcases compose_cases D n c l with ⟨v, t, l', rfl, ⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, e⟩ | ⟨v, l', rfl, ⟨a1, a2, a3, a4⟩, _, e⟩ | ⟨_, e⟩ <;> rw [e]
      · simp only [List.length_cons] at h
        obtain ⟨m, f, g⟩ := ih l' (by omega) fun x hx => hl x (by simp [hx])
        refine ⟨_, .hangul (by omega) (by omega) (by omega) f, ?_⟩
        have : jamo (c - 0x1100) (v - 0x1161) (t - 0x11A7) = [c, v, t] := by unfold jamo; rw [if_neg (by omega)]; simp; omega
        rw [this, canon_right D [c, v, t] g]; rfl
      · simp only [List.length_cons] at h
        obtain ⟨m, f, g⟩ := ih l' (by omega) fun x hx => hl x (by simp [hx])
        refine ⟨_, .hangul (by omega) (by omega) (by omega) f, ?_⟩
        have : jamo (c - 0x1100) (v - 0x1161) 0 = [c, v] := by unfold jamo; rw [if_pos rfl]; simp; omega
        rw [this, canon_right D [c, v] g]; rfl
      · obtain ⟨lz, a, b, d⟩ := take_same D self k u l c 0 [c] [] (hl c (by simp)) (fun x hx => hl x (by simp [hx])) (fun _ => rfl) (by simp)
        have tl := (take_length D l c 0).1
        obtain ⟨m, f, g⟩ := ih (take D c 0 l).2 (by omega) fun x hx => hl x (by simp [d x hx])
        refine ⟨_, full_app D self k a f, ?_⟩
        rw [canon_right D lz g]; simpa using b
theorem same_form (u : Undone D self k) (s r : List Nat) (h : Gives nfc plenty D self k s r) : ∃ l m, Full D self k s l ∧ r = compose D (canon D l) ∧ Full D self k r m ∧ canon D m = canon D l := by
  obtain ⟨l, out, o, a, b, c⟩ := (nfc_plenty D self k s r).1 h
  have v := nfc_value D u.starts _ out r o b c
  obtain ⟨m, f, g⟩ := compose_same D self k u _ (canon D l) (Nat.le_refl _) fun x hx => full_stays D self k u.stay a x ((canon_mem D l x).1 hx)
  exact ⟨l, m, a, v, by rw [v]; exact f, by rw [g]; exact canon_steady D _ (steady_canon D l)⟩

theorem law : Law fns where
  counting := counting_law
  nfdOk W D self k s r h := (formD_iff D self k s r).2 (nfd_ok D self k W s r h)
  nfdEnds W D self k s t h := by obtain ⟨l, a, _⟩ := h; exact nfd_ends D self k W s l a
  nfdTidy W D self k n s r h := nfd_tidy D self k W n s r h
  nfcOk W D self k s r st h := by
    obtain ⟨n, o, log, h⟩ := h
    obtain ⟨l, out, o', a, b, c⟩ := (nfc_cases D self k W n s _ o log h).2 r rfl
    exact ⟨canon D l, (formD_iff D self k s _).2 ⟨l, a, rfl⟩, nfc_value D st _ out r o' b c⟩
  nfcEnds W D self k s t st h := by obtain ⟨l, a, _⟩ := h; exact nfc_ends D self k W st s l a
  nfcTidy W D self k n s r h := (nfc_cases D self k W n s r.1 r.2.1 r.2.2 h).1
  one D self k s t u a b := by
    obtain ⟨l, a1, rfl⟩ := (formD_iff D self k s t).1 a
    obtain ⟨m, b1, rfl⟩ := (formD_iff D self k s u).1 b
    rw [full_det D self k a1 b1]
  nfdTwice D self k s t j h := by
    obtain ⟨l, a, rfl⟩ := (nfd_plenty D self k s t).1 h
    refine (nfd_plenty D self k _ _).2 ⟨canon D l, full_self D self k _ fun x hx => full_stays D self k j a x ((canon_mem D l x).1 hx), ?_⟩
    exact (canon_steady D _ (steady_canon D l)).symm
  nfcOfNfd D self k s t r j h := by
    obtain ⟨l, a, rfl⟩ := (nfd_plenty D self k s t).1 h
    have b : Full D self k (canon D l) (canon D l) := full_self D self k _ fun x hx => full_stays D self k j a x ((canon_mem D l x).1 hx)
    have c : canon D (canon D l) = canon D l := canon_steady D _ (steady_canon D l)
    show Gives nfc _ _ _ _ _ _ ↔ Gives nfc _ _ _ _ _ _
    rw [nfc_plenty, nfc_plenty]
    constructor
    · rintro ⟨l', out, o, x, y, z⟩
      rw [← full_det D self k b x, c] at y z; exact ⟨l, out, o, a, y, z⟩
    · rintro ⟨l', out, o, x, y, z⟩
      rw [← full_det D self k a x] at y z; exact ⟨canon D l, out, o, b, by rw [c]; exact y, by rw [c]; exact z⟩
  nfdOfNfc D self k s r u h := by
    obtain ⟨l, m, a, _, b, c⟩ := same_form D self k u s r h
    exact ⟨canon D l, (nfd_plenty D self k _ _).2 ⟨l, a, rfl⟩, (nfd_plenty D self k _ _).2 ⟨m, b, c.symm⟩⟩
  nfcTwice D self k s r u h := by
    obtain ⟨l, m, a, v, b, c⟩ := same_form D self k u s r h
    obtain ⟨o, j⟩ := join_all D u.starts (canon D l)
    refine (nfc_plenty D self k _ _).2 ⟨m, _, o, b, by rw [c]; exact j, ?_⟩
    rw [c, v]; split
    · rename_i z; exact ((compose_length D _ (canon D l) (Nat.le_refl _)).2 z)
    · rfl

end PyLean.CoreLibs.Ucf
