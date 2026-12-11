import PyLean.Ipaddress.CollapseSort
import PyLean.Ipaddress.Subnets

/-!
`_collapse_addresses_internal` (Lib/ipaddress.py:252-298) on valid networks of one version without
scope ids: the merge loop (:279-288) keeps one network per supernet key and the union of the stack
and the dict, the sort (:291) orders the values, and the skip loop (:291-298) keeps the ones no
earlier network contains. Dyadic blocks then give that the result is the canonical cover.
-/

namespace PyLean.Ipaddress

open PyLean SubnetsAux

/-! ## Aligned blocks -/

/-- The exponent of a network's size. -/
abbrev pk (n : Net) : Nat := n.bits - n.prefixlen

theorem mod_pow_le {x i j : Nat} (hx : x % 2 ^ i = 0) (h : j ≤ i) : x % 2 ^ j = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_of_mod_eq_zero hx))

/-- Two aligned blocks of one size that share an address are the same block. -/
theorem aligned_same {A B k a : Nat} (hA : A % 2 ^ k = 0) (hB : B % 2 ^ k = 0)
    (h1 : A ≤ a) (h2 : a < A + 2 ^ k) (h3 : B ≤ a) (h4 : a < B + 2 ^ k) : A = B := by
  rcases Nat.lt_trichotomy A B with h | h | h
  · have := add_le_of_mod hA hB h; omega
  · exact h
  · have := add_le_of_mod hB hA h; omega

/-- A block that shares an address with a block no larger contains it. -/
theorem aligned_contains {A B i j a : Nat} (hA : A % 2 ^ i = 0) (hB : B % 2 ^ j = 0) (hji : j ≤ i)
    (h1 : A ≤ a) (h2 : a < A + 2 ^ i) (h3 : B ≤ a) (h4 : a < B + 2 ^ j) :
    A ≤ B ∧ B + 2 ^ j ≤ A + 2 ^ i := by
  have hAj : A % 2 ^ j = 0 := mod_pow_le hA hji
  have hpj : 2 ^ i % 2 ^ j = 0 := Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hji)
  have hAi : (A + 2 ^ i) % 2 ^ j = 0 := by simp [Nat.add_mod, hAj, hpj]
  constructor
  · rcases Nat.lt_or_ge B A with h | h
    · have := add_le_of_mod hB hAj h; omega
    · exact h
  · have hlt : B < A + 2 ^ i := by omega
    exact add_le_of_mod hB hAi hlt

/-- Two aligned blocks, the first starting no later and no smaller when they start together: the
second lies inside the first or after it. -/
theorem aligned_cases {A B i j : Nat} (hA : A % 2 ^ i = 0) (hB : B % 2 ^ j = 0) (hle : A ≤ B)
    (heq : A = B → j ≤ i) : B + 2 ^ j ≤ A + 2 ^ i ∨ A + 2 ^ i ≤ B := by
  rcases Nat.lt_or_ge B (A + 2 ^ i) with hlt | hge
  · left
    rcases Nat.lt_or_ge i j with hij | hji
    · have hBi : B % 2 ^ i = 0 := mod_pow_le hB (Nat.le_of_lt hij)
      have hAB : A = B := aligned_same hA hBi hle hlt (Nat.le_refl B)
        (Nat.lt_add_of_pos_right (Nat.two_pow_pos i))
      have := heq hAB; omega
    · exact (aligned_contains hA hB hji hle hlt (Nat.le_refl B)
        (Nat.lt_add_of_pos_right (Nat.two_pow_pos j))).2
  · right; exact hge

/-! ## The supernet key -/

/-- The parent block of a network: `supernet()` of a network with a positive prefix length. -/
def clParent (n : Net) : Net :=
  ⟨n.bits, n.addr / 2 ^ (pk n + 1) * 2 ^ (pk n + 1), n.prefixlen - 1, none⟩

/-- `net.supernet()` (:281): the network itself for `/0`, else its parent block. -/
def clKey (n : Net) : Net := if n.prefixlen = 0 then n else clParent n

theorem pos_pow_mod (a k : Nat) : a / 2 ^ k * 2 ^ k % 2 ^ k = 0 := Nat.mul_mod_left _ _

theorem align_down (x k : Nat) : x / 2 ^ k * 2 ^ k ≤ x ∧ x < x / 2 ^ k * 2 ^ k + 2 ^ k := by
  have h1 := Nat.div_add_mod x (2 ^ k)
  have h2 := Nat.mod_lt x (Nat.two_pow_pos k)
  have h3 := Nat.mul_comm (x / 2 ^ k) (2 ^ k)
  omega

theorem clParent_good (bits : Nat) (n : Net) (hn : NGood bits n) (h0 : 0 < n.prefixlen) :
    NGood bits (clParent n) := by
  obtain ⟨hb, ⟨hp, ha, hm⟩, hs⟩ := hn
  have hk : n.bits - (n.prefixlen - 1) = pk n + 1 := by unfold pk; omega
  refine ⟨hb, ⟨by simp [clParent]; omega, ?_, ?_⟩, rfl⟩
  · show n.addr / 2 ^ (pk n + 1) * 2 ^ (pk n + 1) < 2 ^ n.bits
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) ha
  · show n.addr / 2 ^ (pk n + 1) * 2 ^ (pk n + 1) % 2 ^ (n.bits - (n.prefixlen - 1)) = 0
    rw [hk]; exact pos_pow_mod _ _

theorem clKey_good (bits : Nat) (n : Net) (hn : NGood bits n) : NGood bits (clKey n) := by
  unfold clKey
  split
  · exact hn
  · exact clParent_good bits n hn (by omega)

/-- The parent block, as a range. -/
theorem clParent_covers (n : Net) (hn : n.Valid) (h0 : 0 < n.prefixlen) (a : Nat) :
    (clParent n).covers a ↔
      n.addr / 2 ^ (pk n + 1) * 2 ^ (pk n + 1) ≤ a ∧
        a < n.addr / 2 ^ (pk n + 1) * 2 ^ (pk n + 1) + 2 ^ (pk n + 1) := by
  have hk : n.bits - (n.prefixlen - 1) = pk n + 1 := by unfold pk; have := hn.1; omega
  simp only [Net.covers, clParent, hk]

theorem sub_parent (n : Net) (hn : n.Valid) (h0 : 0 < n.prefixlen) (a : Nat) :
    n.covers a → (clParent n).covers a := by
  rw [clParent_covers n hn h0]
  intro ⟨h1, h2⟩
  change a < n.addr + 2 ^ pk n at h2
  have hm : n.addr % 2 ^ pk n = 0 := hn.2.2
  have hP : n.addr / 2 ^ (pk n + 1) * 2 ^ (pk n + 1) % 2 ^ (pk n + 1) = 0 := pos_pow_mod _ _
  obtain ⟨hle, hlt⟩ := align_down n.addr (pk n + 1)
  have := (aligned_contains hP hm (Nat.le_succ _) hle hlt (Nat.le_refl _)
    (Nat.lt_add_of_pos_right (Nat.two_pow_pos _))).2
  exact ⟨by omega, by omega⟩

theorem sub_key (n : Net) (hn : n.Valid) (a : Nat) : n.covers a → (clKey n).covers a := by
  unfold clKey
  split
  · exact id
  · exact sub_parent n hn (by omega) a

theorem supernet_key (bits : Nat) (n : Net) (hn : NGood bits n) : supernet n 1 none = .ok (clKey n) := by
  by_cases h0 : n.prefixlen = 0
  · simp [supernet, h0, clKey, pure, Except.pure]
  · obtain ⟨s, hs, hsb, hsv, hsp, hss, hmem⟩ := supernet_spec n 1 hn.2.1 (by omega) (by omega)
    rw [show ((1 : Nat) : Int) = 1 from rfl] at hs
    rw [hs]
    have hk : clKey n = clParent n := by simp [clKey, h0]
    rw [hk]
    congr 1
    have hin := hmem n.addr (by
      unfold Net.mem; simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.two_pow_pos _)⟩)
    unfold Net.mem at hin
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
    change s.addr ≤ n.addr ∧ n.addr < s.addr + 2 ^ (s.bits - s.prefixlen) at hin
    have hK : s.bits - s.prefixlen = pk n + 1 := by rw [hsb, hsp]; unfold pk; have := hn.2.1.1; omega
    rw [hK] at hin
    have hsm : s.addr % 2 ^ (pk n + 1) = 0 := by rw [← hK]; exact hsv.2.2
    have hP : n.addr / 2 ^ (pk n + 1) * 2 ^ (pk n + 1) % 2 ^ (pk n + 1) = 0 := pos_pow_mod _ _
    have hlt := (align_down n.addr (pk n + 1)).2
    have hadr := aligned_same hsm hP hin.1 hin.2 (Nat.div_mul_le_self _ _) hlt
    obtain ⟨sb, sa, sp, ss⟩ := s
    simp only at hsb hsp hss hadr
    simp only [clParent, hsb, hsp, hss, hadr]

/-- Two networks with one supernet key, distinct: the key's range is their union. -/
theorem sibling_union (bits : Nat) (a b : Net) (ha : NGood bits a) (hb : NGood bits b)
    (hk : clKey a = clKey b) (hne : a ≠ b) (x : Nat) :
    (clKey a).covers x ↔ a.covers x ∨ b.covers x := by
  constructor
  · intro hx
    by_cases ha0 : a.prefixlen = 0
    · left; simpa [clKey, ha0] using hx
    by_cases hb0 : b.prefixlen = 0
    · right; rw [hk] at hx; simpa [clKey, hb0] using hx
    have hka : clKey a = clParent a := by simp [clKey, ha0]
    have hkb : clKey b = clParent b := by simp [clKey, hb0]
    rw [hka, hkb] at hk
    have hpl : a.prefixlen = b.prefixlen := by
      have := congrArg Net.prefixlen hk; simp only [clParent] at this; omega
    have hbits : a.bits = b.bits := by rw [ha.1, hb.1]
    have hpk : pk a = pk b := by unfold pk; rw [hpl, hbits]
    have hpa : (clParent a).addr = (clParent b).addr := congrArg Net.addr hk
    simp only [clParent] at hpa
    rw [hka, clParent_covers a ha.2.1 (by omega)] at hx
    -- the parent block `P` and the two halves
    generalize hK : pk a = k at hpk hx hpa
    have hma : a.addr % 2 ^ k = 0 := by rw [← hK]; exact ha.2.1.2.2
    have hmb : b.addr % 2 ^ k = 0 := by rw [hpk]; exact hb.2.1.2.2
    rw [← hpk] at hpa
    generalize hP : a.addr / 2 ^ (k + 1) * 2 ^ (k + 1) = P at hx hpa
    have hPm : P % 2 ^ (k + 1) = 0 := by rw [← hP]; exact pos_pow_mod _ _
    have hPk : P % 2 ^ k = 0 := mod_pow_le hPm (Nat.le_succ k)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hloc (c : Nat) (hc : c / 2 ^ (k + 1) * 2 ^ (k + 1) = P) (hcm : c % 2 ^ k = 0) :
        c = P ∨ c = P + 2 ^ k := by
      have hcP : P ≤ c ∧ c < P + 2 ^ (k + 1) := by
        have := align_down c (k + 1); rw [hc] at this; exact this
      rcases Nat.lt_or_ge c (P + 2 ^ k) with h | h
      · left; exact (aligned_same hPk hcm hcP.1 (by omega) (Nat.le_refl c)
          (Nat.lt_add_of_pos_right (Nat.two_pow_pos k))).symm
      · right
        have hPk' : (P + 2 ^ k) % 2 ^ k = 0 := by simp [Nat.add_mod, hPk]
        exact (aligned_same hPk' hcm h (by omega) (Nat.le_refl c)
          (Nat.lt_add_of_pos_right (Nat.two_pow_pos k))).symm
    have hla := hloc a.addr hP hma
    have hlb := hloc b.addr hpa.symm hmb
    have hab : a.addr ≠ b.addr := by
      intro e; exact hne (net_ext hbits e hpl (by rw [ha.2.2, hb.2.2]))
    unfold Net.covers
    have eka : a.bits - a.prefixlen = k := hK
    have ekb : b.bits - b.prefixlen = k := by rw [hpk]
    rw [eka, ekb]
    omega
  · rintro (h | h)
    · exact sub_key a ha.2.1 x h
    · rw [hk]; exact sub_key b hb.2.1 x h

/-! ## The dict -/

theorem netEq_good (bits : Nat) (a b : Net) (ha : NGood bits a) (hb : NGood bits b) :
    netEq a b = decide (a = b) := by
  have h := netEq_iff a b (by rw [ha.1, hb.1]) ha.2.1.1 hb.2.1.1
  rw [ha.2.2, hb.2.2] at h
  simp only [implies_true, and_true] at h
  cases e : netEq a b
  · symm; rw [decide_eq_false_iff_not]; intro hab; subst hab; have := h.mpr ⟨rfl, rfl⟩
    rw [e] at this; cases this
  · symm; rw [decide_eq_true_eq]; obtain ⟨h1, h2⟩ := h.mp e
    exact net_ext (by rw [ha.1, hb.1]) h1 h2 (by rw [ha.2.2, hb.2.2])

/-- The dict invariant: each entry is `(supernet(v), v)` for a good `v`, keys distinct. -/
def DInv (bits : Nat) (d : List (Net × Net)) : Prop :=
  (∀ e ∈ d, NGood bits e.2 ∧ e.1 = clKey e.2) ∧ (d.map (·.1)).Nodup

theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ (l : List α), (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x xs ih =>
    intro hn a ha b hb hab
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', hab.symm⟩ hn.1
    · exact absurd ⟨a, ha', hab⟩ hn.1
    · exact ih hn.2 a ha' b hb' hab

theorem dictGet_none (bits : Nat) (d : List (Net × Net)) (hd : DInv bits d) (s : Net) (hs : NGood bits s)
    (h : dictGet d s = none) : ∀ e ∈ d, e.1 ≠ s := by
  intro e he hes
  unfold dictGet at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  have := h e he
  rw [netEq_good bits e.1 s (by rw [(hd.1 e he).2]; exact clKey_good bits _ (hd.1 e he).1) hs] at this
  exact this (decide_eq_true hes)

theorem dictGet_some (bits : Nat) (d : List (Net × Net)) (hd : DInv bits d) (s : Net) (hs : NGood bits s)
    (v : Net) (h : dictGet d s = some v) : (s, v) ∈ d := by
  unfold dictGet at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨e, he, rfl⟩ := h
  have hm := List.mem_of_find?_eq_some he
  have hp := List.find?_some he
  rw [netEq_good bits e.1 s (by rw [(hd.1 e hm).2]; exact clKey_good bits _ (hd.1 e hm).1) hs,
    decide_eq_true_eq] at hp
  rw [← hp]; exact hm

theorem dictDel_spec (bits : Nat) (d : List (Net × Net)) (hd : DInv bits d) (s v : Net)
    (hs : NGood bits s) (hm : (s, v) ∈ d) :
    (dictDel d s).length = d.length - 1 ∧ DInv bits (dictDel d s) ∧
      ∀ e, e ∈ d ↔ e = (s, v) ∨ e ∈ dictDel d s := by
  have hgood : ∀ e ∈ d, NGood bits e.1 := fun e he => by
    rw [(hd.1 e he).2]; exact clKey_good bits _ (hd.1 e he).1
  have hp : netEq (s, v).1 s = true := by
    rw [netEq_good bits s s hs hs]; simp
  obtain ⟨a, l1, l2, hl1, ha, hd', hdel⟩ := List.exists_of_eraseP (p := fun e : Net × Net => netEq e.1 s) hm hp
  have ham : a ∈ d := by rw [hd']; simp
  rw [netEq_good bits a.1 s (hgood a ham) hs, decide_eq_true_eq] at ha
  have hav : a = (s, v) := nodup_map_inj (·.1) d hd.2 a ham (s, v) hm ha
  have hsub : List.Sublist (dictDel d s) d := List.eraseP_sublist
  refine ⟨List.length_eraseP_of_mem hm hp, ⟨fun e he => hd.1 e (hsub.subset he),
    List.Nodup.sublist (hsub.map _) hd.2⟩, fun e => ?_⟩
  unfold dictDel
  rw [hdel, hd', ← hav]
  simp only [List.mem_append, List.mem_cons]
  constructor
  · rintro (h | h | h) <;> simp [h]
  · rintro (h | h | h) <;> simp [h]

/-! ## The merge loop -/

/-- The integers a stack and a dict cover together. -/
def StackCov (stack : List Operand) (d : List (Net × Net)) (a : Nat) : Prop :=
  (∃ n, Operand.net n ∈ stack ∧ n.covers a) ∨ ∃ e ∈ d, e.2.covers a

theorem mergeLoop_ok (bits : Nat) (hbv : IsVersion bits) :
    ∀ (fuel : Nat) (stack : List Operand) (d : List (Net × Net)),
      (∀ o ∈ stack, ∃ n, o = .net n ∧ NGood bits n) → DInv bits d →
      2 * stack.length + d.length < fuel →
      ∃ d', mergeLoop fuel stack d = .ok d' ∧ DInv bits d' ∧
        ∀ a, (∃ e ∈ d', e.2.covers a) ↔ StackCov stack d a := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; omega
  | succ fuel ih =>
    intro stack d hst hd hlen
    cases stack with
    | nil => exact ⟨d, rfl, hd, fun a => by simp [StackCov]⟩
    | cons o rest =>
      obtain ⟨n, rfl, hn⟩ := hst o (by simp)
      have hrest : ∀ o ∈ rest, ∃ n, o = .net n ∧ NGood bits n := fun o ho => hst o (by simp [ho])
      simp only [List.length_cons] at hlen
      have hkey := clKey_good bits n hn
      simp only [mergeLoop, supernet_key bits n hn, bind, Except.bind]
      cases hg : dictGet d (clKey n) with
      | none =>
        have hnot := dictGet_none bits d hd (clKey n) hkey hg
        have hd' : DInv bits (d ++ [(clKey n, n)]) := by
          refine ⟨fun e he => ?_, ?_⟩
          · rcases List.mem_append.mp he with h | h
            · exact hd.1 e h
            · simp at h; subst h; exact ⟨hn, rfl⟩
          · rw [List.map_append, List.nodup_append]
            refine ⟨hd.2, by simp, ?_⟩
            intro x hx y hy; simp at hy; subst hy
            obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
            exact hnot e he
        obtain ⟨d', h1, h2, h3⟩ := ih rest (d ++ [(clKey n, n)]) hrest hd' (by simp; omega)
        refine ⟨d', h1, h2, fun a => ?_⟩
        rw [h3]
        simp only [StackCov, List.mem_cons, List.mem_append, List.mem_singleton, List.mem_nil_iff,
          or_false]
        constructor
        · rintro (⟨m, hm, hc⟩ | ⟨e, he | rfl, hc⟩)
          · exact Or.inl ⟨m, Or.inr hm, hc⟩
          · exact Or.inr ⟨e, he, hc⟩
          · exact Or.inl ⟨n, Or.inl rfl, hc⟩
        · rintro (⟨m, hm | hm, hc⟩ | ⟨e, he, hc⟩)
          · cases hm; exact Or.inr ⟨(clKey n, n), Or.inr rfl, hc⟩
          · exact Or.inl ⟨m, hm, hc⟩
          · exact Or.inr ⟨e, Or.inl he, hc⟩
      | some existing =>
        have hmem := dictGet_some bits d hd (clKey n) hkey existing hg
        obtain ⟨hex, hkex⟩ := hd.1 _ hmem
        simp only at hex hkex
        obtain ⟨hdl, hdd, hdm⟩ := dictDel_spec bits d hd (clKey n) existing hkey hmem
        have hdpos : 0 < d.length := List.length_pos_of_mem hmem
        dsimp only
        rw [netEq_good bits existing n hex hn]
        by_cases he : existing = n
        · subst he
          simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨d', h1, h2, h3⟩ := ih rest d hrest hd (by omega)
          refine ⟨d', h1, h2, fun a => ?_⟩
          rw [h3]
          simp only [StackCov, List.mem_cons]
          constructor
          · rintro (⟨m, hm, hc⟩ | h)
            · exact Or.inl ⟨m, Or.inr hm, hc⟩
            · exact Or.inr h
          · rintro (⟨m, hm | hm, hc⟩ | h)
            · cases hm; exact Or.inr ⟨_, hmem, hc⟩
            · exact Or.inl ⟨m, hm, hc⟩
            · exact Or.inr h
        · simp only [he, decide_false, Bool.not_false, ↓reduceIte]
          have hst' : ∀ o ∈ Operand.net (clKey n) :: rest, ∃ m, o = .net m ∧ NGood bits m := by
            intro o ho
            rcases List.mem_cons.mp ho with rfl | ho
            · exact ⟨_, rfl, hkey⟩
            · exact hrest o ho
          obtain ⟨d', h1, h2, h3⟩ := ih (.net (clKey n) :: rest) (dictDel d (clKey n)) hst' hdd
            (by simp; omega)
          refine ⟨d', h1, h2, fun a => ?_⟩
          rw [h3]
          have hsib := sibling_union bits n existing hn hex hkex (fun e => he e.symm) a
          simp only [StackCov, List.mem_cons]
          constructor
          · rintro (⟨m, hm | hm, hc⟩ | ⟨e, he', hc⟩)
            · cases hm
              rcases hsib.mp hc with h | h
              · exact Or.inl ⟨n, Or.inl rfl, h⟩
              · exact Or.inr ⟨_, hmem, h⟩
            · exact Or.inl ⟨m, Or.inr hm, hc⟩
            · exact Or.inr ⟨e, (hdm e).mpr (Or.inr he'), hc⟩
          · rintro (⟨m, hm | hm, hc⟩ | ⟨e, he', hc⟩)
            · cases hm; exact Or.inl ⟨_, Or.inl rfl, hsib.mpr (Or.inl hc)⟩
            · exact Or.inl ⟨m, Or.inr hm, hc⟩
            · rcases (hdm e).mp he' with rfl | h
              · exact Or.inl ⟨_, Or.inl rfl, hsib.mpr (Or.inr hc)⟩
              · exact Or.inr ⟨e, h, hc⟩

/-! ## The skip loop -/

/-- `m` ends before `n` starts. -/
def Before (m n : Net) : Prop := m.addr + 2 ^ pk m ≤ n.addr

theorem skipLoop_some (bits : Nat) :
    ∀ (L : List Net) (l : Net), NGood bits l → (∀ x ∈ L, NGood bits x) →
      L.Pairwise (fun a b => netLt a b = true) → (∀ x ∈ L, netLt l x = true) →
      (∀ y ∈ skipLoop (some l) L, y ∈ L) ∧
      (∀ a, (l.covers a ∨ ∃ x ∈ L, x.covers a) ↔ (l.covers a ∨ ∃ y ∈ skipLoop (some l) L, y.covers a)) ∧
      (l :: skipLoop (some l) L).Pairwise Before := by
  intro L
  induction L with
  | nil => intro l _ _ _ _; simp [skipLoop]
  | cons x L ih =>
    intro l hl hL hp hlx
    have hx := hL x (by simp)
    have hL' : ∀ y ∈ L, NGood bits y := fun y hy => hL y (by simp [hy])
    rw [List.pairwise_cons] at hp
    have hlt := (netLt_good bits l x hl hx).mp (hlx x (by simp))
    have hbl := broadcast_eq hl.2.1
    have hbx := broadcast_eq hx.2.1
    have hsz : ∀ n : Net, n.size = 2 ^ pk n := fun n => rfl
    rw [hsz] at hbl hbx
    have hpl : 0 < 2 ^ pk l := Nat.two_pow_pos _
    have hpx : 0 < 2 ^ pk x := Nat.two_pow_pos _
    simp only [skipLoop]
    by_cases hge : addrGe l.broadcast x.broadcast = true
    · rw [if_pos hge]
      rw [addrGe_iff, hbl, hbx] at hge
      obtain ⟨h1, h2, h3⟩ := ih l hl hL' hp.2 (fun y hy => hlx y (by simp [hy]))
      refine ⟨fun y hy => by simp [h1 y hy], fun a => ?_, h3⟩
      rw [← h2]
      constructor
      · rintro (h | ⟨y, hy, hc⟩)
        · exact Or.inl h
        · rcases List.mem_cons.mp hy with rfl | hy
          · left; unfold Net.covers at hc ⊢; simp only [pk] at *; omega
          · exact Or.inr ⟨y, hy, hc⟩
      · rintro (h | ⟨y, hy, hc⟩)
        · exact Or.inl h
        · exact Or.inr ⟨y, by simp [hy], hc⟩
    · rw [if_neg hge]
      rw [addrGe_iff, hbl, hbx] at hge
      have hcase := aligned_cases (i := pk l) (j := pk x) hl.2.1.2.2 hx.2.1.2.2 (by omega) (by
        intro e
        have : l.prefixlen < x.prefixlen := by omega
        unfold pk; rw [hl.1, hx.1]; omega)
      have hbef : Before l x := by unfold Before; omega
      obtain ⟨h1, h2, h3⟩ := ih x hx hL' hp.2 hp.1
      refine ⟨fun y hy => ?_, fun a => ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        · simp
        · simp [h1 y hy]
      · have h2a := h2 a
        constructor
        · rintro (h | ⟨y, hy, hc⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact Or.inr ⟨_, by simp, hc⟩
            · rcases h2a.mp (Or.inr ⟨y, hy, hc⟩) with h | ⟨z, hz, hc'⟩
              · exact Or.inr ⟨x, by simp, h⟩
              · exact Or.inr ⟨z, by simp [hz], hc'⟩
        · rintro (h | ⟨y, hy, hc⟩)
          · exact Or.inl h
          · rcases List.mem_cons.mp hy with rfl | hy
            · exact Or.inr ⟨_, by simp, hc⟩
            · rcases h2a.mpr (Or.inr ⟨y, hy, hc⟩) with h | ⟨z, hz, hc'⟩
              · exact Or.inr ⟨x, by simp, h⟩
              · exact Or.inr ⟨z, by simp [hz], hc'⟩
      · refine List.Pairwise.cons ?_ h3
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hbef
        · have := List.rel_of_pairwise_cons h3 hy
          unfold Before at this hbef ⊢; omega

theorem skipLoop_none (bits : Nat) (L : List Net) (hL : ∀ x ∈ L, NGood bits x)
    (hp : L.Pairwise (fun a b => netLt a b = true)) :
    (∀ y ∈ skipLoop none L, y ∈ L) ∧
      (∀ a, (∃ x ∈ L, x.covers a) ↔ (∃ y ∈ skipLoop none L, y.covers a)) ∧
      (skipLoop none L).Pairwise Before := by
  cases L with
  | nil => simp [skipLoop]
  | cons x L =>
    simp only [skipLoop]
    rw [List.pairwise_cons] at hp
    obtain ⟨h1, h2, h3⟩ := skipLoop_some bits L x (hL x (by simp))
      (fun y hy => hL y (by simp [hy])) hp.2 hp.1
    refine ⟨fun y hy => ?_, fun a => ?_, h3⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · simp [h1 y hy]
    · have := h2 a
      simp only [List.mem_cons, exists_eq_or_imp]
      exact this

/-! ## Maximality: the dyadic argument -/

/-- A list of disjoint networks, no two of which share a supernet key, cannot cover an aligned
block `[b, b + 2**k)` with networks smaller than it. -/
theorem no_small_cover (out : List Net)
    (hsib : ∀ m ∈ out, ∀ m' ∈ out, clKey m = clKey m' → m = m')
    (hval : ∀ m ∈ out, m.Valid) (bits : Nat) (hbits : ∀ m ∈ out, m.bits = bits) :
    ∀ (k b : Nat), b % 2 ^ k = 0 → (∀ a, b ≤ a → a < b + 2 ^ k → ∃ m ∈ out, m.covers a) →
      (∀ m ∈ out, (∃ a, m.covers a ∧ b ≤ a ∧ a < b + 2 ^ k) → pk m < k) → False := by
  intro k
  induction k with
  | zero =>
    intro b _ hcov hsmall
    obtain ⟨m, hm, hc⟩ := hcov b (Nat.le_refl b) (by simp)
    have := hsmall m hm ⟨b, hc, Nat.le_refl b, by simp⟩
    omega
  | succ k ih =>
    intro b hb hcov hsmall
    have hbk : b % 2 ^ k = 0 := mod_pow_le hb (Nat.le_succ k)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hb1 : (b + 2 ^ k) % 2 ^ k = 0 := by simp [Nat.add_mod, hbk]
    -- a network of size `2**k` meeting a half of size `2**k` is that half
    have hhalf : ∀ (c : Nat), c % 2 ^ k = 0 → ∀ m ∈ out, pk m = k →
        (∃ a, m.covers a ∧ c ≤ a ∧ a < c + 2 ^ k) → m.addr = c := by
      intro c hc m hm hk ⟨a, ⟨h1, h2⟩, h3, h4⟩
      have hmm : m.addr % 2 ^ k = 0 := by rw [← hk]; exact (hval m hm).2.2
      rw [show m.bits - m.prefixlen = k from hk] at h2
      exact aligned_same hmm hc h1 h2 h3 h4
    by_cases hA : ∃ m0 ∈ out, m0.addr = b ∧ pk m0 = k
    · obtain ⟨m0, hm0, ha0, hk0⟩ := hA
      by_cases hB : ∃ m1 ∈ out, m1.addr = b + 2 ^ k ∧ pk m1 = k
      · obtain ⟨m1, hm1, ha1, hk1⟩ := hB
        -- the two halves are siblings: same key
        have hv0 := hval m0 hm0
        have hv1 := hval m1 hm1
        have hlt1 : m1.addr < 2 ^ m1.bits := hv1.2.1
        have hbe : m0.bits = m1.bits := by rw [hbits m0 hm0, hbits m1 hm1]
        have hpl0 := hv0.1
        have hpl1 := hv1.1
        have hp1 : 0 < m1.prefixlen := by
          rcases Nat.eq_zero_or_pos m1.prefixlen with h | h
          · exfalso
            have e : m1.bits = k := by unfold pk at hk1; omega
            rw [e] at hlt1; omega
          · exact h
        have hp0 : 0 < m0.prefixlen := by
          rcases Nat.eq_zero_or_pos m0.prefixlen with h | h
          · exfalso
            have e : m1.bits = k := by unfold pk at hk0; omega
            rw [e] at hlt1; omega
          · exact h
        have hkey : clKey m0 = clKey m1 := by
          have e0 : clKey m0 = clParent m0 := by simp [clKey, Nat.pos_iff_ne_zero.mp hp0]
          have e1 : clKey m1 = clParent m1 := by simp [clKey, Nat.pos_iff_ne_zero.mp hp1]
          rw [e0, e1]
          unfold clParent
          rw [hk0, hk1, ha0, ha1]
          have hq : (b + 2 ^ k) / 2 ^ (k + 1) = b / 2 ^ (k + 1) := by
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hb
            rw [hq, Nat.mul_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
            apply Nat.div_eq_of_lt_le
            · rw [Nat.mul_comm]; omega
            · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
          rw [hq]
          unfold pk at hk0 hk1
          congr 1 <;> omega
        have := hsib m0 hm0 m1 hm1 hkey
        subst this
        have : 0 < 2 ^ k := Nat.two_pow_pos k
        omega
      · apply ih (b + 2 ^ k) hb1
        · intro a h1 h2; exact hcov a (by omega) (by omega)
        · intro m hm ⟨a, hc, h1, h2⟩
          have := hsmall m hm ⟨a, hc, by omega, by omega⟩
          rcases Nat.lt_or_ge (pk m) k with h | h
          · exact h
          · exfalso
            have hk : pk m = k := by omega
            exact hB ⟨m, hm, hhalf (b + 2 ^ k) hb1 m hm hk ⟨a, hc, h1, h2⟩, hk⟩
    · apply ih b hbk
      · intro a h1 h2; exact hcov a h1 (by omega)
      · intro m hm ⟨a, hc, h1, h2⟩
        have := hsmall m hm ⟨a, hc, h1, by omega⟩
        rcases Nat.lt_or_ge (pk m) k with h | h
        · exact h
        · exfalso
          have hk : pk m = k := by omega
          exact hA ⟨m, hm, hhalf b hbk m hm hk ⟨a, hc, h1, h2⟩, hk⟩

end PyLean.Ipaddress
