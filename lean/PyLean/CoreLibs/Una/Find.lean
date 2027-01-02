import PyLean.CoreLibs.Una.Dawg

/-! The names that are computed, and both ways between a character and its name. -/

namespace PyLean.CoreLibs.Una
open PyLean.CoreLibs PyLean.CoreLibs.Loop
set_option maxRecDepth 40000

/-! Ranges -/
def InOrder : List (Nat × Nat × Nat) → Prop
  | (a, b, _) :: l => a ≤ b ∧ (∀ r ∈ l, b < r.1) ∧ InOrder l
  | [] => True
instance decOrder : (l : List (Nat × Nat × Nat)) → Decidable (InOrder l)
  | [] => isTrue trivial
  | (a, b, _) :: l => have := decOrder l; inferInstanceAs (Decidable (a ≤ b ∧ (∀ r ∈ l, b < r.1) ∧ InOrder l))
theorem ranges_order : InOrder ranges := by decide +kernel
theorem prefix_law (c : Nat) (i : Int) (l : List (Nat × Nat × Nat)) (h : InOrder l) : findPrefix c l = i ↔ (∃ r ∈ l, r.1 ≤ c ∧ c ≤ r.2.1 ∧ i = r.2.2) ∨ (i = -1 ∧ ∀ r ∈ l, c < r.1 ∨ r.2.1 < c) := by
  induction l with
  | nil => simp [findPrefix, eq_comm]
  | cons r l ih =>
    obtain ⟨a, b, id⟩ := r
    obtain ⟨h1, h2, h3⟩ := h
    unfold findPrefix
    by_cases p : c < a
    · rw [if_pos p]
      constructor
      · rintro rfl; refine .inr ⟨rfl, fun r hr => ?_⟩
        rw [List.mem_cons] at hr; rcases hr with rfl | hr
        · exact .inl p
        · have := h2 r hr; exact .inl (by omega)
      · rintro (⟨r, hr, x, y, _⟩ | ⟨rfl, _⟩)
        · rw [List.mem_cons] at hr; rcases hr with rfl | hr
          · dsimp only at x; omega
          · have := h2 r hr; omega
        · rfl
    · rw [if_neg p]
      by_cases q : c ≤ b
      · rw [if_pos q]
        constructor
        · rintro rfl; exact .inl ⟨(a, b, id), by simp, by dsimp only; omega, q, rfl⟩
        · rintro (⟨r, hr, x, y, z⟩ | ⟨_, z⟩)
          · rw [List.mem_cons] at hr; rcases hr with rfl | hr
            · exact z.symm
            · have := h2 r hr; omega
          · have := z (a, b, id) (by simp); dsimp only at this; omega
      · rw [if_neg q, ih h3]
        constructor
        · rintro (⟨r, hr, x⟩ | ⟨rfl, z⟩)
          · exact .inl ⟨r, by simp [hr], x⟩
          · refine .inr ⟨rfl, fun r hr => ?_⟩
            rw [List.mem_cons] at hr; rcases hr with rfl | hr
            · exact .inr (by dsimp only; omega)
            · exact z r hr
        · rintro (⟨r, hr, x, y, z⟩ | ⟨rfl, z⟩)
          · rw [List.mem_cons] at hr; rcases hr with rfl | hr
            · dsimp only at y; omega
            · exact .inl ⟨r, hr, x, y, z⟩
          · exact .inr ⟨rfl, fun r hr => z r (by simp [hr])⟩
theorem prefix_range (c i : Nat) (h : findPrefix c ranges = i) : 0x3400 ≤ c ∧ c ≤ 0x33479 ∧ i < 7 := by
  rcases (prefix_law c i ranges ranges_order).1 h with ⟨r, hr, a, b, e⟩ | ⟨e, _⟩
  · have k : ∀ r ∈ ranges, 0x3400 ≤ r.1 ∧ r.2.1 ≤ 0x33479 ∧ r.2.2 < 7 := by unfold ranges; decide +kernel
    have := k r hr; omega
  · omega
/-- The Hangul have the prefix 0, and nothing else has. -/
theorem prefix_zero (c : Nat) : findPrefix c ranges = 0 ↔ 0xAC00 ≤ c ∧ c ≤ 0xD7A3 := by
  have k : ∀ r ∈ ranges, r.2.2 = 0 → r.1 = 0xAC00 ∧ r.2.1 = 0xD7A3 := by unfold ranges; decide +kernel
  constructor
  · intro h
    rcases (prefix_law c 0 ranges ranges_order).1 h with ⟨r, hr, a, b, e⟩ | ⟨e, _⟩
    · have := k r hr (by omega); omega
    · omega
  · intro h
    exact (prefix_law c 0 ranges ranges_order).2 (.inl ⟨(0xAC00, 0xD7A3, 0), by unfold ranges; decide +kernel, h.1, h.2, rfl⟩)
theorem prefix_cases (c : Nat) : findPrefix c ranges = -1 ∨ ∃ i : Nat, findPrefix c ranges = i := by
  rcases (prefix_law c _ ranges ranges_order).1 rfl with ⟨r, _, _, _, e⟩ | ⟨e, _⟩
  · exact .inr ⟨_, e⟩
  · exact .inl e

/-! Letters -/
theorem low_up (a b : Nat) : low a = low b ↔ up a = up b := by
  unfold low up
  constructor <;> intro h <;> (repeat' split at h) <;> (repeat' split) <;> omega
/-- Capital letters, spaces, hyphens and digits stay as they are. -/
def Plain (s : List Nat) : Prop := ∀ c ∈ s, up c = c
theorem same_law (str : Nat → Nat) (s : List Nat) (h : Plain s) : same str s = true ↔ text str s.length = s := by
  unfold same text
  rw [List.all_eq_true]
  constructor
  · intro a
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have := a i (by simpa using h2)
    rw [decide_eq_true_eq, low_up, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at this
    simp only [List.getElem_map, List.getElem_range]
    rw [this]; exact h _ (List.getElem_mem h2)
  · intro a i hi
    rw [List.mem_range] at hi
    rw [decide_eq_true_eq, low_up, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    have := List.getElem_of_eq a (i := i) (by simpa using hi)
    simp only [List.getElem_map, List.getElem_range] at this
    rw [this]; exact (h _ (List.getElem_mem hi)).symm
/-- In a name that ends at n with a byte that is in no name, only the name is looked at. -/
theorem same_text (str : Nat → Nat) (n : Nat) (s : List Nat) (h : Plain s) (e : Ends (str n)) (k : 0 ∉ s ∧ 125 ∉ s) : same str s = true ↔ s <+: text str n := by
  rw [same_law str s h]
  by_cases q : s.length ≤ n
  · rw [show n = s.length + (n - s.length) by omega, text_split]
    constructor
    · intro a; rw [a]; exact List.prefix_append _ _
    · intro a
      have := List.prefix_iff_eq_take.1 a
      rw [List.take_left' (text_length _ _)] at this; exact this.symm
  · constructor
    · intro a
      exfalso
      have : up (str n) ∈ s := by rw [← a]; unfold text; rw [List.mem_map]; exact ⟨n, by simp; omega, rfl⟩
      rcases e with e | e <;> rw [e] at this
      · exact k.1 this
      · exact k.2 this
    · intro a; have := a.length_le; rw [text_length] at this; omega

/-! Syllables -/
/-- The same search in a text -/
def findL (x : List Nat) (count column : Nat) : Int × Int :=
  (List.range count).foldl (fun (p : Int × Int) i => let s := syl column i; if (s.length : Int) ≤ p.1 then p else if s.isPrefixOf x then ((s.length : Int), (i : Int)) else p) (-1, -1)
theorem syl_plain : ∀ column, column < 3 → ∀ s ∈ syllables column, Plain s ∧ 0 ∉ s ∧ 125 ∉ s := by unfold Plain; decide +kernel
theorem syl_mem (column i : Nat) (h : i < (syllables column).length) : syl column i ∈ syllables column := by
  unfold syl; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
/-- One turn of the search -/
def sylTurn (str : Nat → Nat) (column : Nat) (p : Int × Int) (i : Nat) : Int × Int := if ((syl column i).length : Int) ≤ p.1 then p else if same str (syl column i) then (((syl column i).length : Int), (i : Int)) else p
theorem syllable_eq (str : Nat → Nat) (count column : Nat) (pos : Int) : findSyllable str count column pos = (let r := (List.range count).foldl (sylTurn str column) (-1, pos); (if r.1 = -1 then 0 else r.1.toNat, r.2)) := rfl
theorem syllable_state (str : Nat → Nat) (column : Nat) (pos : Int) (n : Nat) :
    let r := (List.range n).foldl (sylTurn str column) (-1, pos)
    (∀ i, i < n → same str (syl column i) = true → ((syl column i).length : Int) ≤ r.1) ∧
    ((∃ i : Nat, i < n ∧ r.2 = i ∧ same str (syl column i) = true ∧ r.1 = (syl column i).length ∧ ∀ j, j < i → same str (syl column j) = true → ((syl column j).length : Int) < r.1) ∨ (r = (-1, pos) ∧ ∀ i, i < n → same str (syl column i) = false)) := by
  induction n with
  | zero => exact ⟨by omega, .inr ⟨rfl, by omega⟩⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    generalize (List.range n).foldl _ _ = r at ih
    obtain ⟨a, b⟩ := ih
    simp only [List.foldl_cons, List.foldl_nil]
    unfold sylTurn
    by_cases p : ((syl column n).length : Int) ≤ r.1
    · rw [if_pos p]
      refine ⟨fun i hi s => ?_, ?_⟩
      · by_cases q : i = n
        · subst q; exact p
        · exact a i (by omega) s
      · rcases b with ⟨i, b1, b2⟩ | ⟨b1, _⟩
        · exact .inl ⟨i, by omega, b2⟩
        · rw [b1] at p; exact absurd p (by omega)
    · rw [if_neg p]
      by_cases q : same str (syl column n) = true
      · rw [if_pos q]
        refine ⟨fun i hi s => ?_, .inl ⟨n, by omega, rfl, q, rfl, fun j hj s => ?_⟩⟩
        · by_cases u : i = n
          · subst u; exact Int.le_refl _
          · have := a i (by omega) s; dsimp only; omega
        · have := a j hj s; dsimp only; omega
      · rw [if_neg q]
        refine ⟨fun i hi s => ?_, ?_⟩
        · by_cases u : i = n
          · subst u; exact absurd s q
          · exact a i (by omega) s
        · rcases b with ⟨i, b1, b2⟩ | ⟨b1, b2⟩
          · exact .inl ⟨i, by omega, b2⟩
          · refine .inr ⟨b1, fun i hi => ?_⟩
            by_cases u : i = n
            · subst u; simpa using q
            · exact b2 i (by omega)
theorem syllable_law (str : Nat → Nat) (column : Nat) (pos : Int) : let n := (syllables column).length; let r := findSyllable str n column pos
    (∀ i, i < n → same str (syl column i) = true → (syl column i).length ≤ r.1) ∧
    ((∃ i : Nat, i < n ∧ r.2 = i ∧ same str (syl column i) = true ∧ r.1 = (syl column i).length ∧ ∀ j, j < i → same str (syl column j) = true → (syl column j).length < r.1) ∨ (r = (0, pos) ∧ ∀ i, i < n → same str (syl column i) = false)) := by
  have h := syllable_state str column pos (syllables column).length
  dsimp only at h ⊢
  rw [syllable_eq]
  generalize (List.range (syllables column).length).foldl _ _ = r at h ⊢
  obtain ⟨a, b⟩ := h
  rcases b with ⟨i, b1, b2, b3, b4, b5⟩ | ⟨rfl, b2⟩
  · dsimp only
    rw [if_neg (by rw [b4]; omega)]
    exact ⟨fun j hj s => by have := a j hj s; omega, .inl ⟨i, b1, b2, b3, by omega, fun j hj s => by have := b5 j hj s; omega⟩⟩
  · dsimp only
    exact ⟨fun j hj s => by rw [b2 j hj] at s; simp at s, .inr ⟨by simp, b2⟩⟩
theorem foldl_congr {α β : Type} (f g : β → α → β) (l : List α) (h : ∀ a ∈ l, ∀ b, f b a = g b a) (b : β) : l.foldl f b = l.foldl g b := by
  induction l generalizing b with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons, List.foldl_cons, h x (by simp), ih fun a ha => h a (by simp [ha])]
theorem find_text (str : Nat → Nat) (n column : Nat) (hc : column < 3) (e : Ends (str n)) :
    findSyllable str (syllables column).length column (-1) = (let r := findL (text str n) (syllables column).length column; (if r.1 = -1 then 0 else r.1.toNat, r.2)) := by
  rw [syllable_eq]
  unfold findL
  rw [foldl_congr (sylTurn str column) _ _ fun i hi p => ?_]
  rw [List.mem_range] at hi
  have pl := syl_plain column hc _ (syl_mem column i hi)
  have := same_text str n _ pl.1 e pl.2
  show (if ((syl column i).length : Int) ≤ p.1 then p else if same str (syl column i) then (((syl column i).length : Int), (i : Int)) else p) = _
  have q : same str (syl column i) = (syl column i).isPrefixOf (text str n) := by rw [Bool.eq_iff_iff, this, List.isPrefixOf_iff_prefix]
  rw [q]
/-- The three searches, one behind the other -/
def scan3 (x : List Nat) : Nat × Int × Int × Int :=
  let r := findL x 19 0
  let a := if r.1 = -1 then 0 else r.1.toNat
  let s := findL (x.drop a) 21 1
  let b := if s.1 = -1 then 0 else s.1.toNat
  let t := findL (x.drop (a + b)) 28 2
  let c := if t.1 = -1 then 0 else t.1.toNat
  (a + b + c, r.2, s.2, t.2)
def found (r : Int × Int) (n i : Nat) : Bool := r.1 == (n : Int) && r.2 == (i : Int)
theorem found_eq {r : Int × Int} {n i : Nat} (h : found r n i = true) : r = ((n : Int), (i : Int)) := by
  unfold found at h; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h; exact Prod.ext h.1 h.2
/-- The leading consonant is found from what is before the trailing one. -/
def check0 : Bool := (List.range 19).all fun l => (List.range 21).all fun v => found (findL (syl 0 l ++ syl 1 v) 19 0) (syl 0 l).length l &&
  (List.range 19).all fun i => decide ((syl 0 i).length ≤ (syl 0 l ++ syl 1 v).length) || !(syl 0 l ++ syl 1 v).isPrefixOf (syl 0 i)
def check1 : Bool := (List.range 21).all fun v => (List.range 28).all fun t => found (findL (syl 1 v ++ syl 2 t) 21 1) (syl 1 v).length v
def check2 : Bool := (List.range 28).all fun t => found (findL (syl 2 t) 28 2) (syl 2 t).length t
theorem check0_true : check0 = true := by decide +kernel
theorem check1_true : check1 = true := by decide +kernel
theorem check2_true : check2 = true := by decide +kernel
theorem prefix_more (s a z : List Nat) (h : s.length ≤ a.length ∨ ¬ a <+: s) : s.isPrefixOf (a ++ z) = s.isPrefixOf a := by
  rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
  constructor
  · intro p
    rcases h with h | h
    · exact List.prefix_of_prefix_length_le p (List.prefix_append a z) h
    · rcases Nat.le_total s.length a.length with l | l
      · exact List.prefix_of_prefix_length_le p (List.prefix_append a z) l
      · exact absurd (List.prefix_of_prefix_length_le (List.prefix_append a z) p l) h
  · intro p; exact p.trans (List.prefix_append a z)
theorem scan_all (l : Nat) (hl : l < 19) (v : Nat) (hv : v < 21) (t : Nat) (ht : t < 28) : scan3 (syl 0 l ++ syl 1 v ++ syl 2 t) = ((syl 0 l ++ syl 1 v ++ syl 2 t).length, (l : Int), (v : Int), (t : Int)) := by
  have h0 := check0_true
  unfold check0 at h0
  have h0 := List.all_eq_true.1 (List.all_eq_true.1 h0 l (by simpa using hl)) v (by simpa using hv)
  rw [Bool.and_eq_true] at h0
  have h1 := check1_true
  unfold check1 at h1
  have h1 := found_eq (List.all_eq_true.1 (List.all_eq_true.1 h1 v (by simpa using hv)) t (by simpa using ht))
  have h2 := check2_true
  unfold check2 at h2
  have h2 := found_eq (List.all_eq_true.1 h2 t (by simpa using ht))
  have e0 : findL (syl 0 l ++ syl 1 v ++ syl 2 t) 19 0 = (((syl 0 l).length : Int), (l : Int)) := by
    rw [← found_eq h0.1]
    unfold findL
    refine foldl_congr _ _ _ (fun i hi p => ?_) _
    have := List.all_eq_true.1 h0.2 i hi
    rw [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true, List.isPrefixOf_iff_prefix] at this
    dsimp only; rw [prefix_more _ _ _ this]
  have nn (n : Nat) : (if (n : Int) = -1 then 0 else (n : Int).toNat) = n := by rw [if_neg (by omega)]; rfl
  unfold scan3
  rw [e0]; dsimp only
  rw [nn, List.append_assoc, List.drop_left, h1]; dsimp only
  rw [nn, ← List.drop_drop, List.drop_left, List.drop_left, h2]; dsimp only
  rw [nn]; simp [Nat.add_assoc]
theorem findL_some (x : List Nat) (column : Nat) : let r := findL x (syllables column).length column
    (r = (-1, -1)) ∨ ∃ i : Nat, i < (syllables column).length ∧ r.2 = i ∧ r.1 = (syl column i).length ∧ syl column i <+: x := by
  unfold findL
  have : ∀ n, n ≤ (syllables column).length → let r := (List.range n).foldl (fun (p : Int × Int) i => let s := syl column i; if (s.length : Int) ≤ p.1 then p else if s.isPrefixOf x then ((s.length : Int), (i : Int)) else p) (-1, -1)
      (r = (-1, -1)) ∨ ∃ i : Nat, i < (syllables column).length ∧ r.2 = i ∧ r.1 = (syl column i).length ∧ syl column i <+: x := by
    intro n
    induction n with
    | zero => intro _; exact .inl rfl
    | succ n ih =>
      intro hn
      have := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      generalize (List.range n).foldl _ _ = r at this
      simp only [List.foldl_cons, List.foldl_nil]
      split
      · exact this
      · split
        · rename_i q; exact .inr ⟨n, by omega, rfl, rfl, List.isPrefixOf_iff_prefix.1 q⟩
        · exact this
  exact this _ (Nat.le_refl _)
/-- When all three are found and nothing is left, the text is the three. -/
theorem scan_sound (x : List Nat) (h1 : (scan3 x).2.1 ≠ -1) (h2 : (scan3 x).2.2.1 ≠ -1) (h3 : (scan3 x).2.2.2 ≠ -1) (h : (scan3 x).1 = x.length) :
    ∃ l v t : Nat, l < 19 ∧ v < 21 ∧ t < 28 ∧ (scan3 x).2 = ((l : Int), (v : Int), (t : Int)) ∧ x = syl 0 l ++ syl 1 v ++ syl 2 t := by
  have f0 := findL_some x 0
  unfold scan3 at h1 h2 h3 h ⊢
  dsimp only at h1 h2 h3 h f0 ⊢
  rw [show (syllables 0).length = 19 from rfl] at f0
  generalize findL x 19 0 = r0 at *
  rcases f0 with rfl | ⟨l, l1, l2, l3, l4⟩
  · exact absurd rfl h1
  have e0 : (if r0.1 = -1 then 0 else r0.1.toNat) = (syl 0 l).length := by rw [if_neg (by omega)]; omega
  rw [e0] at h2 h3 h ⊢
  have f1 := findL_some (x.drop (syl 0 l).length) 1
  dsimp only at f1
  rw [show (syllables 1).length = 21 from rfl] at f1
  generalize findL (x.drop (syl 0 l).length) 21 1 = r1 at *
  rcases f1 with rfl | ⟨v, v1, v2, v3, v4⟩
  · exact absurd rfl h2
  have e1 : (if r1.1 = -1 then 0 else r1.1.toNat) = (syl 1 v).length := by rw [if_neg (by omega)]; omega
  rw [e1] at h3 h ⊢
  have f2 := findL_some (x.drop ((syl 0 l).length + (syl 1 v).length)) 2
  dsimp only at f2
  rw [show (syllables 2).length = 28 from rfl] at f2
  generalize findL (x.drop ((syl 0 l).length + (syl 1 v).length)) 28 2 = r2 at *
  rcases f2 with rfl | ⟨t, t1, t2, t3, t4⟩
  · exact absurd rfl h3
  have e2 : (if r2.1 = -1 then 0 else r2.1.toNat) = (syl 2 t).length := by rw [if_neg (by omega)]; omega
  rw [e2] at h
  refine ⟨l, v, t, l1, v1, t1, by rw [l2, v2, t2], ?_⟩
  obtain ⟨a, rfl⟩ := l4
  rw [List.drop_left] at v4
  obtain ⟨b, rfl⟩ := v4
  rw [← List.drop_drop, List.drop_left, List.drop_left] at t4
  obtain ⟨c, rfl⟩ := t4
  simp only [List.length_append] at h
  have : c = [] := List.length_eq_zero_iff.1 (by omega)
  rw [this]; simp

/-! Hexadecimal numbers -/
def val (v c : Nat) : Nat := v * 16 + (if c < 58 then c - 48 else c - 55)
theorem value_eq (s : List Nat) : value s = s.foldl val 0 := rfl
theorem hex_loop (name : Nat → Nat) : ∀ (n i v : Nat) (r : Option Nat), hexLoop name n i v = r ↔ ((∀ c ∈ text (fun j => name (i + j)) n, Hex c) ∧ r = some ((text (fun j => name (i + j)) n).foldl val v)) ∨ ((∃ c ∈ text (fun j => name (i + j)) n, ¬ Hex c) ∧ r = none) := by
  intro n
  induction n with
  | zero => intro i v r; simp [hexLoop, text, eq_comm]
  | succ n ih =>
    intro i v r
    have e : (fun j => name (i + (j + 1))) = fun j => name (i + 1 + j) := by funext j; congr 1; omega
    rw [text_cons, e]
    unfold hexLoop
    simp only [Nat.add_zero, List.mem_cons, forall_eq_or_imp, exists_eq_or_imp, List.foldl_cons]
    by_cases a : 48 ≤ up (name i) ∧ up (name i) ≤ 57
    · have h : Hex (up (name i)) := .inl a
      have w : val v (up (name i)) = v * 16 + (up (name i) - 48) := by unfold val; rw [if_pos (by omega)]
      rw [if_pos a, ih, w]; simp [h]
    · rw [if_neg a]
      by_cases b : 65 ≤ up (name i) ∧ up (name i) ≤ 70
      · have h : Hex (up (name i)) := .inr b
        have w : val v (up (name i)) = v * 16 + (up (name i) - 65 + 10) := by unfold val; rw [if_neg (by omega)]; omega
        rw [if_pos b, ih, w]; simp [h]
      · have h : ¬ Hex (up (name i)) := by unfold Hex; omega
        rw [if_neg b]; simp [h, eq_comm]
theorem parse_law (name : Nat → Nat) (n v : Nat) : parseHex name n = some v ↔ 4 ≤ n ∧ n ≤ 6 ∧ name 0 ≠ 48 ∧ (∀ c ∈ text name n, Hex c) ∧ v = value (text name n) ∧ v ≤ 0x10ffff := by
  unfold parseHex
  by_cases a : (n : Int) < 4 ∨ (n : Int) > 6
  · rw [if_pos a]; constructor
    · simp
    · omega
  · rw [if_neg a]
    by_cases b : name 0 = 48
    · rw [if_pos b]; simp [b]
    · rw [if_neg b, Int.toNat_natCast]
      have z : (fun j => name (0 + j)) = name := by funext j; rw [Nat.zero_add]
      have h := (hex_loop name n 0 0 _).1 rfl
      rw [z] at h
      rcases h with ⟨h1, h2⟩ | ⟨⟨c, c1, c2⟩, h2⟩ <;> rw [h2]
      · dsimp only
        rw [← value_eq]
        by_cases d : value (text name n) > 0x10ffff
        · rw [if_pos d]; constructor
          · simp
          · rintro ⟨_, _, _, _, e, f⟩; omega
        · rw [if_neg d]; constructor
          · intro e; injection e with e; exact ⟨by omega, by omega, b, h1, e.symm, by omega⟩
          · rintro ⟨_, _, _, _, e, _⟩; rw [e]
      · dsimp only; constructor
        · simp
        · rintro ⟨_, _, _, e, _⟩; exact absurd (e c c1) c2
theorem digit_hex (d : Nat) (h : d < 16) : Hex (digit d) ∧ (if digit d < 58 then digit d - 48 else digit d - 55) = d := by
  unfold Hex digit; split <;> (split <;> omega)
theorem value_snoc (s : List Nat) (c : Nat) : value (s ++ [c]) = val (value s) c := by rw [value_eq, List.foldl_append]; rfl
theorem hexd_value (n c : Nat) (h : c < 16 ^ n) (p : 0 < n) : value (hexd n c) = c ∧ (∀ d ∈ hexd n c, Hex d) ∧ (c ≠ 0 → (hexd n c).head? ≠ some 48) ∧ hexd n c ≠ [] := by
  induction n generalizing c with
  | zero => omega
  | succ n ih =>
    have dg := digit_hex (c % 16) (Nat.mod_lt _ (by decide))
    unfold hexd
    by_cases q : c / 16 = 0
    · rw [if_pos q, List.nil_append]
      refine ⟨?_, by simpa using dg.1, ?_, by simp⟩
      · have := value_snoc [] (digit (c % 16)); rw [List.nil_append] at this; rw [this]; unfold val; rw [dg.2]; simp [value]; omega
      · intro z; simp only [List.head?_cons, ne_eq, Option.some.injEq]
        unfold digit; split <;> omega
    · rw [if_neg q]
      have n0 : 0 < n := by rcases Nat.eq_zero_or_pos n with rfl | h'; simp at h; omega; exact h'
      obtain ⟨a, b, d, e⟩ := ih (c / 16) (by rw [Nat.pow_succ] at h; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)) n0
      refine ⟨?_, ?_, ?_, by simp⟩
      · rw [value_snoc, a]; unfold val; rw [dg.2]; omega
      · intro x hx; rw [List.mem_append, List.mem_singleton] at hx; rcases hx with hx | rfl
        · exact b x hx
        · exact dg.1
      · intro _
        cases w : hexd n (c / 16) with
        | nil => exact absurd w e
        | cons y l => have := d q; rw [w] at this; simpa using this
/-- A number without a 0 in front is written in one way. -/
theorem value_inj (s t : List Nat) (hs : ∀ c ∈ s, Hex c) (ht : ∀ c ∈ t, Hex c) (s0 : s.head? ≠ some 48) (t0 : t.head? ≠ some 48) (e : value s = value t) : s = t := by
  have pos (s : List Nat) (hs : ∀ c ∈ s, Hex c) (s0 : s.head? ≠ some 48) (n : s ≠ []) : 0 < value s := by
    rcases List.eq_nil_or_concat s with h | ⟨s', c, h⟩
    · exact absurd h n
    · clear n e ht t0
      induction s' generalizing s c with
      | nil => rw [h] at hs s0 ⊢; have := hs c (by simp); simp at s0; unfold Hex at this; simp [value]; split <;> omega
      | cons y l _ =>
        rw [h] at hs s0 ⊢
        have hy := hs y (by simp)
        have y0 : y ≠ 48 := by simpa using s0
        have ge : ∀ (l : List Nat) (v : Nat), v ≤ l.foldl val v := by
          intro l; induction l with
          | nil => intro v; exact Nat.le_refl _
          | cons z l ih => intro v; rw [List.foldl_cons]; have := ih (val v z); unfold val at this ⊢; omega
        have := ge (l.concat c) (val 0 y)
        have z : value ((y :: l).concat c) = (l.concat c).foldl val (val 0 y) := rfl
        rw [z]
        have : 0 < val 0 y := by unfold val; unfold Hex at hy; split <;> omega
        omega
  have main : ∀ (n : Nat) (s t : List Nat), s.length ≤ n → (∀ c ∈ s, Hex c) → (∀ c ∈ t, Hex c) → s.head? ≠ some 48 → t.head? ≠ some 48 → value s = value t → s = t := by
    intro n
    induction n with
    | zero =>
      intro s t h _ ht _ t0 e
      have : s = [] := List.length_eq_zero_iff.1 (by omega)
      subst this
      cases t with
      | nil => rfl
      | cons y t => have := pos _ ht t0 (by simp); rw [← e] at this; simp [value] at this
    | succ n ih =>
      intro s t h hs ht s0 t0 e
      rcases List.eq_nil_or_concat s with a | ⟨s', c, a⟩
      · subst a
        cases t with
        | nil => rfl
        | cons y t => have := pos _ ht t0 (by simp); rw [← e] at this; simp [value] at this
      · rcases List.eq_nil_or_concat t with b | ⟨t', d, b⟩
        · subst b; have := pos s hs s0 (by rw [a]; simp); rw [e] at this; simp [value] at this
        · rw [List.concat_eq_append] at a b; subst a b
          rw [value_snoc, value_snoc] at e
          have hc := hs c (by simp)
          have hd := ht d (by simp)
          unfold Hex at hc hd
          have parts : value s' = value t' ∧ c = d := by unfold val at e; split at e <;> split at e <;> omega
          have hd' (l : List Nat) (x : Nat) (h : (l ++ [x]).head? ≠ some 48) : l.head? ≠ some 48 := by cases l with | nil => simp | cons y l => simpa using h
          rw [ih s' t' (by rw [List.length_append] at h; simp at h; omega) (fun c hc => hs c (by simp [hc])) (fun c hc => ht c (by simp [hc])) (hd' _ _ s0) (hd' _ _ t0) parts.1, parts.2]
  exact main s.length s t (Nat.le_refl _) hs ht s0 t0 e
theorem hexd_length (c : Nat) (h : 0x1000 ≤ c) (h' : c < 0x1000000) : 4 ≤ (hexd 8 c).length ∧ (hexd 8 c).length ≤ 6 := by
  have a : ¬ c / 16 = 0 := by omega
  have b : ¬ c / 16 / 16 = 0 := by omega
  have d : ¬ c / 16 / 16 / 16 = 0 := by omega
  have g : c / 16 / 16 / 16 / 16 / 16 / 16 = 0 := by omega
  by_cases e : c / 16 / 16 / 16 / 16 = 0
  · simp [hexd, a, b, d, e]
  · by_cases f : c / 16 / 16 / 16 / 16 / 16 = 0
    · simp [hexd, a, b, d, e, f]
    · simp [hexd, a, b, d, e, f, g]
theorem fmt_eq (c : Nat) (h : 0x1000 ≤ c) (h' : c < 0x1000000) : fmt04X c = hexd 8 c := by
  unfold fmt04X; dsimp only; rw [show 4 - (hexd 8 c).length = 0 by have := (hexd_length c h h').1; omega]; rfl
/-- The digits of a code, and only these, are read as the code. -/
theorem parse_code (name : Nat → Nat) (n c : Nat) (h : 0x1000 ≤ c) (h' : c ≤ 0x10ffff) : parseHex name n = some c ↔ text name n = fmt04X c := by
  rw [parse_law, fmt_eq c h (by omega)]
  obtain ⟨a, b, d, e⟩ := hexd_value 8 c (by omega) (by decide)
  have l := hexd_length c h (by omega)
  have head (m : 0 < n) : (text name n).head? = some (up (name 0)) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [text_cons]; rfl
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, _⟩
    refine value_inj _ _ h4 b ?_ (d (by omega)) (by rw [a]; exact h5.symm)
    rw [head (by omega)]; intro z; injection z with z; unfold up at z; split at z <;> omega
  · intro t
    have n' : n = (hexd 8 c).length := by rw [← t, text_length]
    refine ⟨by omega, by omega, ?_, by rw [t]; exact b, by rw [t, a], h'⟩
    intro z
    have := d (by omega)
    rw [← t, head (by omega), z] at this; exact this rfl

/-! The names -/
theorem prefixes_plain : ∀ p ∈ prefixes, Plain p ∧ 0 ∉ p ∧ 125 ∉ p := by unfold prefixes Plain; decide +kernel
/-- No one of the prefixes begins with another one. -/
def apart : Bool := (List.range 7).all fun i => (List.range 7).all fun j => i == j || !(prefixes.getD i []).isPrefixOf (prefixes.getD j [])
theorem apart_true : apart = true := by decide +kernel
theorem prefixes_apart (i : Nat) (hi : i < 7) (j : Nat) (hj : j < 7) (n : i ≠ j) : ¬ (prefixes.getD i [] <+: prefixes.getD j []) := by
  have h := apart_true
  unfold apart at h
  have h := List.all_eq_true.1 h i (by simpa using hi)
  have h := List.all_eq_true.1 h j (by simpa using hj)
  intro p
  rw [← List.isPrefixOf_iff_prefix] at p
  rw [p] at h; simp [n] at h
theorem prefixes_one (x : List Nat) (i j : Nat) (hi : i < 7) (hj : j < 7) (a : prefixes.getD i [] <+: x) (b : prefixes.getD j [] <+: x) : i = j := by
  by_cases e : i = j
  · exact e
  · exfalso
    rcases Nat.le_total (prefixes.getD i []).length (prefixes.getD j []).length with l | l
    · exact prefixes_apart i hi j hj e (List.prefix_of_prefix_length_le a b l)
    · exact prefixes_apart j hj i hi (Ne.symm e) (List.prefix_of_prefix_length_le b a l)
theorem prefix_mem (i : Nat) (h : i < 7) : prefixes.getD i [] ∈ prefixes := by
  have h' : i < prefixes.length := h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h']; exact List.getElem_mem h'
variable {T : Tables} {names : List (List Nat)}
/-- A name that is computed begins with the prefix of its character. -/
theorem named_prefix {c : Nat} {s : List Nat} (h : Named T names c s) : (∃ i : Nat, i < 7 ∧ findPrefix c ranges = i ∧ prefixes.getD i [] <+: s) ∨ ∃ p, p < names.length ∧ c = T.code p ∧ s = names.getD p [] := by
  cases h with
  | @hangul l v t a b d => exact .inl ⟨0, by decide, (prefix_zero _).2 (by omega), by rw [List.append_assoc, List.append_assoc]; exact List.prefix_append _ _⟩
  | @derived c i a b => exact .inl ⟨i, (prefix_range _ _ b).2.2, b, List.prefix_append _ _⟩
  | @table p a => exact .inr ⟨p, a, rfl, rfl⟩
theorem name_mem {p : Nat} (h : p < names.length) : names.getD p [] ∈ names := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h
theorem back_law (tg : Together T names) {c : Nat} {s : List Nat} (h : Named T names c s) : (∀ x, Named T names c x → x = s) ∧ ∀ d, Named T names d s → d = c := by
  constructor
  · intro x k
    cases h with
    | @hangul l v t a b d =>
      generalize e : 0xAC00 + (l * 21 + v) * 28 + t = c at k
      cases k with
      | @hangul l' v' t' a' b' d' =>
        have : l' = l := by omega
        have : v' = v := by omega
        have : t' = t := by omega
        subst l' v' t'; rfl
      | derived i f => rw [(prefix_zero _).2 (by omega)] at f; omega
      | table p => have := (tg.code _ p).2.1; rw [← e, (prefix_zero _).2 (by omega)] at this; omega
    | @derived c i a b =>
      cases k with
      | hangul a' b' d' => rw [(prefix_zero _).2 (by omega)] at b; omega
      | derived i' f => rw [b] at f; have := Int.ofNat.inj f; rw [this]
      | table p => have := (tg.code _ p).2.1; rw [b] at this; omega
    | @table p a =>
      generalize e : T.code p = c at k
      have pc := tg.code p a
      cases k with
      | hangul a' b' d' => rw [e, (prefix_zero _).2 (by omega)] at pc; omega
      | derived i' f => rw [e, f] at pc; omega
      | @table q a' => have qc := tg.code q a'; rw [← e] at qc; rw [show q = p by rw [← qc.2.2, pc.2.2]]
  · intro d k
    rcases named_prefix h with ⟨i, i1, i2, i3⟩ | ⟨p, p1, p2, p3⟩
    · rcases named_prefix k with ⟨j, j1, j2, j3⟩ | ⟨q, q1, q2, q3⟩
      · have ij := prefixes_one s i j i1 j1 i3 j3
        subst ij
        cases h with
        | @hangul l v t a b d =>
          generalize e : prefixes.getD 0 [] ++ syl 0 l ++ syl 1 v ++ syl 2 t = s at k
          cases k with
          | @hangul l' v' t' a' b' d' =>
            simp only [List.append_assoc] at e
            have e := List.append_cancel_left e
            have x := scan_all l a v b t d
            have y := scan_all l' a' v' b' t' d'
            simp only [List.append_assoc] at x y
            rw [e, y] at x
            simp only [Prod.mk.injEq] at x
            have : l' = l := by omega
            have : v' = v := by omega
            have : t' = t := by omega
            subst l' v' t'; rfl
          | @derived _ i' f g =>
            have := (prefix_zero (0xAC00 + (l * 21 + v) * 28 + t)).2 (by omega)
            rw [this] at i2; rw [j2] at g; omega
          | table p => have := (tg.code _ p).2.1; rw [j2] at this; omega
        | @derived c i' a b =>
          generalize e : prefixes.getD i' [] ++ fmt04X c = s at k
          cases k with
          | hangul a' b' d' => rw [(prefix_zero _).2 (by omega)] at j2; rw [i2] at b; omega
          | @derived d i'' f g =>
            rw [i2] at b; rw [j2] at g
            have x := Int.ofNat.inj b; have y := Int.ofNat.inj g
            subst x y
            have e := List.append_cancel_left e
            have rc := prefix_range _ _ i2
            have rd := prefix_range _ _ j2
            rw [fmt_eq _ (by omega) (by omega), fmt_eq _ (by omega) (by omega)] at e
            have vc := (hexd_value 8 c (by omega) (by decide)).1
            have vd := (hexd_value 8 d (by omega) (by decide)).1
            rw [← vc, ← vd, e]
          | table p => have := (tg.code _ p).2.1; rw [j2] at this; omega
        | table p => have := (tg.code _ p).2.1; rw [i2] at this; omega
      · exact absurd (by rw [← q3]; exact i3) (tg.plain _ (name_mem q1) _ (prefix_mem i i1))
    · rcases named_prefix k with ⟨j, j1, j2, j3⟩ | ⟨q, q1, q2, q3⟩
      · exact absurd (by rw [← p3]; exact j3) (tg.plain _ (name_mem p1) _ (prefix_mem j j1))
      · have nd := names_nodup T.B tg.spells
        have : p = q := by
          rw [p3, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem p1, List.getElem?_eq_getElem q1] at q3
          rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem] at nd
          have q3 : names[p] = names[q] := q3
          rcases Nat.lt_trichotomy p q with z | z | z
          · exact absurd q3 (nd p q p1 q1 z)
          · exact z
          · exact absurd q3.symm (nd q p q1 p1 z)
        rw [p2, q2, this]

end PyLean.CoreLibs.Una
