import PyLean.CoreLibs.ArgMod.Help

/-! The pattern of `HelpFormatter._expand_help` for what follows a `%`, said without an algorithm. -/

namespace PyLean.CoreLibs.ArgMod.Help

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSimpArgs false

def isDig (c : Nat) : Bool := decide (48 ≤ c ∧ c ≤ 57)
/-- `(?:\*|\d+)`, with ASCII digits. -/
def Number (w : PStr) : Prop := w = [42] ∨ (w ≠ [] ∧ ∀ c ∈ w, isDig c = true)
/-- `[-#0\ +]*(?:\*|\d+)?(?:\.(?:\*|\d+))?[hlL]?[diouxXeEfFgGcrsa]`. -/
def Tail (t : PStr) : Prop := ∃ fl w p h c, t = fl ++ w ++ p ++ h ++ [c] ∧ (∀ x ∈ fl, x ∈ cs "-#0 +") ∧ (w = [] ∨ Number w) ∧ (p = [] ∨ ∃ d, p = 46 :: d ∧ Number d) ∧
  (h = [] ∨ ∃ x, h = [x] ∧ x ∈ cs "hlL") ∧ c ∈ cs "diouxXeEfFgGcrsa"
theorem take_all {q : Nat → Bool} (a b : PStr) (ha : ∀ x ∈ a, q x = true) (hb : ∀ x, b.head? = some x → q x = false) : (a ++ b).takeWhile q = a := by
  rw [List.takeWhile_append_of_pos ha]
  cases b with
  | nil => simp
  | cons c b => simp [hb c rfl]
theorem digitsAt_number (w r : PStr) (hw : w = [] ∨ Number w) (hr : ∀ x, r.head? = some x → isDig x = false ∧ x ≠ 42) : digitsAt (w ++ r) = w.length := by
  have go : (∀ c ∈ w, isDig c = true) → digitsAt (w ++ r) = w.length := by
    intro h
    unfold digitsAt
    rw [if_neg, show (w ++ r).takeWhile (fun c => decide (48 ≤ c ∧ c ≤ 57)) = w from take_all w r h fun x hx => (hr x hx).1]
    cases w with
    | nil => intro e; exact (hr 42 (by simpa using e)).2 rfl
    | cons c w => intro e; simp at e; subst e; exact absurd (h 42 (by simp)) (by decide)
  rcases hw with rfl | rfl | ⟨_, h⟩
  · exact go (by simp)
  · simp [digitsAt]
  · exact go h
theorem number_pos (d r : PStr) (hd : Number d) (hr : ∀ x, r.head? = some x → isDig x = false ∧ x ≠ 42) : digitsAt (d ++ r) = d.length ∧ d.length ≠ 0 := by
  refine ⟨digitsAt_number d r (.inr hd) hr, ?_⟩
  rcases hd with rfl | ⟨h, _⟩
  · simp
  · simpa using h
theorem conv_ne (c : Nat) (h : c ∈ cs "diouxXeEfFgGcrsa") : isDig c = false ∧ c ≠ 42 ∧ c ≠ 46 ∧ c ∉ cs "hlL" ∧ c ∉ cs "-#0 +" ∧ c ≠ 40 := by
  have : ∀ c ∈ cs "diouxXeEfFgGcrsa", isDig c = false ∧ c ≠ 42 ∧ c ≠ 46 ∧ c ∉ cs "hlL" ∧ c ∉ cs "-#0 +" ∧ c ≠ 40 := by decide +kernel
  exact this c h
theorem mod_ne (c : Nat) (h : c ∈ cs "hlL") : isDig c = false ∧ c ≠ 42 ∧ c ≠ 46 ∧ c ∉ cs "-#0 +" ∧ c ≠ 40 := by
  have : ∀ c ∈ cs "hlL", isDig c = false ∧ c ≠ 42 ∧ c ≠ 46 ∧ c ∉ cs "-#0 +" ∧ c ≠ 40 := by decide +kernel
  exact this c h
/-- What follows the width and the precision. -/
theorem end_ne (h : PStr) (c : Nat) (r : PStr) (hh : h = [] ∨ ∃ x, h = [x] ∧ x ∈ cs "hlL") (hc : c ∈ cs "diouxXeEfFgGcrsa") : ∀ x, (h ++ c :: r).head? = some x → isDig x = false ∧ x ≠ 42 ∧ x ≠ 46 ∧ x ∉ cs "-#0 +" ∧ x ≠ 40 := by
  intro x hx
  rcases hh with rfl | ⟨y, rfl, hy⟩
  · simp at hx; subst hx; have := conv_ne c hc; exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩
  · simp at hx; subst hx; exact mod_ne y hy
theorem tailAt_of (t r : PStr) (ht : Tail t) : tailAt (t ++ r) = some t.length := by
  obtain ⟨fl, w, p, h, c, rfl, hf, hw, hp, hh, hc⟩ := ht
  -- zeros in front of the width are flags
  obtain ⟨z, w', rfl, hz, hw', h0⟩ : ∃ z w', w = z ++ w' ∧ (∀ x ∈ z, x = 48) ∧ (w' = [] ∨ Number w') ∧ ∀ x, w'.head? = some x → x ∉ cs "-#0 +" := by
    refine ⟨w.takeWhile (· == 48), w.dropWhile (· == 48), List.takeWhile_append_dropWhile.symm, fun x hx => ?_, ?_, fun x hx => ?_⟩
    · have : ∀ l : PStr, ∀ x ∈ l.takeWhile (· == 48), x = 48 := by
        intro l; induction l with
        | nil => simp
        | cons a l ih =>
          intro x hx; rw [List.takeWhile_cons] at hx
          split at hx
          · rcases List.mem_cons.1 hx with e | hx
            · rename_i g; subst e; simpa using g
            · exact ih x hx
          · simp at hx
      exact this w x hx
    · rcases hw with rfl | rfl | ⟨_, hd⟩
      · simp
      · right; left; rfl
      · by_cases e : w.dropWhile (· == 48) = []
        · exact .inl e
        · exact .inr (.inr ⟨e, fun x hx => hd x ((List.dropWhile_suffix _).subset hx)⟩)
    · have hne := List.head?_dropWhile_not (· == 48) w
      rw [hx] at hne
      have h48 : x ≠ 48 := by simpa using hne
      have hm : x ∈ w := (List.dropWhile_suffix _).subset (List.mem_of_mem_head? hx)
      rcases hw with rfl | rfl | ⟨_, hd⟩
      · simp at hm
      · simp at hm; subst hm; decide
      · have hd := hd x hm
        simp only [isDig, decide_eq_true_eq] at hd
        intro hc
        have : ∀ y ∈ cs "-#0 +", y = 48 ∨ y < 48 := by decide +kernel
        rcases this x hc with e | e
        · exact h48 e
        · omega
  have he := end_ne h c r hh hc
  have hpre : ∀ x, (p ++ (h ++ c :: r)).head? = some x → isDig x = false ∧ x ≠ 42 ∧ x ∉ cs "-#0 +" := by
    intro x hx
    rcases hp with rfl | ⟨d, rfl, _⟩
    · have := he x (by simpa using hx); exact ⟨this.1, this.2.1, this.2.2.2.1⟩
    · simp at hx; subst hx; decide
  have e1 : (fl ++ (z ++ w') ++ p ++ h ++ [c]) ++ r = (fl ++ z) ++ (w' ++ (p ++ (h ++ c :: r))) := by simp
  have t1 : (((fl ++ z) ++ (w' ++ (p ++ (h ++ c :: r)))).takeWhile fun c => decide (c ∈ cs "-#0 +")) = fl ++ z := by
    apply take_all
    · intro x hx; rcases List.mem_append.1 hx with hx | hx
      · simpa using hf x hx
      · rw [hz x hx]; decide
    · intro x hx
      cases w' with
      | nil => simpa using (hpre x (by simpa using hx)).2.2
      | cons a w' => simpa using h0 x (by simpa using hx)
  have t2 := digitsAt_number w' (p ++ (h ++ c :: r)) hw' fun x hx => ⟨(hpre x hx).1, (hpre x hx).2.1⟩
  have t3 : precAt (p ++ (h ++ c :: r)) = p.length := by
    rcases hp with rfl | ⟨d, rfl, hd⟩
    · have := he
      rw [List.nil_append]
      unfold precAt; split
      · rename_i heq; exact absurd rfl (this 46 (by rw [heq]; rfl)).2.2.1
      · rfl
    · have := number_pos d (h ++ c :: r) hd fun x hx => ⟨(he x hx).1, (he x hx).2.1⟩
      simp only [List.cons_append, precAt, this.1, this.2, if_false, List.length_cons]
  have t4 : modAt (h ++ c :: r) = h.length := by
    rcases hh with rfl | ⟨y, rfl, hy⟩
    · simp only [List.nil_append, modAt]; rw [if_neg (conv_ne c hc).2.2.2.1]; rfl
    · simp only [List.singleton_append, modAt]; rw [if_pos hy]; rfl
  unfold tailAt
  simp only [e1, t1, List.drop_left, t2, t3, t4, hc, if_true]
  simp [Nat.add_assoc]
theorem tailAt_some (s : PStr) (n : Nat) (h : tailAt s = some n) : ∃ t r, s = t ++ r ∧ t.length = n ∧ Tail t := by
  have num : ∀ s : PStr, (s.take (digitsAt s) = [] ∨ Number (s.take (digitsAt s))) ∧ (digitsAt s ≠ 0 → Number (s.take (digitsAt s))) ∧ digitsAt s ≤ s.length := by
    intro s
    unfold digitsAt
    split
    · rename_i h; cases s with
      | nil => simp at h
      | cons c s => simp at h; subst h; exact ⟨.inr (.inl rfl), fun _ => .inl rfl, by simp⟩
    · have e : s.take (s.takeWhile fun c => decide (48 ≤ c ∧ c ≤ 57)).length = s.takeWhile fun c => decide (48 ≤ c ∧ c ≤ 57) := (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm
      have hd : ∀ l : PStr, ∀ x ∈ l.takeWhile (fun c => decide (48 ≤ c ∧ c ≤ 57)), isDig x = true := by
        intro l; induction l with
        | nil => simp
        | cons a l ih => intro x hx; rw [List.takeWhile_cons] at hx; split at hx
                         · rcases List.mem_cons.1 hx with e | hx
                           · rename_i g; subst e; exact g
                           · exact ih x hx
                         · simp at hx
      rw [e]
      refine ⟨?_, fun h => .inr ⟨fun e => h (by rw [e]; rfl), hd s⟩, (List.takeWhile_prefix _).length_le⟩
      by_cases h0 : (s.takeWhile fun c => decide (48 ≤ c ∧ c ≤ 57)) = []
      · exact .inl h0
      · exact .inr (.inr ⟨h0, hd s⟩)
  unfold tailAt at h
  dsimp only at h
  generalize hf : (s.takeWhile fun c => decide (c ∈ cs "-#0 +")).length = f at h
  have hfl : ∀ x ∈ s.take f, x ∈ cs "-#0 +" := by
    have e : s.take f = s.takeWhile fun c => decide (c ∈ cs "-#0 +") := by rw [← hf]; exact (List.prefix_iff_eq_take.1 (List.takeWhile_prefix _)).symm
    rw [e]
    have : ∀ l : PStr, ∀ x ∈ l.takeWhile (fun c => decide (c ∈ cs "-#0 +")), x ∈ cs "-#0 +" := by
      intro l; induction l with
      | nil => simp
      | cons a l ih => intro x hx; rw [List.takeWhile_cons] at hx; split at hx
                       · rcases List.mem_cons.1 hx with e | hx
                         · rename_i g; subst e; simpa using g
                         · exact ih x hx
                       · simp at hx
    exact this s
  have hs0 := List.take_append_drop f s
  have hfn : (s.take f).length = f := by rw [List.length_take]; have := (List.takeWhile_prefix (l := s) fun c => decide (c ∈ cs "-#0 +")).length_le; omega
  generalize s.drop f = a at h hs0
  have hw := num a
  have hs1 := List.take_append_drop (digitsAt a) a
  have hwn : (a.take (digitsAt a)).length = digitsAt a := by rw [List.length_take]; omega
  generalize digitsAt a = w at h hw hs1 hwn
  generalize a.drop w = b at h hs1
  have hs1' := hs1; clear hs1
  obtain ⟨p, hp, hpp⟩ : ∃ p, precAt b = p ∧ (b.take p).length = p ∧ (b.take p = [] ∨ ∃ d, b.take p = 46 :: d ∧ Number d) := by
    refine ⟨_, rfl, ?_⟩
    unfold precAt
    split
    · rename_i x
      split
      · simp
      · rename_i h0
        have := num x
        exact ⟨by simp [List.length_take]; omega, .inr ⟨x.take (digitsAt x), by simp, this.2.1 h0⟩⟩
    · simp
  rw [hp] at h
  have hs2 := List.take_append_drop p b
  generalize b.drop p = d at h hs2
  obtain ⟨m, hm, hmm⟩ : ∃ m, modAt d = m ∧ (d.take m).length = m ∧ (d.take m = [] ∨ ∃ x, d.take m = [x] ∧ x ∈ cs "hlL") := by
    refine ⟨_, rfl, ?_⟩
    unfold modAt
    split
    · rename_i c l
      split
      · rename_i hc; exact ⟨rfl, .inr ⟨c, rfl, hc⟩⟩
      · simp
    · simp
  rw [hm] at h
  have hs3 := List.take_append_drop m d
  generalize d.drop m = e at h hs3
  cases e with
  | nil => simp at h
  | cons c r =>
    simp only at h
    split at h
    · rename_i hc
      cases h
      refine ⟨s.take f ++ a.take w ++ b.take p ++ d.take m ++ [c], r, ?_, ?_, _, _, _, _, c, rfl, hfl, hw.1, hpp.2, hmm.2, hc⟩
      · have : s = s.take f ++ (a.take w ++ (b.take p ++ (d.take m ++ c :: r))) := by rw [hs3, hs2, hs1', hs0]
        simpa using this
      · simp only [List.length_append, hfn, hwn, hpp.1, hmm.1, List.length_singleton]
    · cases h
/-- What the pattern takes after a `%` that no `%` follows: `specAt` finds a key and a length exactly if so many characters are `(key)`, or nothing, and then a tail; so there is at most one. -/
def SpecRow (f : PStr → Option (Option PStr × Nat)) : Prop :=
  (∀ s k n, f s = some (some k, n) ↔ ∃ t r, s = 40 :: (k ++ 41 :: (t ++ r)) ∧ 41 ∉ k ∧ Tail t ∧ n = k.length + 2 + t.length) ∧
  ∀ s n, f s = some (none, n) ↔ ∃ t r, s = t ++ r ∧ Tail t ∧ n = t.length
theorem tail_head (t : PStr) (h : Tail t) : ∀ x, t.head? = some x → x ≠ 40 := by
  obtain ⟨fl, w, p, h, c, rfl, hf, hw, hp, hh, hc⟩ := h
  have all : ∀ x ∈ fl ++ w ++ p ++ h ++ [c], x ≠ 40 := by
    have dig : ∀ d, Number d → ∀ x ∈ d, x ≠ 40 := by
      intro d hd x hx
      rcases hd with rfl | ⟨_, hd⟩
      · simp at hx; subst hx; decide
      · have := hd x hx; simp only [isDig, decide_eq_true_eq] at this; omega
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · have : ∀ y ∈ cs "-#0 +", y ≠ 40 := by decide +kernel
      exact this x (hf x hx)
    · rcases hw with rfl | hw
      · simp at hx
      · exact dig w hw x hx
    · rcases hp with rfl | ⟨d, rfl, hd⟩
      · simp at hx
      · rcases List.mem_cons.1 hx with e | hx
        · subst e; decide
        · exact dig d hd x hx
    · rcases hh with rfl | ⟨y, rfl, hy⟩
      · simp at hx
      · simp at hx; subst hx; exact (mod_ne x hy).2.2.2.2
    · subst hx; exact (conv_ne x hc).2.2.2.2.2
  intro x hx; exact all x (List.mem_of_mem_head? hx)
theorem key_split (k q : PStr) (h : 41 ∉ k) : (k ++ 41 :: q).takeWhile (· ≠ 41) = k := take_all k _ (fun x hx => by simp; intro e; subst e; exact h hx) (by simp)
theorem specAt_key (r : PStr) : specAt (40 :: r) = if (r.takeWhile (· ≠ 41)).length < r.length then (tailAt (r.drop ((r.takeWhile (· ≠ 41)).length + 1))).map fun m => (some (r.takeWhile (· ≠ 41)), (r.takeWhile (· ≠ 41)).length + 2 + m) else none := rfl
theorem specAt_plain (s : PStr) (h : ∀ x, s.head? = some x → x ≠ 40) : specAt s = (tailAt s).map fun m => (none, m) := by
  unfold specAt; split
  · exact absurd rfl (h 40 rfl)
  · rfl
theorem spec_row : SpecRow specAt := by
  constructor
  · intro s k n
    constructor
    · intro h
      by_cases h40 : ∃ r, s = 40 :: r
      · obtain ⟨r, rfl⟩ := h40
        rw [specAt_key] at h
        split at h
        · rename_i hl
          rw [Option.map_eq_some_iff] at h
          obtain ⟨m, hm, he⟩ := h
          cases he
          obtain ⟨t, q, hq, ht, htt⟩ := tailAt_some _ _ hm
          have hr := (List.takeWhile_append_dropWhile (p := (· ≠ 41)) (l := r)).symm
          have hno : ∀ l : PStr, 41 ∉ l.takeWhile (· ≠ 41) := by
            intro l; induction l with
            | nil => simp
            | cons a l ih => rw [List.takeWhile_cons]; split
                             · rename_i g; simp at g ih ⊢; exact ⟨fun e => g e.symm, ih⟩
                             · simp
          have hd : r.dropWhile (· ≠ 41) = 41 :: r.drop ((r.takeWhile (· ≠ 41)).length + 1) := by
            have h1 : r.drop (r.takeWhile (· ≠ 41)).length = r.dropWhile (· ≠ 41) := by
              have := List.drop_left (l₁ := r.takeWhile (· ≠ 41)) (l₂ := r.dropWhile (· ≠ 41))
              rwa [List.takeWhile_append_dropWhile] at this
            have hx := List.head?_dropWhile_not (· ≠ 41) r
            cases hz : r.dropWhile (· ≠ 41) with
            | nil => rw [hz] at hr; have := congrArg List.length hr; simp only [List.append_nil] at this; omega
            | cons a l =>
              rw [hz] at hx; simp at hx; subst hx
              rw [← List.drop_drop, h1, hz]; rfl
          refine ⟨t, q, ?_, hno r, htt, by omega⟩
          rw [← hq, ← hd, ← hr]
        · cases h
      · rw [specAt_plain s (by intro x hx e; subst e; cases s with | nil => simp at hx | cons a l => simp at hx; subst hx; exact h40 ⟨l, rfl⟩)] at h
        cases ht : tailAt s <;> rw [ht] at h <;> simp at h
    · rintro ⟨t, r, rfl, hk, ht, rfl⟩
      rw [specAt_key, key_split k _ hk, if_pos (by simp), show (k ++ 41 :: (t ++ r)).drop (k.length + 1) = t ++ r by rw [← List.drop_drop]; simp, tailAt_of t r ht]; rfl
  · intro s n
    constructor
    · intro h
      by_cases h40 : ∃ r, s = 40 :: r
      · obtain ⟨r, rfl⟩ := h40
        rw [specAt_key] at h
        split at h
        · rw [Option.map_eq_some_iff] at h; obtain ⟨m, _, he⟩ := h; cases he
        · cases h
      · rw [specAt_plain s (by intro x hx e; subst e; cases s with | nil => simp at hx | cons a l => simp at hx; subst hx; exact h40 ⟨l, rfl⟩), Option.map_eq_some_iff] at h
        obtain ⟨m, hm, he⟩ := h; cases he
        obtain ⟨t, r, h1, h2, h3⟩ := tailAt_some s n hm
        exact ⟨t, r, h1, h3, h2.symm⟩
    · rintro ⟨t, r, rfl, ht, rfl⟩
      have hne : t ≠ [] := by obtain ⟨fl, w, p, h, c, rfl, _⟩ := ht; simp
      rw [specAt_plain _ (by intro x hx; apply tail_head t ht; cases t with | nil => exact absurd rfl hne | cons a l => simpa using hx), tailAt_of t r ht]; rfl
theorem spec_wrong : ¬ SpecRow (fun _ => none) ∧ ¬ SpecRow (fun s => (specAt s).map fun q => (q.1, q.2 + 1)) ∧ ¬ SpecRow (fun s => (tailAt s).map fun m => (none, m)) := by
  have hT : Tail (cs "s") := ⟨[], [], [], [], 115, rfl, by simp, .inl rfl, .inl rfl, .inl rfl, by decide⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h.2 (cs "s") 1).2 ⟨cs "s", [], rfl, hT, rfl⟩) (by decide +kernel)
  · exact absurd ((h.2 (cs "s") 1).2 ⟨cs "s", [], rfl, hT, rfl⟩) (by decide +kernel)
  · exact absurd ((h.1 (cs "(a)s") (cs "a") 4).2 ⟨cs "s", [], rfl, by decide, hT, rfl⟩) (by decide +kernel)
end PyLean.CoreLibs.ArgMod.Help
