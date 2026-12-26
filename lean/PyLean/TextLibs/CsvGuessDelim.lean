import PyLean.TextLibs.CsvGuessLaws

/-! What `Sniffer._guess_delimiter` gives, for every sample, every `delimiters` and every `self.preferred`. -/

namespace PyLean.TextLibs.Csv

open PyLean PyLean.TextLibs

/-! ### Dicts -/

section
variable {β : Type}

def keysD (d : List (Nat × β)) : List Nat := d.map (·.1)

theorem lookup_none {d : List (Nat × β)} {k : Nat} : d.lookup k = none ↔ k ∉ keysD d := by
  induction d with
  | nil => simp [keysD]
  | cons x r ih =>
    rcases x with ⟨a, b⟩
    simp only [List.lookup, keysD, List.map_cons, List.mem_cons, not_or] at ih ⊢
    cases h : k == a
    · simp only [ih]
      have : k ≠ a := by simpa using h
      simp [this]
    · have : k = a := by simpa using h
      simp [this]

theorem lookup_mem {d : List (Nat × β)} (h : (keysD d).Nodup) {k : Nat} {v : β} : d.lookup k = some v ↔ (k, v) ∈ d := by
  induction d with
  | nil => simp
  | cons x r ih =>
    rcases x with ⟨a, b⟩
    simp only [keysD, List.map_cons, List.nodup_cons] at h
    simp only [List.lookup, List.mem_cons, Prod.mk.injEq]
    cases hk : k == a
    · have : k ≠ a := by simpa using hk
      simp only [this, false_and, false_or]
      exact ih h.2
    · have : k = a := by simpa using hk
      subst this
      constructor
      · intro e; cases e; exact .inl ⟨rfl, rfl⟩
      · rintro (⟨_, rfl⟩ | hm)
        · rfl
        · exact absurd (List.mem_map.2 ⟨_, hm, rfl⟩) h.1

theorem lookup_setKey (k : Nat) (v : β) (x : Nat) : ∀ d : List (Nat × β),
    (setKey d k v).lookup x = if x = k then some v else d.lookup x
  | [] => by by_cases h : x = k <;> simp [setKey, List.lookup, h, beq_eq_false_iff_ne.2]
  | (a, b) :: r => by
    have ih := lookup_setKey k v x r
    by_cases ha : a = k
    · subst ha
      by_cases h : x = a
      · simp [setKey, List.lookup, h]
      · simp [setKey, List.lookup, h, beq_eq_false_iff_ne.2 h]
    · by_cases h : x = a
      · subst h; simp [setKey, List.lookup, ha]
      · simp [setKey, List.lookup, ha, beq_eq_false_iff_ne.2 h, ih]

theorem keys_setKey (k : Nat) (v : β) : ∀ d : List (Nat × β), (∀ x, x ∈ keysD (setKey d k v) ↔ x = k ∨ x ∈ keysD d) ∧
    ((keysD d).Nodup → (keysD (setKey d k v)).Nodup)
  | [] => by simp [setKey, keysD]
  | (a, b) :: r => by
    obtain ⟨h1, h2⟩ := keys_setKey k v r
    by_cases ha : a = k
    · subst ha
      simp only [setKey, beq_self_eq_true, ↓reduceIte, keysD, List.map_cons, List.mem_cons]
      exact ⟨fun x => ⟨.inr, fun h => h.elim .inl id⟩, id⟩
    · have ha' : (a == k) = false := by simpa using ha
      simp only [setKey, ha', Bool.false_eq_true, ↓reduceIte, keysD, List.map_cons, List.mem_cons, List.nodup_cons] at h1 h2 ⊢
      refine ⟨fun x => ?_, fun h => ⟨fun hm => ?_, h2 h.2⟩⟩
      · rw [h1]; constructor <;> (rintro (h | h | h) <;> simp [h])
      · rcases (h1 a).1 hm with h' | h'
        · exact ha h'
        · exact h.1 h'

theorem lookup_snoc (k : Nat) (v : β) (x : Nat) : ∀ d : List (Nat × β), k ∉ keysD d →
    (d ++ [(k, v)]).lookup x = if x = k then some v else d.lookup x
  | [], _ => by by_cases h : x = k <;> simp [List.lookup, h, beq_eq_false_iff_ne.2]
  | (a, b) :: r, hk => by
    simp only [keysD, List.map_cons, List.mem_cons, not_or] at hk
    have ih := lookup_snoc k v x r hk.2
    by_cases h : x = a
    · subst h; simp [List.lookup, Ne.symm hk.1]
    · simp [List.lookup, beq_eq_false_iff_ne.2 h, ih]

end

/-! ### The frequency table -/

theorem count1_cons (a : Nat) (l : List Nat) (c : Nat) : count1 (a :: l) c = (if a = c then 1 else 0) + count1 l c := by
  by_cases h : a = c <;> simp [count1, h, Nat.add_comm]

theorem count1_zero {l : List Nat} {c : Nat} : count1 l c = 0 ↔ c ∉ l := by
  induction l with
  | nil => simp [count1]
  | cons a r ih =>
    rw [count1_cons]
    by_cases h : a = c
    · simp [h]
    · simp [h, ih, Ne.symm h]

theorem counterOf_spec : ∀ (l : List Nat) (acc : List (Nat × Nat)), (keysD acc).Nodup → (keysD (counterOf l acc)).Nodup ∧
    ∀ c, (counterOf l acc).lookup c = if c ∈ l then some ((acc.lookup c).getD 0 + count1 l c) else acc.lookup c
  | [], acc, h => ⟨h, fun c => by simp [counterOf]⟩
  | a :: r, acc, h => by
    cases ha : acc.lookup a with
    | some n =>
      obtain ⟨h1, h2⟩ := counterOf_spec r (setKey acc a (n + 1)) ((keys_setKey a (n + 1) acc).2 h)
      simp only [counterOf, ha]
      refine ⟨h1, fun c => ?_⟩
      rw [h2, lookup_setKey, count1_cons]
      by_cases hc : c = a
      · subst hc
        by_cases hr : c ∈ r
        · simp [hr, ha, Nat.add_assoc]
        · simp [hr, ha, count1_zero.2 hr]
      · simp [hc, Ne.symm hc]
    | none =>
      have hk : a ∉ keysD acc := lookup_none.1 ha
      have hn : (keysD (acc ++ [(a, 1)])).Nodup := by
        simp only [keysD, List.map_append, List.map_cons, List.map_nil, List.nodup_append]
        exact ⟨h, by simp, fun x hx y hy e => hk (by rw [List.mem_singleton.1 hy] at e; exact e ▸ hx)⟩
      obtain ⟨h1, h2⟩ := counterOf_spec r (acc ++ [(a, 1)]) hn
      simp only [counterOf, ha]
      refine ⟨h1, fun c => ?_⟩
      rw [h2, lookup_snoc _ _ _ _ hk, count1_cons]
      by_cases hc : c = a
      · subst hc
        by_cases hr : c ∈ r
        · simp [hr, ha]
        · simp [hr, ha, count1_zero.2 hr]
      · simp [hc, Ne.symm hc]

abbrev Table := List (Nat × List (Nat × Nat))

theorem bumpChar_spec (c n : Nat) : ∀ cf : Table, (∀ x, (bumpChar cf c n).lookup x =
      if x = c then some (bump ((cf.lookup c).getD []) n) else cf.lookup x) ∧
    (∀ x, x ∈ keysD (bumpChar cf c n) ↔ x = c ∨ x ∈ keysD cf) ∧ ((keysD cf).Nodup → (keysD (bumpChar cf c n)).Nodup)
  | [] => by
    refine ⟨fun x => ?_, by simp [bumpChar, keysD], by simp [bumpChar, keysD]⟩
    by_cases h : x = c <;> simp [bumpChar, List.lookup, h, beq_eq_false_iff_ne.2]
  | (a, w) :: r => by
    obtain ⟨h1, h2, h3⟩ := bumpChar_spec c n r
    by_cases ha : a = c
    · subst ha
      simp only [bumpChar, beq_self_eq_true, ↓reduceIte, keysD, List.map_cons, List.mem_cons]
      refine ⟨fun x => ?_, fun x => ⟨.inr, fun h => h.elim .inl id⟩, id⟩
      by_cases h : x = a
      · simp [List.lookup, h]
      · simp [List.lookup, h, beq_eq_false_iff_ne.2 h]
    · have ha' : (a == c) = false := by simpa using ha
      have hc' : (c == a) = false := by simpa using Ne.symm ha
      simp only [bumpChar, ha', Bool.false_eq_true, ↓reduceIte, keysD, List.map_cons, List.mem_cons, List.nodup_cons] at h2 h3 ⊢
      refine ⟨fun x => ?_, fun x => ?_, fun h => ⟨fun hm => ?_, h3 h.2⟩⟩
      · by_cases h : x = a
        · subst h; simp [List.lookup, ha]
        · simp [List.lookup, beq_eq_false_iff_ne.2 h, h1, hc']
      · rw [h2]; constructor <;> (rintro (h | h | h) <;> simp [h])
      · rcases (h2 a).1 hm with h' | h'
        · exact ha h'
        · exact h.1 h'

theorem fold_line : ∀ (its : List (Nat × Nat)) (cf : Table), (keysD its).Nodup → (keysD cf).Nodup →
    let cf' := its.foldl (fun cf x => if x.1 < 128 then bumpChar cf x.1 x.2 else cf) cf
    (keysD cf').Nodup ∧ ∀ c, cf'.lookup c = match its.lookup c with
      | some n => if c < 128 then some (bump ((cf.lookup c).getD []) n) else cf.lookup c
      | none => cf.lookup c
  | [], cf, _, h => ⟨h, fun _ => rfl⟩
  | (a, n) :: r, cf, hi, h => by
    simp only [keysD, List.map_cons, List.nodup_cons] at hi
    have hb := bumpChar_spec a n cf
    have hra : r.lookup a = none := lookup_none.2 hi.1
    by_cases ha : a < 128
    · obtain ⟨h1, h2⟩ := fold_line r (bumpChar cf a n) hi.2 (hb.2.2 h)
      simp only [List.foldl_cons, ha, ↓reduceIte]
      refine ⟨h1, fun c => ?_⟩
      rw [h2]
      by_cases hc : c = a
      · subst hc; simp [List.lookup, hra, hb.1, ha]
      · simp [List.lookup, beq_eq_false_iff_ne.2 hc, hb.1, hc]
    · obtain ⟨h1, h2⟩ := fold_line r cf hi.2 h
      simp only [List.foldl_cons, ha, ↓reduceIte]
      refine ⟨h1, fun c => ?_⟩
      rw [h2]
      by_cases hc : c = a
      · subst hc; simp [List.lookup, hra, ha]
      · simp [List.lookup, beq_eq_false_iff_ne.2 hc]

/-- How often `c` is on each line that has it. -/
def freqs (L : List (List Nat)) (c : Nat) : List Nat := (L.map (count1 · c)).filter (· ≠ 0)

theorem freqs_snoc (L : List (List Nat)) (l : List Nat) (c : Nat) :
    freqs (L ++ [l]) c = freqs L c ++ if c ∈ l then [count1 l c] else [] := by
  have := @count1_zero l c
  by_cases h : c ∈ l
  · have h' : count1 l c ≠ 0 := fun e => (this.1 e) h
    simp [freqs, h, h']
  · simp [freqs, h, this.2 h]

/-- The table is right for the lines `L`. -/
def TableOk (L : List (List Nat)) (cf : Table) : Prop := (keysD cf).Nodup ∧
  ∀ c, cf.lookup c = if c < 128 ∧ freqs L c ≠ [] then some ((freqs L c).foldl bump []) else none

theorem table_line {L : List (List Nat)} {cf : Table} (h : TableOk L cf) (l : List Nat) : TableOk (L ++ [l]) (addLine cf l) := by
  obtain ⟨c1, c2⟩ := counterOf_spec l [] (by simp [keysD])
  obtain ⟨f1, f2⟩ := fold_line (counterOf l []) cf c1 h.1
  refine ⟨f1, fun c => ?_⟩
  show (List.foldl _ cf (counterOf l [])).lookup c = _
  rw [f2, c2, freqs_snoc, h.2]
  by_cases hl : c ∈ l
  · by_cases hc : c < 128
    · by_cases hf : freqs L c = []
      · simp [hl, hc, hf]
      · simp [hl, hc, hf]
    · simp [hl, hc]
  · simp [hl]

theorem table_lines : ∀ (ls L : List (List Nat)) (cf : Table), TableOk L cf → TableOk (L ++ ls) (ls.foldl addLine cf)
  | [], L, cf, h => by simpa using h
  | l :: r, L, cf, h => by
    have := table_lines r (L ++ [l]) (addLine cf l) (table_line h l)
    simpa using this

/-! ### The mode of a character -/

/-- On how many of the lines `c` is found exactly `f` times. -/
def occurs (L : List (List Nat)) (c f : Nat) : Nat := (L.filter fun l => count1 l c == f).length

def total (I : List (Nat × Nat)) : Nat := (I.map (·.2)).foldl (· + ·) 0

theorem foldl_add : ∀ (l : List Nat) (a : Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0
  | [], _ => rfl
  | x :: r, a => by simp only [List.foldl_cons]; rw [foldl_add r (a + x), foldl_add r (0 + x)]; omega

theorem total_cons (x : Nat × Nat) (I : List (Nat × Nat)) : total (x :: I) = x.2 + total I := by
  simp only [total, List.map_cons, List.foldl_cons]; rw [foldl_add]; omega

theorem total_append (I J : List (Nat × Nat)) : total (I ++ J) = total I + total J := by
  induction I with
  | nil => simp [total]
  | cons x r ih => simp only [List.cons_append, total_cons, ih]; omega

theorem total_bump (k : Nat) : ∀ d : List (Nat × Nat), total (bump d k) = total d + 1
  | [] => rfl
  | (x, n) :: r => by
    have ih := total_bump k r
    cases h : x == k <;> simp only [bump, h, Bool.false_eq_true, ↓reduceIte, total_cons, ih] <;> omega

theorem total_foldl : ∀ (l : List Nat) (d : List (Nat × Nat)), total (l.foldl bump d) = total d + l.length
  | [], _ => rfl
  | x :: r, d => by simp only [List.foldl_cons, total_foldl r, total_bump, List.length_cons]; omega

theorem total_erase {b : Nat × Nat} : ∀ {I : List (Nat × Nat)}, b ∈ I → total (I.erase b) + b.2 = total I
  | x :: r, h => by
    by_cases hx : x = b
    · subst hx; simp only [List.erase_cons_head, total_cons]; omega
    · have hb : b ∈ r := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hx
        · exact h
      rw [List.erase_cons_tail (by simpa using hx), total_cons, total_cons, ← total_erase hb]; omega

theorem maxItem_spec {I : List (Nat × Nat)} (h : I ≠ []) : maxItem I ∈ I ∧ ∀ y ∈ I, y.2 ≤ (maxItem I).2 := by
  rcases I with _ | ⟨x, r⟩
  · exact absurd rfl h
  have := maxFold r [x] x ⟨[], [], rfl, fun _ h => nomatch h⟩ (by simp)
  simp only [List.singleton_append] at this
  obtain ⟨⟨a, c, h1, _⟩, h2⟩ := this
  exact ⟨by show List.foldl _ x r ∈ x :: r; rw [h1]; simp, h2⟩

/-- `modes[char]`: a largest item, less all the others. -/
theorem modeOf_spec {I : List (Nat × Nat)} (h : I ≠ []) :
    (∃ m, I = [(0, m)] ∧ modeOf I = none) ∨
    ∃ f m : Nat, modeOf I = some (f, 2 * (m : Int) - total I) ∧ (f, m) ∈ I ∧ ∀ y ∈ I, y.2 ≤ m := by
  rcases I with _ | ⟨⟨f, m⟩, _ | ⟨y, r⟩⟩
  · exact absurd rfl h
  · by_cases hf : f = 0
    · subst hf; exact .inl ⟨m, rfl, rfl⟩
    · refine .inr ⟨f, m, ?_, by simp, by simp⟩
      simp only [modeOf, beq_iff_eq, hf, ↓reduceIte, total_cons]
      simp only [total, List.map_nil, List.foldl_nil, Nat.add_zero, Option.some.injEq, Prod.mk.injEq, true_and]
      omega
  · refine .inr ⟨(maxItem ((f, m) :: y :: r)).1, (maxItem ((f, m) :: y :: r)).2, ?_, (maxItem_spec h).1, (maxItem_spec h).2⟩
    have := total_erase (maxItem_spec h).1
    simp only [modeOf, Option.some.injEq, Prod.mk.injEq, true_and]
    simp only [total] at this ⊢
    omega

theorem occurs_count (L : List (List Nat)) (c f : Nat) : occurs L c f = (L.map (count1 · c)).count f := by
  unfold occurs
  induction L with
  | nil => rfl
  | cons l r ih =>
    by_cases h : count1 l c = f <;> simp [List.filter_cons, List.count_cons, h, ih]

theorem occurs_two (L : List (List Nat)) (c f g : Nat) (h : f ≠ g) : occurs L c f + occurs L c g ≤ L.length := by
  unfold occurs
  induction L with
  | nil => simp
  | cons l r ih =>
    by_cases h1 : count1 l c = f
    · have : count1 l c ≠ g := h1 ▸ h
      simp [List.filter_cons, h1, h]; omega
    · by_cases h2 : count1 l c = g <;> simp [List.filter_cons, h1, h2, Ne.symm h] <;> omega

theorem occurs_zero (L : List (List Nat)) (c : Nat) : occurs L c 0 + (freqs L c).length = L.length := by
  unfold occurs freqs
  induction L with
  | nil => rfl
  | cons l r ih => by_cases h : count1 l c = 0 <;> simp [List.filter_cons, h] at ih ⊢ <;> omega

/-- The items of a character: its frequencies, 0 included, each with the number of lines. -/
theorem items_spec (L : List (List Nat)) (c : Nat) :
    let I := itemsOf L.length ((freqs L c).foldl bump [])
    total I = L.length ∧ (∀ f m, (f, m) ∈ I → m = occurs L c f) ∧ ∀ f, 0 < f → 0 < occurs L c f → (f, occurs L c f) ∈ I := by
  have hc := counts_all (freqs L c)
  have ht := total_foldl (freqs L c) []
  have hz := occurs_zero L c
  have hcount : ∀ f, f ≠ 0 → (freqs L c).count f = occurs L c f := fun f hf => by
    rw [occurs_count, freqs, List.count_filter (by simpa using hf)]
  generalize (freqs L c).foldl bump [] = d at hc ht
  have ht' : total d = (freqs L c).length := by simpa [total] using ht
  have hd : ∀ f m, (f, m) ∈ d → m = occurs L c f := fun f m h => by
    have hf : f ∈ freqs L c := (hc.mem f).1 (List.mem_map.2 ⟨_, h, rfl⟩)
    rw [hc.count f m h, hcount f (by simpa [freqs] using (List.mem_filter.1 hf).2)]
  have hd' : ∀ f, 0 < f → 0 < occurs L c f → (f, occurs L c f) ∈ d := fun f h0 h => by
    have hf : f ∈ freqs L c := by
      rw [← hcount f (by omega)] at h; exact List.count_pos_iff.1 h
    obtain ⟨⟨f', m⟩, hy, rfl⟩ := List.mem_map.1 ((hc.mem f).2 hf)
    rw [← hd f' m hy]; exact hy
  have hs : (d.map (·.2)).foldl (· + ·) 0 = total d := rfl
  simp only [itemsOf, hs, ht']
  split
  · next hm =>
    refine ⟨?_, fun f m h => ?_, fun f h0 h => List.mem_append_left _ (hd' f h0 h)⟩
    · rw [total_append, ht', total_cons]; simp only [total, List.map_nil, List.foldl_nil]; omega
    · rcases List.mem_append.1 h with h | h
      · exact hd f m h
      · cases List.mem_singleton.1 h; omega
  · next hm => exact ⟨by omega, hd, hd'⟩

/-! ### Candidates -/

/-- `c` is a candidate at the level `C` (a multiple of `2^-53`) for the lines `L`: an ASCII character of `delimiters` that is found
exactly `f > 0` times on more than half of the lines, on so many that these less the others, `v`, are a share of at least
`C` of all lines. -/
def Cand (ds : Option (List Nat)) (C : Nat) (L : List (List Nat)) (c f v : Nat) : Prop :=
  c < 128 ∧ allowed ds c = true ∧ 0 < f ∧ L.length < 2 * occurs L c f ∧ v = 2 * occurs L c f - L.length ∧
    divGe v L.length C = true

def NoCand (ds : Option (List Nat)) (C : Nat) (L : List (List Nat)) : Prop := ∀ c f v, ¬Cand ds C L c f v

abbrev Modes := List (Nat × (Nat × Int))

/-- `modes` is right for the lines `L`. -/
def ModesOk (L : List (List Nat)) (modes : Modes) : Prop := (keysD modes).Nodup ∧
  ∀ c, modes.lookup c = if c < 128 ∧ freqs L c ≠ [] then modeOf (itemsOf L.length ((freqs L c).foldl bump [])) else none

theorem mode_cand {L : List (List Nat)} {c f : Nat} {v : Int} (hc : freqs L c ≠ []) :
    (modeOf (itemsOf L.length ((freqs L c).foldl bump [])) = some (f, v) ∧ 0 < f ∧ 0 < v) ↔
      0 < f ∧ L.length < 2 * occurs L c f ∧ v = ((2 * occurs L c f - L.length : Nat) : Int) := by
  obtain ⟨h1, h2, h3⟩ := items_spec L c
  generalize itemsOf L.length ((freqs L c).foldl bump []) = I at h1 h2 h3
  constructor
  · rintro ⟨h, hf, hv⟩
    have hI : I ≠ [] := by rintro rfl; cases h
    rcases modeOf_spec hI with ⟨m, _, hn⟩ | ⟨f', m, hs, hm, _⟩
    · rw [hn] at h; cases h
    · rw [hs] at h; cases h
      have := h2 _ _ hm
      refine ⟨hf, ?_, ?_⟩ <;> omega
  · rintro ⟨hf, ho, rfl⟩
    have hmem := h3 f hf (by omega)
    have hI : I ≠ [] := by rintro rfl; cases hmem
    rcases modeOf_spec hI with ⟨m, rfl, _⟩ | ⟨f', m, hs, hm, hmax⟩
    · cases List.mem_singleton.1 hmem; omega
    · have h4 := hmax _ hmem
      have h5 := h2 _ _ hm
      have : f' = f := by
        apply Classical.byContradiction
        intro hne
        have := occurs_two L c f' f hne
        simp only at h4
        omega
      subst this
      rw [hs]
      refine ⟨by simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega, hf, by omega⟩

theorem updateModes_spec (n : Nat) : ∀ (cf : Table) (modes : Modes), (keysD cf).Nodup → (keysD modes).Nodup →
    (keysD (updateModes n modes cf)).Nodup ∧ ∀ c, (updateModes n modes cf).lookup c =
      match cf.lookup c with
      | some w => match modeOf (itemsOf n w) with
        | some v => some v
        | none => modes.lookup c
      | none => modes.lookup c
  | [], modes, _, h => ⟨h, fun _ => rfl⟩
  | (a, w) :: r, modes, hc, h => by
    simp only [keysD, List.map_cons, List.nodup_cons] at hc
    have hra : r.lookup a = none := lookup_none.2 hc.1
    cases hm : modeOf (itemsOf n w) with
    | none =>
      obtain ⟨h1, h2⟩ := updateModes_spec n r modes hc.2 h
      simp only [updateModes, hm]
      refine ⟨h1, fun c => ?_⟩
      rw [h2]
      by_cases hca : c = a
      · subst hca; simp [List.lookup, hra, hm]
      · simp [List.lookup, beq_eq_false_iff_ne.2 hca]
    | some v =>
      obtain ⟨h1, h2⟩ := updateModes_spec n r (setKey modes a v) hc.2 ((keys_setKey a v modes).2 h)
      simp only [updateModes, hm]
      refine ⟨h1, fun c => ?_⟩
      rw [h2, lookup_setKey]
      by_cases hca : c = a
      · subst hca; simp [List.lookup, hra, hm]
      · simp [List.lookup, beq_eq_false_iff_ne.2 hca, hca]

theorem modes_step {L ls : List (List Nat)} {cf : Table} {modes : Modes} (h : TableOk (L ++ ls) cf) (hm : ModesOk L modes) :
    ModesOk (L ++ ls) (updateModes (L ++ ls).length modes cf) := by
  obtain ⟨h1, h2⟩ := updateModes_spec (L ++ ls).length cf modes h.1 hm.1
  refine ⟨h1, fun c => ?_⟩
  rw [h2, h.2]
  by_cases hc : c < 128 ∧ freqs (L ++ ls) c ≠ []
  · simp only [hc, ↓reduceIte, and_self, not_false_eq_true, ne_eq]
    cases hmo : modeOf (itemsOf (L ++ ls).length ((freqs (L ++ ls) c).foldl bump [])) with
    | some v => rfl
    | none =>
      exfalso
      obtain ⟨i1, i2, i3⟩ := items_spec (L ++ ls) c
      obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ hc.2
      have hf0 : f ≠ 0 := by simpa [freqs] using (List.mem_filter.1 hf).2
      have : 0 < occurs (L ++ ls) c f := by
        rw [occurs_count, ← List.count_filter (p := (· ≠ 0)) (by simpa using hf0)]
        exact List.count_pos_iff.2 hf
      have hmem := i3 f (by omega) this
      generalize itemsOf (L ++ ls).length ((freqs (L ++ ls) c).foldl bump []) = I at hmem hmo
      rcases modeOf_spec (I := I) (by rintro rfl; cases hmem) with ⟨m, rfl, _⟩ | ⟨f', m, hs, _⟩
      · cases List.mem_singleton.1 hmem; exact hf0 rfl
      · rw [hs] at hmo; cases hmo
  · simp only [hc, ↓reduceIte, hm.2]
    have : ¬(c < 128 ∧ freqs L c ≠ []) := fun ⟨a, b⟩ => hc ⟨a, by
      have e : freqs (L ++ ls) c = freqs L c ++ freqs ls c := by simp [freqs]
      rw [e]; simp [b]⟩
    simp only [this, ↓reduceIte]

/-- `delims` holds the candidates at this level, and nothing else. -/
def Holds (ds : Option (List Nat)) (C : Nat) (L : List (List Nat)) (d : Modes) : Prop := (keysD d).Nodup ∧
  ∀ c x, (c, x) ∈ d ↔ ∃ f v : Nat, x = (f, (v : Int)) ∧ Cand ds C L c f v

theorem scan_spec (ds : Option (List Nat)) (t C : Nat) : ∀ (l d : Modes), (keysD l).Nodup → (keysD d).Nodup →
    (keysD (scanModes ds t C l d)).Nodup ∧ ∀ c, (scanModes ds t C l d).lookup c =
      match l.lookup c with
      | some v => if (decide (v.1 > 0) && decide (v.2 > 0) && divGe v.2.toNat t C && allowed ds c) = true then some v else d.lookup c
      | none => d.lookup c
  | [], d, _, h => ⟨h, fun _ => rfl⟩
  | (a, w) :: r, d, hl, h => by
    simp only [keysD, List.map_cons, List.nodup_cons] at hl
    have hra : r.lookup a = none := lookup_none.2 hl.1
    cases hk : (decide (w.1 > 0) && decide (w.2 > 0) && divGe w.2.toNat t C && allowed ds a) with
    | false =>
      obtain ⟨h1, h2⟩ := scan_spec ds t C r d hl.2 h
      simp only [scanModes, hk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨h1, fun c => ?_⟩
      rw [h2]
      by_cases hca : c = a
      · subst hca; simp only [List.lookup, hra, beq_self_eq_true, hk, Bool.false_eq_true, ↓reduceIte]
      · simp only [List.lookup, beq_eq_false_iff_ne.2 hca]
    | true =>
      obtain ⟨h1, h2⟩ := scan_spec ds t C r (setKey d a w) hl.2 ((keys_setKey a w d).2 h)
      simp only [scanModes, hk, ↓reduceIte]
      refine ⟨h1, fun c => ?_⟩
      rw [h2]
      by_cases hca : c = a
      · subst hca; simp only [List.lookup, hra, beq_self_eq_true, hk, ↓reduceIte, lookup_setKey]
      · simp only [List.lookup, beq_eq_false_iff_ne.2 hca, lookup_setKey, hca, ↓reduceIte]

theorem scan_holds {ds : Option (List Nat)} {C : Nat} {L : List (List Nat)} {modes : Modes} (h : ModesOk L modes) :
    Holds ds C L (scanModes ds L.length C modes []) := by
  obtain ⟨h1, h2⟩ := scan_spec ds L.length C modes [] h.1 (by simp [keysD])
  refine ⟨h1, fun c x => ?_⟩
  rw [← lookup_mem h1, h2, h.2]
  by_cases hc : c < 128 ∧ freqs L c ≠ []
  · simp only [hc, ↓reduceIte, and_self, not_false_eq_true, ne_eq]
    constructor
    · intro hx
      cases hmo : modeOf (itemsOf L.length ((freqs L c).foldl bump [])) with
      | none => rw [hmo] at hx; cases hx
      | some w =>
        rcases w with ⟨f, v⟩
        rw [hmo] at hx
        simp only [List.lookup] at hx
        split at hx
        · next hk =>
          cases hx
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
          obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := hk
          obtain ⟨m1, m2, m3⟩ := (mode_cand hc.2).1 ⟨hmo, k1, k2⟩
          refine ⟨f, _, by rw [m3], hc.1, k4, m1, m2, rfl, ?_⟩
          rw [m3] at k3; simpa using k3
        · cases hx
    · rintro ⟨f, v, rfl, _, k4, m1, m2, m3, k3⟩
      obtain ⟨e, _, hv⟩ := (mode_cand (v := (v : Int)) hc.2).2 ⟨m1, m2, by rw [m3]⟩
      rw [e]
      simp only [gt_iff_lt, m1, hv, decide_true, Int.toNat_natCast, k3, k4, Bool.and_self, ↓reduceIte]
  · simp only [hc, ↓reduceIte, List.lookup, reduceCtorEq, false_iff]
    rintro ⟨f, v, rfl, k1, _, k2, k3, _⟩
    refine hc ⟨k1, fun hf => ?_⟩
    have h0 := occurs_zero L c
    rw [hf] at h0
    have := occurs_two L c 0 f (by omega)
    simp only [List.length_nil] at h0
    omega

theorem holds_nil {ds : Option (List Nat)} {C : Nat} {L : List (List Nat)} {d : Modes} (h : Holds ds C L d) :
    d = [] ↔ NoCand ds C L := by
  constructor
  · rintro rfl c f v hc
    exact nomatch (h.2 c (f, (v : Int))).2 ⟨f, v, rfl, hc⟩
  · intro hn
    rcases d with _ | ⟨⟨c, x⟩, r⟩
    · rfl
    · obtain ⟨f, v, _, hc⟩ := (h.2 c x).1 (by simp)
      exact absurd hc (hn c f v)

/-- The levels `Cs` are tried in order; the first with a candidate gives `delims`. -/
theorem levels_spec {ds : Option (List Nat)} {L : List (List Nat)} {modes : Modes} (h : ModesOk L modes) : ∀ Cs : List Nat,
    (consistencyLoop ds L.length modes Cs [] = [] ∧ ∀ C ∈ Cs, NoCand ds C L) ∨
    ∃ C a b, Cs = a ++ C :: b ∧ (∀ C' ∈ a, NoCand ds C' L) ∧ Holds ds C L (consistencyLoop ds L.length modes Cs []) ∧
      consistencyLoop ds L.length modes Cs [] ≠ []
  | [] => .inl ⟨rfl, fun _ h => nomatch h⟩
  | C :: Cs => by
    have hs := scan_holds (ds := ds) (C := C) h
    simp only [consistencyLoop, List.isEmpty_nil, ↓reduceIte]
    by_cases hn : scanModes ds L.length C modes [] = []
    · rw [hn] at hs ⊢
      rcases levels_spec h Cs with ⟨h1, h2⟩ | ⟨C', a, b, rfl, h2, h3, h4⟩
      · refine .inl ⟨h1, fun C' hC => ?_⟩
        rcases List.mem_cons.1 hC with rfl | hC
        · exact (holds_nil hs).1 rfl
        · exact h2 C' hC
      · refine .inr ⟨C', C :: a, b, rfl, fun C'' hC => ?_, h3, h4⟩
        rcases List.mem_cons.1 hC with rfl | hC
        · exact (holds_nil hs).1 rfl
        · exact h2 C'' hC
    · have hst : ∀ (Cs : List Nat) (d : Modes), d ≠ [] → consistencyLoop ds L.length modes Cs d = d := by
        intro Cs d hd
        cases Cs with
        | nil => rfl
        | cons _ _ =>
          have : d.isEmpty = false := by simpa using hd
          simp only [consistencyLoop, this, Bool.false_eq_true, ↓reduceIte]
      rw [hst Cs _ hn]
      exact .inr ⟨C, [], Cs, rfl, (fun _ h => nomatch h), hs, hn⟩

/-! ### Chunk after chunk -/

/-- The first `i` chunks are the first with a candidate at any level, and `C` is the first level at which they have one. -/
def FirstAt (ds : Option (List Nat)) (D : List (List Nat)) (chunk i C : Nat) : Prop :=
  1 ≤ i ∧ chunk * (i - 1) < D.length ∧
  (∀ j, 1 ≤ j → j < i → ∀ C' ∈ consistencySteps, NoCand ds C' (D.take (chunk * j))) ∧
  (∃ a b, consistencySteps = a ++ C :: b ∧ ∀ C' ∈ a, NoCand ds C' (D.take (chunk * i))) ∧ ¬NoCand ds C (D.take (chunk * i))

/-- No chunk has a candidate. -/
def Never (ds : Option (List Nat)) (D : List (List Nat)) (chunk : Nat) : Prop :=
  ∀ i, 1 ≤ i → chunk * (i - 1) < D.length → ∀ C ∈ consistencySteps, NoCand ds C (D.take (chunk * i))

theorem loop_stuck (ds : Option (List Nat)) (D : List (List Nat)) (ch : Nat) : ∀ (fuel it n a b : Nat) (cf : Table) (modes d : Modes),
    2 ≤ d.length → gdLoop ds D ch fuel it n a b cf modes d = .inr d
  | 0, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, it, n, a, b, cf, modes, d, hd => by
    rcases d with _ | ⟨x, _ | ⟨y, r⟩⟩
    · cases hd
    · simp at hd
    · by_cases h : a < D.length
      · simp only [gdLoop, h, ↓reduceIte]
        have : ∀ (t : Nat) (m : Modes), consistencyLoop ds t m consistencySteps (x :: y :: r) = x :: y :: r := fun _ _ => rfl
        simp only [this]
        exact loop_stuck ds D ch fuel _ _ _ _ _ _ _ hd
      · simp only [gdLoop, h, ↓reduceIte]

theorem loop_spec (ds : Option (List Nat)) (D : List (List Nat)) (ch : Nat) (hch : D ≠ [] → 0 < ch) :
    ∀ (fuel it : Nat) (cf : Table) (modes : Modes), D.length < ch * it + fuel → TableOk (D.take (ch * it)) cf →
      ModesOk (D.take (ch * it)) modes → (∀ j, 1 ≤ j → j < it + 1 → ∀ C' ∈ consistencySteps, NoCand ds C' (D.take (ch * j))) →
      (gdLoop ds D ch fuel it (D.take (ch * it)).length (ch * it) (ch * it + ch) cf modes [] = .inr [] ∧ Never ds D ch) ∨
      ∃ i C d, FirstAt ds D ch i C ∧ Holds ds C (D.take (ch * i)) d ∧
        gdLoop ds D ch fuel it (D.take (ch * it)).length (ch * it) (ch * it + ch) cf modes [] =
          (match d with | [(k, _)] => .inl (k, skipOf D k) | d => .inr d)
  | 0, it, cf, modes, hf, _, _, hn => by
    refine .inl ⟨rfl, fun i h1 h2 => hn i h1 ?_⟩
    apply Nat.lt_of_not_le
    intro h
    have : ch * it ≤ ch * (i - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  | fuel + 1, it, cf, modes, hf, hc, hm, hn => by
    by_cases h : ch * it < D.length
    · have hD : D ≠ [] := by rintro rfl; exact absurd h (Nat.not_lt_zero _)
      have hch := hch hD
      have e1 : ch * it + ch = ch * (it + 1) := by rw [Nat.mul_succ]
      have e2 : D.take (ch * it) ++ (D.drop (ch * it)).take ch = D.take (ch * (it + 1)) := by rw [← e1, List.take_add]
      have e3 : ch * it + ch - ch * it = ch := by omega
      have hc' := table_lines ((D.drop (ch * it)).take ch) _ _ hc
      have hm' := modes_step hc' hm
      have e4 : (D.take (ch * it)).length + ((D.drop (ch * it)).take ch).length = (D.take (ch * (it + 1))).length := by
        rw [← e2, List.length_append]
      have e5 : min (ch * (it + 1)) D.length = (D.take (ch * (it + 1))).length := by rw [List.length_take]
      rw [e2] at hc' hm'
      simp only [gdLoop, h, ↓reduceIte, e3, e4, e5]
      generalize List.foldl addLine cf _ = cf' at hc' hm'
      generalize updateModes _ modes cf' = modes' at hm'
      rcases levels_spec (ds := ds) hm' consistencySteps with ⟨h1, h2⟩ | ⟨C, a, b, h1, h2, h3, h4⟩
      · rw [h1]
        rw [e1]
        refine loop_spec ds D ch (fun _ => hch) fuel (it + 1) cf' modes' (by rw [← e1]; omega) hc' hm' fun j j1 j2 => ?_
        by_cases hj : j = it + 1
        · subst hj; exact h2
        · exact hn j j1 (by omega)
      · have hfirst : FirstAt ds D ch (it + 1) C := ⟨by omega, by simpa using h, hn, ⟨a, b, h1, h2⟩, fun hno => h4 ((holds_nil h3).2 hno)⟩
        generalize consistencyLoop ds _ modes' consistencySteps [] = d at h3 h4
        refine .inr ⟨it + 1, C, d, hfirst, h3, ?_⟩
        rcases d with _ | ⟨⟨k, x⟩, _ | ⟨y, r⟩⟩
        · exact absurd rfl h4
        · rfl
        · exact loop_stuck ds D ch fuel _ _ _ _ _ _ _ (by simp)
    · refine .inl ⟨by simp only [gdLoop, h, ↓reduceIte], fun i h1 h2 => hn i h1 ?_⟩
      apply Nat.lt_of_not_le
      intro h'
      have : ch * it ≤ ch * (i - 1) := Nat.mul_le_mul_left _ (by omega)
      omega

/-! ### The choice -/

/-- `c` is chosen among the candidates `S`: the first item of `preferred` that is one, whatever its counts; when none is, the
candidate with the largest `((f, v), c)`: the most per line, then the most consistent, then the last character. -/
def Pick (preferred : List (List Nat)) (S : Nat → Nat → Nat → Prop) (c : Nat) : Prop :=
  (∃ a b, preferred = a ++ [c] :: b ∧ (∃ f v, S c f v) ∧ ∀ c', [c'] ∈ a → ¬∃ f v, S c' f v) ∨
  ((∀ c', [c'] ∈ preferred → ¬∃ f v, S c' f v) ∧
    ∃ f v, S c f v ∧ ∀ c' f' v', S c' f' v' → f' < f ∨ f' = f ∧ (v' < v ∨ v' = v ∧ c' ≤ c))

theorem pick_unique {preferred : List (List Nat)} {S : Nat → Nat → Nat → Prop} {c c' : Nat} (h : Pick preferred S c)
    (h' : Pick preferred S c') : c = c' := by
  rcases h with ⟨a, b, h1, h2, h3⟩ | ⟨h1, f, v, h2, h3⟩ <;> rcases h' with ⟨a', b', h1', h2', h3'⟩ | ⟨h1', f', v', h2', h3'⟩
  · rcases List.append_eq_append_iff.1 (h1.symm.trans h1') with ⟨d, e1, e2⟩ | ⟨d, e1, e2⟩
    · rcases d with _ | ⟨x, d⟩
      · exact (List.cons.inj (List.cons.inj e2).1).1
      · have := (List.cons.inj e2).1; subst this
        exact absurd h2 (h3' c (by rw [e1]; simp))
    · rcases d with _ | ⟨x, d⟩
      · exact (List.cons.inj (List.cons.inj e2).1).1.symm
      · have := (List.cons.inj e2).1; subst this
        exact absurd h2' (h3 c' (by rw [e1]; simp))
  · exact absurd h2 (h1' c (by rw [h1]; simp))
  · exact absurd h2' (h1 c' (by rw [h1']; simp))
  · have := h3 _ _ _ h2'
    have := h3' _ _ _ h2
    omega

theorem last_fold : ∀ (r : Modes) (b : Nat × (Nat × Int)),
    let q := r.foldl (fun b y => if decide (y.2.1 > b.2.1) || (decide (y.2.1 == b.2.1) && (decide (y.2.2 > b.2.2) ||
          (decide (y.2.2 == b.2.2) && decide (y.1 > b.1)))) then y else b) b
    q ∈ b :: r ∧ ∀ z ∈ b :: r, z.2.1 < q.2.1 ∨ z.2.1 = q.2.1 ∧ (z.2.2 < q.2.2 ∨ z.2.2 = q.2.2 ∧ z.1 ≤ q.1)
  | [], b => by simp
  | x :: r, b => by
    obtain ⟨h1, h2⟩ := last_fold r (if decide (x.2.1 > b.2.1) || (decide (x.2.1 == b.2.1) && (decide (x.2.2 > b.2.2) ||
          (decide (x.2.2 == b.2.2) && decide (x.1 > b.1)))) then x else b)
    simp only [List.foldl_cons]
    generalize List.foldl _ _ r = q at h1 h2 ⊢
    refine ⟨?_, fun z hz => ?_⟩
    · rcases List.mem_cons.1 h1 with h1 | h1
      · rw [h1]; split <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)
    · have h0 := h2 _ (List.mem_cons_self ..)
      rcases List.mem_cons.1 hz with rfl | hz
      · split at h0
        · next hk =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
          omega
        · exact h0
      · rcases List.mem_cons.1 hz with rfl | hz
        · split at h0
          · exact h0
          · next hk =>
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hk
            omega
        · exact h2 z (List.mem_cons_of_mem _ hz)

/-- `Lib/csv.py:447-463`, the choice from `delims`. -/
def choose (preferred : List (List Nat)) (d : Modes) : Nat :=
  match preferred.findSome? fun p => (d.map (·.1)).find? (p == [·]) with
  | some k => k
  | none => lastItem d

theorem choose_pick {ds : Option (List Nat)} {C : Nat} {L : List (List Nat)} {d : Modes} (preferred : List (List Nat))
    (h : Holds ds C L d) (hd : d ≠ []) : Pick preferred (Cand ds C L) (choose preferred d) := by
  have hmem : ∀ c, c ∈ d.map (·.1) ↔ ∃ f v, Cand ds C L c f v := fun c => by
    constructor
    · intro hc
      obtain ⟨⟨c, x⟩, hy, rfl⟩ := List.mem_map.1 hc
      obtain ⟨f, v, _, hx⟩ := (h.2 c x).1 hy
      exact ⟨f, v, hx⟩
    · rintro ⟨f, v, hx⟩
      exact List.mem_map.2 ⟨_, (h.2 c _).2 ⟨f, v, rfl, hx⟩, rfl⟩
  have hno : ∀ p : List Nat, (d.map (·.1)).find? (p == [·]) = none → ∀ c, p = [c] → ¬∃ f v, Cand ds C L c f v := by
    rintro _ hp c rfl hc
    have := List.find?_eq_none.1 hp c ((hmem c).2 hc)
    simp at this
  unfold choose
  cases hf : preferred.findSome? fun p => (d.map (·.1)).find? (p == [·]) with
  | some k =>
    obtain ⟨a, p, b, h1, h2, h3⟩ := List.findSome?_eq_some_iff.1 hf
    have hk := List.find?_some h2
    have : p = [k] := by simpa using hk
    subst this
    exact .inl ⟨a, b, h1, (hmem k).1 (List.mem_of_find?_eq_some h2), fun c' hc => hno _ (h3 _ hc) c' rfl⟩
  | none =>
    rw [List.findSome?_eq_none_iff] at hf
    refine .inr ⟨fun c' hc => hno _ (hf _ hc) c' rfl, ?_⟩
    rcases d with _ | ⟨x, r⟩
    · exact absurd rfl hd
    obtain ⟨h1, h2⟩ := last_fold r x
    simp only [lastItem]
    generalize List.foldl _ x r = q at h1 h2
    rcases q with ⟨c, y⟩
    obtain ⟨f, v, rfl, hc⟩ := (h.2 c y).1 h1
    refine ⟨f, v, hc, fun c' f' v' hc' => ?_⟩
    have := h2 _ ((h.2 c' _).2 ⟨f', v', rfl, hc'⟩)
    simp only at this
    omega

/-! ### `_guess_delimiter` -/

/-- `f` is `_guess_delimiter`. `D` is the lines that are not empty, looked at in chunks of 10, or of all when they are fewer: the
first `i` chunks for `i = 1, 2, ...`, and for each the levels from 1.0 down to 0.91. The first pair with a candidate decides:
the result is the one that `Pick` says, with whether, on the first line, a space follows it each time. With no candidate at
all it is `('', 0)`. -/
def GuessDelimIs (f : List (List Nat) → List Nat → Option (List Nat) → Option Nat × Skip) : Prop :=
  ∀ (preferred : List (List Nat)) (sample : List Nat) (ds : Option (List Nat)),
    let R := f preferred sample ds
    let D := (splitNL sample).filter (!·.isEmpty)
    let chunk := min 10 D.length
    (Never ds D chunk → R = (none, .zero)) ∧
    ∀ i C c, FirstAt ds D chunk i C → Pick preferred (Cand ds C (D.take (chunk * i))) c →
      R = (some c, .bool (count1 (D.headD []) c == countPair c (D.headD [])))

theorem guessDelim_run (preferred : List (List Nat)) (sample : List Nat) (ds : Option (List Nat)) :
    let D := (splitNL sample).filter (!·.isEmpty)
    let chunk := min 10 D.length
    (guessDelim preferred sample ds = (none, .zero) ∧ Never ds D chunk) ∨
    ∃ i C c, FirstAt ds D chunk i C ∧ Pick preferred (Cand ds C (D.take (chunk * i))) c ∧
      guessDelim preferred sample ds = (some c, .bool (skipOf D c)) := by
  intro D chunk
  have h := loop_spec ds D chunk (fun hD => by have := List.length_pos_iff.2 hD; simp only [chunk]; omega) (D.length + 1) 0 [] []
    (by omega) ⟨by simp [keysD], fun c => by simp [freqs]⟩ ⟨by simp [keysD], fun c => by simp [freqs]⟩ (fun j h1 h2 => by omega)
  simp only [Nat.mul_zero, List.take_zero, List.length_nil, Nat.zero_add] at h
  have hg : guessDelim preferred sample ds = match gdLoop ds D chunk (D.length + 1) 0 0 0 chunk [] [] [] with
    | .inl (k, s) => (some k, .bool s)
    | .inr d => if d.isEmpty then (none, .zero) else
      match (if d.length > 1 then d.map (·.1) |> fun ks => preferred.findSome? fun p => ks.find? (p == [·]) else none) with
      | some k => (some k, .bool (skipOf D k))
      | none => (some (lastItem d), .bool (skipOf D (lastItem d))) := rfl
  rw [hg]
  rcases h with ⟨h1, h2⟩ | ⟨i, C, d, h1, h2, h3⟩
  · rw [h1]; exact .inl ⟨rfl, h2⟩
  · have hd : d ≠ [] := fun e => h1.2.2.2.2 ((holds_nil h2).1 e)
    refine .inr ⟨i, C, choose preferred d, h1, choose_pick preferred h2 hd, ?_⟩
    rw [h3]
    rcases d with _ | ⟨⟨k, x⟩, _ | ⟨y, r⟩⟩
    · exact absurd rfl hd
    · have : choose preferred [(k, x)] = k := by
        unfold choose
        cases hf : preferred.findSome? fun p => ([(k, x)].map (·.1)).find? (p == [·]) with
        | none => rfl
        | some k' =>
          obtain ⟨_, _, _, _, h2, _⟩ := List.findSome?_eq_some_iff.1 hf
          simpa using List.mem_of_find?_eq_some h2
      rw [this]
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, choose,
        show r.length + 1 + 1 > 1 from by omega]
      cases preferred.findSome? _ <;> rfl

theorem never_first {ds : Option (List Nat)} {D : List (List Nat)} {ch i C : Nat} (h : Never ds D ch) (h' : FirstAt ds D ch i C) :
    False := by
  obtain ⟨h1, h2, _, ⟨a, b, e, _⟩, h5⟩ := h'
  exact h5 (h i h1 h2 C (by rw [e]; simp))

theorem first_unique {ds : Option (List Nat)} {D : List (List Nat)} {ch i C i' C' : Nat} (h : FirstAt ds D ch i C)
    (h' : FirstAt ds D ch i' C') : i = i' ∧ C = C' := by
  obtain ⟨h1, h2, h3, ⟨a, b, e, h4⟩, h5⟩ := h
  obtain ⟨h1', h2', h3', ⟨a', b', e', h4'⟩, h5'⟩ := h'
  have hi : i = i' := by
    rcases Nat.lt_trichotomy i i' with hl | hl | hl
    · exact absurd (h3' i h1 hl C (by rw [e]; simp)) h5
    · exact hl
    · exact absurd (h3 i' h1' hl C' (by rw [e']; simp)) h5'
  subst hi
  refine ⟨rfl, ?_⟩
  rcases List.append_eq_append_iff.1 (e.symm.trans e') with ⟨d, e1, e2⟩ | ⟨d, e1, e2⟩
  · rcases d with _ | ⟨x, d⟩
    · exact (List.cons.inj e2).1
    · have := (List.cons.inj e2).1; subst this
      exact absurd (h4' C (by rw [e1]; simp)) h5
  · rcases d with _ | ⟨x, d⟩
    · exact (List.cons.inj e2).1.symm
    · have := (List.cons.inj e2).1; subst this
      exact absurd (h4 C' (by rw [e1]; simp)) h5'

theorem guessDelim_is : GuessDelimIs guessDelim := by
  intro preferred sample ds
  rcases guessDelim_run preferred sample ds with ⟨h1, h2⟩ | ⟨i, C, c, h1, h2, h3⟩
  · exact ⟨fun _ => h1, fun i C c hf _ => (never_first h2 hf).elim⟩
  · refine ⟨fun hn => (never_first hn h1).elim, fun i' C' c' hf hp => ?_⟩
    obtain ⟨rfl, rfl⟩ := first_unique h1 hf
    rw [pick_unique hp h2]
    exact h3

theorem guessDelim_unique {f : List (List Nat) → List Nat → Option (List Nat) → Option Nat × Skip} (h : GuessDelimIs f) :
    f = guessDelim := by
  funext preferred sample ds
  obtain ⟨a, b⟩ := h preferred sample ds
  rcases guessDelim_run preferred sample ds with ⟨h1, h2⟩ | ⟨i, C, c, h1, h2, h3⟩
  · rw [a h2, h1]
  · exact (b i C c h1 h2).trans h3.symm

end PyLean.TextLibs.Csv
