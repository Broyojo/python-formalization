import PyLean.TextLibs.Lc.Pure

/-! `_group`: what the groups are, without the loop. `_percent_re`: which directives a format has, without the search. -/

namespace PyLean.TextLibs.Lc

open PyLean PyLean.CoreLibs.Cli PyLean.TextLibs.Tb

def endsD (s : T) : Prop := s.getLast?.map digit = some true
instance (s : T) : Decidable (endsD s) := inferInstanceAs (Decidable (_ = _))
/-- The groups `x :: r` from the right, for the intervals that `g` gives: each ends with a digit and is as long as its interval, but the leftmost may be shorter if nothing stands before it. After the
last interval, all that is left is one group. Something stands before the groups only if it does not end with a digit and there is an interval for it. -/
def Sizes (max : Int) : Gen → List T → T → Prop
  | g, [], left => left = [] ∨ (∃ x, g.next max = .ok (some x)) ∧ ¬endsD left
  | g, x :: r, left => x ≠ [] ∧ match g.next max with
    | .ok (some (i, g)) => endsD x ∧ (x.length : Int) ≤ i ∧ (r ≠ [] ∨ left ≠ [] → (x.length : Int) = i) ∧ Sizes max g r left
    | _ => r = [] ∧ left = []
/-- `_group`, after the dict: `(s, 0)` without a grouping; IndexError for an empty text; ValueError if the grouping starts with 0; else the text is `left`, the groups and spaces at the end, and the
outcome has the separator between the groups. The number is how much longer it has become, and is minus the length of the separator if there are no groups. -/
def GroupSpec (f : Int → Nat → T → List Int → T → Py (T × Int)) : Prop := ∀ (max : Int) (n : Nat) (sep : T) (g : List Int) (s : T), (g = [] → f max n sep g s = .ok (s, 0)) ∧
  (g ≠ [] → s = [] → f max n sep g s = .error noIndex) ∧
  (s ≠ [] → s.length < n → max ≠ 0 → g.head? = some 0 → f max n sep g s = .error (.valueError "invalid grouping")) ∧
  (g ≠ [] → s ≠ [] → s.length < n → (∀ i ∈ g, 0 ≤ i) → g.head? ≠ some 0 → ∃ (left right : T) (gs : List T), f max n sep g s = .ok (left ++ join sep gs ++ right, sep.length * ((gs.length : Int) - 1)) ∧
    s = left ++ gs.flatten ++ right ∧ (∀ c ∈ right, UnicodeObj.isSpace c = true) ∧ (right ≠ [] ↔ s.getLast? = some 32) ∧
    (right ≠ [] → ∀ c, (left ++ gs.flatten).getLast? = some c → UnicodeObj.isSpace c = false) ∧ Sizes max (.run g none) gs.reverse left)

def Good : Gen → Prop
  | .run l last => (∀ i ∈ l, 0 ≤ i) ∧ (last = none → l.head? ≠ some 0) ∧ ∀ x, last = some x → 0 < x
  | .same i => 0 < i
theorem next_good (max : Int) : ∀ g, Good g → g.next max = .ok none ∨ ∃ i g', g.next max = .ok (some (i, g')) ∧ 0 < i ∧ Good g'
  | .same i, h => .inr ⟨i, .same i, rfl, h, h⟩
  | .run [] _, _ => .inl rfl
  | .run (i :: r) last, ⟨h1, h2, h3⟩ => by
    have e : Gen.next max (.run (i :: r) last) = if i = max then .ok none else if i = 0 then (match (generalizing := false) last with
      | none => .error (.valueError "invalid grouping")
      | some l => .ok (some (l, .same l))) else .ok (some (i, .run r (some i))) := rfl
    rw [e]
    by_cases hm : i = max
    · left; rw [if_pos hm]
    · rw [if_neg hm]; right
      by_cases h0 : i = 0
      · subst h0; rw [if_pos rfl]
        cases last with
        | none => exact absurd rfl (h2 rfl)
        | some l => exact ⟨l, .same l, rfl, h3 l rfl, h3 l rfl⟩
      · rw [if_neg h0]
        have := h1 i (by simp)
        exact ⟨i, _, rfl, by omega, fun j hj => h1 j (by simp [hj]), fun h => (by cases h), fun x hx => (by cases hx; omega)⟩
theorem sizes_ne (max : Int) : ∀ (r : List T) (g : Gen) (left : T), Sizes max g r left → ∀ x ∈ r, x ≠ []
  | [], _, _, _, _, h => by cases h
  | y :: r, g, left, h, x, hx => by
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · split at h2
      · exact sizes_ne max r _ left h2.2.2.2 x hx
      · rw [h2.1] at hx; cases hx
theorem cut_parts (s : T) (i : Int) (h : 0 < i) : initOf s i ++ tailOf s i = s ∧ (s ≠ [] → tailOf s i ≠ []) ∧ (s ≠ [] → (initOf s i).length < s.length) ∧ ((tailOf s i).length : Int) ≤ i ∧
    (initOf s i ≠ [] → ((tailOf s i).length : Int) = i) := by
  unfold initOf tailOf; rw [if_pos h, if_pos h]
  refine ⟨List.take_append_drop _ _, fun hs => ?_, fun hs => ?_, ?_, fun hs => ?_⟩
  · have := List.length_pos_iff.2 hs
    intro h'; have := congrArg List.length h'; simp at this; omega
  · have := List.length_pos_iff.2 hs
    rw [List.length_take]; omega
  · rw [List.length_drop]; omega
  · have := List.length_pos_iff.2 hs
    rw [List.length_take] at this; rw [List.length_drop]; omega
theorem loop_run (max : Int) : ∀ (n : Nat) (g : Gen) (s : T) (acc : List T), Good g → s.length < n → ∃ (left rest : T) (gs : List T), groupLoop max n g s acc = .ok (left, rest, gs ++ acc) ∧
    (let all := if rest ≠ [] then rest :: gs else gs; s = left ++ all.flatten ∧ Sizes max g all.reverse left)
  | 0, _, _, _, _, h => by omega
  | n + 1, g, s, acc, hg, hn => by
    rcases next_good max g hg with e | ⟨i, g', e, hi, hg'⟩
    · refine ⟨[], s, [], by rw [groupLoop, e]; rfl, ?_⟩
      by_cases hs : s = []
      · subst hs; simp [Sizes]
      · dsimp only; rw [if_pos hs]; refine ⟨by simp, ?_⟩
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append, Sizes, e]; exact ⟨hs, by simp⟩
    · by_cases hs : s = [] ∨ (s.getLast?.map digit) ≠ some true
      · refine ⟨s, [], [], by rw [groupLoop, e]; show (if _ then _ else _) = _; rw [if_pos hs]; rfl, by simp, ?_⟩
        simp only [ne_eq, not_true, if_false, List.reverse_nil, Sizes, e]
        rcases hs with hs | hs
        · exact .inl hs
        · exact .inr ⟨⟨_, rfl⟩, hs⟩
      · have hs' := not_or.1 hs
        have hd : endsD s := Classical.not_not.1 hs'.2
        obtain ⟨c1, c2, c3, c4, c5⟩ := cut_parts s i hi
        have c2 := c2 hs'.1
        obtain ⟨left, rest, gs, h1, h2, h3⟩ := loop_run max n g' (initOf s i) (tailOf s i :: acc) hg' (by have := c3 hs'.1; omega)
        refine ⟨left, rest, gs ++ [tailOf s i], ?_, ?_⟩
        · rw [groupLoop, e]; show (if _ then _ else _) = _; rw [if_neg hs, h1]; simp
        · have ea : (if rest ≠ [] then rest :: (gs ++ [tailOf s i]) else gs ++ [tailOf s i]) = (if rest ≠ [] then rest :: gs else gs) ++ [tailOf s i] := by split <;> simp
          dsimp only at h2 h3 ⊢
          rw [ea]
          generalize (if rest ≠ [] then rest :: gs else gs) = all at h2 h3 ⊢
          refine ⟨by rw [List.flatten_append, ← List.append_assoc, ← h2]; simp [c1], ?_⟩
          rw [List.reverse_append]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, Sizes, e]
          refine ⟨c2, ?_, c4, fun h => c5 ?_, h3⟩
          · unfold endsD at hd ⊢; rw [← c1, List.getLast?_append, List.getLast?_eq_some_getLast c2, Option.some_or] at hd; rw [List.getLast?_eq_some_getLast c2]; exact hd
          · rw [h2]
            rcases h with h | h
            · cases hr : all.reverse with
              | nil => exact absurd hr h
              | cons x r =>
                have hx := sizes_ne max _ _ _ h3 x (by rw [hr]; simp)
                have hm : x ∈ all := by rw [← List.mem_reverse, hr]; simp
                intro hf
                have := (List.append_eq_nil_iff.1 hf).2
                exact hx (List.flatten_eq_nil_iff.1 this x hm)
            · intro hf; exact h (List.append_eq_nil_iff.1 hf).1
theorem rstrip_parts (s : T) : ∃ r, s = rstrip s ++ r ∧ (∀ c ∈ r, UnicodeObj.isSpace c = true) ∧ ∀ c, (rstrip s).getLast? = some c → UnicodeObj.isSpace c = false := by
  refine ⟨(s.reverse.takeWhile UnicodeObj.isSpace).reverse, ?_, ?_, ?_⟩
  · unfold rstrip; rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · intro c hc; rw [List.mem_reverse] at hc; exact (List.all_takeWhile (p := UnicodeObj.isSpace) (l := s.reverse) |> List.all_eq_true.1) c hc
  · intro c hc; unfold rstrip at hc; rw [List.getLast?_reverse] at hc
    have := List.head?_dropWhile_not UnicodeObj.isSpace s.reverse
    rw [hc] at this; simpa using this
theorem group_proven : GroupSpec groupStr := by
  intro max n sep g s
  refine ⟨fun h => by unfold groupStr; rw [if_pos h]; rfl, fun h hs => ?_, fun hs hn hm h0 => ?_, fun h hs hn hp h0 => ?_⟩
  · subst hs; unfold groupStr; rw [if_neg h]; rfl
  · cases g with
    | nil => cases h0
    | cons i g =>
      cases h0
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      unfold groupStr; rw [if_neg (by simp)]
      cases hl : s.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hs
      | some c =>
        simp only [last, hl, groupLoop, Gen.next, if_neg (Ne.symm hm), if_true]; rfl
  · obtain ⟨c, hl⟩ : ∃ c, s.getLast? = some c := by cases hl : s.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 hl) hs
      | some c => exact ⟨c, rfl⟩
    obtain ⟨t, right, hst, h1, h2, h3, ht⟩ : ∃ t right : T, s = t ++ right ∧ (∀ c ∈ right, UnicodeObj.isSpace c = true) ∧ (right ≠ [] ↔ s.getLast? = some 32) ∧
        (right ≠ [] → ∀ c, t.getLast? = some c → UnicodeObj.isSpace c = false) ∧ (if c = 32 then rstrip s else s) = t := by
      by_cases hc : c = 32
      · obtain ⟨r, a1, a2, a3⟩ := rstrip_parts s
        refine ⟨rstrip s, r, a1, a2, ⟨fun _ => by rw [hl, hc], fun _ hr => ?_⟩, fun _ => a3, if_pos hc⟩
        rw [hr, List.append_nil] at a1
        have := a3 32 (by rw [← a1, hl, hc]); revert this; decide
      · exact ⟨s, [], by simp, by simp, by simp [hl, hc], by simp, if_neg hc⟩
    obtain ⟨left, rest, gs, e, e1, e2⟩ := loop_run max n (.run g none) t [] ⟨hp, fun _ => h0, fun x hx => by cases hx⟩ (by rw [hst] at hn; simp at hn; omega)
    refine ⟨left, right, _, ?_, ?_, h1, h2, ?_, e2⟩
    · unfold groupStr; rw [if_neg h]
      simp only [last, hl]
      show (do let (left, rest, groups) ← groupLoop max n (.run g none) (if c = 32 then rstrip s else s) []; _) = _
      rw [ht, e]
      have : s.drop t.length = right := by rw [hst]; simp
      show Except.ok _ = _
      dsimp only
      rw [this, List.append_nil]
    · rw [← e1]; exact hst
    · rw [← e1]; exact h3

/-! ### `_percent_re` -/

/-- `s` starts with the directive `p`, and `rest` is behind it. -/
def PercAt (s : T) (p : Perc) (rest : T) : Prop := s = p.text ++ rest ∧ (∀ c ∈ p.mods, isMod c = true) ∧ isConv p.conv = true ∧ (p.key = [] ∨ ∃ k, p.key = 40 :: k ++ [41] ∧ 10 ∉ k)
/-- The one with the shortest key -/
def First (s : T) (p : Perc) (rest : T) : Prop := PercAt s p rest ∧ ∀ p' rest', PercAt s p' rest' → p.key.length ≤ p'.key.length
/-- From left to right: a directive where one starts, else the character -/
inductive Scan : T → List (Nat ⊕ Perc) → Prop
  | nil : Scan [] []
  | lit (c : Nat) (r : T) (l : List (Nat ⊕ Perc)) : (∀ p rest, ¬PercAt (c :: r) p rest) → Scan r l → Scan (c :: r) (.inl c :: l)
  | perc (s : T) (p : Perc) (rest : T) (l : List (Nat ⊕ Perc)) : First s p rest → Scan rest l → Scan s (.inr p :: l)
def ScanSpec (f : T → List (Nat ⊕ Perc)) : Prop := ∀ s l, f s = l ↔ Scan s l

theorem not_both (c : Nat) (h : isConv c = true) : isMod c = false := by
  have : c ∈ cs "eEfFgGdiouxXcrs%" := by simpa [isConv] using h
  have key : ∀ c ∈ cs "eEfFgGdiouxXcrs%", isMod c = false := by decide
  exact key c this
theorem mods_iff : ∀ (r m : T) (c : Nat) (rest : T), matchMods r = some (m, c, rest) ↔ r = m ++ c :: rest ∧ (∀ x ∈ m, isMod x = true) ∧ isConv c = true
  | [], m, c, rest => by simp [matchMods]
  | x :: r, m, c, rest => by
    unfold matchMods
    by_cases hx : isConv x = true
    · rw [if_pos hx]
      constructor
      · intro h; cases h; exact ⟨rfl, by simp, hx⟩
      · rintro ⟨h1, h2, h3⟩
        cases m with
        | nil => cases h1; rfl
        | cons y m => cases h1; have := h2 x (by simp); rw [not_both x hx] at this; cases this
    · rw [if_neg hx]
      by_cases hm : isMod x = true
      · rw [if_pos hm]
        constructor
        · intro h
          cases h' : matchMods r with
          | none => rw [h'] at h; cases h
          | some y =>
            obtain ⟨m', c', r'⟩ := y
            rw [h'] at h; cases h
            obtain ⟨h1, h2, h3⟩ := (mods_iff r m' c rest).1 h'
            exact ⟨by rw [h1]; rfl, by intro y hy; rcases List.mem_cons.1 hy with rfl | hy; · exact hm
                                       · exact h2 y hy, h3⟩
        · rintro ⟨h1, h2, h3⟩
          cases m with
          | nil => cases h1; exact absurd h3 hx
          | cons y m => cases h1; have := (mods_iff _ m c rest).2 ⟨rfl, fun y hy => h2 y (by simp [hy]), h3⟩; rw [List.append_eq, this]; rfl
      · rw [if_neg hm]
        constructor
        · intro h; cases h
        · rintro ⟨h1, h2, h3⟩
          cases m with
          | nil => cases h1; exact absurd h3 hx
          | cons y m => cases h1; exact absurd (h2 x (by simp)) hm
theorem mods_none (r : T) (h : matchMods r = none) (m : T) (c : Nat) (rest : T) (h' : r = m ++ c :: rest ∧ (∀ x ∈ m, isMod x = true) ∧ isConv c = true) : False := by
  rw [(mods_iff r m c rest).2 h'] at h; cases h
def KeyAt (r k m : T) (c : Nat) (rest : T) : Prop := r = k ++ 41 :: (m ++ c :: rest) ∧ 10 ∉ k ∧ (∀ x ∈ m, isMod x = true) ∧ isConv c = true
theorem key_spec : ∀ r : T, (∀ k m c rest, matchKey r = some (k, m, c, rest) → KeyAt r k m c rest ∧ ∀ k' m' c' rest', KeyAt r k' m' c' rest' → k.length ≤ k'.length) ∧
    (matchKey r = none → ∀ k m c rest, ¬KeyAt r k m c rest)
  | [] => ⟨fun k m c rest h => by simp [matchKey] at h, fun _ k m c rest h => by simp [KeyAt] at h⟩
  | x :: r => by
    obtain ⟨i1, i2⟩ := key_spec r
    -- a key that is not empty
    have step : ∀ (k m : T) (c : Nat) (rest : T), k ≠ [] → KeyAt (x :: r) k m c rest → x ≠ 10 ∧ ∃ k', k = x :: k' ∧ KeyAt r k' m c rest := by
      rintro k m c rest hk ⟨h1, h2, h3⟩
      cases k with
      | nil => exact absurd rfl hk
      | cons y k => cases h1; exact ⟨fun h => h2 (by simp [h]), k, rfl, rfl, fun h => h2 (by simp [h]), h3⟩
    have more : (∀ k m c rest, (if x = 10 then none else (matchKey r).map fun y => (x :: y.1, y.2)) = some (k, m, c, rest) → KeyAt (x :: r) k m c rest ∧
          ∀ k' m' c' rest', k' ≠ [] → KeyAt (x :: r) k' m' c' rest' → k.length ≤ k'.length) ∧
        ((if x = 10 then none else (matchKey r).map fun y => (x :: y.1, y.2)) = none → ∀ k m c rest, k ≠ [] → ¬KeyAt (x :: r) k m c rest) := by
      by_cases hx : x = 10
      · rw [if_pos hx]; exact ⟨fun k m c rest h => (by cases h), fun _ k m c rest hk h => (step k m c rest hk h).1 hx⟩
      · rw [if_neg hx]
        refine ⟨fun k m c rest h => ?_, fun h k m c rest hk h' => ?_⟩
        · cases h' : matchKey r with
          | none => rw [h'] at h; cases h
          | some y =>
            obtain ⟨k0, m0, c0, r0⟩ := y
            rw [h'] at h; cases h
            obtain ⟨⟨j1, j2, j3⟩, j4⟩ := i1 k0 m c rest h'
            refine ⟨⟨by rw [j1]; rfl, by simp only [List.mem_cons, not_or]; exact ⟨fun h => hx h.symm, j2⟩, j3⟩, fun k' m' c' rest' hk' h'' => ?_⟩
            obtain ⟨_, k1, rfl, h3⟩ := step _ _ _ _ hk' h''
            have := j4 _ _ _ _ h3; simp; omega
        · obtain ⟨_, k1, rfl, h3⟩ := step _ _ _ _ hk h'
          cases h4 : matchKey r with
          | none => exact i2 h4 _ _ _ _ h3
          | some y => rw [h4] at h; cases h
    have empty : ∀ (m : T) (c : Nat) (rest : T), KeyAt (x :: r) [] m c rest → x = 41 ∧ matchMods r = some (m, c, rest) := by
      rintro m c rest ⟨h1, h2, h3⟩; cases h1; exact ⟨rfl, (mods_iff _ _ _ _).2 ⟨rfl, h3⟩⟩
    unfold matchKey
    dsimp only
    by_cases h41 : x = 41
    · rw [if_pos h41]
      cases hm : matchMods r with
      | some y =>
        obtain ⟨m0, c0, r0⟩ := y
        refine ⟨fun k m c rest h => ?_, fun h => by cases h⟩
        cases h
        obtain ⟨j1, j2⟩ := (mods_iff _ _ _ _).1 hm
        exact ⟨⟨by rw [h41, j1]; rfl, by simp, j2⟩, fun k' _ _ _ _ => Nat.zero_le _⟩
      | none =>
        refine ⟨fun k m c rest h => ⟨(more.1 _ _ _ _ h).1, fun k' m' c' rest' h' => ?_⟩, fun h k m c rest h' => ?_⟩
        · by_cases hk : k' = []
          · subst hk; have := (empty _ _ _ h').2; rw [hm] at this; cases this
          · exact (more.1 _ _ _ _ h).2 _ _ _ _ hk h'
        · by_cases hk : k = []
          · subst hk; have := (empty _ _ _ h').2; rw [hm] at this; cases this
          · exact more.2 h _ _ _ _ hk h'
    · rw [if_neg h41]
      refine ⟨fun k m c rest h => ⟨(more.1 _ _ _ _ h).1, fun k' m' c' rest' h' => ?_⟩, fun h k m c rest h' => ?_⟩
      · by_cases hk : k' = []
        · subst hk; exact absurd (empty _ _ _ h').1 h41
        · exact (more.1 _ _ _ _ h).2 _ _ _ _ hk h'
      · by_cases hk : k = []
        · subst hk; exact absurd (empty _ _ _ h').1 h41
        · exact more.2 h _ _ _ _ hk h'
theorem perc_cases (r : T) (p : Perc) (rest : T) : PercAt (37 :: r) p rest ↔ (p.key = [] ∧ r = p.mods ++ p.conv :: rest ∧ (∀ c ∈ p.mods, isMod c = true) ∧ isConv p.conv = true) ∨
    ∃ r' k, r = 40 :: r' ∧ p.key = 40 :: k ++ [41] ∧ KeyAt r' k p.mods p.conv rest := by
  obtain ⟨key, m, c⟩ := p
  unfold PercAt Perc.text KeyAt; dsimp only
  constructor
  · rintro ⟨h1, h2, h3, rfl | ⟨k, rfl, hk⟩⟩
    · left; simp at h1; exact ⟨rfl, h1, h2, h3⟩
    · right; simp at h1; exact ⟨_, k, h1, rfl, rfl, hk, h2, h3⟩
  · rintro (⟨rfl, rfl, h2, h3⟩ | ⟨r', k, rfl, rfl, rfl, hk, h2, h3⟩)
    · exact ⟨by simp, h2, h3, .inl rfl⟩
    · exact ⟨by simp, h2, h3, .inr ⟨k, rfl, hk⟩⟩
theorem mods40 (r' m : T) (c : Nat) (rest : T) (h : 40 :: r' = m ++ c :: rest) (h2 : ∀ x ∈ m, isMod x = true) (h3 : isConv c = true) : False := by
  cases m with
  | nil => cases h; revert h3; decide
  | cons y m => cases h; have := h2 40 (by simp); revert this; decide
theorem matchPerc_spec (r : T) : (∀ p rest, matchPerc r = some (p, rest) → First (37 :: r) p rest) ∧ (matchPerc r = none → ∀ p rest, ¬PercAt (37 :: r) p rest) := by
  by_cases h40 : ∃ r', r = 40 :: r'
  · obtain ⟨r', rfl⟩ := h40
    obtain ⟨k1, k2⟩ := key_spec r'
    have e40 : matchPerc (40 :: r') = (matchKey r').map fun (k, m, c, rest) => (⟨40 :: k ++ [41], m, c⟩, rest) := rfl
    refine ⟨fun p rest h => ?_, fun h p rest h' => ?_⟩
    · rw [e40] at h
      cases hk : matchKey r' with
      | none => rw [hk] at h; cases h
      | some y =>
        obtain ⟨k, m, c, r0⟩ := y
        rw [hk] at h; cases h
        obtain ⟨j1, j2⟩ := k1 _ _ _ _ hk
        refine ⟨(perc_cases _ _ _).2 (.inr ⟨r', k, rfl, rfl, j1⟩), fun p' rest' h' => ?_⟩
        rcases (perc_cases _ _ _).1 h' with ⟨_, a, b, c⟩ | ⟨r2, k', e, e2, e3⟩
        · exact (mods40 _ _ _ _ a b c).elim
        · cases e; rw [e2]; have := j2 _ _ _ _ e3; simp; omega
    · rw [e40] at h
      rcases (perc_cases _ _ _).1 h' with ⟨_, a, b, c⟩ | ⟨r2, k', e, e2, e3⟩
      · exact (mods40 _ _ _ _ a b c).elim
      · cases e
        cases hk : matchKey r' with
        | none => exact k2 hk _ _ _ _ e3
        | some y => rw [hk] at h; cases h
  · have e : matchPerc r = (matchMods r).map fun (m, c, rest) => (⟨[], m, c⟩, rest) := by
      cases r with
      | nil => rfl
      | cons x r => unfold matchPerc; split
                    · rename_i h; exact absurd ⟨_, h⟩ h40
                    · rfl
    rw [e]
    refine ⟨fun p rest h => ?_, fun h p rest h' => ?_⟩
    · cases hk : matchMods r with
      | none => rw [hk] at h; cases h
      | some y =>
        obtain ⟨m, c, r0⟩ := y
        rw [hk] at h; cases h
        obtain ⟨a, b, c⟩ := (mods_iff _ _ _ _).1 hk
        exact ⟨(perc_cases _ _ _).2 (.inl ⟨rfl, a, b, c⟩), fun _ _ _ => Nat.zero_le _⟩
    · rcases (perc_cases _ _ _).1 h' with ⟨_, a⟩ | ⟨r2, _, e, _⟩
      · rw [(mods_iff _ _ _ _).2 a] at h; cases h
      · exact h40 ⟨_, e⟩
theorem percAt_len {s : T} {p : Perc} {rest : T} (h : PercAt s p rest) : rest.length < s.length := by rw [h.1]; simp [Perc.text]; omega
theorem percAt_37 {c : Nat} {r : T} {p : Perc} {rest : T} (h : PercAt (c :: r) p rest) : c = 37 := by have := h.1; simp [Perc.text] at this; exact this.1
theorem first_unique {s : T} {p p' : Perc} {rest rest' : T} (h : First s p rest) (h' : First s p' rest') : p = p' ∧ rest = rest' := by
  have hk : p.key.length = p'.key.length := Nat.le_antisymm (h.2 _ _ h'.1) (h'.2 _ _ h.1)
  have e : p.text ++ rest = p'.text ++ rest' := by rw [← h.1.1, ← h'.1.1]
  simp only [Perc.text, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := List.append_inj e hk
  have a := (mods_iff (p.mods ++ p.conv :: ([] ++ rest)) p.mods p.conv ([] ++ rest)).2 ⟨rfl, h.1.2.1, h.1.2.2.1⟩
  rw [e2] at a
  have b := (mods_iff (p'.mods ++ p'.conv :: ([] ++ rest')) p'.mods p'.conv ([] ++ rest')).2 ⟨rfl, h'.1.2.1, h'.1.2.2.1⟩
  have := a.symm.trans b
  obtain ⟨k, m, c⟩ := p; obtain ⟨k', m', c'⟩ := p'
  simp only at e1; subst e1
  simp at this; obtain ⟨rfl, rfl, rfl⟩ := this; exact ⟨rfl, rfl⟩
theorem scan_ok : ∀ (n : Nat) (s : T), s.length < n → Scan s (scan n s)
  | 0, _, h => by omega
  | _ + 1, [], _ => .nil
  | n + 1, c :: r, h => by
    unfold scan
    have hr : r.length < n := by simp at h; omega
    by_cases hc : c = 37
    · subst hc; rw [if_pos rfl]
      obtain ⟨h1, h2⟩ := matchPerc_spec r
      cases hm : matchPerc r with
      | none => exact .lit _ _ _ (h2 hm) (scan_ok n r hr)
      | some x =>
        obtain ⟨p, rest⟩ := x
        have := h1 p rest hm
        exact .perc _ _ rest _ this (scan_ok n rest (by have := percAt_len this.1; simp at this; omega))
    · rw [if_neg hc]; exact .lit _ _ _ (fun p rest h => hc (percAt_37 h)) (scan_ok n r hr)
theorem scan_unique {s : T} {l : List (Nat ⊕ Perc)} (h : Scan s l) : ∀ {l'}, Scan s l' → l = l' := by
  induction h with
  | nil => intro l' h'; cases h' with
    | nil => rfl
    | perc _ p rest l h _ => have := percAt_len h.1; simp at this
  | lit c r l h _ ih => intro l' h'; cases h' with
    | lit _ _ l' _ h2 => rw [ih h2]
    | perc _ p rest l' h2 _ => exact absurd h2.1 (h p rest)
  | perc s p rest l h _ ih => intro l' h'; cases h' with
    | nil => have := percAt_len h.1; simp at this
    | lit c r l' h2 _ => exact absurd h.1 (h2 p rest)
    | perc _ p' rest' l' h2 h3 => obtain ⟨rfl, rfl⟩ := first_unique h h2; rw [ih h3]
theorem scan_proven : ScanSpec pieces := fun s l => ⟨fun h => h ▸ scan_ok _ s (by omega), fun h => scan_unique (scan_ok _ s (by omega)) h⟩
end PyLean.TextLibs.Lc
