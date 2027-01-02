import PyLean.CoreLibs.Ucd.Laws

/-! The simple properties of the model obey the laws. -/

namespace PyLean.CoreLibs.Ucd
variable (T : Tables)

theorem ucs4_nat (c : Nat) (h : c < 0x110000) : ucs4 (c : Int) = c := by unfold ucs4; omega
theorem shift7 (c : Nat) : c >>> 7 = c / 128 := by rw [Nat.shiftRight_eq_div_pow]
theorem low7 (c : Nat) : c &&& 127 = c % 128 := Nat.and_two_pow_sub_one_eq_mod c 7
theorem up7 (c : Nat) : c <<< 7 = c * 128 := by rw [Nat.shiftLeft_eq]
theorem record_eq (c : Nat) : getrecord T c = recordOf T c := by
  unfold getrecord recordOf place
  by_cases h : c < 0x110000
  · have : ¬ c ≥ 0x110000 := by omega
    simp only [h, this, if_true, if_false, shift7, low7, up7]
  · have : c ≥ 0x110000 := by omega
    simp only [h, this, if_true, if_false]
theorem hex4_ne (n : Nat) : hex4 n ≠ "" := by
  intro h
  have := congrArg String.length h
  unfold hex4 at this
  simp at this
theorem loop_go (n i : Nat) (s : String) (h : s ≠ "") : decompLoop T n i s = " ".intercalate (s :: (List.range n).map fun k => hex4 (T.decompData (i + 1 + k))) := by
  induction n generalizing i s with
  | zero => simp [decompLoop]
  | succ n ih =>
    have l : s.length ≠ 0 := by intro z; exact h (String.length_eq_zero_iff.1 z)
    have ne : s ++ " " ++ hex4 (T.decompData (i + 1)) ≠ "" := by
      intro z; have := congrArg String.length z; simp at this
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show decompLoop T n (i + 1) ((if s.length ≠ 0 then s ++ " " else s) ++ hex4 (T.decompData (i + 1))) = _
    rw [if_pos l, ih _ _ ne, String.intercalate_cons_append, String.intercalate_cons_cons]
    congr 3
    apply List.map_congr_left
    intro k _
    show hex4 (T.decompData (i + 1 + 1 + k)) = hex4 (T.decompData (i + 1 + (k + 1)))
    congr 2; omega
theorem loop_eq (i : Nat) : decompLoop T (T.decompData i / 256) i (T.decompPrefix (T.decompData i % 256)) = mapping T i := by
  unfold mapping
  dsimp only
  generalize T.decompData i / 256 = n
  by_cases h : T.decompPrefix (T.decompData i % 256) = ""
  · rw [if_pos h, h]
    cases n with
    | zero => simp [decompLoop]
    | succ n =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      show decompLoop T n (i + 1) ("" ++ hex4 (T.decompData (i + 1))) = _
      rw [String.empty_append, loop_go T _ _ _ (hex4_ne _)]
      congr 2
      apply List.map_congr_left
      intro k _
      show hex4 (T.decompData (i + 1 + 1 + k)) = hex4 (T.decompData (i + 1 + (k + 1)))
      congr 2; omega
  · rw [if_neg h, loop_go T _ _ _ h]
theorem getD_at {α : Type} (l : List α) (i : Nat) (d : α) (h : i < l.length) : l.getD i d = l[i] := by simp [List.getD_eq_getElem?_getD, h]
theorem assigned (self : Self) (c : Nat) (hc : c < 0x110000) : (∀ get, self = some get → (get c).category ≠ 0) → Ucd.unassigned self (ucs4 (c : Int)) = false := by
  intro u
  cases self with
  | none => rfl
  | some get => simpa [Ucd.unassigned, ucs4_nat c hc] using u get rfl
theorem loop_in (c fuel : Nat) (lo hi : Int) (n : Nat) (h0 : 0 ≤ lo) (h : blockLoop T c fuel lo hi = some n) (hh : hi < T.blocks.length) : ∃ b ∈ T.blocks, b.first ≤ c ∧ c ≤ b.last := by
  induction fuel generalizing lo hi with
  | zero => simp [blockLoop] at h
  | succ fuel ih =>
    unfold blockLoop at h
    split at h
    · have m : (lo + hi).toNat / 2 < T.blocks.length := by omega
      dsimp only at h
      rw [getD_at _ _ _ m] at h
      split at h
      · exact ih _ _ h0 h (by omega)
      · split at h
        · exact ih _ _ (by omega) h hh
        · exact ⟨_, List.getElem_mem m, by omega, by omega⟩
    · simp at h
theorem loop_finds (s : Sorted T.blocks) (c k : Nat) (hk : k < T.blocks.length) (a : T.blocks[k].first ≤ c) (b : c ≤ T.blocks[k].last) (fuel : Nat) (lo hi : Int) (h0 : 0 ≤ lo) (h1 : lo ≤ k) (h2 : (k : Int) ≤ hi) (hh : hi < T.blocks.length) (f : hi - lo < fuel) : blockLoop T c fuel lo hi = some T.blocks[k].name := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ fuel ih =>
    unfold blockLoop
    rw [if_pos (by omega)]
    have m : (lo + hi).toNat / 2 < T.blocks.length := by omega
    have m1 : lo ≤ ((lo + hi).toNat / 2 : Nat) := by omega
    have m2 : ((lo + hi).toNat / 2 : Nat) ≤ hi := by omega
    dsimp only
    generalize (lo + hi).toNat / 2 = mid at m m1 m2
    rw [getD_at _ _ _ m]
    have w := s.1 _ (List.getElem_mem m)
    rcases Nat.lt_trichotomy mid k with x | x | x
    · have := s.2 mid k m hk x
      rw [if_neg (by omega), if_pos (by omega)]
      exact ih _ _ (by omega) (by omega) h2 hh (by omega)
    · subst x; rw [if_neg (by omega), if_neg (by omega)]
    · have := s.2 k mid hk m x
      rw [if_pos (by omega)]
      exact ih _ _ h0 h1 (by omega) (by omega) (by omega)

theorem law : Law fns := by
  constructor
  case getrecord => intro T c; exact record_eq T c
  case decimalNow =>
    intro T c d h
    simp only [fns, decimal, ucs4_nat c h, orDefault]
    by_cases a : 0 ≤ T.toDecimal c
    · rw [if_neg (by omega), if_pos a]
    · rw [if_pos (by omega), if_neg a]
  case decimalOld =>
    intro T get c d h
    simp only [fns, decimal, ucs4_nat c h, orDefault]
    by_cases a : (get c).category = 0
    · simp [a]
    · by_cases b : (get c).decimal = 255
      · simp [a, b]
      · have : ¬ ((get c).decimal : Int) < 0 := by omega
        simp [a, b, this]
  case digit =>
    intro T self c d h
    simp only [fns, digit, ucs4_nat c h, orDefault]
    by_cases a : 0 ≤ T.toDigit c
    · rw [if_neg (by omega), if_pos a]
    · rw [if_pos (by omega), if_neg a]
  case numericNow => intro T c d h; simp only [fns, numeric, ucs4_nat c h, orDefault, MINUS1]
  case numericOld =>
    intro T get c d h
    simp only [fns, numeric, ucs4_nat c h, orDefault, MINUS1]
    by_cases a : (get c).category = 0
    · simp [a]
    · by_cases b : (get c).numeric = 0 ∨ (get c).numeric = 2 ^ 63
      · have n : nonzero (get c).numeric = false := by rcases b with b | b <;> rw [b] <;> rfl
        have n' : (get c).numeric ≠ 0xBFF0000000000000 := by omega
        simp [a, b, n, n']
      · have n : nonzero (get c).numeric = true := by
          unfold nonzero; simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨fun z => b (.inl z), fun z => b (.inr (by rw [z]))⟩
        simp only [a, b, n, if_false, if_true, false_or]
  case category =>
    intro T self c h
    simp only [fns, category, ucs4_nat c h, record_eq, older]
    cases self with
    | none => rfl
    | some get => by_cases a : (get c).category = 0 <;> by_cases b : (get c).category = 255 <;> simp_all
  case bidirectional =>
    intro T self c h
    simp only [fns, bidirectional, ucs4_nat c h, record_eq, older]
    cases self with
    | none => rfl
    | some get => by_cases a : (get c).category = 0 <;> by_cases b : (get c).bidir = 255 <;> simp_all
  case combining =>
    intro T self c h
    simp only [fns, combining, ucs4_nat c h, record_eq, older]
    cases self with
    | none => rfl
    | some get => simp
  case mirrored =>
    intro T self c h
    simp only [fns, mirrored, ucs4_nat c h, record_eq, older]
    cases self with
    | none => rfl
    | some get => by_cases a : (get c).category = 0 <;> by_cases b : (get c).mirrored = 255 <;> simp_all
  case width =>
    intro T self c h
    simp only [fns, width, ucs4_nat c h, record_eq, older]
    cases self with
    | none => rfl
    | some get => by_cases a : (get c).category = 0 <;> by_cases b : (get c).width = 255 <;> simp_all
  case unassigned => intro T get c h a; simp [fns, Ucd.decomposition, Ucd.unassigned, ucs4_nat c h, a]
  case hangul =>
    intro T self l v t hl hv ht u
    have e : ((((0xAC00 + (l * 21 + v) * 28 + t : Nat) : Int) + 2 ^ 31) % 2 ^ 32 - 2 ^ 31) = ((0xAC00 + (l * 21 + v) * 28 + t : Nat) : Int) := by omega
    simp only [fns, Ucd.decomposition]
    rw [assigned self _ (by omega) u, e, if_neg (by simp), if_pos (by omega)]
    have n : ((0xAC00 + (l * 21 + v) * 28 + t : Nat) : Int).toNat - 0xAC00 = (l * 21 + v) * 28 + t := by omega
    have a1 : ((l * 21 + v) * 28 + t) / (21 * 28) = l := by omega
    have a2 : ((l * 21 + v) * 28 + t) % (21 * 28) / 28 = v := by omega
    have a3 : ((l * 21 + v) * 28 + t) % 28 = t := by omega
    rw [n, a1, a2, a3]
    by_cases z : t = 0
    · simp [z]
    · rw [if_pos (by omega), if_neg z]
  case decomposition =>
    intro T self c h nh u
    have e : (((c : Int) + 2 ^ 31) % 2 ^ 32 - 2 ^ 31) = (c : Int) := by omega
    simp only [fns, Ucd.decomposition]
    rw [assigned self c h u, e, if_neg (by simp), if_neg (by omega), if_neg (by omega)]
    have m (i : Nat) : T.decompData i &&& 255 = T.decompData i % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
    have s (i : Nat) : T.decompData i >>> 8 = T.decompData i / 256 := by rw [Nat.shiftRight_eq_div_pow]
    simp only [Int.toNat_natCast, shift7, low7, up7, m, s, loop_eq, place, h, if_true]
  case decompRecord =>
    intro T self c
    have m (i : Nat) : T.decompData i &&& 255 = T.decompData i % 256 := Nat.and_two_pow_sub_one_eq_mod _ 8
    have s (i : Nat) : T.decompData i >>> 8 = T.decompData i / 256 := by rw [Nat.shiftRight_eq_div_pow]
    simp only [fns, Ucd.decompRecord, Ucd.unassigned, older, m, s, shift7, low7, up7, place]
    by_cases h : c < 0x110000
    · have : ¬ c ≥ 0x110000 := by omega
      cases self with
      | none => simp [h, this]
      | some get => by_cases a : (get c).category = 0 <;> simp [h, this, a]
    · have : c ≥ 0x110000 := by omega
      simp [h, this]
  case isxidstart => intro T c h; simp only [fns, isxidstart, ucs4_nat c h]; by_cases a : T.xidStart c = 0 <;> simp [a]
  case isxidcontinue => intro T c h; simp only [fns, isxidcontinue, ucs4_nat c h]; by_cases a : T.xidContinue c = 0 <;> simp [a]
  case inBlock =>
    intro T c h s b hb b1 b2
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    simp only [fns, block, ucs4_nat c h]
    rw [loop_finds T s c k hk b1 b2 _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  case noBlock =>
    intro T c h s n
    simp only [fns, block, ucs4_nat c h]
    cases e : blockLoop T c (T.blocks.length + 1) 0 ((T.blocks.length : Int) - 1) with
    | none => rfl
    | some x =>
      obtain ⟨b, hb, z⟩ := loop_in T c _ _ _ x (by omega) e (by omega)
      exact absurd z (n b hb)
  case graphemeBreak => intro T c h; simp only [fns, graphemeBreak, ucs4_nat c h, record_eq]
  case conjunctBreak => intro T c h; simp only [fns, conjunctBreak, ucs4_nat c h, record_eq]
  case pictographic => intro T c h; simp only [fns, pictographic, ucs4_nat c h, record_eq]; by_cases a : (recordOf T c).pict = 0 <;> simp [a]

end PyLean.CoreLibs.Ucd
