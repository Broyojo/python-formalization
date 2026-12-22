import PyLean.UnicodeObj.CodecCharmap

/-!
`PyUnicode_BuildEncodingMap` (Objects/unicodeobject.c:8555-8668), `encoding_map_lookup`
(:8671-8699) and `EncodingMap_size_impl` (:8533-8538), as `codecs.charmap_build(table)` and
`EncodingMap.size()` show them.

The mirror is `buildEncodingMap`, `encodingMapLookup` and `encodingMapSize` in CodecCharmap.lean.
Here every result is pinned against the table itself, for every table:

* an object that is not a `str` (`!PyUnicode_Check`, so a `str` subclass passes) and the empty
  string are refused with `PyErr_BadArgument`, `TypeError('bad argument type for built-in
  operation')` (:8570-8573, Python/errors.c:804-810); `codecs.charmap_build` takes only a `str`
  (its clinic converter refuses anything else first), so a non-`str` reaches this check only
  through the C API;
* the trie is built exactly when the first character is NUL, no later one is NUL or past the BMP,
  and fewer than 255 distinct `c >> 7` rows (and `c >> 11` blocks) are used (:8583-8604);
* the trie's lookup gives every character its last position in the first 256, U+FFFE and
  characters not in the table nothing (:8652-8666, :8671-8699);
* `EncodingMap.size()` is `sizeof(struct encoding_map) - 1 = 63` plus 16 bytes a block and 128 a
  row: the distinct blocks and rows of the mapped characters, which is what was allocated
  (:8635-8636), since the second count of rows (:8651-8666) equals the first;
* the dict fallback gives every character, U+FFFE included, its last position, with keys in order
  of first appearance (:8606-8631).

Wrong functions these reject (each checked on 3.15.2): a lookup without the `c == 0` test (NUL
would be unmapped), a dict fallback that skips U+FFFE as the trie does, a fallback taken only for
characters past the BMP (a NUL at position 2 would give a trie), a size counting U+FFFE's row,
first positions instead of last ones for repeated characters; for the argument check, a
`PyUnicode_CheckExact` test (a `str` subclass builds a map), the clinic's
`argument must be str, not int` message for a non-`str` (the C check says `bad argument type for
built-in operation`), and a fallback only above 255 rows (`count3 > 0xFF`; 255 rows give a dict).
-/

namespace PyLean.UnicodeObj.CmBuild

open PyLean

/-- The argument of `PyUnicode_BuildEncodingMap`: a `str` (or an instance of a subclass, which
`PyUnicode_Check` accepts) with its characters, or any other object. -/
inductive BuildArg where
  | str (s : Str)
  | other

/-- `PyUnicode_BuildEncodingMap` with its refusal, unicodeobject.c:8570-8573:
`if (!PyUnicode_Check(string) || !PyUnicode_GET_LENGTH(string)) PyErr_BadArgument()`. -/
def buildEncodingMapC : BuildArg → Py EMap
  | .other => .error (.typeError "bad argument type for built-in operation")
  | .str string =>
    if string = [] then .error (.typeError "bad argument type for built-in operation")
    else .ok (buildEncodingMap string)

/-- The distinct `f c`, in order of first appearance after `S`, of the characters `c` that `skip`
does not drop. -/
def firstSeen (skip : Nat → Bool) (f : Nat → Nat) (S : List Nat) : List Nat → List Nat
  | [] => S
  | c :: t => firstSeen skip f (if skip c = true ∨ f c ∈ S then S else S ++ [f c]) t

/-- U+FFFE is unmapped. -/
def skipF (c : Nat) : Bool := c == 0xFFFE
/-- The block, `c >> 11`. -/
def d11 (c : Nat) : Nat := c / 2048
/-- The row, `c >> 7`. -/
def d7 (c : Nat) : Nat := c / 128

/-- The last position of `c` in a list whose first element is at position `i`. -/
def lastIn (i : Nat) : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: xs, c =>
    match lastIn (i + 1) xs c with
    | some j => some j
    | none => if x = c then some i else none

/-- An array that numbers the elements of `S`, `0xFF` elsewhere. -/
def idxMap (S : List Nat) : Nat → Nat := fun k => if k ∈ S then S.idxOf k else 0xFF

/-! ## Lists -/

theorem idx_append_mem {k : Nat} : ∀ {S : List Nat} (L : List Nat), k ∈ S → (S ++ L).idxOf k = S.idxOf k
  | [], _, h => absurd h List.not_mem_nil
  | x :: xs, L, h => by
    simp only [List.cons_append, List.idxOf_cons]
    by_cases e : x = k
    · simp [e]
    · have : k ∈ xs := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h
      simp [e, idx_append_mem L this]

theorem idx_append_new {k : Nat} : ∀ {S : List Nat}, k ∉ S → (S ++ [k]).idxOf k = S.length
  | [], _ => by simp [List.idxOf_cons]
  | x :: xs, h => by
    have e : x ≠ k := fun e => h (e ▸ List.mem_cons_self)
    have h' : k ∉ xs := fun h' => h (List.mem_cons_of_mem _ h')
    simp [List.idxOf_cons, e, idx_append_new h']

theorem mem_of_ne {x a : Nat} {xs : List Nat} (h : a ∈ x :: xs) (e : x ≠ a) : a ∈ xs := by
  rcases List.mem_cons.1 h with h | h
  · exact absurd h.symm e
  · exact h

theorem idx_inj : ∀ {S : List Nat} {a b : Nat}, a ∈ S → b ∈ S → S.idxOf a = S.idxOf b → a = b
  | [], _, _, h, _, _ => absurd h List.not_mem_nil
  | x :: xs, a, b, ha, hb, h => by
    simp only [List.idxOf_cons, beq_iff_eq] at h
    by_cases ea : x = a
    · by_cases eb : x = b
      · exact ea.symm.trans eb
      · rw [if_pos ea, if_neg eb] at h; omega
    · by_cases eb : x = b
      · rw [if_neg ea, if_pos eb] at h; omega
      · rw [if_neg ea, if_neg eb] at h
        exact idx_inj (mem_of_ne ha ea) (mem_of_ne hb eb) (by omega)

theorem idx_lt {k : Nat} {S : List Nat} (h : k ∈ S) : S.idxOf k < S.length :=
  List.idxOf_lt_length_of_mem h

theorem idxMap_ff {S : List Nat} (hS : S.length < 255) (k : Nat) : idxMap S k = 0xFF ↔ k ∉ S := by
  unfold idxMap
  by_cases h : k ∈ S
  · have := idx_lt h
    simp only [h, if_true, not_true_eq_false, iff_false]
    omega
  · simp [h]

theorem fnSet_idxMap {S : List Nat} {k : Nat} (h : k ∉ S) :
    fnSet (idxMap S) k S.length = idxMap (S ++ [k]) := by
  funext j
  simp only [fnSet, idxMap]
  by_cases e : j = k
  · subst e; simp [idx_append_new h]
  · by_cases hj : j ∈ S
    · simp [e, hj, idx_append_mem _ hj]
    · simp [e, hj]

theorem firstSeen_append (skip : Nat → Bool) (f : Nat → Nat) :
    ∀ (S P Q : List Nat), firstSeen skip f S (P ++ Q) = firstSeen skip f (firstSeen skip f S P) Q
  | _, [], _ => rfl
  | S, c :: P, Q => by
    simp only [List.cons_append, firstSeen]
    exact firstSeen_append skip f _ P Q

theorem firstSeen_snoc (skip : Nat → Bool) (f : Nat → Nat) (S P : List Nat) (c : Nat) :
    firstSeen skip f S (P ++ [c]) =
      if skip c = true ∨ f c ∈ firstSeen skip f S P then firstSeen skip f S P
      else firstSeen skip f S P ++ [f c] := by
  rw [firstSeen_append]; rfl

theorem firstSeen_len_le (skip : Nat → Bool) (f : Nat → Nat) :
    ∀ (S L : List Nat), S.length ≤ (firstSeen skip f S L).length
  | _, [] => Nat.le_refl _
  | S, c :: t => by
    simp only [firstSeen]
    refine Nat.le_trans ?_ (firstSeen_len_le skip f _ t)
    split <;> simp

theorem firstSeen_prefix_len (skip : Nat → Bool) (f : Nat → Nat) (S P Q : List Nat) :
    (firstSeen skip f S P).length ≤ (firstSeen skip f S (P ++ Q)).length := by
  rw [firstSeen_append]; exact firstSeen_len_le ..

theorem firstSeen_nodup (skip : Nat → Bool) (f : Nat → Nat) :
    ∀ (S L : List Nat), S.Nodup → (firstSeen skip f S L).Nodup
  | _, [], h => h
  | S, c :: t, h => by
    simp only [firstSeen]
    apply firstSeen_nodup
    split
    · exact h
    · rename_i hc
      refine List.nodup_append.2 ⟨h, by simp, ?_⟩
      intro a ha b hb e
      simp only [List.mem_singleton] at hb
      subst hb; subst e
      exact hc (Or.inr ha)

theorem mem_firstSeen (skip : Nat → Bool) (f : Nat → Nat) (k : Nat) :
    ∀ (S L : List Nat), k ∈ firstSeen skip f S L ↔ k ∈ S ∨ ∃ c ∈ L, skip c = false ∧ f c = k
  | S, [] => by simp [firstSeen]
  | S, c :: t => by
    simp only [firstSeen]
    rw [mem_firstSeen skip f k _ t]
    by_cases hc : skip c = true ∨ f c ∈ S
    · rw [if_pos hc]
      constructor
      · rintro (h | ⟨d, hd, h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, h1, h2⟩
      · rintro (h | ⟨d, hd, h1, h2⟩)
        · exact Or.inl h
        · rcases List.mem_cons.1 hd with e | hd
          · subst e
            left
            rcases hc with hc | hc
            · rw [h1] at hc; cases hc
            · rw [← h2]; exact hc
          · exact Or.inr ⟨d, hd, h1, h2⟩
    · rw [if_neg hc]
      constructor
      · rintro (h | ⟨d, hd, h1, h2⟩)
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl h
          · simp only [List.mem_singleton] at h
            refine Or.inr ⟨c, List.mem_cons_self, ?_, h.symm⟩
            cases hs : skip c
            · rfl
            · exact absurd (Or.inl hs) hc
        · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, h1, h2⟩
      · rintro (h | ⟨d, hd, h1, h2⟩)
        · exact Or.inl (List.mem_append_left _ h)
        · rcases List.mem_cons.1 hd with e | hd
          · subst e
            left
            rw [← h2]; simp
          · exact Or.inr ⟨d, hd, h1, h2⟩

theorem lastIn_snoc : ∀ (i : Nat) (P : List Nat) (x c : Nat),
    lastIn i (P ++ [x]) c = if x = c then some (i + P.length) else lastIn i P c
  | i, [], x, c => by
    by_cases e : x = c <;> simp [lastIn, e]
  | i, y :: P, x, c => by
    simp only [List.cons_append, lastIn]
    rw [lastIn_snoc (i + 1) P x c]
    by_cases e : x = c
    · simp only [e, if_true, List.length_cons]
      congr 1; omega
    · simp [e, lastIn]

theorem lastIn_ge : ∀ (i : Nat) (L : List Nat) (c j : Nat), lastIn i L c = some j → i ≤ j
  | _, [], _, _, h => by simp [lastIn] at h
  | i, x :: xs, c, j, h => by
    simp only [lastIn] at h
    cases hl : lastIn (i + 1) xs c with
    | some j' =>
      rw [hl] at h
      simp only [Option.some.injEq] at h
      have := lastIn_ge (i + 1) xs c j' hl
      omega
    | none =>
      rw [hl] at h
      simp only at h
      split at h
      · simp only [Option.some.injEq] at h; omega
      · cases h

theorem lastIn_none : ∀ (i : Nat) (L : List Nat) (c : Nat), c ∉ L → lastIn i L c = none
  | _, [], _, _ => rfl
  | i, x :: xs, c, h => by
    have hx : x ≠ c := fun e => h (e ▸ List.mem_cons_self)
    have hxs : c ∉ xs := fun h' => h (List.mem_cons_of_mem _ h')
    simp [lastIn, lastIn_none (i + 1) xs c hxs, hx]

theorem lastIn_getD_zero (L : List Nat) (c : Nat) :
    ((lastIn 1 L c).getD 0 = 0) ↔ lastIn 1 L c = none := by
  cases h : lastIn 1 L c with
  | none => simp
  | some j =>
    have := lastIn_ge 1 L c j h
    simp only [Option.getD_some, reduceCtorEq, iff_false]
    omega

/-! ## The first loop -/

theorem scan_mono : ∀ (L : List Nat) (l1 l2 : Nat → Nat) (c2 c3 : Nat),
    c2 ≤ (buildScan L l1 l2 c2 c3).2.2.1 ∧ c3 ≤ (buildScan L l1 l2 c2 c3).2.2.2.1
  | [], _, _, _, _ => by simp [buildScan]
  | c :: t, l1, l2, c2, c3 => by
    simp only [buildScan]
    by_cases hb : (c == 0 || decide (c > 0xFFFF)) = true
    · rw [if_pos hb]; simp
    · rw [if_neg hb]
      by_cases hf : (c == 0xFFFE) = true
      · rw [if_pos hf]; exact scan_mono t l1 l2 c2 c3
      · rw [if_neg hf]
        by_cases h1 : (l1 (c / 2048) == 0xFF) = true <;>
        by_cases h2 : (l2 (c / 128) == 0xFF) = true <;>
        simp only [h1, h2, if_true, if_false, Bool.false_eq_true] <;>
        exact ⟨Nat.le_trans (by omega) (scan_mono _ _ _ _ _).1,
          Nat.le_trans (by omega) (scan_mono _ _ _ _ _).2⟩

/-- A NUL or a character past the BMP sets `need_dict`, :8588-8591. -/
theorem scan_bad : ∀ (L : List Nat) (l1 l2 : Nat → Nat) (c2 c3 : Nat),
    (∃ c ∈ L, ¬ (c ≠ 0 ∧ c ≤ 0xFFFF)) → (buildScan L l1 l2 c2 c3).2.2.2.2 = true
  | [], _, _, _, _, ⟨_, h, _⟩ => absurd h List.not_mem_nil
  | c :: t, l1, l2, c2, c3, ⟨d, hd, hbad⟩ => by
    simp only [buildScan]
    by_cases hb : (c == 0 || decide (c > 0xFFFF)) = true
    · rw [if_pos hb]
    · rw [if_neg hb]
      have hc : c ≠ 0 ∧ c ≤ 0xFFFF := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hb; omega
      have ht : ∃ c ∈ t, ¬ (c ≠ 0 ∧ c ≤ 0xFFFF) := by
        rcases List.mem_cons.1 hd with e | hd
        · subst e; exact absurd hc hbad
        · exact ⟨d, hd, hbad⟩
      by_cases hf : (c == 0xFFFE) = true
      · rw [if_pos hf]; exact scan_bad t l1 l2 c2 c3 ht
      · rw [if_neg hf]
        by_cases h1 : (l1 (c / 2048) == 0xFF) = true <;>
        by_cases h2 : (l2 (c / 128) == 0xFF) = true <;>
        simp only [h1, h2, if_true, if_false, Bool.false_eq_true] <;>
        exact scan_bad _ _ _ _ _ ht

/-- On a tail with no NUL and nothing past the BMP, the first loop numbers the blocks and rows in
order of first appearance, or both it and the distinct lists reach 255. -/
theorem scan_ok : ∀ (L : List Nat), (∀ c ∈ L, c ≠ 0 ∧ c ≤ 0xFFFF) → ∀ (B K : List Nat),
    ((firstSeen skipF d11 B L).length < 255 ∧ (firstSeen skipF d7 K L).length < 255 ∧
      buildScan L (idxMap B) (idxMap K) B.length K.length =
        (idxMap (firstSeen skipF d11 B L), idxMap (firstSeen skipF d7 K L),
          (firstSeen skipF d11 B L).length, (firstSeen skipF d7 K L).length, false)) ∨
    ((255 ≤ (buildScan L (idxMap B) (idxMap K) B.length K.length).2.2.1 ∨
        255 ≤ (buildScan L (idxMap B) (idxMap K) B.length K.length).2.2.2.1) ∧
      (255 ≤ (firstSeen skipF d11 B L).length ∨ 255 ≤ (firstSeen skipF d7 K L).length))
  | [], _, B, K => by
    by_cases h : B.length < 255 ∧ K.length < 255
    · left; simp [firstSeen, buildScan, h.1, h.2]
    · right; simp only [firstSeen, buildScan]; omega
  | c :: t, hv, B, K => by
    have hc := hv c List.mem_cons_self
    have ht : ∀ c ∈ t, c ≠ 0 ∧ c ≤ 0xFFFF := fun x hx => hv x (List.mem_cons_of_mem _ hx)
    have hb : ¬ (c == 0 || decide (c > 0xFFFF)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]; omega
    by_cases hf : c = 0xFFFE
    · have hs : skipF c = true := by simp [skipF, hf]
      have e1 : firstSeen skipF d11 B (c :: t) = firstSeen skipF d11 B t := by simp [firstSeen, hs]
      have e2 : firstSeen skipF d7 K (c :: t) = firstSeen skipF d7 K t := by simp [firstSeen, hs]
      have e3 : buildScan (c :: t) (idxMap B) (idxMap K) B.length K.length =
          buildScan t (idxMap B) (idxMap K) B.length K.length := by
        simp only [buildScan]; rw [if_neg hb, if_pos (by simp [hf])]
      rw [e1, e2, e3]
      exact scan_ok t ht B K
    · have hs : skipF c = false := by simp [skipF, hf]
      by_cases hlen : B.length < 255 ∧ K.length < 255
      · -- one step of the scan is one step of `firstSeen`
        let B1 := if c / 2048 ∈ B then B else B ++ [c / 2048]
        let K1 := if c / 128 ∈ K then K else K ++ [c / 128]
        have e1 : firstSeen skipF d11 B (c :: t) = firstSeen skipF d11 B1 t := by
          simp [firstSeen, hs, d11, B1]
        have e2 : firstSeen skipF d7 K (c :: t) = firstSeen skipF d7 K1 t := by
          simp [firstSeen, hs, d7, K1]
        have e3 : buildScan (c :: t) (idxMap B) (idxMap K) B.length K.length =
            buildScan t (idxMap B1) (idxMap K1) B1.length K1.length := by
          simp only [buildScan]
          rw [if_neg hb, if_neg (by simp [hf])]
          have f1 := idxMap_ff hlen.1 (c / 2048)
          have f2 := idxMap_ff hlen.2 (c / 128)
          by_cases m1 : c / 2048 ∈ B <;> by_cases m2 : c / 128 ∈ K
          · have g1 : ¬ (idxMap B (c / 2048) == 0xFF) = true := by simp only [beq_iff_eq, f1]; simpa
            have g2 : ¬ (idxMap K (c / 128) == 0xFF) = true := by simp only [beq_iff_eq, f2]; simpa
            simp only [g1, g2, Bool.false_eq_true, ite_false, ite_true, B1, K1, m1, m2]
          · have g1 : ¬ (idxMap B (c / 2048) == 0xFF) = true := by simp only [beq_iff_eq, f1]; simpa
            have g2 : (idxMap K (c / 128) == 0xFF) = true := by simp only [beq_iff_eq, f2]; exact m2
            simp only [g1, g2, Bool.false_eq_true, ite_false, ite_true, B1, K1, m1, m2, fnSet_idxMap m2, List.length_append,
              List.length_singleton]
          · have g1 : (idxMap B (c / 2048) == 0xFF) = true := by simp only [beq_iff_eq, f1]; exact m1
            have g2 : ¬ (idxMap K (c / 128) == 0xFF) = true := by simp only [beq_iff_eq, f2]; simpa
            simp only [g1, g2, Bool.false_eq_true, ite_false, ite_true, B1, K1, m1, m2, fnSet_idxMap m1, List.length_append,
              List.length_singleton]
          · have g1 : (idxMap B (c / 2048) == 0xFF) = true := by simp only [beq_iff_eq, f1]; exact m1
            have g2 : (idxMap K (c / 128) == 0xFF) = true := by simp only [beq_iff_eq, f2]; exact m2
            simp only [g1, g2, ite_true, B1, K1, m1, m2, fnSet_idxMap m1, fnSet_idxMap m2,
              List.length_append, List.length_singleton, ite_false]
        rw [e1, e2, e3]
        exact scan_ok t ht B1 K1
      · right
        have m := scan_mono (c :: t) (idxMap B) (idxMap K) B.length K.length
        have l1 := firstSeen_len_le skipF d11 B (c :: t)
        have l2 := firstSeen_len_le skipF d7 K (c :: t)
        omega

/-! ## The trie filling loop -/

/-- The level-2 index of row `k`. -/
def rowIdx (B : List Nat) (k : Nat) : Nat := 16 * idxMap B (k / 16) + k % 16

theorem rowIdx_inj {B : List Nat} {a b : Nat} (ha : a / 16 ∈ B) (hb : b / 16 ∈ B)
    (h : rowIdx B a = rowIdx B b) : a = b := by
  unfold rowIdx idxMap at h
  simp only [ha, hb, if_true] at h
  have h1 : B.idxOf (a / 16) = B.idxOf (b / 16) := by omega
  have h2 : a % 16 = b % 16 := by omega
  have := idx_inj ha hb h1
  omega

/-- What the filling loop keeps true of the characters it has seen (`P`). -/
structure FillInv (B P : List Nat) (m2 m3 : Nat → Nat) (c3 : Nat) : Prop where
  count : c3 = (firstSeen skipF d7 [] P).length
  blk : ∀ k ∈ firstSeen skipF d7 [] P, k / 16 ∈ B
  row : ∀ k ∈ firstSeen skipF d7 [] P, m2 (rowIdx B k) = (firstSeen skipF d7 [] P).idxOf k
  free : ∀ k, k / 16 ∈ B → k ∉ firstSeen skipF d7 [] P → m2 (rowIdx B k) = 0xFF
  fresh : ∀ r o, (firstSeen skipF d7 [] P).length ≤ r → o < 128 → m3 (128 * r + o) = 0
  cell : ∀ c, c / 128 ∈ firstSeen skipF d7 [] P →
    m3 (128 * (firstSeen skipF d7 [] P).idxOf (c / 128) + c % 128) =
      if c = 0xFFFE then 0 else (lastIn 1 P c).getD 0

theorem fill_inv (B : List Nat) : ∀ (t P : List Nat) (m2 m3 : Nat → Nat) (c3 : Nat),
    FillInv B P m2 m3 c3 →
    (∀ c ∈ t, c ≠ 0xFFFE → c / 2048 ∈ B) →
    (firstSeen skipF d7 [] (P ++ t)).length < 255 →
    FillInv B (P ++ t) (trieFill (idxMap B) (1 + P.length) t m2 m3 c3).1
      (trieFill (idxMap B) (1 + P.length) t m2 m3 c3).2.1
      (trieFill (idxMap B) (1 + P.length) t m2 m3 c3).2.2
  | [], P, m2, m3, c3, h, _, _ => by simpa [trieFill] using h
  | x :: t, P, m2, m3, c3, h, hB, hlen => by
    have hB' : ∀ c ∈ t, c ≠ 0xFFFE → c / 2048 ∈ B := fun c hc => hB c (List.mem_cons_of_mem _ hc)
    have eP : P ++ x :: t = (P ++ [x]) ++ t := by simp
    have hlen' : (firstSeen skipF d7 [] ((P ++ [x]) ++ t)).length < 255 := by rw [← eP]; exact hlen
    have hi : 1 + P.length + 1 = 1 + (P ++ [x]).length := by simp; omega
    suffices hstep : ∃ m2' m3' c3', FillInv B (P ++ [x]) m2' m3' c3' ∧
        trieFill (idxMap B) (1 + P.length) (x :: t) m2 m3 c3 =
          trieFill (idxMap B) (1 + (P ++ [x]).length) t m2' m3' c3' by
      obtain ⟨m2', m3', c3', inv, hfill⟩ := hstep
      rw [hfill]
      have := fill_inv B t (P ++ [x]) m2' m3' c3' inv hB' hlen'
      rw [eP]
      exact this
    have hSl := firstSeen_prefix_len skipF d7 [] P (x :: t)
    have hsnoc := firstSeen_snoc skipF d7 [] P x
    have hcell := h.cell
    obtain ⟨hcount, hblk, hrow, hfree, hfresh, -⟩ := h
    simp only [skipF, d7, beq_iff_eq] at hsnoc
    generalize hS : firstSeen skipF d7 [] P = S at hcount hblk hrow hfree hfresh hcell hSl hsnoc
    have hSlen : S.length < 255 := by omega
    by_cases hf : x = 0xFFFE
    · -- unmapped: skipped (:8655-8657)
      subst hf
      simp only [true_or, ite_true] at hsnoc
      refine ⟨m2, m3, c3, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [hsnoc]; exact hcount
      · rw [hsnoc]; exact hblk
      · rw [hsnoc]; exact hrow
      · rw [hsnoc]; exact hfree
      · rw [hsnoc]; exact hfresh
      · rw [hsnoc]
        intro c hc
        rw [hcell c hc, lastIn_snoc]
        by_cases e : c = 0xFFFE
        · simp [e]
        · simp [e, Ne.symm e]
      · simp only [trieFill]
        rw [if_pos (by decide), hi]
    · have hxB : x / 2048 ∈ B := hB x List.mem_cons_self hf
      have hk16 : x / 128 / 16 = x / 2048 := by omega
      have hi2 : 16 * idxMap B (x / 2048) + x / 128 % 16 = rowIdx B (x / 128) := by
        simp only [rowIdx, hk16]
      have hkB : x / 128 / 16 ∈ B := by rw [hk16]; exact hxB
      have hcx : ¬ (x == 0xFFFE) = true := by simpa using hf
      by_cases hkS : x / 128 ∈ S
      · -- the row exists
        have hr := hrow (x / 128) hkS
        have hlt := idx_lt hkS
        have hne : ¬ (m2 (rowIdx B (x / 128)) == 0xFF) = true := by
          simp only [beq_iff_eq]; rw [hr]; omega
        rw [if_pos (Or.inr hkS)] at hsnoc
        refine ⟨m2, fnSet m3 (128 * S.idxOf (x / 128) + x % 128) (1 + P.length), c3,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hsnoc]; exact hcount
        · rw [hsnoc]; exact hblk
        · rw [hsnoc]; exact hrow
        · rw [hsnoc]; exact hfree
        · rw [hsnoc]
          intro r o hr' ho
          simp only [fnSet]
          rw [if_neg (by omega)]
          exact hfresh r o hr' ho
        · rw [hsnoc]
          intro c hc
          simp only [fnSet]
          by_cases e : c = x
          · subst e
            rw [if_pos rfl, lastIn_snoc, if_pos rfl, if_neg hf]
            simp
          · have hne2 : 128 * S.idxOf (c / 128) + c % 128 ≠ 128 * S.idxOf (x / 128) + x % 128 := by
              intro e2
              have q1 : S.idxOf (c / 128) = S.idxOf (x / 128) := by omega
              have q2 : c % 128 = x % 128 := by omega
              have := idx_inj hc hkS q1
              omega
            rw [if_neg hne2, hcell c hc, lastIn_snoc, if_neg (Ne.symm e)]
        · simp only [trieFill]
          rw [if_neg hcx, hi2, if_neg hne]
          dsimp only
          rw [hr, hi]
      · -- a new row, numbered `count3` (:8661-8662)
        have hfr := hfree (x / 128) hkB hkS
        rw [if_neg (by simp only [hf, false_or]; exact hkS)] at hsnoc
        refine ⟨fnSet m2 (rowIdx B (x / 128)) S.length,
          fnSet m3 (128 * S.length + x % 128) (1 + P.length), S.length + 1,
          ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · rw [hsnoc]; simp
        · rw [hsnoc]
          intro k' hk'
          rcases List.mem_append.1 hk' with hk' | hk'
          · exact hblk k' hk'
          · simp only [List.mem_singleton] at hk'; rw [hk']; exact hkB
        · rw [hsnoc]
          intro k' hk'
          simp only [fnSet]
          by_cases e : k' = x / 128
          · subst e; rw [if_pos rfl, idx_append_new hkS]
          · have hk'S : k' ∈ S := by
              rcases List.mem_append.1 hk' with hk' | hk'
              · exact hk'
              · simp only [List.mem_singleton] at hk'; exact absurd hk' e
            rw [if_neg (fun e2 => e (rowIdx_inj (hblk k' hk'S) hkB e2)), idx_append_mem _ hk'S]
            exact hrow k' hk'S
        · rw [hsnoc]
          intro k' hk'B hk'
          have e : k' ≠ x / 128 := fun e => hk' (by rw [e]; simp)
          have hk'S : k' ∉ S := fun m => hk' (List.mem_append_left _ m)
          simp only [fnSet]
          rw [if_neg (fun e2 => e (rowIdx_inj hk'B hkB e2))]
          exact hfree k' hk'B hk'S
        · rw [hsnoc]
          intro r o hr' ho
          simp only [List.length_append, List.length_singleton] at hr'
          simp only [fnSet]
          rw [if_neg (by omega)]
          exact hfresh r o (by omega) ho
        · rw [hsnoc]
          intro c hc
          simp only [fnSet]
          by_cases ek : c / 128 = x / 128
          · rw [ek, idx_append_new hkS]
            by_cases e : c = x
            · subst e
              rw [if_pos rfl, lastIn_snoc, if_pos rfl, if_neg hf]
              simp
            · have hne2 : 128 * S.length + c % 128 ≠ 128 * S.length + x % 128 := by
                intro e2
                have : c % 128 = x % 128 := by omega
                omega
              rw [if_neg hne2, hfresh S.length (c % 128) (Nat.le_refl _) (by omega), lastIn_snoc,
                if_neg (Ne.symm e)]
              by_cases ef : c = 0xFFFE
              · simp [ef]
              · have hcP : c ∉ P := fun m => hkS (by
                  rw [← ek, ← hS]
                  exact (mem_firstSeen skipF d7 (c / 128) [] P).2
                    (Or.inr ⟨c, m, by simp [skipF, ef], rfl⟩))
                rw [if_neg ef, lastIn_none 1 P c hcP]
                rfl
          · have hcS : c / 128 ∈ S := by
              rcases List.mem_append.1 hc with hc | hc
              · exact hc
              · simp only [List.mem_singleton] at hc; exact absurd hc ek
            have := idx_lt hcS
            rw [idx_append_mem _ hcS, if_neg (by omega), hcell c hcS, lastIn_snoc,
              if_neg (show ¬ x = c from fun e => ek (by rw [e]))]
        · simp only [trieFill]
          rw [if_neg hcx, hi2, if_pos (by simpa using hfr)]
          dsimp only
          rw [show fnSet m2 (rowIdx B (x / 128)) c3 (rowIdx B (x / 128)) = c3 by simp [fnSet],
            hcount, hi]

theorem fill_init (B : List Nat) : FillInv B [] (fun _ => 0xFF) (fun _ => 0) 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [firstSeen]

/-! ## The dict fallback -/

theorem lookup_append (k : Nat) : ∀ (L M : List (Nat × Nat)),
    (L ++ M).lookup k = (L.lookup k).or (M.lookup k)
  | [], _ => by simp
  | (a, b) :: L, M => by
    simp only [List.cons_append, List.lookup_cons]
    split
    · rfl
    · exact lookup_append k L M

theorem lookup_of_not_key {k : Nat} : ∀ (L : List (Nat × Nat)), k ∉ L.map (·.1) → L.lookup k = none
  | [], _ => rfl
  | (a, b) :: L, h => by
    have ha : a ≠ k := fun e => h (by simp [e])
    have hL : k ∉ L.map (·.1) := fun m => h (List.mem_cons_of_mem _ m)
    simp only [List.lookup_cons]
    have : (k == a) = false := by simp [Ne.symm ha]
    rw [this]
    exact lookup_of_not_key L hL

theorem lookup_map_set {k v : Nat} (c : Nat) : ∀ (L : List (Nat × Nat)),
    (L.map fun e => if e.1 == k then (k, v) else e).lookup c =
      if c = k ∧ k ∈ L.map (·.1) then some v else L.lookup c
  | [] => by simp
  | (a, b) :: L => by
    have ih := lookup_map_set (k := k) (v := v) c L
    by_cases ea : a = k
    · subst ea
      by_cases ec : c = a
      · subst ec; simp [List.lookup_cons]
      · have h1 : (c == a) = false := by simp [ec]
        simp only [List.map_cons, beq_self_eq_true, ite_true, List.lookup_cons, h1]
        rw [ih]
        simp [ec]
    · have h1 : (a == k) = false := by simp [ea]
      by_cases ec : c = a
      · subst ec
        simp [List.lookup_cons, ea]
      · have h2 : (c == a) = false := by simp [ec]
        simp only [List.map_cons, h1, Bool.false_eq_true, ite_false, List.lookup_cons, h2]
        rw [ih]
        have : (k ∈ a :: L.map (·.1)) ↔ k ∈ L.map (·.1) := by simp [Ne.symm ea]
        simp only [List.map_cons] at this ⊢
        simp only [this]

theorem dictAssign_lookup (d : List (Nat × Nat)) (k v c : Nat) :
    (dictAssign d k v).lookup c = if c = k then some v else d.lookup c := by
  unfold dictAssign
  by_cases hk : d.any (·.1 == k) = true
  · rw [if_pos hk, lookup_map_set]
    have hm : k ∈ d.map (·.1) := by
      obtain ⟨e, he, h⟩ := List.any_eq_true.1 hk
      exact List.mem_map.2 ⟨e, he, by simpa using h⟩
    by_cases ec : c = k <;> simp [ec, hm]
  · rw [if_neg hk]
    have hm : k ∉ d.map (·.1) := by
      intro m
      obtain ⟨e, he, h⟩ := List.mem_map.1 m
      exact hk (List.any_eq_true.2 ⟨e, he, by simp [h]⟩)
    rw [lookup_append]
    by_cases ec : c = k
    · subst ec
      rw [lookup_of_not_key d hm]
      simp
    · rw [if_neg ec]
      have hck : (c == k) = false := by simp [ec]
      have : List.lookup c [(k, v)] = none := by simp [List.lookup_cons, hck]
      rw [this, Option.or_none]

theorem dictAssign_keys (d : List (Nat × Nat)) (k v : Nat) :
    (dictAssign d k v).map (·.1) = if k ∈ d.map (·.1) then d.map (·.1) else d.map (·.1) ++ [k] := by
  unfold dictAssign
  have hiff : d.any (·.1 == k) = true ↔ k ∈ d.map (·.1) := by
    constructor
    · intro hk
      obtain ⟨e, he, h⟩ := List.any_eq_true.1 hk
      exact List.mem_map.2 ⟨e, he, by simpa using h⟩
    · intro m
      obtain ⟨e, he, h⟩ := List.mem_map.1 m
      exact List.any_eq_true.2 ⟨e, he, by simp [h]⟩
  by_cases hk : d.any (·.1 == k) = true
  · rw [if_pos hk, if_pos (hiff.1 hk), List.map_map]
    congr 1
    funext e
    simp only [Function.comp]
    split
    · rename_i h; exact (by simpa using h : e.1 = k).symm
    · rfl
  · rw [if_neg hk, if_neg (fun m => hk (hiff.2 m))]
    simp

/-- The dict fallback, :8606-8631: `dict[table[i]] = i` for `i` in order. -/
theorem dict_fold (T : List Nat) : ∀ n, n ≤ T.length →
    (∀ c, ((List.range n).foldl (fun d i => dictAssign d (T.getD i 0) i) []).lookup c =
      lastIn 0 (T.take n) c) ∧
    ((List.range n).foldl (fun d i => dictAssign d (T.getD i 0) i) []).map (·.1) =
      firstSeen (fun _ => false) id [] (T.take n)
  | 0, _ => by simp [lastIn, firstSeen]
  | n + 1, hn => by
    obtain ⟨ih1, ih2⟩ := dict_fold T n (by omega)
    have ht : T.take (n + 1) = T.take n ++ [T.getD n 0] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show n < T.length by omega)]
    have hlen : (T.take n).length = n := by simp; omega
    rw [List.range_succ, List.foldl_append, ht]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨fun c => ?_, ?_⟩
    · rw [dictAssign_lookup, lastIn_snoc, ih1, hlen]
      by_cases e : c = T.getD n 0
      · rw [if_pos e, if_pos e.symm]; simp
      · rw [if_neg e, if_neg (Ne.symm e)]
    · rw [dictAssign_keys, ih2, firstSeen_snoc]
      simp

/-- The trie's lookup, :8671-8699, after the filling loop. -/
theorem trie_lookup (tl B : List Nat) (m2 m3 : Nat → Nat) (c3 : Nat)
    (hv : ∀ c ∈ tl, c ≠ 0 ∧ c ≤ 0xFFFF) (hB : B = firstSeen skipF d11 [] tl) (hBl : B.length < 255)
    (hKl : (firstSeen skipF d7 [] tl).length < 255)
    (inv : FillInv B tl m2 m3 c3) (c : Nat) :
    encodingMapLookup c (Trie.mk (idxMap B) m2 m3 B.length c3) =
      if c = 0xFFFE then none else lastIn 0 (0 :: tl) c := by
  have hlast : c ≠ 0 → lastIn 0 (0 :: tl) c = lastIn 1 tl c := by
    intro h0
    simp only [lastIn]
    cases lastIn 1 tl c with
    | some j => rfl
    | none => simp [Ne.symm h0]
  -- a mapped character has its block and its row
  have hinB : ∀ x ∈ tl, x ≠ 0xFFFE → x / 2048 ∈ B := fun x hx hf => by
    rw [hB]; exact (mem_firstSeen skipF d11 _ [] tl).2 (Or.inr ⟨x, hx, by simp [skipF, hf], rfl⟩)
  have hinS : ∀ x ∈ tl, x ≠ 0xFFFE → x / 128 ∈ firstSeen skipF d7 [] tl := fun x hx hf =>
    (mem_firstSeen skipF d7 _ [] tl).2 (Or.inr ⟨x, hx, by simp [skipF, hf], rfl⟩)
  unfold encodingMapLookup
  by_cases h1 : c > 0xFFFF
  · rw [if_pos h1, if_neg (by omega), lastIn_none]
    intro m
    rcases List.mem_cons.1 m with m | m
    · omega
    · have := hv c m; omega
  rw [if_neg h1]
  by_cases h0 : c = 0
  · subst h0
    rw [if_pos rfl, if_neg (by decide)]
    simp only [lastIn]
    rw [lastIn_none 1 tl 0 (fun m => (hv 0 m).1 rfl)]
    simp
  rw [if_neg h0, hlast h0]
  dsimp only
  have hb := idxMap_ff hBl (c / 2048)
  have hk16 : c / 128 / 16 = c / 2048 := by omega
  by_cases hcB : c / 2048 ∈ B
  · have g1 : ¬ (idxMap B (c / 2048) == 0xFF) = true := by simp only [beq_iff_eq, hb]; simpa using hcB
    rw [if_neg g1]
    have hi2 : 16 * idxMap B (c / 2048) + c / 128 % 16 = rowIdx B (c / 128) := by
      simp only [rowIdx, hk16]
    rw [hi2]
    by_cases hcS : c / 128 ∈ firstSeen skipF d7 [] tl
    · have hr := inv.row _ hcS
      have hlt := idx_lt hcS
      have g2 : ¬ (m2 (rowIdx B (c / 128)) == 0xFF) = true := by
        simp only [beq_iff_eq]; rw [hr]; omega
      rw [if_neg g2, hr, inv.cell c hcS]
      by_cases hf : c = 0xFFFE
      · simp [hf]
      · rw [if_neg hf, if_neg hf]
        cases hl : lastIn 1 tl c with
        | none => simp
        | some j =>
          have := lastIn_ge 1 tl c j hl
          simp only [Option.getD_some]
          rw [if_neg (by simp; omega)]
    · have hfr := inv.free (c / 128) (by rw [hk16]; exact hcB) hcS
      rw [if_pos (by simp [hfr])]
      by_cases hf : c = 0xFFFE
      · simp [hf]
      · rw [if_neg hf, lastIn_none 1 tl c (fun m => hcS (hinS c m hf))]
  · rw [if_pos (by simp only [beq_iff_eq, hb]; exact hcB)]
    by_cases hf : c = 0xFFFE
    · simp [hf]
    · rw [if_neg hf, lastIn_none 1 tl c (fun m => hcB (hinB c m hf))]

/-! ## The whole function -/

/-- What keeps `PyUnicode_BuildEncodingMap` on the trie (:8583-8604): NUL first, no other NUL and
nothing past the BMP after it, fewer than 255 blocks and rows. -/
def trieFits (T : Str) : Prop :=
  T.headD 0 = 0 ∧ (∀ c ∈ T.tail, c ≠ 0 ∧ c ≤ 0xFFFF) ∧
    (firstSeen skipF d11 [] T.tail).length < 255 ∧ (firstSeen skipF d7 [] T.tail).length < 255

/-- `PyUnicode_BuildEncodingMap(obj)` for every argument: an object that is not a `str` and the
empty `str` are refused with `TypeError('bad argument type for built-in operation')`; otherwise, of the first
256 characters `T`, the trie is built exactly when `trieFits T`, and then its lookup gives every
character but U+FFFE its last position in `T` (nothing if absent) and `EncodingMap.size()` is 63
plus 16 per block and 128 per row of the mapped characters; otherwise the dict gives every character
its last position, U+FFFE included, with keys in order of first appearance. -/
def BuildEncodingMapExact : Prop :=
  buildEncodingMapC .other = .error (.typeError "bad argument type for built-in operation") ∧
  buildEncodingMapC (.str []) = .error (.typeError "bad argument type for built-in operation") ∧
  ∀ string : Str, string ≠ [] →
    buildEncodingMapC (.str string) = .ok (buildEncodingMap string) ∧
    match buildEncodingMap string with
    | .trie t => trieFits (string.take 256) ∧
        (∀ c, encodingMapLookup c t = if c = 0xFFFE then none else lastIn 0 (string.take 256) c) ∧
        encodingMapSize t = 63 + 16 * (firstSeen skipF d11 [] (string.take 256).tail).length +
          128 * (firstSeen skipF d7 [] (string.take 256).tail).length
    | .dict d => ¬ trieFits (string.take 256) ∧
        (∀ c, d.lookup c = lastIn 0 (string.take 256) c) ∧
        d.map (·.1) = firstSeen (fun _ => false) id [] (string.take 256)

theorem buildEncodingMapExact_proven : BuildEncodingMapExact := by
  refine ⟨rfl, by simp [buildEncodingMapC], fun string hne => ⟨by simp [buildEncodingMapC, hne], ?_⟩⟩
  have hT : string.take 256 ≠ [] := by
    cases string with
    | nil => exact absurd rfl hne
    | cons a s => simp
  have hd := dict_fold (string.take 256) (string.take 256).length (Nat.le_refl _)
  rw [List.take_length] at hd
  unfold buildEncodingMap
  generalize string.take 256 = T at hT hd ⊢
  obtain ⟨h, tl, hTe⟩ : ∃ h tl, T = h :: tl := by
    cases T with
    | nil => exact absurd rfl hT
    | cons h tl => exact ⟨h, tl, rfl⟩
  have htail : T.tail = tl := by rw [hTe]; rfl
  have hhead : T.headD 0 = h := by rw [hTe]; rfl
  dsimp only
  rw [htail, hhead]
  have e0 : idxMap [] = fun _ => 0xFF := by funext k; simp [idxMap]
  by_cases hv : ∀ c ∈ tl, c ≠ 0 ∧ c ≤ 0xFFFF
  · have hs := scan_ok tl hv [] []
    simp only [e0, List.length_nil] at hs
    rcases hs with ⟨hBl, hKl, hscan⟩ | ⟨hc, hl⟩
    · rw [hscan]
      by_cases h0 : h = 0
      · subst h0
        have hfill := fill_inv (firstSeen skipF d11 [] tl) tl [] (fun _ => 0xFF) (fun _ => 0) 0
          (fill_init _)
          (fun c hc hf => (mem_firstSeen skipF d11 _ [] tl).2 (Or.inr ⟨c, hc, by simp [skipF, hf], rfl⟩))
          (by simpa using hKl)
        simp only [List.nil_append, List.length_nil, Nat.add_zero] at hfill
        have hcnt := hfill.count
        generalize trieFill (idxMap (firstSeen skipF d11 [] tl)) 1 tl (fun _ => 0xFF) (fun _ => 0) 0 = r
          at hfill hcnt ⊢
        obtain ⟨m2, m3, c3⟩ := r
        simp only at hfill hcnt
        have hnd : ¬ ((false || (0 != 0)) || decide ((firstSeen skipF d11 [] tl).length ≥ 0xFF) ||
            decide ((firstSeen skipF d7 [] tl).length ≥ 0xFF)) = true := by
          simp only [bne_self_eq_false, Bool.or_false, Bool.false_or, Bool.or_eq_true,
            decide_eq_true_eq, not_or]
          omega
        simp only [hnd, Bool.false_eq_true, ite_false]
        refine ⟨⟨hhead, htail ▸ hv, htail ▸ hBl, htail ▸ hKl⟩, fun c => ?_, ?_⟩
        · rw [hTe]; exact trie_lookup tl _ m2 m3 c3 hv rfl hBl hKl hfill c
        · simp only [encodingMapSize, hcnt]
      · have hnd : ((false || (h != 0)) || decide ((firstSeen skipF d11 [] tl).length ≥ 0xFF) ||
            decide ((firstSeen skipF d7 [] tl).length ≥ 0xFF)) = true := by
          simp [h0]
        simp only [hnd, ite_true]
        exact ⟨fun hf => h0 (hhead ▸ hf.1), hd⟩
    · generalize hr : buildScan tl (fun _ => 0xFF) (fun _ => 0xFF) 0 0 = r at hc ⊢
      obtain ⟨l1, l2, c2, c3, need⟩ := r
      have hnd : ((need || (h != 0)) || decide (c2 ≥ 0xFF) || decide (c3 ≥ 0xFF)) = true := by
        simp only at hc
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      simp only [hnd, ite_true]
      refine ⟨fun hf => ?_, hd⟩
      have := hf.2.2
      rw [htail] at this
      omega
  · have hbad : ∃ c ∈ tl, ¬ (c ≠ 0 ∧ c ≤ 0xFFFF) :=
      Classical.byContradiction fun hn => hv fun c hc =>
        Classical.byContradiction fun h' => hn ⟨c, hc, h'⟩
    have hb := scan_bad tl (fun _ => 0xFF) (fun _ => 0xFF) 0 0 hbad
    generalize hr : buildScan tl (fun _ => 0xFF) (fun _ => 0xFF) 0 0 = r at hb ⊢
    obtain ⟨l1, l2, c2, c3, need⟩ := r
    simp only at hb
    subst hb
    simp only [Bool.true_or, ite_true]
    exact ⟨fun hf => hv (htail ▸ hf.2.1), hd⟩

end PyLean.UnicodeObj.CmBuild
