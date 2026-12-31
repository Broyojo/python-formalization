import PyLean.CoreLibs.Lct.Bits

/-! Lct: one step over an entry, forth and back -/

namespace PyLean.CoreLibs.Lct

theorem holds_rest {m : Mem} {p : Int} {l a b : List Nat} (e : l = a ++ b) (h : Holds m p l) : Holds m (p + ((l.length : Int) - b.length)) b := by
  subst e; have := (holds_append h).2
  rw [show p + (((a ++ b).length : Int) - b.length) = p + a.length by simp only [List.length_append]; omega]; exact this
theorem skip_low (m : Mem) (n : Int) : ∀ f p (l : List Nat), (∀ x ∈ l, x < 128) → Holds m p l → l.length ≤ f → p + l.length ≤ n → (p + l.length = n ∨ 128 ≤ m (p + l.length) ∧ m (p + l.length) < 256) → skip_ m n f p = p + l.length
  | 0, p, [], _, _, _, _, _ => by simp [skip_]
  | 0, _, _ :: _, _, _, h, _, _ => by simp at h
  | f + 1, p, [], _, _, _, _, g => by
    simp only [List.length_nil, Int.natCast_zero, Int.add_zero] at g ⊢
    unfold skip_
    rw [if_neg]
    rintro ⟨a, b⟩
    rcases g with g | ⟨g1, g2⟩
    · omega
    · have := (byte_facts _ g2).2.2.1.1 b; omega
  | f + 1, p, b :: l, hl, hm, hf, hn, g => by
    obtain ⟨hb, hm⟩ := holds_cons hm
    simp only [List.length_cons] at hf hn g ⊢
    have lb := hl b (by simp)
    unfold skip_
    rw [if_pos ⟨by omega, by rw [hb]; exact (byte_facts b (by omega)).2.2.1.2 lb⟩, skip_low m n f (p + 1) l (fun x hx => hl x (by simp [hx])) hm (by omega) (by omega) (by rw [show p + 1 + (l.length : Int) = p + ((l.length + 1 : Nat) : Int) by omega]; exact g)]
    omega
/-- From the last byte of an entry back to its first -/
theorem back_low (m : Mem) (q : Int) (h : Nat) (h1 : 128 ≤ h) (h2 : h < 256) (hq : m q = h) : ∀ f k, (∀ i < k, m (q + 1 + (i : Nat)) < 128) → k ≤ f → back_ m f (q + (k : Nat)) = q
  | 0, 0, _, _ => by simp [back_]
  | 0, _ + 1, _, h => by omega
  | f + 1, 0, _, _ => by
    simp only [Int.natCast_zero, Int.add_zero, back_, hq]
    rw [if_neg (fun c => by have := (byte_facts h h2).2.2.1.1 c; omega)]
  | f + 1, k + 1, g, hk => by
    have a := g k (by omega)
    rw [show q + 1 + (k : Int) = q + ((k + 1 : Nat) : Int) by omega] at a
    unfold back_
    rw [if_pos ((byte_facts _ (by omega)).2.2.1.2 a), show q + ((k + 1 : Nat) : Int) - 1 = q + (k : Nat) by omega]
    exact back_low m q h h1 h2 hq f k (fun i hi => g i (by omega)) (by omega)
theorem back_entry {m : Mem} {q : Int} {l : List Nat} {e : Ent} {f : Nat} (he : entry l = some e) (hm : Holds m q l) (hf : l.length < f) : back_ m f (q + l.length - 1) = q := by
  obtain ⟨h, r, rfl, h1, h2, s⟩ := entry_shape he
  obtain ⟨a, b⟩ := holds_cons hm
  have := back_low m q h h1 h2 a f r.length (fun i hi => by rw [b i hi]; exact shape_low s _ (List.getElem_mem hi)) (by simp at hf; omega)
  rw [← this]; simp only [List.length_cons]; congr 1; omega
theorem lineDelta_entry {m : Mem} {fuel : Nat} {p : Int} {l : List Nat} {e : Ent} (he : entry l = some e) (hm : Holds m p l) (hf : l.length < fuel) : lineDelta_ m fuel p = e.delta := by
  obtain ⟨h, r, rfl, h1, h2, s⟩ := entry_shape he
  obtain ⟨a, b⟩ := holds_cons hm
  have hf' : r.length < fuel := by simp at hf; omega
  unfold lineDelta_; rw [a, (byte_facts h h2).2.2.2.1]
  cases s with
  | none k _ d => rw [k, d]; rfl
  | long _ _ _ _ _ _ _ k q _ _ _ d => rw [k, d]; exact scanSigned_num q b hf'
  | bare _ k q d => rw [k, d]; exact scanSigned_num q b hf'
  | line _ _ k k' _ _ _ d =>
    have : h / 8 % 16 = 10 ∨ h / 8 % 16 = 11 ∨ h / 8 % 16 = 12 := by omega
    rw [d]; rcases this with k | k | k <;> rw [k] <;> rfl
  | short _ k _ _ d =>
    rw [d]
    have : ∀ x < 10, (match x with | 15 => (0 : Int) | 13 => scanSigned_ m fuel (p + 1) | 14 => scanSigned_ m fuel (p + 1) | 10 => 0 | 11 => 1 | 12 => 2 | _ => 0) = 0 := by
      intro x hx
      have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl
    exact this _ k
theorem noLine_iff (b : Nat) : noLine_ b = true ↔ 248 ≤ b ∧ b < 256 := by
  unfold noLine_; rw [beq_iff_eq, Nat.shiftRight_eq_div_pow]; omega
theorem entry_mark {l : List Nat} {e : Ent} {m : Mem} {p : Int} (he : entry l = some e) (hm : Holds m p l) : noLine_ (m p) = true ↔ e.place = none := by
  obtain ⟨h, r, rfl, h1, h2, s⟩ := entry_shape he
  rw [(holds_cons hm).1, noLine_iff, shape_none s]; omega
/-- The last byte of an entry is a marker only when the entry has no place. -/
theorem entry_last {l : List Nat} {e : Ent} {m : Mem} {p : Int} (he : entry l = some e) (hm : Holds m p l) : noLine_ (m (p + l.length - 1)) = true ↔ e.place = none := by
  obtain ⟨h, r, rfl, h1, h2, s⟩ := entry_shape he
  by_cases z : r = []
  · subst z; simpa using entry_mark he hm
  · have a : ¬ e.place = none := by
      intro c
      cases s with
      | none _ g _ => exact z g
      | long _ _ _ _ _ _ _ _ _ _ _ _ d => simp [d] at c
      | bare _ _ _ d => simp [d] at c
      | line _ _ _ _ _ _ _ d => simp [d] at c
      | short _ _ _ _ d => simp [d] at c
    refine ⟨fun c => ?_, fun c => absurd c a⟩
    have hp : 0 < r.length := List.length_pos_iff.2 z
    have g := (holds_cons hm).2 (r.length - 1) (by omega)
    have := shape_low s _ (List.getElem_mem (show r.length - 1 < r.length by omega))
    rw [← g] at this
    rw [show p + 1 + ((r.length - 1 : Nat) : Int) = p + ((h :: r).length : Int) - 1 by simp only [List.length_cons]; omega] at this
    have := (noLine_iff _).1 c; omega
theorem nextDelta_entry {m : Mem} {r : Range} {l : List Nat} {e : Ent} (he : entry l = some e) (hm : Holds m r.lo l) : nextDelta_ m r = 2 * e.units := by
  obtain ⟨h, t, rfl, h1, h2, s⟩ := entry_shape he
  unfold nextDelta_; rw [(holds_cons hm).1, (byte_facts h h2).2.2.2.2.1, shape_units s]; omega
theorem prevDelta_entry {m : Mem} {fuel : Nat} {r : Range} {l : List Nat} {e : Ent} (z : r.start ≠ 0) (he : entry l = some e) (hm : Holds m (r.lo - l.length) l) (hf : l.length < fuel) : prevDelta_ m fuel r = 2 * e.units := by
  unfold prevDelta_; rw [if_neg z]
  have := back_entry he hm hf
  rw [show r.lo - (l.length : Int) + l.length - 1 = r.lo - 1 by omega] at this
  rw [this]
  exact nextDelta_entry (r := { r with lo := r.lo - l.length }) he hm

theorem bytes_append (a b : Table) : bytes (a ++ b) = bytes a ++ bytes b := by simp [bytes]
theorem bytes_cons (c : List Nat × Ent) (b : Table) : bytes (c :: b) = c.1 ++ bytes b := by simp [bytes]
theorem size_append (a b : Table) : size (a ++ b) = size a + size b := by simp [size, bytes_append]
theorem size_one (c : List Nat × Ent) : size [c] = c.1.length := by simp [size, bytes]
theorem width_append (a b : Table) : width (a ++ b) = width a + width b := by simp [width, List.sum_append]; omega
theorem width_one (c : List Nat × Ent) : width [c] = 2 * c.2.units := by simp [width]
theorem size_nonneg (a : Table) : 0 ≤ size a := by unfold size; omega
theorem width_nonneg (a : Table) : 0 ≤ width a := by unfold width; omega
theorem wrap_id {x : Int} (h : I32 x) : wrap x = x := by unfold wrap; obtain ⟨a, b⟩ := h; omega
theorem lineOf_append (first : Int) (a : Table) (c : List Nat × Ent) : lineOf first (a ++ [c]) = wrap (lineOf first a + c.2.delta) := by
  unfold lineOf wrap; simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
theorem lineOf_back (first : Int) (a : Table) (c : List Nat × Ent) : wrap (lineOf first (a ++ [c]) - c.2.delta) = lineOf first a := by
  rw [lineOf_append]; unfold lineOf wrap; omega
theorem lineOf_nil {first : Int} (h : I32 first) : lineOf first [] = first := by simp [lineOf, wrap_id h]
theorem lineAt_append (first : Int) (a : Table) (c : List Nat × Ent) : lineAt first (a ++ [c]) = if c.2.place = none then -1 else lineOf first (a ++ [c]) := by simp [lineAt]
theorem at_append (first n : Int) (a : Table) (c : List Nat × Ent) : at_ first n (a ++ [c]) = { lo := size a + c.1.length, limit := n, start := width a, fin := width a + 2 * c.2.units, comp := lineOf first (a ++ [c]), line := lineAt first (a ++ [c]) } := by
  simp [at_, size_append, size_one, width_append, width_one]
theorem entry_pos {l : List Nat} {e : Ent} (he : entry l = some e) : 1 ≤ e.units ∧ 1 ≤ l.length := by
  obtain ⟨h, r, rfl, _, _, s⟩ := entry_shape he; rw [shape_units s]; simp
/-- What a table gives at one of its entries -/
theorem laid_at {m : Mem} {fuel : Nat} {first : Int} {done : Table} {c : List Nat × Ent} {rest : Table} (L : Laid m fuel first (done ++ c :: rest)) :
    entry c.1 = some c.2 ∧ Holds m (size done) c.1 ∧ c.1.length < fuel ∧ size (done ++ c :: rest) = size done + c.1.length + size rest ∧ (rest = [] ∨ 128 ≤ m (size done + c.1.length) ∧ m (size done + c.1.length) < 256) := by
  have hb : bytes (done ++ c :: rest) = bytes done ++ (c.1 ++ bytes rest) := by rw [bytes_append, bytes_cons]
  have h := L.mem; rw [hb] at h
  have h1 := (holds_append h).2; rw [Int.zero_add] at h1
  obtain ⟨h2, h3⟩ := holds_append h1
  have hr := L.rounds; rw [hb] at hr; simp only [List.length_append] at hr
  refine ⟨L.good c (by simp), h2, by omega, by simp [size, hb]; omega, ?_⟩
  cases rest with
  | nil => exact .inl rfl
  | cons d rest =>
    right
    obtain ⟨x, r, e, a, b, _⟩ := entry_shape (L.good d (by simp))
    rw [bytes_cons, e, List.cons_append] at h3
    rw [show size done = ((bytes done).length : Int) from rfl, (holds_cons h3).1]; exact ⟨a, b⟩
theorem advance_at {m : Mem} {fuel : Nat} {first : Int} {done : Table} {c : List Nat × Ent} {rest : Table} (L : Laid m fuel first (done ++ c :: rest)) :
    advance_ m fuel (at_ first (size (done ++ c :: rest)) done) = at_ first (size (done ++ c :: rest)) (done ++ [c]) := by
  obtain ⟨he, hm, hf, hs, hn⟩ := laid_at L
  obtain ⟨h, r, hr, h1, h2, s⟩ := entry_shape he
  have hm' := hm; rw [hr] at hm'
  have low := skip_low m (size (done ++ c :: rest)) fuel (size done + 1) r (shape_low s) (holds_cons hm').2 (by rw [hr] at hf; simp at hf; omega) (by rw [hs, hr]; have := size_nonneg rest; simp only [List.length_cons]; omega) (by
    rw [show size done + 1 + (r.length : Int) = size done + (c.1.length : Int) by rw [hr]; simp only [List.length_cons]; omega]
    rcases hn with rfl | hn
    · left; rw [hs]; simp [size, bytes]
    · exact .inr hn)
  rw [at_append]
  unfold advance_ at_
  simp only [low, lineDelta_entry he hm hf]
  rw [show nextDelta_ m _ = 2 * (c.2.units : Int) from nextDelta_entry (r := { lo := size done, limit := size (done ++ c :: rest), start := width done, fin := width done, comp := wrap (lineOf first done + c.2.delta), line := if noLine_ (m (size done)) = true then -1 else wrap (lineOf first done + c.2.delta) }) he hm]
  rw [lineAt_append, lineOf_append]
  simp only [entry_mark he hm, Range.mk.injEq, and_true, true_and]
  rw [hr]; simp only [List.length_cons]; omega
theorem retreat_at {m : Mem} {fuel : Nat} {first : Int} {done : Table} {c : List Nat × Ent} {rest : Table} (L : Laid m fuel first (done ++ c :: rest)) :
    (done ≠ [] → retreat_ m fuel (at_ first (size (done ++ c :: rest)) (done ++ [c])) = at_ first (size (done ++ c :: rest)) done) ∧
    (done = [] → retreat_ m fuel (at_ first (size (done ++ c :: rest)) (done ++ [c])) = { at_ first (size (done ++ c :: rest)) [] with line := if 248 ≤ m (-1) ∧ m (-1) < 256 then -1 else first }) := by
  obtain ⟨he, hm, hf, hs, hn⟩ := laid_at L
  have b := back_entry he hm hf
  constructor
  · intro nz
    obtain ⟨ds, d, rfl⟩ : ∃ ds d, done = ds ++ [d] := ⟨done.dropLast, done.getLast nz, (List.dropLast_concat_getLast nz).symm⟩
    have L' : Laid m fuel first (ds ++ d :: (c :: rest)) := by simpa using L
    obtain ⟨he', hm', hf', _, _⟩ := laid_at L'
    have wpos : width (ds ++ [d]) ≠ 0 := by rw [width_append, width_one]; have := width_nonneg ds; have := (entry_pos he').1; omega
    have sz : size (ds ++ [d]) = size ds + d.1.length := by rw [size_append, size_one]
    rw [at_append first _ (ds ++ [d]) c, at_append first _ ds d]
    unfold retreat_
    simp only [b, lineDelta_entry he hm hf, lineOf_back]
    rw [prevDelta_entry (r := { lo := size (ds ++ [d]), limit := size (ds ++ [d] ++ c :: rest), start := width (ds ++ [d]), fin := width (ds ++ [d]), comp := lineOf first (ds ++ [d]), line := lineAt first (ds ++ [d] ++ [c]) }) wpos he' (by simp only [sz]; rw [show size ds + (d.1.length : Int) - d.1.length = size ds by omega]; exact hm') hf']
    rw [lineAt_append first ds d]
    simp only [sz, entry_last he' hm', Range.mk.injEq, true_and, and_true]
    rw [width_append, width_one]; omega
  · rintro rfl
    rw [at_append]
    unfold retreat_
    simp only [b, lineDelta_entry he hm hf, lineOf_back]
    have z : size [] = 0 := rfl
    have w : width [] = 0 := rfl
    simp only [prevDelta_, z, w, at_, lineOf_nil L.int, if_true, noLine_iff, Range.mk.injEq, true_and, and_true]
    exact ⟨rfl, rfl⟩
theorem advanceLoc_at {m : Mem} {fuel : Nat} {first : Int} {done : Table} {c : List Nat × Ent} {rest : Table} (start line : Int) (L : Laid m fuel first (done ++ c :: rest)) :
    advanceLoc_ m fuel { at_ first (size (done ++ c :: rest)) done with start := start, line := line } = (at_ first (size (done ++ c :: rest)) (done ++ [c]), (placeAt first (done ++ [c])).2) := by
  obtain ⟨he, hm, hf, hs, hn⟩ := laid_at L
  obtain ⟨h, r, hr, h1, h2, s⟩ := entry_shape he
  rw [hr] at hm hf
  obtain ⟨hb, hm⟩ := holds_cons hm
  have hf : r.length < fuel := by simp at hf; omega
  have u := shape_units s
  obtain ⟨-, -, -, k1, k2, -⟩ := byte_facts h h2
  have pl : placeAt first (done ++ [c]) = match c.2.place with | none => (-1, ⟨-1, -1, -1⟩) | some p => (lineOf first (done ++ [c]), ⟨wrap (lineOf first (done ++ [c]) + p.more), p.column, p.endcolumn⟩) := by simp only [placeAt, List.getLast?_append, List.getLast?_singleton, Option.some_or]; cases c.2.place <;> rfl
  have wr : ∀ x, wrap (wrap x) = wrap x := by intro x; unfold wrap; omega
  have w0 : wrap (lineOf first done) = lineOf first done := by unfold lineOf wrap; omega
  rw [at_append, pl, lineAt_append, lineOf_append, hr]
  unfold advanceLoc_ readByte_ at_
  simp only [hb, k1, k2]
  cases s with
  | none k z d =>
    rw [k, d]; simp [z, w0]; omega
  | bare v k q d =>
    rw [k, d]; dsimp only
    rw [readSigned_num q hm hf]
    simp [wr]; omega
  | long v x y z l1 l2 l3 k q1 q2 q3 q4 d =>
    obtain ⟨x1, e1, _, _⟩ := num_split _ _ _ _ q1; obtain ⟨x2, e2, _, _⟩ := num_split _ _ _ _ q2
    obtain ⟨x3, e3, _, _⟩ := num_split _ _ _ _ q3
    have g1 := holds_rest e1 hm; have g2 := holds_rest e2 g1; have g3 := holds_rest e3 g2
    have n1 : r.length = x1.length + l1.length := by rw [e1]; simp
    have n2 : l1.length = x2.length + l2.length := by rw [e2]; simp
    have n3 : l2.length = x3.length + l3.length := by rw [e3]; simp
    rw [k, d]; dsimp only
    rw [readSigned_num q1 hm hf]; dsimp only
    rw [readVarint_num (r := { lo := size done + 1 + ((r.length : Int) - l1.length), limit := _, start := _, fin := _, comp := _, line := _ }) q2 g1 (by omega)]; dsimp only
    rw [readVarint_num (r := { lo := size done + 1 + ((r.length : Int) - l1.length) + ((l1.length : Int) - l2.length), limit := _, start := _, fin := _, comp := _, line := _ }) q3 g2 (by omega)]; dsimp only
    rw [readVarint_num (r := { lo := size done + 1 + ((r.length : Int) - l1.length) + ((l1.length : Int) - l2.length) + ((l2.length : Int) - l3.length), limit := _, start := _, fin := _, comp := _, line := _ }) q4 g3 (by omega)]
    simp; omega
  | line a b k k' z ha hb' d =>
    subst z
    obtain ⟨ma, hm⟩ := holds_cons hm
    obtain ⟨mb, _⟩ := holds_cons hm
    have : h / 8 % 16 = 10 ∨ h / 8 % 16 = 11 ∨ h / 8 % 16 = 12 := by omega
    rw [d]; rcases this with k | k | k <;> rw [k] <;> simp [ma, mb, wr, w0] <;> omega
  | short a k z ha d =>
    subst z
    have ma := (holds_cons hm).1
    obtain ⟨-, -, -, -, -, -, a1, a2⟩ := byte_facts a (by omega)
    have o : (h / 8 % 16) <<< 3 ||| a / 16 = h / 8 % 16 * 8 + a / 16 := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt (show a / 16 < 2 ^ 3 by omega), Nat.shiftLeft_eq]
    rw [d]
    generalize hk : h / 8 % 16 = x at *
    have : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 := by omega
    rcases this with q | q | q | q | q | q | q | q | q | q <;> subst q <;> simp only [ma, a1, a2, o] <;> simp [w0] <;> omega
end PyLean.CoreLibs.Lct
