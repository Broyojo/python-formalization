import PyLean.CoreLibs.Lct.Walk

/-! Lct: the functions as they are written have the laws. -/

namespace PyLean.CoreLibs.Lct

theorem writeVarint_groups : ∀ k v, v < 64 ^ (k + 1) → writeVarint_ k v = groups v
  | 0, v, h => by
    have h : v < 64 := by simpa using h
    unfold writeVarint_ groups; rw [dif_pos h, Nat.mod_eq_of_lt (by omega)]
  | k + 1, v, h => by
    unfold writeVarint_ groups
    by_cases g : v < 64
    · rw [dif_pos g, if_neg (by omega), Nat.mod_eq_of_lt (by omega)]
    · have a : ∀ x < 64, 64 ||| x = 64 + x := by decide +kernel
      rw [dif_neg g, if_pos (by omega), and63, a _ (Nat.mod_lt _ (by omega)), Nat.shiftRight_eq_div_pow]
      rw [writeVarint_groups k (v / 2 ^ 6) (by rw [Nat.pow_succ] at h; omega)]
theorem shape_delta {h : Nat} {l : List Nat} {e : Ent} (q : Shape h l e) : e.delta.natAbs < 2 ^ 31 := by
  have a : ∀ v, (signed v).natAbs < 2 ^ 31 := by intro v; unfold signed; split <;> omega
  cases q with
  | none _ _ d => rw [d]; dsimp only; omega
  | long _ _ _ _ _ _ _ _ _ _ _ _ d => rw [d]; exact a _
  | bare _ _ _ d => rw [d]; exact a _
  | line _ _ _ _ _ _ _ d => rw [d]; dsimp only; omega
  | short _ _ _ _ d => rw [d]; dsimp only; omega
theorem writeSigned_groups {d : Int} (h : d.natAbs < 2 ^ 31) : writeSigned_ d = groups (if d < 0 then 2 * d.natAbs + 1 else 2 * d.natAbs) := by
  have e : (if d < 0 then ((-d).toNat % 2 ^ 32) <<< 1 % 2 ^ 32 ||| 1 else d.toNat <<< 1 % 2 ^ 32) = if d < 0 then 2 * d.natAbs + 1 else 2 * d.natAbs := by
    split
    · have a : ((-d).toNat % 2 ^ 32) <<< 1 % 2 ^ 32 = d.natAbs <<< 1 := by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; omega
      rw [a, ← Nat.shiftLeft_add_eq_or_of_lt (show 1 < 2 ^ 1 by decide), Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega
  unfold writeSigned_; rw [e]
  exact writeVarint_groups 6 _ (by split <;> omega)
theorem removeLoop_at {m : Mem} {fuel : Nat} {first : Int} : ∀ (rest done : Table) f out, Laid m fuel first (done ++ rest) → rest.length < f → removeLoop_ m fuel (size (done ++ rest)) f (size done) out = out ++ rest.flatMap bare
  | _, _, 0, _, _, h => by omega
  | [], done, f + 1, out, _, _ => by unfold removeLoop_; rw [if_neg (by simp)]; simp
  | c :: rest, done, f + 1, out, L, hf => by
    obtain ⟨he, hm, hl, hs, hn⟩ := laid_at L
    obtain ⟨h, r, hr, h1, h2, s⟩ := entry_shape he
    have hm' := hm; rw [hr] at hm'
    have sn := size_nonneg rest
    have low := skip_low m (size (done ++ c :: rest)) fuel (size done + 1) r (shape_low s) (holds_cons hm').2 (by rw [hr] at hl; simp at hl; omega) (by rw [hs, hr]; simp only [List.length_cons]; omega) (by
      rw [show size done + 1 + (r.length : Int) = size done + (c.1.length : Int) by rw [hr]; simp only [List.length_cons]; omega]
      rcases hn with rfl | hn
      · left; rw [hs]; simp [size, bytes]
      · exact .inr hn)
    have e : size done + 1 + (r.length : Int) = size (done ++ [c]) := by rw [size_append, size_one, hr]; simp only [List.length_cons]; omega
    have q : done ++ c :: rest = done ++ [c] ++ rest := by simp
    obtain ⟨-, -, -, k1, k2, -⟩ := byte_facts h h2
    unfold removeLoop_
    rw [if_pos (by rw [hs, hr]; simp only [List.length_cons]; omega), low, e]
    dsimp only
    rw [q, removeLoop_at rest (done ++ [c]) f _ (q ▸ L) (by simpa using hf)]
    rw [(holds_cons hm').1, k1, k2, lineDelta_entry he hm hl, List.flatMap_cons]
    have st : ∀ u < 8, writeStart_ 13 (u + 1) = 232 + u := by decide
    unfold bare
    by_cases z : h / 8 % 16 = 15
    · rw [if_pos z, if_pos ((shape_none s).2 z), hr]
      have : r = [] := by
        cases s with
        | none _ g _ => exact g
        | long _ _ _ _ _ _ _ g _ => omega
        | bare _ g _ => omega
        | line _ _ _ g _ => omega
        | short _ g _ => omega
      rw [this]; simp
    · rw [if_neg z, if_neg (fun g => z ((shape_none s).1 g)), st _ (Nat.mod_lt _ (by omega)), writeSigned_groups (shape_delta s), shape_units s]; simp
theorem placeAt_append (first : Int) (d : Table) (c : List Nat × Ent) : (placeAt first (d ++ [c])).1 = (at_ first 0 (d ++ [c])).line := placeAt_line first _
theorem isLine_check {fuel : Nat} {c : Code} {t : Table} {a : Int} (h : Has c fuel t) : IsLine c.first t a (check_ c.mem fuel a (codeRange_ c).2).1 := by
  obtain ⟨L, hl⟩ := h
  have e : (codeRange_ c).2 = at_ c.first (size t) [] := by rw [at_nil L.int]; simp [codeRange_, size, hl]
  obtain ⟨-, c2, c3⟩ := check_at (a := a) L (show t = [] ++ t from rfl)
  rw [e]
  refine ⟨fun done d rest q h1 h2 => by rw [c2 done d rest q h1 h2], fun h => ?_⟩
  rw [c3 (by have := width_nonneg t; omega) h]
theorem addr2Location_at {fuel : Nat} {c : Code} {t done rest : Table} {e : List Nat × Ent} {a : Int} (h : Has c fuel t) (h0 : 0 ≤ a) (q : t = done ++ e :: rest) (k : (check_ c.mem fuel a (codeRange_ c).2).2 = at_ c.first (size t) (done ++ [e])) : addr2Location_ fuel c a = placeAt c.first (done ++ [e]) := by
  obtain ⟨L, hl⟩ := h
  unfold addr2Location_; rw [if_neg (by omega), k]
  subst q
  have r : ∃ line, retreat_ c.mem fuel (at_ c.first (size (done ++ e :: rest)) (done ++ [e])) = { at_ c.first (size (done ++ e :: rest)) done with start := (at_ c.first (size (done ++ e :: rest)) done).start, line := line } := by
    rcases Classical.em (done = []) with rfl | nz
    · exact ⟨_, (retreat_at L).2 rfl⟩
    · exact ⟨(at_ c.first (size (done ++ e :: rest)) done).line, (retreat_at L).1 nz⟩
  obtain ⟨line, r⟩ := r
  dsimp only
  rw [r]
  have z := advanceLoc_at (at_ c.first (size (done ++ e :: rest)) done).start line L
  dsimp only at z ⊢
  rw [z]
  exact Prod.ext (placeAt_line _ _).symm rfl

theorem law : Law fns where
  scanVarint _ _ _ _ _ _ h hm hf := scanVarint_num h hm hf
  scanSigned _ _ _ _ _ _ h hm hf := scanSigned_num h hm hf
  lineDelta _ _ _ _ _ h hm hf := lineDelta_entry h hm hf
  removeColumns m fuel first t L := (removeLoop_at t [] fuel [] L (laid_len L)).trans (List.nil_append _)
  initRange _ _ := rfl
  noLine := noLine_iff
  atEnd _ := by show decide _ = true ↔ _; rw [decide_eq_true_eq]
  nextDelta _ _ _ _ h hm := nextDelta_entry h hm
  prevDelta _ _ _ := ⟨fun h => if_pos h, fun _ _ z h hm hf => prevDelta_entry z h hm hf⟩
  readByte _ _ := rfl
  readVarint _ _ _ _ _ _ h hm hf := readVarint_num h hm hf
  readSigned _ _ _ _ _ _ h hm hf := readSigned_num h hm hf
  retreat _ _ _ _ _ _ L := retreat_at L
  advance _ _ _ _ _ _ L := advance_at L
  advanceLoc _ _ _ _ _ _ s l L := advanceLoc_at s l L
  previous _ _ _ _ _ L := previous_at L
  next _ _ _ _ _ L := next_at L
  check _ _ _ _ _ _ _ L e := check_at L e
  codeRange _ := rfl
  addr2Line fuel c t a h := by
    refine ⟨fun g => if_pos g, fun g g0 e => ?_, fun g0 e => ?_⟩
    · show addr2Line_ fuel c a = _; unfold addr2Line_; rw [if_neg (by omega), e]
    · show IsLine _ _ _ (addr2Line_ fuel c a); unfold addr2Line_; rw [if_neg (by omega), e]; exact isLine_check h
  safeAddr2Line fuel c t a h := by
    refine ⟨fun g => if_pos g, fun g g0 e => ?_, fun g0 e => ⟨fun g => ?_, fun g => ?_⟩⟩
    · show safeAddr2Line_ fuel c a = _; unfold safeAddr2Line_; rw [if_neg (by omega), e]
    · show safeAddr2Line_ fuel c a = _; unfold safeAddr2Line_; rw [if_neg (by omega), e]; exact if_pos (by omega)
    · show IsLine _ _ _ (safeAddr2Line_ fuel c a); unfold safeAddr2Line_; rw [if_neg (by omega), e]; dsimp only; rw [if_neg (by omega)]; exact isLine_check h
  addr2Location fuel c t a h := by
    have q : (codeRange_ c).2 = at_ c.first (size t) [] := by rw [at_nil h.1.int]; simp [codeRange_, size, h.2]
    obtain ⟨-, c2, c3⟩ := check_at (a := a) h.1 (show t = [] ++ t from rfl)
    rw [← q] at c2 c3
    refine ⟨fun g => if_pos g, fun done e rest x h1 h2 => ?_, fun g0 nz g => ?_⟩
    · exact addr2Location_at h (by have := width_nonneg done; omega) x (by rw [c2 done e rest x h1 h2])
    · have x : t = t.dropLast ++ [t.getLast nz] := (List.dropLast_concat_getLast nz).symm
      have := addr2Location_at (rest := []) h g0 x (by rw [c3 g0 g, ← x])
      rw [← x] at this; exact this
  offset _ := rfl
  newLines _ := rfl
  lineNext _ _ _ j h := lineNext_all j h
  newPositions _ := rfl
  posNext _ _ _ j h := posNext_all j h
  linesIterator _ _ := rfl
  branchesIterator _ _ _ _ := rfl
/-- What is left without the columns is a table again: each entry has its units and its step, and the end line is the line. -/
theorem num_groups : ∀ k v, v < 64 ^ (k + 1) → num (k + 1) (groups v) = some (v, [])
  | 0, v, h => by
    have h : v < 64 := by simpa using h
    unfold groups; rw [dif_pos h, num, if_neg (by omega), if_pos h]
  | k + 1, v, h => by
    unfold groups
    by_cases g : v < 64
    · rw [dif_pos g, num, if_neg (by omega), if_pos g]
    · rw [dif_neg g, num, if_neg (by omega), if_neg (by omega), num_groups k (v / 64) (by rw [Nat.pow_succ] at h; omega)]
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]; omega
theorem bare_entry {c : List Nat × Ent} (h : entry c.1 = some c.2) : entry (bare c) = some { c.2 with place := c.2.place.map fun _ => ⟨0, -1, -1⟩ } := by
  obtain ⟨x, r, hr, h1, h2, s⟩ := entry_shape h
  have d := shape_delta s; have u := shape_units s
  unfold bare
  cases p : c.2.place with
  | none => rw [if_pos rfl, h]; cases q : c.2; simp [q] at p; simp [p]
  | some y =>
    rw [if_neg (show ¬(some y = none) by simp)]
    have k : (232 + (c.2.units - 1)) / 8 % 16 = 13 := by omega
    unfold entry; dsimp only
    rw [if_neg (show ¬(232 + (c.2.units - 1) < 128 ∨ 256 ≤ 232 + (c.2.units - 1)) by omega)]
    simp only [k]
    rw [num_groups 5 _ (by split <;> omega)]
    simp only [show ¬(13 = 15) by decide, show ¬(13 = 14) by decide, if_false, if_true, Option.map_some, Option.some.injEq, Ent.mk.injEq, and_true]
    refine ⟨by omega, ?_⟩
    unfold signed; split <;> split <;> omega
end PyLean.CoreLibs.Lct
