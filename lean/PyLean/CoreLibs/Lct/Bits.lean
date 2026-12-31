import PyLean.CoreLibs.Lct.Laws

/-! Lct: the numbers and the bytes of an entry -/

namespace PyLean.CoreLibs.Lct

theorem byte_facts : ∀ b < 256, (b &&& 63 = b % 64) ∧ (b &&& 64 = 0 ↔ b % 128 < 64) ∧ (b &&& 128 = 0 ↔ b < 128) ∧ (b >>> 3 &&& 15 = b / 8 % 16) ∧ (b &&& 7 = b % 8) ∧ (b >>> 3 = b / 8) ∧ (b >>> 4 = b / 16) ∧ (b &&& 15 = b % 16) := by decide +kernel
theorem and63 (b : Nat) : b &&& 63 = b % 64 := Nat.and_two_pow_sub_one_eq_mod b 6
theorem and1 (b : Nat) : b &&& 1 = b % 2 := Nat.and_two_pow_sub_one_eq_mod b 1
theorem or_shift (val x i : Nat) (hi : i ≤ 32) (h : val < 2 ^ i) : val ||| x <<< i % 2 ^ 32 = val + x * 2 ^ i % 2 ^ 32 := by
  have e : x <<< i % 2 ^ 32 = (x % 2 ^ (32 - i)) <<< i := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have : 2 ^ 32 = 2 ^ (32 - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.mul_mod_mul_right]
  rw [e, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, ← e, Nat.shiftLeft_eq, Nat.add_comm]
theorem holds_cons {m : Mem} {p : Int} {b : Nat} {l : List Nat} (h : Holds m p (b :: l)) : m p = b ∧ Holds m (p + 1) l := by
  refine ⟨by have := h 0 (by simp); rw [List.getElem_cons_zero] at this; simpa using this, fun i k => ?_⟩
  have := h (i + 1) (by simpa using k)
  simp only [List.getElem_cons_succ] at this
  rw [← this]; congr 1; omega
theorem holds_append {m : Mem} {p : Int} {a b : List Nat} (h : Holds m p (a ++ b)) : Holds m p a ∧ Holds m (p + a.length) b := by
  refine ⟨fun i k => ?_, fun i k => ?_⟩
  · have := h i (by simp; omega); rw [this, List.getElem_append_left k]
  · have := h (a.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at this
    simp only [Nat.add_sub_cancel_left] at this
    rw [← this]; congr 1; omega
/-- The bytes that a number takes -/
theorem num_split : ∀ k l v r, num k l = some (v, r) → ∃ a, l = a ++ r ∧ a ≠ [] ∧ ∀ x ∈ a, x < 128
  | 0, _, _, _, h => by simp [num] at h
  | _ + 1, [], _, _, h => by simp [num] at h
  | k + 1, b :: l, v, r, h => by
    rw [num] at h
    by_cases h1 : 128 ≤ b
    · simp [h1] at h
    · rw [if_neg h1] at h
      by_cases h2 : b < 64
      · simp only [h2, if_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[b], rfl, by simp, by simp; omega⟩
      · rw [if_neg h2] at h
        cases q : num k l with
        | none => simp [q] at h
        | some p =>
          simp only [q, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl⟩ := h
          obtain ⟨a, e, -, g⟩ := num_split k l p.1 p.2 q
          refine ⟨b :: a, by rw [List.cons_append, ← e], by simp, ?_⟩
          intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · omega
          · exact g x hx
theorem scan_read (m : Mem) : ∀ f (r : Range) read val shift, scanLoop_ m f r.lo read val shift = (readLoop_ m f r read val shift).1
  | 0, _, _, _, _ => rfl
  | f + 1, r, read, val, shift => by
    simp only [scanLoop_, readLoop_, readByte_]
    split
    · exact scan_read m f { r with lo := r.lo + 1 } _ _ _
    · rfl
theorem readLoop_num (m : Mem) : ∀ k f (rg : Range) l v r read val shift, num k l = some (v, r) → Holds m rg.lo l → l.length ≤ f → val < 2 ^ (shift + 6) → shift + 6 * k ≤ 30 → read &&& 64 ≠ 0 →
    (readLoop_ m f rg read val shift).1 % 2 ^ 32 = (val + 2 ^ (shift + 6) * v) % 2 ^ 32 ∧ (readLoop_ m f rg read val shift).2 = { rg with lo := rg.lo + (l.length - r.length) }
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [num] at h
  | _ + 1, _, _, [], _, _, _, _, _, h, _, _, _, _, _ => by simp [num] at h
  | k + 1, 0, _, _ :: _, _, _, _, _, _, _, _, h, _, _, _ => by simp at h
  | k + 1, f + 1, rg, b :: l, v, r, read, val, shift, h, hm, hf, hv, hs, hr => by
    obtain ⟨hb, hl⟩ := holds_cons hm
    rw [num] at h
    by_cases h1 : 128 ≤ b
    · simp [h1] at h
    rw [if_neg h1] at h
    obtain ⟨f1, f2, -⟩ := byte_facts b (by omega)
    simp only [readLoop_, readByte_, hr, ne_eq, not_false_eq_true, if_true, hb]
    rw [or_shift _ _ _ (by omega) hv, f1]
    have hp : 2 ^ (shift + 6 + 6) = 64 * 2 ^ (shift + 6) := by rw [Nat.pow_add 2 (shift + 6) 6]; omega
    by_cases h2 : b < 64
    · simp only [h2, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have z : b &&& 64 = 0 := f2.2 (by omega)
      have e : ∀ x y, readLoop_ m f { rg with lo := rg.lo + 1 } b x y = (x, { rg with lo := rg.lo + 1 }) := by
        intro x y; cases f with
        | zero => rfl
        | succ f => simp [readLoop_, z]
      rw [e]
      refine ⟨?_, ?_⟩
      · rw [Nat.mod_eq_of_lt h2, Nat.mul_comm]; simp
      · simp only [List.length_cons, Range.mk.injEq, and_true]; omega
    · rw [if_neg h2] at h
      cases q : num k l with
      | none => simp [q] at h
      | some p =>
        simp only [q, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have nz : b &&& 64 ≠ 0 := fun c => by have := f2.1 c; omega
        have hk : 1 ≤ k := by cases k with | zero => simp [num] at q | succ k => omega
        have lt : val + b % 64 * 2 ^ (shift + 6) % 2 ^ 32 < 2 ^ (shift + 6 + 6) := by
          have a : b % 64 * 2 ^ (shift + 6) ≤ 63 * 2 ^ (shift + 6) := Nat.mul_le_mul_right _ (by omega)
          have := Nat.mod_le (b % 64 * 2 ^ (shift + 6)) (2 ^ 32)
          omega
        obtain ⟨i1, i2⟩ := readLoop_num m k f { rg with lo := rg.lo + 1 } l p.1 p.2 b (val + b % 64 * 2 ^ (shift + 6) % 2 ^ 32) (shift + 6) q hl (by simpa using hf) lt (by omega) nz
        refine ⟨?_, ?_⟩
        · rw [i1, hp]
          have e : 2 ^ (shift + 6) * (b - 64 + 64 * p.1) = b % 64 * 2 ^ (shift + 6) + 64 * 2 ^ (shift + 6) * p.1 := by
            rw [Nat.mul_add, show b - 64 = b % 64 by omega, Nat.mul_comm _ (b % 64), ← Nat.mul_assoc, Nat.mul_comm (2 ^ (shift + 6)) 64]
          rw [e]
          generalize b % 64 * 2 ^ (shift + 6) = A; generalize 64 * 2 ^ (shift + 6) * p.1 = B
          omega
        · rw [i2]; simp only [List.length_cons, Range.mk.injEq, and_true]; omega
theorem i32_congr {a b : Nat} (h : a % 2 ^ 32 = b % 2 ^ 32) : i32 a = i32 b := by unfold i32; rw [h]
theorem i32_back (a : Nat) : (i32 a % 2 ^ 32).toNat = a % 2 ^ 32 := by unfold i32; split <;> omega
theorem readVarint_num {m : Mem} {fuel : Nat} {r : Range} {l : List Nat} {v : Nat} {rest : List Nat} (h : num 6 l = some (v, rest)) (hm : Holds m r.lo l) (hf : l.length < fuel) :
    readVarint_ m fuel r = (i32 v, { r with lo := r.lo + (l.length - rest.length) }) := by
  cases l with
  | nil => simp [num] at h
  | cons b l =>
    obtain ⟨hb, hl⟩ := holds_cons hm
    rw [num] at h
    by_cases h1 : 128 ≤ b
    · simp [h1] at h
    rw [if_neg h1] at h
    obtain ⟨f1, f2, -⟩ := byte_facts b (by omega)
    unfold readVarint_ readByte_; simp only [hb, f1]
    by_cases h2 : b < 64
    · simp only [h2, if_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have z : b &&& 64 = 0 := f2.2 (by omega)
      cases fuel with
      | zero => simp at hf
      | succ f =>
        simp only [readLoop_, z, ne_eq, not_true_eq_false, if_false, Nat.mod_eq_of_lt h2, List.length_cons, Prod.mk.injEq, Range.mk.injEq, and_true, true_and]; omega
    · rw [if_neg h2] at h
      cases q : num 5 l with
      | none => simp [q] at h
      | some p =>
        simp only [q, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have nz : b &&& 64 ≠ 0 := fun c => by have := f2.1 c; omega
        obtain ⟨i1, i2⟩ := readLoop_num m 5 fuel { r with lo := r.lo + 1 } l p.1 p.2 b (b % 64) 0 q hl (by simp at hf; omega) (by omega) (by omega) nz
        rw [i2, i32_congr (i1.trans (show _ = (b - 64 + 64 * p.1) % 2 ^ 32 by omega))]
        simp only [List.length_cons, Prod.mk.injEq, Range.mk.injEq, and_true, true_and]; omega
theorem scanVarint_read (m : Mem) (fuel : Nat) (p : Int) : scanVarint_ m fuel p = (readVarint_ m fuel { lo := p, limit := 0, start := 0, fin := 0, comp := 0, line := 0 }).1 := by
  unfold scanVarint_ readVarint_ readByte_
  exact congrArg i32 (scan_read m fuel { lo := p + 1, limit := 0, start := 0, fin := 0, comp := 0, line := 0 } _ _ _)
theorem scanVarint_num {m : Mem} {fuel : Nat} {p : Int} {l : List Nat} {v : Nat} {rest : List Nat} (h : num 6 l = some (v, rest)) (hm : Holds m p l) (hf : l.length < fuel) : scanVarint_ m fuel p = i32 v := by
  rw [scanVarint_read, readVarint_num h (by exact hm) hf]
theorem sign_eq (v : Nat) : (if (i32 v % 2 ^ 32).toNat &&& 1 ≠ 0 then -(((i32 v % 2 ^ 32).toNat >>> 1 : Nat) : Int) else ((i32 v % 2 ^ 32).toNat >>> 1 : Nat)) = signed v := by
  rw [i32_back, and1]; unfold signed; rw [Nat.shiftRight_eq_div_pow, Nat.pow_one]
  by_cases h : v % 2 = 1
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]
theorem scanSigned_num {m : Mem} {fuel : Nat} {p : Int} {l : List Nat} {v : Nat} {rest : List Nat} (h : num 6 l = some (v, rest)) (hm : Holds m p l) (hf : l.length < fuel) : scanSigned_ m fuel p = signed v := by
  unfold scanSigned_; rw [scanVarint_num h hm hf]; exact sign_eq v
theorem readSigned_num {m : Mem} {fuel : Nat} {r : Range} {l : List Nat} {v : Nat} {rest : List Nat} (h : num 6 l = some (v, rest)) (hm : Holds m r.lo l) (hf : l.length < fuel) :
    readSigned_ m fuel r = (signed v, { r with lo := r.lo + (l.length - rest.length) }) := by
  unfold readSigned_; rw [readVarint_num h hm hf]; simp only [Prod.mk.injEq, and_true]; exact sign_eq v

/-- What an entry looks like: one of five shapes -/
inductive Shape (h : Nat) (l : List Nat) (e : Ent) : Prop
  | none : h / 8 % 16 = 15 → l = [] → e = ⟨h % 8 + 1, 0, .none⟩ → Shape h l e
  | long (d x c c' : Nat) (l1 l2 l3 : List Nat) : h / 8 % 16 = 14 → num 6 l = some (d, l1) → num 6 l1 = some (x, l2) → num 6 l2 = some (c, l3) → num 6 l3 = some (c', []) →
      e = ⟨h % 8 + 1, signed d, some ⟨i32 x, wrap (i32 c - 1), wrap (i32 c' - 1)⟩⟩ → Shape h l e
  | bare (d : Nat) : h / 8 % 16 = 13 → num 6 l = some (d, []) → e = ⟨h % 8 + 1, signed d, some ⟨0, -1, -1⟩⟩ → Shape h l e
  | line (a b : Nat) : 10 ≤ h / 8 % 16 → h / 8 % 16 ≤ 12 → l = [a, b] → a < 128 → b < 128 → e = ⟨h % 8 + 1, ((h / 8 % 16 : Nat) : Int) - 10, some ⟨0, a, b⟩⟩ → Shape h l e
  | short (a : Nat) : h / 8 % 16 < 10 → l = [a] → a < 128 → e = ⟨h % 8 + 1, 0, some ⟨0, ((h / 8 % 16 : Nat) : Int) * 8 + ((a / 16 : Nat) : Int), ((h / 8 % 16 : Nat) : Int) * 8 + ((a / 16 : Nat) : Int) + ((a % 16 : Nat) : Int)⟩⟩ → Shape h l e
theorem entry_shape {l : List Nat} {e : Ent} (q : entry l = some e) : ∃ h r, l = h :: r ∧ 128 ≤ h ∧ h < 256 ∧ Shape h r e := by
  cases l with
  | nil => simp [entry] at q
  | cons h r =>
    refine ⟨h, r, rfl, ?_⟩
    simp only [entry] at q
    by_cases h0 : h < 128 ∨ 256 ≤ h
    · simp [h0] at q
    rw [if_neg h0] at q
    refine ⟨by omega, by omega, ?_⟩
    by_cases k15 : h / 8 % 16 = 15
    · rw [if_pos k15] at q
      by_cases z : r = []
      · rw [if_pos z] at q; exact .none k15 z (Option.some.inj q).symm
      · rw [if_neg z] at q; cases q
    rw [if_neg k15] at q
    by_cases k14 : h / 8 % 16 = 14
    · rw [if_pos k14] at q
      cases q1 : num 6 r with
      | none => rw [q1] at q; cases q
      | some p1 =>
        obtain ⟨d, l1⟩ := p1; rw [q1] at q; dsimp only at q
        cases q2 : num 6 l1 with
        | none => rw [q2] at q; cases q
        | some p2 =>
          obtain ⟨x, l2⟩ := p2; rw [q2] at q; dsimp only at q
          cases q3 : num 6 l2 with
          | none => rw [q3] at q; cases q
          | some p3 =>
            obtain ⟨c, l3⟩ := p3; rw [q3] at q; dsimp only at q
            cases q4 : num 6 l3 with
            | none => rw [q4] at q; cases q
            | some p4 =>
              obtain ⟨c', l4⟩ := p4; rw [q4] at q
              cases l4 with
              | nil => exact .long d x c c' l1 l2 l3 k14 q1 q2 q3 q4 (Option.some.inj q).symm
              | cons => cases q
    rw [if_neg k14] at q
    by_cases k13 : h / 8 % 16 = 13
    · rw [if_pos k13] at q
      cases q1 : num 6 r with
      | none => rw [q1] at q; cases q
      | some p1 =>
        obtain ⟨d, l1⟩ := p1; rw [q1] at q
        cases l1 with
        | nil => exact .bare d k13 q1 (Option.some.inj q).symm
        | cons => cases q
    rw [if_neg k13] at q
    by_cases k10 : 10 ≤ h / 8 % 16
    · rw [if_pos k10] at q
      match r, q with
      | [a, b], q =>
        by_cases z : a < 128 ∧ b < 128
        · simp only [z, and_self, if_true] at q
          exact .line a b k10 (by omega) rfl z.1 z.2 (Option.some.inj q).symm
        · simp only [z, if_false] at q; cases q
    · rw [if_neg k10] at q
      match r, q with
      | [a], q =>
        by_cases z : a < 128
        · simp only [z, if_true] at q
          exact .short a (by omega) rfl z (Option.some.inj q).symm
        · simp only [z, if_false] at q; cases q
theorem shape_low {h : Nat} {l : List Nat} {e : Ent} (q : Shape h l e) : ∀ x ∈ l, x < 128 := by
  cases q with
  | none _ z _ => simp [z]
  | long d x c c' l1 l2 l3 _ a b c d _ =>
    obtain ⟨x1, rfl, _, g1⟩ := num_split _ _ _ _ a; obtain ⟨x2, rfl, _, g2⟩ := num_split _ _ _ _ b
    obtain ⟨x3, rfl, _, g3⟩ := num_split _ _ _ _ c; obtain ⟨x4, rfl, _, g4⟩ := num_split _ _ _ _ d
    intro x hx; simp only [List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h
    · exact g1 x h
    · exact g2 x h
    · exact g3 x h
    · exact g4 x h
  | bare d _ a _ =>
    obtain ⟨x1, rfl, _, g1⟩ := num_split _ _ _ _ a; intro x hx; simp only [List.append_nil] at hx; exact g1 x hx
  | line a b _ _ z ha hb _ => subst z; simp [ha, hb]
  | short a _ z ha _ => subst z; simp [ha]
theorem shape_units {h : Nat} {l : List Nat} {e : Ent} (q : Shape h l e) : e.units = h % 8 + 1 := by cases q <;> simp [*]
theorem shape_none {h : Nat} {l : List Nat} {e : Ent} (q : Shape h l e) : e.place = none ↔ h / 8 % 16 = 15 := by
  cases q with
  | none a _ b => simp [a, b]
  | long _ _ _ _ _ _ _ a _ _ _ _ b => simp [a, b]
  | bare _ a _ b => simp [a, b]
  | line _ _ _ a _ _ _ b => rw [b]; simp; omega
  | short _ a _ _ b => rw [b]; simp; omega
end PyLean.CoreLibs.Lct
