import PyLean.TextLibs.Spr.Model
import PyLean.TextLibs.Pun.Laws

/-! Lib/stringprep.py: what each function gives for every argument: the characters of each table are written as conditions on their number, category and direction. -/

namespace PyLean.TextLibs.Spr

set_option linter.unusedSimpArgs false

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pun (Ex Res typeE cut Law)

/-- lo ≤ c ≤ hi -/
def within (c lo hi : Nat) : Prop := lo ≤ c ∧ c ≤ hi
instance {c lo hi} : Decidable (within c lo hi) := by unfold within; infer_instance
/-- The functions that ask ord() only: which number an argument has, and the TypeError of one that has none. -/
def ByOrd (p : Nat → Prop) (a : Arg) (r : Res Bool) : Prop := match a with
  | .chr c => ∃ b : Bool, r = .ok b ∧ (b = true ↔ p c)
  | .bytes _ [c] => ∃ b : Bool, r = .ok b ∧ (b = true ↔ p c)
  | .text n => r = .error (lenE n)
  | .bytes _ b => r = .error (lenE b.length)
  | .other k => r = .error (typeE (cs "ord() expected string of length 1, but " ++ cut 200 k ++ cs " found"))
/-- The functions that ask category() or bidirectional() first, with the name fn: only a text of one character has an answer. -/
def ByChar (fn : T) (p : Nat → Prop) (a : Arg) (r : Res Bool) : Prop := match a with
  | .chr c => ∃ b : Bool, r = .ok b ∧ (b = true ↔ p c)
  | .text n => r = .error (typeE (fn ++ cs "(): argument must be a unicode character, not a string of length " ++ cs (toString n)))
  | .bytes arr _ => r = .error (typeE (fn ++ cs "() argument must be a unicode character, not " ++ bytesK arr))
  | .other k => r = .error (typeE (fn ++ cs "() argument must be a unicode character, not " ++ kind50 k))
theorem okB {r : Res Bool} {q : Bool} {P : Prop} (h : q = true ↔ P) : (∃ b : Bool, r = .ok b ∧ (b = true ↔ P)) ↔ r = .ok q := by
  constructor
  · rintro ⟨b, rfl, k⟩; congr 1; exact Bool.eq_iff_iff.2 (k.trans h.symm)
  · rintro rfl; exact ⟨q, rfl, h⟩

macro "spr" : tactic => `(tactic| (simp only [ByOrd, ByChar]; try split) <;> first
  | rfl
  | (simp only [bind, pure, Except.bind, Except.pure, ord, charOf, category, bidirectional, isSpace]; done)
  | (simp only [bind, pure, Except.bind, Except.pure, ord, charOf, category, bidirectional, isSpace]; first | rfl | (refine okB ?_; simp [within, List.mem_range'_1, List.mem_cons]; try omega)))

theorem inB1_law : Law (ByOrd fun c => c ∈ [173, 847, 6150, 6155, 6156, 6157, 8203, 8204, 8205, 8288, 65279] ∨ within c 65024 65039) inB1 := fun a r => by
  unfold inB1 b1Set; spr
theorem inC6_law : Law (ByOrd fun c => within c 65529 65533) inC6 := fun a r => by unfold inC6 c6Set; spr
theorem inC7_law : Law (ByOrd fun c => within c 12272 12283) inC7 := fun a r => by unfold inC7 c7Set; spr
theorem inC8_law : Law (ByOrd fun c => c ∈ [832, 833, 8206, 8207] ∨ within c 8234 8238 ∨ within c 8298 8303) inC8 := fun a r => by unfold inC8 c8Set; spr
theorem inC9_law : Law (ByOrd fun c => c = 917505 ∨ within c 917536 917631) inC9 := fun a r => by unfold inC9 c9Set; spr
theorem low16 (c : Nat) : c &&& 0xFFFF = c % 65536 := Nat.and_two_pow_sub_one_eq_mod c 16
/-- The characters that no standard will ever give away -/
def Never (c : Nat) : Prop := within c 0xFDD0 0xFDEF ∨ 0xFDD0 ≤ c ∧ (c % 65536 = 0xFFFE ∨ c % 65536 = 0xFFFF)
theorem inC4_law : Law (ByOrd Never) inC4 := fun a r => by
  unfold inC4 Never; simp only [ByOrd]; split
  all_goals simp only [bind, pure, Except.bind, Except.pure, ord]
  all_goals (split <;> (try split)) <;> (refine okB ?_; simp [within, low16]; omega)
theorem inC3_law (u : Ucd) : Law (ByChar (cs "category") fun c => u.cat c = cs "Co") (inC3 u) := fun a r => by unfold inC3; spr
theorem inC5_law (u : Ucd) : Law (ByChar (cs "category") fun c => u.cat c = cs "Cs") (inC5 u) := fun a r => by unfold inC5; spr
theorem inC11C12_law (u : Ucd) : Law (ByChar (cs "category") fun c => u.cat c = cs "Zs") (inC11C12 u) := fun a r => by unfold inC11C12; spr
theorem inC12_law (u : Ucd) : Law (ByChar (cs "category") fun c => u.cat c = cs "Zs" ∧ c ≠ 32) (inC12 u) := fun a r => by unfold inC12; spr
theorem inD1_law (u : Ucd) : Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "R" ∨ u.bidi c = cs "AL") (inD1 u) := fun a r => by unfold inD1; spr
theorem inD2_law (u : Ucd) : Law (ByChar (cs "bidirectional") fun c => u.bidi c = cs "L") (inD2 u) := fun a r => by unfold inD2; spr
def Specials (c : Nat) : Prop := c ∈ [1757, 1807, 6158, 8204, 8205, 8232, 8233, 65279] ∨ within c 8288 8291 ∨ within c 8298 8303 ∨ within c 65529 65532 ∨ within c 119155 119162
theorem specials_iff (c : Nat) : c ∈ c22Specials ↔ Specials c := by unfold c22Specials Specials; simp [within, List.mem_range'_1]; omega
theorem inC21C22_law (u : Ucd) : Law (ByChar (cs "category") fun c => u.cat c = cs "Cc" ∨ Specials c) (inC21C22 u) := fun a r => by
  unfold inC21C22; simp only [ByChar]; split
  all_goals simp only [bind, pure, Except.bind, Except.pure, ord, charOf, category]
  split <;> rename_i h <;> (refine okB ?_; simp [h, specials_iff])
theorem inA1_law (u : Ucd) : Law (ByChar (cs "category") fun c => u.cat c = cs "Cn" ∧ ¬within c 0xFDD0 0xFDEF ∧ c % 65536 ≠ 0xFFFE ∧ c % 65536 ≠ 0xFFFF) (inA1 u) := fun a r => by
  unfold inA1; simp only [ByChar]; split
  all_goals simp only [bind, pure, Except.bind, Except.pure, ord, charOf, category]
  split
  · rename_i h; refine okB ?_; simp [h]
  · rename_i h; split <;> (rename_i k; refine okB ?_; simp [within, low16, Classical.not_not.1 h]; omega)
/-- in_table_c11(): only the text " " is equal to " ", and no argument is an error. -/
def C11At (a : Arg) (r : Res Bool) : Prop := ∃ b : Bool, r = .ok b ∧ (b = true ↔ a = .chr 32)
theorem inC11_law : Law C11At inC11 := fun a r => okB (by simp [isSpace])
/-- in_table_c21(): a byte from 128 on is not in it, and one below 128 is the TypeError of category(). -/
def C21At (u : Ucd) (a : Arg) (r : Res Bool) : Prop := match a with
  | .bytes arr [c] => (c < 128 → r = .error (typeE (cs "category" ++ (cs "() argument must be a unicode character, not " ++ bytesK arr)))) ∧ (128 ≤ c → r = .ok false)
  | a => ByOrd (fun c => c < 128 ∧ u.cat c = cs "Cc") a r
theorem inC21_law (u : Ucd) : Law (C21At u) (inC21 u) := fun a r => by
  unfold inC21 C21At; split
  · simp only [bind, pure, Except.bind, Except.pure, ord, charOf, category]; split <;> rename_i h
    · have g : ¬128 ≤ ‹Nat› := by omega
      simp [h, g]
    · have g : 128 ≤ ‹Nat› := by omega
      simp [h, g]
  · rename_i n; simp only [ByOrd]; split
    · simp only [bind, pure, Except.bind, Except.pure, ord, charOf, category]; split <;> rename_i h <;> (refine okB ?_; simp [h])
    · exact absurd rfl (n _ _)
    all_goals simp only [bind, pure, Except.bind, Except.pure, ord]
/-- in_table_c22(): a byte below 128 is not in it, and one from 128 on is the TypeError of category(). -/
def C22At (u : Ucd) (a : Arg) (r : Res Bool) : Prop := match a with
  | .bytes arr [c] => (c < 128 → r = .ok false) ∧ (128 ≤ c → r = .error (typeE (cs "category" ++ (cs "() argument must be a unicode character, not " ++ bytesK arr))))
  | a => ByOrd (fun c => 128 ≤ c ∧ (u.cat c = cs "Cc" ∨ Specials c)) a r
theorem inC22_law (u : Ucd) : Law (C22At u) (inC22 u) := fun a r => by
  unfold inC22 C22At; split
  · simp only [bind, pure, Except.bind, Except.pure, ord, charOf, category]; split <;> rename_i h
    · have g : ¬128 ≤ ‹Nat› := by omega
      simp [h, g]
    · have g : 128 ≤ ‹Nat› := by omega
      simp [h, g]
  · rename_i n; simp only [ByOrd]; split
    · simp only [bind, pure, Except.bind, Except.pure, ord, charOf, category]; split <;> rename_i h
      · refine okB ?_; simp [h]; intro; omega
      · split <;> rename_i k <;> (refine okB ?_; simp [h, k, specials_iff]; try omega)
    · exact absurd rfl (n _ _)
    all_goals simp only [bind, pure, Except.bind, Except.pure, ord]

/-! ### The two mappings -/
/-- map_table_b3() of an argument that has the number c: the text of the table, and else the argument in small letters -/
def B3At (a : Arg) (r : Res Out) : Prop := match a with
  | .chr c => (∀ t, b3Exceptions.lookup c = some t → r = .ok (.text t)) ∧ (b3Exceptions.lookup c = none → r = .ok (.text (UnicodeObj.toLowerFull c)))
  | .bytes arr [c] => (∀ t, b3Exceptions.lookup c = some t → r = .ok (.text t)) ∧ (b3Exceptions.lookup c = none → r = .ok (.bytes arr [if 65 ≤ c ∧ c ≤ 90 then c + 32 else c]))
  | .text n => r = .error (lenE n)
  | .bytes _ b => r = .error (lenE b.length)
  | .other k => r = .error (typeE (cs "ord() expected string of length 1, but " ++ cut 200 k ++ cs " found"))
theorem mapB3_law : Law B3At mapB3 := fun a r => by
  unfold mapB3 B3At; split <;> simp only [bind, pure, Except.bind, Except.pure, ord]
  all_goals generalize b3Exceptions.lookup _ = q; cases q <;> simp [lower, lowerB]
/-- map_table_b2(): al is what map_table_b3() gives. Its NFKC is b; each character of b goes through map_table_b3(), and c is the NFKC of this. The answer is c when it is not b, and else al, which is not normalized. -/
def B2At (u : Ucd) (a : Arg) (r : Res Out) : Prop := ∃ q, B3At a q ∧ match q with
  | .error e => r = .error e
  | .ok (.bytes arr _) => r = .error (typeE (cs "normalize() argument 2 must be str, not " ++ bytesK arr))
  | .ok (.text al) => ∃ l : List T, l.length = (u.nfkc al).length ∧ (∀ (i c : Nat) (t : T), (u.nfkc al)[i]? = some c → l[i]? = some t → B3At (.chr c) (.ok (.text t))) ∧
      (u.nfkc l.flatten ≠ u.nfkc al → r = .ok (.text (u.nfkc l.flatten))) ∧ (u.nfkc l.flatten = u.nfkc al → r = .ok (.text al))
theorem b3_at (c : Nat) (t : T) : B3At (.chr c) (.ok (.text t)) ↔ t = b3 c := by
  rw [mapB3_law]; unfold mapB3 b3; simp only [bind, pure, Except.bind, Except.pure, ord]; split <;> rename_i h <;> simp [h, lower]
theorem b3_all {b : T} {l : List T} : (l.length = b.length ∧ ∀ (i c : Nat) (t : T), b[i]? = some c → l[i]? = some t → B3At (.chr c) (.ok (.text t))) ↔ l = b.map b3 := by
  constructor
  · rintro ⟨n, h⟩; refine List.ext_getElem (by simp [n]) fun i h1 h2 => ?_
    rw [List.getElem_map]; exact (b3_at _ _).1 (h i _ _ (List.getElem?_eq_getElem (n ▸ h1)) (List.getElem?_eq_getElem h1))
  · rintro rfl; refine ⟨by simp, fun i c t h k => ?_⟩; rw [List.getElem?_map, h] at k; exact (b3_at _ _).2 (Option.some.inj k).symm
theorem mapB2_law (u : Ucd) : Law (B2At u) (mapB2 u) := fun a r => by
  unfold B2At mapB2; simp only [bind, pure, Except.bind, Except.pure]
  constructor
  · rintro ⟨q, h, k⟩; rw [← (mapB3_law a q).1 h]; split at k
    · exact k
    · exact k
    · obtain ⟨l, n, h, k1, k2⟩ := k; have e := b3_all.1 ⟨n, h⟩; subst e; simp only [b2]; split <;> rename_i g
      · exact k1 (Ne.symm g)
      · exact k2 (Classical.not_not.1 g).symm
  · intro h; refine ⟨_, (mapB3_law a _).2 rfl, ?_⟩; split <;> rename_i g <;> rw [g] at h
    · exact h
    · exact h
    · have e := b3_all.2 (rfl : (u.nfkc ‹T›).map b3 = _); refine ⟨_, e.1, e.2, fun k => ?_, fun k => ?_⟩ <;> rw [h] <;> simp only [b2]
      · rw [if_pos (Ne.symm k)]
      · rw [if_neg (by simp [k])]

end PyLean.TextLibs.Spr
