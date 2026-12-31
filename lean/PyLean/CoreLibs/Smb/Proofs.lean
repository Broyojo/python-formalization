import PyLean.CoreLibs.Smb.Laws
import PyLean.CoreLibs.Gkw.Proofs

/-! The laws hold for the functions as they are written. -/

namespace PyLean.CoreLibs.Smb

open PyLean.Binary64 (F64)
open PyLean.CoreLibs.Gta (T B St Exc Op Call Num cs b8 utf8)
open PyLean.CoreLibs.Gkw (call_iff)

variable {O S : Type}

/-! ### Bytes -/

theorem bytes_len : ∀ (k : Nat) (n : Int), (bytes k n).length = k := by
  intro k; induction k with
  | zero => intro n; rfl
  | succ k ih => intro n; simp [bytes, ih]
theorem bytes_get : ∀ (k i : Nat) (n : Int), i < k → ((bytes k n).getD i 0 : Int) = n / 256 ^ i % 256 := by
  intro k; induction k with
  | zero => intro i n h; omega
  | succ k ih =>
    intro i n h
    cases i with
    | zero => simp [bytes]; omega
    | succ i =>
      rw [show bytes (k + 1) n = (n % 256).toNat :: bytes k (n / 256) from rfl, List.getD_cons_succ, ih i _ (by omega), Int.ediv_ediv_of_nonneg (by omega), Int.pow_succ, Int.mul_comm]
theorem is_iff (b : B) (k : Nat) (n : Int) : Is b k n ↔ b = bytes k n := by
  constructor
  · intro h
    refine List.ext_getElem (by rw [h.1, bytes_len]) fun i h1 h2 => ?_
    have a := h.2 i (by rw [← h.1]; exact h1)
    have c := bytes_get k i n (by rw [← h.1]; exact h1)
    rw [← c] at a
    simpa [List.getD_eq_getElem?_getD, h1, h2] using Int.ofNat.inj a
  · rintro rfl; exact ⟨bytes_len k n, fun i h => bytes_get k i n h⟩
theorem little_lt : ∀ (b : B), (∀ x ∈ b, x < 256) → little b < 256 ^ b.length := by
  intro b; induction b with
  | nil => intro _; simp [little]
  | cons x b ih =>
    intro h
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have := h x (List.mem_cons_self ..)
    simp only [little, List.length_cons, Nat.pow_succ]; omega
theorem little_get : ∀ (b : B), (∀ x ∈ b, x < 256) → ∀ i, i < b.length → b.getD i 0 = little b / 256 ^ i % 256 := by
  intro b; induction b with
  | nil => intro _ i h; simp at h
  | cons x b ih =>
    intro h i hi
    have hx := h x (List.mem_cons_self ..)
    cases i with
    | zero => simp [little]; omega
    | succ i =>
      have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) i (by simpa using hi)
      rw [List.getD_cons_succ, this, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      congr 2; simp [little]; omega
theorem shift (u : Int) (k i : Nat) (h : i < k) : (u - 256 ^ k) / 256 ^ i % 256 = u / 256 ^ i % 256 := by
  obtain ⟨d, rfl⟩ : ∃ d, k = i + (1 + d) := ⟨k - i - 1, by omega⟩
  have : u - 256 ^ (i + (1 + d)) = u + 256 ^ i * (-(256 * 256 ^ d)) := by rw [Int.pow_add, Int.pow_add, Int.mul_neg, Int.sub_eq_add_neg, show (256 : Int) ^ 1 = 256 from rfl]
  rw [this, Int.add_mul_ediv_left _ _ (Int.ne_of_gt (Int.pow_pos (by omega)))]
  omega
theorem unsigned_is (b : B) (h : ∀ x ∈ b, x < 256) : Is b b.length (little b) := ⟨rfl, fun i hi => by rw [little_get b h i hi]; rw [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow]; rfl⟩
theorem signed_is (b : B) (h : ∀ x ∈ b, x < 256) : Is b b.length (signed b.length (little b)) := by
  refine ⟨rfl, fun i hi => ?_⟩
  have := (unsigned_is b h).2 i hi
  unfold signed; split
  · rw [show (2 : Int) ^ (8 * b.length) = 256 ^ b.length by rw [Int.pow_mul]; rfl, shift _ _ _ hi]; exact this
  · exact this

/-! ### The object -/

theorem raw_put (s : St O S) (b : B) : raw (s.put 0 (.room b)) = b := by simp [raw, St.get, St.put]
theorem poke_store (p : Nat) (b : B) (s s' : St O S) (h : p + b.length ≤ (raw s).length) (q : Poke p b s s') : s' = store s p b := by
  obtain ⟨h1, h2, h3⟩ := q
  rw [h1]; unfold store; congr 2
  refine List.ext_getElem (by simp; omega) fun i h4 h5 => ?_
  have := h3 i (by omega)
  simp only [List.getD_eq_getElem?_getD, h4, List.getElem?_eq_getElem, Option.getD_some] at this
  rw [this]
  rw [List.getElem_append]
  by_cases a : i < p
  · rw [if_neg (by omega), dif_pos (by simp; omega), List.getElem_append_left (by simp; omega)]
    simp [show i < (raw s).length by omega]
  · by_cases c : i < p + b.length
    · rw [if_pos (by omega), dif_pos (by simp; omega), List.getElem_append, dif_neg (by simp; omega)]
      have : i - p < b.length := by omega
      simp [this, Nat.min_eq_left (show p ≤ (raw s).length by omega)]
    · rw [if_neg (by omega), dif_neg (by simp; omega)]
      simp [show i < (raw s).length by omega, Nat.min_eq_left (show p ≤ (raw s).length by omega)]
      congr 1; omega
/-- store() is what Poke says. -/
theorem store_poke (p : Nat) (b : B) (s : St O S) (h : p + b.length ≤ (raw s).length) : Poke p b s (store s p b) := by
  have e : raw (store s p b) = (raw s).take p ++ b ++ (raw s).drop (p + b.length) := raw_put s _
  refine ⟨by rw [e]; rfl, by rw [e]; simp; omega, fun i hi => ?_⟩
  rw [e]
  simp only [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append, List.length_take, Nat.min_eq_left (show p ≤ (raw s).length by omega)]
  by_cases a : i < p
  · rw [if_pos a, if_neg (by omega), List.getElem?_take, if_pos a]
  · by_cases c : i < p + b.length
    · rw [if_neg a, if_pos (by omega), if_pos (by omega)]
    · rw [if_neg a, if_neg (by omega), if_neg (by omega), List.getElem?_drop]; congr 2; omega
theorem write_of (p k : Nat) (n : Int) (s : St O S) (K : St O S → Prop) (q : K (store s p (bytes k n))) : Write p k n s K := by
  intro h b s' h1 h2
  rw [is_iff] at h1; subst h1
  rw [poke_store p _ s s' (by rw [bytes_len]; exact h) h2]; exact q
theorem and_pow (n k : Nat) : (n &&& 2 ^ k ≠ 0) ↔ n.testBit k = true := by
  have : n &&& 2 ^ k = if n.testBit k = true then 2 ^ k else 0 := Nat.eq_of_testBit_eq fun i => by
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h : k = i
    · subst h; cases n.testBit k <;> simp [Nat.testBit_two_pow]
    · cases n.testBit k <;> simp [h, Nat.testBit_two_pow]
  rw [this]; have := Nat.two_pow_pos k
  cases n.testBit k <;> simp
theorem bit3 (n : Nat) : (n &&& 8 ≠ 0) ↔ n.testBit 3 = true := and_pow n 3
theorem bit4 (n : Nat) : (n &&& 16 ≠ 0) ↔ n.testBit 4 = true := and_pow n 4
theorem bit0 (n : Nat) : (n &&& 1 ≠ 0) ↔ n.testBit 0 = true := and_pow n 0
theorem place_eq (ob : Ob O) (m : Member) : Place ob m (getOffset_ ob m) := by
  unfold getOffset_ Place
  simp only [bit4]
  refine ⟨fun h => by simp [h], fun h => ?_⟩
  rw [if_pos h]; omega
theorem place_only (ob : Ob O) (m : Member) (p : Nat) (h : Place ob m p) : getOffset_ ob m = p := by
  have := place_eq ob m
  unfold Place at h this
  cases q : m.flags.testBit 4 with
  | false => rw [h.1 q, this.1 q]
  | true => have a := h.2 q; have b := this.2 q; omega
section
variable (W : World O S) (ob : Ob O) (m : Member)
theorem field_len (p k : Nat) (s : St O S) (hk : p + k ≤ (raw s).length) (hb : ∀ b ∈ raw s, b < 256) : (field p k s).length = k ∧ ∀ x ∈ field p k s, x < 256 := by
  refine ⟨by simp [field]; omega, fun x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩
theorem sint_ok (p k : Nat) (hk : k ∈ [1, 2, 4, 8]) (s : St O S) (hl : p + k ≤ (raw s).length) (hb : ∀ b ∈ raw s, b < 256) : -(2 ^ (8 * k - 1)) ≤ signed k (little (field p k s)) ∧ signed k (little (field p k s)) ≤ 2 ^ (8 * k - 1) - 1 ∧ Is (field p k s) k (signed k (little (field p k s))) := by
  have hf := field_len p k s hl hb
  have a := signed_is _ hf.2; have b := little_lt _ hf.2
  rw [hf.1] at a b
  refine ⟨?_, ?_, a⟩ <;> unfold signed <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hk <;> rcases hk with rfl | rfl | rfl | rfl <;> split <;> simp_all <;> omega
theorem uint_ok (p k : Nat) (hk : k ∈ [1, 2, 4, 8]) (s : St O S) (hl : p + k ≤ (raw s).length) (hb : ∀ b ∈ raw s, b < 256) : (0 : Int) ≤ little (field p k s) ∧ (little (field p k s) : Int) ≤ 2 ^ (8 * k) - 1 ∧ Is (field p k s) k (little (field p k s)) := by
  have hf := field_len p k s hl hb
  have a := unsigned_is _ hf.2; have b := little_lt _ hf.2
  rw [hf.1] at a b
  refine ⟨by omega, ?_, a⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl <;> simp_all <;> omega
theorem object_eq (p : Nat) (s : St O S) : (pointer p s = 0 → memberGetObject_ W ob m p s = (none, s.format "AttributeError" (cs "'" ++ W.fullName ob.self s ++ cs "' object has no attribute '" ++ m.name ++ cs "'"))) ∧
    (pointer p s ≠ 0 → memberGetObject_ W ob m p s = (some (W.obj (pointer p s)), s)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h : little (load s p 8) = 0 := h
    unfold memberGetObject_; rw [h]; rfl
  · have h : ¬little (load s p 8) = 0 := h
    unfold memberGetObject_; simp only [h, if_false]; rfl
theorem one : ∀ c, c < 256 → (c < 128 → strict [c] = some [Char.ofNat c]) ∧ (128 ≤ c → strict [c] = none) := by decide +kernel
theorem from_law (b : B) (s : St O S) : (∀ t, strict b = some t → fromString b s = (some (.str t), s)) ∧ (strict b = none → fromString b s = (none, { s with cur := some (.undecodable b) })) := by
  constructor
  · intro t h; simp [fromString, h]
  · intro h; simp [fromString, h]
theorem get_law (s : St O S) (p : Nat) (hp : Place ob m p) (hi : Inside m p s) : GetAt W ob m p s (getOne_ W ob m s) := by
  have hp := place_only ob m p hp
  have nb : m.flags.testBit 3 = false → ¬(m.flags &&& 8 ≠ 0) := fun h => by rw [bit3, h]; simp
  have hl := hi.1
  have hb := hi.2
  constructor
  · intro h; unfold getOne_; rw [if_pos ((bit3 _).2 h)]
  · intro h t ht hm
    unfold getOne_; rw [if_neg (nb h), hp]
    simp only [ints, List.mem_cons, List.not_mem_nil, or_false] at ht
    have hl := hl h
    have si := fun k hk (q : p + k ≤ (raw s).length) => sint_ok p k hk s q hb
    have ui := fun k hk (q : p + k ≤ (raw s).length) => uint_ok p k hk s q hb
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [] at hm <;> simp only [hm] <;> rw [hm] at hl <;> simp only [reads] at hl
    · exact ⟨_, (si 2 (by simp) hl).1, (si 2 (by simp) hl).2.1, (si 2 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (si 4 (by simp) hl).1, (si 4 (by simp) hl).2.1, (si 4 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (si 8 (by simp) hl).1, (si 8 (by simp) hl).2.1, (si 8 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (si 1 (by simp) hl).1, (si 1 (by simp) hl).2.1, (si 1 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (ui 1 (by simp) hl).1, (ui 1 (by simp) hl).2.1, (ui 1 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (ui 2 (by simp) hl).1, (ui 2 (by simp) hl).2.1, (ui 2 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (ui 4 (by simp) hl).1, (ui 4 (by simp) hl).2.1, (ui 4 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (ui 8 (by simp) hl).1, (ui 8 (by simp) hl).2.1, (ui 8 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (si 8 (by simp) hl).1, (si 8 (by simp) hl).2.1, (si 8 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (ui 8 (by simp) hl).1, (ui 8 (by simp) hl).2.1, (ui 8 (by simp) hl).2.2, rfl⟩
    · exact ⟨_, (si 8 (by simp) hl).1, (si 8 (by simp) hl).2.1, (si 8 (by simp) hl).2.2, rfl⟩
  · intro h hm
    unfold getOne_; rw [if_neg (nb h), hp]; simp only [hm]
    obtain ⟨h1, h2⟩ := field_len p 1 s (by have := hl h; rw [hm] at this; exact this) hb
    obtain ⟨c, hc⟩ := List.length_eq_one_iff.1 h1
    have : load s p 1 = [c] := hc
    have hc2 := h2 c (by rw [hc]; simp)
    rw [this, hc]; congr 3; simp only [signed, little]; simp; split <;> omega
  · intro h hm; unfold getOne_; rw [if_neg (nb h), hp]; simp only [hm]; rfl
  · intro h hm; unfold getOne_; rw [if_neg (nb h), hp]; simp only [hm]; rfl
  · intro h hm; unfold getOne_; rw [if_neg (nb h), hp]; simp only [hm]
    refine ⟨fun q => if_pos q, fun q => ?_⟩
    have q : ¬little (load s p 8) = 0 := q
    rw [if_neg q]; exact from_law _ s
  · intro h hm b rest hb h0; unfold getOne_; rw [if_neg (nb h), hp]; simp only [hm]
    have : ((raw s).drop p).takeWhile (· ≠ 0) = b := by
      rw [hb, List.takeWhile_append_of_pos (fun x hx => by simp; exact fun c => h0 (c ▸ hx))]; simp
    rw [this]; exact from_law _ s
  · intro h hm c hc; unfold getOne_; rw [if_neg (nb h), hp]; simp only [hm]
    have hb := (field_len p 1 s (by have := hl h; rw [hm] at this; exact this) hb).2 c (by rw [hc]; simp)
    rw [show load s p 1 = [c] from hc]
    have := one c hb
    exact ⟨fun q => (from_law _ s).1 _ (this.1 q), fun q => (from_law _ s).2 (this.2 q)⟩
  · intro h hm; unfold getOne_; rw [if_neg (nb h), hp]; simp only [hm]
    exact ⟨fun q => by have q : little (load s p 8) = 0 := q; rw [if_pos q], fun q => by have q : ¬little (load s p 8) = 0 := q; rw [if_neg q]; rfl⟩
  · intro h hm; unfold getOne_; rw [if_neg (nb h), hp]; simp only [hm]
    exact ⟨fun q => by rw [(object_eq W ob m p s).1 q], fun q => by rw [(object_eq W ob m p s).2 q]⟩
  · intro h hm; unfold getOne_; rw [if_neg (nb h)]; simp only [hm]
  · intro h hm; clear hl hb hp hi; unfold getOne_; rw [if_neg (nb h)]; clear nb; dsimp only
    split <;> rename_i q <;> first | exact absurd hm (by rw [q]; decide) | rfl

/-! ### PyMember_SetOne() -/

theorem some_ne (s : St O S) : s.cur.isSome = true ↔ s.cur ≠ none := by cases s.cur <;> simp
theorem num_ok (r : Except (Exc O) Int × St O S) (k : Int → St O S → Bool × St O S) (K : Int → St O S → Bool × St O S → Prop) (h : ∀ n s, K n s (k n s)) :
    Num r (fun s => num_ r k = (false, s)) fun n s => K n s (num_ r k) := by
  unfold Num; rw [call_iff]
  rcases r with ⟨e | n, s⟩
  · rfl
  · unfold num_; simp only [some_ne]
    exact ⟨fun q => if_pos q, fun q => by rw [if_neg q]; exact h n s⟩
theorem warn_ok (t : String) (s : St O S) : Warned W t (warn_ W t s) s := by
  unfold Warned; rw [call_iff]; unfold warn_
  rcases W.warn "RuntimeWarning" (cs t) 1 s with ⟨e | n, s⟩ <;> rfl
theorem cut_ok (a k : Nat) (lo hi : Int) (t : String) (o : O) (s : St O S) : Num (W.asLong o s) (fun s' => cut_ W a k lo hi t o s = (false, s')) fun n s' =>
    Write a k n s' fun s' => (lo ≤ n ∧ n ≤ hi → cut_ W a k lo hi t o s = (true, s')) ∧ (¬(lo ≤ n ∧ n ≤ hi) → Warned W ("Truncation of value to " ++ t) (cut_ W a k lo hi t o s) s') := by
  refine num_ok (W.asLong o s) _ (fun n s' y => Write a k n s' fun s' => (lo ≤ n ∧ n ≤ hi → y = (true, s')) ∧ (¬(lo ≤ n ∧ n ≤ hi) → Warned W ("Truncation of value to " ++ t) y s')) fun n s' => write_of _ _ _ _ _ ⟨fun q => ?_, fun q => ?_⟩
  · exact if_neg (by omega)
  · have : hi < n ∨ n < lo := by omega
    simp only [this, if_true]; exact warn_ok W _ _
theorem unsigned_ok (a k : Nat) (as : O → Op O S Int) (cut : Bool) (C : Int → Prop) (hC : ∀ n, C n ↔ (cut = true ∧ 4294967295 < n)) (o : O) (s : St O S) (y : Bool × St O S) (hy : y = unsigned_ W a k as o cut s) :
    Call (W.index o s) (fun s => y = (false, s)) fun o s =>
      (W.negative o s = true → Num (W.asLong o s) (fun s => y = (false, s)) fun n s => Write a k n s (Warned W "Writing negative value into unsigned field" y)) ∧
      (W.negative o s = false → Call (as o s) (fun s => y = (false, s)) fun n s => (n = 18446744073709551615 ∧ s.cur ≠ none → y = (false, s)) ∧ (¬(n = 18446744073709551615 ∧ s.cur ≠ none) → Write a k n s fun s =>
        (C n → Warned W "Truncation of value to unsigned int" y s) ∧ (¬C n → y = (true, s)))) := by
  rw [call_iff]; unfold unsigned_ at hy
  rcases h : W.index o s with ⟨e | o, s1⟩ <;> rw [h] at hy <;> simp only at hy ⊢
  · exact hy
  · refine ⟨fun q => ?_, fun q => ?_⟩
    · rw [if_pos q] at hy; subst hy
      exact num_ok (W.asLong o s1) _ (fun n s y => Write a k n s (Warned W "Writing negative value into unsigned field" y)) fun n s => write_of _ _ _ _ _ (warn_ok W _ _)
    · rw [if_neg (by rw [q]; simp)] at hy
      rw [call_iff]
      rcases h : as o s1 with ⟨e | n, s2⟩ <;> rw [h] at hy <;> simp only [some_ne] at hy ⊢
      · exact hy
      · refine ⟨fun q => by rw [hy, if_pos q], fun q => write_of _ _ _ _ _ ?_⟩
        rw [if_neg q] at hy
        refine ⟨fun c => ?_, fun c => ?_⟩
        · rw [if_pos ((hC n).1 c)] at hy; rw [hy]; exact warn_ok W _ _
        · rw [if_neg (fun x => c ((hC n).2 x))] at hy; exact hy
theorem dbl_ok (o : O) (s : St O S) (k : F64 → St O S → Bool × St O S) (y : Bool × St O S) (hy : y = dbl_ W o s k) (K : F64 → St O S → Prop) (h : ∀ x s, y = k x s → K x s) :
    Call (W.asDouble o s) (fun s => y = (false, s)) fun x s => (x.bits = 0xbff0000000000000 ∧ s.cur ≠ none → y = (false, s)) ∧ (¬(x.bits = 0xbff0000000000000 ∧ s.cur ≠ none) → K x s) := by
  rw [call_iff]; unfold dbl_ at hy
  rcases q : W.asDouble o s with ⟨e | x, s1⟩ <;> rw [q] at hy <;> simp only [some_ne] at hy ⊢
  · exact hy
  · exact ⟨fun c => by rw [hy, if_pos c], fun c => h _ _ (by rw [hy, if_neg c])⟩
theorem set_go (v : Option O) (s : St O S) (p : Nat) (hp : Place ob m p) (h : m.flags.testBit 3 = false) (h0 : m.flags.testBit 0 = false) (hv : v ≠ none ∨ m.type = 6 ∨ m.type = 16) : setOne_ W ob m v s = setType_ W m p v s := by
  unfold setOne_
  rw [if_neg (by rw [bit3, h]; simp), if_neg (by rw [bit0, h0]; simp), if_neg, place_only ob m p hp]
  rintro ⟨a, b, c⟩
  rcases hv with q | q | q
  · cases v <;> simp_all
  · exact c q
  · exact b q
theorem wide_ok (r : Except (Exc O) Int × St O S) (p : Nat) (y : Bool × St O S) (hy : y = num_ r fun n s => (true, store s p (bytes 8 n))) : Num r (fun s => y = (false, s)) fun n s => Write p 8 n s fun s => y = (true, s) := by
  subst hy
  exact num_ok r _ (fun n s y => Write p 8 n s fun s => y = (true, s)) fun n s => write_of _ _ _ _ _ rfl
theorem set_law (v : Option O) (s : St O S) (p : Nat) (hp : Place ob m p) : SetAt W m p v s (setOne_ W ob m v s) := by
  constructor
  · intro h; unfold setOne_; rw [if_pos ((bit3 _).2 h)]
  · intro h h0; unfold setOne_; rw [if_neg (by rw [bit3, h]; simp), if_pos ((bit0 _).2 h0)]
  · intro h h0 hv h6 h16; unfold setOne_; rw [if_neg (by rw [bit3, h]; simp), if_neg (by rw [bit0, h0]; simp), if_pos ⟨by rw [hv]; rfl, h16, h6⟩]
  · intro h h0 hm o hv; subst hv
    rw [set_go W ob m _ s p hp h h0 (.inl (by simp))]
    unfold setType_; simp only [hm, Option.getD_some]
    refine ⟨fun q => if_pos q, fun q => write_of _ _ _ _ _ ?_⟩
    rw [if_neg (by rw [q]; simp)]
    by_cases c : W.addr o = W.addr W.true_ <;> simp [c, bytes]
  · intro h h0 t ht u hu hm hq o hv; subst hv
    rw [set_go W ob m _ s p hp h h0 (.inl (by simp))]
    unfold setType_
    simp only [small, List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [ints, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (simp at hq; done) | (simp only [] at hm; simp only [hm, Option.getD_some]; exact cut_ok W p _ _ _ _ o s)
  · intro h h0 t ht hm o hv; subst hv
    rw [set_go W ob m _ s p hp h h0 (.inl (by simp))]
    unfold setType_
    simp only [wide, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> (simp only [] at hm; simp only [hm, Option.getD_some]; exact wide_ok _ p _ rfl)
  · intro h h0 t ht u hu hm hq o hv; subst hv
    rw [set_go W ob m _ s p hp h h0 (.inl (by simp))]
    unfold setType_
    simp only [big, List.mem_cons, List.not_mem_nil, or_false] at ht
    simp only [ints, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases ht with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | (simp at hq; done) | (simp only [] at hm; simp only [hm, Option.getD_some]; exact unsigned_ok W p _ _ _ _ (by intro n; simp) o s _ rfl)
  · intro h h0 hm o hv; subst hv
    rw [set_go W ob m _ s p hp h h0 (.inl (by simp))]
    unfold setType_
    rcases hm with hm | hm <;> simp only [hm, Option.getD_some] <;> refine dbl_ok W o s _ _ rfl _ fun x s q => ⟨fun c => ?_, fun c => ?_⟩
    · exact write_of _ _ _ _ _ q
    · exact absurd c (by decide)
    · exact absurd c (by decide)
    · exact write_of _ _ _ _ _ q
  · intro h h0 hm
    rw [set_go W ob m _ s p hp h h0 (.inr hm)]
    refine write_of _ _ _ _ _ ?_
    have b : v.isNone = true ↔ v = none := by cases v <;> simp
    unfold setType_
    rcases hm with hm | hm <;> simp only [hm, b] <;> refine ⟨fun q => ?_, fun q => ?_⟩
    · exact absurd q.2.2 (by decide)
    · exact if_neg (by simp)
    · exact if_pos ⟨q.1, q.2.1, trivial⟩
    · exact if_neg fun c => q ⟨c.1, c.2.1, trivial⟩
  · intro h h0 hm o hv; subst hv
    rw [set_go W ob m _ s p hp h h0 (.inl (by simp))]
    unfold setType_; simp only [hm, Option.getD_some]
    rw [call_iff]
    rcases W.asUtf8 o s with ⟨e | b, s1⟩
    · rfl
    · refine ⟨fun q => ?_, fun c q l s' k => ?_⟩
      · rcases b with _ | ⟨c, _ | ⟨d, b⟩⟩
        · rfl
        · exact absurd rfl q
        · rfl
      · subst q; rw [poke_store p [c] s1 s' (by simp only [List.length_cons, List.length_nil]; omega) k]
  · intro h h0 hm o hv; subst hv
    rw [set_go W ob m _ s p hp h h0 (.inl (by simp))]
    unfold setType_; rcases hm with hm | hm <;> simp only [hm]
  · intro h h0 hm o hv; subst hv
    rw [set_go W ob m _ s p hp h h0 (.inl (by simp))]
    unfold setType_; dsimp only; split <;> rename_i q <;> first | exact absurd hm (by rw [q]; decide) | rfl
end

/-! ### PyOS_mystrnicmp() and PyOS_mystricmp() -/

theorem cmp_stop (a b : B) (n : Option Nat) (hn : ∀ k, n = some k → 0 < k) (h : n = some 1 ∨ a.length ≤ 0 ∨ b.length ≤ 0 ∨ lower (a.getD 0 0) ≠ lower (b.getD 0 0)) : CmpAt a b n ((lower (a.getD 0 0) : Int) - lower (b.getD 0 0)) :=
  ⟨0, fun j h => absurd h (by omega), hn, h, rfl⟩
theorem cmp_next (x y : Nat) (a b : B) (n n' : Option Nat) (r : Int) (e : lower x = lower y) (hn : (n = none ∧ n' = none) ∨ ∃ k, n = some (k + 1) ∧ n' = some k) (h : CmpAt a b n' r) : CmpAt (x :: a) (y :: b) n r := by
  obtain ⟨i, h1, h2, h3, h4⟩ := h
  refine ⟨i + 1, fun j hj => ?_, fun k hk => ?_, ?_, by simpa using h4⟩
  · cases j with
    | zero => exact ⟨by simp, by simp, e⟩
    | succ j => have := h1 j (by omega); simpa using this
  · rcases hn with ⟨p, _⟩ | ⟨k', p, q⟩
    · rw [p] at hk; cases hk
    · rw [p] at hk; have := h2 k' q; cases hk; omega
  · rcases h3 with q | q | q | q
    · rcases hn with ⟨_, p⟩ | ⟨k', p, q'⟩
      · rw [p] at q; cases q
      · rw [q'] at q; cases q; exact .inl p
    · exact .inr (.inl (by simpa using q))
    · exact .inr (.inr (.inl (by simpa using q)))
    · exact .inr (.inr (.inr (by simpa using q)))
theorem hd (b : B) : b.headD 0 = b.getD 0 0 := by cases b <;> rfl
theorem icmp_law : ∀ (a b : B), 0 ∉ a → 0 ∉ b → CmpAt a b none (mystricmp_ a b) := by
  intro a; induction a with
  | nil => intro b _ _; unfold mystricmp_; simp only [hd]; exact cmp_stop [] b none (by simp) (by simp)
  | cons x a ih =>
    intro b ha hb
    cases b with
    | nil => unfold mystricmp_; simp only [hd]; exact cmp_stop (x :: a) [] none (by simp) (by simp)
    | cons y b =>
      simp only [List.mem_cons, not_or] at ha hb
      unfold mystricmp_; split
      · rename_i h; exact cmp_next x y a b none none _ h.2.2 (.inl ⟨rfl, rfl⟩) (ih b ha.2 hb.2)
      · rename_i h
        exact cmp_stop (x :: a) (y :: b) none (by simp) (.inr (.inr (.inr fun e => h ⟨fun q => ha.1 q.symm, fun q => hb.1 q.symm, e⟩)))
theorem nloop_law : ∀ (a b : B) (size : Int), 0 ∉ a → 0 ∉ b → CmpAt a b (some (max 1 size).toNat) (nloop_ size a b) := by
  intro a; induction a with
  | nil => intro b n _ _; unfold nloop_; simp only [hd]; exact cmp_stop [] b _ (by intro k h; cases h; omega) (by simp)
  | cons x a ih =>
    intro b n ha hb
    cases b with
    | nil => unfold nloop_; simp only [hd]; exact cmp_stop (x :: a) [] _ (by intro k h; cases h; omega) (by simp)
    | cons y b =>
      simp only [List.mem_cons, not_or] at ha hb
      unfold nloop_; dsimp only; split
      · rename_i h
        exact cmp_next x y a b _ _ _ h.2.2.2 (.inr ⟨(max 1 (n - 1)).toNat, by congr 1; omega, rfl⟩) (ih b (n - 1) ha.2 hb.2)
      · rename_i h
        refine cmp_stop (x :: a) (y :: b) _ (by intro k h; cases h; omega) ?_
        by_cases c : 0 < n - 1
        · exact .inr (.inr (.inr fun e => h ⟨c, fun q => ha.1 q.symm, fun q => hb.1 q.symm, e⟩))
        · exact .inl (by congr 1; omega)
theorem law : Law fns where
  offset := place_eq
  object := object_eq
  get W ob m s p := get_law W ob m s p
  set W ob m v s p := set_law W ob m v s p
  ncmp a b n ha hb := ⟨fun h => if_pos h, fun h => by show CmpAt a b _ (mystrnicmp_ a b n); unfold mystrnicmp_; rw [if_neg h]; exact nloop_law a b n ha hb⟩
  icmp := icmp_law
end PyLean.CoreLibs.Smb
