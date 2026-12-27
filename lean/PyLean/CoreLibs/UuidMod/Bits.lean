import PyLean.CoreLibs.Cli.Steps

/-! Ints, bits and bytes for Lib/uuid.py: `&` and `|` as the source has them, and numbers written as fields of bits, most significant first. -/

namespace PyLean.CoreLibs.UuidMod

open PyLean PyLean.CoreLibs.Cli

abbrev Bytes := List UInt8

/-- `x & m` for an int `x` and `m >= 0`; `-n-1` is `~n`, with all bits set from some place on. -/
def band : Int → Nat → Nat
  | .ofNat a, m => a &&& m
  | .negSucc n, m => m ^^^ (m &&& n)
/-- `x & ~m` for `x, m >= 0`. -/
def andNot (x m : Nat) : Nat := x ^^^ (x &&& m)

/-- The number with the fields `vs` of the widths `ws`, the first one at the most significant place. -/
def pk : List Nat → List Nat → Nat
  | _ :: ws, v :: vs => v * 2 ^ ws.sum + pk ws vs
  | _, _ => 0
def Fits : List Nat → List Nat → Prop
  | w :: ws, v :: vs => v < 2 ^ w ∧ Fits ws vs
  | [], [] => True
  | _, _ => False
/-- `w` bits of `x` from the bit `lo` on. -/
def bits (x lo w : Nat) : Nat := x / 2 ^ lo % 2 ^ w
theorem bits_lt (x lo w : Nat) : bits x lo w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

theorem pk_lt : ∀ ws vs, Fits ws vs → pk ws vs < 2 ^ ws.sum
  | [], [], _ => by simp [pk]
  | w :: ws, v :: vs, h => by
    have := pk_lt ws vs h.2
    simp only [pk, List.sum_cons, Nat.pow_add]
    have h1 : (v + 1) * 2 ^ ws.sum ≤ 2 ^ w * 2 ^ ws.sum := Nat.mul_le_mul_right _ h.1
    rw [Nat.succ_mul] at h1; omega
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem or_split (k a b c d : Nat) (hb : b < 2 ^ k) (hd : d < 2 ^ k) : (a * 2 ^ k + b) ||| (c * 2 ^ k + d) = (a ||| c) * 2 ^ k + (b ||| d) := by
  have hbd : b ||| d < 2 ^ k := Nat.or_lt_two_pow hb hd
  rw [← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_add_eq_or_of_lt hd,
    Nat.shiftLeft_add_eq_or_of_lt hbd, Nat.shiftLeft_or_distrib]
  ac_rfl
theorem and_split (k a b c d : Nat) (hb : b < 2 ^ k) (hd : d < 2 ^ k) : (a * 2 ^ k + b) &&& (c * 2 ^ k + d) = (a &&& c) * 2 ^ k + (b &&& d) := by
  have hbd : b &&& d < 2 ^ k := Nat.and_lt_two_pow _ hd
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.mul_comm a, Nat.mul_comm c, Nat.mul_comm (a &&& c), Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd,
    Nat.testBit_two_pow_mul_add _ hbd]
  split <;> simp
theorem xor_split (k a b c d : Nat) (hb : b < 2 ^ k) (hd : d < 2 ^ k) : (a * 2 ^ k + b) ^^^ (c * 2 ^ k + d) = (a ^^^ c) * 2 ^ k + (b ^^^ d) := by
  have hbd : b ^^^ d < 2 ^ k := Nat.xor_lt_two_pow hb hd
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.mul_comm a, Nat.mul_comm c, Nat.mul_comm (a ^^^ c), Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd,
    Nat.testBit_two_pow_mul_add _ hbd]
  split <;> simp
theorem pk_or : ∀ ws a b, Fits ws a → Fits ws b → pk ws a ||| pk ws b = pk ws (List.zipWith (· ||| ·) a b)
  | [], [], [], _, _ => by simp [pk]
  | w :: ws, x :: a, y :: b, h, g => by
    simp only [pk, List.zipWith_cons_cons]
    rw [or_split _ _ _ _ _ (pk_lt ws a h.2) (pk_lt ws b g.2), pk_or ws a b h.2 g.2]
  | [], _ :: _, _, h, _ => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim
theorem andNot_split (k a b c d : Nat) (hb : b < 2 ^ k) (hd : d < 2 ^ k) : andNot (a * 2 ^ k + b) (c * 2 ^ k + d) = andNot a c * 2 ^ k + andNot b d := by
  unfold andNot
  rw [and_split _ _ _ _ _ hb hd, xor_split _ _ _ _ _ hb (Nat.and_lt_two_pow _ hd)]
theorem pk_andNot : ∀ ws a b, Fits ws a → Fits ws b → andNot (pk ws a) (pk ws b) = pk ws (List.zipWith andNot a b)
  | [], [], [], _, _ => by simp [pk, andNot]
  | w :: ws, x :: a, y :: b, h, g => by
    simp only [pk, List.zipWith_cons_cons]
    rw [andNot_split _ _ _ _ _ (pk_lt ws a h.2) (pk_lt ws b g.2), pk_andNot ws a b h.2 g.2]
  | [], _ :: _, _, h, _ => h.elim
  | [], [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h, _ => h.elim
  | _ :: _, _ :: _, [], _, h => h.elim

theorem andNot_zero (x : Nat) : andNot x 0 = x := by simp [andNot]
theorem andNot_ones (w x : Nat) (h : x < 2 ^ w) : andNot x (2 ^ w - 1) = 0 := by
  unfold andNot; rw [Nat.and_two_pow_sub_one_of_lt_two_pow h, Nat.xor_self]

/-- `& (2**k - 1)` is the remainder, for negative ints too. -/
theorem band_ones (x : Int) (k : Nat) : (band x (2 ^ k - 1) : Int) = x % 2 ^ k := by
  cases x with
  | ofNat a => simp only [band]; rw [Nat.and_two_pow_sub_one_eq_mod]; simp
  | negSucc n =>
    have h : band (.negSucc n) (2 ^ k - 1) = 2 ^ k - 1 - n % 2 ^ k := by
      show (2 ^ k - 1) ^^^ ((2 ^ k - 1) &&& n) = _
      rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
      have hl : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, show 2 ^ k - 1 - n % 2 ^ k = 2 ^ k - (n % 2 ^ k + 1) by omega, Nat.testBit_two_pow_sub_succ hl]
      by_cases g : i < k
      · simp [g]
      · have : (n % 2 ^ k).testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [g, this]
    rw [h]
    have hl : n % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hd := Nat.div_add_mod n (2 ^ k)
    have e : (Int.negSucc n) = ((2 ^ k - 1 - n % 2 ^ k : Nat) : Int) + (2 ^ k : Int) * (-(n / 2 ^ k : Nat) - 1) := by
      have : ((2 ^ k - 1 - n % 2 ^ k : Nat) : Int) = (2 ^ k : Int) - 1 - (n % 2 ^ k : Nat) := by
        have : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by simp
        omega
      rw [this, Int.mul_sub, Int.mul_neg, Int.mul_one, Int.negSucc_eq]
      have : ((2 ^ k * (n / 2 ^ k) + n % 2 ^ k : Nat) : Int) = n := by rw [hd]
      simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow, Int.cast_ofNat_Int] at this
      omega
    rw [e, Int.add_mul_emod_self_left]
    refine (Int.emod_eq_of_lt (by omega) ?_).symm
    have : ((2 ^ k : Nat) : Int) = (2 ^ k : Int) := by simp
    omega
/-- `x & 2**k` is not zero exactly if the bit `k` of `x` is set. -/
theorem band_bit (x : Int) (k : Nat) : band x (2 ^ k) = 0 ↔ x / 2 ^ k % 2 = 0 := by
  have key : ∀ n : Nat, 2 ^ k &&& n = if n.testBit k then 2 ^ k else 0 := by
    intro n
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases g : k = i
    · subst g; cases n.testBit k <;> simp
    · cases n.testBit k <;> simp [g]
  have hp := Nat.two_pow_pos k
  cases x with
  | ofNat a =>
    simp only [band]; rw [Nat.and_comm, key, Nat.testBit_eq_decide_div_mod_eq]
    have : (Int.ofNat a / 2 ^ k % 2 : Int) = ((a / 2 ^ k % 2 : Nat) : Int) := by simp
    rw [this]
    have hz : 2 ^ k ≠ 0 := Nat.ne_of_gt hp
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ k) with g | g <;> rw [g] <;> simp [hz]
  | negSucc n =>
    simp only [band]; rw [key, Nat.testBit_eq_decide_div_mod_eq]
    have e : (Int.negSucc n / 2 ^ k : Int) = -((n / 2 ^ k : Nat) : Int) - 1 := by
      have : (2 ^ k : Int) = ((2 ^ k : Nat) : Int) := by simp
      rw [this]
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ k = m + 1 := ⟨2 ^ k - 1, by omega⟩
      rw [hm]
      show Int.negSucc (n / (m + 1)) = _
      rw [Int.negSucc_eq]; omega
    rw [e]
    have hz : 2 ^ k ≠ 0 := Nat.ne_of_gt hp
    rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ k) with g | g <;> simp only [g]
    · simp only [Nat.zero_ne_one, decide_false, Bool.false_eq_true, ite_false, Nat.xor_zero, hz, false_iff]; omega
    · simp only [decide_true, ite_true, Nat.xor_self, true_iff]; omega

/-! ### Bytes -/

/-- `int.from_bytes(b)`, big endian. -/
def fromBytes (b : Bytes) : Nat := b.foldl (fun a c => a * 256 + c.toNat) 0
theorem foldl_bytes : ∀ (b : Bytes) (a : Nat), b.foldl (fun a c => a * 256 + c.toNat) a = a * 256 ^ b.length + fromBytes b
  | [], a => by simp [fromBytes]
  | c :: b, a => by
    simp only [fromBytes, List.foldl_cons, List.length_cons]
    rw [foldl_bytes b, foldl_bytes b (0 * 256 + c.toNat), Nat.pow_succ, Nat.add_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_assoc, Nat.mul_comm 256, Nat.add_assoc]
theorem fromBytes_append (a b : Bytes) : fromBytes (a ++ b) = fromBytes a * 256 ^ b.length + fromBytes b := by
  rw [fromBytes, List.foldl_append, foldl_bytes b]; rfl
theorem fromBytes_lt : ∀ b : Bytes, fromBytes b < 256 ^ b.length
  | [] => by simp [fromBytes]
  | c :: b => by
    rw [show c :: b = [c] ++ b from rfl, fromBytes_append]
    have := fromBytes_lt b
    have h1 : fromBytes [c] = c.toNat := by simp [fromBytes]
    have h2 := c.toNat_lt
    have h3 : (c.toNat + 1) * 256 ^ b.length ≤ 256 * 256 ^ b.length := Nat.mul_le_mul_right _ (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.pow_add, h1]
    rw [Nat.succ_mul] at h3; omega
/-- The `n` big-endian bytes of `x`. -/
def beBytes : Nat → Nat → Bytes
  | 0, _ => []
  | n + 1, x => beBytes n (x / 256) ++ [UInt8.ofNat (x % 256)]
theorem beBytes_length : ∀ n x, (beBytes n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [beBytes, beBytes_length n]
theorem fromBytes_be : ∀ n x, x < 256 ^ n → fromBytes (beBytes n x) = x
  | 0, x, h => by simp at h; subst h; rfl
  | n + 1, x, h => by
    have h1 : x / 256 < 256 ^ n := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ] at h; omega)
    rw [beBytes, fromBytes_append, fromBytes_be n _ h1]
    have : fromBytes [UInt8.ofNat (x % 256)] = x % 256 := by
      simp [fromBytes, UInt8.toNat_ofNat']
    rw [this]; simp only [List.length_cons, List.length_nil, Nat.pow_succ, Nat.pow_zero]; omega
theorem fromBytes_inj : ∀ a b : Bytes, a.length = b.length → fromBytes a = fromBytes b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: a, y :: b, h, g => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [show x :: a = [x] ++ a from rfl, show y :: b = [y] ++ b from rfl, fromBytes_append, fromBytes_append, h] at g
    have h1 : ∀ c : UInt8, fromBytes [c] = c.toNat := fun c => by simp [fromBytes]
    rw [h1, h1] at g
    have la := fromBytes_lt a
    have lb := fromBytes_lt b
    rw [h] at la
    have hp : 0 < 256 ^ b.length := Nat.pow_pos (by decide)
    have e1 : (x.toNat * 256 ^ b.length + fromBytes a) / 256 ^ b.length = x.toNat := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt la, Nat.add_zero]
    have e2 : (y.toNat * 256 ^ b.length + fromBytes b) / 256 ^ b.length = y.toNat := by
      rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt lb, Nat.add_zero]
    have hx : x.toNat = y.toNat := by rw [← e1, ← e2, g]
    rw [hx] at g
    rw [UInt8.toNat_inj.1 hx, fromBytes_inj a b h (by omega)]
theorem be_fromBytes (b : Bytes) : beBytes b.length (fromBytes b) = b :=
  fromBytes_inj _ _ (beBytes_length _ _) (fromBytes_be _ _ (fromBytes_lt b))
end PyLean.CoreLibs.UuidMod
