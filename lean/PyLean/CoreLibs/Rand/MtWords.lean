import PyLean.CoreLibs.Rand.MtProps
import PyLean.CoreLibs.Rand.F64Order
import PyLean.Binary64.StrtodAdjust

/-!
The words of `Modules/_randommodule.c` (CPython 3.15.2), stated apart from the loops that make them: the word
`genrand_uint32` returns and the state it leaves, every word `init_by_array` writes, the double `random()` returns, and the
bits `getrandbits` keeps. The mirrors are those of `Mt.lean`.
-/

namespace PyLean.CoreLibs.Rand

open PyLean PyLean.Binary64

/-! ### `genrand_uint32` -/

/-- `z` is `y` tempered, with the shifts and masks of Matsumoto and Nishimura's table: u = 11, s = 7 with
b = 0x9d2c5680, t = 15 with c = 0xefc60000, l = 18. -/
def Tempered (y z : UInt32) : Prop :=
  ∃ y1 y2 y3 : UInt32, y1 = y ^^^ (y >>> 11) ∧ y2 = y1 ^^^ ((y1 <<< 7) &&& 0x9d2c5680) ∧
    y3 = y2 ^^^ ((y2 <<< 15) &&& 0xefc60000) ∧ z = y3 ^^^ (y3 >>> 18)

/-- The recurrence of MT19937, `x[k+624] = x[k+397] ^ (upper(x[k]) | lower(x[k+1])) A`, for all `k < 624`: `x` is one
sequence, the old words followed by the new ones, so a new word may come from new ones. The product with the matrix `A` is a
shift by one bit, and an exclusive or with 0x9908b0df when the bit shifted out is 1. -/
def Recurrence (x : Nat → UInt32) : Prop :=
  ∀ k, k < 624 →
    let y := (x k &&& 0x80000000) ||| (x (k + 1) &&& 0x7fffffff)
    x (k + 624) = x (k + 397) ^^^ (y >>> 1) ^^^ (if y.toNat % 2 = 1 then 0x9908b0df else 0)

/-- `f` returns the tempered word of the slot `index` and adds one to `index`. With a word left (`index < 624`) no word
changes. With none left (`index = 624`) all 624 words are first replaced by the next 624 of the recurrence, and the word is
that of slot 0. -/
def GenrandIs (f : State → UInt32 × State) : Prop :=
  ∀ s : State, s.WF →
    (s.index < 624 → Tempered (rd s.mt s.index) (f s).1 ∧ (f s).2 = { mt := s.mt, index := s.index + 1 }) ∧
    (s.index = 624 →
      (f s).2.index = 1 ∧ (f s).2.mt.size = 624 ∧
      Recurrence (fun k => if k < 624 then rd s.mt k else rd (f s).2.mt (k - 624)) ∧
      Tempered (rd (f s).2.mt 0) (f s).1)

/-- `genrand_uint32` is that function. -/
def GenrandWord : Prop := GenrandIs genrand

theorem temper_tempered (y : UInt32) : Tempered y (temper y) := ⟨_, _, _, rfl, rfl, rfl, rfl⟩

theorem mag01_eq (y : UInt32) : mag01 y = if y.toNat % 2 = 1 then 0x9908b0df else 0 := by
  have h : (y &&& 1).toNat = y.toNat % 2 := by
    rw [UInt32.toNat_and]; exact Nat.and_one_is_mod _
  unfold mag01 MATRIX_A
  by_cases h0 : y &&& 1 = 0
  · have : y.toNat % 2 = 0 := by rw [← h, h0]; rfl
    simp [h0, this]
  · have : y.toNat % 2 = 1 := by
      have h2 : y.toNat % 2 ≠ 0 := fun e => h0 (UInt32.toNat_inj.1 (by rw [h, e]; rfl))
      omega
    simp [h0, this]

theorem genrandWord_proven : GenrandWord := by
  intro s hs
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : ¬ s.index ≥ N := by unfold N; omega
    simp only [genrand, if_neg h']
    exact ⟨temper_tempered _, trivial⟩
  · have h' : s.index ≥ N := by unfold N; omega
    obtain ⟨h1, h2, h3, h4⟩ := twistRecurrence_proven s.mt hs.1
    have e2 : (genrand s).2 = { mt := regenerate s.mt, index := 1 } := by simp only [genrand, if_pos h']
    have e1 : (genrand s).1 = temper (rd (regenerate s.mt) 0) := by simp only [genrand, if_pos h']
    rw [e1, e2]
    generalize regenerate s.mt = x at h1 h2 h3 h4 ⊢
    refine ⟨rfl, h1, ?_, temper_tempered _⟩
    simp only [N, MM, twistMix, UPPER_MASK, LOWER_MASK, mag01_eq, UInt32.xor_assoc] at h2 h3 h4
    intro k hk
    dsimp only
    rw [if_neg (show ¬ k + 624 < 624 by omega), Nat.add_sub_cancel, if_pos hk]
    by_cases ha : k < 227
    · rw [if_pos (show k + 1 < 624 by omega), if_pos (show k + 397 < 624 by omega), h2 k (by omega), UInt32.xor_assoc]
    · rw [if_neg (show ¬ k + 397 < 624 by omega)]
      by_cases hb : k < 623
      · rw [if_pos (show k + 1 < 624 by omega), h3 k (by omega) (by omega), UInt32.xor_assoc]
      · have : k = 623 := by omega
        subst this
        rw [if_neg (show ¬ 623 + 1 < 624 by omega)]
        simpa only [UInt32.xor_assoc] using h4

/-! ### `init_by_array` -/

/-- Every word that `init_by_array` computes for `key`, in the order in which it writes them, as one sequence: 624 words of
`init_genrand(19650218)`, then one word for each of the `steps` rounds of the first loop, then the 623 of the second.
`steps` is the larger of 624 and the key's length. A round takes the word written just before it (the first round takes word
0), and the word that its slot holds, which was written 623 rounds earlier. The first loop adds the word of the key and its
position, going through the key again and again; the second takes away the slot's number. -/
def KeyRounds (key : Array UInt32) (steps : Nat) (u : Nat → UInt32) : Prop :=
  u 0 = 19650218 ∧
  (∀ i, 1 ≤ i → i < 624 → u i = (1812433253 : UInt32) * (u (i - 1) ^^^ (u (i - 1) >>> 30)) + i.toUInt32) ∧
  (∀ t, t < steps →
    let p := u (if t = 0 then 0 else 623 + t)
    let j := t % key.size
    u (624 + t) = (u (t + 1) ^^^ ((p ^^^ (p >>> 30)) * 1664525)) + rd key j + j.toUInt32) ∧
  (∀ t, steps ≤ t → t < steps + 623 →
    let p := u (623 + t)
    u (624 + t) = (u (t + 1) ^^^ ((p ^^^ (p >>> 30)) * 1566083941)) - (t % 623 + 1).toUInt32)

/-- `f self key`, for a key with a word in it (every caller has one), leaves `index = 624`, word 0 with the top bit alone,
and in the slots 1 to 623 the words of the 623 rounds of the second loop, round `t` in slot `t % 623 + 1`. Nothing of the
old state is left. -/
def InitByArrayIs (f : State → Array UInt32 → State) : Prop :=
  ∀ (self : State) (key : Array UInt32), self.mt.size = 624 → 0 < key.size →
    ∃ u : Nat → UInt32, KeyRounds key (max 624 key.size) u ∧
      (f self key).index = 624 ∧ (f self key).mt.size = 624 ∧ rd (f self key).mt 0 = 0x80000000 ∧
      ∀ t, max 624 key.size ≤ t → t < max 624 key.size + 623 → rd (f self key).mt (t % 623 + 1) = u (624 + t)

/-- `init_by_array` is that function. -/
def InitByArrayWords : Prop := InitByArrayIs initByArray

/-- The words of `KeyRounds`, by recursion. -/
def keyRound (key : Array UInt32) (steps : Nat) (n : Nat) : UInt32 :=
  if n = 0 then 19650218
  else if n < 624 then
    let p := keyRound key steps (n - 1)
    (1812433253 : UInt32) * (p ^^^ (p >>> 30)) + n.toUInt32
  else if h : n = 624 then
    let p := keyRound key steps 0
    (keyRound key steps 1 ^^^ ((p ^^^ (p >>> 30)) * 1664525)) + rd key 0 + 0
  else
    let t := n - 624
    let p := keyRound key steps (n - 1)
    let o := keyRound key steps (n - 623)
    if t < steps then (o ^^^ ((p ^^^ (p >>> 30)) * 1664525)) + rd key (t % key.size) + (t % key.size).toUInt32
    else (o ^^^ ((p ^^^ (p >>> 30)) * 1566083941)) - (t % 623 + 1).toUInt32
termination_by n
decreasing_by all_goals omega

theorem keyRound_rounds (key : Array UInt32) (steps : Nat) (hs : 624 ≤ steps) : KeyRounds key steps (keyRound key steps) := by
  refine ⟨by rw [keyRound]; rfl, fun i h1 h2 => ?_, fun t ht => ?_, fun t h1 h2 => ?_⟩
  · conv => lhs; rw [keyRound]
    rw [if_neg (by omega), if_pos h2]
  · dsimp only
    conv => lhs; rw [keyRound]
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases h0 : t = 0
    · subst h0
      rw [dif_pos rfl]
      simp only [if_true, Nat.zero_mod, Nat.zero_add]
      rfl
    · rw [dif_neg (by omega), if_neg h0]
      dsimp only
      rw [show 624 + t - 624 = t by omega, show 624 + t - 1 = 623 + t by omega, show 624 + t - 623 = t + 1 by omega,
        if_pos ht]
  · dsimp only
    conv => lhs; rw [keyRound]
    rw [if_neg (by omega), if_neg (by omega), dif_neg (by omega)]
    dsimp only
    rw [show 624 + t - 624 = t by omega, show 624 + t - 1 = 623 + t by omega, show 624 + t - 623 = t + 1 by omega,
      if_neg (by omega)]

/-- What the array holds after `t` rounds: the next 623 rounds find the words of 623 rounds before, and the slot before
the next one has the last word written. -/
def Held (u : Nat → UInt32) (t : Nat) (mt : Array UInt32) : Prop :=
  mt.size = 624 ∧ (∀ d, d < 623 → rd mt ((t + d) % 623 + 1) = u (t + d + 1)) ∧
  rd mt (t % 623) = u (if t = 0 then 0 else 623 + t)

/-- One round writes slot `t % 623 + 1`, and copies slot 623 to slot 0 when it was the last one. -/
theorem held_step {u : Nat → UInt32} {t : Nat} {mt : Array UInt32} (h : Held u t mt) :
    Held u (t + 1) (if t % 623 + 1 + 1 ≥ N then wr (wr mt (t % 623 + 1) (u (624 + t))) 0
      (rd (wr mt (t % 623 + 1) (u (624 + t))) (N - 1)) else wr mt (t % 623 + 1) (u (624 + t))) ∧
    (if t % 623 + 1 + 1 ≥ N then 1 else t % 623 + 1 + 1) = (t + 1) % 623 + 1 := by
  obtain ⟨h1, h2, h3⟩ := h
  have hN : N = 624 := rfl
  have hw : ∀ d, d < 623 → rd (wr mt (t % 623 + 1) (u (624 + t))) ((t + 1 + d) % 623 + 1) = u (t + 1 + d + 1) := by
    intro d hd
    by_cases e : d = 622
    · subst e
      rw [show (t + 1 + 622) % 623 = t % 623 by omega, rd_wr_self _ _ (by omega)]
      exact congrArg u (by omega)
    · rw [rd_wr_ne _ _ (by omega), show t + 1 + d = t + (d + 1) by omega, h2 (d + 1) (by omega)]
  rw [hN]
  by_cases hc : t % 623 + 1 + 1 ≥ 624
  · rw [if_pos hc, if_pos hc]
    refine ⟨⟨by simp [wr, h1], fun d hd => ?_, ?_⟩, by omega⟩
    · rw [rd_wr_ne _ _ (by omega)]; exact hw d hd
    · rw [show (t + 1) % 623 = 0 by omega, rd_wr_self _ _ (by simp [wr, h1]), if_neg (by omega),
        show 624 - 1 = t % 623 + 1 by omega, rd_wr_self _ _ (by omega)]
      exact congrArg u (by omega)
  · rw [if_neg hc, if_neg hc]
    refine ⟨⟨by simp [wr, h1], hw, ?_⟩, by omega⟩
    rw [show (t + 1) % 623 = t % 623 + 1 by omega, rd_wr_self _ _ (by omega), if_neg (by omega)]
    exact congrArg u (by omega)

theorem byArrayKey_held {key : Array UInt32} {steps : Nat} {u : Nat → UInt32} (hu : KeyRounds key steps u)
    (hk : 0 < key.size) : ∀ (k t : Nat) (mt : Array UInt32), t + k = steps → Held u t mt →
      (byArrayKey key k (t % 623 + 1) (t % key.size) mt).1 = steps % 623 + 1 ∧
      Held u steps (byArrayKey key k (t % 623 + 1) (t % key.size) mt).2
  | 0, t, mt, h, hh => by
    have : t = steps := by omega
    subst this; exact ⟨rfl, hh⟩
  | k + 1, t, mt, h, hh => by
    have hv := hu.2.2.1 t (by omega)
    have hs := held_step hh
    have ho := hh.2.1 0 (by omega)
    simp only [Nat.add_zero] at ho
    have hj : (if t % key.size + 1 ≥ key.size then 0 else t % key.size + 1) = (t + 1) % key.size := by
      have := Nat.mod_lt t hk
      rw [Nat.add_mod]
      by_cases h1 : key.size = 1
      · simp [h1, Nat.mod_one]
      · rw [Nat.mod_eq_of_lt (show 1 < key.size by omega)]
        by_cases h2 : t % key.size + 1 ≥ key.size
        · rw [if_pos h2, show t % key.size + 1 = key.size by omega, Nat.mod_self]
        · rw [if_neg h2]; exact (Nat.mod_eq_of_lt (by omega)).symm
    dsimp only at hv
    rw [← hh.2.2, ← ho] at hv
    have ih := byArrayKey_held hu hk k (t + 1) _ (by omega) hs.1
    rw [← hs.2, ← hj, hv] at ih
    simp only [byArrayKey, Nat.add_sub_cancel]
    by_cases hc : t % 623 + 1 + 1 ≥ N
    · simp only [if_pos hc] at ih ⊢; exact ih
    · simp only [if_neg hc] at ih ⊢; exact ih

theorem byArrayMix_held {key : Array UInt32} {steps : Nat} {u : Nat → UInt32} (hu : KeyRounds key steps u) (h0 : 0 < steps) :
    ∀ (k t : Nat) (mt : Array UInt32), steps ≤ t → t + k = steps + 623 → Held u t mt →
      Held u (steps + 623) (byArrayMix k (t % 623 + 1) mt)
  | 0, t, mt, _, h, hh => by
    have : t = steps + 623 := by omega
    subst this; exact hh
  | k + 1, t, mt, h1, h, hh => by
    have hv := hu.2.2.2 t h1 (by omega)
    have hs := held_step hh
    have ho := hh.2.1 0 (by omega)
    simp only [Nat.add_zero] at ho
    have hp := hh.2.2
    rw [if_neg (by omega)] at hp
    dsimp only at hv
    rw [← hp, ← ho] at hv
    have ih := byArrayMix_held hu h0 k (t + 1) _ (by omega) (by omega) hs.1
    rw [← hs.2, hv] at ih
    simp only [byArrayMix, Nat.add_sub_cancel]
    by_cases hc : t % 623 + 1 + 1 ≥ N
    · simp only [if_pos hc] at ih ⊢; exact ih
    · simp only [if_neg hc] at ih ⊢; exact ih

theorem initGenrand_held {key : Array UInt32} {steps : Nat} {u : Nat → UInt32} (hu : KeyRounds key steps u) (self : State)
    (hs : self.mt.size = 624) : Held u 0 (initGenrand self 19650218).mt := by
  obtain ⟨⟨h1, _⟩, _, h2, h3⟩ := initGenrandRecurrence_proven self 19650218 hs
  have key : ∀ i, i < 624 → rd (initGenrand self 19650218).mt i = u i := by
    intro i
    induction i with
    | zero => intro _; rw [h2, hu.1]
    | succ i ih =>
      intro h
      have := ih (by omega)
      rw [h3 (i + 1) (by omega) h, hu.2.1 (i + 1) (by omega) h, Nat.add_sub_cancel, this]
  refine ⟨h1, fun d hd => ?_, key 0 (by omega)⟩
  rw [Nat.zero_add, Nat.mod_eq_of_lt hd, key _ (by omega)]

attribute [local irreducible] byArrayMix byArrayKey initGenrand in
theorem initByArrayWords_proven : InitByArrayWords := by
  intro self key hs hk
  have hm : (if N > key.size then N else key.size) = max 624 key.size := by unfold N; split <;> omega
  have hu := keyRound_rounds key (max 624 key.size) (by omega)
  obtain ⟨_, h2, h3⟩ := initByArray_facts key self hs
  have hz := initByArray_size self key
  refine ⟨_, hu, h2, by rw [hz, hs], h3, fun t ht1 ht2 => ?_⟩
  have h4 := byArrayKey_held hu hk (max 624 key.size) 0 _ (by omega) (initGenrand_held hu self hs)
  simp only [Nat.zero_mod, Nat.zero_add] at h4
  have h5 := byArrayMix_held hu (by omega) 623 (max 624 key.size) _ (Nat.le_refl _) rfl h4.2
  rw [← h4.1] at h5
  rw [initByArray_mt, rd_wr_ne _ _ (by omega), hm, show N - 1 = 623 from rfl]
  have := h5.2.1 (t - max 624 key.size) (by omega)
  rw [show max 624 key.size + 623 + (t - max 624 key.size) = t + 623 by omega, Nat.add_mod_right] at this
  rw [this]
  congr 1; omega

/-! ### `random()` -/

/-- `_random_Random_random_impl`, _randommodule.c:188-193, in binary64: `a` and `b` are converted from `uint32_t`, and
`(a*67108864.0+b)*(1.0/9007199254740992.0)` is one product, one sum, one quotient of constants and one product, each
rounded. -/
def randomF64 (self : State) : F64 × State :=
  let (w1, self) := genrand self
  let (w2, self) := genrand self
  let a : UInt32 := w1 >>> 5
  let b : UInt32 := w2 >>> 6
  let lit (n : Nat) : F64 := F64.ofInt (n : Int)
  (F64.mul (F64.add (F64.mul (lit a.toNat) (lit 67108864)) (lit b.toNat)) (F64.div (lit 1) (lit 9007199254740992)), self)

/-- `f` draws two words. The top 27 bits of the first and the top 26 bits of the second are the numerator
`m = (w1 / 2^5) * 2^26 + w2 / 2^6`, below `2^53`, and the double returned is `m / 2^53`: that rational number itself, as no
operation rounds, and for `m = 0` the zero with the sign `+`. The state is the one after the two words. -/
def RandomIs (f : State → F64 × State) : Prop :=
  ∀ s : State,
    let w1 := genrand s
    let w2 := genrand w1.2
    let m : Nat := w1.1.toNat / 2 ^ 5 * 2 ^ 26 + w2.1.toNat / 2 ^ 6
    m < 2 ^ 53 ∧ (f s).2 = w2.2 ∧
    (f s).1.isFinite = true ∧ (f s).1.sign = false ∧ (f s).1.toRat = (m : Rat) / ((2 ^ 53 : Nat) : Rat) ∧
    (f s).1 = F64.ofRat ((m : Rat) / ((2 ^ 53 : Nat) : Rat))

/-- `random()` is that function. -/
def RandomDouble : Prop := RandomIs randomF64

theorem sign_of_pos {x : F64} (hx : x.isFinite = true) (h : 0 < x.toRat) : x.sign = false := by
  cases hs : x.sign
  · rfl
  · rw [F64.toRat_of_finite hx, hs] at h
    have := mantVal_nonneg x
    simp only [if_true] at h
    grind

theorem randomF64_val {a b : Nat} (ha : a < 2 ^ 27) (hb : b < 2 ^ 26) :
    F64.mul (F64.add (F64.mul (F64.ofInt (a : Int)) (F64.ofInt ((67108864 : Nat) : Int))) (F64.ofInt (b : Int)))
      (F64.div (F64.ofInt ((1 : Nat) : Int)) (F64.ofInt ((9007199254740992 : Nat) : Int))) =
    F64.ofRat (((a * 2 ^ 26 + b : Nat) : Rat) / ((2 ^ 53 : Nat) : Rat)) := by
  by_cases h0 : a * 2 ^ 26 + b = 0
  · have h1 : a = 0 := by omega
    have h2 : b = 0 := by omega
    subst h1 h2
    decide +kernel
  · have p0 : pw 0 = 1 := by simp [pw]
    have cast (n : Nat) : (((n : Nat) : Int) : Rat) = (n : Rat) := rfl
    have hva : HasVal (F64.ofInt (a : Int)) (a : Rat) := ofInt_hasVal (by simp; omega)
    have hvb : HasVal (F64.ofInt (b : Int)) (b : Rat) := ofInt_hasVal (by simp; omega)
    have hvc : HasVal (F64.ofInt ((67108864 : Nat) : Int)) ((67108864 : Nat) : Rat) := ofInt_hasVal (by decide)
    have hvd : HasVal (F64.div (F64.ofInt ((1 : Nat) : Int)) (F64.ofInt ((9007199254740992 : Nat) : Int)))
        (1 / ((2 ^ 53 : Nat) : Rat)) := by unfold HasVal; decide +kernel
    have h1 := mul_hasVal hva hvc (N := a * 2 ^ 26) (e := 0) (by omega) (by omega) (by omega)
      (by rw [p0, Rat.mul_one, Rat.natCast_mul])
    have e2 : (a : Rat) * ((67108864 : Nat) : Rat) + (b : Rat) = ((a * 2 ^ 26 + b : Nat) : Rat) := by
      rw [Rat.natCast_add, Rat.natCast_mul]
    have h2 := add_hasVal h1 hvb (N := a * 2 ^ 26 + b) (e := 0) (by omega) (by omega) (by omega)
      (by rw [p0, Rat.mul_one, e2])
    rw [e2] at h2
    have e3 : ((a * 2 ^ 26 + b : Nat) : Rat) * (1 / ((2 ^ 53 : Nat) : Rat)) =
        ((a * 2 ^ 26 + b : Nat) : Rat) / ((2 ^ 53 : Nat) : Rat) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul]
    rw [mul_of_finite h2.1 hvd.1, h2.2, hvd.2, e3, if_neg]
    intro h
    rw [Rat.div_def] at h
    rcases Rat.mul_eq_zero.1 h with h | h
    · exact h0 (by exact_mod_cast h)
    · revert h; decide +kernel

theorem randomDouble_proven : RandomDouble := by
  intro s
  dsimp only
  have h1 := (genrand s).1.toNat_lt
  have h2 := (genrand (genrand s).2).1.toNat_lt
  have ha : (genrand s).1.toNat / 2 ^ 5 < 2 ^ 27 := by omega
  have hb : (genrand (genrand s).2).1.toNat / 2 ^ 6 < 2 ^ 26 := by omega
  have e : (randomF64 s).1 = F64.ofRat ((((genrand s).1.toNat / 2 ^ 5 * 2 ^ 26 +
      (genrand (genrand s).2).1.toNat / 2 ^ 6 : Nat) : Rat) / ((2 ^ 53 : Nat) : Rat)) := by
    rw [← randomF64_val ha hb, ← shr5, ← shr6]
    rfl
  generalize (genrand s).1.toNat / 2 ^ 5 = a at ha e ⊢
  generalize (genrand (genrand s).2).1.toNat / 2 ^ 6 = b at hb e ⊢
  have hm : a * 2 ^ 26 + b < 2 ^ 53 := by omega
  have e3 : ((a * 2 ^ 26 + b : Nat) : Rat) / ((2 ^ 53 : Nat) : Rat) = ((a * 2 ^ 26 + b : Nat) : Rat) * pw (-53) := by
    rw [show (-53 : Int) = -((53 : Nat) : Int) by rfl, pw_neg, pw_natCast, Rat.div_def]
  have hv := ofRat_grid_pos (N := a * 2 ^ 26 + b) (e := -53) hm (by omega) (by omega)
  rw [← e3] at hv
  refine ⟨hm, rfl, by rw [e]; exact hv.1, ?_, by rw [e]; exact hv.2, e⟩
  rw [e]
  by_cases h0 : a * 2 ^ 26 + b = 0
  · rw [h0]; decide +kernel
  · refine sign_of_pos hv.1 ?_
    rw [hv.2, e3]
    refine Rat.mul_pos ?_ (pw_pos _)
    have : (0 : Rat) < ((a * 2 ^ 26 + b : Nat) : Rat) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    exact this

/-! ### `getrandbits` on a `uint64_t` -/

/-- `f mallocOk k self` for a `uint64_t` `k`, with `w i` the `i`-th word that `genrand_uint32` returns from here on and
`m = (k - 1) / 32`: `k = 0` gives 0 and draws nothing; `0 < k <= 32` gives the top `k` bits of the next word; a larger `k`
gives `m` whole words, the first one lowest, and above them the top `k - 32 * m` bits of one more. The state is the one after
the words used. When there is no memory for `m + 1` words it is a `MemoryError` and nothing is drawn. -/
def GetrandbitsIs (f : (Nat → Bool) → Nat → State → Py Nat × State) : Prop :=
  ∀ (mallocOk : Nat → Bool) (k : Nat) (s : State), k < 2 ^ 64 →
    let w := fun i => (genrand (advance i s)).1.toNat
    let m := (k - 1) / 32
    (k = 0 → f mallocOk k s = (.ok 0, s)) ∧
    (0 < k → k ≤ 32 → f mallocOk k s = (.ok (w 0 / 2 ^ (32 - k)), advance 1 s)) ∧
    (32 < k → mallocOk (4 * (m + 1)) = false → f mallocOk k s = (.error (.named "MemoryError" ""), s)) ∧
    (32 < k → mallocOk (4 * (m + 1)) = true → f mallocOk k s =
      (.ok (((List.range m).map fun i => w i * 2 ^ (32 * i)).sum + w m / 2 ^ (32 * (m + 1) - k) * 2 ^ (32 * m)),
        advance (m + 1) s))

/-- `_random_Random_getrandbits_impl` is that function. -/
def GetrandbitsBits : Prop := GetrandbitsIs getrandbitsImpl

theorem fillWords_sum : ∀ (m k : Nat) (s : State), 32 * m < k → k ≤ 32 * (m + 1) →
    wordsToNat (fillWords (m + 1) k s).1 =
      ((List.range m).map fun i => (genrand (advance i s)).1.toNat * 2 ^ (32 * i)).sum +
        (genrand (advance m s)).1.toNat / 2 ^ (32 * (m + 1) - k) * 2 ^ (32 * m)
  | 0, k, s, h1, h2 => by
    simp only [fillWords, wordsToNat, List.range_zero, List.map_nil, List.sum_nil, advance, Nat.mul_zero, Nat.pow_zero,
      Nat.mul_one, Nat.zero_add, Nat.add_zero]
    split
    · rw [shr_toNat _ _ (by omega)]
    · rw [show 32 - k = 0 by omega, Nat.pow_zero, Nat.div_one]
  | m + 1, k, s, h1, h2 => by
    have ih := fillWords_sum m (k - 32) (genrand s).2 (by omega) (by omega)
    rw [fillWords]
    dsimp only
    rw [if_neg (by omega), wordsToNat, ih, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [advance, Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_add]
    have hp : ∀ i, 2 ^ (32 * i + 32 * 1) = 2 ^ 32 * 2 ^ (32 * i) := fun i => by rw [Nat.add_comm, Nat.pow_add]
    have hs : ((List.range m).map ((fun i => (genrand (advance i s)).1.toNat * 2 ^ (32 * i)) ∘ Nat.succ)).sum =
        2 ^ 32 * ((List.range m).map fun i => (genrand (advance i (genrand s).2)).1.toNat * 2 ^ (32 * i)).sum := by
      generalize List.range m = l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add, Function.comp, Nat.succ_eq_add_one, advance]
        rw [hp a, Nat.mul_left_comm]
    rw [hs, hp m,
      show 32 * m + 32 * 1 + 32 * 1 - k = 32 * m + 32 * 1 - (k - 32) by omega, Nat.mul_left_comm (2 ^ 32), Nat.add_assoc]

theorem getrandbitsBits_proven : GetrandbitsBits := by
  intro mallocOk k s hk
  dsimp only
  have hmax : ¬ (k - 1) / 32 + 1 > maxWords := by unfold maxWords; omega
  refine ⟨fun h => by simp [getrandbitsImpl, h], fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · unfold getrandbitsImpl
    rw [if_neg (by omega), if_pos h2]
    simp only [shr_toNat _ _ (show 32 - k < 32 by omega), advance]
  · rw [Nat.mul_comm] at h2
    unfold getrandbitsImpl
    rw [if_neg (by omega), if_neg (by omega), if_neg hmax]
    simp only [h2, Bool.not_false, if_true]
  · rw [Nat.mul_comm] at h2
    unfold getrandbitsImpl
    rw [if_neg (by omega), if_neg (by omega), if_neg hmax]
    simp only [h2, Bool.not_true, Bool.false_eq_true, if_false]
    rw [fillWords_sum _ k s (by omega) (by omega), fillWords_state]

end PyLean.CoreLibs.Rand
