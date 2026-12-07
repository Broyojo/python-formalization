import PyLean.UnicodeObj.ObjectWriter

/-!
`find_first_nonascii` (Objects/unicodeobject.c:5040-5100), `load_unaligned` (:4986-5028) and
`ascii_decode` (:5154-5184) at the word level, as a 64-bit little-endian build with `ctz` compiles
them (`SIZEOF_SIZE_T == 8`, `PY_LITTLE_ENDIAN && HAVE_CTZ`; the `#else` branches are not compiled
there and are not modelled): eight bytes read as one `size_t`, masked with `ASCII_CHAR_MASK`
(:4947), and `(ctz(u) - 7) / 8` for the index of the first byte with its top bit set.

The start address matters: after the first unaligned read `p` moves to the next multiple of 8
(`_Py_ALIGN_DOWN(p + SIZEOF_SIZE_T, SIZEOF_SIZE_T)`), and `ascii_decode` takes its own word loop
only when both `start` and `dest` are aligned. Addresses are parameters, any value.

Both are proved equal, for every byte string and every address, to the byte-level spec
`asciiPrefix` (ObjectWriter.lean): the bytes before the first one >= 0x80.
-/

namespace PyLean.UnicodeObj.AsciiWord

open PyLean PyLean.UnicodeObj

/-- Bytes as a little-endian unsigned integer. -/
def wordLE : List Nat → Nat
  | [] => 0
  | b :: bs => b + 256 * wordLE bs

/-- `ASCII_CHAR_MASK`, :4947. -/
def asciiCharMask : Nat := 0x8080808080808080

/-- `__builtin_ctzll`: the number of trailing zero bits (`fuel` bits looked at; 64 for a word). -/
def ctzF : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, u => if u % 2 = 1 then 0 else 1 + ctzF f (u / 2)

def ctz (u : Nat) : Nat := ctzF 64 u

/-- `load_unaligned(p, size)`, :4986-5028: `p[0..size)` little-endian, at most 8 bytes. -/
def loadUnaligned (p : List Nat) (size : Nat) : Nat := wordLE (p.take (min size 8))

/-- `*(const size_t *)p` and `memcpy(&u, p, sizeof(size_t))`. -/
def readWord (b : Bytes) (p : Nat) : Nat := wordLE ((b.drop p).take 8)

/-- `while (p <= e)` of `find_first_nonascii`, :5068-5081: `.inl` the index found, `.inr p` where
the loop stopped. `none` only when the fuel runs out. -/
def ffnWords (b : Bytes) (e : Nat) : Nat → Nat → Option (Nat ⊕ Nat)
  | 0, _ => none
  | f + 1, p =>
    if p ≤ e then
      let u := readWord b p &&& asciiCharMask
      if u ≠ 0 then some (.inl (p + (ctz u - 7) / 8)) else ffnWords b e f (p + 8)
    else some (.inr p)

/-- `find_first_nonascii(start, end)`, :5040-5100; `addr` is the address of `start`. -/
def findFirstNonascii (b : Bytes) (addr : Nat) : Option Nat :=
  let n := b.length
  -- :5083-5090
  let tail (p : Nat) : Nat :=
    let u := loadUnaligned (b.drop p) (n - p) &&& asciiCharMask
    if u ≠ 0 then p + (ctz u - 7) / 8 else n
  if n ≥ 8 then
    -- :5051-5057
    let u := readWord b 0 &&& asciiCharMask
    if u ≠ 0 then some ((ctz u - 7) / 8)
    else
      let p := (addr + 8) / 8 * 8 - addr
      match ffnWords b (n - 8) (n + 1) p with
      | none => none
      | some (.inl i) => some i
      | some (.inr p) => some (tail p)
  else some (tail 0)

/-- The aligned word loop of `ascii_decode`, :5164-5171. -/
def adWords (b : Bytes) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, p =>
    if p + 8 ≤ b.length then
      if readWord b p &&& asciiCharMask ≠ 0 then some p else adWords b f (p + 8)
    else some p

/-- The byte loop of `ascii_decode`, :5172-5176. -/
def adBytes (b : Bytes) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, p =>
    if p < b.length then
      if b.getD p 0 &&& 0x80 ≠ 0 then some p else adBytes b f (p + 1)
    else some p

/-- `ascii_decode(start, end, dest)`, :5154-5184: the count returned, and the bytes written to
`dest` (word copies and byte copies in the aligned path, `memcpy` otherwise). -/
def asciiDecodeW (b : Bytes) (addr destAddr : Nat) : Option (Nat × Bytes) :=
  if addr % 8 = 0 ∧ destAddr % 8 = 0 then
    match adWords b (b.length + 1) 0 with
    | none => none
    | some p =>
      match adBytes b (b.length + 1) p with
      | none => none
      | some p => some (p, b.take p)
  else
    match findFirstNonascii b addr with
    | none => none
    | some pos => some (pos, b.take pos)

/-! ## Bits -/

theorem land_step (b c x y : Nat) (hb : b < 256) (hc : c < 256) :
    (b + 256 * x) &&& (c + 256 * y) = (b &&& c) + 256 * (x &&& y) := by
  have e1 : b + 256 * x = 2 ^ 8 * x + b := by omega
  have e2 : c + 256 * y = 2 ^ 8 * y + c := by omega
  have e3 : (b &&& c) + 256 * (x &&& y) = 2 ^ 8 * (x &&& y) + (b &&& c) := by omega
  rw [e1, e2, e3]
  apply Nat.eq_of_testBit_eq
  intro j
  have hbc : (b &&& c) < 2 ^ 8 := Nat.and_lt_two_pow b (by omega)
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_mul_add _ (by omega),
    Nat.testBit_two_pow_mul_add _ hbc]
  split <;> simp [Nat.testBit_and]

theorem land_split (k x y b c : Nat) (hb : b < 2 ^ k) (hc : c < 2 ^ k) :
    (2 ^ k * x + b) &&& (2 ^ k * y + c) = 2 ^ k * (x &&& y) + (b &&& c) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have hbc : (b &&& c) < 2 ^ k := Nat.and_lt_two_pow b hc
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hc,
    Nat.testBit_two_pow_mul_add _ hbc]
  split <;> simp [Nat.testBit_and]

theorem byte_mask (x : Nat) (hx : x < 256) : x &&& 128 = if x < 128 then 0 else 128 := by
  have h : x &&& 128 = (2 ^ 7 * (x / 128) + x % 128) &&& (2 ^ 7 * 1 + 0) := by
    congr 1; omega
  rw [h, land_split 7 _ _ _ _ (by omega) (by decide), Nat.and_zero, Nat.add_zero]
  by_cases hq : x < 128
  · rw [show x / 128 = 0 by omega, if_pos hq]; rfl
  · rw [show x / 128 = 1 by omega, if_neg hq]; rfl

theorem mask_eq : asciiCharMask = wordLE (List.replicate 8 128) := by decide

theorem land_mask : ∀ (bs : List Nat) (k : Nat), (∀ x ∈ bs, x < 256) → bs.length ≤ k →
    wordLE bs &&& wordLE (List.replicate k 128) = wordLE (bs.map fun x => if x < 128 then 0 else 128) := by
  intro bs
  induction bs with
  | nil => intro k _ _; simp [wordLE]
  | cons b bs ih =>
    intro k hv hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    have hb := hv b List.mem_cons_self
    simp only [wordLE, List.replicate_succ, List.map_cons]
    rw [land_step b 128 _ _ hb (by omega), byte_mask b hb,
      ih k (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (by simp at hk; omega)]

theorem masked (bs : List Nat) (hv : ∀ x ∈ bs, x < 256) (hk : bs.length ≤ 8) :
    wordLE bs &&& asciiCharMask = wordLE (bs.map fun x => if x < 128 then 0 else 128) := by
  rw [mask_eq]; exact land_mask bs 8 hv hk

theorem ctzF_two_pow (u : Nat) : ∀ (k f : Nat), ctzF (f + k) (2 ^ k * u) = k + ctzF f u := by
  intro k
  induction k with
  | zero => intro f; simp
  | succ k ih =>
    intro f
    rw [show f + (k + 1) = (f + k) + 1 by omega]
    have e : 2 ^ (k + 1) * u = 2 * (2 ^ k * u) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    rw [e]
    generalize 2 ^ k * u = v at ih ⊢
    simp only [ctzF]
    rw [if_neg (by omega), show 2 * v / 2 = v by omega, ih]
    omega

theorem wordLE_zero (bs : List Nat) (h : ∀ x ∈ bs, x = 0) : wordLE bs = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [wordLE, h b List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem tw_cons_lt (a : Nat) (t : List Nat) (h : a < 128) :
    (a :: t).takeWhile (· < 128) = a :: t.takeWhile (· < 128) := by simp [List.takeWhile_cons, h]

theorem tw_cons_ge (a : Nat) (t : List Nat) (h : ¬ a < 128) : (a :: t).takeWhile (· < 128) = [] := by
  simp [List.takeWhile_cons, h]

theorem tw_len_lt (l : List Nat) (h : ∃ x ∈ l, 128 ≤ x) : (l.takeWhile (· < 128)).length < l.length := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    by_cases ha : a < 128
    · rw [tw_cons_lt a t ha]
      have : ∃ x ∈ t, 128 ≤ x := by
        obtain ⟨x, hx, hx2⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ⟨x, hx, hx2⟩
      have := ih this
      simp only [List.length_cons]; omega
    · rw [tw_cons_ge a t ha]; simp

theorem tw_self (l : List Nat) (h : ∀ x ∈ l, x < 128) : l.takeWhile (· < 128) = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [tw_cons_lt a t (h a List.mem_cons_self), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem take_tw (l : List Nat) : l.take (l.takeWhile (· < 128)).length = l.takeWhile (· < 128) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a < 128
    · rw [tw_cons_lt a t ha]; simp only [List.length_cons, List.take_succ_cons, ih]
    · rw [tw_cons_ge a t ha]; rfl

/-- The masked word of bytes with a non-ASCII one: nonzero, and `ctz` finds the first. -/
theorem ctz_masked : ∀ (bs : List Nat) (f : Nat), (∃ x ∈ bs, 128 ≤ x) →
    8 * (bs.takeWhile (· < 128)).length + 8 ≤ f →
    wordLE (bs.map fun x => if x < 128 then 0 else 128) ≠ 0 ∧
    ctzF f (wordLE (bs.map fun x => if x < 128 then 0 else 128)) = 8 * (bs.takeWhile (· < 128)).length + 7 := by
  intro bs
  induction bs with
  | nil => intro f h; simp at h
  | cons b bs ih =>
    intro f hex hf
    simp only [List.map_cons, wordLE]
    by_cases hb : b < 128
    · have hex' : ∃ x ∈ bs, 128 ≤ x := by
        obtain ⟨x, hx, hx2⟩ := hex
        rcases List.mem_cons.1 hx with rfl | hx
        · omega
        · exact ⟨x, hx, hx2⟩
      rw [tw_cons_lt b bs hb] at hf ⊢
      simp only [List.length_cons] at hf ⊢
      obtain ⟨i1, i2⟩ := ih (f - 8) hex' (by omega)
      rw [if_pos hb]
      refine ⟨by omega, ?_⟩
      have := ctzF_two_pow (wordLE (bs.map fun x => if x < 128 then 0 else 128)) 8 (f - 8)
      rw [show f - 8 + 8 = f by omega] at this
      rw [show 0 + 256 * wordLE (bs.map fun x => if x < 128 then 0 else 128) =
        2 ^ 8 * wordLE (bs.map fun x => if x < 128 then 0 else 128) by omega, this, i2]
      omega
    · rw [tw_cons_ge b bs hb] at hf ⊢
      simp only [List.length_nil] at hf ⊢
      rw [if_neg hb]
      refine ⟨by omega, ?_⟩
      have := ctzF_two_pow (2 * wordLE (bs.map fun x => if x < 128 then 0 else 128) + 1) 7 (f - 7)
      rw [show f - 7 + 7 = f by omega] at this
      rw [show 128 + 256 * wordLE (bs.map fun x => if x < 128 then 0 else 128) =
        2 ^ 7 * (2 * wordLE (bs.map fun x => if x < 128 then 0 else 128) + 1) by omega, this]
      obtain ⟨g, hg⟩ : ∃ g, f - 7 = g + 1 := ⟨f - 8, by omega⟩
      rw [hg]
      simp only [ctzF]
      rw [if_pos (by omega)]

/-- One masked read of up to eight bytes: zero exactly when they are all ASCII, and otherwise
`(ctz(u) - 7) / 8` is the index of the first non-ASCII byte. -/
theorem chunk_spec (bs : List Nat) (hv : ∀ x ∈ bs, x < 256) (hk : bs.length ≤ 8) :
    ((wordLE bs &&& asciiCharMask) = 0 ↔ ∀ x ∈ bs, x < 128) ∧
    ((wordLE bs &&& asciiCharMask) ≠ 0 → (ctz (wordLE bs &&& asciiCharMask) - 7) / 8 =
      (bs.takeWhile (· < 128)).length) := by
  rw [masked bs hv hk]
  by_cases hall : ∀ x ∈ bs, x < 128
  · have : wordLE (bs.map fun x => if x < 128 then 0 else 128) = 0 :=
      wordLE_zero _ (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        simp [hall y hy])
    exact ⟨⟨fun _ => hall, fun _ => this⟩, fun h => absurd this h⟩
  · have hex : ∃ x ∈ bs, 128 ≤ x := by
      apply Classical.byContradiction
      intro hn; apply hall; intro x hx
      apply Classical.byContradiction; intro h2; exact hn ⟨x, hx, by omega⟩
    have htw := tw_len_lt bs hex
    obtain ⟨c1, c2⟩ := ctz_masked bs 64 hex (by omega)
    refine ⟨⟨fun h => absurd h c1, fun h => absurd h hall⟩, fun _ => ?_⟩
    unfold ctz; rw [c2]; omega

/-! ## Lists -/

theorem takeWhile_split (l : List Nat) (p : Nat) (h : ∀ x ∈ l.take p, x < 128) (hp : p ≤ l.length) :
    (l.takeWhile (· < 128)).length = p + ((l.drop p).takeWhile (· < 128)).length := by
  induction l generalizing p with
  | nil => simp at hp; subst hp; simp
  | cons a t ih =>
    cases p with
    | zero => simp
    | succ p =>
      have ha : a < 128 := h a (by simp)
      rw [tw_cons_lt a t ha, List.length_cons, List.drop_succ_cons,
        ih p (fun x hx => h x (by simp [hx])) (by simp at hp; omega)]
      omega

theorem takeWhile_chunk (l : List Nat) (k : Nat) (hex : ∃ x ∈ l.take k, 128 ≤ x) :
    (l.takeWhile (· < 128)).length = ((l.take k).takeWhile (· < 128)).length := by
  induction l generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp at hex
    | succ k =>
      simp only [List.take_succ_cons]
      by_cases ha : a < 128
      · rw [tw_cons_lt a t ha, tw_cons_lt a _ ha, List.length_cons, List.length_cons]
        rw [ih k (by
          obtain ⟨x, hx, hx2⟩ := hex
          simp only [List.take_succ_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · exact ⟨x, hx, hx2⟩)]
      · rw [tw_cons_ge a t ha, tw_cons_ge a _ ha]

theorem take_all_ascii (l : List Nat) (p k : Nat) (h1 : ∀ x ∈ l.take p, x < 128)
    (h2 : ∀ x ∈ (l.drop p).take k, x < 128) : ∀ x ∈ l.take (p + k), x < 128 := by
  intro x hx
  rw [List.take_add] at hx
  rcases List.mem_append.1 hx with h | h
  · exact h1 x h
  · exact h2 x h

/-- One read at `p`, after only ASCII bytes: if it finds a non-ASCII byte, its index is the
spec's; if not, the bytes it covered are ASCII. -/
theorem read_at (b : Bytes) (hv : Bytes.Valid b) (p k : Nat) (hk : k ≤ 8) (hp : p ≤ b.length)
    (h1 : ∀ x ∈ b.take p, x < 128) :
    ((wordLE ((b.drop p).take k) &&& asciiCharMask) ≠ 0 →
      p + (ctz (wordLE ((b.drop p).take k) &&& asciiCharMask) - 7) / 8 = (asciiPrefix b).length) ∧
    ((wordLE ((b.drop p).take k) &&& asciiCharMask) = 0 → ∀ x ∈ b.take (p + k), x < 128) := by
  have hvc : ∀ x ∈ (b.drop p).take k, x < 256 :=
    fun x hx => hv x (List.mem_of_mem_drop (List.mem_of_mem_take hx))
  have hl : ((b.drop p).take k).length ≤ 8 := by simp; omega
  obtain ⟨c1, c2⟩ := chunk_spec _ hvc hl
  refine ⟨fun hn => ?_, fun hz => take_all_ascii b p k h1 (c1.1 hz)⟩
  rw [c2 hn, asciiPrefix, takeWhile_split b p h1 hp, takeWhile_chunk (b.drop p) k ?_]
  apply Classical.byContradiction
  intro hno
  apply hn
  apply c1.2
  intro x hx
  apply Classical.byContradiction
  intro h
  exact hno ⟨x, hx, by omega⟩

theorem prefix_le (b : Bytes) (p : Nat) (h : ∀ x ∈ b.take p, x < 128) (hp : p ≤ b.length) :
    p ≤ (asciiPrefix b).length := by
  rw [asciiPrefix, takeWhile_split b p h hp]; omega

theorem prefix_all (b : Bytes) (h : ∀ x ∈ b, x < 128) : (asciiPrefix b).length = b.length := by
  rw [asciiPrefix, tw_self b h]

/-! ## `find_first_nonascii` -/

theorem ffnWords_spec (b : Bytes) (hv : Bytes.Valid b) (h8 : 8 ≤ b.length) :
    ∀ (f p : Nat), (∀ x ∈ b.take p, x < 128) → p ≤ b.length → b.length < p + 8 * f →
      ffnWords b (b.length - 8) f p = some (.inl (asciiPrefix b).length) ∨
      ∃ p', ffnWords b (b.length - 8) f p = some (.inr p') ∧ (∀ x ∈ b.take p', x < 128) ∧
        p' ≤ b.length ∧ b.length < p' + 8 := by
  intro f
  induction f with
  | zero => intro p _ hp hf; omega
  | succ f ih =>
    intro p h1 hp hf
    simp only [ffnWords]
    by_cases hle : p ≤ b.length - 8
    · rw [if_pos hle]
      obtain ⟨r1, r2⟩ := read_at b hv p 8 (Nat.le_refl 8) hp h1
      unfold readWord
      by_cases hz : (wordLE ((b.drop p).take 8) &&& asciiCharMask) = 0
      · rw [if_neg (by simpa using hz)]
        exact ih (p + 8) (r2 hz) (by omega) (by omega)
      · rw [if_pos hz]
        left; rw [r1 hz]
    · rw [if_neg hle]
      right; exact ⟨p, rfl, h1, hp, by omega⟩

/-- `find_first_nonascii` returns the length of the ASCII prefix, for every byte string and every
start address. -/
def FindFirstNonasciiSpec : Prop :=
  ∀ (b : Bytes) (addr : Nat), Bytes.Valid b → findFirstNonascii b addr = some (asciiPrefix b).length

theorem tail_spec (b : Bytes) (hv : Bytes.Valid b) (p : Nat) (h1 : ∀ x ∈ b.take p, x < 128)
    (hp : p ≤ b.length) (h8 : b.length < p + 8) :
    (let u := loadUnaligned (b.drop p) (b.length - p) &&& asciiCharMask
     if u ≠ 0 then p + (ctz u - 7) / 8 else b.length) = (asciiPrefix b).length := by
  dsimp only
  unfold loadUnaligned
  rw [show min (b.length - p) 8 = b.length - p by omega]
  obtain ⟨r1, r2⟩ := read_at b hv p (b.length - p) (by omega) hp h1
  by_cases hz : (wordLE ((b.drop p).take (b.length - p)) &&& asciiCharMask) = 0
  · rw [if_neg (by simpa using hz)]
    have := r2 hz
    rw [show p + (b.length - p) = b.length by omega, List.take_length] at this
    exact (prefix_all b this).symm
  · rw [if_pos hz]; exact r1 hz

theorem findFirstNonascii_proven : FindFirstNonasciiSpec := by
  intro b addr hv
  unfold findFirstNonascii
  dsimp only
  by_cases h8 : b.length ≥ 8
  · rw [if_pos h8]
    have h0 : ∀ x ∈ b.take 0, x < 128 := by simp
    obtain ⟨r1, r2⟩ := read_at b hv 0 8 (Nat.le_refl 8) (Nat.zero_le _) h0
    simp only [List.drop_zero, Nat.zero_add] at r1 r2
    unfold readWord
    simp only [List.drop_zero]
    by_cases hz : (wordLE (b.take 8) &&& asciiCharMask) = 0
    · rw [if_neg (by simpa using hz)]
      have ha := r2 hz
      have hp1 : (addr + 8) / 8 * 8 - addr ≤ 8 := by omega
      have hp2 : 1 ≤ (addr + 8) / 8 * 8 - addr := by omega
      have hpa : ∀ x ∈ b.take ((addr + 8) / 8 * 8 - addr), x < 128 :=
        fun x hx => ha x (List.take_subset_take_left _ hp1 hx)
      rcases ffnWords_spec b hv h8 (b.length + 1) _ hpa (by omega) (by omega) with h | ⟨p', h, hp', hl, hlt⟩
      · rw [h]
      · rw [h]; dsimp only
        rw [tail_spec b hv p' hp' hl hlt]
    · rw [if_pos hz]; exact congrArg some (r1 hz)
  · rw [if_neg h8]
    exact congrArg some (tail_spec b hv 0 (by simp) (Nat.zero_le _) (by omega))

/-! ## `ascii_decode` -/

theorem adWords_spec (b : Bytes) (hv : Bytes.Valid b) :
    ∀ (f p : Nat), (∀ x ∈ b.take p, x < 128) → p ≤ b.length → b.length < p + 8 * f →
      ∃ p', adWords b f p = some p' ∧ (∀ x ∈ b.take p', x < 128) ∧ p' ≤ b.length := by
  intro f
  induction f with
  | zero => intro p _ hp hf; omega
  | succ f ih =>
    intro p h1 hp hf
    simp only [adWords]
    by_cases hle : p + 8 ≤ b.length
    · rw [if_pos hle]
      obtain ⟨_, r2⟩ := read_at b hv p 8 (Nat.le_refl 8) hp h1
      unfold readWord
      by_cases hz : (wordLE ((b.drop p).take 8) &&& asciiCharMask) = 0
      · rw [if_neg (by simpa using hz)]
        exact ih (p + 8) (r2 hz) (by omega) (by omega)
      · rw [if_pos hz]; exact ⟨p, rfl, h1, hp⟩
    · rw [if_neg hle]; exact ⟨p, rfl, h1, hp⟩

theorem adBytes_spec (b : Bytes) (hv : Bytes.Valid b) :
    ∀ (f p : Nat), (∀ x ∈ b.take p, x < 128) → p ≤ b.length → b.length < p + f →
      adBytes b f p = some (asciiPrefix b).length := by
  intro f
  induction f with
  | zero => intro p _ hp hf; omega
  | succ f ih =>
    intro p h1 hp hf
    simp only [adBytes]
    by_cases hlt : p < b.length
    · rw [if_pos hlt]
      have hx : b.getD p 0 = b[p] := by simp [hlt]
      have hb : b[p] < 256 := hv _ (List.getElem_mem hlt)
      rw [hx, byte_mask _ hb]
      by_cases ha : b[p] < 128
      · rw [if_pos ha, if_neg (by simp)]
        apply ih (p + 1) _ (by omega) (by omega)
        intro x hx
        rw [List.take_succ] at hx
        rcases List.mem_append.1 hx with h | h
        · exact h1 x h
        · simp [hlt] at h; rw [h]; exact ha
      · rw [if_neg ha, if_pos (by simp)]
        congr 1
        rw [asciiPrefix, takeWhile_split b p h1 hp]
        have : b.drop p = b[p] :: b.drop (p + 1) := (List.drop_eq_getElem_cons hlt)
        rw [this, tw_cons_ge _ _ ha]; rfl
    · rw [if_neg hlt]
      have hpe : p = b.length := by omega
      subst hpe
      rw [List.take_length] at h1
      exact congrArg some (prefix_all b h1).symm

/-- `ascii_decode` returns the length of the ASCII prefix and copies exactly those bytes to `dest`,
for every byte string and every pair of addresses, aligned or not. -/
def AsciiDecodeWordSpec : Prop :=
  ∀ (b : Bytes) (addr destAddr : Nat), Bytes.Valid b →
    asciiDecodeW b addr destAddr = some ((asciiPrefix b).length, asciiPrefix b)

theorem take_prefix (b : Bytes) : b.take (asciiPrefix b).length = asciiPrefix b := by
  unfold asciiPrefix; exact take_tw b

theorem asciiDecodeW_proven : AsciiDecodeWordSpec := by
  intro b addr destAddr hv
  unfold asciiDecodeW
  split
  · obtain ⟨p, hw, h1, hp⟩ := adWords_spec b hv (b.length + 1) 0 (by simp) (Nat.zero_le _) (by omega)
    rw [hw]
    dsimp only
    rw [adBytes_spec b hv (b.length + 1) p h1 hp (by omega)]
    dsimp only
    rw [take_prefix]
  · rw [findFirstNonascii_proven b addr hv]
    dsimp only
    rw [take_prefix]

end PyLean.UnicodeObj.AsciiWord
