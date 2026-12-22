import PyLean.UnicodeObj.CodecAsciiWord
import PyLean.UnicodeObj.CodecUtf8Spec

/-!
`utf8_count_codepoints` (Objects/unicodeobject.c:5118-5151), with `scalar_utf8_start_char`
(:5103-5107), `vector_utf8_start_chars` (:5110-5113) and both `ctz` (:4962-4965 for GCC and
clang, :4969-4978 for MSVC), CPython 3.15.2.

`unicode_decode_utf8` (:5367) calls `utf8_count_codepoints` to size the string it then fills
without a bounds check (`utf8_decode` writes through `writer->data`), so the count must not be
smaller than the number of characters the decoder writes.

The build is 64-bit little-endian (`SIZEOF_SIZE_T == 8`, `ALIGNOF_SIZE_T == 8`); the 32-bit
`#elif` constants are not modelled. Pointers are the suffix of the input still to read, with
`addr` the address of the input's first byte (any value: the alignment loop depends on it).
`size_t` arithmetic is on the 64-bit pattern, `% 2 ^ 64` after each `+=`, and `vstart` is a
`Py_ssize_t`, so its `>>` is the arithmetic shift GCC and clang compile (`asr64`).

The theorem: for every byte string and every address, the word-at-a-time count equals the
byte-at-a-time count of bytes that are not continuation bytes (`0xxxxxxx` or `11xxxxxx`, the
comment at :5105), which for UTF-8 of scalar values is the number of code points.
-/

namespace PyLean.UnicodeObj.Utf8Count

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.AsciiWord

/-! ## `ctz` -/

/-- `ctz` for MSVC, :4969-4978: `_BitScanForward64(&pos, v)` searches the bits of `v` from bit 0
upward and stores the index of the first set one (`fuel` bits looked at, 64 for a `size_t`). -/
def bsfF : Nat → Nat → Nat → Nat
  | 0, _, i => i
  | f + 1, v, i => if v.testBit i then i else bsfF f v (i + 1)

def ctzMsvc (v : Nat) : Nat := bsfF 64 v 0

/-! ## The start-byte tests -/

/-- `scalar_utf8_start_char(ch)`, :5103-5107, on an `unsigned int` (`~ch` is `2^32 - 1 - ch`). -/
def scalarStart (ch : Nat) : Nat := (((2 ^ 32 - 1 - ch) >>> 7) ||| (ch >>> 6)) &&& 1

/-- `VECTOR_0101`, :4949. -/
def vector0101 : Nat := 0x0101010101010101

/-- `VECTOR_00FF`, :4950. -/
def vector00FF : Nat := 0x00ff00ff00ff00ff

/-- `vector_utf8_start_chars(v)`, :5110-5113, on a 64-bit `size_t`. -/
def vecStart (v : Nat) : Nat := (((2 ^ 64 - 1 - v) >>> 7) ||| (v >>> 6)) &&& vector0101

/-- `x >> k` on a `Py_ssize_t` held as its 64-bit pattern `x`: GCC and clang shift a negative
value arithmetically, filling the top `k` bits with ones. -/
def asr64 (x k : Nat) : Nat := if x < 2 ^ 63 then x >>> k else (x >>> k) + (2 ^ 64 - 2 ^ (64 - k))

/-! ## The loops -/

/-- `while (!_Py_IS_ALIGNED(s, ALIGNOF_SIZE_T)) len += scalar_utf8_start_char(*s++);`, :5123-5125.
`a` is the address of `rest`'s head. -/
def alignLoop : Nat → Nat → List Nat → Nat → Option (Nat × List Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, a, rest, len =>
    if a % 8 = 0 then some (a, rest, len)
    else alignLoop f (a + 1) (rest.drop 1) (len + scalarStart (rest.headD 0))

/-- `while (s + SIZEOF_SIZE_T <= e)`, :5133-5138: `lim` is `e - s`. -/
def innerLoop : Nat → List Nat → Nat → Nat → Option (List Nat × Nat)
  | 0, _, _, _ => none
  | f + 1, rest, lim, vstart =>
    if 8 ≤ lim then
      let v := wordLE (rest.take 8)
      let vs := vecStart v
      innerLoop f (rest.drop 8) (lim - 8) ((vstart + vs) % 2 ^ 64)
    else some (rest, vstart)

/-- The horizontal sum, :5139-5144. -/
def reduce (vstart : Nat) : Nat :=
  let v1 := ((vstart &&& vector00FF) + (asr64 vstart 8 &&& vector00FF)) % 2 ^ 64
  let v2 := (v1 + asr64 v1 16) % 2 ^ 64
  let v3 := (v2 + asr64 v2 32) % 2 ^ 64
  v3 &&& 0x7ff

/-- `while (s + SIZEOF_SIZE_T <= end)`, :5127-5145, with the cap of :5128-5131. -/
def outerLoop : Nat → List Nat → Nat → Option (List Nat × Nat)
  | 0, _, _ => none
  | f + 1, rest, len =>
    if 8 ≤ rest.length then
      let lim := if rest.length > 8 * 255 then 8 * 255 else rest.length
      match innerLoop 256 rest lim 0 with
      | none => none
      | some (rest', vstart) => outerLoop f rest' (len + reduce vstart)
    else some (rest, len)

/-- `while (s < end) len += scalar_utf8_start_char(*s++);`, :5147-5149. -/
def scalarLoop : Nat → List Nat → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, rest, len =>
    match rest with
    | [] => some len
    | c :: t => scalarLoop f t (len + scalarStart c)

/-- `utf8_count_codepoints(s, end)`, :5118-5151 (the `if` at :5122); `addr` is the address of `s`. `none` only if
the fuel runs out. -/
def utf8CountCodepoints (b : Bytes) (addr : Nat) : Option Nat :=
  let n := b.length
  let fuel := n + 9
  if 8 ≤ n then
    match alignLoop 8 addr b 0 with
    | none => none
    | some (_, rest, len) =>
      match outerLoop fuel rest len with
      | none => none
      | some (rest, len) => scalarLoop fuel rest len
  else scalarLoop fuel b 0

/-- The comment at :5105: a byte starts a character when it is `0xxxxxxx` or `11xxxxxx`. -/
def isStartByte (x : Nat) : Bool := decide (x < 0x80) || decide (0xC0 ≤ x)

/-! ## `ctz` is the index of the lowest set bit -/

theorem ctzF_low : ∀ (f u : Nat), 0 < u → u < 2 ^ f →
    u.testBit (ctzF f u) = true ∧ ∀ i < ctzF f u, u.testBit i = false := by
  intro f
  induction f with
  | zero => intro u h1 h2; simp at h2; omega
  | succ f ih =>
    intro u h1 h2
    simp only [ctzF]
    by_cases hu : u % 2 = 1
    · rw [if_pos hu]
      refine ⟨?_, fun i hi => by omega⟩
      rw [Nat.testBit_zero]; simp [hu]
    · rw [if_neg hu]
      have h3 : 0 < u / 2 := by omega
      have h4 : u / 2 < 2 ^ f := by rw [Nat.pow_succ] at h2; omega
      obtain ⟨a, b⟩ := ih (u / 2) h3 h4
      refine ⟨?_, fun i hi => ?_⟩
      · rw [Nat.add_comm, Nat.testBit_add_one]; exact a
      · cases i with
        | zero => rw [Nat.testBit_zero]; simp; omega
        | succ i => rw [Nat.testBit_add_one]; exact b i (by omega)

theorem bsfF_low : ∀ (f v i : Nat), (∃ j, i ≤ j ∧ j < i + f ∧ v.testBit j = true) →
    i ≤ bsfF f v i ∧ v.testBit (bsfF f v i) = true ∧ ∀ j, i ≤ j → j < bsfF f v i → v.testBit j = false := by
  intro f
  induction f with
  | zero => intro v i ⟨j, h1, h2, _⟩; omega
  | succ f ih =>
    intro v i ⟨j, h1, h2, h3⟩
    simp only [bsfF]
    by_cases hb : v.testBit i = true
    · rw [if_pos hb]; exact ⟨Nat.le_refl _, hb, fun j h1 h2 => by omega⟩
    · rw [if_neg hb]
      have hji : j ≠ i := fun e => hb (e ▸ h3)
      obtain ⟨a, b, c⟩ := ih v (i + 1) ⟨j, by omega, by omega, h3⟩
      refine ⟨by omega, b, fun k hk1 hk2 => ?_⟩
      by_cases hk : k = i
      · subst hk; simpa using hb
      · exact c k (by omega) hk2

theorem lowest_unique {v a b : Nat} (ha : v.testBit a = true) (hb : v.testBit b = true)
    (la : ∀ i < a, v.testBit i = false) (lb : ∀ i < b, v.testBit i = false) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [lb a h] at ha; simp at ha
  · exact h
  · rw [la b h] at hb; simp at hb

/-- Both `ctz` give the index of the lowest set bit of every nonzero `size_t` (the callers,
`find_first_nonascii` at :5055, :5073 and :5088, pass only nonzero masks; for 0 both are undefined). -/
def CtzSpec : Prop :=
  ∀ v : Nat, 0 < v → v < 2 ^ 64 →
    ctz v = ctzMsvc v ∧ v.testBit (ctz v) = true ∧ ∀ i < ctz v, v.testBit i = false

theorem ctzSpec_proven : CtzSpec := by
  intro v h1 h2
  obtain ⟨a1, a2⟩ := ctzF_low 64 v h1 h2
  obtain ⟨j, hj⟩ := Nat.exists_testBit_of_ne_zero (show v ≠ 0 by omega)
  have hj64 : j < 64 := by
    apply Classical.byContradiction
    intro hc
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (by omega)))] at hj
    simp at hj
  obtain ⟨_, b2, b3⟩ := bsfF_low 64 v 0 ⟨j, Nat.zero_le _, by omega, hj⟩
  refine ⟨?_, a1, a2⟩
  exact lowest_unique a1 b2 a2 (fun i hi => b3 i (Nat.zero_le _) hi)

/-! ## Bits of a little-endian word -/

theorem wordLE_lt : ∀ (l : List Nat), (∀ x ∈ l, x < 256) → wordLE l < 2 ^ (8 * l.length) := by
  intro l
  induction l with
  | nil => intro _; simp [wordLE]
  | cons a t ih =>
    intro hv
    have ha := hv a List.mem_cons_self
    have ht := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    simp only [wordLE, List.length_cons]
    rw [show 8 * (t.length + 1) = 8 * t.length + 8 by omega, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]
    generalize 2 ^ (8 * t.length) = P at ht ⊢
    omega

theorem testBit_wordLE : ∀ (l : List Nat), (∀ x ∈ l, x < 256) → ∀ j,
    (wordLE l).testBit j = (l.getD (j / 8) 0).testBit (j % 8) := by
  intro l
  induction l with
  | nil => intro _ j; simp [wordLE]
  | cons a t ih =>
    intro hv j
    have ha := hv a List.mem_cons_self
    have e : wordLE (a :: t) = 2 ^ 8 * wordLE t + a := by simp only [wordLE]; omega
    rw [e, Nat.testBit_two_pow_mul_add _ (by omega)]
    by_cases hj : j < 8
    · rw [if_pos hj, show j / 8 = 0 by omega, show j % 8 = j by omega]; simp
    · rw [if_neg hj, ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)),
        show j / 8 = (j - 8) / 8 + 1 by omega, show j % 8 = (j - 8) % 8 by omega]
      simp

theorem wordLE_add : ∀ (a b : List Nat), a.length = b.length →
    wordLE a + wordLE b = wordLE (List.zipWith (· + ·) a b) := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [wordLE]
  | cons x a ih =>
    intro b h
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.zipWith_cons_cons, wordLE]
      rw [← ih b (by simpa using h)]
      omega

theorem wordLE_compl : ∀ (l : List Nat), (∀ x ∈ l, x < 256) →
    wordLE (l.map (255 - ·)) + wordLE l + 1 = 2 ^ (8 * l.length) := by
  intro l
  induction l with
  | nil => intro _; simp [wordLE]
  | cons a t ih =>
    intro hv
    have ha := hv a List.mem_cons_self
    have ht := ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, wordLE, List.length_cons]
    rw [show 8 * (t.length + 1) = 8 * t.length + 8 by omega, Nat.pow_add]
    have : (2 : Nat) ^ 8 = 256 := rfl
    rw [this]
    generalize 2 ^ (8 * t.length) = P at ht ⊢
    omega

theorem getD_map_lt {l : List Nat} {i : Nat} (g : Nat → Nat) (h : i < l.length) :
    (l.map g).getD i 0 = g (l.getD i 0) := by
  rw [← List.getElem_eq_getD (h := by simpa using h), ← List.getElem_eq_getD (h := h)]; simp

theorem getD_ge {l : List Nat} {i : Nat} (h : l.length ≤ i) : l.getD i 0 = 0 := by
  simp [List.getD, List.getElem?_eq_none h]

set_option maxRecDepth 100000 in
theorem lane_bit : ∀ x < 256,
    ((255 - x).testBit 7 || x.testBit 6) = (scalarStart x).testBit 0 := by decide

set_option maxRecDepth 100000 in
theorem scalarStart_lt : ∀ x < 256, scalarStart x < 2 := by decide

set_option maxRecDepth 100000 in
theorem scalarStart_eq : ∀ x < 256, scalarStart x = if isStartByte x then 1 else 0 := by decide

theorem testBit_small {x k : Nat} (h : x < 2) (hk : 1 ≤ k) : x.testBit k = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le h (by
    calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk)

theorem vector0101_eq : vector0101 = wordLE (List.replicate 8 1) := by decide

/-- `vector_utf8_start_chars` of eight bytes is, lane by lane, `scalar_utf8_start_char` of each. -/
theorem vecStart_word (bs : List Nat) (hv : ∀ x ∈ bs, x < 256) (hl : bs.length = 8) :
    vecStart (wordLE bs) = wordLE (bs.map scalarStart) := by
  have hc := wordLE_compl bs hv
  rw [hl] at hc
  have hcomp : 2 ^ 64 - 1 - wordLE bs = wordLE (bs.map (255 - ·)) := by omega
  have hv1 : ∀ x ∈ bs.map (255 - ·), x < 256 := by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, _, rfl⟩ := hx; omega
  have hv2 : ∀ x ∈ List.replicate 8 1, x < 256 := by intro x hx; simp at hx; omega
  have hv3 : ∀ x ∈ bs.map scalarStart, x < 256 := by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
    have := scalarStart_lt y (hv y hy); omega
  unfold vecStart
  rw [hcomp, vector0101_eq]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
    testBit_wordLE _ hv1, testBit_wordLE _ hv, testBit_wordLE _ hv2, testBit_wordLE _ hv3]
  by_cases hi : j / 8 < 8
  · have hr : (List.replicate 8 1).getD (j / 8) 0 = 1 := by
      rw [← List.getElem_eq_getD (h := by simpa using hi), List.getElem_replicate]
    rw [hr]
    have hx := hv (bs.getD (j / 8) 0) (by
      rw [← List.getElem_eq_getD (h := by omega)]; exact List.getElem_mem _)
    by_cases h0 : j % 8 = 0
    · rw [show (7 + j) / 8 = j / 8 by omega, show (7 + j) % 8 = 7 by omega,
        show (6 + j) / 8 = j / 8 by omega, show (6 + j) % 8 = 6 by omega, h0,
        getD_map_lt _ (by omega), getD_map_lt _ (by omega), lane_bit _ hx]
      simp
    · rw [getD_map_lt (l := bs) scalarStart (by omega), testBit_small (scalarStart_lt _ hx) (by omega),
        testBit_small (show 1 < 2 by omega) (by omega)]
      simp
  · rw [getD_ge (l := bs.map scalarStart) (by simp; omega), getD_ge (l := List.replicate 8 1) (by simp; omega)]
    simp

/-! ## The horizontal sum -/

theorem wordLE8 (l0 l1 l2 l3 l4 l5 l6 l7 : Nat) :
    wordLE [l0, l1, l2, l3, l4, l5, l6, l7] =
      l0 + 2 ^ 8 * l1 + 2 ^ 16 * l2 + 2 ^ 24 * l3 + 2 ^ 32 * l4 + 2 ^ 40 * l5 + 2 ^ 48 * l6 +
        2 ^ 56 * l7 := by
  simp only [wordLE]; omega

theorem land_wordLE : ∀ (a c : List Nat), (∀ x ∈ a, x < 256) → (∀ x ∈ c, x < 256) →
    a.length = c.length → wordLE a &&& wordLE c = wordLE (List.zipWith (· &&& ·) a c) := by
  intro a
  induction a with
  | nil => intro c _ _ h; cases c <;> simp_all [wordLE]
  | cons x a ih =>
    intro c ha hc h
    cases c with
    | nil => simp at h
    | cons y c =>
      simp only [List.zipWith_cons_cons, wordLE]
      rw [land_step x y _ _ (ha x List.mem_cons_self) (hc y List.mem_cons_self),
        ih c (fun z hz => ha z (List.mem_cons_of_mem _ hz)) (fun z hz => hc z (List.mem_cons_of_mem _ hz))
          (by simpa using h)]

theorem vector00FF_eq : vector00FF = wordLE [255, 0, 255, 0, 255, 0, 255, 0] := by decide

theorem and255 (x : Nat) (h : x < 256) : x &&& 255 = x := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega

theorem and0 (x : Nat) : x &&& 0 = 0 := Nat.and_zero x

/-- The reduction of :5139-5144 sums eight lanes of at most 255 each. -/
theorem reduce_lanes (l0 l1 l2 l3 l4 l5 l6 l7 : Nat) (h0 : l0 < 256) (h1 : l1 < 256) (h2 : l2 < 256)
    (h3 : l3 < 256) (h4 : l4 < 256) (h5 : l5 < 256) (h6 : l6 < 256) (h7 : l7 < 256) :
    reduce (wordLE [l0, l1, l2, l3, l4, l5, l6, l7]) = l0 + l1 + l2 + l3 + l4 + l5 + l6 + l7 := by
  have hvL : ∀ x ∈ [l0, l1, l2, l3, l4, l5, l6, l7], x < 256 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have hvM : ∀ x ∈ [255, 0, 255, 0, 255, 0, 255, 0], x < 256 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  -- `vstart & VECTOR_00FF`
  have e1 : wordLE [l0, l1, l2, l3, l4, l5, l6, l7] &&& vector00FF = wordLE [l0, 0, l2, 0, l4, 0, l6, 0] := by
    rw [vector00FF_eq, land_wordLE _ _ hvL hvM rfl]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, and255 _ h0, and255 _ h2, and255 _ h4,
      and255 _ h6, and0]
  -- `vstart >> 8`: the arithmetic shift fills lane 7 with 0 or 255
  have e2 : ∃ t, t < 256 ∧ asr64 (wordLE [l0, l1, l2, l3, l4, l5, l6, l7]) 8 = wordLE [l1, l2, l3, l4, l5, l6, l7, t] := by
    unfold asr64
    rw [Nat.shiftRight_eq_div_pow]
    simp only [wordLE8]
    split
    · exact ⟨0, by omega, by omega⟩
    · exact ⟨255, by omega, by omega⟩
  obtain ⟨t, ht, e2⟩ := e2
  have hvT : ∀ x ∈ [l1, l2, l3, l4, l5, l6, l7, t], x < 256 := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; omega
  have e3 : asr64 (wordLE [l0, l1, l2, l3, l4, l5, l6, l7]) 8 &&& vector00FF = wordLE [l1, 0, l3, 0, l5, 0, l7, 0] := by
    rw [e2, vector00FF_eq, land_wordLE _ _ hvT hvM rfl]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, and255 _ h1, and255 _ h3, and255 _ h5,
      and255 _ h7, and0]
  unfold reduce
  simp only []
  rw [e1, e3]
  simp only [wordLE8]
  generalize hy : (l0 + 2 ^ 8 * 0 + 2 ^ 16 * l2 + 2 ^ 24 * 0 + 2 ^ 32 * l4 + 2 ^ 40 * 0 + 2 ^ 48 * l6 + 2 ^ 56 * 0 +
      (l1 + 2 ^ 8 * 0 + 2 ^ 16 * l3 + 2 ^ 24 * 0 + 2 ^ 32 * l5 + 2 ^ 40 * 0 + 2 ^ 48 * l7 + 2 ^ 56 * 0)) % 2 ^ 64 = y
  have hy' : y = (l0 + l1) + 2 ^ 16 * (l2 + l3) + 2 ^ 32 * (l4 + l5) + 2 ^ 48 * (l6 + l7) := by omega
  have ay : asr64 y 16 = y / 2 ^ 16 := by
    unfold asr64; rw [if_pos (by omega), Nat.shiftRight_eq_div_pow]
  rw [ay]
  have q1 : y / 2 ^ 16 = (l2 + l3) + 2 ^ 16 * (l4 + l5) + 2 ^ 32 * (l6 + l7) := by omega
  rw [q1]
  generalize hz : (y + ((l2 + l3) + 2 ^ 16 * (l4 + l5) + 2 ^ 32 * (l6 + l7))) % 2 ^ 64 = z
  have hz' : z = (l0 + l1 + l2 + l3) + 2 ^ 16 * (l2 + l3 + l4 + l5) + 2 ^ 32 * (l4 + l5 + l6 + l7) +
      2 ^ 48 * (l6 + l7) := by omega
  have az : asr64 z 32 = z / 2 ^ 32 := by
    unfold asr64; rw [if_pos (by omega), Nat.shiftRight_eq_div_pow]
  have q2 : z / 2 ^ 32 = (l4 + l5 + l6 + l7) + 2 ^ 16 * (l6 + l7) := by omega
  rw [az, q2, show (0x7ff : Nat) = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have q3 : z + ((l4 + l5 + l6 + l7) + 2 ^ 16 * (l6 + l7)) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt q3, hz']
  omega

/-! ## The loops against the byte count -/

theorem scalarLoop_spec : ∀ (f : Nat) (rest : List Nat) (len : Nat), (∀ x ∈ rest, x < 256) →
    rest.length < f → scalarLoop f rest len = some (len + rest.countP isStartByte) := by
  intro f
  induction f with
  | zero => intro rest len _ h; omega
  | succ f ih =>
    intro rest len hv hf
    cases rest with
    | nil => simp [scalarLoop]
    | cons c t =>
      simp only [scalarLoop]
      rw [ih t _ (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (by simp at hf; omega),
        scalarStart_eq c (hv c List.mem_cons_self), List.countP_cons]
      split <;> simp_all <;> omega

theorem alignLoop_spec : ∀ (f a : Nat) (rest : List Nat) (len : Nat), (∀ x ∈ rest, x < 256) →
    (8 - a % 8) % 8 < f → (8 - a % 8) % 8 ≤ rest.length →
    ∃ a' rest' len', alignLoop f a rest len = some (a', rest', len') ∧ a' % 8 = 0 ∧
      len + rest.countP isStartByte = len' + rest'.countP isStartByte ∧
      rest'.length = rest.length - (8 - a % 8) % 8 ∧ rest' = rest.drop ((8 - a % 8) % 8) := by
  intro f
  induction f with
  | zero => intro a rest len _ h; omega
  | succ f ih =>
    intro a rest len hv hf hl
    simp only [alignLoop]
    by_cases ha : a % 8 = 0
    · rw [if_pos ha]; exact ⟨a, rest, len, rfl, ha, rfl, by simp [ha], by simp [ha]⟩
    · rw [if_neg ha]
      cases rest with
      | nil => simp at hl; omega
      | cons c t =>
        have hc := hv c List.mem_cons_self
        obtain ⟨a', r', l', e, h1, h2, h3, h4⟩ := ih (a + 1) t (len + scalarStart c)
          (fun x hx => hv x (List.mem_cons_of_mem _ hx)) (by omega) (by simp at hl; omega)
        refine ⟨a', r', l', by simpa using e, h1, ?_, ?_, ?_⟩
        · rw [← h2, List.countP_cons, scalarStart_eq c hc]; split <;> simp_all <;> omega
        · simp only [List.length_cons] at h3 ⊢; omega
        · rw [h4, show (8 - a % 8) % 8 = ((8 - (a + 1) % 8) % 8) + 1 by omega]; simp

/-- The lane sums of `k` words: lane `i` counts the start bytes at offsets `8w + i`. -/
def laneSums (l : List Nat) : Nat → List Nat
  | 0 => List.replicate 8 0
  | k + 1 => List.zipWith (· + ·) ((l.take 8).map scalarStart) (laneSums (l.drop 8) k)

theorem laneSums_len (l : List Nat) (k : Nat) (h : 8 * k ≤ l.length) : (laneSums l k).length = 8 := by
  induction k generalizing l with
  | zero => simp [laneSums]
  | succ k ih =>
    simp only [laneSums, List.length_zipWith, List.length_map, List.length_take]
    rw [ih (l.drop 8) (by simp; omega)]; omega

theorem laneSums_bound (l : List Nat) (hv : ∀ x ∈ l, x < 256) (k : Nat) (h : 8 * k ≤ l.length) :
    ∀ x ∈ laneSums l k, x ≤ k := by
  induction k generalizing l with
  | zero => intro x hx; simp [laneSums] at hx; omega
  | succ k ih =>
    intro x hx
    simp only [laneSums] at hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hL := laneSums_len (l.drop 8) k (by simp; omega)
    have hi8 : i < 8 := by
      simp only [List.length_zipWith, List.length_map, List.length_take, hL] at hi; omega
    rw [List.getElem_zipWith]
    have a := ih (l.drop 8) (fun y hy => hv y (List.mem_of_mem_drop hy)) (by simp; omega)
    have b := a _ (List.getElem_mem (show i < (laneSums (l.drop 8) k).length by omega))
    have hm : ((l.take 8).map scalarStart)[i]'(by simp; omega) < 2 := by
      rw [List.getElem_map]
      exact scalarStart_lt _ (hv _ (List.mem_of_mem_take (List.getElem_mem (show i < (l.take 8).length by simp; omega))))
    omega

theorem sum_zipWith : ∀ (a b : List Nat), a.length = b.length →
    (List.zipWith (· + ·) a b).sum = a.sum + b.sum := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all
  | cons x a ih =>
    intro b h
    cases b with
    | nil => simp at h
    | cons y b => simp only [List.zipWith_cons_cons, List.sum_cons]; rw [ih b (by simpa using h)]; omega

theorem sum_map_scalarStart : ∀ (l : List Nat), (∀ x ∈ l, x < 256) →
    (l.map scalarStart).sum = l.countP isStartByte := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro hv
    simp only [List.map_cons, List.sum_cons, List.countP_cons]
    rw [ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)), scalarStart_eq a (hv a List.mem_cons_self)]
    split <;> simp_all <;> omega

theorem laneSums_sum (l : List Nat) (hv : ∀ x ∈ l, x < 256) (k : Nat) (h : 8 * k ≤ l.length) :
    (laneSums l k).sum = (l.take (8 * k)).countP isStartByte := by
  induction k generalizing l with
  | zero => simp [laneSums]
  | succ k ih =>
    simp only [laneSums]
    rw [sum_zipWith _ _ (by rw [laneSums_len _ _ (by simp; omega)]; simp; omega),
      sum_map_scalarStart _ (fun x hx => hv x (List.mem_of_mem_take hx)),
      ih (l.drop 8) (fun y hy => hv y (List.mem_of_mem_drop hy)) (by simp; omega)]
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, List.take_add, List.countP_append, List.take_drop]

theorem zip_zero (acc : List Nat) (h : acc.length = 8) :
    List.zipWith (· + ·) (List.replicate 8 0) acc = acc := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  rw [List.getElem_zipWith, List.getElem_replicate]
  simp

theorem innerLoop_spec : ∀ (f : Nat) (l : List Nat) (k r m : Nat), (∀ x ∈ l, x < 256) →
    8 * k ≤ l.length → r < 8 → k + m ≤ 255 → k < f →
    ∀ (acc : List Nat), acc.length = 8 → (∀ x ∈ acc, x ≤ m) →
    innerLoop f l (8 * k + r) (wordLE acc) =
      some (l.drop (8 * k), wordLE (List.zipWith (· + ·) (laneSums l k) acc)) := by
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro l k r m hv hk hr hkm hf acc hacc hb
    cases k with
    | zero =>
      simp only [innerLoop, Nat.mul_zero, Nat.zero_add, List.drop_zero, laneSums, zip_zero acc hacc]
      rw [if_neg (by omega)]
    | succ k =>
      simp only [innerLoop]
      rw [if_pos (by omega)]
      have hw : (l.take 8).length = 8 := by simp; omega
      have hvw : ∀ x ∈ l.take 8, x < 256 := fun x hx => hv x (List.mem_of_mem_take hx)
      rw [vecStart_word _ hvw hw, wordLE_add _ _ (by simp [hacc]; omega)]
      have hacc' : (List.zipWith (· + ·) acc ((l.take 8).map scalarStart)).length = 8 := by
        simp [hacc]; omega
      have hb' : ∀ x ∈ List.zipWith (· + ·) acc ((l.take 8).map scalarStart), x ≤ m + 1 := by
        intro x hx
        rw [List.mem_iff_getElem] at hx
        obtain ⟨i, hi, rfl⟩ := hx
        have hi8 : i < 8 := by
          simp only [List.length_zipWith, List.length_map, List.length_take, hacc] at hi; omega
        rw [List.getElem_zipWith, List.getElem_map]
        have := hb _ (List.getElem_mem (show i < acc.length by omega))
        have := scalarStart_lt _ (hvw _ (List.getElem_mem (show i < (l.take 8).length by simp; omega)))
        omega
      have hlt : wordLE (List.zipWith (· + ·) acc ((l.take 8).map scalarStart)) < 2 ^ 64 := by
        have := wordLE_lt _ (fun x hx => by have := hb' x hx; omega)
        rw [hacc'] at this; exact this
      rw [Nat.mod_eq_of_lt hlt, show 8 * (k + 1) + r - 8 = 8 * k + r by omega,
        ih (l.drop 8) k r (m + 1) (fun y hy => hv y (List.mem_of_mem_drop hy)) (by simp; omega)
          hr (by omega) (by omega) _ hacc' hb', List.drop_drop,
        show 8 + 8 * k = 8 * (k + 1) by omega]
      congr 2
      simp only [laneSums]
      congr 1
      apply List.ext_getElem (by
        simp [laneSums_len _ _ (show 8 * k ≤ (l.drop 8).length by simp; omega), hacc] <;> omega)
      intro i h1 h2
      simp only [List.getElem_zipWith, List.getElem_map]
      omega

theorem eight_list (L : List Nat) (h : L.length = 8) :
    ∃ l0 l1 l2 l3 l4 l5 l6 l7, L = [l0, l1, l2, l3, l4, l5, l6, l7] := by
  match L, h with
  | [l0, l1, l2, l3, l4, l5, l6, l7], _ => exact ⟨l0, l1, l2, l3, l4, l5, l6, l7, rfl⟩

/-- One round of the outer loop counts the start bytes of the words it reads. -/
theorem outer_round (rest : List Nat) (hv : ∀ x ∈ rest, x < 256) (h8 : 8 ≤ rest.length) :
    let lim := if rest.length > 8 * 255 then 8 * 255 else rest.length
    innerLoop 256 rest lim 0 = some (rest.drop (8 * (lim / 8)),
      wordLE (laneSums rest (lim / 8))) ∧
    reduce (wordLE (laneSums rest (lim / 8))) = (rest.take (8 * (lim / 8))).countP isStartByte ∧
    1 ≤ lim / 8 ∧ 8 * (lim / 8) ≤ rest.length := by
  intro lim
  have hl1 : lim ≤ 8 * 255 := by simp only [lim]; split <;> omega
  have hl2 : lim ≤ rest.length := by simp only [lim]; split <;> omega
  have hl3 : 8 ≤ lim := by simp only [lim]; split <;> omega
  have hk : 8 * (lim / 8) ≤ rest.length := by omega
  have e0 : (0 : Nat) = wordLE (List.replicate 8 0) := by decide
  have hz : (List.replicate 8 0).length = 8 := rfl
  refine ⟨?_, ?_, by omega, hk⟩
  · have e := innerLoop_spec 256 rest (lim / 8) (lim % 8) 0 hv hk (by omega) (by omega) (by omega) _ hz
      (by intro x hx; simp at hx; omega)
    rw [show 8 * (lim / 8) + lim % 8 = lim by omega, ← e0] at e
    rw [e]
    congr 3
    apply List.ext_getElem (by rw [laneSums_len _ _ hk]; simp [laneSums_len _ _ hk])
    intro i h1 h2
    rw [List.getElem_zipWith, List.getElem_replicate]
    simp
  · have hlen := laneSums_len rest (lim / 8) hk
    have hbd := laneSums_bound rest hv (lim / 8) hk
    have hsum := laneSums_sum rest hv (lim / 8) hk
    obtain ⟨l0, l1, l2, l3, l4, l5, l6, l7, e⟩ := eight_list _ hlen
    rw [e] at hbd hsum ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hbd
    rw [reduce_lanes _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega), ← hsum]
    simp only [List.sum_cons, List.sum_nil]
    omega

theorem outerLoop_spec : ∀ (f : Nat) (rest : List Nat) (len : Nat), (∀ x ∈ rest, x < 256) →
    rest.length / 8 < f →
    ∃ rest' len', outerLoop f rest len = some (rest', len') ∧ rest'.length < 8 ∧
      (∀ x ∈ rest', x < 256) ∧ len' + rest'.countP isStartByte = len + rest.countP isStartByte := by
  intro f
  induction f with
  | zero => intros; omega
  | succ f ih =>
    intro rest len hv hf
    simp only [outerLoop]
    by_cases h8 : 8 ≤ rest.length
    · rw [if_pos h8]
      obtain ⟨e1, e2, e3, e4⟩ := outer_round rest hv h8
      rw [e1]
      simp only []
      rw [e2]
      generalize hk : (if rest.length > 8 * 255 then 8 * 255 else rest.length) / 8 = k at e3 e4
      obtain ⟨r', l', a, b, c, d⟩ := ih (rest.drop (8 * k)) (len + (rest.take (8 * k)).countP isStartByte)
        (fun y hy => hv y (List.mem_of_mem_drop hy)) (by simp; omega)
      refine ⟨r', l', a, b, c, ?_⟩
      rw [d]
      conv => rhs; rw [← List.take_append_drop (8 * k) rest]
      rw [List.countP_append]
      omega
    · rw [if_neg h8]
      exact ⟨rest, len, rfl, by omega, hv, rfl⟩

theorem isStart_lead (x : Nat) (h : 0xC0 ≤ x) : isStartByte x = true := by
  simp [isStartByte]; omega

theorem isStart_cont (y : Nat) : isStartByte (128 + y % 64) = false := by
  simp [isStartByte]; omega

theorem start_one (c : Nat) (hc : c ≤ maxUnicode) : (specUtf8 c).countP isStartByte = 1 := by
  unfold specUtf8 maxUnicode at *
  split
  · simp [isStartByte]; omega
  split
  · have h1 := isStart_lead (192 + c / 2 ^ 6) (by omega)
    simp [List.countP_cons, h1, isStart_cont]
  split
  · have h1 := isStart_lead (224 + c / 2 ^ 12) (by omega)
    simp [List.countP_cons, h1, isStart_cont]
  · have h1 := isStart_lead (240 + c / 2 ^ 18) (by omega)
    simp [List.countP_cons, h1, isStart_cont]

/-- `utf8_count_codepoints`, for every byte string and every address of its first byte: the
alignment loop, the word loop in chunks of 255 words with its lane sums and the horizontal sum, and
the tail together count exactly the bytes that are not continuation bytes, as the one-byte loop
`scalar_utf8_start_char` would; so for UTF-8 of scalar values (Table 3-6) the count is the number of
code points, the size `unicode_decode_utf8` allocates before its unchecked writes. -/
def Utf8CountSpec : Prop :=
  ∀ (addr : Nat),
    (∀ b : Bytes, Bytes.Valid b → utf8CountCodepoints b addr = some (b.countP isStartByte)) ∧
    (∀ s : Str, Scalar s → utf8CountCodepoints (s.flatMap specUtf8) addr = some s.length)

theorem utf8CountCodepoints_bytes (addr : Nat) (b : Bytes) (hv : Bytes.Valid b) :
    utf8CountCodepoints b addr = some (b.countP isStartByte) := by
  unfold utf8CountCodepoints
  simp only []
  by_cases h8 : 8 ≤ b.length
  · rw [if_pos h8]
    obtain ⟨a', r1, l1, e, -, h2, h3, h4⟩ := alignLoop_spec 8 addr b 0 hv (by omega) (by omega)
    rw [e]
    simp only []
    have hv1 : ∀ x ∈ r1, x < 256 := by rw [h4]; exact fun x hx => hv x (List.mem_of_mem_drop hx)
    obtain ⟨r2, l2, e2, h5, hv2, h6⟩ := outerLoop_spec (b.length + 9) r1 l1 hv1 (by omega)
    rw [e2]
    simp only []
    rw [scalarLoop_spec _ r2 l2 hv2 (by omega)]
    congr 1
    omega
  · rw [if_neg h8, scalarLoop_spec _ b 0 hv (by omega)]
    simp

theorem countP_flatMap_spec : ∀ (s : Str), Scalar s →
    (s.flatMap specUtf8).countP isStartByte = s.length := by
  intro s hs
  induction s with
  | nil => rfl
  | cons c t ih =>
    simp only [List.flatMap_cons, List.countP_append, List.length_cons]
    rw [start_one c (hs.1 c List.mem_cons_self),
      ih ⟨fun x hx => hs.1 x (List.mem_cons_of_mem _ hx), fun x hx => hs.2 x (List.mem_cons_of_mem _ hx)⟩]
    omega

theorem specUtf8_bytes (c : Nat) (hc : c ≤ maxUnicode) : ∀ x ∈ specUtf8 c, x < 256 := by
  unfold specUtf8 maxUnicode at *
  intro x hx
  split at hx
  · simp at hx; omega
  split at hx
  · simp at hx; omega
  split at hx
  · simp at hx; omega
  · simp at hx; omega

theorem specUtf8_valid (s : Str) (hs : Scalar s) : Bytes.Valid (s.flatMap specUtf8) := by
  intro x hx
  simp only [List.mem_flatMap] at hx
  obtain ⟨c, hc, hx⟩ := hx
  exact specUtf8_bytes c (hs.1 c hc) x hx

theorem utf8CountSpec_proven : Utf8CountSpec := by
  intro addr
  refine ⟨utf8CountCodepoints_bytes addr, fun s hs => ?_⟩
  rw [utf8CountCodepoints_bytes addr _ (specUtf8_valid s hs), countP_flatMap_spec s hs]

end PyLean.UnicodeObj.Utf8Count
