import PyLean.Binary64.StrtodParse

/-!
The Bigint helpers of `Python/dtoa.c`, CPython 3.15.2, with the whole result: its value, its sign
where the C sets it, and the invariant of the comment at dtoa.c:291-294 (`Normal`: 32-bit limbs, at
least one of them, and a nonzero top limb unless there is only one). The invariant and the value
together leave one limb list, and so one `wds` (`normal_unique`); `cmp` (:835-836) relies on it.

`Balloc` returning `NULL` (`MemoryError`) is out of scope.
-/

namespace PyLean.Binary64
open F64

namespace DStr
open Dt Bigint

/-- Normalized Bigints with the same value have the same limbs, and so the same `wds`. -/
theorem normal_unique {a b : Bigint} (ha : Normal a) (hb : Normal b) (h : a.val = b.val) : a.x = b.x := by
  have hc : cmp a b = 0 := (cmpSpec_proven a b ha hb).2.1.2 h
  have hw : a.x.length = b.x.length := by
    unfold cmp at hc
    apply Classical.byContradiction; intro hne
    have h1 : ((a.wds : Int) - b.wds != 0) = true := by simp [Bigint.wds]; omega
    simp only [h1, ↓reduceIte] at hc
    unfold Bigint.wds at hc; omega
  have gen : ∀ x y : List Nat, x.length = y.length → Limbs32 x → Limbs32 y → limbsVal x = limbsVal y → x = y := by
    intro x
    induction x with
    | nil => intro y hl _ _ _; exact (List.length_eq_zero_iff.1 hl.symm).symm
    | cons c cs ih =>
      intro y hl h1 h2 hv
      cases y with
      | nil => simp at hl
      | cons d ds =>
        have hc := h1 c (by simp)
        have hd := h2 d (by simp)
        simp only [limbsVal_cons] at hv
        have e1 : c = d := by omega
        have e2 : limbsVal cs = limbsVal ds := by omega
        rw [e1, ih ds (by simpa using hl) (fun a ha => h1 a (by simp [ha])) (fun a ha => h2 a (by simp [ha])) e2]
  exact gen _ _ hw ha.limbs hb.limbs h

theorem isZero_iff {b : Bigint} (hb : Normal b) : b.isZero = true ↔ b.val = 0 := by
  constructor
  · exact isZero_val
  · intro h
    cases hz : b.isZero with
    | true => rfl
    | false => have := val_pos_of_top hb.limbs (top_ne_of_normal hb hz); omega

/-! ## `multadd` -/

theorem multadd_normal_add {b : Bigint} (hb : Normal b) {m a : Nat} (h1 : 1 ≤ m) (h2 : m < 2 ^ 32) (ha : a < 2 ^ 32) :
    Normal (multadd b m a) := by
  refine ⟨multaddLoop_limbs h2 _ _ hb.limbs ha, ?_, ?_⟩
  · simp only [multadd]
    cases hx : b.x with
    | nil => exact absurd hx hb.ne
    | cons d ds => exact multaddLoop_ne _ _ _
  · simp only [multadd, Bigint.wds, Bigint.top]
    have ht := hb.top
    match hx : b.x, ht with
    | [], _ => exact absurd hx hb.ne
    | [d], _ =>
      simp only [multaddLoop]
      by_cases hq : (d * m + a) / 2 ^ 32 = 0
      · left
        have hq' : ((d * m + a) / 2 ^ 32 != 0) = false := by simpa using hq
        simp only [hq', Bool.false_eq_true, ↓reduceIte]; rfl
      · right
        have hq' : ((d * m + a) / 2 ^ 32 != 0) = true := by simpa using hq
        simp only [hq', ↓reduceIte]; simpa using hq
    | d :: e :: es, ht =>
      right
      have : (d :: e :: es).getLastD 0 ≠ 0 := by
        rcases ht with h | h
        · simp [Bigint.wds, hx] at h
        · simpa [Bigint.top, hx] using h
      exact multaddLoop_last h1 _ _ (by simp) this

theorem multaddLoop_zero : ∀ x : List Nat, multaddLoop 0 x 0 = List.replicate x.length 0
  | [] => rfl
  | d :: ds => by simp [multaddLoop, multaddLoop_zero ds, List.replicate_succ]

/-- With `m = 0` the limbs above the first become 0 and `wds` stays. -/
theorem multadd_zero {b : Bigint} (hb : Normal b) {a : Nat} (ha : a < 2 ^ 32) :
    Normal (multadd b 0 a) ↔ b.wds = 1 := by
  have hq : a / 2 ^ 32 = 0 := Nat.div_eq_of_lt ha
  obtain ⟨sg, x⟩ := b
  match x, hb with
  | [], hb => exact absurd rfl hb.ne
  | [d], _ =>
    refine ⟨fun _ => rfl, fun _ => ⟨?_, ?_, Or.inl ?_⟩⟩ <;>
      simp [multadd, multaddLoop, hq, Limbs32, Bigint.wds]
    omega
  | d :: e :: es, _ =>
    refine ⟨fun h => ?_, fun h => by simp [Bigint.wds] at h⟩
    exfalso
    have hx : (multadd ⟨sg, d :: e :: es⟩ 0 a).x = (a % 2 ^ 32) :: List.replicate (es.length + 1) 0 := by
      show multaddLoop 0 (d :: e :: es) a = _
      have h1 : multaddLoop 0 (d :: e :: es) a = (a % 2 ^ 32) :: multaddLoop 0 (e :: es) 0 := by
        rw [multaddLoop]; simp [hq]
      rw [h1, multaddLoop_zero]; rfl
    rcases h.top with h1 | h1
    · unfold Bigint.wds at h1; rw [hx] at h1; simp at h1
    · unfold Bigint.top at h1
      rw [hx, getLastD_cons_ne (by simp), List.replicate_succ', getLastD_append_ne (by simp)] at h1
      exact h1 rfl

/-- `multadd(b, m, a)`, dtoa.c:444-477, for a normalized `b`: the value is `b * m + a`, the sign is
that of `b`, and the result is normalized exactly when `m` is not 0 or `b` has one limb. With `m = 0`
and more limbs the loop clears the upper ones and `wds` keeps counting them. No call does that: `m`
is 10 (:505, :511, :1357, and in `_Py_dg_dtoa`), 5 (:2653) or 5, 25 or 125 (:692), and `a` is 0 or a digit. The
bounds are the range of a nonnegative C `int`. -/
def MultaddWhole : Prop :=
  ∀ (b : Bigint) (m a : Nat), Normal b → m < 2 ^ 31 → a < 2 ^ 31 →
    (multadd b m a).val = b.val * m + a ∧ (multadd b m a).sign = b.sign ∧
    (Normal (multadd b m a) ↔ m ≠ 0 ∨ b.wds = 1)

theorem multaddWhole_proven : MultaddWhole := by
  intro b m a hb hm ha
  refine ⟨multadd_val b m a, rfl, ?_⟩
  by_cases h : m = 0
  · subst h; rw [multadd_zero hb (by omega)]; simp
  · exact ⟨fun _ => Or.inl h, fun _ => multadd_normal_add hb (by omega) (by omega) (by omega)⟩

/-! ## `mult`, `pow5mult`, `lshift`, `diff` -/

/-- `mult(a, b)`, dtoa.c:613-669, for normalized `a` and `b`: `a * b`, normalized, with sign 0. -/
def MultWhole : Prop :=
  ∀ a b : Bigint, Normal a → Normal b →
    (mult a b).val = a.val * b.val ∧ (mult a b).sign = false ∧ Normal (mult a b)

theorem multWhole_proven : MultWhole := by
  intro a b ha hb
  refine ⟨multValue_proven a b, ?_, mult_normal ha hb⟩
  unfold mult; split <;> rfl

/-- `pow5mult(b, k)`, dtoa.c:677-716, for a normalized `b` and every `k` the `assert` at :689 allows:
`b * 5 ** k`, normalized. -/
def Pow5multWhole : Prop :=
  ∀ (b : Bigint) (k : Nat), Normal b → k < 1024 →
    (pow5mult b k).val = b.val * 5 ^ k ∧ Normal (pow5mult b k)

theorem pow5multWhole_proven : Pow5multWhole :=
  fun b k hb hk => ⟨pow5multValue_proven b k hk, pow5mult_normal hb hk⟩

/-- `lshift(b, k)`, dtoa.c:774-816, for a normalized `b` and every `k`: `b * 2 ** k`, normalized. For
`k = 0` or a zero `b` it is `b` itself (:781-782), and otherwise a new Bigint with sign 0. -/
def LshiftWhole : Prop :=
  ∀ (b : Bigint) (k : Nat), Normal b →
    (lshift b k).val = b.val * 2 ^ k ∧ Normal (lshift b k) ∧
    (k = 0 ∨ b.val = 0 → lshift b k = b) ∧ (k ≠ 0 → b.val ≠ 0 → (lshift b k).sign = false)

theorem lshiftWhole_proven : LshiftWhole := by
  intro b k hb
  refine ⟨lshiftValue_proven b k hb.limbs, lshift_normal hb k, fun h => ?_, fun h1 h2 => ?_⟩
  · have : (k == 0 || b.isZero) = true := by
      rcases h with h | h
      · simp [h]
      · simp [(isZero_iff hb).2 h]
    unfold lshift; simp only [this, ↓reduceIte]
  · have hz : b.isZero = false := by
      cases hz : b.isZero with
      | false => rfl
      | true => exact absurd (isZero_val hz) h2
    have : (k == 0 || b.isZero) = false := by simp [h1, hz]
    unfold lshift; simp only [this, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

theorem diff_normal_all {a b : Bigint} (ha : Normal a) (hb : Normal b) : Normal (diff a b) := by
  obtain ⟨c1, c2, c3⟩ := cmpSpec_proven a b ha hb
  have hv := (diffValue_proven a b ha hb).1
  unfold diff at hv ⊢
  by_cases h0 : cmp a b = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact ⟨by intro d hd; simp at hd; omega, by simp, Or.inl rfl⟩
  · have h0' : (cmp a b == 0) = false := by simpa using h0
    have hne : a.val ≠ b.val := fun h => h0 (c2.2 h)
    simp only [h0', Bool.false_eq_true, ↓reduceIte] at hv ⊢
    by_cases hneg : cmp a b < 0 <;> simp only [hneg, ↓reduceIte] at hv ⊢ <;>
    · refine (fun hn : Normal { x := trimHigh (diffLoop _ _ 0) } => ⟨hn.limbs, hn.ne, hn.top⟩)
        (trimHigh_normal (DS.diffLoop_limbs _ _ 0) ?_)
      intro hz
      rw [← trimHigh_val] at hz
      simp only [Bigint.val] at hv hne
      omega

/-- `diff(a, b)`, dtoa.c:854-906, for normalized `a` and `b`, in either order: `|a - b|`, normalized,
with the sign set exactly when `a < b`. -/
def DiffWhole : Prop :=
  ∀ a b : Bigint, Normal a → Normal b →
    ((diff a b).val : Int) = ((a.val : Int) - b.val).natAbs ∧ (diff a b).sign = decide (a.val < b.val) ∧
    Normal (diff a b)

theorem diffWhole_proven : DiffWhole := by
  intro a b ha hb
  obtain ⟨h1, h2⟩ := diffValue_proven a b ha hb
  refine ⟨by omega, ?_, diff_normal_all ha hb⟩
  by_cases h : a.val < b.val
  · simp [h, h2.2 h]
  · have : (diff a b).sign = false := by
      cases hs : (diff a b).sign with
      | false => rfl
      | true => exact absurd (h2.1 hs) h
    simp [h, this]

/-! ## `i2b` -/

/-- `i2b(i)`, dtoa.c:597-608, for a nonnegative C `int`: one limb, `i`, with sign 0, and so
normalized; and what `_Py_dg_dtoa`, `_Py_dg_strtod` and `bigcomp` build from it, the scaled powers
of ten: `lshift(pow5mult(i2b(i), k), n)` is `i * 5 ** k * 2 ** n`, normalized. -/
def I2bWhole : Prop :=
  ∀ i : Nat, i < 2 ^ 31 →
    (i2b i).x = [i] ∧ (i2b i).sign = false ∧ (i2b i).wds = 1 ∧ (i2b i).val = i ∧ Normal (i2b i) ∧
    ∀ k n : Nat, k < 1024 → (lshift (pow5mult (i2b i) k) n).val = i * 5 ^ k * 2 ^ n ∧
      Normal (lshift (pow5mult (i2b i) k) n)

theorem i2bWhole_proven : I2bWhole := by
  intro i hi
  have hv : (i2b i).val = i := by simp [i2b, Bigint.val, limbsVal]
  have hn : Normal (i2b i) := ⟨by intro d hd; simp [i2b] at hd; omega, by simp [i2b], Or.inl rfl⟩
  refine ⟨rfl, rfl, rfl, hv, hn, fun k n hk => ?_⟩
  have hp := pow5mult_normal hn hk
  exact ⟨by rw [lshiftValue_proven _ _ hp.limbs, pow5multValue_proven _ _ hk, hv], lshift_normal hp n⟩

/-! ## `s2b` -/

/-- One `for (...; i < ...; i++) b = multadd(b, 10, *s++ - '0')` of `s2b`, `n` passes from the
character `p` on: the Bigint, and `s` afterwards. -/
def s2bChars (s : List Nat) : Nat → Nat → Bigint → Bigint × Nat
  | 0, p, b => (b, p)
  | n + 1, p, b => s2bChars s n (p + 1) (multadd b 10 (at_ s p - 48))

/-- `s2b(s, nd0, nd, y9)`, dtoa.c:485-516, on the characters, with `s` the position `p`: `s += 9`
(:503), the loop to `nd0` (:504-508), `s++` over the decimal separator (:509) and the loop to `nd`
(:510-514), which goes on from the larger of 9 and `nd0`. -/
def s2bText (s : List Nat) (p nd0 nd y9 : Nat) : Bigint :=
  let b : Bigint := { x := [y9] }
  if nd ≤ 9 then b
  else
    let r := s2bChars s (nd0 - 9) (p + 9) b
    (s2bChars s (nd - max 9 nd0) (r.2 + 1) r.1).1

theorem s2bChars_loop {s : List Nat} {dig : Nat → Nat} : ∀ (n i p : Nat) (b : Bigint),
    (∀ j, j < n → at_ s (p + j) - 48 = dig (i + j)) → s2bChars s n p b = (s2bLoop dig n i b, p + n) := by
  intro n
  induction n with
  | zero => intro i p b _; rfl
  | succ n ih =>
    intro i p b h
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [s2bChars, s2bLoop, h0, ih (i + 1) (p + 1) _ (fun j hj => by
      have := h (j + 1) (by omega)
      rwa [show p + (j + 1) = p + 1 + j by omega, show i + (j + 1) = i + 1 + j by omega] at this)]
    rw [show p + 1 + n = p + (n + 1) by omega]

theorem s2bLoop_add (dig : Nat → Nat) : ∀ (a b i : Nat) (x : Bigint),
    s2bLoop dig (a + b) i x = s2bLoop dig b (i + a) (s2bLoop dig a i x) := by
  intro a
  induction a with
  | zero => intro b i x; simp [s2bLoop]
  | succ a ih =>
    intro b i x
    rw [show a + 1 + b = (a + b) + 1 by omega, s2bLoop, s2bLoop, ih, show i + 1 + a = i + (a + 1) by omega]

theorem s2bLoop_sign (dig : Nat → Nat) : ∀ (n i : Nat) (b : Bigint), (s2bLoop dig n i b).sign = b.sign := by
  intro n
  induction n with
  | zero => intro i b; rfl
  | succ n ih => intro i b; rw [s2bLoop, ih]; rfl

/-- On the characters, `s2b` reads the digits `sigDig` gives, the ones the rest of `_Py_dg_strtod` is
modelled with. -/
theorem s2bText_eq (s : List Nat) (p nd0 nd y9 : Nat) (h : nd0 ≤ nd) :
    s2bText s p nd0 nd y9 = s2b (sigDig s p nd0) nd y9 := by
  unfold s2bText s2b
  by_cases h9 : nd ≤ 9
  · simp only [h9, ↓reduceIte]
  · simp only [h9, ↓reduceIte]
    rw [s2bChars_loop (dig := sigDig s p nd0) (nd0 - 9) 9 (p + 9) _ (fun j hj => by
      unfold sigDig sigChar
      rw [ite_eq_left (by omega), Nat.add_assoc])]
    simp only
    rw [s2bChars_loop (dig := sigDig s p nd0) (nd - max 9 nd0) (9 + (nd0 - 9)) _ _ (fun j hj => by
      unfold sigDig sigChar
      rw [ite_eq_right (by omega)]; congr 2; omega)]
    rw [← s2bLoop_add, show nd0 - 9 + (nd - max 9 nd0) = nd - 9 by omega]

/-- `s2b(s, nd0, nd, y9)` on a text: `nd0` digits `I`, one separator character, and the other
`nd - nd0` digits `F` (or no separator, if there are no others), wherever that stands and whatever
follows it, with `y9` "the result of converting the first 9 digits" (dtoa.c:481-482). The result is
the number all `nd` digits spell, normalized, with sign 0. It is also what `s2b` of `Bigint.lean`
gives, which `_Py_dg_strtod` is modelled with, for any characters. -/
def S2bWhole : Prop :=
  (∀ pre I sep F rest : List Nat, (∀ c ∈ I ++ F, isDigit c = true) → sep.length = 1 ∨ F = [] →
    let r := s2bText (pre ++ (I ++ (sep ++ (F ++ rest)))) pre.length I.length (I ++ F).length
      (decVal ((I ++ F).take 9))
    r.val = decVal (I ++ F) ∧ r.sign = false ∧ Normal r) ∧
  (∀ (s : List Nat) (p nd0 nd y9 : Nat), nd0 ≤ nd →
    s2bText s p nd0 nd y9 = s2b (sigDig s p nd0) nd y9)

theorem s2bWhole_proven : S2bWhole := by
  refine ⟨fun pre I sep F rest hd hsep => ?_, s2bText_eq⟩
  intro r
  have hle : I.length ≤ (I ++ F).length := by simp
  have hsig : ∀ i, i < (I ++ F).length →
      sigDig (pre ++ (I ++ (sep ++ (F ++ rest)))) pre.length I.length i = at_ (I ++ F) i - 48 := by
    intro i hi
    unfold sigDig sigChar
    congr 1
    by_cases h : i < I.length
    · rw [ite_eq_left (by omega), at_app, at_in _ h, at_in _ h]
    · rw [ite_eq_right (by omega), at_app]
      obtain ⟨j, rfl⟩ : ∃ j, i = I.length + j := ⟨i - I.length, by omega⟩
      have hj : j < F.length := by simp at hi; omega
      have hs : sep.length = 1 := by
        rcases hsep with h | h
        · exact h
        · subst h; simp at hj
      rw [show I.length + j + 1 = I.length + (sep.length + j) by omega, at_app, at_app, at_app, at_in _ hj]
  have hy : decVal ((I ++ F).take 9) =
      digN (sigDig (pre ++ (I ++ (sep ++ (F ++ rest)))) pre.length I.length) (min (I ++ F).length 9) 0 := by
    rw [decVal_digN, List.length_take, Nat.min_comm]
    refine digN_congr _ 0 (fun j _ hj => ?_)
    rw [hsig j (by omega)]
    simp only [at_, List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [if_pos (by omega)]
  have hr : r = s2b (sigDig (pre ++ (I ++ (sep ++ (F ++ rest)))) pre.length I.length) (I ++ F).length
      (digN (sigDig (pre ++ (I ++ (sep ++ (F ++ rest)))) pre.length I.length) (min (I ++ F).length 9) 0) := by
    show s2bText _ _ _ _ _ = _
    rw [s2bText_eq _ _ _ _ _ hle, hy]
  obtain ⟨g1, g2⟩ := s2b_ok (dig := sigDig (pre ++ (I ++ (sep ++ (F ++ rest)))) pre.length I.length)
    (nd := (I ++ F).length) (fun i hi => by
      rw [hsig i hi]
      have := hd _ (at_mem hi)
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this; omega)
  rw [hr]
  refine ⟨?_, ?_, g2⟩
  · rw [g1, decVal_digN]; exact digN_congr _ 0 (fun j _ hj => hsig j (by omega))
  · unfold s2b; simp only []; split
    · rfl
    · rw [s2bLoop_sign]

/-! ## `sd2b` -/

/-- The shift of dtoa.c:1008-1020 when only zeros go out: `u * 2 ** 32 + w` is `N * 2 ** t`. -/
theorem sd2b_shift {w u N t : Nat} (hw : w < 2 ^ 32) (hu : u < 2 ^ 21) (ht1 : 1 ≤ t) (ht2 : t ≤ 52)
    (hM : u * 2 ^ 32 + w = N * 2 ^ t) :
    ∃ a b : Nat, (match (if 32 ≤ t then (u, 0, t - 32) else (w, u, t) : Nat × Nat × Nat) with
      | (x0a, x1a, scale') =>
        if (scale' != 0) = true then
          (Etiny, x0a / 2 ^ scale' ||| shl32 x1a (32 - scale'), x1a / 2 ^ scale')
        else (Etiny, x0a, x1a)) = ((Etiny, a, b) : Int × Nat × Nat) ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ a + 2 ^ 32 * b = N := by
  have hdiv : (u * 2 ^ 32 + w) / 2 ^ t = N := by rw [hM]; exact Nat.mul_div_cancel _ (Nat.two_pow_pos t)
  by_cases h32 : 32 ≤ t
  · simp only [h32, ↓reduceIte]
    have hdu : u / 2 ^ (t - 32) = N := by
      rw [← hdiv, show 2 ^ t = 2 ^ 32 * 2 ^ (t - 32) by rw [← Nat.pow_add]; congr 1; omega,
        ← Nat.div_div_eq_div_mul]
      congr 1; omega
    have hs0 : ∀ k, shl32 0 k = 0 := by intro k; simp [shl32]
    by_cases ht32 : t - 32 = 0
    · simp only [ht32, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [ht32] at hdu
      exact ⟨u, 0, rfl, by omega, by decide, by simpa using hdu⟩
    · have c2 : (t - 32 != 0) = true := by simpa using ht32
      simp only [c2, ↓reduceIte, hs0, Nat.or_zero, Nat.zero_div, hdu]
      refine ⟨N, 0, rfl, ?_, by decide, by omega⟩
      rw [← hdu]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  · simp only [h32, ↓reduceIte]
    have c2 : (t != 0) = true := by simp; omega
    simp only [c2, ↓reduceIte]
    have hq : w / 2 ^ t < 2 ^ (32 - t) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), ← Nat.pow_add, show 32 - t + t = 32 by omega]; exact hw
    rw [shl32_eq (by omega), add_or hq, show 32 - (32 - t) = t by omega]
    have hds := _root_.PyLean.Binary64.div_split u w (t := t) (by omega)
    rw [hdiv] at hds
    have hr : u % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.two_pow_pos t)
    refine ⟨_, _, rfl, ?_, Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by omega), by omega⟩
    have := Nat.mul_le_mul_left (2 ^ (32 - t)) (show u % 2 ^ t + 1 ≤ 2 ^ t by omega)
    rw [← Nat.pow_add, show 32 - t + t = 32 by omega, Nat.mul_add] at this
    omega

/-- `m1 * 2 ** l1 = m2 * 2 ** (l1 + k)` in naturals. -/
theorem pw_nat {m1 m2 k : Nat} {l : Int} (h : (m1 : Rat) * pw l = (m2 : Rat) * pw (l + k)) :
    m1 = m2 * 2 ^ k := by
  rw [show l + (k : Int) = (k : Int) + l by omega, pw_add, ← Rat.mul_assoc] at h
  have := mul_right_cancel' (pw_ne l) h
  rw [pw_natCast, ← Rat.natCast_mul] at this
  exact_mod_cast this

/-- `sd2b(&d, scale, &e)`, dtoa.c:981-1028, for every `scale` (the C calls it with 0 and `2*P`) and
every finite nonnegative `d` such that `d / 2 ** scale` is exactly a double `x`, which is what the
comment at :960-979 asks. It gives a normalized `b` with sign 0 and `e` with
`b * 2 ** e = d / 2 ** scale`, and either `2 ** 52 <= b < 2 ** 53` and `e >= Etiny`, or `b < 2 ** 53`
and `e == Etiny`, for `0.0` too (`b = 0`). So `b` and `e` are the significand of `x` and the exponent
of its last bit: `2 ** e` is `ulp(d / 2 ** scale)`. -/
def Sd2bWhole : Prop :=
  ∀ (scale : Nat) (d x : F64), d.isFinite = true → d.sign = false → x.isFinite = true → x.sign = false →
    d.toRat = x.toRat * pw scale →
    ((sd2b d scale).1.val : Rat) * pw (sd2b d scale).2 = x.toRat ∧
    (sd2b d scale).1.val < 2 ^ 53 ∧ Etiny ≤ (sd2b d scale).2 ∧
    (2 ^ 52 ≤ (sd2b d scale).1.val ∨ (sd2b d scale).2 = Etiny) ∧
    (sd2b d scale).1.val = x.mant ∧ (sd2b d scale).2 = x.lsbExp ∧
    (sd2b d scale).1.sign = false ∧ Normal (sd2b d scale).1

theorem sd2bWhole_proven : Sd2bWhole := by
  intro S d x hf hs xf xs hv
  -- it is enough to find the canonical form
  suffices h : ∃ (N : Nat) (e : Int), (sd2b d S).1.val = N ∧ (sd2b d S).2 = e ∧ (sd2b d S).1.sign = false ∧
      Normal (sd2b d S).1 ∧ N < 2 ^ 53 ∧ (2 ^ 52 ≤ N ∨ e = -1074) ∧ -1074 ≤ e ∧ x.toRat = (N : Rat) * pw e by
    obtain ⟨N, e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    obtain ⟨g1, g2⟩ := of_val xf xs h5 h6 h7 h8
    rw [h1, h2]
    exact ⟨h8.symm, h5, h7, h6, g1.symm, g2.symm, h3, h4⟩
  obtain ⟨w1, w2, -, w4⟩ := word_fields hs
  have hfl := frac_lt d
  have hsplit : d.frac = d.frac % 2 ^ 32 + 2 ^ 32 * (d.frac / 2 ^ 32) := by omega
  have ha : d.frac % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb : d.frac / 2 ^ 32 < 2 ^ 20 := by omega
  -- the limbs and the exponent before the scale
  have hd := DS.toRat_pos_eq hf hs
  obtain ⟨u, hu1, hu2, hu3⟩ : ∃ u, u < 2 ^ 21 ∧ u * 2 ^ 32 + d.frac % 2 ^ 32 = d.mant ∧
      (if Etiny - 1 + (d.bexp : Int) < Etiny then (Etiny, d.frac / 2 ^ 32)
        else (Etiny - 1 + (d.bexp : Int), d.frac / 2 ^ 32 ||| Exp_msk1)) = (d.lsbExp, u) := by
    by_cases h0 : d.bexp = 0
    · refine ⟨d.frac / 2 ^ 32, by omega, by rw [mant_sub h0]; omega, ?_⟩
      rw [ite_eq_left (by omega), lsb_sub (by omega)]; rfl
    · refine ⟨2 ^ 20 + d.frac / 2 ^ 32, by omega, by rw [mant_normal (by omega)]; omega, ?_⟩
      rw [ite_eq_right (by omega), or_msk hb, lsb_normal (by omega)]; unfold Etiny; congr 1
  generalize hw : d.frac % 2 ^ 32 = w at *
  have hM53 := mant_lt d
  have hcan := mant_canon d
  have hlge := lsbExp_ge d
  generalize hMd : d.mant = M at *
  generalize hLd : d.lsbExp = L at *
  obtain ⟨T, hT⟩ : ∃ T : Int × Nat × Nat, T =
      if (S != 0 && (w != 0 || u != 0)) = true then
        if L - (S : Int) < Etiny then
          match (if 32 ≤ (Etiny - (L - (S : Int))).toNat then (u, 0, (Etiny - (L - (S : Int))).toNat - 32)
            else (w, u, (Etiny - (L - (S : Int))).toNat) : Nat × Nat × Nat) with
          | (x0a, x1a, scale') =>
            if (scale' != 0) = true then
              (Etiny, x0a / 2 ^ scale' ||| shl32 x1a (32 - scale'), x1a / 2 ^ scale')
            else (Etiny, x0a, x1a)
        else (L - (S : Int), w, u)
      else (L, w, u) := ⟨_, rfl⟩
  have hsd : sd2b d S = ({ x := if (T.2.2 == 0) = true then [T.2.1] else [T.2.1, T.2.2] }, T.1) := by
    rw [hT]; unfold sd2b
    simp only [w4, w2, w1, hu3]
  rw [hsd]
  suffices h : ∃ (a b N : Nat) (e : Int), T = (e, a, b) ∧ a < 2 ^ 32 ∧ b < 2 ^ 32 ∧ a + 2 ^ 32 * b = N ∧
      N < 2 ^ 53 ∧ (2 ^ 52 ≤ N ∨ e = -1074) ∧ -1074 ≤ e ∧ x.toRat = (N : Rat) * pw e by
    obtain ⟨a, b, N, e, rfl, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨g1, g2⟩ := limbs2 h1 h2
    exact ⟨N, e, by rw [← h3]; exact g1, rfl, rfl, g2, h4, h5, h6, h7⟩
  have hM : w + 2 ^ 32 * u = M := by omega
  -- the value of `x`
  have hxv : x.toRat = (M : Rat) * pw (L - (S : Int)) := by
    refine mul_right_cancel' (pw_ne (S : Int)) ?_
    rw [← hv, hd, Rat.mul_assoc, ← pw_add]; congr 2; omega
  by_cases hc : (S != 0 && (w != 0 || u != 0)) = true
  · simp only [hc, ↓reduceIte] at hT
    have hM0 : M ≠ 0 := by
      intro h0
      have : w = 0 ∧ u = 0 := by omega
      simp [this.1, this.2] at hc
    by_cases hlt : L - (S : Int) < Etiny
    · simp only [hlt, ↓reduceIte] at hT
      obtain ⟨t, ht⟩ : ∃ t : Nat, t = (Etiny - (L - (S : Int))).toNat := ⟨_, rfl⟩
      have hEt : Etiny = -1074 := rfl
      have ht1 : 1 ≤ t := by omega
      -- the bits shifted out are zero
      have hxm := lsbExp_ge x
      obtain ⟨k, hk⟩ : ∃ k : Nat, x.lsbExp = -1074 + (k : Int) := ⟨(x.lsbExp + 1074).toNat, by omega⟩
      have hMx : M = (x.mant * 2 ^ k) * 2 ^ t := by
        have h1 : (M : Rat) * pw (L - (S : Int)) = (x.mant : Rat) * pw ((L - (S : Int)) + ((k + t : Nat) : Int)) := by
          rw [← hxv, DS.toRat_pos_eq xf xs]; congr 2; omega
        rw [pw_nat h1, Nat.pow_add, Nat.mul_assoc]
      generalize x.mant * 2 ^ k = N at hMx
      have hN0 : 1 ≤ N := Nat.pos_of_ne_zero (fun h => hM0 (by rw [hMx, h, Nat.zero_mul]))
      have ht2 : t ≤ 52 := by
        apply Nat.not_lt.1; intro h
        have h1 : 2 ^ 53 ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) h
        have h2 := Nat.mul_le_mul hN0 h1
        omega
      have hNM : N ≤ M := by rw [hMx]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos t)
      rw [← ht] at hT
      obtain ⟨a, b, r1, r2, r3, r4⟩ := sd2b_shift ha hu1 ht1 ht2 (hu2.trans hMx)
      refine ⟨a, b, N, Etiny, hT.trans r1, r2, r3, r4, by omega, Or.inr rfl, by omega, ?_⟩
      rw [hxv, hMx, Rat.natCast_mul, ← pw_natCast, Rat.mul_assoc, ← pw_add]; congr 2; omega
    · simp only [hlt, ↓reduceIte] at hT
      have hEt : Etiny = -1074 := rfl
      have hS : S ≠ 0 := by intro h; simp [h] at hc
      exact ⟨w, u, M, L - S, hT, ha, by omega, hM, hM53, by omega, by omega, hxv⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hT
    refine ⟨w, u, M, L, hT, ha, by omega, hM, hM53, by omega, hlge, ?_⟩
    by_cases hS : S = 0
    · rw [hxv, hS]; congr 2; omega
    · have hz : w = 0 ∧ u = 0 := by simpa [hS] using hc
      have hM0 : M = 0 := by omega
      rw [hxv, hM0]; simp

end DStr

end PyLean.Binary64
