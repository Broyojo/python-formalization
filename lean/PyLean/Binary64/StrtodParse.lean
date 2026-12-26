import PyLean.Binary64.StrtodMain

/-!
The parser of `_Py_dg_strtod` (dtoa.c:1404-1522) and the whole function on a decimal numeral.
-/

namespace PyLean.Binary64
open F64

/-! ## Numerals -/

/-- The number a string of ASCII digits spells. -/
def decVal (l : List Nat) : Nat := l.foldl (fun a c => 10 * a + (c - 48)) 0

/-- A decimal numeral, piece by piece: an optional sign, digits, an optional point with digits after
it, and an optional exponent marker with its own optional sign and digits. A sign is `some true` for
`-` and `some false` for `+`. -/
structure Numeral where
  sign : Option Bool := none
  int : List Nat
  frac : Option (List Nat) := none
  exp : Option (Nat × Option Bool × List Nat) := none

namespace Numeral

def signText : Option Bool → List Nat
  | none => []
  | some false => [43]
  | some true => [45]

def fracText : Option (List Nat) → List Nat
  | none => []
  | some f => 46 :: f

def expText : Option (Nat × Option Bool × List Nat) → List Nat
  | none => []
  | some (m, sg, x) => m :: (signText sg ++ x)

/-- The characters. -/
def text (n : Numeral) : List Nat := signText n.sign ++ (n.int ++ (fracText n.frac ++ expText n.exp))

/-- Every digit of the significand. -/
def digits (n : Numeral) : List Nat := n.int ++ n.frac.getD []

/-- The exponent as written, however large. -/
def expVal (n : Numeral) : Int :=
  match n.exp with
  | none => 0
  | some (_, sg, x) => if sg = some true then -(decVal x : Int) else decVal x

/-- The digits are digits, the significand has at least one, and so has a written exponent, whose
marker is `e` or `E`. -/
def Valid (n : Numeral) : Prop :=
  (∀ c ∈ n.digits, isDigit c = true) ∧ n.digits ≠ [] ∧
  (∀ m sg x, n.exp = some (m, sg, x) → (m = 101 ∨ m = 69) ∧ x ≠ [] ∧ ∀ c ∈ x, isDigit c = true)

/-- The exact value without the sign. -/
def absVal (n : Numeral) : Rat :=
  (decVal n.digits : Rat) * (10 : Rat) ^ (n.expVal - ((n.frac.getD []).length : Int))

/-- The magnitude `_Py_dg_strtod` returns for a numeral it accepts. It is the double nearest the
exact value, ties to even (`ofRat`), as long as the exponent is below `10 ** 9` in absolute value.
From `10 ** 9` on the exponent has ten digits or more, dtoa.c:1503-1508 puts `MAX_ABS_EXP =
1100000000` in its place whatever it is, and with at most `10 ** 9` digits that gives a zero for a
negative exponent and an infinity for a positive one, unless every digit is `0`. -/
def readMag (n : Numeral) : F64 :=
  if n.expVal ≤ -1000000000 then zero false
  else if 1000000000 ≤ n.expVal ∧ decVal n.digits ≠ 0 then F64.inf false
  else ofRat n.absVal

/-- The value read is past the overflow threshold `2 ** 1024 - 2 ** 970`: of the exact value for an
exponent below `10 ** 9`, always for a larger positive one unless every digit is `0`. -/
def Overflows (n : Numeral) : Prop :=
  (1000000000 ≤ n.expVal ∧ decVal n.digits ≠ 0) ∨
    (n.expVal.natAbs < 1000000000 ∧ overflowLimit < n.absVal)

/-- What follows the numeral does not continue it: no digit; no point if there was none and no
exponent was written; and, after a significand alone, no `e` or `E` that a digit follows, a sign
possibly between them. -/
def Stops (n : Numeral) (rest : List Nat) : Prop :=
  isDigit (at_ rest 0) = false ∧
  (n.exp = none → (n.frac = none → at_ rest 0 ≠ 46) ∧
    (at_ rest 0 = 101 ∨ at_ rest 0 = 69 →
      isDigit (at_ rest 1) = false ∧ (at_ rest 1 = 43 ∨ at_ rest 1 = 45 → isDigit (at_ rest 2) = false)))

end Numeral

namespace DStr
open Dt Bigint

/-! ## Scanning -/

theorem at_app (a b : List Nat) (k : Nat) : at_ (a ++ b) (a.length + k) = at_ b k := by
  unfold at_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]

theorem at_in {a : List Nat} (b : List Nat) {k : Nat} (h : k < a.length) : at_ (a ++ b) k = at_ a k := by
  simp [at_, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem at_big {s : List Nat} {k : Nat} (h : s.length ≤ k) : at_ s k = 0 := by
  simp [at_, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]

theorem at_cons (c : Nat) (s : List Nat) (k : Nat) : at_ (c :: s) (k + 1) = at_ s k := by simp [at_]

theorem at_mem {l : List Nat} {k : Nat} (h : k < l.length) : at_ l k ∈ l := by
  simp [at_, List.getD_eq_getElem?_getD, h]

theorem scan_run {s : List Nat} {p : Nat → Bool} : ∀ (n fuel i : Nat), n < fuel →
    (∀ k, k < n → p (at_ s (i + k)) = true) → p (at_ s (i + n)) = false → scan s p fuel i = i + n := by
  intro n
  induction n with
  | zero =>
    intro fuel i hf _ h
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    exact scan_stop h
  | succ n ih =>
    intro fuel i hf h1 h2
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold scan
    have h0 := h1 0 (by omega)
    rw [Nat.add_zero] at h0
    simp only [h0, ↓reduceIte]
    rw [ih f (i + 1) (by omega) (fun k hk => by rw [show i + 1 + k = i + (k + 1) by omega]; exact h1 _ (by omega))
      (by rw [show i + 1 + n = i + (n + 1) by omega]; exact h2)]
    omega

/-- `while (p(*s)) s++` stops at the first character that fails `p`. -/
theorem scan_to {s : List Nat} {p : Nat → Bool} (hp : p 0 = false) {i n : Nat}
    (h1 : ∀ k, k < n → p (at_ s (i + k)) = true) (h2 : p (at_ s (i + n)) = false) : scanFrom s p i = i + n := by
  refine scan_run n _ i ?_ h1 h2
  by_cases h : n = 0
  · omega
  · have h3 := h1 (n - 1) (by omega)
    apply Nat.not_le.1; intro hc
    rw [at_big (by omega), hp] at h3; exact absurd h3 (by decide)

/-! ## Leading zeros -/

def lz (l : List Nat) : Nat := (l.takeWhile (· == 48)).length

theorem lz_spec (l : List Nat) : lz l ≤ l.length ∧ (∀ k, k < lz l → at_ l k = 48) ∧ (lz l < l.length → at_ l (lz l) ≠ 48) := by
  induction l with
  | nil => exact ⟨Nat.le_refl _, fun k h => by simp [lz] at h, fun h => by simp [lz] at h⟩
  | cons c cs ih =>
    unfold lz at *
    by_cases hc : c = 48
    · subst hc
      simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      refine ⟨by omega, fun k hk => ?_, fun h => ?_⟩
      · cases k with
        | zero => rfl
        | succ k => rw [at_cons]; exact ih.2.1 k (by omega)
      · rw [at_cons]; exact ih.2.2 (by omega)
    · have : (c == 48) = false := by simpa using hc
      simp only [List.takeWhile_cons, this, Bool.false_eq_true, ↓reduceIte, List.length_nil]
      exact ⟨Nat.zero_le _, fun k hk => by omega, fun _ => by simpa [at_] using hc⟩

theorem lz_unique {l : List Nat} {z : Nat} (h1 : z ≤ l.length) (h2 : ∀ k, k < z → at_ l k = 48)
    (h3 : z < l.length → at_ l z ≠ 48) : lz l = z := by
  obtain ⟨g1, g2, g3⟩ := lz_spec l
  rcases Nat.lt_trichotomy (lz l) z with h | h | h
  · exact absurd (h2 _ h) (g3 (by omega))
  · exact h
  · exact absurd (g2 _ h) (h3 (by omega))

/-! ## The value of a digit list -/

theorem decVal_digN (l : List Nat) : decVal l = digN (fun i => at_ l i - 48) l.length 0 := by
  unfold decVal
  have gen : ∀ (l : List Nat) (v : Nat), l.foldl (fun a c => 10 * a + (c - 48)) v =
      v * 10 ^ l.length + digN (fun i => at_ l i - 48) l.length 0 := by
    intro l
    induction l with
    | nil => intro v; simp [show ∀ f, digN f 0 0 = 0 from fun _ => rfl]
    | cons c cs ih =>
      intro v
      rw [List.foldl_cons, ih, List.length_cons, digN_succ]
      have shift : ∀ (n i : Nat), digN (fun i => at_ (c :: cs) i - 48) n (i + 1) = digN (fun i => at_ cs i - 48) n i := by
        intro n
        induction n with
        | zero => intro i; rfl
        | succ n ih2 => intro i; rw [digN_succ, digN_succ, ih2, at_cons]
      rw [shift, show at_ (c :: cs) 0 = c from rfl, Nat.pow_succ]
      grind
  rw [gen]; simp

/-- Leading zeros add nothing. -/
theorem decVal_lz (l : List Nat) : decVal l = digN (fun i => at_ l (lz l + i) - 48) (l.length - lz l) 0 := by
  obtain ⟨h1, h2, -⟩ := lz_spec l
  have h := digN_add (fun i => at_ l i - 48) (lz l) (l.length - lz l) 0
  rw [show lz l + (l.length - lz l) = l.length by omega, digN_zeros (lz l) 0 (fun j _ hj => by
    show at_ l j - 48 = 0; rw [h2 j (by omega)]), Nat.zero_mul, Nat.zero_add, Nat.zero_add] at h
  rw [decVal_digN, h]
  have shift : ∀ (n i : Nat), digN (fun i => at_ l i - 48) n (lz l + i) = digN (fun i => at_ l (lz l + i) - 48) n i := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih => intro i; rw [digN_succ, digN_succ, ← ih, Nat.add_assoc]
  have := shift (l.length - lz l) 0
  rwa [Nat.add_zero] at this

theorem decVal_lt {l : List Nat} (h : ∀ c ∈ l, isDigit c = true) : decVal l < 10 ^ l.length := by
  rw [decVal_digN]
  refine digN_lt _ 0 (fun j _ hj => ?_)
  have := h _ (at_mem (l := l) (k := j) (by omega))
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  show at_ l j - 48 < 10; omega

theorem decVal_ge {l : List Nat} (h : lz l < l.length) (hd : ∀ c ∈ l, isDigit c = true) :
    10 ^ (l.length - lz l - 1) ≤ decVal l := by
  rw [decVal_lz]
  have := digN_ge (dig := fun i => at_ l (lz l + i) - 48) (n := l.length - lz l - 1) (by
    have h1 := (lz_spec l).2.2 h
    have h2 := hd _ (at_mem h)
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h2
    show at_ l (lz l + 0) - 48 ≠ 0; rw [Nat.add_zero]; omega)
  rwa [show l.length - lz l - 1 + 1 = l.length - lz l by omega] at this

/-! ## The significand -/

/-- dtoa.c:1417-1449: the end, `s0`, `lz`, `ndigits` and `fraclen`. -/
def mantPart (s : List Nat) (p0 : Nat) : Nat × Nat × Bool × Nat × Nat :=
  let isZ : Nat → Bool := (· == 48)
  let p1 := scanFrom s isZ p0
  let lz0 : Bool := p1 != p0
  let s0a := p1
  let p2 := scanFrom s isDigit p1
  let ndigits0 := p2 - p1
  if at_ s p2 == 46 then
    let q0 := p2 + 1
    let (q1, s0b, lz1, fl0) : Nat × Nat × Bool × Nat :=
      if ndigits0 == 0 then
        let t := scanFrom s isZ q0
        (t, t, lz0 || t != q0, t - q0)
      else (q0, s0a, lz0, 0)
    let q2 := scanFrom s isDigit q1
    (q2, s0b, lz1, ndigits0 + (q2 - q1), fl0 + (q2 - q1))
  else (p2, s0a, lz0, ndigits0, 0)

/-- dtoa.c:1470-1513: the exponent, clipped, and `*se`. -/
def expPart (s : List Nat) (p3 : Nat) : Int × Nat :=
  let isZ : Nat → Bool := (· == 48)
  let c := at_ s p3
  if c == 101 || c == 69 then
    let c1 := at_ s (p3 + 1)
    let (esign, q0) : Bool × Nat :=
      if c1 == 45 then (true, p3 + 2) else if c1 == 43 then (false, p3 + 2) else (false, p3 + 1)
    let q1 := scanFrom s isZ q0
    let lz' : Bool := q1 != q0
    let q2 := scanFrom s isDigit q1
    let abs_exp := expDigits s q1 q2
    let e1 : Int := if 9 < q2 - q1 || MAX_ABS_EXP < abs_exp then MAX_ABS_EXP else abs_exp
    let e2 := if esign then -e1 else e1
    (e2, if q2 == q1 && !lz' then p3 else q2)
  else (0, p3)

/-- dtoa.c:1407-1415. -/
def signPart (s : List Nat) (s00 : Nat) : Bool × Nat :=
  if at_ s s00 == 45 then (true, s00 + 1) else if at_ s s00 == 43 then (false, s00 + 1) else (false, s00)

theorem strtodParse_eq (s : List Nat) (s00 : Nat) : strtodParse s s00 =
    (let sg := signPart s s00
     let m := mantPart s sg.2
     if m.2.2.2.1 == 0 && !m.2.2.1 then none
     else if MAX_DIGITS < m.2.2.2.1 || MAX_DIGITS < m.2.2.2.2 then none
     else
      let nd0 : Int := (m.2.2.2.1 : Int) - m.2.2.2.2
      some { sign := sg.1, s0 := m.2.1, nd := m.2.2.2.1, nd0 := if nd0 ≤ 0 then m.2.2.2.1 else nd0,
             e := (expPart s m.1).1 - ((m.2.2.2.1 : Int) - nd0), se := (expPart s m.1).2 }) := by
  unfold strtodParse mantPart expPart signPart
  rfl

theorem isDigit_z : isDigit 0 = false := by decide

/-- What the significand scan returns for digits `I`, and `F` after a point. -/
theorem mantPart_ok {s : List Nat} {p0 : Nat} {I F : List Nat} {dot : Bool}
    (hI : ∀ k, k < I.length → at_ s (p0 + k) = at_ I k) (hId : ∀ c ∈ I, isDigit c = true)
    (hFd : ∀ c ∈ F, isDigit c = true)
    (h1 : dot = true → at_ s (p0 + I.length) = 46 ∧ (∀ k, k < F.length → at_ s (p0 + I.length + 1 + k) = at_ F k) ∧
      isDigit (at_ s (p0 + I.length + 1 + F.length)) = false)
    (h2 : dot = false → F = [] ∧ isDigit (at_ s (p0 + I.length)) = false ∧ at_ s (p0 + I.length) ≠ 46) :
    ∃ s0 lzf, mantPart s p0 = (p0 + I.length + (if dot then 1 + F.length else 0), s0, lzf,
        (I ++ F).length - lz (I ++ F), F.length) ∧
      (lzf = true ↔ 0 < lz (I ++ F)) ∧
      ∀ i, i < (I ++ F).length - lz (I ++ F) →
        at_ s (s0 + if (i : Int) < (if (((I ++ F).length - lz (I ++ F) : Nat) : Int) - F.length ≤ 0
          then (((I ++ F).length - lz (I ++ F) : Nat) : Int)
          else (((I ++ F).length - lz (I ++ F) : Nat) : Int) - F.length) then i else i + 1) = at_ (I ++ F) (lz (I ++ F) + i) := by
  obtain ⟨z1, z2, z3⟩ := lz_spec I
  have hz0 : ((0 : Nat) == 48) = false := by decide
  have d48 : ∀ c, isDigit c = false → (c == 48) = false := isDigit_of
  have hnext : isDigit (at_ s (p0 + I.length)) = false := by
    cases dot
    · exact (h2 rfl).2.1
    · rw [(h1 rfl).1]; decide
  -- leading zeros, then the integer digits
  have e1 : scanFrom s (· == 48) p0 = p0 + lz I := by
    refine scan_to hz0 (fun k hk => ?_) ?_
    · rw [hI k (by omega), z2 k hk]; rfl
    · by_cases h : lz I < I.length
      · rw [hI _ h]; simpa using z3 h
      · rw [show lz I = I.length by omega]; exact d48 _ hnext
  have e2 : scanFrom s isDigit (p0 + lz I) = p0 + I.length := by
    have := scan_to (s := s) (p := isDigit) isDigit_z (i := p0 + lz I) (n := I.length - lz I) (fun k hk => by
      rw [Nat.add_assoc, hI _ (by omega)]; exact hId _ (at_mem (by omega)))
      (by rw [show p0 + lz I + (I.length - lz I) = p0 + I.length by omega]; exact hnext)
    rw [this]; omega
  have hatI : ∀ k, k < I.length → at_ (I ++ F) k = at_ I k := fun k hk => at_in F hk
  have hatF : ∀ k, at_ (I ++ F) (I.length + k) = at_ F k := at_app I F
  -- leading zeros of the whole
  have hlzI : lz I < I.length → lz (I ++ F) = lz I := fun h =>
    lz_unique (by simp; omega) (fun k hk => by rw [hatI k (by omega)]; exact z2 k hk)
      (fun _ => by rw [hatI _ h]; exact z3 h)
  obtain ⟨y1, y2, y3⟩ := lz_spec F
  have hlzF : lz I = I.length → lz (I ++ F) = I.length + lz F := fun h =>
    lz_unique (by simp; omega) (fun k hk => by
      by_cases hk2 : k < I.length
      · rw [hatI k hk2]; exact z2 k (by omega)
      · rw [show k = I.length + (k - I.length) by omega, hatF]; exact y2 _ (by omega))
      (fun hlt => by rw [hatF]; exact y3 (by simp at hlt; omega))
  unfold mantPart
  simp only [e1, e2]
  cases dot with
  | false =>
    obtain ⟨rfl, -, h46⟩ := h2 rfl
    have h46' : (at_ s (p0 + I.length) == 46) = false := by simpa using h46
    simp only [h46', Bool.false_eq_true, ↓reduceIte, List.append_nil, List.length_nil, Nat.add_zero]
    refine ⟨p0 + lz I, _, by rw [show p0 + I.length - (p0 + lz I) = I.length - lz I by omega], ?_, ?_⟩
    · simp; omega
    · intro i hi
      have : (i : Int) < (if ((I.length - lz I : Nat) : Int) - (0 : Nat) ≤ 0 then ((I.length - lz I : Nat) : Int)
          else ((I.length - lz I : Nat) : Int) - (0 : Nat)) := by split <;> omega
      simp only [this, ↓reduceIte]
      rw [Nat.add_assoc, hI _ (by omega)]
  | true =>
    obtain ⟨h46, hF, hend⟩ := h1 rfl
    simp only [h46, beq_self_eq_true, ↓reduceIte]
    by_cases hall : lz I = I.length
    · -- no digit before the point but zeros
      have c0 : (p0 + I.length - (p0 + lz I) == 0) = true := by simp; omega
      simp only [c0, ↓reduceIte]
      have e3 : scanFrom s (· == 48) (p0 + I.length + 1) = p0 + I.length + 1 + lz F := by
        refine scan_to hz0 (fun k hk => ?_) ?_
        · rw [hF k (by omega), y2 k hk]; rfl
        · by_cases h : lz F < F.length
          · rw [hF _ h]; simpa using y3 h
          · rw [show lz F = F.length by omega]; exact d48 _ hend
      have e4 : scanFrom s isDigit (p0 + I.length + 1 + lz F) = p0 + I.length + 1 + F.length := by
        have := scan_to (s := s) (p := isDigit) isDigit_z (i := p0 + I.length + 1 + lz F) (n := F.length - lz F) (fun k hk => by
          rw [Nat.add_assoc _ (lz F), hF _ (by omega)]; exact hFd _ (at_mem (by omega)))
          (by rw [show p0 + I.length + 1 + lz F + (F.length - lz F) = p0 + I.length + 1 + F.length by omega]; exact hend)
        rw [this]; omega
      simp only [e3, e4]
      rw [hlzF hall]
      have hlen : (I ++ F).length - (I.length + lz F) = F.length - lz F := by simp; omega
      rw [hlen]
      refine ⟨p0 + I.length + 1 + lz F, (p0 + lz I != p0 || p0 + I.length + 1 + lz F != p0 + I.length + 1), ?_, ?_, ?_⟩
      · refine Prod.ext (by simp only; omega) (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))) <;> simp only <;> omega
      · simp; omega
      · intro i hi
        have : (i : Int) < (if ((F.length - lz F : Nat) : Int) - F.length ≤ 0 then ((F.length - lz F : Nat) : Int)
            else ((F.length - lz F : Nat) : Int) - F.length) := by split <;> omega
        simp only [this, ↓reduceIte]
        rw [Nat.add_assoc _ (lz F), hF _ (by omega), Nat.add_assoc, hatF]
    · have hlt : lz I < I.length := by omega
      have c0 : (p0 + I.length - (p0 + lz I) == 0) = false := by simp; omega
      simp only [c0, Bool.false_eq_true, ↓reduceIte]
      have e4 : scanFrom s isDigit (p0 + I.length + 1) = p0 + I.length + 1 + F.length :=
        scan_to isDigit_z (fun k hk => by rw [hF k hk]; exact hFd _ (at_mem hk)) hend
      simp only [e4]
      rw [hlzI hlt]
      have hlen : (I ++ F).length - lz I = (I.length - lz I) + F.length := by simp; omega
      rw [hlen]
      refine ⟨p0 + lz I, (p0 + lz I != p0), ?_, ?_, ?_⟩
      · refine Prod.ext (by simp only; omega) (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))) <;> simp only <;> omega
      · simp; omega
      · intro i hi
        have : (if ((I.length - lz I + F.length : Nat) : Int) - F.length ≤ 0 then ((I.length - lz I + F.length : Nat) : Int)
            else ((I.length - lz I + F.length : Nat) : Int) - F.length) = ((I.length - lz I : Nat) : Int) := by split <;> omega
        rw [this]
        by_cases hi2 : (i : Int) < ((I.length - lz I : Nat) : Int)
        · simp only [hi2, ↓reduceIte]
          rw [Nat.add_assoc, hI _ (by omega), hatI _ (by omega)]
        · simp only [hi2, ↓reduceIte]
          rw [show p0 + lz I + (i + 1) = p0 + I.length + 1 + (lz I + i - I.length) by omega, hF _ (by omega),
            show lz I + i = I.length + (lz I + i - I.length) by omega, hatF]
          congr 1; omega

/-! ## The exponent -/

/-- The exponent `_Py_dg_strtod` keeps, dtoa.c:1503-1506. -/
def clipExp (x : List Nat) : Nat := if 9 < x.length - lz x ∨ MAX_ABS_EXP < decVal x then MAX_ABS_EXP else decVal x

theorem expDigits_ok {s : List Nat} {f : Nat → Nat} {i n : Nat} (hn : n ≤ 9)
    (h : ∀ k, k < n → at_ s (i + k) - 48 = f k) (hf : ∀ k, k < n → f k < 10) : expDigits s i (i + n) = digN f n 0 := by
  unfold expDigits
  rw [show i + n - i = n by omega]
  have gen : ∀ m, m ≤ n → (List.range m).foldl (fun acc k => (10 * acc + (at_ s (i + k) - 48)) % 2 ^ 32) 0 = digN f m 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      have h1 : digN f (m + 1) 0 = 10 * digN f m 0 + f m := by
        rw [digN_add, digN_one, Nat.zero_add]; omega
      have h2 : digN f (m + 1) 0 < 10 ^ (m + 1) := digN_lt _ 0 (fun j _ hj => hf j (by omega))
      have h3 : 10 ^ (m + 1) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [h m (by omega), ← h1]
      exact Nat.mod_eq_of_lt (by omega)
  exact gen n (Nat.le_refl _)

/-- A written exponent. -/
theorem expPart_some {s : List Nat} {p3 : Nat} {sg : Option Bool} {x : List Nat}
    (hm : at_ s p3 = 101 ∨ at_ s p3 = 69)
    (h : ∀ k, k < (Numeral.signText sg ++ x).length → at_ s (p3 + 1 + k) = at_ (Numeral.signText sg ++ x) k)
    (hx : x ≠ []) (hxd : ∀ c ∈ x, isDigit c = true)
    (hend : isDigit (at_ s (p3 + 1 + (Numeral.signText sg ++ x).length)) = false) :
    expPart s p3 = (if sg = some true then -(clipExp x : Int) else clipExp x, p3 + 1 + (Numeral.signText sg ++ x).length) := by
  have hxl : 0 < x.length := List.length_pos_iff.2 hx
  -- past the sign
  have hsg : (if at_ s (p3 + 1) == 45 then (true, p3 + 2) else if at_ s (p3 + 1) == 43 then (false, p3 + 2)
      else (false, p3 + 1)) = (decide (sg = some true), p3 + 1 + (Numeral.signText sg).length) := by
    have h0 := h 0 (by simp; omega)
    rw [Nat.add_zero] at h0
    rw [h0]
    match sg with
    | none =>
      have hd := hxd _ (at_mem hxl)
      simp only [Numeral.signText, List.nil_append]
      simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
      have a1 : (at_ x 0 == 45) = false := by simp; omega
      have a2 : (at_ x 0 == 43) = false := by simp; omega
      simp [a1, a2]
    | some false => rfl
    | some true => rfl
  have hX : ∀ k, k < x.length → at_ s (p3 + 1 + (Numeral.signText sg).length + k) = at_ x k := by
    intro k hk
    rw [Nat.add_assoc, h _ (by simp; omega), at_app]
  have hend : isDigit (at_ s (p3 + 1 + (Numeral.signText sg).length + x.length)) = false := by
    rw [List.length_append] at hend; rwa [Nat.add_assoc (p3 + 1)]
  rw [List.length_append]
  unfold expPart
  have hc : (at_ s p3 == 101 || at_ s p3 == 69) = true := by simpa using hm
  simp only [hc, ↓reduceIte, hsg]
  rw [← Nat.add_assoc (p3 + 1)]
  generalize p3 + 1 + (Numeral.signText sg).length = q0 at *
  obtain ⟨z1, z2, z3⟩ := lz_spec x
  have e1 : scanFrom s (· == 48) q0 = q0 + lz x := by
    refine scan_to (by decide) (fun k hk => ?_) ?_
    · rw [hX k (by omega), z2 k hk]; rfl
    · by_cases h : lz x < x.length
      · rw [hX _ h]; simpa using z3 h
      · rw [show lz x = x.length by omega]; exact isDigit_of _ hend
  have e2 : scanFrom s isDigit (q0 + lz x) = q0 + x.length := by
    have := scan_to (s := s) (p := isDigit) isDigit_z (i := q0 + lz x) (n := x.length - lz x) (fun k hk => by
      rw [Nat.add_assoc, hX _ (by omega)]; exact hxd _ (at_mem (by omega)))
      (by rw [show q0 + lz x + (x.length - lz x) = q0 + x.length by omega]; exact hend)
    rw [this]; omega
  simp only [e1, e2]
  have hse : (q0 + x.length == q0 + lz x && !(q0 + lz x != q0)) = false := by
    by_cases h : lz x = 0
    · simp [h]; omega
    · simp [h]
  simp only [hse, Bool.false_eq_true, ↓reduceIte]
  have hclip : (if (decide (9 < q0 + x.length - (q0 + lz x)) || decide (MAX_ABS_EXP < expDigits s (q0 + lz x) (q0 + x.length))) = true
      then (MAX_ABS_EXP : Int) else (expDigits s (q0 + lz x) (q0 + x.length) : Int)) = (clipExp x : Int) := by
    unfold clipExp
    rw [show q0 + x.length - (q0 + lz x) = x.length - lz x by omega]
    by_cases h9 : 9 < x.length - lz x
    · simp [h9]
    · have : expDigits s (q0 + lz x) (q0 + x.length) = decVal x := by
        have h5 := expDigits_ok (s := s) (f := fun i => at_ x (lz x + i) - 48) (i := q0 + lz x) (n := x.length - lz x) (by omega)
          (fun k hk => by rw [Nat.add_assoc, hX _ (by omega)]) (fun k hk => by
            have := hxd _ (at_mem (l := x) (k := lz x + k) (by omega))
            simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
            show at_ x (lz x + k) - 48 < 10; omega)
        rw [show q0 + lz x + (x.length - lz x) = q0 + x.length by omega] at h5
        rw [h5, decVal_lz]
      rw [this]
      by_cases hb : MAX_ABS_EXP < decVal x <;> simp [h9, hb]
  rw [hclip]
  by_cases hs : sg = some true <;> simp [hs]

/-- No exponent: nothing is consumed, and a bare `e` or `e+` is given back. -/
theorem expPart_none {s : List Nat} {p3 : Nat}
    (h : at_ s p3 = 101 ∨ at_ s p3 = 69 →
      isDigit (at_ s (p3 + 1)) = false ∧ (at_ s (p3 + 1) = 43 ∨ at_ s (p3 + 1) = 45 → isDigit (at_ s (p3 + 2)) = false)) :
    expPart s p3 = (0, p3) := by
  unfold expPart
  by_cases hc : at_ s p3 = 101 ∨ at_ s p3 = 69
  · have hc' : (at_ s p3 == 101 || at_ s p3 == 69) = true := by simpa using hc
    obtain ⟨h1, h2⟩ := h hc
    simp only [hc', ↓reduceIte]
    -- where the digits would start
    have key : ∀ (es : Bool) (q0 : Nat), isDigit (at_ s q0) = false →
        ((if es = true then -(if (decide (9 < scanFrom s isDigit (scanFrom s (· == 48) q0) - scanFrom s (· == 48) q0) ||
            decide (MAX_ABS_EXP < expDigits s (scanFrom s (· == 48) q0) (scanFrom s isDigit (scanFrom s (· == 48) q0)))) = true
              then (MAX_ABS_EXP : Int) else (expDigits s (scanFrom s (· == 48) q0) (scanFrom s isDigit (scanFrom s (· == 48) q0)) : Int))
            else (if (decide (9 < scanFrom s isDigit (scanFrom s (· == 48) q0) - scanFrom s (· == 48) q0) ||
            decide (MAX_ABS_EXP < expDigits s (scanFrom s (· == 48) q0) (scanFrom s isDigit (scanFrom s (· == 48) q0)))) = true
              then (MAX_ABS_EXP : Int) else (expDigits s (scanFrom s (· == 48) q0) (scanFrom s isDigit (scanFrom s (· == 48) q0)) : Int)),
          if (scanFrom s isDigit (scanFrom s (· == 48) q0) == scanFrom s (· == 48) q0 && !(scanFrom s (· == 48) q0 != q0)) = true
            then p3 else scanFrom s isDigit (scanFrom s (· == 48) q0)) : Int × Nat) = (0, p3) := by
      intro es q0 hq
      have a1 : scanFrom s (· == 48) q0 = q0 := scanFrom_stop (isDigit_of _ hq)
      have a2 : scanFrom s isDigit q0 = q0 := scanFrom_stop hq
      have a3 : expDigits s q0 q0 = 0 := by unfold expDigits; simp
      rw [a1, a2, a3]
      have a4 : (decide (9 < q0 - q0) || decide (MAX_ABS_EXP < 0)) = false := by simp
      simp only [a4, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, bne_self_eq_false, Bool.not_false, Bool.and_self]
      cases es <;> rfl
    by_cases m : at_ s (p3 + 1) = 45
    · have m' : (at_ s (p3 + 1) == 45) = true := by simpa using m
      simp only [m', ↓reduceIte]
      exact key true (p3 + 2) (h2 (Or.inr m))
    · have m' : (at_ s (p3 + 1) == 45) = false := by simpa using m
      by_cases m2 : at_ s (p3 + 1) = 43
      · have m2' : (at_ s (p3 + 1) == 43) = true := by simpa using m2
        simp only [m', m2', Bool.false_eq_true, ↓reduceIte]
        exact key false (p3 + 2) (h2 (Or.inl m2))
      · have m2' : (at_ s (p3 + 1) == 43) = false := by simpa using m2
        simp only [m', m2', Bool.false_eq_true, ↓reduceIte]
        exact key false (p3 + 1) h1
  · have hc' : (at_ s p3 == 101 || at_ s p3 == 69) = false := by simpa using hc
    simp only [hc', Bool.false_eq_true, ↓reduceIte]

/-! ## The whole parser on a numeral -/

/-- The exponent after the clipping of dtoa.c:1503-1508. -/
def clipVal (n : Numeral) : Int :=
  match n.exp with
  | none => 0
  | some (_, sg, x) => if sg = some true then -(clipExp x : Int) else clipExp x

/-- The value `_Py_dg_strtod` rounds. -/
def clipped (n : Numeral) : Rat :=
  (decVal n.digits : Rat) * (10 : Rat) ^ (clipVal n - ((n.frac.getD []).length : Int))

theorem parse_text {n : Numeral} {pre rest : List Nat} (hv : n.Valid) (hs : n.Stops rest) :
    (MAX_DIGITS < n.digits.length - lz n.digits ∨ MAX_DIGITS < (n.frac.getD []).length →
      strtodParse (pre ++ (n.text ++ rest)) pre.length = none) ∧
    (n.digits.length - lz n.digits ≤ MAX_DIGITS → (n.frac.getD []).length ≤ MAX_DIGITS →
      ∃ p, strtodParse (pre ++ (n.text ++ rest)) pre.length = some p ∧ p.sign = decide (n.sign = some true) ∧
        p.se = pre.length + n.text.length ∧ ParseOK (pre ++ (n.text ++ rest)) p ∧
        parsedValue (pre ++ (n.text ++ rest)) p =
          (decVal n.digits : Rat) * (10 : Rat) ^ (clipVal n - ((n.frac.getD []).length : Int)) ∧
        p.nd = n.digits.length - lz n.digits ∧ p.e = clipVal n - ((n.frac.getD []).length : Int) ∧
        (∀ i, i < p.nd → sigChar (pre ++ (n.text ++ rest)) p.s0 p.nd0 i = at_ n.digits (lz n.digits + i))) := by
  obtain ⟨v1, v2, v3⟩ := hv
  obtain ⟨t1, t2⟩ := hs
  generalize hS : pre ++ (n.text ++ rest) = s
  -- positions
  have a0 : ∀ k, at_ s (pre.length + k) = at_ (n.text ++ rest) k := fun k => by rw [← hS]; exact at_app _ _ k
  have htx : n.text ++ rest = Numeral.signText n.sign ++ (n.int ++ (Numeral.fracText n.frac ++ (Numeral.expText n.exp ++ rest))) := by
    unfold Numeral.text; simp only [List.append_assoc]
  rw [htx] at a0
  have a1 : ∀ k, at_ s (pre.length + (Numeral.signText n.sign).length + k) =
      at_ (n.int ++ (Numeral.fracText n.frac ++ (Numeral.expText n.exp ++ rest))) k := fun k => by
    rw [Nat.add_assoc, a0, at_app]
  have a2 : ∀ k, at_ s (pre.length + (Numeral.signText n.sign).length + n.int.length + k) =
      at_ (Numeral.fracText n.frac ++ (Numeral.expText n.exp ++ rest)) k := fun k => by
    rw [Nat.add_assoc, a1, at_app]
  have a3 : ∀ k, at_ s (pre.length + (Numeral.signText n.sign).length + n.int.length + (Numeral.fracText n.frac).length + k) =
      at_ (Numeral.expText n.exp ++ rest) k := fun k => by
    rw [Nat.add_assoc, a2, at_app]
  have dI : ∀ c ∈ n.int, isDigit c = true := fun c hc => v1 c (by unfold Numeral.digits; simp [hc])
  have dF : ∀ c ∈ n.frac.getD [], isDigit c = true := fun c hc => v1 c (by unfold Numeral.digits; simp only [List.mem_append]; exact Or.inr hc)
  -- after the significand: a marker or the rest
  have hE0 : isDigit (at_ (Numeral.expText n.exp ++ rest) 0) = false ∧
      (n.frac = none → at_ (Numeral.expText n.exp ++ rest) 0 ≠ 46) := by
    cases hx : n.exp with
    | none => exact ⟨t1, (t2 hx).1⟩
    | some q =>
      obtain ⟨m, sg, x⟩ := q
      have hm := (v3 m sg x hx).1
      have : at_ (Numeral.expText (some (m, sg, x)) ++ rest) 0 = m := rfl
      rw [this]
      rcases hm with rfl | rfl <;> exact ⟨by decide, fun _ => by decide⟩
  -- the sign
  have hsign : signPart s pre.length = (decide (n.sign = some true), pre.length + (Numeral.signText n.sign).length) := by
    unfold signPart
    match hsg : n.sign with
    | none =>
      have h0 := a1 0
      rw [hsg] at h0
      simp only [Numeral.signText, List.length_nil, Nat.add_zero] at h0
      -- the next character is a digit or the point
      have : at_ s pre.length ≠ 45 ∧ at_ s pre.length ≠ 43 := by
        rw [h0]
        cases hi : n.int with
        | cons c cs =>
          have := dI c (by rw [hi]; simp)
          simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
          show c ≠ 45 ∧ c ≠ 43; omega
        | nil =>
          cases hf : n.frac with
          | none => exact absurd (show n.digits = [] by unfold Numeral.digits; rw [hi, hf]; rfl) v2
          | some f => show (46 : Nat) ≠ 45 ∧ (46 : Nat) ≠ 43; decide
      have b1 : (at_ s pre.length == 45) = false := by simpa using this.1
      have b2 : (at_ s pre.length == 43) = false := by simpa using this.2
      simp [b1, b2, Numeral.signText]
    | some true =>
      have h0 := a0 0
      rw [hsg, Nat.add_zero] at h0
      have : at_ s pre.length = 45 := h0
      simp [this, Numeral.signText]
    | some false =>
      have h0 := a0 0
      rw [hsg, Nat.add_zero] at h0
      have : at_ s pre.length = 43 := h0
      simp [this, Numeral.signText]
  -- the significand
  obtain ⟨s0, lzf, m1, m2, m3⟩ := mantPart_ok (s := s) (p0 := pre.length + (Numeral.signText n.sign).length)
    (I := n.int) (F := n.frac.getD []) (dot := n.frac.isSome) (fun k hk => by rw [a1, at_in _ hk]) dI dF
    (fun hdot => by
      cases hf : n.frac with
      | none => rw [hf] at hdot; simp at hdot
      | some f =>
        rw [hf] at a2 a3
        refine ⟨by have := a2 0; exact this, fun k hk => ?_, ?_⟩
        · have := a2 (k + 1)
          rw [Nat.add_assoc _ 1 k, Nat.add_comm 1 k, this]
          show at_ (46 :: (f ++ _)) (k + 1) = _
          rw [at_cons]; exact at_in _ hk
        · have := a3 0
          rw [Nat.add_zero, show (Numeral.fracText (some f)).length = 1 + f.length by simp [Numeral.fracText]; omega,
            ← Nat.add_assoc] at this
          show isDigit (at_ s (_ + 1 + f.length)) = false
          rw [this]; exact hE0.1)
    (fun hdot => by
      cases hf : n.frac with
      | some f => rw [hf] at hdot; simp at hdot
      | none =>
        rw [hf] at a3
        have := a3 0
        rw [Nat.add_zero, show (Numeral.fracText none).length = 0 from rfl, Nat.add_zero] at this
        refine ⟨rfl, ?_, ?_⟩
        · rw [this]; exact hE0.1
        · rw [this]; exact hE0.2 hf)
  have hfl : (if n.frac.isSome = true then 1 + (n.frac.getD []).length else 0) = (Numeral.fracText n.frac).length := by
    cases n.frac with
    | none => rfl
    | some f => simp [Numeral.fracText]; omega
  rw [hfl] at m1
  rw [show n.int ++ n.frac.getD [] = n.digits from rfl] at m1 m2 m3
  generalize hp3 : pre.length + (Numeral.signText n.sign).length + n.int.length + (Numeral.fracText n.frac).length = p3 at *
  -- the exponent
  have hexp : expPart s p3 = (clipVal n, pre.length + n.text.length) := by
    have hlen : pre.length + n.text.length = p3 + (Numeral.expText n.exp).length := by
      unfold Numeral.text; simp only [List.length_append]; omega
    rw [hlen]
    unfold clipVal
    cases hx : n.exp with
    | none =>
      rw [hx] at a3
      have a3 : ∀ k, at_ s (p3 + k) = at_ rest k := a3
      refine expPart_none ?_
      have b0 := a3 0
      rw [Nat.add_zero] at b0
      rw [b0, a3 1, a3 2]
      exact (t2 hx).2
    | some q =>
      obtain ⟨m, sg, x⟩ := q
      obtain ⟨hm, hxne, hxd⟩ := v3 m sg x hx
      rw [hx] at a3
      have a3 : ∀ k, at_ s (p3 + k) = at_ (m :: ((Numeral.signText sg ++ x) ++ rest)) k := a3
      have b1 : ∀ k, at_ s (p3 + 1 + k) = at_ ((Numeral.signText sg ++ x) ++ rest) k := fun k => by
        rw [Nat.add_assoc, Nat.add_comm 1 k, a3, at_cons]
      rw [expPart_some (sg := sg) (x := x) (by have := a3 0; rw [Nat.add_zero] at this; rw [this]; exact hm)
        (fun k hk => by rw [b1, at_in _ hk]) hxne hxd (by
          have := b1 (Numeral.signText sg ++ x).length
          rw [this, ← Nat.add_zero (Numeral.signText sg ++ x).length, at_app]; exact t1)]
      simp only [Numeral.expText, List.length_cons]
      congr 1; omega
  have hnone : (n.digits.length - lz n.digits == 0 && !lzf) = false := by
    by_cases h : n.digits.length - lz n.digits = 0
    · have hpos := List.length_pos_iff.2 v2
      have : lzf = true := m2.2 (by omega)
      simp [this]
    · simp [h]
  rw [strtodParse_eq]
  simp only [hsign, m1, hnone, hexp, Bool.false_eq_true, ↓reduceIte]
  constructor
  · intro h
    have : (decide (MAX_DIGITS < n.digits.length - lz n.digits) || decide (MAX_DIGITS < (n.frac.getD []).length)) = true := by
      simpa using h
    simp only [this, ↓reduceIte]
  · intro h1 h2
    have : (decide (MAX_DIGITS < n.digits.length - lz n.digits) || decide (MAX_DIGITS < (n.frac.getD []).length)) = false := by
      simp; omega
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    have hsig : ∀ i, i < n.digits.length - lz n.digits →
        sigChar s s0 (if ((n.digits.length - lz n.digits : Nat) : Int) - ((n.frac.getD []).length : Int) ≤ 0
          then ((n.digits.length - lz n.digits : Nat) : Int)
          else ((n.digits.length - lz n.digits : Nat) : Int) - ((n.frac.getD []).length : Int)) i =
          at_ n.digits (lz n.digits + i) := m3
    refine ⟨_, rfl, rfl, rfl, ⟨fun i hi => ?_, fun h0 => ?_⟩, ?_, rfl, by simp only; omega, hsig⟩
    · simp only at hi ⊢
      rw [hsig i hi]; exact v1 _ (at_mem (by omega))
    · simp only at h0 ⊢
      rw [hsig 0 h0, Nat.add_zero]; exact (lz_spec _).2.2 (by omega)
    · rw [parsedValue_eq]
      simp only
      rw [digN_congr (g := fun i => at_ n.digits (lz n.digits + i) - 48) _ 0 (fun j _ hj => by
        unfold sigDig; rw [hsig j (by omega)]), ← decVal_lz]
      congr 2; omega

/-! ## The parser on any string -/

/-- The digits that start at `i`. -/
def run (s : List Nat) (i : Nat) : List Nat := (s.drop i).takeWhile isDigit

theorem run_ok (s : List Nat) (i : Nat) : (∀ k, k < (run s i).length → at_ s (i + k) = at_ (run s i) k) ∧
    (∀ c ∈ run s i, isDigit c = true) ∧ isDigit (at_ s (i + (run s i).length)) = false := by
  have h0 : ∀ k, at_ s (i + k) = at_ (s.drop i) k := fun k => by
    simp [at_, List.getD_eq_getElem?_getD]
  have h1 : ∀ l : List Nat, (∀ k, k < (l.takeWhile isDigit).length → at_ l k = at_ (l.takeWhile isDigit) k) ∧
      (∀ c ∈ l.takeWhile isDigit, isDigit c = true) ∧ isDigit (at_ l (l.takeWhile isDigit).length) = false := by
    intro l
    induction l with
    | nil => exact ⟨fun k h => by simp at h, fun c h => by simp at h, by decide⟩
    | cons c cs ih =>
      by_cases hc : isDigit c = true
      · rw [List.takeWhile_cons, ite_eq_left hc]
        refine ⟨fun k hk => ?_, fun d hd => ?_, ?_⟩
        · cases k with
          | zero => rfl
          | succ k => rw [at_cons, at_cons]; exact ih.1 k (by simpa using hk)
        · rcases List.mem_cons.1 hd with rfl | hd
          · exact hc
          · exact ih.2.1 d hd
        · rw [List.length_cons, at_cons]; exact ih.2.2
      · rw [List.takeWhile_cons, ite_eq_right hc]
        exact ⟨fun k h => by simp at h, fun c h => by simp at h, by simpa [at_] using hc⟩
  simp only [h0]
  exact h1 (s.drop i)

/-- Whatever the parser accepts, the digits it hands on are digits, and the first is not zero. -/
theorem parse_ok {s : List Nat} {start : Nat} {p : Parsed} (h : strtodParse s start = some p) : ParseOK s p := by
  rw [strtodParse_eq] at h
  dsimp only at h
  generalize (signPart s start).2 = p0 at h
  obtain ⟨i1, i2, i3⟩ := run_ok s p0
  have key : ∃ e0 s0 lzf nd fl, mantPart s p0 = (e0, s0, lzf, nd, fl) ∧
      (∀ i, i < nd → isDigit (sigChar s s0 (if (nd : Int) - fl ≤ 0 then (nd : Int) else (nd : Int) - fl) i) = true) ∧
      (0 < nd → sigChar s s0 (if (nd : Int) - fl ≤ 0 then (nd : Int) else (nd : Int) - fl) 0 ≠ 48) := by
    have fin : ∀ (I F : List Nat) (s0 : Nat), (∀ c ∈ I ++ F, isDigit c = true) →
        (∀ i, i < (I ++ F).length - lz (I ++ F) →
          sigChar s s0 (if (((I ++ F).length - lz (I ++ F) : Nat) : Int) - F.length ≤ 0
            then (((I ++ F).length - lz (I ++ F) : Nat) : Int)
            else (((I ++ F).length - lz (I ++ F) : Nat) : Int) - F.length) i = at_ (I ++ F) (lz (I ++ F) + i)) →
        (∀ i, i < (I ++ F).length - lz (I ++ F) → isDigit (sigChar s s0 (if (((I ++ F).length - lz (I ++ F) : Nat) : Int) - F.length ≤ 0
            then (((I ++ F).length - lz (I ++ F) : Nat) : Int)
            else (((I ++ F).length - lz (I ++ F) : Nat) : Int) - F.length) i) = true) ∧
        (0 < (I ++ F).length - lz (I ++ F) → sigChar s s0 (if (((I ++ F).length - lz (I ++ F) : Nat) : Int) - F.length ≤ 0
            then (((I ++ F).length - lz (I ++ F) : Nat) : Int)
            else (((I ++ F).length - lz (I ++ F) : Nat) : Int) - F.length) 0 ≠ 48) := by
      intro I F s0 hd hs
      refine ⟨fun i hi => ?_, fun h0 => ?_⟩
      · rw [hs i hi]; exact hd _ (at_mem (by omega))
      · rw [hs 0 h0, Nat.add_zero]; exact (lz_spec _).2.2 (by omega)
    by_cases hdot : at_ s (p0 + (run s p0).length) = 46
    · obtain ⟨f1, f2, f3⟩ := run_ok s (p0 + (run s p0).length + 1)
      obtain ⟨s0, lzf, m1, -, m3⟩ := mantPart_ok (dot := true) i1 i2 f2 (fun _ => ⟨hdot, f1, f3⟩) (fun h => by cases h)
      have := fin _ _ s0 (fun c hc => (List.mem_append.1 hc).elim (i2 c) (f2 c)) m3
      exact ⟨_, _, _, _, _, m1, this.1, this.2⟩
    · obtain ⟨s0, lzf, m1, -, m3⟩ := mantPart_ok (F := []) (dot := false) i1 i2 (fun c hc => by cases hc)
        (fun h => by cases h) (fun _ => ⟨rfl, i3, hdot⟩)
      have := fin _ _ s0 (fun c hc => (List.mem_append.1 hc).elim (i2 c) (fun h => by cases h)) m3
      exact ⟨_, _, _, _, _, m1, this.1, this.2⟩
  obtain ⟨e0, s0, lzf, nd, fl, m1, m2, m3⟩ := key
  rw [m1] at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      exact ⟨m2, m3⟩

/-! ## The clipping -/

theorem decVal_lt_lz {l : List Nat} (h : ∀ c ∈ l, isDigit c = true) : decVal l < 10 ^ (l.length - lz l) := by
  rw [decVal_lz]
  refine digN_lt _ 0 (fun j _ hj => ?_)
  have := h _ (at_mem (l := l) (k := lz l + j) (by omega))
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at this
  show at_ l (lz l + j) - 48 < 10; omega

/-- The test of dtoa.c:1503 is true exactly from `10 ** 9` on. -/
theorem clipExp_eq {x : List Nat} (hd : ∀ c ∈ x, isDigit c = true) :
    clipExp x = if 1000000000 ≤ decVal x then 1100000000 else decVal x := by
  unfold clipExp MAX_ABS_EXP
  have h1 := decVal_lt_lz hd
  by_cases h : 9 < x.length - lz x
  · have h2 := decVal_ge (by omega) hd
    have h3 : 10 ^ 9 ≤ 10 ^ (x.length - lz x - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ite_eq_left (Or.inl h), ite_eq_left (by omega)]
  · have h3 : 10 ^ (x.length - lz x) ≤ 10 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The exponent after the clipping, from the exponent as written. -/
theorem clipVal_eq {n : Numeral} (hv : n.Valid) : clipVal n =
    if n.expVal ≤ -1000000000 then -1100000000 else if 1000000000 ≤ n.expVal then 1100000000 else n.expVal := by
  unfold clipVal Numeral.expVal
  cases hx : n.exp with
  | none => rfl
  | some q =>
    obtain ⟨m, sg, x⟩ := q
    simp only
    rw [clipExp_eq (hv.2.2 m sg x hx).2.2]
    generalize decVal x = X
    by_cases hs : sg = some true <;> by_cases hX : 1000000000 ≤ X <;> simp only [hs, hX, ↓reduceIte] <;>
      (repeat' split) <;> omega

/-- Digits times a power of ten far below their number is below half the smallest double. -/
theorem dec_tiny {l : List Nat} (hd : ∀ c ∈ l, isDigit c = true) {E : Int}
    (h : ((l.length - lz l : Nat) : Int) + E ≤ -400) :
    0 ≤ (decVal l : Rat) * (10 : Rat) ^ E ∧ (decVal l : Rat) * (10 : Rat) ^ E < pw (-1075) := by
  have hN2 : (decVal l : Rat) ≤ (10 : Rat) ^ ((l.length - lz l : Nat) : Int) := by
    rw [ten_nat]; exact_mod_cast Nat.le_of_lt (decVal_lt_lz hd)
  have a1 := Rat.mul_le_mul_of_nonneg_right hN2 (Rat.le_of_lt (ten_pos E))
  rw [← ten_add] at a1
  have a3 : (10 : Rat) ^ (-400 : Int) < pw (-1075) := by decide +kernel
  exact ⟨Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (ten_pos _)), DS.lt_le' (Rat.le_trans a1 (Dk.ten_le h)) a3⟩

theorem dec_big {N : Nat} (hN : N ≠ 0) {E : Int} (h : 400 ≤ E) : overflowLimit < (N : Rat) * (10 : Rat) ^ E := by
  have hN1 : (1 : Rat) ≤ (N : Rat) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have a1 := Rat.mul_le_mul_of_nonneg_right hN1 (Rat.le_of_lt (ten_pos E))
  have a3 : overflowLimit < (10 : Rat) ^ (400 : Int) := by decide +kernel
  rw [Rat.one_mul] at a1
  exact DS.lt_le a3 (Rat.le_trans (Dk.ten_le h) a1)

theorem dec_zero {N : Nat} (hN : N = 0) (E : Int) : (N : Rat) * (10 : Rat) ^ E = 0 := by
  subst hN; exact Rat.zero_mul _

theorem tiny_limit {v : Rat} (h : v < pw (-1075)) : ¬ overflowLimit < v := by
  have hbig : pw (-1075) < overflowLimit := by decide +kernel
  intro hc; grind

/-- The rounding of the clipped value, within the bounds of dtoa.c:1462. -/
theorem read_ok {n : Numeral} (hv : n.Valid) (h1 : n.digits.length - lz n.digits ≤ MAX_DIGITS)
    (h2 : (n.frac.getD []).length ≤ MAX_DIGITS) :
    ofRat (clipped n) = n.readMag ∧ (overflowLimit < clipped n ↔ n.Overflows) := by
  unfold MAX_DIGITS at h1 h2
  unfold clipped Numeral.readMag Numeral.Overflows
  rw [clipVal_eq hv]
  by_cases a : n.expVal ≤ -1000000000
  · obtain ⟨t1, t2⟩ := dec_tiny hv.1 (E := -1100000000 - ((n.frac.getD []).length : Int)) (by omega)
    simp only [a, ↓reduceIte]
    refine ⟨ofRat_tiny t1 t2, fun hc => absurd hc (tiny_limit t2), fun hc => ?_⟩
    rcases hc with hc | hc <;> omega
  · by_cases b : 1000000000 ≤ n.expVal
    · simp only [a, b, ↓reduceIte, true_and]
      by_cases h0 : decVal n.digits = 0
      · have hz : ofRat (0 : Rat) = zero false := by decide +kernel
        have hl : ¬ overflowLimit < (0 : Rat) := by decide +kernel
        unfold Numeral.absVal
        rw [dec_zero h0, dec_zero h0]
        simp [h0, hl]
      · have t := dec_big h0 (E := 1100000000 - ((n.frac.getD []).length : Int)) (by omega)
        simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte, true_or, iff_true]
        exact ⟨ofRat_inf (Rat.le_of_lt t), t⟩
    · simp only [a, b, ↓reduceIte, false_and, false_or]
      exact ⟨by first | rfl | trivial, fun h => ⟨by omega, h⟩, fun h => h.2⟩

/-- Where the clipping is harmless: the value read is the exact value correctly rounded. -/
theorem read_exact {n : Numeral} (hv : n.Valid)
    (h : n.expVal.natAbs < 1000000000 ∨
      (n.digits.length - lz n.digits + 400 ≤ MAX_DIGITS ∧ (n.frac.getD []).length + 400 ≤ MAX_DIGITS)) :
    n.readMag = ofRat n.absVal ∧ (n.Overflows ↔ overflowLimit < n.absVal) := by
  unfold MAX_DIGITS at h
  unfold Numeral.readMag Numeral.Overflows
  by_cases a : n.expVal ≤ -1000000000
  · obtain ⟨t1, t2⟩ := dec_tiny hv.1 (E := n.expVal - ((n.frac.getD []).length : Int)) (by omega)
    simp only [a, ↓reduceIte]
    refine ⟨(ofRat_tiny t1 t2).symm, fun hc => ?_, fun hc => absurd hc (tiny_limit t2)⟩
    rcases hc with hc | hc <;> omega
  · by_cases b : 1000000000 ≤ n.expVal
    · by_cases h0 : decVal n.digits = 0
      · have hl : ¬ overflowLimit < (0 : Rat) := by decide +kernel
        unfold Numeral.absVal
        rw [dec_zero h0]
        simp [a, h0, hl]
      · have t : overflowLimit < n.absVal :=
          dec_big h0 (E := n.expVal - ((n.frac.getD []).length : Int)) (by omega)
        simp only [a, b, h0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, true_or, true_iff]
        exact ⟨(ofRat_inf (Rat.le_of_lt t)).symm, t⟩
    · simp only [a, b, ↓reduceIte, false_and, false_or]
      exact ⟨by first | rfl | trivial, fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-- `_Py_dg_strtod` on a numeral, before the clipping is argued away. -/
theorem strtod_text {n : Numeral} {pre rest : List Nat} (hv : n.Valid) (hs : n.Stops rest)
    (hl : n.digits.length - lz n.digits ≤ MAX_DIGITS) (hfl : (n.frac.getD []).length ≤ MAX_DIGITS) :
    ∃ er, _Py_dg_strtod (pre ++ (n.text ++ rest)) pre.length =
        some (if n.sign = some true then (ofRat (clipped n)).neg else ofRat (clipped n), pre.length + n.text.length, er) ∧
      (er = true → overflowLimit < clipped n) ∧ (overflowLimit < clipped n → n.digits.length - lz n.digits ≤ 40 → er = true) := by
  obtain ⟨p, p1, p2, p3, p4, p5, p6, -⟩ := (parse_text (pre := pre) hv hs).2 hl hfl
  have ha := strtodAbs_ok p4
  have p5 : parsedValue (pre ++ (n.text ++ rest)) p = clipped n := p5
  refine ⟨decide (overflowLimit < headValue (pre ++ (n.text ++ rest)) p), ?_, ?_, ?_⟩
  · unfold _Py_dg_strtod strtodValue
    rw [p1]
    simp only [ha, Option.map_some, p2, p3, p5, decide_eq_true_eq]
  · intro her
    simp only [decide_eq_true_eq] at her
    rw [← p5]
    exact DS.lt_le her (headValue_le p4)
  · intro h1 h2
    have : headValue (pre ++ (n.text ++ rest)) p = clipped n := by
      have := (strip_ok (pre ++ (n.text ++ rest)) p.s0 p.nd0 p.nd).1
      unfold headValue STRTOD_DIGLIM
      rw [ite_eq_left (by omega), p5]
    simp only [this, decide_eq_true_eq]; exact h1

end DStr

/-! ## The statements -/

open DStr

theorem strtodCorrectlyRounded_proven : StrtodCorrectlyRounded := fun _ _ _ h => strtodAbs_ok (parse_ok h)

/-- `_Py_dg_strtod` on every decimal numeral it accepts, wherever it stands in a string and whatever
follows it. The two bounds are the code's own test (dtoa.c:1462): at most `MAX_DIGITS = 10 ** 9`
digits after the leading zeros, which do not count (`'0' * (10**9 + 1) + '1'` is `1.0`), and at most
as many after the point. Past either one the function rejects (`StrtodRejects`), so together they
are every numeral, and `StrtodEveryInput` is every string.

The result is `readMag`, with the sign put on last, so `-0.0` keeps it; `*se` is the end of the
numeral, the longest one that starts there; and `ERANGE` is set only for a value past
`2 ** 1024 - 2 ** 970` (so with an infinity), and always for such a value when it has at most 40
digits after its leading zeros (`StrtodCorrectlyRounded` says exactly when for more). Leading and
trailing zeros, a missing integer or fraction part, `e` or `E`, and signs are all covered
(`Numeral.Valid`, `Numeral.Stops`).

The last part says when that is the correctly rounded exact value: for every exponent below
`10 ** 9` in absolute value, and for every exponent when both digit counts are 400 below
`MAX_DIGITS`, which is the reason the comment at dtoa.c:200-204 gives. Otherwise the clipped
exponent can make it wrong (`StrtodClipHarmless`), and `readMag` is what it is then. -/
def StrtodNumeral : Prop :=
  ∀ (n : Numeral) (pre rest : List Nat), n.Valid → n.Stops rest →
    n.digits.length - lz n.digits ≤ MAX_DIGITS → (n.frac.getD []).length ≤ MAX_DIGITS →
    (∃ er, _Py_dg_strtod (pre ++ (n.text ++ rest)) pre.length =
        some (if n.sign = some true then n.readMag.neg else n.readMag, pre.length + n.text.length, er) ∧
      (er = true → n.Overflows) ∧ (n.Overflows → n.digits.length - lz n.digits ≤ 40 → er = true)) ∧
    ((n.expVal.natAbs < 1000000000 ∨
        (n.digits.length - lz n.digits + 400 ≤ MAX_DIGITS ∧ (n.frac.getD []).length + 400 ≤ MAX_DIGITS)) →
      n.readMag = ofRat n.absVal ∧ (n.Overflows ↔ overflowLimit < n.absVal))

theorem strtodNumeral_proven : StrtodNumeral := by
  intro n pre rest hv hs h1 h2
  have := strtod_text (pre := pre) hv hs h1 h2
  obtain ⟨c1, c2⟩ := read_ok hv h1 h2
  rw [c1, c2] at this
  exact ⟨this, read_exact hv⟩

/-- For a numeral of moderate length: no clipping to mention. -/
theorem strtod_numeral_short {n : Numeral} (pre : List Nat) {rest : List Nat} (hv : n.Valid) (hs : n.Stops rest)
    (h : n.digits.length + 400 ≤ MAX_DIGITS) :
    ∃ er, _Py_dg_strtod (pre ++ (n.text ++ rest)) pre.length =
        some (if n.sign = some true then (ofRat n.absVal).neg else ofRat n.absVal, pre.length + n.text.length, er) ∧
      (er = true → overflowLimit < n.absVal) ∧ (overflowLimit < n.absVal → n.digits.length ≤ 40 → er = true) := by
  have hfl : (n.frac.getD []).length ≤ n.digits.length := by unfold Numeral.digits; simp
  obtain ⟨⟨er, a1, a2, a3⟩, b⟩ := strtodNumeral_proven n pre rest hv hs (by omega) (by omega)
  obtain ⟨b1, b2⟩ := b (Or.inr ⟨by omega, by omega⟩)
  rw [b1] at a1
  exact ⟨er, a1, fun h => b2.1 (a2 h), fun h1 h2 => a3 (b2.2 h1) (by omega)⟩

/-- The same with `MAX_DIGITS` as the only bound: what the comment at dtoa.c:200-204 promises, that the exponent
clipping "can't affect the value of the output". -/
def StrtodClipHarmless : Prop :=
  ∀ (n : Numeral) (pre rest : List Nat), n.Valid → n.Stops rest → n.digits.length ≤ MAX_DIGITS →
    ∃ er, _Py_dg_strtod (pre ++ (n.text ++ rest)) pre.length =
        some (if n.sign = some true then (ofRat n.absVal).neg else ofRat n.absVal,
          pre.length + n.text.length, er)

/-- `.000...0001e1000000000` with `k + 1` digits after the point. -/
def clipExample (k : Nat) : Numeral :=
  { int := [], frac := some (List.replicate k 48 ++ [49]), exp := some (101, none, [49, 48, 48, 48, 48, 48, 48, 48, 48, 48]) }

theorem clipExample_val (k : Nat) : decVal (clipExample k).digits = 1 := by
  have h0 : ∀ k, decVal (List.replicate k 48) = 0 := by
    intro k
    unfold decVal
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, List.foldl_cons]; exact ih
  show decVal ([] ++ (List.replicate k 48 ++ [49])) = 1
  rw [List.nil_append]
  unfold decVal
  rw [List.foldl_append]
  have := h0 k
  unfold decVal at this
  rw [this]; rfl

/-- With `10 ** 9` digits after the point the value is `1`, and the result is infinity: an exponent
of ten digits is clipped to `1100000000` even when it is `1000000000`. -/
theorem strtodClipHarmless_refuted : ¬ StrtodClipHarmless := by
  intro h
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = 1000000000 := ⟨999999999, rfl⟩
  have hdl : (clipExample k).digits.length = 1000000000 := by
    show ([] ++ (List.replicate k 48 ++ [49])).length = _
    simp only [List.nil_append, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega
  have hfl : ((clipExample k).frac.getD []).length = 1000000000 := hdl
  have hv : (clipExample k).Valid := by
    refine ⟨fun c hc => ?_, fun h0 => ?_, fun m sg x hx => ?_⟩
    · have hc : c ∈ List.replicate k 48 ++ [49] := hc
      rcases List.mem_append.1 hc with hc | hc
      · rw [List.eq_of_mem_replicate hc]; decide
      · rw [List.mem_singleton.1 hc]; decide
    · rw [h0] at hdl; exact absurd hdl (by decide)
    · have hx : some (101, none, [49, 48, 48, 48, 48, 48, 48, 48, 48, 48]) = some (m, sg, x) := hx
      cases hx
      exact ⟨Or.inl rfl, by decide, by decide⟩
  have hs : (clipExample k).Stops [] := ⟨by decide, fun hc => by cases hc⟩
  obtain ⟨er, h1⟩ := h _ [] [] hv hs (by rw [hdl]; exact Nat.le_refl _)
  obtain ⟨er', h2, -, -⟩ := strtod_text (pre := []) hv hs (by rw [hdl]; exact Nat.sub_le _ _) (by rw [hfl]; exact Nat.le_refl _)
  rw [h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  have h3 := h2.1
  have hsn : ¬ (clipExample k).sign = some true := by intro hc; cases hc
  simp only [hsn, ↓reduceIte] at h3
  unfold Numeral.absVal clipped at h3
  have c1 : clipVal (clipExample k) = 1100000000 := by
    show ((clipExp [49, 48, 48, 48, 48, 48, 48, 48, 48, 48] : Nat) : Int) = _; decide
  have c2 : (clipExample k).expVal = 1000000000 := by
    show ((decVal [49, 48, 48, 48, 48, 48, 48, 48, 48, 48] : Nat) : Int) = _; decide
  rw [clipExample_val, hfl, c1, c2] at h3
  have e1 : (1000000000 : Int) - ((1000000000 : Nat) : Int) = 0 := by decide
  have h100 : (400 : Int) ≤ (1100000000 : Int) - ((1000000000 : Nat) : Int) := by decide
  rw [e1] at h3
  generalize (1100000000 : Int) - ((1000000000 : Nat) : Int) = E at *
  have a2 := Dk.ten_le h100
  have a3 : overflowLimit ≤ (10 : Rat) ^ (400 : Int) := by decide +kernel
  have one : ((1 : Nat) : Rat) = 1 := rfl
  rw [one, Rat.one_mul, Rat.one_mul, ofRat_inf (Rat.le_trans a3 a2)] at h3
  exact absurd h3 (by decide +kernel)

/-- When nothing is converted, `_Py_dg_strtod` returns `0.0` and leaves `*se` at the start: with an
optional sign, if neither a digit nor a point and a digit comes next (dtoa.c:1454-1458), and for a
numeral with more than `MAX_DIGITS` digits after its leading zeros or after its point
(dtoa.c:1462-1466). `errno` is untouched. -/
def StrtodRejects : Prop :=
  (∀ (s : List Nat) (i : Nat), isDigit (at_ s (signPart s i).2) = false →
    (at_ s (signPart s i).2 = 46 → isDigit (at_ s ((signPart s i).2 + 1)) = false) →
    _Py_dg_strtod s i = some (d0, i, false)) ∧
  (∀ (n : Numeral) (pre rest : List Nat), n.Valid → n.Stops rest →
    MAX_DIGITS < n.digits.length - lz n.digits ∨ MAX_DIGITS < (n.frac.getD []).length →
    _Py_dg_strtod (pre ++ (n.text ++ rest)) pre.length = some (d0, pre.length, false))

theorem strtodRejects_proven : StrtodRejects := by
  constructor
  · intro s i h1 h2
    have hp : strtodParse s i = none := by
      rw [strtodParse_eq]
      dsimp only
      generalize (signPart s i).2 = p0 at *
      have e1 : scanFrom s (· == 48) p0 = p0 := scanFrom_stop (isDigit_of _ h1)
      have e2 : scanFrom s isDigit p0 = p0 := scanFrom_stop h1
      have hm : (mantPart s p0).2.2.2.1 = 0 ∧ (mantPart s p0).2.2.1 = false := by
        unfold mantPart
        simp only [e1, e2]
        by_cases hd : at_ s p0 = 46
        · have h3 := h2 hd
          have e3 : scanFrom s (· == 48) (p0 + 1) = p0 + 1 := scanFrom_stop (isDigit_of _ h3)
          have e4 : scanFrom s isDigit (p0 + 1) = p0 + 1 := scanFrom_stop h3
          simp [hd, e3, e4]
        · have hd' : (at_ s p0 == 46) = false := by simpa using hd
          simp [hd']
      simp [hm.1, hm.2]
    unfold _Py_dg_strtod; rw [hp]
  · intro n pre rest hv hs h
    unfold _Py_dg_strtod; rw [(parse_text (pre := pre) hv hs).1 h]

end PyLean.Binary64
