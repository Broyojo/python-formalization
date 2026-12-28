import PyLean.TextLibs.BinasciiRest
import PyLean.TextLibs.BinasciiC

/-!
What `binascii.b2a_hex` (`hexlify`) and `binascii.a2b_hex` (`unhexlify`) give for every argument, CPython 3.15.2.
-/

set_option linter.deprecated false

namespace PyLean.TextLibs.Binascii

open PyLean

/-- `"0123456789abcdef"`. -/
def lowerHex : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 97, 98, 99, 100, 101, 102]
/-- `"0123456789ABCDEF"`. -/
def upperHex : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 65, 66, 67, 68, 69, 70]

/-- The two lower-case digits of a byte. -/
def hexTwo (b : Nat) : List Nat := [lowerHex.getD (b / 16) 0, lowerHex.getD (b % 16) 0]

/-- Whether a separator stands before byte `i` of `n`: there is a byte before it, and the bytes from the start (for a
negative `group`) or to the end (for a positive one) are a multiple of the group. -/
def hexCut (group : Int) (n i : Nat) : Bool :=
  decide (0 < i ∧ group ≠ 0 ∧ (if group < 0 then i else n - i) % group.natAbs = 0)

/-- `hexlify(data, sep, group)` with the separator byte `sep`, or none. -/
def hexText (sep : Option Nat) (group : Int) (data : List Nat) : List Nat :=
  data.zipIdx.flatMap fun (b, i) =>
    (match sep with
      | some c => if hexCut group data.length i then [c] else []
      | none => []) ++ hexTwo b

/-- The value of a hexadecimal digit, in either case. -/
def hexValue (c : Nat) : Option Nat := (lowerHex.idxOf? c).or (upperHex.idxOf? c)

def hexJoin : List Nat → List Nat
  | a :: b :: r => (a * 16 + b) :: hexJoin r
  | _ => []

/-- `unhexlify(s, ignorechars=g)`: every byte of `s` is a digit or in `g`, the digits are even in number, and each two
of them are a byte. -/
def hexBytes (g s : List Nat) : Py (List Nat) :=
  if s.any (fun c => (hexValue c).isNone && !g.contains c) then .error (err "Non-hexadecimal digit found")
  else
    let ds := s.filterMap hexValue
    if ds.length % 2 = 1 then .error (err "Odd number of hexadecimal digits") else .ok (hexJoin ds)

/-- What `b2a_hex(data, sep, bytes_per_sep)` does with any arguments. -/
def HexEncodeLaw (f : Data → SepArg → Py Int → Py (List Nat)) : Prop :=
  -- the value
  (∀ b sep c g, (∀ x ∈ b, x < 256) → -(2 ^ 63) ≤ g → g < 2 ^ 63 →
    (sep = .bytes [c] ∨ sep = .str [c] ∧ c < 256) → f (.bytes b) sep (.ok g) = .ok (hexText (some c) g b)) ∧
  (∀ b g, (∀ x ∈ b, x < 256) → -(2 ^ 63) ≤ g → g < 2 ^ 63 → f (.bytes b) .absent (.ok g) = .ok (hexText none g b)) ∧
  -- a separator that is refused
  (∀ b sep g, -(2 ^ 63) ≤ g → g < 2 ^ 63 →
    ((∃ l : List Nat, l.length ≠ 1 ∧ (sep = .bytes l ∨ sep = .str l)) ∨ (∃ n, n ≠ 1 ∧ sep = .seqlen n)) →
    f (.bytes b) sep (.ok g) = .error (.valueError "sep must be length 1.")) ∧
  (∀ b c g, -(2 ^ 63) ≤ g → g < 2 ^ 63 → 256 ≤ c →
    f (.bytes b) (.str [c]) (.ok g) = .error (.valueError "sep must be ASCII.")) ∧
  (∀ b g, -(2 ^ 63) ≤ g → g < 2 ^ 63 →
    f (.bytes b) (.seqlen 1) (.ok g) = .error (.typeError "sep must be str or bytes.")) ∧
  (∀ b e g, -(2 ^ 63) ≤ g → g < 2 ^ 63 → f (.bytes b) (.lenRaises e) (.ok g) = .error e) ∧
  -- a subclass instance with its own `__len__`: that length is tested, and the first character that it holds is taken
  (∀ b isStr v n g, (∀ x ∈ b, x < 256) → -(2 ^ 63) ≤ g → g < 2 ^ 63 → f (.bytes b) (.sub isStr v n) (.ok g) =
    if n ≠ 1 then .error (.valueError "sep must be length 1.")
    else if isStr = true ∧ ∃ x ∈ v, 256 ≤ x then .error (.valueError "sep must be ASCII.")
    else .ok (hexText (some (v.headD 0)) g b)) ∧
  -- the group is converted before the separator is looked at, and the data before both
  (∀ b sep g, (g < -(2 ^ 63) ∨ 2 ^ 63 ≤ g) →
    f (.bytes b) sep (.ok g) = .error (.overflowError "Python int too large to convert to C ssize_t")) ∧
  (∀ b sep e, f (.bytes b) sep (.error e) = .error e) ∧
  (∀ s sep g, f (.str s) sep g = .error (.typeError "a bytes-like object is required, not 'str'")) ∧
  (∀ t sep g, f (.notBuffer t) sep g = .error (.typeError s!"a bytes-like object is required, not '{cut100 t}'")) ∧
  (∀ t e sep g, f (.raises t e) sep g = .error e)

/-- What `a2b_hex(hexstr, ignorechars=g)` does with any arguments; the default of `ignorechars` is `b''`. -/
def HexDecodeLaw (f : Data → Data → Py (List Nat)) : Prop :=
  (∀ s g, f (.bytes s) (.bytes g) = hexBytes g s) ∧
  (∀ s g, (∀ c ∈ s, c < 128) → f (.str s) (.bytes g) = hexBytes g s) ∧
  (∀ s g, (∃ c ∈ s, 128 ≤ c) →
    f (.str s) g = .error (.valueError "string argument should contain only ASCII characters")) ∧
  (∀ t e g, f (.notBuffer t) g =
      .error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{cut100 t}'") ∧
    f (.raises t e) g = .error (.typeError s!"argument should be bytes, buffer or ASCII string, not '{cut100 t}'")) ∧
  (∀ s l t e, f (.bytes s) (.str l) = .error (.typeError "a bytes-like object is required, not 'str'") ∧
    f (.bytes s) (.notBuffer t) = .error (.typeError s!"a bytes-like object is required, not '{cut100 t}'") ∧
    f (.bytes s) (.raises t e) = .error e)

/-! ### The encoder -/

theorem hexTwo_eq (b : Nat) (h : b < 256) : [hexDigit (b / 16), hexDigit (b % 16)] = hexTwo b := by
  have key : ∀ v < 16, hexDigit v = lowerHex.getD v 0 := by decide
  rw [hexTwo, key _ (by omega), key _ (by omega)]

/-- Bytes with a separator before those that `cut` picks; the first byte has index `p`. -/
def hexCuts (c : Nat) (cut : Nat → Bool) (p : Nat) (l : List Nat) : List Nat :=
  (l.zipIdx p).flatMap fun (b, i) => (if cut i then [c] else []) ++ hexTwo b

theorem hexCuts_cons (c : Nat) (cut) (p b : Nat) (l) :
    hexCuts c cut p (b :: l) = (if cut p then [c] else []) ++ hexTwo b ++ hexCuts c cut (p + 1) l := by
  simp [hexCuts, List.zipIdx_cons]

theorem hexCuts_append (c : Nat) (cut) (p : Nat) (l m : List Nat) :
    hexCuts c cut p (l ++ m) = hexCuts c cut p l ++ hexCuts c cut (p + l.length) m := by
  simp [hexCuts, List.zipIdx_append]

theorem hexCuts_none (c : Nat) (cut) : ∀ (l : List Nat) (p : Nat), (∀ x ∈ l, x < 256) →
    (∀ i, p ≤ i → i < p + l.length → cut i = false) → hexCuts c cut p l = b2aHex l := by
  intro l
  induction l with
  | nil => intro p _ _; simp [hexCuts, b2aHex]
  | cons b r ih =>
    intro p hb h
    rw [hexCuts_cons, h p (Nat.le_refl _) (by simp), ih (p + 1) (fun x hx => hb x (by simp [hx]))
      (fun i h1 h2 => h i (by omega) (by simp; omega))]
    have := hexTwo_eq b (hb b (by simp))
    simp [b2aHex, ← this]

theorem hexCuts_first (c : Nat) (cut) (p : Nat) (l : List Nat) (hne : l ≠ []) (hb : ∀ x ∈ l, x < 256) (h0 : cut p = true)
    (h : ∀ i, p < i → i < p + l.length → cut i = false) : hexCuts c cut p l = c :: b2aHex l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons b r =>
    rw [hexCuts_cons, h0, hexCuts_none c cut r (p + 1) (fun x hx => hb x (by simp [hx]))
      (fun i h1 h2 => h i (by omega) (by simp; omega))]
    have := hexTwo_eq b (hb b (by simp))
    simp [b2aHex, ← this]

theorem mod_ne_of_lt {q k i : Nat} (h1 : q * k < i) (h2 : i < q * k + k) : i % k ≠ 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, i = q * k + r := ⟨i - q * k, by omega⟩
  rw [Nat.mul_comm q k, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  omega

theorem hexLeft_cuts (c k : Nat) (hk : 0 < k) : ∀ (chunks : Nat) (l : List Nat) (q : Nat), l ≠ [] →
    (l.length - 1) / k = chunks → (∀ x ∈ l, x < 256) →
    hexCuts c (fun i => decide (i % k = 0)) (q * k) l = c :: hexLeft c k chunks l := by
  intro chunks
  induction chunks with
  | zero =>
    intro l q hne hl hb
    have hlt : l.length - 1 < k := by
      rcases Nat.div_eq_zero_iff.1 hl with h | h
      · omega
      · exact h
    refine hexCuts_first _ _ _ _ hne hb (by simp) fun i h1 h2 => ?_
    simpa using mod_ne_of_lt h1 (by omega)
  | succ n ih =>
    intro l q hne hl hb
    have hlen : k < l.length := by
      have := Nat.div_mul_le_self (l.length - 1) k
      rw [hl, Nat.add_mul] at this
      have h0 : 0 < l.length := List.length_pos_iff.2 hne
      omega
    have e : l = l.take k ++ l.drop k := (List.take_append_drop k l).symm
    have ht : (l.take k).length = k := by simp; omega
    conv => lhs; rw [e]
    rw [hexCuts_append, ht, hexCuts_first c _ _ (l.take k) (by intro h; rw [h] at ht; simp at ht; omega)
      (fun x hx => hb x (List.mem_of_mem_take hx)) (by simp) (fun i h1 h2 => by
        rw [ht] at h2
        simpa using mod_ne_of_lt h1 h2)]
    have hq : q * k + k = (q + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
    rw [hq, ih (l.drop k) (q + 1) (by intro h; have := congrArg List.length h; simp at this; omega) (by
        rw [List.length_drop]
        have : l.length - 1 = (l.length - k - 1) + k := by omega
        rw [this, Nat.add_div_right _ hk] at hl
        omega) (fun x hx => hb x (List.mem_of_mem_drop hx))]
    simp [hexLeft]

theorem hexRight_cuts (c k : Nat) (hk : 0 < k) : ∀ (chunks : Nat) (l : List Nat), l ≠ [] →
    (l.length - 1) / k = chunks → (∀ x ∈ l, x < 256) →
    hexCuts c (fun i => decide (0 < i ∧ (l.length - i) % k = 0)) 0 l = hexRight c k chunks l := by
  intro chunks
  induction chunks with
  | zero =>
    intro l hne hl hb
    have hlt : l.length - 1 < k := by
      rcases Nat.div_eq_zero_iff.1 hl with h | h
      · omega
      · exact h
    rw [hexRight, hexCuts_none _ _ _ _ hb]
    intro i _ h2
    by_cases h0 : 0 < i
    · have : (l.length - i) % k ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp [this]
    · simp [h0]
  | succ n ih =>
    intro l hne hl hb
    have hlen : k < l.length := by
      have := Nat.div_mul_le_self (l.length - 1) k
      rw [hl, Nat.add_mul] at this
      have h0 : 0 < l.length := List.length_pos_iff.2 hne
      omega
    have e : l = l.take (l.length - k) ++ l.drop (l.length - k) := (List.take_append_drop _ l).symm
    have ht : (l.take (l.length - k)).length = l.length - k := by simp
    have hd : (l.drop (l.length - k)).length = k := by simp; omega
    have h1 := ih (l.take (l.length - k)) (by intro h; rw [h] at ht; simp at ht; omega) (by
        rw [ht]
        have : l.length - 1 = (l.length - k - 1) + k := by omega
        rw [this, Nat.add_div_right _ hk] at hl
        omega) (fun x hx => hb x (List.mem_of_mem_take hx))
    have h2 : hexCuts c (fun i => decide (0 < i ∧ (l.length - i) % k = 0)) 0 (l.take (l.length - k)) =
        hexCuts c (fun i => decide (0 < i ∧ ((l.take (l.length - k)).length - i) % k = 0)) 0 (l.take (l.length - k)) := by
      unfold hexCuts
      rw [List.flatMap_def, List.flatMap_def]
      congr 1
      apply List.map_congr_left
      rintro ⟨b, i⟩ hi
      have hi := List.mem_zipIdx hi
      rw [ht] at hi ⊢
      have : l.length - i = (l.length - k - i) + k := by omega
      simp only [this, Nat.add_mod_right]
    have h5 : ∀ F, hexCuts c F 0 l = hexCuts c F 0 (l.take (l.length - k) ++ l.drop (l.length - k)) := fun F => by rw [← e]
    rw [h5, hexCuts_append, h2, h1, ht, Nat.zero_add, hexCuts_first _ _ _ (l.drop (l.length - k))
      (by intro h; rw [h] at hd; simp at hd; omega) (fun x hx => hb x (List.mem_of_mem_drop hx)) (by
        have : l.length - (l.length - k) = k := by omega
        simp [this]; omega) (fun i h1 h2 => by
        rw [hd] at h2
        have : (l.length - i) % k ≠ 0 := by rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp [this])]
    simp [hexRight]

theorem hexText_some (c : Nat) (g : Int) (b : List Nat) (hb : ∀ x ∈ b, x < 256) :
    (if g = 0 ∨ g.natAbs ≥ b.length then b2aHex b
      else if g < 0 then hexLeft c g.natAbs ((b.length - 1) / g.natAbs) b
      else hexRight c g.natAbs ((b.length - 1) / g.natAbs) b) = hexText (some c) g b := by
  have hT : hexText (some c) g b = hexCuts c (hexCut g b.length) 0 b := rfl
  rw [hT]
  by_cases h0 : g = 0 ∨ g.natAbs ≥ b.length
  · rw [if_pos h0, hexCuts_none _ _ _ _ hb]
    intro i _ hi
    unfold hexCut
    by_cases hi0 : 0 < i
    · by_cases hg : g = 0
      · simp [hg]
      · have hk : g.natAbs ≥ b.length := by rcases h0 with h | h; exact absurd h hg; exact h
        have : (if g < 0 then i else b.length - i) % g.natAbs ≠ 0 := by
          split
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp [this]
    · simp [hi0]
  · rw [if_neg h0]
    have hk : 0 < g.natAbs := by omega
    have hne : b ≠ [] := by intro h; subst h; simp at h0
    by_cases hg : g < 0
    · rw [if_pos hg]
      cases b with
      | nil => exact absurd rfl hne
      | cons x r =>
        have h := hexLeft_cuts c g.natAbs hk _ (x :: r) 0 hne rfl hb
        rw [hexCuts_cons, Nat.zero_mul] at h
        have h3 : hexCuts c (fun i => decide (i % g.natAbs = 0)) (0 + 1) r = hexCuts c (hexCut g (x :: r).length) (0 + 1) r := by
          unfold hexCuts
          rw [List.flatMap_def, List.flatMap_def]
          congr 1
          apply List.map_congr_left
          rintro ⟨b, i⟩ hi
          have hi := List.mem_zipIdx hi
          have h1 : 0 < i := by omega
          have h2 : g ≠ 0 := by omega
          simp [hexCut, h1, h2, hg]
        rw [hexCuts_cons, ← h3]
        have h4 : hexCut g (x :: r).length 0 = false := by simp [hexCut]
        rw [h4]
        simpa using h.symm
    · rw [if_neg hg, ← hexRight_cuts c g.natAbs hk _ b hne rfl hb]
      have h2 : g ≠ 0 := by omega
      congr 1
      funext i
      simp [hexCut, h2, hg]

theorem hexText_none (g : Int) (b : List Nat) (hb : ∀ x ∈ b, x < 256) : b2aHex b = hexText none g b := by
  have : ∀ (l : List Nat) (p : Nat), (∀ x ∈ l, x < 256) → b2aHex l = (l.zipIdx p).flatMap fun (b, _) => [] ++ hexTwo b := by
    intro l
    induction l with
    | nil => intro p _; simp [b2aHex]
    | cons x r ih =>
      intro p hx
      rw [b2aHex, ih (p + 1) fun y hy => hx y (by simp [hy]), List.zipIdx_cons, List.flatMap_cons]
      show _ = [] ++ hexTwo x ++ _
      rw [← hexTwo_eq x (hx x (by simp))]
      rfl
  exact this b 0 hb

theorem hexEncode_proven : HexEncodeLaw b2aHexA := by
  have run : ∀ b sep g, -(2 ^ 63) ≤ g → g < 2 ^ 63 → b2aHexA (.bytes b) sep (.ok g) = strhexBytes b sep g := by
    intro b sep g h1 h2
    have : ¬ (g < -(2 ^ 63) ∨ g > 2 ^ 63 - 1) := by omega
    simp only [b2aHexA, bufData, bind, Except.bind, if_neg this]
    try rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun b sep e => rfl, fun s sep g => rfl, fun t sep g => rfl, fun t e sep g => rfl⟩
  · intro b sep c g hb h1 h2 hs
    rw [run _ _ _ h1 h2, ← hexText_some c g b hb]
    have hsep : strhexSep sep = .ok (some c) := by
      rcases hs with rfl | ⟨rfl, hc⟩
      · rfl
      · simp [strhexSep, hc]
    simp only [strhexBytes, hsep, bind, Except.bind, pure, Except.pure]
    repeat (first | rfl | split)
  · intro b g hb h1 h2
    rw [run _ _ _ h1 h2, ← hexText_none g b hb]
    rfl
  · intro b sep g h1 h2 hs
    rw [run _ _ _ h1 h2]
    have hsep : strhexSep sep = .error (.valueError "sep must be length 1.") := by
      rcases hs with ⟨l, hl, rfl | rfl⟩ | ⟨n, hn, rfl⟩
      · match l, hl with
        | [], _ => rfl
        | _ :: _ :: _, _ => rfl
      · match l, hl with
        | [], _ => rfl
        | _ :: _ :: _, _ => rfl
      · match n, hn with
        | 0, _ => rfl
        | n + 2, _ => rfl
    simp [strhexBytes, hsep, bind, Except.bind]
  · intro b c g h1 h2 hc
    rw [run _ _ _ h1 h2]
    have : ¬ c < 256 := by omega
    simp [strhexBytes, strhexSep, this, bind, Except.bind]
  · intro b g h1 h2; rw [run _ _ _ h1 h2]; rfl
  · intro b e g h1 h2; rw [run _ _ _ h1 h2]; rfl
  · intro b isStr v n g hb h1 h2
    rw [run _ _ _ h1 h2, ← hexText_some _ g b hb]
    by_cases hn : n = 1
    · subst hn
      have hd : v.getD 0 0 = v.headD 0 := by cases v <;> rfl
      by_cases hv : isStr = true ∧ ∃ x ∈ v, 256 ≤ x
      · have hs : strhexSep (.sub isStr v 1) = .error (.valueError "sep must be ASCII.") := by
          obtain ⟨rfl, x, hx, h⟩ := hv
          have : v.any (256 ≤ ·) = true := List.any_eq_true.2 ⟨x, hx, by simpa using h⟩
          simp [strhexSep, this]
        rw [if_neg (by simp), if_pos hv]
        simp [strhexBytes, hs, bind, Except.bind]
      · have hs : strhexSep (.sub isStr v 1) = .ok (some (v.headD 0)) := by
          have : (isStr && v.any (256 ≤ ·)) = false := by
            rw [Bool.eq_false_iff]; intro h
            simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
            exact hv h
          simp only [strhexSep, this, hd]; rfl
        rw [if_neg (by simp), if_neg hv]
        simp only [strhexBytes, hs, bind, Except.bind, pure, Except.pure]
        repeat (first | rfl | split)
    · have hs : strhexSep (.sub isStr v n) = .error (.valueError "sep must be length 1.") := by
        match n, hn with
        | 0, _ => rfl
        | n + 2, _ => rfl
      rw [if_pos hn]
      simp [strhexBytes, hs, bind, Except.bind]
  · intro b sep g h
    have : g < -(2 ^ 63) ∨ g > 2 ^ 63 - 1 := by omega
    simp only [b2aHexA, bufData, bind, Except.bind, if_pos this]
    rfl

/-! ### The decoder -/

theorem hexValue_eq (c : Nat) : hexValue c = if digitValue c ≥ 16 then none else some (digitValue c) := by
  by_cases h : c < 128
  · have : ∀ c < 128, hexValue c = if digitValue c ≥ 16 then none else some (digitValue c) := by decide
    exact this c h
  · have h1 : digitValue c = 37 := by unfold digitValue; repeat (first | rw [if_neg (by omega)])
    rw [h1, if_pos (by omega)]
    have hl : ∀ x ∈ lowerHex, x < 128 := by decide
    have hu : ∀ x ∈ upperHex, x < 128 := by decide
    have h2 : lowerHex.idxOf? c = none := List.idxOf?_eq_none_iff.2 fun hc => h (hl c hc)
    have h3 : upperHex.idxOf? c = none := List.idxOf?_eq_none_iff.2 fun hc => h (hu c hc)
    simp [hexValue, h2, h3]

theorem hexIg_law (ig : Option (List Nat)) (g : List Nat) (hig : ∀ c, ign ig c = g.contains c) :
    ∀ (s : List Nat) (pair : Option Nat) (out : List Nat),
    a2bHexIg ig s pair out =
      if s.any (fun c => (hexValue c).isNone && !g.contains c) then .error (err "Non-hexadecimal digit found")
      else if (pair.toList ++ s.filterMap hexValue).length % 2 = 1 then .error (err "Odd number of hexadecimal digits")
      else .ok (out ++ hexJoin (pair.toList ++ s.filterMap hexValue)) := by
  intro s
  induction s with
  | nil => intro pair out; cases pair <;> simp [a2bHexIg, hexJoin]
  | cons c r ih =>
    intro pair out
    have hv := hexValue_eq c
    by_cases h : digitValue c ≥ 16
    · rw [if_pos h] at hv
      have e : a2bHexIg ig (c :: r) pair out =
          if !ign ig c then .error (err "Non-hexadecimal digit found") else a2bHexIg ig r pair out := by
        cases pair <;> simp [a2bHexIg, h]
      rw [e, hig, ih]
      cases hg : g.contains c <;>
        simp only [List.any_cons, hv, hg, List.filterMap_cons, Option.isNone, Bool.not_true, Bool.not_false, Bool.true_and,
          Bool.false_eq_true, Bool.true_or, Bool.false_or, if_true, if_false]
    · rw [if_neg h] at hv
      cases pair with
      | none =>
        have e : a2bHexIg ig (c :: r) none out = a2bHexIg ig r (some (digitValue c)) out := by simp [a2bHexIg, h]
        rw [e, ih]
        simp only [List.any_cons, hv, List.filterMap_cons, Option.toList, List.nil_append, List.cons_append, Option.isNone,
          Bool.false_and, Bool.false_or]
        rfl
      | some l =>
        have e : a2bHexIg ig (c :: r) (some l) out = a2bHexIg ig r none (out ++ [l * 16 + digitValue c]) := by
          simp [a2bHexIg, h]
        rw [e, ih]
        simp only [List.any_cons, hv, List.filterMap_cons, Option.toList, List.nil_append, List.cons_append, List.length_cons,
          hexJoin, List.append_assoc, Option.isNone, Bool.false_and, Bool.false_or]
        have : ((r.filterMap hexValue).length + 1 + 1) % 2 = (r.filterMap hexValue).length % 2 := by omega
        rw [this]

theorem hexDecode_proven : HexDecodeLaw a2bHexI := by
  have run : ∀ s g, a2bHexIg (if g.isEmpty then none else some g) s none [] = hexBytes g s := by
    intro s g
    rw [hexIg_law _ g (fun c => by cases g <;> simp [ign])]
    simp only [hexBytes, Option.toList, List.nil_append]
    rfl
  refine ⟨fun s g => run s g, fun s g h => ?_, fun s g ⟨c, hc, h⟩ => ?_, fun t e g => ⟨rfl, rfl⟩, fun s l t e => ⟨rfl, rfl, rfl⟩⟩
  · have : s.all (· < 128) = true := by simpa using h
    simp only [a2bHexI, asciiBuffer, this, if_true, bufData, bind, Except.bind]
    exact run s g
  · have : s.all (· < 128) = false := by
      rw [List.all_eq_false]; exact ⟨c, hc, by simpa using h⟩
    simp [a2bHexI, asciiBuffer, this, bind, Except.bind]

end PyLean.TextLibs.Binascii
