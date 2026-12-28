import PyLean.Binary64.HexValue

/-!
`float.fromhex` (Objects/floatobject.c:1225-1463) as a whole: which strings it takes, and the value.
`FromhexParses` gives the outcome for every string: the numbers `[ws][sign][0x]hex[.hex][p[sign]dec]`
with anything behind them, the words `inf`, `infinity` and `nan`, and `ValueError` for all others.
-/

namespace PyLean.Binary64

namespace HexF

open PyLean F64

/-- The parts of a string that starts with a hexadecimal number. -/
structure HexParts where
  /-- White space in front. -/
  pre : List Nat
  sgn : List Nat
  /-- `0x`, `0X` or nothing. -/
  px : List Nat
  /-- The digits before the point. -/
  ip : List Nat
  /-- The digits after the point, `none` without a point. -/
  frac : Option (List Nat)
  /-- The letter, the sign and the digits of the exponent. -/
  exp : Option (Nat × List Nat × List Nat)
  /-- What follows the number. -/
  rest : List Nat

/-- The point and the digits behind it. -/
def ptStr : Option (List Nat) → List Nat
  | none => []
  | some f => 46 :: f

namespace HexParts

def fracStr (P : HexParts) : List Nat := ptStr P.frac
def expStr (P : HexParts) : List Nat := match P.exp with | none => [] | some (p, sg, ds) => p :: (sg ++ ds)
/-- The string from the first digit on. -/
def coef (P : HexParts) : List Nat := P.ip ++ (P.fracStr ++ (P.expStr ++ P.rest))
def str (P : HexParts) : List Nat := P.pre ++ (P.sgn ++ (P.px ++ P.coef))
/-- All hex digits, most significant first. -/
def digits (P : HexParts) : List Nat := P.ip ++ P.frac.getD []

end HexParts

/-- `+`, `-` or nothing. -/
def IsSgn (l : List Nat) : Prop := l = [] ∨ l = [43] ∨ l = [45]

/-- `0x` or `0X`. -/
def IsPx (l : List Nat) : Prop := l = [48, 120] ∨ l = [48, 88]

/-- The integer that hex digits write. -/
def hexInt (l : List Nat) : Nat := l.foldl (fun a c => 16 * a + (hex_from_char c).getD 0) 0

/-- The integer that decimal digits write. -/
def decInt (l : List Nat) : Nat := l.foldl (fun a c => 10 * a + (c - 48)) 0

namespace HexParts

/-- The parts are of the right kind, there is at least one digit, and the number does not go on in `rest`:
a `0x` counts as prefix, digits, the point and an exponent are taken as far as they go. -/
structure Ok (P : HexParts) : Prop where
  pre : ∀ c ∈ P.pre, isSpace c = true
  sgn : IsSgn P.sgn
  px : IsPx P.px ∨ P.px = [] ∧ ∀ a b, P.coef = a ++ b → ¬ IsPx a
  ip : ∀ c ∈ P.ip, isHex c = true
  frac : ∀ f, P.frac = some f → ∀ c ∈ f, isHex c = true
  some_digit : P.digits ≠ []
  exp : ∀ p sg ds, P.exp = some (p, sg, ds) → (p = 112 ∨ p = 80) ∧ IsSgn sg ∧ ds ≠ [] ∧ ∀ c ∈ ds, isDigit c = true
  stop_exp : P.exp ≠ none → isDigit (at_ P.rest 0) = false
  stop_coef : P.exp = none → isHex (at_ P.rest 0) = false ∧ at_ P.rest 0 ≠ 112 ∧ at_ P.rest 0 ≠ 80 ∧
    (P.frac = none → at_ P.rest 0 ≠ 46)

/-- The exponent as an integer. -/
def expInt (P : HexParts) : Int :=
  match P.exp with
  | none => 0
  | some (_, sg, ds) => if sg = [45] then -(decInt ds : Int) else (decInt ds : Int)

/-- The exact number, without its sign: digits times `2 ^ exponent`, four bits less for each digit after the point. -/
def value (P : HexParts) : Rat := (hexInt P.digits : Rat) * pw (P.expInt - 4 * ((P.frac.getD []).length : Int))

end HexParts

/-- `inf`, `infinity` or `nan` in any case, at the front of `t`: the word, what follows, the value without its sign. -/
def IsWord (w rest : List Nat) (nan : Bool) : Prop :=
  (w.map toLower = [105, 110, 102] ∧ (∀ a b, rest = a ++ b → a.map toLower ≠ [105, 110, 105, 116, 121]) ∧ nan = false) ∨
  (w.map toLower = [105, 110, 102, 105, 110, 105, 116, 121] ∧ nan = false) ∨ (w.map toLower = [110, 97, 110] ∧ nan = true)

/-- White space up to the end, or the `ValueError`. -/
def ending (rest : List Nat) (x : F64) : Py F64 := if rest.all isSpace then .ok x else hexParseError

/-- What a function on UTF-8 bytes has to do to be `float.fromhex`: numbers, words, everything else. -/
def FromhexOf (f : List Nat → Py F64) : Prop :=
  (∀ P : HexParts, P.Ok → f P.str =
    if 1152921504606846707 < P.digits.length then .error (.valueError "hexadecimal string too long to convert")
    else if overflowLimit ≤ P.value then .error (.overflowError "hexadecimal value too large to represent as a float")
    else ending P.rest (if P.sgn = [45] then (ofRat P.value).neg else ofRat P.value)) ∧
  (∀ pre sgn w rest nan, (∀ c ∈ pre, isSpace c = true) → IsSgn sgn → IsWord w rest nan →
    f (pre ++ (sgn ++ (w ++ rest))) =
      ending rest (if nan then (if sgn = [45] then F64.qnan.neg else F64.qnan) else F64.inf (sgn = [45]))) ∧
  (∀ s, s.length ≤ 1152921504606846707 → (∀ P : HexParts, P.Ok → P.str ≠ s) →
    (∀ pre sgn w rest nan, (∀ c ∈ pre, isSpace c = true) → IsSgn sgn → IsWord w rest nan → pre ++ (sgn ++ (w ++ rest)) ≠ s) →
    f s = .error (.valueError "invalid hexadecimal floating-point string"))

/-- `float.fromhex` on the UTF-8 bytes of a str. -/
def FromhexParses : Prop := FromhexOf float_fromhex

/-! ## Scanning -/

theorem at_drop (s : List Nat) (i k : Nat) : at_ s (i + k) = at_ (s.drop i) k := by
  simp [at_, List.getD_eq_getElem?_getD]

theorem scan_run (s : List Nat) (p : Nat → Bool) : ∀ (B C : List Nat) (i fuel : Nat), s.drop i = B ++ C →
    (∀ c ∈ B, p c = true) → p (at_ C 0) = false → B.length < fuel → scan s p fuel i = i + B.length
  | [], C, i, fuel + 1, h, _, h2, _ => by
    have : at_ s i = at_ C 0 := by have := at_drop s i 0; simpa [h] using this
    simp [scan, this, h2]
  | b :: B, C, i, fuel + 1, h, h1, h2, h3 => by
    have ha : at_ s i = b := by have := at_drop s i 0; rw [h] at this; simpa [at_] using this
    have hd : s.drop (i + 1) = B ++ C := by
      rw [← List.drop_drop, h]; rfl
    have := scan_run s p B C (i + 1) fuel hd (fun c hc => h1 c (List.mem_cons_of_mem _ hc)) h2 (by simpa using h3)
    simp only [scan, ha, h1 b (List.mem_cons_self ..), if_true, this, List.length_cons]; omega
  | _, _, _, 0, _, _, _, h3 => absurd h3 (by omega)

theorem scanFrom_run {s : List Nat} {p : Nat → Bool} {B C : List Nat} {i : Nat} (h : s.drop i = B ++ C)
    (h1 : ∀ c ∈ B, p c = true) (h2 : p (at_ C 0) = false) : scanFrom s p i = i + B.length := by
  apply scan_run s p B C i _ h h1 h2
  have := congrArg List.length h
  simp at this; omega

theorem drop_run {s B C : List Nat} {i : Nat} (h : s.drop i = B ++ C) : s.drop (i + B.length) = C := by
  rw [← List.drop_drop, h]; simp

theorem headD_dropWhile (p : Nat → Bool) (h0 : p 0 = false) (l : List Nat) : p (at_ (l.dropWhile p) 0) = false := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    by_cases h : p a
    · simpa [List.dropWhile_cons, h] using ih
    · simpa [List.dropWhile_cons, h, at_] using h

theorem mem_takeWhile {p : Nat → Bool} {l : List Nat} : ∀ c ∈ l.takeWhile p, p c = true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : p a
    · simp only [List.takeWhile_cons, h, if_true, List.mem_cons]; rintro c (rfl | hc); exact h; exact ih c hc
    · simp [List.takeWhile_cons, h]

theorem dropWhile_nil (p : Nat → Bool) (l : List Nat) : l.dropWhile p = [] ↔ l.all p = true := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : p a <;> simp [List.dropWhile_cons, h, ih]

/-! ## The end -/

theorem finish_eq {s rest : List Nat} {i : Nat} (x : F64) (neg : Bool) (hi : i ≤ s.length) (h : s.drop i = rest) :
    hexFinish s i x neg = ending rest (if neg then x.neg else x) := by
  have hs : s.drop i = rest.takeWhile isSpace ++ rest.dropWhile isSpace := by rw [List.takeWhile_append_dropWhile, h]
  have h1 := scanFrom_run hs mem_takeWhile (headD_dropWhile isSpace (by decide) rest)
  have hl := congrArg List.length h
  simp only [List.length_drop] at hl
  have hl2 := congrArg List.length (List.takeWhile_append_dropWhile (p := isSpace) (l := rest))
  simp only [List.length_append] at hl2
  unfold hexFinish ending
  simp only [h1]
  by_cases ha : rest.all isSpace
  · have : rest.dropWhile isSpace = [] := by
      rw [dropWhile_nil]; exact ha
    rw [this] at hl2
    simp only [List.length_nil] at hl2
    have e : i + (rest.takeWhile isSpace).length = s.length := by omega
    simp [e, ha]
  · have : rest.dropWhile isSpace ≠ [] := by
      intro h0; rw [dropWhile_nil] at h0; exact ha h0
    have := List.length_pos_iff.2 this
    have e : i + (rest.takeWhile isSpace).length ≠ s.length := by omega
    simp [e, ha]

/-! ## The digits and the exponent -/

theorem hexInt_append (l : List Nat) (c : Nat) : hexInt (l ++ [c]) = 16 * hexInt l + (hex_from_char c).getD 0 := by
  simp [hexInt]

theorem hexNat_congr {f g : Nat → Nat} : ∀ n, (∀ j, j < n → f j = g j) → hexNat f n = hexNat g n
  | 0, _ => rfl
  | n + 1, h => by simp only [hexNat]; rw [h n (by omega), hexNat_congr n (fun j hj => h j (by omega))]

theorem hexInt_eq (l : List Nat) : hexNat (fun j => (hex_from_char (at_ l (l.length - 1 - j))).getD 0) l.length = hexInt l := by
  obtain ⟨r, rfl⟩ : ∃ r : List Nat, l = r.reverse := ⟨l.reverse, by simp⟩
  induction r with
  | nil => rfl
  | cons c r ih =>
    rw [List.reverse_cons, hexInt_append, ← ih]
    generalize r.reverse = l
    rw [List.length_append, List.length_singleton, Nat.add_comm l.length 1, hexNat_split _ 1 l.length]
    have e1 : ∀ j, j < l.length → (hex_from_char (at_ (l ++ [c]) (1 + l.length - 1 - (j + 1)))).getD 0 =
        (hex_from_char (at_ l (l.length - 1 - j))).getD 0 := by
      intro j hj
      rw [show 1 + l.length - 1 - (j + 1) = l.length - 1 - j by omega]
      simp only [at_, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    rw [hexNat_congr _ e1]
    have e2 : at_ (l ++ [c]) (1 + l.length - 1 - 0) = c := by
      rw [show 1 + l.length - 1 - 0 = l.length by omega]; simp [at_]
    simp only [hexNat, e2]
    omega

theorem decInt_eq (s : List Nat) : ∀ (ds C : List Nat) (i : Nat), s.drop i = ds ++ C →
    (List.range ds.length).foldl (fun acc k => 10 * acc + (at_ s (i + k) - 48)) 0 = decInt ds := by
  intro ds
  obtain ⟨r, rfl⟩ : ∃ r : List Nat, ds = r.reverse := ⟨ds.reverse, by simp⟩
  induction r with
  | nil => intros; rfl
  | cons c r ih =>
    intro C i h
    rw [List.reverse_cons, List.append_assoc] at h
    have h1 := ih ([c] ++ C) i h
    rw [List.reverse_cons]
    generalize r.reverse = l at *
    rw [List.length_append, List.length_singleton, List.range_succ, List.foldl_append, h1]
    have : at_ s (i + l.length) = c := by
      rw [at_drop, h]; simp [at_]
    simp [decInt, this]

/-- The exponent and the place behind it. -/
def expAt (s : List Nat) (s4 : Nat) : Py (Nat × Int) :=
  if at_ s s4 == 112 || at_ s s4 == 80 then
    let exp_start := s4 + 1
    let c1 := at_ s exp_start
    let t := if c1 == 45 || c1 == 43 then exp_start + 1 else exp_start
    if !isDigit (at_ s t) then hexParseError
    else
      let t' := scanFrom s isDigit (t + 1)
      .ok (t', strtolClip s exp_start t')
  else .ok (s4, 0)

/-- `strtol` stops at the ends of `long`. -/
def clip (e : Int) : Int := max longMin (min e longMax)

theorem expAt_none {s y : List Nat} {i : Nat} (h : s.drop i = y) (h1 : at_ y 0 ≠ 112) (h2 : at_ y 0 ≠ 80) :
    expAt s i = .ok (i, 0) := by
  have : at_ s i = at_ y 0 := by rw [← h]; exact at_drop s i 0
  unfold expAt
  simp only [this]
  simp [h1, h2]

theorem expAt_bad {s y : List Nat} {i p : Nat} (h : s.drop i = p :: y) (hp : p = 112 ∨ p = 80)
    (hb : ∀ sg ds C, y = sg ++ (ds ++ C) → IsSgn sg → ds ≠ [] → ¬ ∀ c ∈ ds, isDigit c = true) : expAt s i = hexParseError := by
  have h0 : at_ s i = p := by have := at_drop s i 0; rw [h] at this; simpa [at_] using this
  have hd : s.drop (i + 1) = y := by rw [← List.drop_drop, h]; rfl
  have h1 : at_ s (i + 1) = at_ y 0 := by rw [← hd]; exact at_drop s (i + 1) 0
  have h2 : at_ s (i + 1 + 1) = at_ y 1 := by rw [← hd]; exact at_drop s (i + 1) 1
  unfold expAt
  simp only [h0]
  rw [if_pos (by rcases hp with h | h <;> simp [h])]
  simp only [h1]
  have goal : isDigit (at_ s (if at_ y 0 == 45 || at_ y 0 == 43 then i + 1 + 1 else i + 1)) = false := by
    by_cases c : (at_ y 0 == 45 || at_ y 0 == 43) = true
    · rw [if_pos c, h2]
      cases y with
      | nil => simp [at_] at c
      | cons a y =>
        cases y with
        | nil => rfl
        | cons b y =>
          cases hb' : isDigit b with
          | false => simpa [at_] using hb'
          | true => exact absurd (by simpa using hb') (hb [a] [b] y rfl (by simp [at_] at c; rcases c with rfl | rfl <;> simp [IsSgn]) (by simp))
    · rw [if_neg c, h1]
      cases y with
      | nil => rfl
      | cons b y =>
        cases hb' : isDigit b with
        | false => simpa [at_] using hb'
        | true => exact absurd (by simpa using hb') (hb [] [b] y rfl (Or.inl rfl) (by simp))
  rw [goal]; rfl

theorem expAt_some {s sg ds C : List Nat} {i p : Nat} (h : s.drop i = p :: (sg ++ (ds ++ C))) (hp : p = 112 ∨ p = 80) (hs : IsSgn sg)
    (hd0 : ds ≠ []) (hd : ∀ c ∈ ds, isDigit c = true) (hC : isDigit (at_ C 0) = false) :
    expAt s i = .ok (i + 1 + sg.length + ds.length, clip (if sg = [45] then -(decInt ds : Int) else (decInt ds : Int))) := by
  have h0 : at_ s i = p := by have := at_drop s i 0; rw [h] at this; simpa [at_] using this
  have k1 : s.drop (i + 1) = sg ++ (ds ++ C) := by rw [← List.drop_drop, h]; rfl
  have k2 : s.drop (i + 1 + sg.length) = ds ++ C := drop_run k1
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hd0
  have hdd := hd d (List.mem_cons_self ..)
  have k3 : at_ s (i + 1 + sg.length) = d := by have := at_drop s (i + 1 + sg.length) 0; rw [k2] at this; simpa [at_] using this
  have k4 : s.drop (i + 1 + sg.length + 1) = ds ++ C := by rw [← List.drop_drop, k2]; rfl
  have k5 := scanFrom_run (p := isDigit) k4 (fun c hc => hd c (List.mem_cons_of_mem _ hc)) hC
  have k6 := decInt_eq s (d :: ds) C (i + 1 + sg.length) k2
  have hd45 : d ≠ 45 ∧ d ≠ 43 := by constructor <;> rintro rfl <;> simp [isDigit] at hdd
  have k7 : i + 1 + sg.length + 1 + ds.length = i + 1 + sg.length + (d :: ds).length := by simp; omega
  rw [k7] at k5
  have k8 : i + 1 + sg.length + (d :: ds).length - (i + 1 + sg.length) = (d :: ds).length := by omega
  have hN : (0 : Int) ≤ (decInt (d :: ds) : Int) := by omega
  have b1 : longMin = -9223372036854775808 := by decide
  have b2 : longMax = 9223372036854775807 := by decide
  unfold expAt strtolClip clip
  simp only [h0]
  rw [if_pos (by rcases hp with h | h <;> simp [h])]
  rcases hs with rfl | rfl | rfl
  · simp only [List.length_nil, Nat.add_zero] at *
    simp only [k3]
    simp only [beq_iff_eq, hd45.1, hd45.2, Bool.or_false, Bool.false_eq_true, if_false, k3, hdd, Bool.not_true, k5, k8, k6,
      show ((d == 45) = false) by simpa using hd45.1, show ((d == 43) = false) by simpa using hd45.2]
    simp only [show (([] : List Nat) = [45]) = False by simp, if_false]
    congr 2; omega
  · have k9 : at_ s (i + 1) = 43 := by have := at_drop s (i + 1) 0; rw [k1] at this; simpa [at_] using this
    simp only [List.length_singleton] at *
    simp only [k9, k3, hdd, k5]
    simp only [show ((43 : Nat) == 43) = true by decide, Bool.false_or, Bool.true_or, show ((43 : Nat) == 45) = false by decide, if_true, k3, hdd, k5, k8, k6,
      Bool.not_true, Bool.false_eq_true, if_false, show (([43] : List Nat) = [45]) = False by simp]
    congr 2; omega
  · have k9 : at_ s (i + 1) = 45 := by have := at_drop s (i + 1) 0; rw [k1] at this; simpa [at_] using this
    simp only [List.length_singleton] at *
    simp only [k9, k3, hdd, k5]
    simp only [show ((45 : Nat) == 43) = false by decide, Bool.false_or, Bool.true_or, show ((45 : Nat) == 45) = true by decide, if_true, k3, hdd, k5, k8, k6,
      Bool.not_true, Bool.false_eq_true, if_false]
    congr 2; omega

/-! ## From the first digit on -/

/-- floatobject.c:1317-1435 and the end, from the place behind `0x` on. -/
def hexTail (s : List Nat) (s2 : Nat) (negate : Bool) : Py F64 :=
  let s3 := scanFrom s isHex s2
  let r : Nat × Nat := if at_ s s3 == 46 then (scanFrom s isHex (s3 + 1), scanFrom s isHex (s3 + 1) - 1) else (s3, s3)
  if r.2 - s2 == 0 then hexParseError
  else if (2 ^ 62 - 1074) / 4 < r.2 - s2 then .error (.valueError "hexadecimal string too long to convert")
  else match expAt s r.1 with
    | .error e => .error e
    | .ok (s5, exp) =>
      match hexValue (hexDigit s r.2 (r.2 - s3)) (r.2 - s2) (r.2 - s3) exp with
      | .error e => .error e
      | .ok v => hexFinish s s5 v negate

theorem hexDigit_lt (s : List Nat) (a f j : Nat) : hexDigit s a f j < 16 := by
  unfold hexDigit hex_from_char
  split <;> simp <;> (repeat' split) <;> simp at * <;> omega

/-- The clipped exponent gives what the exact one gives. -/
theorem hexValue_clip (dig : Nat → Nat) (n f : Nat) (e : Int) : hexValue dig n f (clip e) = hexValue dig n f e := by
  have b1 : longMin = -9223372036854775808 := by decide
  have b2 : longMax = 9223372036854775807 := by decide
  have k1 : longMinDiv2 = -4611686018427387904 := by decide
  have k2 : longMaxDiv2 = 4611686018427387903 := by decide
  by_cases h : clip e = e
  · rw [h]
  · unfold clip at *
    rw [hexValue_eq, hexValue_eq, k1, k2]
    by_cases h1 : e < 0
    · have a1 : max longMin (min e longMax) < -4611686018427387904 := by omega
      have a2 : e < -4611686018427387904 := by omega
      simp [a1, a2]
    · have a1 : ¬ max longMin (min e longMax) < -4611686018427387904 := by omega
      have a2 : ¬ e < -4611686018427387904 := by omega
      have a3 : 4611686018427387903 < max longMin (min e longMax) := by omega
      have a4 : 4611686018427387903 < e := by omega
      simp only [a1, a2, a3, a4, decide_false, Bool.or_false, if_true]

/-- The digits, whether there is a point or not. -/
theorem hexTail_eq {s ip y : List Nat} {frac : Option (List Nat)} {s2 : Nat} (neg : Bool)
    (h : s.drop s2 = ip ++ (ptStr frac ++ y)) (hip : ∀ c ∈ ip, isHex c = true)
    (hf : ∀ f, frac = some f → ∀ c ∈ f, isHex c = true) (hy : isHex (at_ y 0) = false) (hy2 : frac = none → at_ y 0 ≠ 46) :
    ∃ s4, s.drop s4 = y ∧ s4 ≤ s.length + 0 ∧ hexTail s s2 neg =
      if ip ++ frac.getD [] = [] then hexParseError
      else if 1152921504606846707 < (ip ++ frac.getD []).length then .error (.valueError "hexadecimal string too long to convert")
      else match expAt s s4 with
        | .error e => .error e
        | .ok (s5, exp) =>
          match roundedTo ((hexInt (ip ++ frac.getD []) : Rat) * pw (exp - 4 * ((frac.getD []).length : Int))) with
          | .error e => .error e
          | .ok v => hexFinish s s5 v neg := by
  have k3 : (2 ^ 62 - 1074) / 4 = 1152921504606846707 := by decide
  cases frac with
  | none =>
    simp only [ptStr, List.nil_append] at h
    have h1 := scanFrom_run (p := isHex) h hip hy
    have h2 := drop_run h
    have h3 : at_ s (s2 + ip.length) = at_ y 0 := by rw [← h2]; exact at_drop s _ 0
    have hl := congrArg List.length h
    simp only [List.length_drop, List.length_append] at hl
    by_cases hn : ip = []
    · subst hn
      refine ⟨min s2 s.length, ?_, by omega, ?_⟩
      · by_cases c : s2 ≤ s.length
        · rw [Nat.min_eq_left c]; simpa using h2
        · rw [Nat.min_eq_right (by omega), List.drop_length]
          rw [List.drop_eq_nil_of_le (by omega)] at h; simpa using h
      · unfold hexTail
        have hy3 : (at_ y 0 == 46) = false := by simpa using hy2 rfl
        simp only [h1, h3, hy3, Bool.false_eq_true, if_false]
        simp
    have hlen := List.length_pos_iff.2 hn
    refine ⟨s2 + ip.length, h2, by omega, ?_⟩
    unfold hexTail
    simp only [h1, h3]
    have hy3 : (at_ y 0 == 46) = false := by simpa using hy2 rfl
    simp only [hy3, Bool.false_eq_true, if_false]
    simp only [Option.getD_none, List.append_nil, List.length_nil, Nat.add_sub_cancel_left, Nat.sub_self, k3]
    rw [if_neg (by simp; exact hn), if_neg hn]
    split
    · rfl
    · rename_i hlong
      cases expAt s (s2 + ip.length) with
      | error e => rfl
      | ok r =>
        obtain ⟨s5, exp⟩ := r
        simp only
        rw [hexValue_rounded _ (hexDigit_lt s _ _) _ _ _ (by omega) (by rw [k3]; omega)]
        have hN : hexNat (hexDigit s (s2 + ip.length) 0) ip.length = hexInt ip := by
          rw [← hexInt_eq]
          apply hexNat_congr
          intro j hj
          unfold hexDigit
          rw [if_neg (by omega), show s2 + ip.length - 1 - j = s2 + (ip.length - 1 - j) by omega, at_drop, h]
          simp only [at_, List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by omega)]
        rw [hN]
  | some f =>
    simp only [ptStr, List.cons_append] at h
    have h1 := scanFrom_run (p := isHex) h hip (show isHex 46 = false by decide)
    have h2 := drop_run h
    have h3 : at_ s (s2 + ip.length) = 46 := by have := at_drop s (s2 + ip.length) 0; rw [h2] at this; simpa [at_] using this
    have h4 : s.drop (s2 + ip.length + 1) = f ++ y := by rw [← List.drop_drop, h2]; rfl
    have h5 := scanFrom_run (p := isHex) h4 (hf f rfl) hy
    have h6 := drop_run h4
    have hl := congrArg List.length h
    simp only [List.length_drop, List.length_append, List.length_cons] at hl
    refine ⟨s2 + ip.length + 1 + f.length, h6, by omega, ?_⟩
    unfold hexTail
    simp only [h1, h3, beq_self_eq_true, if_true, h5, Option.getD_some, k3]
    have e1 : s2 + ip.length + 1 + f.length - 1 - s2 = (ip ++ f).length := by simp; omega
    have e2 : s2 + ip.length + 1 + f.length - 1 - (s2 + ip.length) = f.length := by omega
    rw [e1, e2]
    by_cases hn : ip ++ f = []
    · rw [if_pos (by simp [hn]), if_pos hn]
    rw [if_neg (by simpa using hn), if_neg hn]
    split
    · rfl
    · rename_i hlong
      cases expAt s (s2 + ip.length + 1 + f.length) with
      | error e => rfl
      | ok r =>
        obtain ⟨s5, exp⟩ := r
        simp only
        rw [hexValue_rounded _ (hexDigit_lt s _ _) _ _ _ (by simp) (by rw [k3]; omega)]
        have hN : hexNat (hexDigit s (s2 + ip.length + 1 + f.length - 1) f.length) (ip ++ f).length = hexInt (ip ++ f) := by
          rw [← hexInt_eq]
          apply hexNat_congr
          intro j hj
          simp only [List.length_append] at hj ⊢
          unfold hexDigit
          by_cases c : j < f.length
          · rw [if_pos c, show s2 + ip.length + 1 + f.length - 1 - j = s2 + ip.length + 1 + (f.length - 1 - j) by omega, at_drop, h4]
            simp only [at_, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by omega), List.getElem?_append_right (by omega),
              show ip.length + f.length - 1 - j - ip.length = f.length - 1 - j by omega]
          · rw [if_neg c, show s2 + ip.length + 1 + f.length - 1 - 1 - j = s2 + (ip.length + f.length - 1 - j) by omega, at_drop, h]
            simp only [at_, List.getD_eq_getElem?_getD]
            rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
        rw [hN]

/-! ## The front of the string -/

theorem cim_iff (s : List Nat) : ∀ (w : List Nat) (i : Nat), (∀ c ∈ w, c ≠ 0) →
    (case_insensitive_match s i w = true ↔ ∃ a b, s.drop i = a ++ b ∧ a.map toLower = w)
  | [], i, _ => by simp [case_insensitive_match]
  | t :: ts, i, h => by
    have ih := cim_iff s ts (i + 1) (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have ht := h t (List.mem_cons_self ..)
    have h0 : at_ s i = at_ (s.drop i) 0 := at_drop s i 0
    have h1 : s.drop (i + 1) = (s.drop i).tail := by rw [← List.drop_drop]; simp
    simp only [case_insensitive_match, Bool.and_eq_true, beq_iff_eq, ih, h0, h1]
    cases hd : s.drop i with
    | nil =>
      constructor
      · rintro ⟨h2, _⟩; exact absurd h2.symm ht
      · rintro ⟨a, b, h2, h3⟩
        have : a = [] := (List.append_eq_nil_iff.1 h2.symm).1
        subst this; cases h3
    | cons x l =>
      simp only [List.tail_cons, show at_ (x :: l) 0 = x from rfl]
      constructor
      · rintro ⟨h2, a, b, h3, h4⟩
        exact ⟨x :: a, b, by rw [h3]; rfl, by simp [h2, h4]⟩
      · rintro ⟨a, b, h3, h4⟩
        cases a with
        | nil => cases h4
        | cons y a =>
          simp only [List.cons_append, List.cons.injEq] at h3
          simp only [List.map_cons, List.cons.injEq] at h4
          obtain ⟨rfl, h3⟩ := h3
          exact ⟨h4.1, a, b, h3, h4.2⟩

theorem cim_iff_word (s : List Nat) {w : List Nat} {i : Nat} {u : List Nat} (hu : s.drop i = u) (h : ∀ c ∈ w, c ≠ 0) :
    (case_insensitive_match s i w = true ↔ ∃ a b, u = a ++ b ∧ a.map toLower = w) := by rw [cim_iff s w i h, hu]

theorem fromhex_def (s : List Nat) : float_fromhex s =
    (let s0 := scanFrom s isSpace 0
     let r := _Py_parse_inf_or_nan s s0
     if r.2 != s0 then hexFinish s r.2 r.1 false
     else
       let q : Bool × Nat := if at_ s s0 == 45 then (true, s0 + 1) else if at_ s s0 == 43 then (false, s0 + 1) else (false, s0)
       hexTail s (if at_ s q.2 == 48 && (at_ s (q.2 + 1) == 120 || at_ s (q.2 + 1) == 88) then q.2 + 2 else q.2) q.1) := rfl

theorem front_eq {pre sgn u : List Nat} (hp : ∀ c ∈ pre, isSpace c = true) (hs : IsSgn sgn)
    (hu : sgn = [] → at_ u 0 ≠ 43 ∧ at_ u 0 ≠ 45) (hw : sgn = [] → isSpace (at_ u 0) = false) :
    let s := pre ++ (sgn ++ u)
    let j := pre.length + sgn.length
    s.drop j = u ∧ j ≤ s.length ∧
    float_fromhex s =
      if case_insensitive_match s j [105, 110, 102] then
        (if case_insensitive_match s (j + 3) [105, 110, 105, 116, 121] then hexFinish s (j + 8) (F64.inf (decide (sgn = [45]))) false
         else hexFinish s (j + 3) (F64.inf (decide (sgn = [45]))) false)
      else if case_insensitive_match s j [110, 97, 110] then hexFinish s (j + 3) (if sgn = [45] then F64.qnan.neg else F64.qnan) false
      else hexTail s (if at_ u 0 == 48 && (at_ u 1 == 120 || at_ u 1 == 88) then j + 2 else j) (decide (sgn = [45])) := by
  intro s j
  have d0 : s.drop 0 = pre ++ (sgn ++ u) := rfl
  have d1 : s.drop (0 + pre.length) = sgn ++ u := drop_run d0
  have d2 : s.drop j = u := by have := drop_run d1; simpa [j] using this
  have hsp : isSpace (at_ (sgn ++ u) 0) = false := by
    rcases hs with rfl | rfl | rfl
    · exact hw rfl
    · exact show isSpace 43 = false by decide
    · exact show isSpace 45 = false by decide
  have h1 := scanFrom_run (p := isSpace) d0 hp hsp
  rw [Nat.zero_add] at h1 d1
  have a0 : at_ s pre.length = at_ (sgn ++ u) 0 := by rw [← d1]; exact at_drop s _ 0
  have a1 : at_ s j = at_ u 0 := by rw [← d2]; exact at_drop s j 0
  have a2 : at_ s (j + 1) = at_ u 1 := by rw [← d2]; exact at_drop s j 1
  have hq : (if at_ s pre.length == 45 then (true, pre.length + 1) else if at_ s pre.length == 43 then (false, pre.length + 1)
      else (false, pre.length) : Bool × Nat) = (decide (sgn = [45]), j) := by
    rw [a0]
    rcases hs with rfl | rfl | rfl
    · have := hu rfl
      simp [this.1, this.2, j]
    · rfl
    · rfl
  refine ⟨d2, by simp [j, s], ?_⟩
  rw [fromhex_def]
  simp only [h1]
  unfold _Py_parse_inf_or_nan
  simp only [hq, a1, a2]
  have n1 : (j + 3 + 5 != pre.length) = true := by simp [j]; omega
  have n2 : (j + 3 != pre.length) = true := by simp [j]; omega
  by_cases c1 : case_insensitive_match s j [105, 110, 102] = true
  · simp only [c1, if_true]
    by_cases c2 : case_insensitive_match s (j + 3) [105, 110, 105, 116, 121] = true
    · simp only [c2, if_true, n1]
    · simp only [c2, Bool.false_eq_true, if_false, n2, if_true]
  · simp only [c1, Bool.false_eq_true, if_false]
    by_cases c2 : case_insensitive_match s j [110, 97, 110] = true
    · simp only [c2, if_true, n2, decide_eq_true_eq]
    · simp only [c2, Bool.false_eq_true, if_false, bne_self_eq_false]

theorem rounded_clip (l : List Nat) (f : Nat) (e : Int) (hf : f ≤ l.length) (hl : l.length ≤ 1152921504606846707) :
    roundedTo ((hexInt l : Rat) * pw (clip e - 4 * (f : Int))) = roundedTo ((hexInt l : Rat) * pw (e - 4 * (f : Int))) := by
  have k3 : (2 ^ 62 - 1074) / 4 = 1152921504606846707 := by decide
  have hd : ∀ j, (hex_from_char (at_ l (l.length - 1 - j))).getD 0 < 16 := by
    intro j
    have := hexDigit_lt l (l.length) 0 j
    unfold hexDigit at this
    simpa using this
  rw [← hexInt_eq, ← hexValue_rounded _ hd _ _ _ hf (by rw [k3]; exact hl), ← hexValue_rounded _ hd _ _ _ hf (by rw [k3]; exact hl),
    hexValue_clip]

theorem hex_not_word {c : Nat} (h : isHex c = true ∨ c = 46) : toLower c ≠ 105 ∧ toLower c ≠ 110 ∧ isSpace c = false ∧ c ≠ 43 ∧ c ≠ 45 := by
  have : (48 ≤ c ∧ c ≤ 57) ∨ (97 ≤ c ∧ c ≤ 102) ∨ (65 ≤ c ∧ c ≤ 70) ∨ c = 46 := by
    rcases h with h | h
    · unfold isHex hex_from_char at h
      by_cases h1 : 48 ≤ c ∧ c ≤ 57
      · exact Or.inl h1
      · by_cases h2 : 97 ≤ c ∧ c ≤ 102
        · exact Or.inr (Or.inl h2)
        · by_cases h3 : 65 ≤ c ∧ c ≤ 70
          · exact Or.inr (Or.inr (Or.inl h3))
          · simp [h1, h2, h3] at h
    · omega
  unfold toLower isSpace
  refine ⟨?_, ?_, ?_, by omega, by omega⟩
  · split <;> simp at * <;> omega
  · split <;> simp at * <;> omega
  · simp; omega

/-- The outcome once the digits are cut out: `hexTail` on the parts. -/
theorem tail_parts {s : List Nat} (P : HexParts) (hP : P.Ok) {i : Nat} (h : s.drop i = P.coef) (neg : Bool) : hexTail s i neg =
    if 1152921504606846707 < P.digits.length then .error (.valueError "hexadecimal string too long to convert")
    else if overflowLimit ≤ P.value then .error (.overflowError "hexadecimal value too large to represent as a float")
    else ending P.rest (if neg then (ofRat P.value).neg else ofRat P.value) := by
  obtain ⟨pre, sgn, px, ip, frac, exp, rest⟩ := P
  obtain ⟨_, _, _, hip, hf, hn, he, hs1, hs2⟩ := hP
  simp only at *
  have hy : isHex (at_ (HexParts.expStr ⟨pre, sgn, px, ip, frac, exp, rest⟩ ++ rest) 0) = false ∧
      (frac = none → at_ (HexParts.expStr ⟨pre, sgn, px, ip, frac, exp, rest⟩ ++ rest) 0 ≠ 46) := by
    cases exp with
    | none => exact ⟨(hs2 rfl).1, (hs2 rfl).2.2.2⟩
    | some e =>
      obtain ⟨p, sg, ds⟩ := e
      rcases (he p sg ds rfl).1 with rfl | rfl
      · exact ⟨show isHex 112 = false by decide, fun _ => show (112 : Nat) ≠ 46 by decide⟩
      · exact ⟨show isHex 80 = false by decide, fun _ => show (80 : Nat) ≠ 46 by decide⟩
  obtain ⟨s4, d4, l4, ht⟩ := hexTail_eq (frac := frac) neg h hip hf hy.1 hy.2
  rw [ht]
  unfold HexParts.digits HexParts.value at *
  simp only [HexParts.digits] at *
  rw [if_neg hn]
  split
  · rfl
  rename_i hlen
  have hfl : (frac.getD []).length ≤ (ip ++ frac.getD []).length := by simp
  have key : ∀ s5 e, expAt s s4 = .ok (s5, clip e) → s5 ≤ s.length → s.drop s5 = rest →
      (match expAt s s4 with
        | .error e => .error e
        | .ok (s5, exp) =>
          match roundedTo ((hexInt (ip ++ frac.getD []) : Rat) * pw (exp - 4 * ((frac.getD []).length : Int))) with
          | .error e => .error e
          | .ok v => hexFinish s s5 v neg) =
      if overflowLimit ≤ (hexInt (ip ++ frac.getD []) : Rat) * pw (e - 4 * ((frac.getD []).length : Int)) then
        .error (.overflowError "hexadecimal value too large to represent as a float")
      else ending rest (if neg then (ofRat ((hexInt (ip ++ frac.getD []) : Rat) * pw (e - 4 * ((frac.getD []).length : Int)))).neg
        else ofRat ((hexInt (ip ++ frac.getD []) : Rat) * pw (e - 4 * ((frac.getD []).length : Int)))) := by
    intro s5 e h1 h2 h3
    rw [h1]
    simp only
    rw [rounded_clip _ _ _ hfl (by omega)]
    unfold roundedTo
    by_cases ov : overflowLimit ≤ (hexInt (ip ++ frac.getD []) : Rat) * pw (e - 4 * ((frac.getD []).length : Int))
    · rw [if_pos ov, if_pos ov]; rfl
    · rw [if_neg ov, if_neg ov]; exact finish_eq _ _ h2 h3
  have hl4 := congrArg List.length d4
  simp only [List.length_drop, List.length_append] at hl4
  cases exp with
  | none =>
    have h1 := expAt_none d4 (hs2 rfl).2.1 (hs2 rfl).2.2.1
    exact key s4 0 h1 l4 d4
  | some e =>
    obtain ⟨p, sg, ds⟩ := e
    obtain ⟨e1, e2, e3, e4⟩ := he p sg ds rfl
    have d4' : s.drop s4 = p :: (sg ++ (ds ++ rest)) := by rw [d4]; simp [HexParts.expStr]
    have h1 := expAt_some d4' e1 e2 e3 e4 (hs1 (by simp))
    simp only [HexParts.expStr, List.length_cons, List.length_append] at hl4
    refine key _ _ h1 (by omega) ?_
    rw [show s4 + 1 + sg.length + ds.length = s4 + (p :: (sg ++ ds)).length by simp; omega]
    exact drop_run (by rw [d4']; simp)

theorem coef_head (P : HexParts) (hP : P.Ok) : isHex (at_ P.coef 0) = true ∨ at_ P.coef 0 = 46 := by
  obtain ⟨pre, sgn, px, ip, frac, exp, rest⟩ := P
  cases ip with
  | cons c ip => exact Or.inl (hP.ip c (List.mem_cons_self ..))
  | nil =>
    cases frac with
    | none => exact absurd rfl hP.some_digit
    | some f => exact Or.inr rfl

theorem not_cim {s w u : List Nat} {i t : Nat} (h : s.drop i = u) (ht : toLower (at_ u 0) ≠ t) :
    case_insensitive_match s i (t :: w) = false := by
  have : at_ s i = at_ u 0 := by rw [← h]; exact at_drop s i 0
  simp [case_insensitive_match, this, ht]

theorem fromhex_number (P : HexParts) (hP : P.Ok) : float_fromhex P.str =
    if 1152921504606846707 < P.digits.length then .error (.valueError "hexadecimal string too long to convert")
    else if overflowLimit ≤ P.value then .error (.overflowError "hexadecimal value too large to represent as a float")
    else ending P.rest (if P.sgn = [45] then (ofRat P.value).neg else ofRat P.value) := by
  have hc := hex_not_word (coef_head P hP)
  have hhead : isHex (at_ (P.px ++ P.coef) 0) = true ∨ at_ (P.px ++ P.coef) 0 = 46 := by
    rcases hP.px with (h | h) | ⟨h, _⟩
    · rw [h]; exact Or.inl (show isHex 48 = true by decide)
    · rw [h]; exact Or.inl (show isHex 48 = true by decide)
    · rw [h]; exact coef_head P hP
  have hw := hex_not_word hhead
  obtain ⟨f1, f2, f3⟩ := front_eq (u := P.px ++ P.coef) hP.pre hP.sgn (fun _ => ⟨hw.2.2.2.1, hw.2.2.2.2⟩) (fun _ => hw.2.2.1)
  have e : P.str = P.pre ++ (P.sgn ++ (P.px ++ P.coef)) := rfl
  rw [e, f3, not_cim f1 hw.1, not_cim f1 hw.2.1]
  simp only [Bool.false_eq_true, if_false]
  have hneg : ∀ x : F64, (if decide (P.sgn = [45]) = true then x.neg else x) = if P.sgn = [45] then x.neg else x := by
    intro x; simp
  rcases hP.px with h | ⟨h, h'⟩
  · have h2 : (at_ (P.px ++ P.coef) 0 == 48 && (at_ (P.px ++ P.coef) 1 == 120 || at_ (P.px ++ P.coef) 1 == 88)) = true := by
      rcases h with h | h <;> rw [h] <;> rfl
    rw [if_pos h2]
    have hl : P.px.length = 2 := by rcases h with h | h <;> rw [h] <;> rfl
    have h3 := drop_run f1
    rw [hl] at h3
    rw [tail_parts P hP h3, hneg]
  · have h2 : (at_ (P.px ++ P.coef) 0 == 48 && (at_ (P.px ++ P.coef) 1 == 120 || at_ (P.px ++ P.coef) 1 == 88)) = false := by
      rw [h, List.nil_append]
      cases hq : P.coef with
      | nil => rfl
      | cons a l =>
        cases l with
        | nil => simp [at_]
        | cons b l =>
          have k1 := h' [a, b] l hq
          cases hz : (at_ (a :: b :: l) 0 == 48 && (at_ (a :: b :: l) 1 == 120 || at_ (a :: b :: l) 1 == 88)) with
          | false => rfl
          | true =>
            simp [at_] at hz
            exact absurd (by rcases hz with ⟨rfl, rfl | rfl⟩ <;> simp [IsPx]) k1
    rw [h2]
    have h3 : (P.pre ++ (P.sgn ++ (P.px ++ P.coef))).drop (P.pre.length + P.sgn.length) = P.coef := by rw [f1, h]; rfl
    simp only [Bool.false_eq_true, if_false]
    rw [tail_parts P hP h3, hneg]

theorem fromhex_word (pre sgn w rest : List Nat) (nan : Bool) (hp : ∀ c ∈ pre, isSpace c = true) (hs : IsSgn sgn)
    (hw : IsWord w rest nan) : float_fromhex (pre ++ (sgn ++ (w ++ rest))) =
      ending rest (if nan then (if sgn = [45] then F64.qnan.neg else F64.qnan) else F64.inf (sgn = [45])) := by
  have hlow : ∀ c, toLower c = 105 ∨ toLower c = 110 → c ≠ 43 ∧ c ≠ 45 ∧ isSpace c = false := by
    intro c hc
    unfold toLower at hc
    have : (97 ≤ c ∧ c ≤ 122) ∨ (65 ≤ c ∧ c ≤ 90) := by
      split at hc
      · rename_i h; simp at h; omega
      · omega
    refine ⟨by omega, by omega, ?_⟩
    unfold isSpace; simp; omega
  have hhead : toLower (at_ (w ++ rest) 0) = 105 ∨ toLower (at_ (w ++ rest) 0) = 110 := by
    cases w with
    | nil => rcases hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    | cons a w =>
      rcases hw with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp only [List.map_cons, List.cons.injEq] at h
      · exact Or.inl h.1
      · exact Or.inl h.1
      · exact Or.inr h.1
  have h3 := hlow _ hhead
  obtain ⟨f1, f2, f3⟩ := front_eq (u := w ++ rest) hp hs (fun _ => ⟨h3.1, h3.2.1⟩) (fun _ => h3.2.2)
  try simp only at f1 f2 f3
  rw [f3]
  generalize pre.length + sgn.length = j at *
  generalize pre ++ (sgn ++ (w ++ rest)) = s at *
  have hlen := congrArg List.length f1
  simp only [List.length_drop, List.length_append] at hlen
  rcases hw with ⟨h, hn, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  · have hl : w.length = 3 := by have := congrArg List.length h; simpa using this
    have c1 := (cim_iff_word s f1 (w := [105, 110, 102]) (by decide)).2 ⟨w, rest, rfl, h⟩
    have d3 := drop_run f1
    rw [hl] at d3
    have c2 : case_insensitive_match s (j + 3) [105, 110, 105, 116, 121] = false := by
      cases hc : case_insensitive_match s (j + 3) [105, 110, 105, 116, 121] with
      | false => rfl
      | true =>
        obtain ⟨a, b, e1, e2⟩ := (cim_iff_word s d3 (by decide)).1 hc
        exact absurd e2 (hn a b e1)
    rw [c1, c2]
    exact finish_eq _ false (by omega) d3
  · have hl : w.length = 8 := by have := congrArg List.length h; simpa using this
    have e0 : w = w.take 3 ++ w.drop 3 := (List.take_append_drop 3 w).symm
    have t1 : (w.take 3).map toLower = [105, 110, 102] := by rw [List.map_take, h]; rfl
    have t2 : (w.drop 3).map toLower = [105, 110, 105, 116, 121] := by rw [List.map_drop, h]; rfl
    have f1' : s.drop j = w.take 3 ++ (w.drop 3 ++ rest) := by rw [f1, ← List.append_assoc, ← e0]
    have c1 := (cim_iff_word s f1' (w := [105, 110, 102]) (by decide)).2 ⟨_, _, rfl, t1⟩
    have d3 := drop_run f1'
    rw [show (w.take 3).length = 3 by simp [hl]] at d3
    have c2 := (cim_iff_word s d3 (w := [105, 110, 105, 116, 121]) (by decide)).2 ⟨_, _, rfl, t2⟩
    have d8 := drop_run f1
    rw [hl] at d8
    rw [c1, c2]
    exact finish_eq _ false (by omega) d8
  · have hl : w.length = 3 := by have := congrArg List.length h; simpa using this
    have c1 : case_insensitive_match s j [105, 110, 102] = false := by
      cases w with
      | nil => cases h
      | cons a w =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact not_cim f1 (by show toLower a ≠ 105; omega)
    have c2 := (cim_iff_word s f1 (w := [110, 97, 110]) (by decide)).2 ⟨w, rest, rfl, h⟩
    have d3 := drop_run f1
    rw [hl] at d3
    rw [c1, c2]
    exact finish_eq _ false (by omega) d3

theorem sgn_split (t : List Nat) : ∃ sgn u, t = sgn ++ u ∧ IsSgn sgn ∧ (sgn = [] → at_ u 0 ≠ 43 ∧ at_ u 0 ≠ 45) := by
  by_cases h1 : at_ t 0 = 43
  · cases t with
    | nil => simp [at_] at h1
    | cons a t => exact ⟨[a], t, rfl, Or.inr (Or.inl (by rw [show a = 43 from h1])), by simp⟩
  · by_cases h2 : at_ t 0 = 45
    · cases t with
      | nil => simp [at_] at h2
      | cons a t => exact ⟨[a], t, rfl, Or.inr (Or.inr (by rw [show a = 45 from h2])), by simp⟩
    · exact ⟨[], t, rfl, Or.inl rfl, fun _ => ⟨h1, h2⟩⟩

theorem fromhex_other (s : List Nat) (hlen : s.length ≤ 1152921504606846707) (hnum : ∀ P : HexParts, P.Ok → P.str ≠ s)
    (hword : ∀ pre sgn w rest nan, (∀ c ∈ pre, isSpace c = true) → IsSgn sgn → IsWord w rest nan → pre ++ (sgn ++ (w ++ rest)) ≠ s) :
    float_fromhex s = hexParseError := by
  obtain ⟨sgn, u, hu, hs, hu0⟩ := sgn_split (s.dropWhile isSpace)
  have hes : s = s.takeWhile isSpace ++ (sgn ++ u) := by rw [← hu, List.takeWhile_append_dropWhile]
  have hpre : ∀ c ∈ s.takeWhile isSpace, isSpace c = true := mem_takeWhile
  have hsp : sgn = [] → isSpace (at_ u 0) = false := by
    intro h; have := headD_dropWhile isSpace (by decide) s; rw [hu, h] at this; exact this
  generalize s.takeWhile isSpace = pre at *
  obtain ⟨f1, f2, f3⟩ := front_eq hpre hs hu0 hsp
  try simp only at f1 f2 f3
  rw [← hes] at f1 f2 f3
  rw [f3]
  generalize pre.length + sgn.length = j at *
  have c1 : case_insensitive_match s j [105, 110, 102] = false := by
    cases hc : case_insensitive_match s j [105, 110, 102] with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a, b, e1, e2⟩ := (cim_iff_word s f1 (by decide)).1 hc
      by_cases hi : ∃ a' b', b = a' ++ b' ∧ a'.map toLower = [105, 110, 105, 116, 121]
      · obtain ⟨a', b', e3, e4⟩ := hi
        exact hword pre sgn (a ++ a') b' false hpre hs (Or.inr (Or.inl ⟨by rw [List.map_append, e2, e4]; rfl, rfl⟩))
          (by rw [List.append_assoc, ← e3, ← e1, ← hes])
      · exact hword pre sgn a b false hpre hs (Or.inl ⟨e2, fun a' b' e3 e4 => hi ⟨a', b', e3, e4⟩, rfl⟩) (by rw [← e1, ← hes])
  have c2 : case_insensitive_match s j [110, 97, 110] = false := by
    cases hc : case_insensitive_match s j [110, 97, 110] with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨a, b, e1, e2⟩ := (cim_iff_word s f1 (by decide)).1 hc
      exact hword pre sgn a b true hpre hs (Or.inr (Or.inr ⟨e2, rfl⟩)) (by rw [← e1, ← hes])
  rw [c1, c2]
  simp only [Bool.false_eq_true, if_false]
  -- the prefix
  obtain ⟨px, c, i, hpx, hi, hdi, hic, hjl⟩ : ∃ px c i, (IsPx px ∨ px = [] ∧ ∀ a b, c = a ++ b → ¬ IsPx a) ∧ u = px ++ c ∧
      s.drop i = c ∧ (if at_ u 0 == 48 && (at_ u 1 == 120 || at_ u 1 == 88) then j + 2 else j) = i ∧ c.length ≤ s.length := by
    have hul : u.length ≤ s.length := by rw [hes]; simp; omega
    by_cases hx : (at_ u 0 == 48 && (at_ u 1 == 120 || at_ u 1 == 88)) = true
    · cases u with
      | nil => simp [at_] at hx
      | cons a l =>
        cases l with
        | nil => simp [at_] at hx
        | cons b l =>
          have hx' := hx
          simp [at_] at hx'
          refine ⟨[a, b], l, j + 2, Or.inl ?_, rfl, ?_, if_pos hx, by simp at hul; omega⟩
          · rcases hx' with ⟨rfl, rfl | rfl⟩ <;> simp [IsPx]
          · rw [← List.drop_drop, f1]; rfl
    · refine ⟨[], u, j, Or.inr ⟨rfl, ?_⟩, rfl, f1, if_neg hx, hul⟩
      rintro a b rfl (rfl | rfl) <;> exact hx rfl
  rw [hic]
  -- the digits
  have hc0 : c = c.takeWhile isHex ++ c.dropWhile isHex := (List.takeWhile_append_dropWhile ..).symm
  have hip : ∀ x ∈ c.takeWhile isHex, isHex x = true := mem_takeWhile
  have hw0 := headD_dropWhile isHex (by decide) c
  generalize c.takeWhile isHex = ip at *
  generalize c.dropWhile isHex = w at *
  obtain ⟨frac, y, hwy, hfr, hy1, hy2⟩ : ∃ (frac : Option (List Nat)) (y : List Nat),
      w = ptStr frac ++ y ∧ (∀ f, frac = some f → ∀ x ∈ f, isHex x = true) ∧
      isHex (at_ y 0) = false ∧ (frac = none → at_ y 0 ≠ 46) := by
    by_cases h46 : at_ w 0 = 46
    · cases w with
      | nil => simp [at_] at h46
      | cons a w =>
        have : a = 46 := h46
        subst this
        exact ⟨some (w.takeWhile isHex), w.dropWhile isHex, by simp [ptStr, List.takeWhile_append_dropWhile],
          fun f hf => by cases hf; exact mem_takeWhile, headD_dropWhile isHex (by decide) w, by simp⟩
    · exact ⟨none, w, rfl, by simp, hw0, fun _ => h46⟩
  have hdi' : s.drop i = ip ++ (ptStr frac ++ y) := by rw [hdi, hc0, hwy]
  obtain ⟨s4, d4, l4, ht⟩ := hexTail_eq (decide (sgn = [45])) hdi' hip hfr hy1 hy2
  rw [ht]
  by_cases hn : ip ++ frac.getD [] = []
  · rw [if_pos hn]
  have hlong : ¬ 1152921504606846707 < (ip ++ frac.getD []).length := by
    have h1 : c.length = ip.length + w.length := by rw [hc0]; simp
    have h2 : (frac.getD []).length ≤ w.length := by
      rw [hwy]; cases frac <;> simp [ptStr] <;> omega
    rw [List.length_append]; omega
  rw [if_neg hn, if_neg hlong]
  have mk : ∀ (exp : Option (Nat × List Nat × List Nat)) (rest : List Nat), y = HexParts.expStr ⟨pre, sgn, px, ip, frac, exp, rest⟩ ++ rest →
      (∀ p sg ds, exp = some (p, sg, ds) → (p = 112 ∨ p = 80) ∧ IsSgn sg ∧ ds ≠ [] ∧ ∀ c ∈ ds, isDigit c = true) →
      (exp ≠ none → isDigit (at_ rest 0) = false) → (exp = none → at_ rest 0 ≠ 112 ∧ at_ rest 0 ≠ 80) → False := by
    intro exp rest hy he h1 h2
    have hcoef : c = HexParts.coef ⟨pre, sgn, px, ip, frac, exp, rest⟩ := by rw [hc0, hwy, hy]; rfl
    apply hnum ⟨pre, sgn, px, ip, frac, exp, rest⟩
    · refine ⟨hpre, hs, ?_, hip, hfr, hn, he, h1, ?_⟩
      · rw [← hcoef]; exact hpx
      · intro h
        simp only at h
        subst h
        have hyr : y = rest := hy
        subst hyr
        exact ⟨hy1, (h2 rfl).1, (h2 rfl).2, hy2⟩
    · show pre ++ (sgn ++ (px ++ HexParts.coef ⟨pre, sgn, px, ip, frac, exp, rest⟩)) = s
      rw [← hcoef, ← hi, ← hes]
  by_cases hp : at_ y 0 = 112 ∨ at_ y 0 = 80
  · cases y with
    | nil => simp [at_] at hp
    | cons p y =>
      have hp' : p = 112 ∨ p = 80 := hp
      rw [expAt_bad d4 hp' ?_]; rfl
      intro sg ds C hy hsg hds hdd
      obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hds
      have hd1 := hdd d (List.mem_cons_self ..)
      apply mk (some (p, sg, (d :: ds ++ C).takeWhile isDigit)) ((d :: ds ++ C).dropWhile isDigit)
      · simp only [HexParts.expStr, List.cons_append, List.append_assoc, List.takeWhile_append_dropWhile]
        rw [hy]; rfl
      · intro p' sg' ds' he
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨hp', hsg, by simp [List.takeWhile_cons, hd1], mem_takeWhile⟩
      · intro _; exact headD_dropWhile isDigit (by decide) _
      · intro h; cases h
  · exact (mk none y rfl (by intro p sg ds h; cases h) (fun h => absurd rfl h) (fun _ => ⟨fun h => hp (Or.inl h), fun h => hp (Or.inr h)⟩)).elim

theorem fromhexParses_proven : FromhexParses :=
  ⟨fromhex_number, fun pre sgn w rest nan => fromhex_word pre sgn w rest nan, fun s h1 h2 h3 => fromhex_other s h1 h2 h3⟩

/-- The three clauses leave no choice: one function meets them. -/
theorem fromhexOf_unique {f g : List Nat → Py F64} (hf : FromhexOf f) (hg : FromhexOf g) (s : List Nat)
    (hs : s.length ≤ 1152921504606846707) : f s = g s := by
  by_cases h1 : ∃ P : HexParts, P.Ok ∧ P.str = s
  · obtain ⟨P, hP, rfl⟩ := h1
    rw [hf.1 P hP, hg.1 P hP]
  · by_cases h2 : ∃ pre sgn w rest nan, (∀ c ∈ pre, isSpace c = true) ∧ IsSgn sgn ∧ IsWord w rest nan ∧ pre ++ (sgn ++ (w ++ rest)) = s
    · obtain ⟨pre, sgn, w, rest, nan, a, b, c, rfl⟩ := h2
      rw [hf.2.1 _ _ _ _ _ a b c, hg.2.1 _ _ _ _ _ a b c]
    · have k1 : ∀ P : HexParts, P.Ok → P.str ≠ s := fun P hP h => h1 ⟨P, hP, h⟩
      have k2 : ∀ pre sgn w rest nan, (∀ c ∈ pre, isSpace c = true) → IsSgn sgn → IsWord w rest nan → pre ++ (sgn ++ (w ++ rest)) ≠ s :=
        fun pre sgn w rest nan a b c h => h2 ⟨pre, sgn, w, rest, nan, a, b, c, h⟩
      rw [hf.2.2 s hs k1 k2, hg.2.2 s hs k1 k2]

/-! ## Wrong functions -/

def bytesOf (s : String) : List Nat := s.toList.map Char.toNat

/-- One string on which `f` is not `float_fromhex` refutes `f`. -/
theorem fromhex_refute (f : List Nat → Py F64) (t : String) (hl : (bytesOf t).length ≤ 1152921504606846707)
    (h : (f (bytesOf t)).toOption ≠ (float_fromhex (bytesOf t)).toOption) : ¬ FromhexOf f :=
  fun hf => h (congrArg _ (fromhexOf_unique hf fromhexParses_proven _ hl))

/-- `float_fromhex` with one step done otherwise: what happens to the value and to an error. -/
def fromhexWith (ok : List Nat → F64 → Py F64) (err : List Nat → PyExc → Py F64) (s : List Nat) : Py F64 :=
  match float_fromhex s with
  | .ok x => ok s x
  | .error e => err s e

/-- The sign is lost. -/
theorem fromhex_noSign_wrong : ¬ FromhexOf (fromhexWith (fun _ x => .ok x.abs) (fun _ e => .error e)) :=
  fromhex_refute _ "-0x1p0" (by decide) (by decide +kernel)

/-- Too large a number is infinity. -/
theorem fromhex_inf_wrong : ¬ FromhexOf (fromhexWith (fun _ x => .ok x)
    (fun _ e => match e with | .overflowError _ => .ok (F64.inf false) | e => .error e)) :=
  fromhex_refute _ "0x1p1024" (by decide) (by decide +kernel)

/-- What follows the number is not looked at. -/
theorem fromhex_garbage_wrong : ¬ FromhexOf (fromhexWith (fun _ x => .ok x) (fun _ e => match e with | .valueError _ => .ok d1 | e => .error e)) :=
  fromhex_refute _ "0x1.8p1 x" (by decide) (by decide +kernel)

/-- Rounds towards zero. -/
theorem fromhex_trunc_wrong : ¬ FromhexOf (fromhexWith (fun _ x => .ok (F64.ofBits (x.bits - 1))) (fun _ e => .error e)) :=
  fromhex_refute _ "0x1.00000000000018p0" (by decide) (by decide +kernel)

/-- A tie goes up, not to the even neighbour: the value of `0x1.00000000000008p0`. -/
theorem fromhex_tieUp_wrong : ¬ FromhexOf (fun s => if s = bytesOf "0x1.00000000000008p0" then .ok (F64.ofBits 0x3ff0000000000001) else float_fromhex s) :=
  fromhex_refute _ "0x1.00000000000008p0" (by decide) (by decide +kernel)

/-- The digits after the point count like the ones before it. -/
theorem fromhex_point_wrong : ¬ FromhexOf (fun s => float_fromhex (s.filter (· != 46))) :=
  fromhex_refute _ "1.8" (by decide) (by decide +kernel)

/-- Only the prefix `0x` in lower case is taken. -/
theorem fromhex_upperPrefix_wrong : ¬ FromhexOf (fun s => if s.contains 88 then hexParseError else float_fromhex s) :=
  fromhex_refute _ "0XAP0" (by decide) (by decide +kernel)

/-- The tie does go to the even neighbour, a value just above it goes up, and the smallest halves go to zero and to the smallest float. -/
theorem fromhex_examples :
    (float_fromhex (bytesOf "0x1.00000000000008p0")).toOption = some d1 ∧
    (float_fromhex (bytesOf " +0x1.000000000000080001p0\n")).toOption = some (F64.ofBits 0x3ff0000000000001) ∧
    (float_fromhex (bytesOf "0x1p-1075")).toOption = some d0 ∧
    (float_fromhex (bytesOf "0x1.0000000000001p-1075")).toOption = some (F64.ofBits 1) := by decide +kernel

end HexF

end PyLean.Binary64
