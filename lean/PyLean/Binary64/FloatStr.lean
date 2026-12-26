import PyLean.Binary64.FloatDecimal

/-!
Statements that cover every input: `_Py_dg_strtod` on every string, and `PyFloat_FromString`
(floatobject.c:180-227) on every object, with `_PyUnicode_TransformDecimalAndSpaceToASCII`
(unicodeobject.c:9514-9558) for a `str` and the text of the errors.
-/

namespace PyLean.Binary64

open PyLean F64 DStr

/-! ## `_Py_dg_strtod` -/

/-- The exponent as dtoa.c:1503-1508 keeps it: as written below `10 ** 9` in absolute value, and
`MAX_ABS_EXP = 1100000000` with its sign from there on. -/
def Numeral.readExp (n : Numeral) : Int :=
  if n.expVal ≤ -1000000000 then -1100000000
  else if 1000000000 ≤ n.expVal then 1100000000 else n.expVal

/-- The value that decides `errno`. `sig` is the digits without the leading zeros. If at most
`STRTOD_DIGLIM = 40` of them are left once the trailing zeros are cut as well (dtoa.c:1524-1538), it
is the whole value; otherwise the initial approximation (which can also jump to `ovfl:`, dtoa.c:1629, :1639) and the
correction loop see the first 18
(dtoa.c:1698-1726), and it is the value of those 18 in their place. -/
def Numeral.errnoVal (n : Numeral) : Rat :=
  let sig := n.digits.dropWhile (· == 48)
  let e := n.readExp - ((n.frac.getD []).length : Int)
  if (sig.reverse.dropWhile (· == 48)).length ≤ 40 then (decVal n.digits : Rat) * (10 : Rat) ^ e
  else (decVal (sig.take 18) : Rat) * (10 : Rat) ^ (e + (sig.length : Int) - 18)

/-- `_Py_dg_strtod` on every string `t`, at any place in a buffer. Either `t` starts with a numeral,
taken as long as possible, and the call returns its value (`Numeral.readMag`), its end, and `ERANGE`
exactly when `Numeral.errnoVal` is past `2 ** 1024 - 2 ** 970`, if the digits pass the test of
dtoa.c:1462, and `0.0`, the start and no `errno` if not; or no numeral starts
there, and it returns the same `0.0` and start. -/
def StrtodEveryInput : Prop :=
  ∀ pre t : List Nat,
    (∃ (n : Numeral) (rest : List Nat), n.Valid ∧ n.Stops rest ∧ t = n.text ++ rest ∧
      if n.digits.length - lz n.digits ≤ MAX_DIGITS ∧ (n.frac.getD []).length ≤ MAX_DIGITS then
        _Py_dg_strtod (pre ++ t) pre.length =
          some (if n.sign = some true then n.readMag.neg else n.readMag, pre.length + n.text.length,
            decide (overflowLimit < n.errnoVal))
      else _Py_dg_strtod (pre ++ t) pre.length = some (d0, pre.length, false)) ∨
    ((∀ (n : Numeral) (rest : List Nat), n.Valid → t ≠ n.text ++ rest) ∧
      _Py_dg_strtod (pre ++ t) pre.length = some (d0, pre.length, false))

/-- A numeral starts, after its sign, with a digit or with a point and a digit. -/
theorem numeral_head {n : Numeral} (hv : n.Valid) (rest : List Nat) :
    ∃ v, n.text ++ rest = Numeral.signText n.sign ++ v ∧
      (isDigit (at_ v 0) = true ∨ (at_ v 0 = 46 ∧ isDigit (at_ v 1) = true)) := by
  refine ⟨n.int ++ (Numeral.fracText n.frac ++ (Numeral.expText n.exp ++ rest)), by unfold Numeral.text; simp, ?_⟩
  cases hi : n.int with
  | cons c cs => left; exact hv.1 c (List.mem_append.2 (Or.inl (by rw [hi]; simp)))
  | nil =>
    cases hf : n.frac with
    | none => exact absurd (show n.digits = [] by unfold Numeral.digits; rw [hi, hf]; rfl) hv.2.1
    | some f =>
      cases hg : f with
      | nil => exact absurd (show n.digits = [] by unfold Numeral.digits; rw [hi, hf, hg]; rfl) hv.2.1
      | cons c cs => right; exact ⟨rfl, hv.1 c (List.mem_append.2 (Or.inr (by rw [hf, hg]; simp)))⟩

theorem no_numeral {sg : Option Bool} {u : List Nat} (h2 : sg = none → at_ u 0 ≠ 43 ∧ at_ u 0 ≠ 45)
    (h3 : isDigit (at_ u 0) = false) (h4 : at_ u 0 = 46 → isDigit (at_ u 1) = false)
    (n : Numeral) (rest : List Nat) (hv : n.Valid) : Numeral.signText sg ++ u ≠ n.text ++ rest := by
  intro he
  obtain ⟨v, hv1, hv2⟩ := numeral_head hv rest
  rw [hv1] at he
  have hv3 : at_ v 0 ≠ 43 ∧ at_ v 0 ≠ 45 := by
    rcases hv2 with h | ⟨h, -⟩
    · constructor <;> intro hc <;> rw [hc] at h <;> exact absurd h (by decide)
    · rw [h]; decide
  have bad : u ≠ v := by
    rintro rfl
    rcases hv2 with h | ⟨h, h'⟩
    · rw [h3] at h; cases h
    · rw [h4 h] at h'; cases h'
  match sg, n.sign, he with
  | none, none, he => exact bad he
  | none, some false, he => exact (h2 rfl).1 (by rw [show u = 43 :: v from he]; rfl)
  | none, some true, he => exact (h2 rfl).2 (by rw [show u = 45 :: v from he]; rfl)
  | some false, none, he => exact hv3.1 (by rw [← show 43 :: u = v from he]; rfl)
  | some true, none, he => exact hv3.2 (by rw [← show 45 :: u = v from he]; rfl)
  | some false, some false, he => injection he with _ he; exact bad he
  | some true, some true, he => injection he with _ he; exact bad he
  | some false, some true, he => injection he with he _; exact absurd he (by decide)
  | some true, some false, he => injection he with he _; exact absurd he (by decide)

theorem dropWhile_lz (l : List Nat) : l.dropWhile (· == 48) = l.drop (lz l) := by
  unfold lz
  induction l with
  | nil => rfl
  | cons c cs ih => by_cases h : (c == 48) = true <;> simp_all [List.dropWhile_cons, List.takeWhile_cons]

theorem at_drop (l : List Nat) (z i : Nat) : at_ (l.drop z) i = at_ l (z + i) := by
  simp [at_, List.getD_eq_getElem?_getD]

/-- The scan of dtoa.c:1528-1534 on characters that are those of `l`. -/
theorem stripZeros_list {s : List Nat} {s0 : Nat} {nd0 : Int} : ∀ (k : Nat) (l : List Nat), l.length = k →
    (∀ i, i < k → sigChar s s0 nd0 i = at_ l i) →
    stripZeros s s0 nd0 k = (l.reverse.dropWhile (· == 48)).length
  | 0, l, hk, _ => by rw [List.length_eq_zero_iff.1 hk]; rfl
  | k + 1, l, hk, h => by
    have hne : l ≠ [] := by intro h0; rw [h0] at hk; simp at hk
    obtain ⟨a, c, rfl⟩ : ∃ a c, l = a ++ [c] := ⟨_, _, (List.dropLast_concat_getLast hne).symm⟩
    have ha : a.length = k := by simpa using hk
    have hc : sigChar s s0 nd0 k = c := by
      rw [h k (by omega), ← ha, ← Nat.add_zero a.length, at_app]; rfl
    have ih := stripZeros_list k a ha (fun i hi => by rw [h i (by omega), at_in _ (by omega)])
    unfold stripZeros
    rw [hc, ih, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append, List.dropWhile_cons]
    by_cases h48 : c = 48
    · simp [h48]
    · simp [h48, ha]

theorem strtod_errno {n : Numeral} {pre rest : List Nat} (hv : n.Valid) (hs : n.Stops rest)
    (hl : n.digits.length - lz n.digits ≤ MAX_DIGITS) (hfl : (n.frac.getD []).length ≤ MAX_DIGITS) :
    _Py_dg_strtod (pre ++ (n.text ++ rest)) pre.length =
      some (if n.sign = some true then n.readMag.neg else n.readMag, pre.length + n.text.length,
        decide (overflowLimit < n.errnoVal)) := by
  obtain ⟨p, p1, p2, p3, p4, p5, p6, p7, p8⟩ := (parse_text (pre := pre) hv hs).2 hl hfl
  have p5 : parsedValue (pre ++ (n.text ++ rest)) p = clipped n := p5
  have hr : clipVal n = n.readExp := clipVal_eq hv
  have hd := dropWhile_lz n.digits
  have hsl : (n.digits.dropWhile (· == 48)).length = p.nd := by rw [hd, List.length_drop, p6]
  have hch : ∀ i, i < p.nd → sigChar (pre ++ (n.text ++ rest)) p.s0 p.nd0 i = at_ (n.digits.dropWhile (· == 48)) i :=
    fun i hi => by rw [p8 i hi, hd, at_drop]
  have hst := stripZeros_list p.nd _ hsl hch
  have hle := (strip_ok (pre ++ (n.text ++ rest)) p.s0 p.nd0 p.nd).1
  have hh : headValue (pre ++ (n.text ++ rest)) p = n.errnoVal := by
    unfold headValue Numeral.errnoVal STRTOD_DIGLIM
    simp only [← hst]
    split
    · rw [p5]; unfold clipped; rw [hr]
    · rename_i h40
      rw [foldl_digN, decVal_digN, List.length_take, hsl, show min 18 p.nd = 18 by omega, p7, hr]
      rw [digN_congr (g := fun i => at_ ((n.digits.dropWhile (· == 48)).take 18) i - 48) 18 0 (fun j _ hj => by
        unfold sigDig
        rw [hch j (by omega)]
        simp only [at_, List.getD_eq_getElem?_getD, List.getElem?_take]
        rw [if_pos (by omega)])]
  unfold _Py_dg_strtod strtodValue
  rw [p1]
  simp only [strtodAbs_ok p4, Option.map_some, p2, p3, p5, decide_eq_true_eq, (read_ok hv hl hfl).1, hh]

theorem strtodEveryInput_proven : StrtodEveryInput := by
  intro pre t
  rcases decomp t with ⟨n, rest, hv, hs, rfl⟩ | ⟨sg, u, rfl, h2, h3, h4⟩
  · left
    refine ⟨n, rest, hv, hs, rfl, ?_⟩
    split
    · rename_i h; exact strtod_errno hv hs h.1 h.2
    · rename_i h; exact strtodRejects_proven.2 n pre rest hv hs (by omega)
  · right
    refine ⟨no_numeral h2 h3 h4, ?_⟩
    have e := signPart_split (pre := pre) h2
    have e2 : ∀ k, at_ (pre ++ (Numeral.signText sg ++ u)) (pre.length + (Numeral.signText sg).length + k) = at_ u k := fun k => by
      rw [Nat.add_assoc, at_pre, at_app]
    refine strtodRejects_proven.1 _ _ ?_ ?_
    · rw [e]; have := e2 0; rw [Nat.add_zero] at this
      show isDigit (at_ _ (pre.length + (Numeral.signText sg).length)) = false
      rw [this]; exact h3
    · rw [e]; have := e2 0; rw [Nat.add_zero] at this
      show at_ _ (pre.length + (Numeral.signText sg).length) = 46 → isDigit (at_ _ (pre.length + (Numeral.signText sg).length + 1)) = false
      rw [this, e2 1]; exact h4

/-! ## `float()` of a `str` -/

/-- What one character of a `str` becomes: itself below 127, a space for a Unicode space, the ASCII
digit for a Unicode decimal digit (category Nd), and nothing for any other. -/
def asciiOf (ch : Nat) : Option Nat :=
  if ch < 127 then some ch else if isUnicodeSpace ch then some 32 else (toDecimal ch).map (48 + ·)

/-- `float()` of every `str`.

* If every character has an ASCII equivalent (`asciiOf`), the result is that of the same call on the
  `bytes` of the equivalents, character by character, which `FromStringNumeral` and
  `FromStringInfNan` give: `float('1.5')`, `float('1_0')`, `float('\\uff11\\uff15')` is `15.0`,
  `float('\\xa0\\u0661\\u3000')` is `1.0`.
* If one has none, it is `ValueError`, wherever it stands and whatever else is in the string.
* A NUL anywhere is `ValueError`.
* The digits are the ten from each entry of `ndZeros` on, with values 0 to 9, and above 127 there is
  nothing else than those and the Unicode spaces. -/
def FromStringStr : Prop :=
  (∀ cps t : List Nat, cps.map asciiOf = t.map some →
    PyFloat_FromString (.str cps) = PyFloat_FromString (.bytes t)) ∧
  (∀ cps : List Nat, (∃ c ∈ cps, asciiOf c = none) → PyFloat_FromString (.str cps) = strToFloatError) ∧
  (∀ cps : List Nat, 0 ∈ cps → PyFloat_FromString (.str cps) = strToFloatError) ∧
  (∀ z ∈ ndZeros, ∀ d, d < 10 → asciiOf (z + d) = some (48 + d)) ∧
  (∀ c a, 127 ≤ c → asciiOf c = some a →
    (isUnicodeSpace c = true ∧ a = 32) ∨ ∃ z ∈ ndZeros, ∃ d, d < 10 ∧ c = z + d ∧ a = 48 + d)

theorem fs_str (cps : List Nat) :
    PyFloat_FromString (.str cps) = PyFloat_FromString (.bytes (transformDecimalAndSpace cps)) := rfl

/-- A string with a NUL, a `?` or a DEL is no float. -/
theorem fs_bad {s : List Nat} {c : Nat} (hc : c = 0 ∨ c = 63 ∨ c = 127) (h : c ∈ s) :
    PyFloat_FromString (.bytes s) = strToFloatError := by
  by_cases h0 : 0 ∈ s
  · exact fs_nul h0
  have plain : ∀ s : List Nat, 95 ∉ s → c ∈ s → PyFloat_FromString (.bytes s) = strToFloatError := by
    intro s h5 h
    rw [fs_plain h5]
    exact inner_reject fun hf => floatText_no hf c (by omega) h
  by_cases h5 : 95 ∈ s
  · by_cases hu : UnderscoresOK s
    · rw [(fs_under h5 h0).1 hu]
      refine plain _ (by simp) ?_
      simp only [List.mem_filter]; exact ⟨h, by rcases hc with rfl | rfl | rfl <;> decide⟩
    · exact (fs_under h5 h0).2 hu
  · exact plain s h5 h

theorem asciiOf_127 : asciiOf 127 = none := by decide +kernel

theorem go_map : ∀ cps t : List Nat, cps.map asciiOf = t.map some → transformDecimalAndSpace.go cps = t := by
  intro cps
  induction cps with
  | nil => intro t h; cases t with
    | nil => rfl
    | cons a t => cases h
  | cons c cs ih =>
    intro t h
    cases t with
    | nil => cases h
    | cons a t =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have ih := ih t h2
      unfold asciiOf at h1
      unfold transformDecimalAndSpace.go
      by_cases hc : c < 127
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h1 ⊢; rw [h1, ih]
      · simp only [hc, ↓reduceIte] at h1 ⊢
        by_cases hs : isUnicodeSpace c = true
        · simp only [hs, ↓reduceIte, Option.some.injEq] at h1 ⊢; rw [h1, ih]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
          cases hd : toDecimal c with
          | none => rw [hd] at h1; cases h1
          | some d => rw [hd] at h1; simp only [Option.map_some, Option.some.injEq] at h1 ⊢; rw [h1, ih]

theorem go_none : ∀ cps : List Nat, (∃ c ∈ cps, asciiOf c = none) → 63 ∈ transformDecimalAndSpace.go cps := by
  intro cps
  induction cps with
  | nil => rintro ⟨c, h, -⟩; cases h
  | cons c cs ih =>
    intro h
    have tail : asciiOf c ≠ none → 63 ∈ transformDecimalAndSpace.go cs := by
      intro hc
      obtain ⟨d, hd, hn⟩ := h
      rcases List.mem_cons.1 hd with rfl | hd
      · exact absurd hn hc
      · exact ih ⟨d, hd, hn⟩
    unfold asciiOf at tail
    unfold transformDecimalAndSpace.go
    by_cases hc : c < 127
    · simp only [hc, ↓reduceIte] at tail ⊢; exact List.mem_cons_of_mem _ (tail (by simp))
    · simp only [hc, ↓reduceIte] at tail ⊢
      by_cases hs : isUnicodeSpace c = true
      · simp only [hs, ↓reduceIte] at tail ⊢; exact List.mem_cons_of_mem _ (tail (by simp))
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at tail ⊢
        cases hd : toDecimal c with
        | none => simp
        | some d => rw [hd] at tail; exact List.mem_cons_of_mem _ (tail (by simp))

theorem go_nul : ∀ cps : List Nat, 0 ∈ cps →
    0 ∈ transformDecimalAndSpace.go cps ∨ 63 ∈ transformDecimalAndSpace.go cps := by
  intro cps
  induction cps with
  | nil => intro h; cases h
  | cons c cs ih =>
    intro h
    by_cases hc0 : c = 0
    · subst hc0; left; simp [transformDecimalAndSpace.go]
    · have h' : 0 ∈ cs := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hc0
        · exact h
      have ih := ih h'
      unfold transformDecimalAndSpace.go
      repeat' split
      all_goals first
        | (right; simp; done)
        | exact ih.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)

theorem ascii_all {cps : List Nat} (h : cps.all (· < 128) = true) {c : Nat} (hc : c ∈ cps) : c < 128 := by
  have := List.all_eq_true.1 h c hc; simpa using this

theorem fromStringStr_proven : FromStringStr := by
  refine ⟨fun cps t h => ?_, fun cps h => ?_, fun cps h => ?_, ?_, fun c a hc h => ?_⟩
  · rw [fs_str]
    congr 2
    unfold transformDecimalAndSpace
    split
    · rename_i ha
      have e : cps.map asciiOf = cps.map some := by
        apply List.map_congr_left
        intro c hc
        have h1 := ascii_all ha hc
        have h2 : c ≠ 127 := by
          rintro rfl
          have : asciiOf 127 ∈ t.map some := by rw [← h]; exact List.mem_map_of_mem hc
          rw [asciiOf_127] at this
          simp at this
        unfold asciiOf; rw [ite_eq_left (by omega)]
      rw [e] at h
      exact (List.map_inj_right (fun a b h => Option.some.inj h)).1 h
    · exact go_map cps t h
  · rw [fs_str]
    unfold transformDecimalAndSpace
    split
    · rename_i ha
      obtain ⟨c, hc, hn⟩ := h
      have h1 := ascii_all ha hc
      have h2 : c = 127 := by
        apply Classical.byContradiction; intro h2
        unfold asciiOf at hn; rw [ite_eq_left (by omega)] at hn; cases hn
      subst h2
      exact fs_bad (by simp) hc
    · exact fs_bad (c := 63) (by simp) (go_none cps h)
  · rw [fs_str]
    unfold transformDecimalAndSpace
    split
    · exact fs_bad (by simp) h
    · rcases go_nul cps h with h | h
      · exact fs_bad (by simp) h
      · exact fs_bad (c := 63) (by simp) h
  · have : ∀ z ∈ ndZeros, ∀ d ∈ List.range 10, asciiOf (z + d) = some (48 + d) := by decide +kernel
    exact fun z hz d hd => this z hz d (List.mem_range.2 hd)
  · unfold asciiOf at h
    rw [ite_eq_right (by omega)] at h
    split at h
    · rename_i hs; left; exact ⟨hs, by simpa using h.symm⟩
    · right
      unfold toDecimal at h
      cases hf : ndZeros.find? (fun z => decide (z ≤ c) && decide (c < z + 10)) with
      | none => rw [hf] at h; cases h
      | some z =>
        rw [hf] at h
        have h1 := List.find?_some hf
        have h2 := List.mem_of_find?_eq_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        simp only [Option.map_some, Option.some.injEq] at h
        exact ⟨z, h2, c - z, by omega, by omega, by omega⟩

/-! ## `PyFloat_FromString` on every object -/

/-- No other outcome: a float, or the one `ValueError`. -/
theorem fs_total (a : StrArg) : (∃ x, PyFloat_FromString a = .ok x) ∨ PyFloat_FromString a = strToFloatError := by
  have hb : ∀ s : List Nat, 95 ∉ s →
      (∃ x, PyFloat_FromString (.bytes s) = .ok x) ∨ PyFloat_FromString (.bytes s) = strToFloatError := by
    intro s h5
    by_cases hf : IsFloatText s
    · obtain ⟨pre, post, body, h1, h2, rfl, h3⟩ := hf
      rcases h3 with ⟨n, hv, rfl⟩ | ⟨sg, w, rfl, hw⟩
      · obtain ⟨a1, a2⟩ := fromStringNumeral_proven.1 n pre post hv h1 h2
        by_cases hl : n.digits.length - lz n.digits ≤ MAX_DIGITS ∧ (n.frac.getD []).length ≤ MAX_DIGITS
        · left; exact ⟨_, a1 hl.1 hl.2⟩
        · right; exact a2 (by omega)
      · left
        have := (fromStringInfNan_proven pre post (Numeral.signText sg) w h1 h2
          (by match sg with | none => simp [Numeral.signText] | some false => simp [Numeral.signText] | some true => simp [Numeral.signText]) hw).1
        rw [show pre ++ (Numeral.signText sg ++ w ++ post) = pre ++ Numeral.signText sg ++ w ++ post by simp]
        exact ⟨_, this⟩
    · right; exact fromStringNumeral_proven.2.2.1 s h5 hf
  have hb' : ∀ s : List Nat,
      (∃ x, PyFloat_FromString (.bytes s) = .ok x) ∨ PyFloat_FromString (.bytes s) = strToFloatError := by
    intro s
    by_cases h5 : 95 ∈ s
    · by_cases hu : UnderscoresOK s
      · rw [fromStringNumeral_proven.2.2.2.1 s h5 hu]; exact hb _ (by simp)
      · right; exact fromStringNumeral_proven.2.2.2.2.1 s h5 hu
    · exact hb s h5
  cases a with
  | bytes s => exact hb' s
  | str cps => rw [fs_str]; exact hb' _

/-- `float(v)` through `PyFloat_FromString` for every object `v` (floatobject.c:188-226), with
`repr` what `repr(v)` gives. The text is taken from a `str` or a subclass of it by `FromStringStr`,
and from `bytes`, `bytearray` and any other object with a C-contiguous buffer as its bytes. It is a
float or does not convert, nothing else; if it does not, the error is
`ValueError('could not convert string to float: ' + repr(v))`, or what `repr(v)` raised. An object
without such a buffer (`[]`, a class whose `__buffer__` raises, `memoryview(b'1234')[::2]`) is
`TypeError` with its type's name, cut by `%.200s`. -/
def FromStringObject : Prop :=
  ∀ (o : FObj) (repr : Py String),
    (∀ a : StrArg, ((∃ cps, o.kind = .str cps ∧ a = .str cps) ∨
        (∃ b, (o.kind = .bytes b ∨ o.kind = .bytearray b ∨ o.kind = .buffer b) ∧ a = .bytes b)) →
      (∃ x, PyFloat_FromString a = .ok x ∧ fromStringMsg o repr = .ok x) ∨
      (PyFloat_FromString a = strToFloatError ∧
        (∀ r, repr = .ok r → fromStringMsg o repr =
          .error (.valueError ("could not convert string to float: " ++ r))) ∧
        (∀ e, repr = .error e → fromStringMsg o repr = .error e))) ∧
    ((o.kind = .plain ∨ (∃ x, o.kind = .float x) ∨ (∃ n, o.kind = .int n)) →
      fromStringMsg o repr = .error (.typeError
        s!"float() argument must be a string or a real number, not '{tpCut 200 o.tp}'"))

theorem fromStringObject_proven : FromStringObject := by
  intro o repr
  obtain ⟨d1, d2, d3⟩ := fromStringDispatch_proven o
  refine ⟨fun a ha => ?_, fun h => ?_⟩
  · have he : fromStringO o = PyFloat_FromString a := by
      rcases ha with ⟨cps, h, rfl⟩ | ⟨b, h, rfl⟩
      · exact d1 cps h
      · exact d2 b h
    unfold fromStringMsg
    rw [he]
    rcases fs_total a with ⟨x, hx⟩ | hx
    · left; exact ⟨x, hx, by rw [hx]⟩
    · right; rw [hx]
      exact ⟨rfl, fun r hr => by rw [hr]; rfl, fun e hr => by rw [hr]; rfl⟩
  · unfold fromStringMsg; rw [d3 h]

end PyLean.Binary64
