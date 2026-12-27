import PyLean.PyGrammar.Support.PegLaw

/-! What `parsenumber_raw`, `parsenumber` and `_PyPegen_number_token`, `Parser/pegen.c:615-741`, do with every `NUMBER` token. -/

namespace PyLean.PyGrammar.Support

/-- An `int` in base 10, without underscores: digits that do not start with 0, or zeros only. -/
def IsDec (s : List Nat) : Prop := s ≠ [] ∧ (∀ c ∈ s, 48 ≤ c ∧ c < 58) ∧ (s.headD 0 ≠ 48 ∨ ∀ c ∈ s, c = 48)

/-- `0x`, `0o` or `0b` in either case and digits `ds` of base `b`. -/
def IsRadix (s : List Nat) (b : Nat) (ds : List Nat) : Prop := ∃ m, s = 48 :: m :: ds ∧ ds ≠ [] ∧ (∀ c ∈ ds, digitValue c < b) ∧
  ((b = 16 ∧ (m = 120 ∨ m = 88)) ∨ (b = 8 ∧ (m = 111 ∨ m = 79)) ∨ (b = 2 ∧ (m = 98 ∨ m = 66)))

/-- Any other number: after the first digits, if any, comes a point, an exponent or `j`. -/
def IsPoint (s : List Nat) : Prop := ∃ ds c r, s = ds ++ c :: r ∧ (∀ c ∈ ds, 48 ≤ c ∧ c < 58) ∧ c ∈ [46, 101, 69, 106, 74]

/-- The value of the number `s`, which has no underscores. An integer below `2 ** 63` is made at once; `PyLong_FromString` gets the whole
text of a larger one, and its exception comes out. With `j` or `J` at the end the result is the complex number with real part 0 whose
imaginary part `PyOS_string_to_double` reads off the beginning of the text; any other number is a `float`, read from all of the text. -/
def NumSpec {F : Type} (big : Big) (dbl : Dbl F) (s : List Nat) (r : Except Exn (Num F)) : Prop :=
  (IsDec s → (digitsValue 10 s < 2 ^ 63 → r = .ok (.int (digitsValue 10 s))) ∧ (2 ^ 63 ≤ digitsValue 10 s → r = (big s).map .int)) ∧
  (∀ b ds, IsRadix s b ds → (digitsValue b ds < 2 ^ 63 → r = .ok (.int (digitsValue b ds))) ∧ (2 ^ 63 ≤ digitsValue b ds → r = (big s).map .int)) ∧
  (IsPoint s → (s.getLast? ∈ [some 106, some 74] → r = (dbl false s).map .imag) ∧ (s.getLast? ∉ [some 106, some 74] → r = (dbl true s).map .float))

def IsNumber (s : List Nat) : Prop := IsDec s ∨ (∃ b ds, IsRadix s b ds) ∨ IsPoint s

abbrev NumFn := ∀ F : Type, Big → Dbl F → List Nat → Except Exn (Num F)

/-- `parsenumber_raw` -/
def RawNumIs (f : NumFn) : Prop := ∀ F big (dbl : Dbl F) s, NumSpec big dbl s (f F big dbl s)
/-- `parsenumber`: the underscores are left out first. -/
def ParseNumIs (f : NumFn) : Prop := ∀ F big (dbl : Dbl F) s, NumSpec big dbl (s.filter (· ≠ 95)) (f F big dbl s)

theorem scan_all (b : Nat) (s : List Nat) (h : ∀ c ∈ s, digitValue c < b) :
    scanDigits b s = if digitsValue b s < 18446744073709551616 then ⟨digitsValue b s, [], false⟩ else ⟨18446744073709551615, [], true⟩ := by
  have h' : ∀ c ∈ s, (decide (digitValue c < b)) = true := fun c hc => by simpa using h c hc
  have h1 : s.takeWhile (fun c => digitValue c < b) = s := by simpa using List.takeWhile_append_of_pos (l₂ := []) h'
  have h2 : s.dropWhile (fun c => digitValue c < b) = [] := by simpa using List.dropWhile_append_of_pos (l₂ := []) h'
  simp only [scanDigits, h1, h2]

theorem mem_dropWhile_of {p : Nat → Bool} {x : Nat} (hp : p x = false) : ∀ {l : List Nat}, x ∈ l → x ∈ l.dropWhile p
  | [], h => by simp at h
  | a :: l, h => by
    by_cases ha : p a = true
    · rw [List.dropWhile_cons, ha]
      rcases List.mem_cons.1 h with rfl | h
      · rw [hp] at ha; cases ha
      · exact mem_dropWhile_of hp h
    · rw [List.dropWhile_cons, ite_eq_right ha]; exact h

theorem dec_digit {c : Nat} (h : 48 ≤ c ∧ c < 58) : digitValue c < 10 := by simp [digitValue, h]; omega

theorem strtoul0_dec {s : List Nat} (h : s.headD 0 ≠ 48) : strtoul0 s = scanDigits 10 s := by
  unfold strtoul0
  split
  · simp at h
  · rfl

theorem zeros_value : ∀ (s : List Nat), (∀ c ∈ s, c = 48) → digitsValue 10 s = 0 := by
  have : ∀ s : List Nat, (∀ c ∈ s, c = 48) → s.foldl (fun v c => v * 10 + digitValue c) 0 = 0 := by
    intro s
    induction s with
    | nil => intro _; rfl
    | cons a s ih =>
      intro h
      rw [List.foldl_cons, h a (by simp)]
      exact ih fun c hc => h c (by simp [hc])
  exact this

theorem last_flag (s : List Nat) : (s.getLastD 0 = 106 ∨ s.getLastD 0 = 74) ↔ s.getLast? ∈ [some 106, some 74] := by
  rw [List.getLastD_eq_getLast?]
  cases s.getLast? with
  | none => simp
  | some x => simp

theorem raw_is : RawNumIs fun _ => numberRaw := by
  intro F big dbl s
  refine ⟨fun ⟨hne, hd, hz⟩ => ?_, fun b ds hr => ?_, fun hp => ?_⟩
  · by_cases h0 : s.headD 0 = 48
    · have hz : ∀ c ∈ s, c = 48 := hz.resolve_left (fun k => k h0)
      have hv := zeros_value s hz
      have hu : strtoul0 s = ⟨0, [], false⟩ := by
        match s, h0, hz with
        | [_], h0, _ => obtain rfl : _ = 48 := h0; rfl
        | _ :: b :: t, h0, hz =>
          obtain rfl : _ = 48 := h0
          have hb : b = 48 := hz b (by simp)
          subst hb
          have : ∀ c ∈ 48 :: t, (decide (c = 48)) = true := fun c hc => by simpa using hz c (by simp [List.mem_cons.1 hc])
          have h2 : (48 :: t).dropWhile (· = 48) = [] := by simpa using List.dropWhile_append_of_pos (l₂ := []) this
          simp only [strtoul0]
          rw [h2]; rfl
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · simp only [numberRaw, h0, hu, hv, ite_true]; rfl
      · rw [hv] at h; exact absurd h (by decide)
    · have hs := scan_all 10 s fun c hc => dec_digit (hd c hc)
      have hu := strtoul0_dec h0
      have h0' : ¬ s.head?.getD 0 = 48 := by simpa using h0
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : digitsValue 10 s < 18446744073709551616 := by omega
        have h2 : digitsValue 10 s ≤ 9223372036854775807 := by omega
        have h3 : digitsValue 10 s < 9223372036854775808 := by omega
        simp [numberRaw, h0', strtol0, hu, hs, h1, h2, h3, toLong]
      · by_cases h1 : digitsValue 10 s < 18446744073709551616
        · have h2 : ¬ digitsValue 10 s ≤ 9223372036854775807 := by omega
          simp [numberRaw, h0', strtol0, hu, hs, h1, h2]
        · simp [numberRaw, h0', strtol0, hu, hs, h1]
  · obtain ⟨m, rfl, hne, hd, hb⟩ := hr
    have hs := scan_all b ds hd
    have hhead : ¬ digitValue (ds.headD 0) ≥ b := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons d ds => have := hd d (by simp); simp only [List.headD_cons]; omega
    have hu : strtoul0 (48 :: m :: ds) = scanDigits b ds := by
      rcases hb with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp only [strtoul0] <;>
        simp <;> intro k <;> exact absurd k (by simpa using hhead)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : digitsValue b ds < 18446744073709551616 := by omega
      have h3 : digitsValue b ds < 9223372036854775808 := by omega
      simp [numberRaw, hu, hs, h1, h3, toLong]
      intro k; omega
    · by_cases h1 : digitsValue b ds < 18446744073709551616
      · have h3 : ¬ digitsValue b ds < 9223372036854775808 := by omega
        have h4 : ((digitsValue b ds : Int) - 18446744073709551616 < 0) := by omega
        simp [numberRaw, hu, hs, h1, h3, toLong, h4]
      · simp [numberRaw, hu, hs, h1]
  · obtain ⟨ds, c, r, rfl, hd, hc⟩ := hp
    have hrest : (if (ds ++ c :: r).headD 0 = 48 then strtoul0 (ds ++ c :: r) else strtol0 (ds ++ c :: r)).rest ≠ [] ∧
        ((ds ++ c :: r).headD 0 = 48 → (strtoul0 (ds ++ c :: r)).value = 0) := by
      by_cases h0 : (ds ++ c :: r).headD 0 = 48
      · rw [ite_eq_left h0]
        cases ds with
        | nil => obtain rfl : c = 48 := h0; exact absurd hc (by decide)
        | cons d ds =>
          obtain rfl : d = 48 := h0
          have key : ∀ e t, ds ++ c :: r = e :: t → e ≠ 120 ∧ e ≠ 88 ∧ e ≠ 111 ∧ e ≠ 79 ∧ e ≠ 98 ∧ e ≠ 66 := by
            intro e t he
            cases ds with
            | nil =>
              obtain ⟨rfl, _⟩ := List.cons.inj he
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              omega
            | cons x ds =>
              obtain ⟨rfl, _⟩ := List.cons.inj he
              have := hd x (by simp); omega
          cases he : ds ++ c :: r with
          | nil => simp at he
          | cons e t =>
            obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key e t he
            have hm : c ∈ (((e :: t).dropWhile (· = 48)).dropWhile fun c => c = 32 || (9 ≤ c && c < 14)) := by
              refine mem_dropWhile_of ?_ (mem_dropWhile_of ?_ (by rw [← he]; simp)) <;>
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hc <;> rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
            rw [List.cons_append, he]
            simp only [strtoul0, k1, k2, k3, k4, k5, k6, decide_false, Bool.or_self, Bool.false_eq_true, ite_false]
            exact ⟨fun k => by rw [k] at hm; simp at hm, fun _ => trivial⟩
      · rw [ite_eq_right h0]
        refine ⟨?_, fun k => absurd k h0⟩
        have hm : c ∈ (ds ++ c :: r).dropWhile fun c => digitValue c < 10 := by
          refine mem_dropWhile_of ?_ (by simp)
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
        have hs : (scanDigits 10 (ds ++ c :: r)).rest ≠ [] := by
          simp only [scanDigits]
          split <;> exact fun k => by simp only at k; rw [k] at hm; simp at hm
        rw [strtol0, strtoul0_dec h0]
        split
        · exact hs
        · exact hs
    obtain ⟨h1, h2⟩ := hrest
    have h3 : ((decide ((ds ++ c :: r).headD 0 = 48) && decide (toLong (if (ds ++ c :: r).headD 0 = 48 then strtoul0 (ds ++ c :: r) else strtol0 (ds ++ c :: r)).value < 0) &&
        !(if (ds ++ c :: r).headD 0 = 48 then strtoul0 (ds ++ c :: r) else strtol0 (ds ++ c :: r)).erange) = true) → False := by
      intro k
      simp only [Bool.and_eq_true, decide_eq_true_eq] at k
      obtain ⟨⟨k1, k2⟩, _⟩ := k
      rw [ite_eq_left k1, h2 k1] at k2
      exact absurd k2 (by decide)
    have hl : (decide ((ds ++ c :: r).getLastD 0 = 106) || decide ((ds ++ c :: r).getLastD 0 = 74)) = true ↔
        (ds ++ c :: r).getLast? ∈ [some 106, some 74] := by
      rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact last_flag _
    refine ⟨fun k => ?_, fun k => ?_⟩
    · simp only [numberRaw]
      rw [ite_eq_right h3, ite_eq_right h1, ite_eq_left (hl.2 k)]
    · simp only [numberRaw]
      rw [ite_eq_right h3, ite_eq_right h1, ite_eq_right (fun e => k (hl.1 e))]

theorem copy_filter : ∀ s : List Nat, parseNumber.copy s = s.filter (· ≠ 95)
  | [] => rfl
  | c :: s => by
    by_cases h : c = 95 <;> simp [parseNumber.copy, h, copy_filter s]

theorem parse_is : ParseNumIs fun _ => parseNumber := by
  intro F big dbl s
  have : parseNumber big dbl s = numberRaw big dbl (s.filter (· ≠ 95)) := by
    simp only [parseNumber, copy_filter]
    by_cases h : 95 ∈ s
    · simp [h]
    · have : s.filter (· ≠ 95) = s := List.filter_eq_self.2 fun c hc => by simpa using fun e : c = 95 => h (e ▸ hc)
      rw [this]; simp
  show NumSpec big dbl _ (parseNumber big dbl s)
  rw [this]; exact raw_is F big dbl _

theorem spec_unique {F : Type} {big : Big} {dbl : Dbl F} {s : List Nat} {a b : Except Exn (Num F)} (h : IsNumber s)
    (ha : NumSpec big dbl s a) (hb : NumSpec big dbl s b) : a = b := by
  rcases h with h | ⟨r, ds, h⟩ | h
  · by_cases hv : digitsValue 10 s < 2 ^ 63
    · rw [(ha.1 h).1 hv, (hb.1 h).1 hv]
    · rw [(ha.1 h).2 (by omega), (hb.1 h).2 (by omega)]
  · by_cases hv : digitsValue r ds < 2 ^ 63
    · rw [(ha.2.1 r ds h).1 hv, (hb.2.1 r ds h).1 hv]
    · rw [(ha.2.1 r ds h).2 (by omega), (hb.2.1 r ds h).2 (by omega)]
  · by_cases hl : s.getLast? ∈ [some 106, some 74]
    · rw [(ha.2.2 h).1 hl, (hb.2.2 h).1 hl]
    · rw [(ha.2.2 h).2 hl, (hb.2.2 h).2 hl]

/-- Wrong: every integer goes through `PyLong_FromString`. -/
def numBig : NumFn := fun _ big dbl s => if (strtoul0 s).rest = [] then (big s).map .int else numberRaw big dbl s
/-- Wrong: a hexadecimal number from `2 ** 63` on turns negative. -/
def numWrap : NumFn := fun _ big dbl s => if (strtoul0 s).rest = [] ∧ s.headD 0 = 48 then .ok (.int (toLong (strtoul0 s).value)) else numberRaw big dbl s
/-- Wrong: `1j` is a `float`. -/
def numReal : NumFn := fun _ big dbl s => match numberRaw big dbl s with
  | .ok (.imag x) => .ok (.float x)
  | r => r
/-- Wrong: a large integer becomes a `float`. -/
def numFloat : NumFn := fun _ big dbl s => if (strtol0 s).erange ∧ (strtol0 s).rest = [] then (dbl true s).map .float else numberRaw big dbl s

def noBig : Big := fun _ => .ok (-1)
def unitDbl : Dbl Unit := fun _ _ => .ok ()
def ofNum : Except Exn (Num Unit) → Option (Num Unit)
  | .ok v => some v
  | .error _ => none

def huge : List Nat := ofS "9223372036854775808"
def hexHuge : List Nat := ofS "0x8000000000000000"

theorem hexHuge_ok : IsRadix hexHuge 16 (ofS "8000000000000000") := ⟨120, by decide, by decide, by decide, .inl ⟨rfl, .inl rfl⟩⟩
theorem huge_ok : IsDec huge := ⟨by decide, by decide, .inl (by decide)⟩
theorem one_ok : IsDec [49] := ⟨by decide, by decide, .inl (by decide)⟩
theorem imag_ok : IsPoint [49, 106] := ⟨[49], 106, [], rfl, by decide, by decide⟩

def NumLaw : Prop :=
  (RawNumIs (fun _ => numberRaw) ∧ (∀ g, RawNumIs g → ∀ F big (dbl : Dbl F) s, IsNumber s → g F big dbl s = numberRaw big dbl s) ∧
    ¬ RawNumIs numBig ∧ ¬ RawNumIs numWrap ∧ ¬ RawNumIs numReal ∧ ¬ RawNumIs numFloat) ∧
  ParseNumIs (fun _ => parseNumber) ∧
  (∀ g, ParseNumIs g → ∀ F big (dbl : Dbl F) s, IsNumber (s.filter (· ≠ 95)) → g F big dbl s = parseNumber big dbl s) ∧
  ¬ ParseNumIs (fun _ => numberRaw) ∧ ¬ ParseNumIs (fun _ big dbl s => numberRaw big dbl (s.takeWhile (· ≠ 95))) ∧
  ¬ ParseNumIs (fun _ big dbl s => numberRaw big dbl (s.map fun c => if c = 95 then 48 else c))

theorem numLaw_proven : NumLaw := by
  refine ⟨⟨raw_is, fun g h F big dbl s hs => spec_unique hs (h F big dbl s) (raw_is F big dbl s), fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩,
    parse_is, fun g h F big dbl s hs => spec_unique hs (h F big dbl s) (parse_is F big dbl s), fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg ofNum (((h Unit noBig unitDbl [49]).1 one_ok).1 (by decide))) (by decide)
  · exact absurd (congrArg ofNum (((h Unit noBig unitDbl hexHuge).2.1 _ _ hexHuge_ok).2 (by decide))) (by decide)
  · exact absurd (congrArg ofNum (((h Unit noBig unitDbl [49, 106]).2.2 imag_ok).1 (by decide))) (by decide)
  · exact absurd (congrArg ofNum (((h Unit noBig unitDbl huge).1 huge_ok).2 (by decide))) (by decide)
  · exact absurd (congrArg ofNum (((h Unit noBig unitDbl [49, 95, 49]).1 ⟨by decide, by decide, .inl (by decide)⟩).1 (by decide))) (by decide)
  · exact absurd (congrArg ofNum (((h Unit noBig unitDbl [49, 95, 49]).1 ⟨by decide, by decide, .inl (by decide)⟩).1 (by decide))) (by decide)
  · exact absurd (congrArg ofNum (((h Unit noBig unitDbl [49, 95, 49]).1 ⟨by decide, by decide, .inl (by decide)⟩).1 (by decide))) (by decide)

/-! ### `_PyPegen_number_token` -/

abbrev NumTokFn := ∀ F : Type, Fill → Raise → RaiseAt → Big → Dbl F → Parser → Option (ConstNode F) × Parser

/-- `_PyPegen_number_token`. The next token is taken if it is a `NUMBER` (2); else the result is `NULL`. For a grammar before 3.6 an
underscore is a `SyntaxError`. Else the node is the constant with the value of `parsenumber`, no kind, and the place of the token. If that
raises, the parser stops, and the exception stays, but a plain `ValueError` (the limit of digits) becomes `SyntaxError` with its text and a
hint, on the lines of the token and at no column (-1). -/
def NumTokIs (f : NumTokFn) : Prop := ∀ F fill raise raiseAt big (dbl : Dbl F) p,
  (∀ q, expectToken fill p 2 = (none, q) → f F fill raise raiseAt big dbl p = (none, q)) ∧
  ∀ i q, expectToken fill p 2 = (some i, q) →
    let t := q.token i
    let s := cstr (t.bytes.getD [])
    let stop : Parser := { q with errorIndicator := 1 }
    (q.featureVersion < 6 ∧ 95 ∈ s → f F fill raise raiseAt big dbl p =
      (none, raise stop "Underscores in numeric literals are only supported in Python 3.6 and greater")) ∧
    (¬ (q.featureVersion < 6 ∧ 95 ∈ s) →
      (∀ v, parseNumber big dbl s = .ok v → f F fill raise raiseAt big dbl p = (some ⟨v, t.lineno, t.col, t.endLineno, t.endCol⟩, q)) ∧
      ∀ e, parseNumber big dbl s = .error e →
        (e.mro.head? = some "ValueError" → f F fill raise raiseAt big dbl p = (none, raiseAt (stop.setErr none) t.lineno (-1) t.endLineno (-1)
          (e.msg ++ " - Consider hexadecimal for huge integer literals to avoid decimal conversion limits."))) ∧
        (e.mro.head? ≠ some "ValueError" → f F fill raise raiseAt big dbl p = (none, stop.setErr (some e))))

theorem numTok_is : NumTokIs fun _ => numberToken := by
  intro F fill raise raiseAt big dbl p
  refine ⟨fun q h => by simp only [numberToken, h], fun i q h => ?_⟩
  intro t s stop
  refine ⟨fun hu => ?_, fun hu => ⟨fun v hv => ?_, fun e he => ⟨fun hc => ?_, fun hc => ?_⟩⟩⟩
  · have hu1 := hu.1
    have hu2 := hu.2
    simp only [s, t] at hu2
    simp [numberToken, h, hu1, hu2, stop, underscoreMsg]
  all_goals
    have hu' : ¬ ((decide (q.featureVersion < 6) && (cstr ((q.token i).bytes.getD [])).contains 95) = true) := by simpa [s, t] using hu
    simp only [numberToken, h]
    rw [ite_eq_right hu']
  · simp only [s, t] at hv; simp only [hv, t]
  · simp only [s, t] at he
    simp only [he]
    rw [ite_eq_left hc]; rfl
  · simp only [s, t] at he
    simp only [he]
    rw [ite_eq_right hc]; rfl

/-- Wrong: underscores in every version. -/
def tokUnder : NumTokFn := fun _ fill _ raiseAt big dbl p => numberToken fill (fun q _ => { q with errorIndicator := 0 }) raiseAt big dbl p
/-- Wrong: every exception becomes the hint. -/
def tokAny : NumTokFn := fun _ fill raise raiseAt big dbl p =>
  numberToken fill raise raiseAt (fun s => (big s).mapError fun e => { e with mro := "ValueError" :: e.mro }) dbl p
/-- Wrong: the hint points to the columns of the token. -/
def tokCols : NumTokFn := fun _ fill raise raiseAt big dbl p =>
  numberToken fill raise (fun q l _ el _ m => raiseAt q l 0 el 0 m) big dbl p
/-- Wrong: the node ends where the token starts. -/
def tokEnd : NumTokFn := fun _ fill raise raiseAt big dbl p =>
  ((numberToken fill raise raiseAt big dbl p).1.map fun n => { n with endCol := n.col }, (numberToken fill raise raiseAt big dbl p).2)

def tokOf (s : List Nat) (fv : Int) : Parser :=
  { tokens := [{ type := 2, bytes := some s, lineno := 1, endLineno := 1, endCol := 3 }], fill := 1, featureVersion := fv }

def NumTokLaw : Prop :=
  NumTokIs (fun _ => numberToken) ∧ (∀ g, NumTokIs g → ∀ F fill raise raiseAt big (dbl : Dbl F) p,
    g F fill raise raiseAt big dbl p = numberToken fill raise raiseAt big dbl p) ∧
  ExpectIs 2 (fun fill p => expectToken fill p 2) ∧ ¬ NumTokIs tokUnder ∧ ¬ NumTokIs tokAny ∧ ¬ NumTokIs tokCols ∧ ¬ NumTokIs tokEnd

theorem numTokLaw_proven : NumTokLaw := by
  let ra : RaiseAt := fun q _ c _ _ _ => { q with level := c }
  let rs : Raise := fun q _ => q
  refine ⟨numTok_is, fun g h F fill raise raiseAt big dbl p => ?_, expect_is 2, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have a := h F fill raise raiseAt big dbl p
    have b := numTok_is F fill raise raiseAt big dbl p
    rcases hr : expectToken fill p 2 with ⟨_ | i, q⟩
    · exact (a.1 q hr).trans (b.1 q hr).symm
    · have a := a.2 i q hr
      have b := b.2 i q hr
      by_cases hu : q.featureVersion < 6 ∧ 95 ∈ cstr ((q.token i).bytes.getD [])
      · exact (a.1 hu).trans (b.1 hu).symm
      · cases hn : parseNumber big dbl (cstr ((q.token i).bytes.getD [])) with
        | ok v => exact ((a.2 hu).1 v hn).trans ((b.2 hu).1 v hn).symm
        | error e =>
          by_cases hc : e.mro.head? = some "ValueError"
          · exact (((a.2 hu).2 e hn).1 hc).trans (((b.2 hu).2 e hn).1 hc).symm
          · exact (((a.2 hu).2 e hn).2 hc).trans (((b.2 hu).2 e hn).2 hc).symm
  · have h := ((h Unit (stop 0) rs ra noBig unitDbl (tokOf [49, 95, 49] 5)).2 0 _ rfl).1 ⟨by decide, by decide⟩
    exact absurd (congrArg (fun r => r.2.errorIndicator) h) (by decide)
  · have h := (((h Unit (stop 0) rs ra (fun _ => .error (mkExn "KeyError" "")) unitDbl (tokOf huge 15)).2 0 _ rfl).2 (by decide)).2 _ rfl
    exact absurd (congrArg (fun r => r.2.level) (h.2 (by decide))) (by decide)
  · have h := (((h Unit (stop 0) rs ra (fun _ => .error (mkExn "ValueError" "")) unitDbl (tokOf huge 15)).2 0 _ rfl).2 (by decide)).2 _ rfl
    exact absurd (congrArg (fun r => r.2.level) (h.1 (by decide))) (by decide)
  · have h := (((h Unit (stop 0) rs ra noBig unitDbl (tokOf [49] 15)).2 0 _ rfl).2 (by decide)).1 (.int 1) rfl
    exact absurd (congrArg (fun r => r.1.map (·.endCol)) h) (by decide)

end PyLean.PyGrammar.Support
