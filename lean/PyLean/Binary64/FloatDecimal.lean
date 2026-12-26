import PyLean.Binary64.StrtodParse
import PyLean.Binary64.FloatParse

/-!
`float()` of a string, on every string: `float_from_string_inner` and `PyFloat_FromString`
(floatobject.c:140-227), through `PyOS_string_to_double` and the underscore scan
(pystrtod.c:92-113, :298-331, :344-402) down to `_Py_dg_strtod`.
-/

namespace PyLean.Binary64
open F64

/-- An optional sign and `inf`, `infinity` or `nan`, in any mix of cases. -/
def IsWord (body : List Nat) : Prop :=
  ∃ (sg : Option Bool) (w : List Nat), body = Numeral.signText sg ++ w ∧
    (w.map toLower = lowerInf ∨ w.map toLower = lowerInfinity ∨ w.map toLower = lowerNan)

/-- What `float()` reads: a decimal numeral or a word, with whitespace around it. -/
def IsFloatText (s : List Nat) : Prop :=
  ∃ pre post body, (∀ c ∈ pre, isSpace c = true) ∧ (∀ c ∈ post, isSpace c = true) ∧
    s = pre ++ (body ++ post) ∧ ((∃ n : Numeral, n.Valid ∧ body = n.text) ∨ IsWord body)

/-- Every underscore has a digit right before it and right after it (PEP 515). -/
def UnderscoresOK (s : List Nat) : Prop :=
  ∀ i, at_ s i = 95 → 0 < i ∧ isDigit (at_ s (i - 1)) = true ∧ isDigit (at_ s (i + 1)) = true

namespace DStr
open Dt Bigint

/-! ## Splitting a string into a numeral and the rest -/

theorem sign_split (y : List Nat) : ∃ sg z, y = Numeral.signText sg ++ z ∧ (sg = none → at_ z 0 ≠ 43 ∧ at_ z 0 ≠ 45) := by
  cases y with
  | nil => exact ⟨none, [], rfl, fun _ => (by decide)⟩
  | cons c z =>
    by_cases h : c = 43
    · subst h; exact ⟨some false, z, rfl, fun h => by cases h⟩
    · by_cases h2 : c = 45
      · subst h2; exact ⟨some true, z, rfl, fun h => by cases h⟩
      · exact ⟨none, c :: z, rfl, fun _ => ⟨h, h2⟩⟩

theorem digit_split (u : List Nat) : ∃ I v, u = I ++ v ∧ (∀ c ∈ I, isDigit c = true) ∧ isDigit (at_ v 0) = false := by
  induction u with
  | nil => exact ⟨[], [], rfl, fun c h => (by cases h), by decide⟩
  | cons c cs ih =>
    by_cases hc : isDigit c = true
    · obtain ⟨I, v, h1, h2, h3⟩ := ih
      refine ⟨c :: I, v, by rw [h1]; rfl, fun d hd => ?_, h3⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hc
      · exact h2 d hd
    · exact ⟨[], c :: cs, rfl, fun c h => (by cases h), by simpa [at_] using hc⟩

/-- An exponent, or none. -/
theorem exp_split (x : List Nat) (hx : isDigit (at_ x 0) = false) :
    ∃ ex rest, x = Numeral.expText ex ++ rest ∧ isDigit (at_ rest 0) = false ∧
      (∀ m sg d, ex = some (m, sg, d) → (m = 101 ∨ m = 69) ∧ d ≠ [] ∧ ∀ c ∈ d, isDigit c = true) ∧
      (ex = none → (at_ rest 0 = 101 ∨ at_ rest 0 = 69 →
        isDigit (at_ rest 1) = false ∧ (at_ rest 1 = 43 ∨ at_ rest 1 = 45 → isDigit (at_ rest 2) = false))) := by
  by_cases hm : at_ x 0 = 101 ∨ at_ x 0 = 69
  · cases x with
    | nil => exact absurd hm (by decide)
    | cons m y =>
      have hm : m = 101 ∨ m = 69 := hm
      obtain ⟨sg, z, h1, h2⟩ := sign_split y
      obtain ⟨d, rest, h3, h4, h5⟩ := digit_split z
      by_cases hd : d = []
      · refine ⟨none, m :: y, rfl, hx, fun _ _ _ h => (by cases h), fun _ _ => ?_⟩
        subst hd
        rw [List.nil_append] at h3
        subst h3
        rw [at_cons, at_cons, h1]
        match sg with
        | none => exact ⟨h5, fun h => absurd h (by have := h2 rfl; simp only [Numeral.signText, List.nil_append]; omega)⟩
        | some false => exact ⟨show isDigit 43 = false by decide, fun _ => h5⟩
        | some true => exact ⟨show isDigit 45 = false by decide, fun _ => h5⟩
      · refine ⟨some (m, sg, d), rest, ?_, h5, fun m' sg' d' h => ?_, fun h => by cases h⟩
        · rw [h1, h3]; simp [Numeral.expText]
        · cases h; exact ⟨hm, hd, h4⟩
  · exact ⟨none, x, rfl, hx, fun _ _ _ h => (by cases h), fun _ h => absurd h hm⟩

/-- Every string starts with a numeral, taken as long as possible, or with nothing to convert. -/
theorem decomp (t : List Nat) : (∃ (n : Numeral) (rest : List Nat), n.Valid ∧ n.Stops rest ∧ t = n.text ++ rest) ∨
    ∃ sg u, t = Numeral.signText sg ++ u ∧ (sg = none → at_ u 0 ≠ 43 ∧ at_ u 0 ≠ 45) ∧ isDigit (at_ u 0) = false ∧
      (at_ u 0 = 46 → isDigit (at_ u 1) = false) := by
  obtain ⟨sg, u, h1, h2⟩ := sign_split t
  obtain ⟨I, v, h3, h4, h5⟩ := digit_split u
  by_cases hdot : at_ v 0 = 46
  · obtain ⟨w, rfl⟩ : ∃ w, v = 46 :: w := by
      cases v with
      | nil => exact absurd hdot (by decide)
      | cons c w => exact ⟨w, by rw [show c = 46 from hdot]⟩
    obtain ⟨F, x, g1, g2, g3⟩ := digit_split w
    by_cases hne : I ++ F = []
    · right
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hne
      rw [List.nil_append] at h3 g1
      subst h3; subst g1
      exact ⟨sg, _, h1, h2, h5, fun _ => by rw [at_cons]; exact g3⟩
    · obtain ⟨ex, rest, e1, e2, e3, e4⟩ := exp_split x g3
      left
      refine ⟨⟨sg, I, some F, ex⟩, rest, ⟨fun c hc => ?_, hne, e3⟩, ⟨e2, fun hx => ⟨fun h => (by cases h), e4 hx⟩⟩, ?_⟩
      · exact (List.mem_append.1 hc).elim (h4 c) (g2 c)
      · rw [h1, h3, g1, e1]; simp [Numeral.text, Numeral.fracText]
  · by_cases hne : I = []
    · right
      subst hne
      rw [List.nil_append] at h3
      subst h3
      exact ⟨sg, _, h1, h2, h5, fun h => absurd h hdot⟩
    · obtain ⟨ex, rest, e1, e2, e3, e4⟩ := exp_split v h5
      left
      refine ⟨⟨sg, I, none, ex⟩, rest, ⟨fun c hc => h4 c (by simpa [Numeral.digits] using hc), by simpa [Numeral.digits] using hne, e3⟩,
        ⟨e2, fun hx => ⟨fun _ => ?_, e4 hx⟩⟩, ?_⟩
      · have hx : ex = none := hx
        subst hx
        rw [show v = rest from e1] at hdot; exact hdot
      · rw [h1, h3, e1]; simp [Numeral.text, Numeral.fracText]

/-! ## `_Py_dg_strtod` on every string -/

theorem at_pre (pre t : List Nat) (k : Nat) : at_ (pre ++ t) (pre.length + k) = at_ t k := at_app pre t k

theorem signPart_split {pre u : List Nat} {sg : Option Bool} (h : sg = none → at_ u 0 ≠ 43 ∧ at_ u 0 ≠ 45) :
    signPart (pre ++ (Numeral.signText sg ++ u)) pre.length = (decide (sg = some true), pre.length + (Numeral.signText sg).length) := by
  have h0 := at_pre pre (Numeral.signText sg ++ u) 0
  rw [Nat.add_zero] at h0
  unfold signPart
  rw [h0]
  match sg with
  | none =>
    obtain ⟨a, b⟩ := h rfl
    have b1 : (at_ u 0 == 45) = false := by simpa using b
    have b2 : (at_ u 0 == 43) = false := by simpa using a
    simp [Numeral.signText, b1, b2]
  | some false => rfl
  | some true => rfl

theorem dg_cases (pre t : List Nat) :
    (∃ (n : Numeral) (rest : List Nat) (v : F64) (er : Bool), n.Valid ∧ t = n.text ++ rest ∧
      _Py_dg_strtod (pre ++ t) pre.length = some (v, pre.length + n.text.length, er)) ∨
    _Py_dg_strtod (pre ++ t) pre.length = some (d0, pre.length, false) := by
  rcases decomp t with ⟨n, rest, hv, hs, rfl⟩ | ⟨sg, u, rfl, h2, h3, h4⟩
  · by_cases hl : MAX_DIGITS < n.digits.length - lz n.digits ∨ MAX_DIGITS < (n.frac.getD []).length
    · right; exact strtodRejects_proven.2 n pre rest hv hs hl
    · left
      obtain ⟨p, p1, -, p3, p4, -, -⟩ := (parse_text (pre := pre) hv hs).2 (by omega) (by omega)
      refine ⟨n, rest, if p.sign then (ofRat (parsedValue (pre ++ (n.text ++ rest)) p)).neg
        else ofRat (parsedValue (pre ++ (n.text ++ rest)) p),
        decide (overflowLimit < headValue (pre ++ (n.text ++ rest)) p), hv, rfl, ?_⟩
      unfold _Py_dg_strtod strtodValue
      rw [p1]
      simp only [strtodAbs_ok p4, Option.map_some, p3]
  · right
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

/-! ## `_Py_parse_inf_or_nan` -/

theorem cim_word {s w t : List Nat} {i : Nat} (h : case_insensitive_match s i t = true) (hl : w.length = t.length)
    (hw : ∀ j, j < w.length → at_ s (i + j) = at_ w j) : w.map toLower = t := by
  have h1 := (caseInsensitiveMatch_proven s t i).1 h
  apply List.ext_getElem (by simpa using hl)
  intro j h2 h3
  have h4 := h1 j h3
  rw [hw j (by omega)] at h4
  simp only [at_, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem (show j < w.length by omega),
    Option.getD_some] at h4
  simpa using h4

/-- When `_Py_parse_inf_or_nan` stops at the end of `mid`, `mid` is a word. -/
theorem infnan_inv {pre mid post : List Nat} (hm : mid ≠ [])
    (h : (_Py_parse_inf_or_nan (pre ++ (mid ++ post)) pre.length).2 = pre.length + mid.length) : IsWord mid := by
  have hml := List.length_pos_iff.2 hm
  obtain ⟨sg, w, rfl, h2⟩ := sign_split mid
  have hw : ∀ j, j < w.length → at_ (pre ++ (Numeral.signText sg ++ w ++ post)) (pre.length + (Numeral.signText sg).length + j) = at_ w j := by
    intro j hj
    rw [Nat.add_assoc, at_pre, List.append_assoc, at_app, at_in _ hj]
  have h0 := at_pre pre (Numeral.signText sg ++ w ++ post) 0
  rw [Nat.add_zero, at_in _ hml] at h0
  have hsg : (if at_ (pre ++ (Numeral.signText sg ++ w ++ post)) pre.length == 45 then (true, pre.length + 1)
      else if at_ (pre ++ (Numeral.signText sg ++ w ++ post)) pre.length == 43 then (false, pre.length + 1) else (false, pre.length)) =
      (decide (sg = some true), pre.length + (Numeral.signText sg).length) := by
    rw [h0]
    match sg with
    | none =>
      obtain ⟨a, b⟩ := h2 rfl
      have b1 : (at_ w 0 == 45) = false := by simpa using b
      have b2 : (at_ w 0 == 43) = false := by simpa using a
      simp [Numeral.signText, b1, b2]
    | some false => rfl
    | some true => rfl
  unfold _Py_parse_inf_or_nan at h
  simp only [hsg] at h
  rw [List.length_append] at h
  generalize pre ++ (Numeral.signText sg ++ w ++ post) = s at *
  refine ⟨sg, w, rfl, ?_⟩
  split at h
  · rename_i h3
    dsimp only at h
    split at h
    · rename_i h4
      right; left
      have hl : w.length = 8 := by omega
      refine cim_word (s := s) (i := pre.length + (Numeral.signText sg).length) ?_ hl hw
      rw [caseInsensitiveMatch_proven]
      intro j hj
      have a := (caseInsensitiveMatch_proven _ _ _).1 h3
      have b := (caseInsensitiveMatch_proven _ _ _).1 h4
      have hj : j < 8 := hj
      by_cases h5 : j < 3
      · rw [a j h5]
        rcases j with _ | _ | _ | j
        · rfl
        · rfl
        · rfl
        · omega
      · have := b (j - 3) (by simp; omega)
        rw [show pre.length + (Numeral.signText sg).length + 3 + (j - 3) = pre.length + (Numeral.signText sg).length + j by omega] at this
        rw [this]
        rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega
    · left
      exact cim_word h3 (show w.length = 3 by omega) hw
  · split at h
    · rename_i h3
      right; right
      exact cim_word h3 (show w.length = 3 by dsimp only at h; omega) hw
    · dsimp only at h; rw [List.length_append] at hml; omega

/-- Nothing to match at a digit or a point. -/
theorem infnan_none {pre u : List Nat} {sg : Option Bool} (h : isDigit (at_ u 0) = true ∨ at_ u 0 = 46) :
    _Py_parse_inf_or_nan (pre ++ (Numeral.signText sg ++ u)) pre.length = (dm1, pre.length) := by
  have hu : 46 ≤ at_ u 0 ∧ at_ u 0 ≤ 57 := by
    rcases h with h | h
    · simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h; omega
    · omega
  have hsg := signPart_split (pre := pre) (u := u) (sg := sg) (fun _ => by omega)
  unfold signPart at hsg
  have h1 : at_ (pre ++ (Numeral.signText sg ++ u)) (pre.length + (Numeral.signText sg).length) = at_ u 0 := by
    rw [at_pre]; exact at_app (Numeral.signText sg) u 0
  have low : toLower (at_ u 0) = at_ u 0 := by
    unfold toLower
    have : (decide (65 ≤ at_ u 0) && decide (at_ u 0 ≤ 90)) = false := by simp; omega
    simp [this]
  unfold _Py_parse_inf_or_nan
  simp only [hsg]
  have a1 : (at_ u 0 == 105) = false := by simp; omega
  have a2 : (at_ u 0 == 110) = false := by simp; omega
  simp only [case_insensitive_match, h1, low, a1, a2, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-! ## `float_from_string_inner` -/

theorem scan_all (s : List Nat) (hs : ∀ c ∈ s, isSpace c = true) : ∀ fuel k, k ≤ s.length → s.length - k < fuel →
    float_from_string_inner.scanLimit.go s isSpace s.length fuel k = s.length := by
  intro fuel
  induction fuel with
  | zero => intro k _ h; omega
  | succ f ih =>
    intro k hk hf
    unfold float_from_string_inner.scanLimit.go
    by_cases h : k < s.length
    · simp only [h, decide_true, hs _ (at_mem h), Bool.and_self, ↓reduceIte]
      exact ih (k + 1) (by omega) (by omega)
    · simp only [h, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; omega

theorem trimEnd_ge (s : List Nat) (i0 L : Nat) (hL : i0 + 1 ≤ L)
    (hspace : ∀ i, L ≤ i → i < s.length → isSpace (at_ s i) = true)
    (hstop : isSpace (at_ s (L - 1)) = false) :
    ∀ fuel last, L ≤ last → last ≤ s.length → last - L ≤ fuel →
      float_from_string_inner.trimEnd s i0 fuel last = L := by
  intro fuel
  induction fuel with
  | zero => intro last h1 _ h3; have : last = L := by omega
            subst this; rfl
  | succ f ih =>
    intro last h1 h2 h3
    unfold float_from_string_inner.trimEnd
    by_cases hlast : last = L
    · subst hlast; simp [hstop]
    · have hc : decide (i0 + 1 < last) = true := by simp; omega
      simp only [hc, hspace (last - 1) (by omega) (by omega), Bool.and_self, ↓reduceIte]
      exact ih (last - 1) (by omega) (by omega) (by omega)

theorem space_split (u : List Nat) : ∃ m p, u = m ++ p ∧ (∀ c ∈ p, isSpace c = true) ∧ (m ≠ [] → isSpace (at_ m (m.length - 1)) = false) := by
  induction u with
  | nil => exact ⟨[], [], rfl, fun c h => (by cases h), fun h => absurd rfl h⟩
  | cons c cs ih =>
    obtain ⟨m, p, rfl, h2, h3⟩ := ih
    by_cases hm : m = []
    · subst hm
      by_cases hc : isSpace c = true
      · refine ⟨[], c :: p, rfl, fun d hd => ?_, fun h => absurd rfl h⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hc
        · exact h2 d hd
      · exact ⟨[c], p, rfl, h2, fun _ => by simpa [at_] using hc⟩
    · refine ⟨c :: m, p, rfl, h2, fun _ => ?_⟩
      have := List.length_pos_iff.2 hm
      rw [List.length_cons, show m.length + 1 - 1 = (m.length - 1) + 1 by omega, at_cons]
      exact h3 hm

theorem trim (s : List Nat) : (∀ c ∈ s, isSpace c = true) ∨ ∃ pre mid post, s = pre ++ (mid ++ post) ∧
    (∀ c ∈ pre, isSpace c = true) ∧ (∀ c ∈ post, isSpace c = true) ∧ mid ≠ [] ∧ isSpace (at_ mid 0) = false ∧
    isSpace (at_ mid (mid.length - 1)) = false := by
  induction s with
  | nil => exact Or.inl fun c h => by cases h
  | cons c cs ih =>
    by_cases hc : isSpace c = true
    · rcases ih with h | ⟨pre, mid, post, h1, h2, h3⟩
      · left; intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hc
        · exact h d hd
      · right
        refine ⟨c :: pre, mid, post, by rw [h1]; rfl, fun d hd => ?_, h3⟩
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hc
        · exact h2 d hd
    · right
      obtain ⟨m, p, h1, h2, h3⟩ := space_split (c :: cs)
      have hm : m ≠ [] := by
        rintro rfl
        exact hc (h2 c (by rw [List.nil_append] at h1; rw [← h1]; simp))
      refine ⟨[], m, p, by rw [h1]; rfl, fun c h => (by cases h), h2, hm, ?_, h3 hm⟩
      cases m with
      | nil => exact absurd rfl hm
      | cons a m =>
        rw [List.cons_append] at h1
        injection h1 with h1 _
        subst h1; simpa [at_] using hc

/-- The two whitespace strips, and what is left. -/
theorem inner_mid {pre mid post : List Nat} (h1 : ∀ c ∈ pre, isSpace c = true) (h2 : ∀ c ∈ post, isSpace c = true)
    (h3 : mid ≠ []) (h4 : isSpace (at_ mid 0) = false) (h5 : isSpace (at_ mid (mid.length - 1)) = false) :
    float_from_string_inner (pre ++ (mid ++ post)) (pre ++ (mid ++ post)).length =
      match PyOS_string_to_double (pre ++ (mid ++ post)) pre.length true none with
      | none => .error .modelFuel
      | some (r, e) => if e != pre.length + mid.length then strToFloatError else r := by
  have hml := List.length_pos_iff.2 h3
  have hlen : (pre ++ (mid ++ post)).length = pre.length + (mid.length + post.length) := by simp
  have hmid : ∀ k, k < mid.length → at_ (pre ++ (mid ++ post)) (pre.length + k) = at_ mid k := fun k hk => by
    rw [at_pre, at_in _ hk]
  have hi0 : float_from_string_inner.scanLimit (pre ++ (mid ++ post)) isSpace (pre ++ (mid ++ post)).length 0 = pre.length := by
    refine scanLimit_spaces _ _ _ (by omega) (fun i hi => ?_) ?_
    · rw [at_in _ hi]; exact h1 _ (at_mem hi)
    · have := hmid 0 hml; rw [Nat.add_zero] at this; rw [this]; exact h4
  have hl := trimEnd_ge (pre ++ (mid ++ post)) pre.length (pre.length + mid.length) (by omega) (fun i hi1 hi2 => by
      rw [show i = pre.length + (mid.length + (i - pre.length - mid.length)) by omega, at_pre, at_app]
      exact h2 _ (at_mem (by omega)))
    (by rw [show pre.length + mid.length - 1 = pre.length + (mid.length - 1) by omega, hmid _ (by omega)]; exact h5)
    ((pre ++ (mid ++ post)).length - pre.length) (pre ++ (mid ++ post)).length (by omega) (Nat.le_refl _) (by omega)
  unfold float_from_string_inner
  have hne : (pre.length == (pre ++ (mid ++ post)).length) = false := beq_false_of_ne (by omega)
  simp only [hi0, hne, Bool.false_eq_true, ↓reduceIte, hl]
  split <;> rename_i hq <;> rw [hq]

/-- A string that is not a float raises `ValueError`. -/
theorem inner_reject {s : List Nat} (h : ¬ IsFloatText s) : float_from_string_inner s s.length = strToFloatError := by
  rcases trim s with ha | ⟨pre, mid, post, rfl, h1, h2, h3, h4, h5⟩
  · unfold float_from_string_inner float_from_string_inner.scanLimit
    simp [scan_all s ha (s.length + 1) 0 (by omega) (by omega)]
  · rw [inner_mid h1 h2 h3 h4 h5]
    have hml := List.length_pos_iff.2 h3
    rcases dg_cases pre (mid ++ post) with ⟨n, rest, v, er, hv, ht, hd⟩ | hd
    · by_cases hl : n.text.length = mid.length
      · exact absurd ⟨pre, post, mid, h1, h2, rfl, Or.inl ⟨n, hv, (List.append_inj ht hl.symm).1⟩⟩ h
      · unfold PyOS_string_to_double _PyOS_ascii_strtod
        rw [hd]
        have htl : 0 < n.text.length := by
          have := List.length_pos_iff.2 hv.2.1
          unfold Numeral.digits at this
          unfold Numeral.text
          cases hf : n.frac <;> rw [hf] at this <;> simp [Numeral.fracText] at this ⊢ <;> omega
        have e1 : (pre.length + n.text.length == pre.length) = false := beq_false_of_ne (by omega)
        have e2 : (pre.length + n.text.length != pre.length + mid.length) = true := by simp; omega
        simp [e1, e2]
    · have hw : (_Py_parse_inf_or_nan (pre ++ (mid ++ post)) pre.length).2 ≠ pre.length + mid.length :=
        fun hc => h ⟨pre, post, mid, h1, h2, rfl, Or.inr (infnan_inv h3 hc)⟩
      unfold PyOS_string_to_double _PyOS_ascii_strtod
      rw [hd]
      simp only [beq_self_eq_true, ↓reduceIte]
      generalize _Py_parse_inf_or_nan (pre ++ (mid ++ post)) pre.length = q at *
      obtain ⟨x, e⟩ := q
      have hw' : (e != pre.length + mid.length) = true := by simpa using hw
      by_cases he : e = pre.length
      · subst he; simp [hw']
      · have he' : (e == pre.length) = false := by simpa using he
        simp [he', hw']

theorem digit_nospace {c : Nat} (h : isDigit c = true) : isSpace c = false := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold isSpace; simp; omega

/-- The first and last characters of a numeral are not spaces. -/
theorem text_ends {n : Numeral} (hv : n.Valid) : n.text ≠ [] ∧ isSpace (at_ n.text 0) = false ∧
    isSpace (at_ n.text (n.text.length - 1)) = false := by
  have all : ∀ c ∈ n.text, isSpace c = false := by
    intro c hc
    unfold Numeral.text at hc
    have sgn : ∀ (sg : Option Bool), c ∈ Numeral.signText sg → isSpace c = false := by
      intro sg h
      match sg with
      | none => cases h
      | some false => rw [List.mem_singleton.1 h]; decide
      | some true => rw [List.mem_singleton.1 h]; decide
    rcases List.mem_append.1 hc with hc | hc
    · exact sgn _ hc
    · rcases List.mem_append.1 hc with hc | hc
      · exact digit_nospace (hv.1 c (List.mem_append.2 (Or.inl hc)))
      · rcases List.mem_append.1 hc with hc | hc
        · cases hf : n.frac with
          | none => rw [hf] at hc; cases hc
          | some f =>
            rw [hf] at hc
            rcases List.mem_cons.1 hc with rfl | hc
            · decide
            · exact digit_nospace (hv.1 c (List.mem_append.2 (Or.inr (by rw [hf]; exact hc))))
        · cases hx : n.exp with
          | none => rw [hx] at hc; cases hc
          | some q =>
            obtain ⟨m, sg, x⟩ := q
            rw [hx] at hc
            obtain ⟨g1, -, g3⟩ := hv.2.2 m sg x hx
            rcases List.mem_cons.1 hc with rfl | hc
            · rcases g1 with rfl | rfl <;> decide
            · rcases List.mem_append.1 hc with hc | hc
              · exact sgn _ hc
              · exact digit_nospace (g3 c hc)
  have hne : n.text ≠ [] := by
    have := List.length_pos_iff.2 hv.2.1
    unfold Numeral.digits at this
    apply List.length_pos_iff.1
    unfold Numeral.text
    cases hf : n.frac <;> rw [hf] at this <;> simp [Numeral.fracText] at this ⊢ <;> omega
  have hl := List.length_pos_iff.2 hne
  exact ⟨hne, all _ (at_mem hl), all _ (at_mem (by omega))⟩

theorem space_stops {n : Numeral} {post : List Nat} (h : ∀ c ∈ post, isSpace c = true) : n.Stops post := by
  have h0 : isSpace (at_ post 0) = true ∨ at_ post 0 = 0 := by
    cases post with
    | nil => right; rfl
    | cons c cs => left; exact h c (by simp)
  have h1 : at_ post 0 = 0 ∨ at_ post 0 = 32 ∨ (9 ≤ at_ post 0 ∧ at_ post 0 ≤ 13) := by
    rcases h0 with h0 | h0
    · unfold isSpace at h0; simp at h0; omega
    · left; exact h0
  refine ⟨?_, fun _ => ⟨fun _ => by omega, fun hc => by omega⟩⟩
  unfold isDigit; simp; omega

/-- A numeral between spaces. -/
theorem inner_numeral {n : Numeral} {pre post : List Nat} (hv : n.Valid) (h1 : ∀ c ∈ pre, isSpace c = true)
    (h2 : ∀ c ∈ post, isSpace c = true) (hl : n.digits.length - lz n.digits ≤ MAX_DIGITS)
    (h : (n.frac.getD []).length ≤ MAX_DIGITS) :
    float_from_string_inner (pre ++ (n.text ++ post)) (pre ++ (n.text ++ post)).length =
      .ok (if n.sign = some true then n.readMag.neg else n.readMag) := by
  obtain ⟨t1, t2, t3⟩ := text_ends hv
  rw [inner_mid h1 h2 t1 t2 t3]
  obtain ⟨⟨er, hd, -, -⟩, -⟩ := strtodNumeral_proven n pre post hv (space_stops h2) hl h
  have htl := List.length_pos_iff.2 t1
  have e1 : (pre.length + n.text.length == pre.length) = false := beq_false_of_ne (by omega)
  unfold PyOS_string_to_double _PyOS_ascii_strtod
  rw [hd]
  simp [e1]

/-- A numeral with too many digits. -/
theorem inner_long {n : Numeral} {pre post : List Nat} (hv : n.Valid) (h1 : ∀ c ∈ pre, isSpace c = true)
    (h2 : ∀ c ∈ post, isSpace c = true)
    (h : MAX_DIGITS < n.digits.length - lz n.digits ∨ MAX_DIGITS < (n.frac.getD []).length) :
    float_from_string_inner (pre ++ (n.text ++ post)) (pre ++ (n.text ++ post)).length = strToFloatError := by
  obtain ⟨t1, t2, t3⟩ := text_ends hv
  rw [inner_mid h1 h2 t1 t2 t3]
  have hd := strtodRejects_proven.2 n pre post hv (space_stops h2) h
  have htl := List.length_pos_iff.2 t1
  have hi : _Py_parse_inf_or_nan (pre ++ (n.text ++ post)) pre.length = (dm1, pre.length) := by
    have : n.text ++ post = Numeral.signText n.sign ++ (n.int ++ (Numeral.fracText n.frac ++ (Numeral.expText n.exp ++ post))) := by
      unfold Numeral.text; simp only [List.append_assoc]
    rw [this]
    refine infnan_none ?_
    cases hi : n.int with
    | cons c cs => left; exact hv.1 c (List.mem_append.2 (Or.inl (by rw [hi]; simp)))
    | nil =>
      cases hf : n.frac with
      | none => exact absurd (show n.digits = [] by unfold Numeral.digits; rw [hi, hf]; rfl) hv.2.1
      | some f => right; rfl
  have e2 : (pre.length != pre.length + n.text.length) = true := by simp; omega
  unfold PyOS_string_to_double _PyOS_ascii_strtod
  rw [hd]
  simp only [beq_self_eq_true, ↓reduceIte, hi]
  simp [e2]

/-! ## Underscores -/

theorem fs_plain {s : List Nat} (h : 95 ∉ s) : PyFloat_FromString (.bytes s) = float_from_string_inner s s.length :=
  no_underscore s (fun c hc e => h (e ▸ hc))

/-- What the scan checks after the character `prev`. -/
def Placed (prev : Nat) (s : List Nat) : Prop := ∀ j, j < s.length →
  (at_ (prev :: s) (j + 1) = 95 → isDigit (at_ (prev :: s) j) = true) ∧
  (at_ (prev :: s) j = 95 → isDigit (at_ (prev :: s) (j + 1)) = true)

theorem placed_cons (prev c : Nat) (cs : List Nat) : Placed prev (c :: cs) ↔
    ((c = 95 → isDigit prev = true) ∧ (prev = 95 → isDigit c = true)) ∧ Placed c cs := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun j hj => ?_⟩
    have := h (j + 1) (by simpa using hj)
    simpa only [at_cons] using this
  · rintro ⟨h1, h2⟩ j hj
    cases j with
    | zero => exact h1
    | succ j =>
      have := h2 j (by simpa using hj)
      simpa only [at_cons] using this

theorem scan_us : ∀ (s : List Nat) (prev i : Nat) (acc : List Nat), 0 ∉ s →
    (Placed prev s → underscoreScan s prev i acc =
      some (acc.reverse ++ s.filter (· != 95), i + s.length, at_ (prev :: s) s.length)) ∧
    (¬ Placed prev s → underscoreScan s prev i acc = none) := by
  intro s
  induction s with
  | nil =>
    intro prev i acc _
    exact ⟨fun _ => by simp [underscoreScan, at_], fun h => absurd (fun j hj => by cases hj) h⟩
  | cons c cs ih =>
    intro prev i acc h0
    have hc0 : (c == 0) = false := by simp at h0 ⊢; omega
    have h0' : 0 ∉ cs := fun h => h0 (by simp [h])
    rw [placed_cons]
    unfold underscoreScan
    simp only [hc0, Bool.false_eq_true, ↓reduceIte]
    by_cases h95 : c = 95
    · subst h95
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hp : isDigit prev = true
      · have hp95 : prev ≠ 95 := by rintro rfl; exact absurd hp (by decide)
        obtain ⟨i1, i2⟩ := ih 95 (i + 1) acc h0'
        simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨fun h => ?_, fun h => i2 fun hc => h ⟨⟨fun _ => by first | rfl | trivial, fun h => absurd h hp95⟩, hc⟩⟩
        rw [i1 h.2]; simp [at_cons]; omega
      · have hp' : isDigit prev = false := by simpa using hp
        simp only [hp', Bool.not_false, ↓reduceIte]
        exact ⟨fun h => absurd (h.1.1 (by first | rfl | trivial)) (by simp), fun _ => trivial⟩
    · have h95' : (c == 95) = false := by simpa using h95
      simp only [h95', Bool.false_eq_true, ↓reduceIte]
      obtain ⟨i1, i2⟩ := ih c (i + 1) (c :: acc) h0'
      by_cases hb : prev = 95 ∧ isDigit c = false
      · have : (prev == 95 && !isDigit c) = true := by simp [hb.1, hb.2]
        simp only [this, ↓reduceIte]
        exact ⟨fun h => absurd (h.1.2 hb.1) (by simp [hb.2]), fun _ => trivial⟩
      · have : (prev == 95 && !isDigit c) = false := by
          cases h1 : isDigit c
          · have : prev ≠ 95 := fun h => hb ⟨h, h1⟩
            simp [this]
          · simp
        simp only [this, Bool.false_eq_true, ↓reduceIte]
        have hd : prev = 95 → isDigit c = true := fun h => by
          cases h1 : isDigit c
          · exact absurd ⟨h, h1⟩ hb
          · rfl
        refine ⟨fun h => ?_, fun h => i2 fun hc => h ⟨⟨fun h => absurd h h95, hd⟩, hc⟩⟩
        rw [i1 h.2]; simp [at_cons, h95]; omega

theorem ok_iff (s : List Nat) : UnderscoresOK s ↔ Placed 0 s ∧ at_ (0 :: s) s.length ≠ 95 := by
  constructor
  · intro h
    refine ⟨fun j hj => ⟨fun h1 => ?_, fun h1 => ?_⟩, fun h1 => ?_⟩
    · rw [at_cons] at h1
      obtain ⟨g1, g2, -⟩ := h j h1
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      rw [at_cons]; exact g2
    · cases j with
      | zero => exact absurd (show (0 : Nat) = 95 from h1) (by decide)
      | succ k =>
        rw [at_cons] at h1 ⊢
        exact (h k h1).2.2
    · cases hs : s.length with
      | zero => rw [hs] at h1; exact absurd (show (0 : Nat) = 95 from h1) (by decide)
      | succ k =>
        rw [hs, at_cons] at h1
        have := (h k h1).2.2
        rw [at_big (by omega)] at this
        exact absurd this (by decide)
  · rintro ⟨h1, h2⟩ i hi
    have hlt : i < s.length := by
      apply Nat.not_le.1; intro hc
      rw [at_big hc] at hi; exact absurd hi (by decide)
    have h3 := (h1 i hlt).1 (by rw [at_cons]; exact hi)
    have hpos : 0 < i := by
      apply Nat.pos_of_ne_zero; rintro rfl; exact absurd (show isDigit 0 = true from h3) (by decide)
    refine ⟨hpos, ?_, ?_⟩
    · rw [show i = (i - 1) + 1 by omega, at_cons] at h3; exact h3
    · by_cases h4 : i + 1 < s.length
      · have := (h1 (i + 1) h4).2 (by rw [at_cons]; exact hi)
        rwa [at_cons] at this
      · exfalso; apply h2
        rw [show s.length = i + 1 by omega, at_cons]; exact hi

/-- No character of a float is a NUL, an underscore, a question mark or a DEL. -/
theorem floatText_no {s : List Nat} (h : IsFloatText s) : ∀ c, c = 0 ∨ c = 95 ∨ c = 63 ∨ c = 127 → c ∉ s := by
  obtain ⟨pre, post, body, h1, h2, rfl, h3⟩ := h
  have key : ∀ c, c = 0 ∨ c = 95 ∨ c = 63 ∨ c = 127 → c ∉ pre ++ (body ++ post) := by
    intro c hc hm
    have hsp : isSpace c = false := by rcases hc with rfl | rfl | rfl | rfl <;> decide
    have hdg : isDigit c = false := by rcases hc with rfl | rfl | rfl | rfl <;> decide
    have sgn : ∀ sg : Option Bool, c ∉ Numeral.signText sg := by
      intro sg h
      match sg with
      | none => cases h
      | some false => have := List.mem_singleton.1 h; omega
      | some true => have := List.mem_singleton.1 h; omega
    rcases List.mem_append.1 hm with hm | hm
    · rw [h1 c hm] at hsp; cases hsp
    · rcases List.mem_append.1 hm with hm | hm
      · rcases h3 with ⟨n, hv, rfl⟩ | ⟨sg, w, rfl, hw⟩
        · unfold Numeral.text at hm
          rcases List.mem_append.1 hm with hm | hm
          · exact sgn _ hm
          · rcases List.mem_append.1 hm with hm | hm
            · rw [hv.1 c (List.mem_append.2 (Or.inl hm))] at hdg; cases hdg
            · rcases List.mem_append.1 hm with hm | hm
              · cases hf : n.frac with
                | none => rw [hf] at hm; cases hm
                | some f =>
                  rw [hf] at hm
                  rcases List.mem_cons.1 hm with h | hm
                  · omega
                  · rw [hv.1 c (List.mem_append.2 (Or.inr (by rw [hf]; exact hm)))] at hdg; cases hdg
              · cases hx : n.exp with
                | none => rw [hx] at hm; cases hm
                | some q =>
                  obtain ⟨m, sg, x⟩ := q
                  rw [hx] at hm
                  obtain ⟨g1, -, g3⟩ := hv.2.2 m sg x hx
                  rcases List.mem_cons.1 hm with h | hm
                  · omega
                  · rcases List.mem_append.1 hm with hm | hm
                    · exact sgn _ hm
                    · rw [g3 c hm] at hdg; cases hdg
        · rcases List.mem_append.1 hm with hm | hm
          · exact sgn _ hm
          · have h5 : toLower c ∈ w.map toLower := List.mem_map_of_mem hm
            have h6 : toLower c = c := by rcases hc with rfl | rfl | rfl | rfl <;> decide
            rw [h6] at h5
            rcases hw with hw | hw | hw <;> rw [hw] at h5 <;>
              simp [lowerInf, lowerInfinity, lowerNan] at h5 <;> omega
      · rw [h2 c hm] at hsp; cases hsp
  exact key

theorem floatText_chars {s : List Nat} (h : IsFloatText s) : 0 ∉ s ∧ 95 ∉ s :=
  ⟨floatText_no h 0 (Or.inl rfl), floatText_no h 95 (Or.inr (Or.inl rfl))⟩

theorem fs_nul {s : List Nat} (h : 0 ∈ s) : PyFloat_FromString (.bytes s) = strToFloatError := by
  unfold PyFloat_FromString _Py_string_to_number_with_underscores
  dsimp only
  have hin : float_from_string_inner s s.length = strToFloatError := inner_reject fun hc => (floatText_chars hc).1 h
  split
  · exact hin
  · split
    · rfl
    · rename_i dup stop prev hsc
      -- the scan stopped at the NUL
      have hst : ∀ (s : List Nat) (prev i : Nat) (acc dup : List Nat) (st p : Nat), 0 ∈ s →
          underscoreScan s prev i acc = some (dup, st, p) → st < i + s.length := by
        intro s
        induction s with
        | nil => intro prev i acc dup st p h0 _; cases h0
        | cons c cs ih =>
          intro prev i acc dup st p h0 hs
          unfold underscoreScan at hs
          by_cases hc : c = 0
          · subst hc
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hs
            rw [List.length_cons]; omega
          · have hc' : (c == 0) = false := by simpa using hc
            have h0' : 0 ∈ cs := by
              rcases List.mem_cons.1 h0 with h | h
              · exact absurd h.symm hc
              · exact h
            simp only [hc', Bool.false_eq_true, ↓reduceIte] at hs
            rw [List.length_cons]
            split at hs
            · split at hs
              · cases hs
              · have := ih _ _ _ _ _ _ h0' hs; omega
            · split at hs
              · cases hs
              · have := ih _ _ _ _ _ _ h0' hs; omega
      have := hst s 0 0 [] dup stop prev h hsc
      have h1 : (stop != s.length) = true := by simp; omega
      simp only [h1, ↓reduceIte]
      split <;> rfl

theorem fs_under {s : List Nat} (h : 95 ∈ s) (h0 : 0 ∉ s) :
    (UnderscoresOK s → PyFloat_FromString (.bytes s) = PyFloat_FromString (.bytes (s.filter (· != 95)))) ∧
    (¬ UnderscoresOK s → PyFloat_FromString (.bytes s) = strToFloatError) := by
  have ht : s.takeWhile (· != 0) = s := by
    have : ∀ l : List Nat, 0 ∉ l → l.takeWhile (· != 0) = l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons c cs ih =>
        intro hl
        have hc : (c != 0) = true := by simp at hl ⊢; omega
        rw [List.takeWhile_cons, hc]
        simp only [↓reduceIte]
        rw [ih fun h => hl (by simp [h])]
    exact this s h0
  have hcon : (s.takeWhile (· != 0)).contains 95 = true := by rw [ht]; simpa using h
  obtain ⟨u1, u2⟩ := scan_us s 0 0 [] h0
  have hf : 95 ∉ s.filter (· != 95) := by simp
  rw [fs_plain hf, ok_iff]
  unfold PyFloat_FromString _Py_string_to_number_with_underscores
  dsimp only
  simp only [hcon, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  constructor
  · rintro ⟨g1, g2⟩
    rw [u1 g1]
    have g2' : (at_ (0 :: s) s.length == 95) = false := by simpa using g2
    simp only [g2', Bool.false_eq_true, ↓reduceIte, Nat.zero_add, bne_self_eq_false, List.reverse_nil, List.nil_append]
  · intro g
    by_cases g1 : Placed 0 s
    · rw [u1 g1]
      have g2 : at_ (0 :: s) s.length = 95 := Classical.not_not.1 fun hc => g ⟨g1, hc⟩
      simp only [g2, beq_self_eq_true, ↓reduceIte]; rfl
    · rw [u2 g1]; rfl

end DStr

open DStr

/-- `float()` on every byte string (a `str` goes through the digit and space transform first,
`FromStringStr`).

* A decimal numeral with whitespace around it (`Numeral`: an optional sign, digits, an optional
  point and digits, an optional exponent) gives `readMag` with its sign: `-0.0` for `'-0'` and
  `'-1e-400'`, an infinity for `'1e400'`, no exception. That is for every numeral with at most
  `MAX_DIGITS = 10 ** 9` digits after its leading zeros and at most as many after its point, the
  test of dtoa.c:1462; past either bound it is `ValueError`.
* `readMag` is the double nearest the exact value, ties to even, for every exponent below `10 ** 9`
  in absolute value, and for every exponent when both digit counts are 400 below `MAX_DIGITS`. In
  the rest dtoa.c:1503-1508 clips the exponent, and the result is a zero for a negative exponent
  and an infinity for a positive one (a zero if every digit is `0`), whatever the exact value is.
* A string without an underscore that is neither a numeral nor `[sign] inf`, `infinity` or `nan`,
  with whitespace around it, is `ValueError`: `''`, `'1x'`, `'1 2'`, `'.'`, `'1e'`, `'1e+'`, `'+-1'`,
  `b'1\0'`. (`FromStringInfNan` gives the values of the words.)
* A string whose underscores all stand between two digits converts as the string without them
  does, and any other string with an underscore is `ValueError`: `'1__0'`, `'_1'`, `'1_'`, `'1_.5'`.
* A NUL anywhere is `ValueError`. -/
def FromStringNumeral : Prop :=
  (∀ (n : Numeral) (pre post : List Nat), n.Valid → (∀ c ∈ pre, isSpace c = true) →
    (∀ c ∈ post, isSpace c = true) →
    (n.digits.length - lz n.digits ≤ MAX_DIGITS → (n.frac.getD []).length ≤ MAX_DIGITS →
      PyFloat_FromString (.bytes (pre ++ (n.text ++ post))) =
        .ok (if n.sign = some true then n.readMag.neg else n.readMag)) ∧
    (MAX_DIGITS < n.digits.length - lz n.digits ∨ MAX_DIGITS < (n.frac.getD []).length →
      PyFloat_FromString (.bytes (pre ++ (n.text ++ post))) = strToFloatError)) ∧
  (∀ n : Numeral, n.Valid → (n.expVal.natAbs < 1000000000 ∨
      (n.digits.length - lz n.digits + 400 ≤ MAX_DIGITS ∧ (n.frac.getD []).length + 400 ≤ MAX_DIGITS)) →
    n.readMag = ofRat n.absVal) ∧
  (∀ s : List Nat, 95 ∉ s → ¬ IsFloatText s → PyFloat_FromString (.bytes s) = strToFloatError) ∧
  (∀ s : List Nat, 95 ∈ s → UnderscoresOK s →
    PyFloat_FromString (.bytes s) = PyFloat_FromString (.bytes (s.filter (· != 95)))) ∧
  (∀ s : List Nat, 95 ∈ s → ¬ UnderscoresOK s → PyFloat_FromString (.bytes s) = strToFloatError) ∧
  (∀ s : List Nat, 0 ∈ s → PyFloat_FromString (.bytes s) = strToFloatError)

theorem fromStringNumeral_proven : FromStringNumeral := by
  refine ⟨fun n pre post hv h1 h2 => ?_, fun n hv h => (read_exact hv h).1, fun s h h2 => ?_,
    fun s h h2 => ?_, fun s h h2 => ?_, fun s h => fs_nul h⟩
  · have := (floatText_chars ⟨pre, post, n.text, h1, h2, rfl, Or.inl ⟨n, hv, rfl⟩⟩).2
    rw [fs_plain this]
    exact ⟨fun hl h => inner_numeral hv h1 h2 hl h, fun h => inner_long hv h1 h2 h⟩
  · rw [fs_plain h]; exact inner_reject h2
  · by_cases h0 : 0 ∈ s
    · rw [fs_nul h0, fs_nul (by simpa using h0)]
    · exact (fs_under h h0).1 h2
  · by_cases h0 : 0 ∈ s
    · exact fs_nul h0
    · exact (fs_under h h0).2 h2

end PyLean.Binary64
