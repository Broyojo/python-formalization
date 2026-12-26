import PyLean.UnicodeObj.FormatParseDoc

/-!
`parse_internal_render_format_spec`, Objects/unicode_formatter.c:386-607, on every string.

`FormatParseDoc.lean` reads the specs the grammar describes. A spec outside the grammar is still
parsed: each option is taken where it stands if it is there, and what is left at the end is the
type (one character, whatever it is) or `Invalid format specifier` (more). Here the fields are cut
that way (`SpecFields.Munch`), every string has such a cut (`munch_total`), and the parser gives the
same documented reading (`docParse`) for it. So `'10<'` is a width and the unknown type `<`, `',5'` is
`Cannot specify ',' with '5'.` and `'.3.4'` is an invalid specifier.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The first character of `X`, if there is one, is none of `cs`. -/
def HeadNot (X : List Nat) (cs : List Nat) : Prop := ∀ c ∈ X.head?, c ∉ cs

/-- No decimal digit (of any script) at the front of `X`. -/
def HeadNotDigit (X : List Nat) : Prop := ∀ c ∈ X.head?, toDecimalDigit c < 0

/-! What is left of the spec after each option, from the last to the first. -/

def SpecFields.afterGrouping (d : SpecFields) : List Nat := precPart d ++ d.tail
def SpecFields.afterWidth (d : SpecFields) : List Nat := d.grouping ++ d.afterGrouping
def SpecFields.afterZero (d : SpecFields) : List Nat := d.width ++ d.afterWidth
def SpecFields.afterAlt (d : SpecFields) : List Nat := (if d.zero then [48] else []) ++ d.afterZero
def SpecFields.afterZ (d : SpecFields) : List Nat := (if d.alt then [35] else []) ++ d.afterAlt
def SpecFields.afterSign (d : SpecFields) : List Nat := (if d.z then [122] else []) ++ d.afterZ
def SpecFields.afterAlign (d : SpecFields) : List Nat := d.sign.toList ++ d.afterSign

/-- A separator field: none, `,`, `_`, or the two together, which is refused. -/
def SepField (g : List Nat) : Prop := g = [] ∨ g = [44] ∨ g = [95] ∨ g = [44, 95] ∨ g = [95, 44]

/-- The separator field ends where it does because no other separator that would join it follows. -/
def SepEnds (g X : List Nat) : Prop :=
  (g = [] → HeadNot X [44, 95]) ∧ (g = [44] → HeadNot X [95]) ∧ (g = [95] → HeadNot X [44])

/-- `d` is a spec cut from left to right, every option taken where it stands if it is there: an
absent option is one whose character does not come next. `tail` is anything that is left. -/
structure SpecFields.Munch (d : SpecFields) : Prop where
  fill : d.fill.isSome → d.align.isSome
  align : ∀ a, d.align = some a → a = 60 ∨ a = 62 ∨ a = 61 ∨ a = 94
  /-- Neither of the next two characters is an alignment when there is none, and the one after an
  alignment without a fill is not (it would make that alignment the fill). -/
  noFill : d.fill = none → ∀ c ∈ d.afterAlign.take (if d.align = none then 2 else 1), c ∉ [60, 62, 61, 94]
  sign : ∀ s, d.sign = some s → s = 43 ∨ s = 45 ∨ s = 32
  noSign : d.sign = none → HeadNot d.afterSign [43, 45, 32]
  noZ : d.z = false → HeadNot d.afterZ [122]
  noAlt : d.alt = false → HeadNot d.afterAlt [35]
  /-- After a written fill the `0` is a digit of the width. -/
  zero : d.zero = true → d.fill = none
  noZero : d.zero = false → d.fill = none → HeadNot d.afterZero [48]
  width : ∀ c ∈ d.width, 0 ≤ toDecimalDigit c
  widthEnds : HeadNotDigit d.afterWidth
  grouping : SepField d.grouping
  groupingEnds : SepEnds d.grouping d.afterGrouping
  noPrecision : d.precision = none → HeadNot d.tail [46]
  precision : ∀ p g, d.precision = some (p, g) →
    (∀ c ∈ p, 0 ≤ toDecimalDigit c) ∧ HeadNotDigit (g ++ d.tail) ∧ SepField g ∧ SepEnds g d.tail

theorem render_munch (d : SpecFields) : renderSpec d = alignPart d.align d.fill ++ d.afterAlign := by
  rw [render_eq]
  simp only [SpecFields.afterAlign, SpecFields.afterSign, SpecFields.afterZ, SpecFields.afterAlt,
    SpecFields.afterZero, SpecFields.afterWidth, SpecFields.afterGrouping, specRest, List.append_assoc]

/-! ## Every string has a cut -/

theorem cut_align (X : List Nat) : ∃ (al fl : Option Nat) (Y : List Nat), alignPart al fl ++ Y = X ∧
    (fl.isSome → al.isSome) ∧ (∀ a, al = some a → a = 60 ∨ a = 62 ∨ a = 61 ∨ a = 94) ∧
    (fl = none → ∀ c ∈ Y.take (if al = none then 2 else 1), c ∉ [60, 62, 61, 94]) := by
  have one : ∀ (c : Nat) (t : List Nat), (∀ a ∈ t.head?, a ∉ [60, 62, 61, 94]) →
      ∃ (al fl : Option Nat) (Y : List Nat), alignPart al fl ++ Y = c :: t ∧
        (fl.isSome → al.isSome) ∧ (∀ a, al = some a → a = 60 ∨ a = 62 ∨ a = 61 ∨ a = 94) ∧
        (fl = none → ∀ c ∈ Y.take (if al = none then 2 else 1), c ∉ [60, 62, 61, 94]) := by
    intro c t ht
    by_cases hc : c ∈ [60, 62, 61, 94]
    · refine ⟨some c, none, t, rfl, by simp, ?_, fun _ => ?_⟩
      · intro a h; cases h; simpa using hc
      · cases t with
        | nil => simp
        | cons b t => simpa using ht b (by simp)
    · refine ⟨none, none, c :: t, rfl, by simp, by simp, fun _ => ?_⟩
      cases t with
      | nil => simpa using hc
      | cons b t =>
        have := ht b (by simp)
        intro x hx
        simp only [if_true, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hc
        · exact this
  match X with
  | [] => exact ⟨none, none, [], rfl, by simp, by simp, by simp⟩
  | [c] => exact one c [] (by simp)
  | c :: a :: t =>
    by_cases ha : a ∈ [60, 62, 61, 94]
    · refine ⟨some a, some c, t, rfl, by simp, ?_, by simp⟩
      intro b h; cases h; simpa using ha
    · exact one c (a :: t) (by simpa using ha)

theorem cut_opt (cs X : List Nat) : ∃ (o : Option Nat) (Y : List Nat), o.toList ++ Y = X ∧
    (∀ s, o = some s → s ∈ cs) ∧ (o = none → HeadNot Y cs) := by
  cases X with
  | nil => exact ⟨none, [], rfl, by simp, fun _ => by simp [HeadNot]⟩
  | cons c t =>
    by_cases h : c ∈ cs
    · exact ⟨some c, t, rfl, by intro s hs; cases hs; exact h, by simp⟩
    · exact ⟨none, c :: t, rfl, by simp, fun _ => by simpa [HeadNot] using h⟩

theorem cut_flag (k : Nat) (X : List Nat) : ∃ (b : Bool) (Y : List Nat), (if b then [k] else []) ++ Y = X ∧
    (b = false → HeadNot Y [k]) := by
  cases X with
  | nil => exact ⟨false, [], rfl, fun _ => by simp [HeadNot]⟩
  | cons c t =>
    by_cases h : c = k
    · exact ⟨true, t, by simp [h], by simp⟩
    · exact ⟨false, c :: t, rfl, fun _ => by simpa [HeadNot] using h⟩

theorem cut_digits : ∀ X : List Nat, ∃ w Y : List Nat, w ++ Y = X ∧ (∀ c ∈ w, 0 ≤ toDecimalDigit c) ∧ HeadNotDigit Y
  | [] => ⟨[], [], rfl, by simp, by simp [HeadNotDigit]⟩
  | c :: t => by
    by_cases h : 0 ≤ toDecimalDigit c
    · obtain ⟨w, Y, h1, h2, h3⟩ := cut_digits t
      refine ⟨c :: w, Y, by simp [h1], ?_, h3⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h
      · exact h2 x hx
    · exact ⟨[], c :: t, rfl, by simp, by simp only [HeadNotDigit, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']; omega⟩

theorem cut_sep (X : List Nat) : ∃ g Y : List Nat, g ++ Y = X ∧ SepField g ∧ SepEnds g Y := by
  have e : ∀ Y, SepEnds [44, 95] Y ∧ SepEnds [95, 44] Y := fun Y => by simp [SepEnds]
  cases X with
  | nil => exact ⟨[], [], rfl, Or.inl rfl, by simp [SepEnds, HeadNot]⟩
  | cons c t =>
    by_cases h1 : c = 44
    · subst h1
      by_cases h : t.head? = some 95
      · obtain ⟨u, rfl⟩ : ∃ u, t = 95 :: u := by cases t <;> simp_all
        exact ⟨[44, 95], u, rfl, by simp [SepField], (e u).1⟩
      · refine ⟨[44], t, rfl, by simp [SepField], by simp, fun _ c hc => ?_, by simp⟩
        rintro hm; simp only [List.mem_singleton] at hm; subst hm; exact h hc
    · by_cases h2 : c = 95
      · subst h2
        by_cases h : t.head? = some 44
        · obtain ⟨u, rfl⟩ : ∃ u, t = 44 :: u := by cases t <;> simp_all
          exact ⟨[95, 44], u, rfl, by simp [SepField], (e u).2⟩
        · refine ⟨[95], t, rfl, by simp [SepField], by simp, by simp, fun _ c hc => ?_⟩
          rintro hm; simp only [List.mem_singleton] at hm; subst hm; exact h hc
      · exact ⟨[], c :: t, rfl, Or.inl rfl, by simp [SepEnds, HeadNot, h1, h2]⟩

theorem cut_prec (X : List Nat) : ∃ (p : Option (List Nat × List Nat)) (Y : List Nat),
    (match p with | none => [] | some (p, g) => 46 :: (p ++ g)) ++ Y = X ∧ (p = none → HeadNot Y [46]) ∧
    ∀ q g, p = some (q, g) → (∀ c ∈ q, 0 ≤ toDecimalDigit c) ∧ HeadNotDigit (g ++ Y) ∧ SepField g ∧ SepEnds g Y := by
  by_cases h : X.head? = some 46
  · obtain ⟨t, rfl⟩ : ∃ t, X = 46 :: t := by cases X <;> simp_all
    obtain ⟨w, Y, rfl, h2, h3⟩ := cut_digits t
    obtain ⟨g, Z, rfl, h5, h6⟩ := cut_sep Y
    refine ⟨some (w, g), Z, by simp, by simp, ?_⟩
    intro q g' hq; cases hq; exact ⟨h2, h3, h5, h6⟩
  · refine ⟨none, X, rfl, fun _ c hc => ?_, by simp⟩
    rintro hm; simp only [List.mem_singleton] at hm; subst hm; exact h hc

/-- Every string is a format spec cut this way. -/
theorem munch_total (spec : Str) : ∃ d : SpecFields, d.Munch ∧ renderSpec d = spec := by
  obtain ⟨al, fl, A, rfl, a1, a2, a3⟩ := cut_align spec
  obtain ⟨sg, B, rfl, b1, b2⟩ := cut_opt [43, 45, 32] A
  obtain ⟨z, C, rfl, c1⟩ := cut_flag 122 B
  obtain ⟨alt, D, rfl, d1⟩ := cut_flag 35 C
  obtain ⟨zr, E, rfl, e1, e2⟩ : ∃ (b : Bool) (Y : List Nat), (if b then [48] else []) ++ Y = D ∧
      (b = true → fl = none) ∧ (b = false → fl = none → HeadNot Y [48]) := by
    cases fl with
    | some c => exact ⟨false, D, rfl, by simp, by simp⟩
    | none =>
      obtain ⟨b, Y, h1, h2⟩ := cut_flag 48 D
      exact ⟨b, Y, h1, fun _ => rfl, fun h _ => h2 h⟩
  obtain ⟨w, F, rfl, f1, f2⟩ := cut_digits E
  obtain ⟨g, G, rfl, g1, g2⟩ := cut_sep F
  obtain ⟨p, T, rfl, p1, p2⟩ := cut_prec G
  exact ⟨⟨fl, al, sg, z, alt, zr, w, g, p, T⟩,
    ⟨a1, a2, a3, by intro s hs; simpa using b1 s hs, b2, c1, d1, e1, e2, f1, f2, g1, g2, p1, p2⟩,
    render_munch _⟩

/-! ## The parser on a cut -/

theorem headIs_not {X : List Nat} {k : Nat} (h : HeadNot X [k]) : headIs X k = false := by
  cases X with
  | nil => rfl
  | cons c t =>
    have := h c (by simp)
    simpa [headIs] using this

theorem align_false {c : Nat} (h : c ∉ [60, 62, 61, 94]) : isAlignmentToken c = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [isAlignmentToken, h]

theorem parseFlags_munch (f : FormatSpec) (sg : Option Nat) (z a : Bool) (Y : List Nat)
    (h1 : ∀ s, sg = some s → s = 43 ∨ s = 45 ∨ s = 32)
    (h2 : sg = none → HeadNot ((if z then [122] else []) ++ ((if a then [35] else []) ++ Y)) [43, 45, 32])
    (h3 : z = false → HeadNot ((if a then [35] else []) ++ Y) [122]) (h4 : a = false → HeadNot Y [35])
    (hz : f.noNeg0 = false) (ha : f.alternate = false) :
    parseFlags f (sg.toList ++ ((if z then [122] else []) ++ ((if a then [35] else []) ++ Y))) =
      ({ f with sign := sg.getD f.sign, noNeg0 := z, alternate := a }, Y) := by
  -- the sign
  have hs : ∀ X : List Nat, (sg = none → HeadNot X [43, 45, 32]) →
      parseFlags f (sg.toList ++ X) =
        (let p : FormatSpec × List Nat := ({ f with sign := sg.getD f.sign }, X)
         let p := if headIs p.2 122 then ({ p.1 with noNeg0 := true }, p.2.tail) else p
         if headIs p.2 35 then ({ p.1 with alternate := true }, p.2.tail) else p) := by
    intro X hX
    unfold parseFlags
    cases sg with
    | some s =>
      have : isSignElement s = true := by rcases h1 s rfl with rfl | rfl | rfl <;> rfl
      simp only [Option.toList_some, List.singleton_append, this, if_true, Option.getD_some]
    | none =>
      cases X with
      | nil => rfl
      | cons c t =>
        have hc := hX rfl c (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
        have : isSignElement c = false := by simp [isSignElement, hc]
        simp only [Option.toList_none, List.nil_append, this, Bool.false_eq_true, if_false, Option.getD_none]
  rw [hs _ h2]
  have e1 : ∀ X : List Nat, headIs (122 :: X) 122 = true := fun _ => rfl
  have e2 : ∀ X : List Nat, headIs (35 :: X) 35 = true := fun _ => rfl
  cases f
  simp only at hz ha
  subst hz ha
  have g3 := fun h => headIs_not (h3 h)
  have g4 := fun h => headIs_not (h4 h)
  clear h1 h2 h3 h4 hs
  cases z <;> cases a <;> simp_all

theorem parseHead_munch (d : SpecFields) (hd : d.Munch) (dt da : Nat) :
    parseHead (renderSpec d) dt da = (headOf d dt da, d.afterZero) := by
  have hF := fun (f : FormatSpec) (h1 : f.noNeg0 = false) (h2 : f.alternate = false) =>
    parseFlags_munch f d.sign d.z d.alt d.afterAlt hd.sign hd.noSign hd.noZ hd.noAlt h1 h2
  have hF' : ∀ f : FormatSpec, f.noNeg0 = false → f.alternate = false → parseFlags f d.afterAlign =
      ({ f with sign := d.sign.getD f.sign, noNeg0 := d.z, alternate := d.alt }, d.afterAlt) := hF
  have hN := hd.noFill
  rw [render_munch]
  generalize hO : d.afterAlign = O at hF' hN
  -- the '0' option
  have h0 : d.fill = none → headIs d.afterAlt 48 = d.zero ∧ (d.zero = true → d.afterAlt.tail = d.afterZero) ∧
      (d.zero = false → d.afterAlt = d.afterZero) := by
    intro hfl
    unfold SpecFields.afterAlt
    cases hz : d.zero with
    | true => simp [headIs]
    | false =>
      have := headIs_not (hd.noZero hz hfl)
      simp [this]
  unfold parseHead headOf
  rcases hal : d.align with _ | a
  · have hfl : d.fill = none := by
      cases h : d.fill with
      | none => rfl
      | some _ => have := hd.fill (by simp [h]); simp [hal] at this
    have hA : parseAlign { align := da, type := dt } O = ({ align := da, type := dt }, false, false, O) := by
      have := hN hfl
      rw [hal] at this
      match O, this with
      | [], _ => rfl
      | [c], h => simp [parseAlign, align_false (h c (by simp))]
      | c :: b :: t, h => simp [parseAlign, align_false (h c (by simp)), align_false (h b (by simp))]
    obtain ⟨h1, h2, h3⟩ := h0 hfl
    simp only [alignPart, hfl, List.nil_append, hA, hF', h1]
    cases hz : d.zero
    · simp [h3 hz]
    · simp [h2 hz]
  · have ha : isAlignmentToken a = true := by
      rcases hd.align a hal with rfl | rfl | rfl | rfl <;> rfl
    rcases hfl : d.fill with _ | c
    · have hA : parseAlign { align := da, type := dt } (a :: O) =
          ({ align := a, type := dt }, true, false, O) := by
        have := hN hfl
        rw [hal] at this
        match O, this with
        | [], _ => simp [parseAlign, ha]
        | c :: t, h => simp [parseAlign, ha, align_false (h c (by simp))]
      obtain ⟨h1, h2, h3⟩ := h0 hfl
      simp only [alignPart, List.singleton_append, hA, hF', h1]
      cases hz : d.zero
      · simp [h3 hz]
      · simp [h2 hz]
    · have hz : d.zero = false := by
        cases h : d.zero with
        | false => rfl
        | true => have := hd.zero h; rw [hfl] at this; cases this
      have hA := parseAlign_fill { align := da, type := dt } c a O ha
      have h3 : d.afterAlt = d.afterZero := by simp [SpecFields.afterAlt, hz]
      simp only [alignPart, List.cons_append, List.nil_append, hA, hF', h3]
      simp

theorem dblOf_sep {g : List Nat} (h : SepField g) : dblOf g = [] := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The width and its separator, unicode_formatter.c:459-490, whatever follows. -/
theorem parseWidth_munch (f : FormatSpec) (hf : f.thousands = 0) (wds G Y : List Nat)
    (hw : ∀ c ∈ wds, 0 ≤ toDecimalDigit c) (hE : HeadNotDigit (G ++ Y)) (hG : SepField G) (hY : SepEnds G Y) :
    parseWidth f (wds ++ (G ++ Y)) =
      (do
        let w ← optDigits wds
        let th ← groupingValue G
        pure ({ f with width := w, thousands := th }, Y)) := by
  unfold parseWidth
  rw [getInteger_val wds (G ++ Y) 0 0 hw hE (by omega) (by rw [ssizeMax_val]; omega)]
  by_cases hov : decVal wds 0 ≤ ssizeMax
  · rw [ite_eq_left hov]
    have hwv : optDigits wds = .ok (if wds.length = 0 then -1 else decVal wds 0) := by
      by_cases he : wds = []
      · subst he; rfl
      · rw [optDigits, ite_eq_right he, specDigitsValue, ite_eq_left hov]
        have : wds.length ≠ 0 := fun h => he (List.eq_nil_of_length_eq_zero h)
        simp [this]
    rw [hwv]
    obtain ⟨y1, y2, y3⟩ := hY
    rcases hG with rfl | rfl | rfl | rfl | rfl
    · have := y1 rfl
      cases Y with
      | nil => simp [headIs, groupingValue, bind, Except.bind, pure, Except.pure, hf]
      | cons c t =>
        have := this c (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
        simp [headIs, groupingValue, bind, Except.bind, pure, Except.pure, this.1, this.2, hf]
    · have := headIs_not (y2 rfl)
      simp [headIs] at this
      simp [headIs, groupingValue, bind, Except.bind, pure, Except.pure, LT_DEFAULT_LOCALE,
        LT_UNDERSCORE_LOCALE, this]
    · have := headIs_not (y3 rfl)
      simp [headIs] at this
      simp [headIs, groupingValue, bind, Except.bind, pure, Except.pure, LT_NO_LOCALE,
        LT_UNDERSCORE_LOCALE, hf, this]
    · simp [headIs, groupingValue, bind, Except.bind, pure, Except.pure, LT_NO_LOCALE,
        LT_DEFAULT_LOCALE, invalidCommaAndUnderscore, bothSeparators]
    · simp [headIs, groupingValue, bind, Except.bind, pure, Except.pure, LT_NO_LOCALE,
        LT_UNDERSCORE_LOCALE, invalidCommaAndUnderscore, bothSeparators, hf]
  · rw [ite_eq_right hov]
    have he : wds ≠ [] := by intro h; subst h; simp [decVal, ssizeMax_val] at hov
    simp [he, optDigits, specDigitsValue, hov, bind, Except.bind]

/-- The precision and its separator, unicode_formatter.c:493-536, whatever follows. -/
theorem parsePrecision_munch (f : FormatSpec) (hf : f.fracThousands = 0) (pd pg T : List Nat)
    (hpd : ∀ c ∈ pd, 0 ≤ toDecimalDigit c) (hE : HeadNotDigit (pg ++ T)) (hG : SepField pg) (hT : SepEnds pg T) :
    parsePrecision f (pd ++ (pg ++ T)) =
      (do
        let pf ← precisionValue (some (pd, pg))
        pure ({ f with precision := pf.1, fracThousands := pf.2 }, T)) := by
  unfold parsePrecision
  rw [getInteger_val pd (pg ++ T) 0 0 hpd hE (by omega) (by rw [ssizeMax_val]; omega)]
  obtain ⟨y1, y2, y3⟩ := hT
  by_cases hov : decVal pd 0 ≤ ssizeMax
  · rw [ite_eq_left hov]
    have hl : pd.length = 0 ↔ pd = [] := List.length_eq_zero_iff
    by_cases he : pd = [] <;>
    rcases hG with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (have h1 := y1 rfl
         cases T with
         | nil => simp [headIs, groupingValue, precisionValue, optDigits, specDigitsValue, hov, hl, he, bind,
             Except.bind, pure, Except.pure, hf, LT_UNDERSCORE_LOCALE]
         | cons c t =>
           have h1 := h1 c (by simp)
           simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
           simp [headIs, groupingValue, precisionValue, optDigits, specDigitsValue, hov, hl, he, bind,
             Except.bind, pure, Except.pure, hf, h1.1, h1.2])
      | (have h1 := headIs_not (y2 rfl)
         simp [headIs] at h1
         simp [headIs, groupingValue, precisionValue, optDigits, specDigitsValue, hov, hl, he, bind,
             Except.bind, pure, Except.pure, LT_DEFAULT_LOCALE, LT_UNDERSCORE_LOCALE, h1])
      | (have h1 := headIs_not (y3 rfl)
         simp [headIs] at h1
         simp [headIs, groupingValue, precisionValue, optDigits, specDigitsValue, hov, hl, he, bind,
             Except.bind, pure, Except.pure, hf, LT_NO_LOCALE, LT_UNDERSCORE_LOCALE, h1])
      | simp [headIs, groupingValue, precisionValue, optDigits, specDigitsValue, hov, he, bind,
             Except.bind, pure, Except.pure, hf, LT_NO_LOCALE, LT_DEFAULT_LOCALE, LT_UNDERSCORE_LOCALE,
             invalidCommaAndUnderscore, bothSeparators]
  · rw [ite_eq_right hov]
    have he : pd ≠ [] := by intro h; subst h; simp [decVal, ssizeMax_val] at hov
    simp [he, precisionValue, optDigits, specDigitsValue, hov, bind, Except.bind]

/-! ## Messages as code points

`PyExc` carries its message as a Lean `String`, which has no lone surrogates, so `parseType` shows one
in the spec as U+FFFD (`toLeanString`). `%U` copies the spec as it is. Here the exception carries code
points, and the parser is written again with it; nothing else in it differs. -/

/-- A raised exception: the class name and the code points of its message. -/
structure CpExc where
  cls : String
  msg : Str
  deriving Repr, DecidableEq

/-- A value, or a raised exception with its message as code points. -/
abbrev PyC (α : Type) := Except CpExc α

instance {α : Type} [DecidableEq α] : DecidableEq (PyC α)
  | .ok a, .ok b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.ok.inj e))
  | .error a, .error b => if h : a = b then .isTrue (h ▸ rfl) else .isFalse (fun e => h (Except.error.inj e))
  | .ok _, .error _ => .isFalse (fun e => nomatch e)
  | .error _, .ok _ => .isFalse (fun e => nomatch e)

/-- An exception whose message has no lone surrogate. -/
def cpOf (e : PyExc) : CpExc := ⟨e.className, lit e.message⟩

/-- The outcome of a step whose messages have no lone surrogate. -/
def liftCp {α : Type} : Py α → PyC α
  | .ok a => .ok a
  | .error e => .error (cpOf e)

/-- `"Invalid format specifier '%U' for object of type '%.200s'"`, unicode_formatter.c:549-551. -/
def invalidSpecifier (spec : Str) (tpName : String) : CpExc :=
  ⟨"ValueError", lit "Invalid format specifier '" ++ spec ++ lit "' for object of type '" ++
    lit (tpNameShown tpName) ++ lit "'"⟩

/-- The type field, unicode_formatter.c:540-560, and the validation. -/
def parseTypeC (typeName : String) (spec : Str) (f : FormatSpec) (rest : List Nat) : PyC FormatSpec :=
  match rest with
  | [] => liftCp (validateSpec f)
  | [t] => liftCp (validateSpec { f with type := t })
  | _ => .error (invalidSpecifier spec typeName)

/-- The rest of `parse_internal_render_format_spec`, unicode_formatter.c:459-607. -/
def parseTailC (typeName : String) (spec : Str) (f : FormatSpec) (rest : List Nat) : PyC FormatSpec := do
  let p ← liftCp (parseWidth f rest)
  let q ← if headIs p.2 46 then liftCp (parsePrecision p.1 p.2.tail) else pure p
  parseTypeC typeName spec q.1 q.2

/-- `parse_internal_render_format_spec`, unicode_formatter.c:386-607. -/
def parseFormatSpecC (typeName : String) (spec : Str) (defaultType defaultAlign : Nat) : PyC FormatSpec :=
  let (f, rest) := parseHead spec defaultType defaultAlign
  parseTailC typeName spec f rest

/-- The documented reading of the fields (`docParse`), with the text of the spec copied into the
message when more than one character is left: a width, separators or a precision that are refused come
first. -/
def docParseC (tpName : String) (d : SpecFields) (dt da : Nat) : PyC FormatSpec := do
  let _ ← liftCp (optDigits (widthDigits d))
  let _ ← liftCp (groupingValue d.grouping)
  let _ ← liftCp (precisionValue d.precision)
  if 1 < (dblOf d.grouping ++ d.tail).length then .error (invalidSpecifier (renderSpec d) tpName)
  else liftCp (docParse tpName d dt da)

theorem toLeanString_append (a b : Str) : toLeanString (a ++ b) = toLeanString a ++ toLeanString b := by
  simp [toLeanString, String.ofList_append]

theorem toLeanString_lit (s : String) : toLeanString (lit s) = s := by
  have h : ∀ l : List Char, (l.map Char.toNat).map
      (fun c => if c.isValidChar then Char.ofNat c else '\uFFFD') = l := by
    intro l
    induction l with
    | nil => rfl
    | cons c t ih =>
      have hc : c.toNat.isValidChar := c.valid
      simp only [List.map_cons, ih, if_pos hc, Char.ofNat_toNat]
  unfold toLeanString lit
  exact (congrArg String.ofList (h s.toList)).trans String.ofList_toList

/-- Outcomes that agree up to the text of a lone surrogate. -/
def SameUpToText {α : Type} (a : Py α) (b : PyC α) : Prop :=
  match a, b with
  | .ok x, .ok y => x = y
  | .error e, .error c => c.cls = e.className ∧ toLeanString c.msg = e.message
  | _, _ => False

theorem sameUpToText_lift {α : Type} (r : Py α) : SameUpToText r (liftCp r) := by
  cases r with
  | ok a => rfl
  | error e => exact ⟨rfl, toLeanString_lit _⟩

theorem parseFormatSpec_same (tn : String) (spec : Str) (dt da : Nat) :
    SameUpToText (parseFormatSpec tn spec dt da) (parseFormatSpecC tn spec dt da) := by
  have hT : ∀ f rest, SameUpToText (parseType tn spec f rest) (parseTypeC tn spec f rest) := by
    intro f rest
    match rest with
    | [] => exact sameUpToText_lift _
    | [t] => exact sameUpToText_lift _
    | a :: b :: t =>
      refine ⟨rfl, ?_⟩
      simp only [invalidSpecifier, toLeanString_append, toLeanString_lit]
      rfl
  unfold parseFormatSpec parseFormatSpecC
  generalize parseHead spec dt da = h
  obtain ⟨f, rest⟩ := h
  simp only [parseTail, parseTailC, bind, Except.bind]
  cases parseWidth f rest with
  | error e => exact sameUpToText_lift (.error e : Py FormatSpec)
  | ok p =>
    simp only [liftCp]
    by_cases h : headIs p.2 46 = true
    · simp only [h, if_true]
      cases parsePrecision p.1 p.2.tail with
      | error e => exact sameUpToText_lift (.error e : Py FormatSpec)
      | ok q => exact hT _ _
    · simp only [h, Bool.false_eq_true, if_false]
      exact hT _ _

theorem parse_munch (tn : String) (d : SpecFields) (dt da : Nat) (hd : d.Munch) :
    parseFormatSpec tn (renderSpec d) dt da = docParse tn d dt da := by
  have hwd : widthDigits d = d.width := by
    have : ¬ (d.zero = true ∧ d.fill.isSome = true) := by
      rintro ⟨h1, h2⟩; rw [hd.zero h1] at h2; cases h2
    simp only [widthDigits, ite_eq_right this, List.nil_append]
  have hdb := dblOf_sep hd.grouping
  have hW := parseWidth_munch (headOf d dt da) rfl d.width d.grouping d.afterGrouping hd.width hd.widthEnds
    hd.grouping hd.groupingEnds
  unfold parseFormatSpec
  rw [parseHead_munch d hd dt da]
  simp only []
  unfold parseTail
  rw [show d.afterZero = d.width ++ (d.grouping ++ d.afterGrouping) from rfl, hW]
  unfold docParse
  rw [hwd, hdb]
  cases hWv : optDigits d.width with
  | error e => simp [bind, Except.bind]
  | ok w =>
    cases hG : groupingValue d.grouping with
    | error e => simp [bind, Except.bind]
    | ok th =>
      simp only [bind, Except.bind, pure, Except.pure]
      rcases hp : d.precision with _ | ⟨pd, pg⟩
      · have hpp : d.afterGrouping = d.tail := by simp [SpecFields.afterGrouping, precPart, hp]
        have hh := headIs_not (hd.noPrecision hp)
        simp only [hpp, List.nil_append, hh, Bool.false_eq_true, if_false, parseType_eq,
          validateSpec_eq, precisionValue]
        simp [headOf, bind, Except.bind, pure, Except.pure, LT_NO_LOCALE]
      · obtain ⟨h1, h2, h3, h4⟩ := hd.precision pd pg hp
        have hpp : d.afterGrouping = 46 :: (pd ++ (pg ++ d.tail)) := by
          simp [SpecFields.afterGrouping, precPart, hp]
        have hP := parsePrecision_munch { headOf d dt da with width := w, thousands := th } rfl pd pg d.tail
          h1 h2 h3 h4
        simp only [hpp, headIs, List.head?_cons, beq_self_eq_true, if_true, List.tail_cons, hP]
        cases hPv : precisionValue (some (pd, pg)) with
        | error e => simp [bind, Except.bind]
        | ok pf =>
          simp only [bind, Except.bind, pure, Except.pure, parseType_eq, validateSpec_eq]
          simp [headOf, bind, Except.bind, pure, Except.pure]

theorem parseTypeC_eq (tn : String) (spec : Str) (f : FormatSpec) (rest : List Nat) :
    parseTypeC tn spec f rest =
      if 1 < rest.length then .error (invalidSpecifier spec tn)
      else liftCp (validateSpec { f with type := rest.headD f.type }) := by
  match rest with
  | [] => simp [parseTypeC]
  | [t] => simp [parseTypeC]
  | a :: b :: t => simp [parseTypeC]

theorem parse_munchC (tn : String) (d : SpecFields) (dt da : Nat) (hd : d.Munch) :
    parseFormatSpecC tn (renderSpec d) dt da = docParseC tn d dt da := by
  have hwd : widthDigits d = d.width := by
    have : ¬ (d.zero = true ∧ d.fill.isSome = true) := by
      rintro ⟨h1, h2⟩; rw [hd.zero h1] at h2; cases h2
    simp only [widthDigits, ite_eq_right this, List.nil_append]
  have hdb := dblOf_sep hd.grouping
  have hW := parseWidth_munch (headOf d dt da) rfl d.width d.grouping d.afterGrouping hd.width hd.widthEnds
    hd.grouping hd.groupingEnds
  unfold parseFormatSpecC
  rw [parseHead_munch d hd dt da]
  simp only []
  unfold parseTailC
  rw [show d.afterZero = d.width ++ (d.grouping ++ d.afterGrouping) from rfl, hW]
  unfold docParseC docParse
  rw [hwd, hdb]
  cases hWv : optDigits d.width with
  | error e => simp [liftCp, bind, Except.bind]
  | ok w =>
    cases hG : groupingValue d.grouping with
    | error e => simp [liftCp, bind, Except.bind]
    | ok th =>
      simp only [liftCp, bind, Except.bind, pure, Except.pure]
      rcases hp : d.precision with _ | ⟨pd, pg⟩
      · have hpp : d.afterGrouping = d.tail := by simp [SpecFields.afterGrouping, precPart, hp]
        have hh := headIs_not (hd.noPrecision hp)
        simp only [liftCp, hpp, List.nil_append, hh, Bool.false_eq_true, if_false, parseTypeC_eq,
          validateSpec_eq, precisionValue]
        by_cases ht : 1 < d.tail.length <;>
          simp [headOf, liftCp, bind, Except.bind, pure, Except.pure, LT_NO_LOCALE, ht]
      · obtain ⟨h1, h2, h3, h4⟩ := hd.precision pd pg hp
        have hpp : d.afterGrouping = 46 :: (pd ++ (pg ++ d.tail)) := by
          simp [SpecFields.afterGrouping, precPart, hp]
        have hP := parsePrecision_munch { headOf d dt da with width := w, thousands := th } rfl pd pg d.tail
          h1 h2 h3 h4
        simp only [liftCp, hpp, headIs, List.head?_cons, beq_self_eq_true, if_true, List.tail_cons, hP]
        cases hPv : precisionValue (some (pd, pg)) with
        | error e => simp [liftCp, bind, Except.bind]
        | ok pf =>
          simp only [liftCp, bind, Except.bind, pure, Except.pure, parseTypeC_eq, validateSpec_eq]
          by_cases ht : 1 < d.tail.length <;>
            simp [headOf, liftCp, bind, Except.bind, pure, Except.pure, ht]

/-- `parse_internal_render_format_spec` on every string: it is cut from left to right as `Munch`
says, one way or another for any string, and the cut is read as the docs say (`docParse`), with the
refusals in their order: a width past `PY_SSIZE_T_MAX`, both separators, a precision past it, both
separators again, no precision after the point, more than one character left, a separator the type
does not take. The message of an invalid specifier has the spec character for character, a lone
surrogate included (`parseFormatSpecC`, whose messages are code points). `parseFormatSpec`, the parser
with `String` messages that the `str`, `int` and `complex` entries use, has the same outcome up to the
text of a lone surrogate. -/
def ParseAll : Prop :=
  (∀ spec : Str, ∃ d : SpecFields, d.Munch ∧ renderSpec d = spec) ∧
  (∀ (tpName : String) (d : SpecFields) (dt da : Nat), d.Munch →
    parseFormatSpecC tpName (renderSpec d) dt da = docParseC tpName d dt da) ∧
  (∀ (tpName : String) (d : SpecFields) (dt da : Nat), d.Munch →
    parseFormatSpec tpName (renderSpec d) dt da = docParse tpName d dt da) ∧
  ∀ (tpName : String) (spec : Str) (dt da : Nat),
    SameUpToText (parseFormatSpec tpName spec dt da) (parseFormatSpecC tpName spec dt da)

theorem parseAll_proven : ParseAll :=
  ⟨munch_total, fun tn d dt da hd => parse_munchC tn d dt da hd, fun tn d dt da hd => parse_munch tn d dt da hd,
    parseFormatSpec_same⟩

end PyLean.UnicodeObj
