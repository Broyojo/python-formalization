import PyLean.UnicodeObj.FormatFloatDoc

/-!
`GroupGenerator_next` (unicode_formatter.c:32-51) as `_PyUnicode_InsertThousandsGrouping`
(:135-243) and `InsertThousandsGrouping_fill` (:57-108) use it, for every grouping string.

The specification is the meaning C gives the `grouping` member of `struct lconv` (C11 7.11.2.1,
POSIX `localeconv`): each byte is the number of digits in the next group, counting from the decimal
point; `CHAR_MAX` means no further grouping; the terminating NUL means the last size is repeated for
the rest. `docGroupR` writes that out by recursion on the string, without the generator's state.
Two corner cases are CPython's, both stated with the source: a NUL with no size before it (an empty
grouping, the C locale's) groups nothing, as `previous` starts at 0 (:26); and `char` is signed on
the platform modelled (x86-64), so a byte from 128 up is a negative size, which ends grouping like
`CHAR_MAX` (`while ((len = ...) > 0)`, :193). The fixed groupings of `,` and `_` are the strings
`"\3"` and `"\4"` (:1059-1063), and `no_grouping` is `{CHAR_MAX}` (:1014).

`min_width` is the documented zero padding: the fewest leading zeros that make the grouped digits at
least `min_width` long.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- The digits `D` (most significant first) grouped from the right as the grouping string `gr`
says, with `sep` between groups. `last` is the size the string had before (0: none). -/
def docGroupR : List Nat → Nat → Str → Str → Str
  | [], last, sep, D => groupFR last sep D
  | b :: gs, last, sep, D =>
    if b = 0 then groupFR last sep D
    else if 127 ≤ b then D
    else if D.length ≤ b then D
    else docGroupR gs b sep (D.take (D.length - b)) ++ sep ++ D.drop (D.length - b)

/-- The same grouping counted from the left, as the fraction is grouped from the decimal point. -/
def docGroupL : List Nat → Nat → Str → Str → Str
  | [], last, sep, D => groupFL last sep D
  | b :: gs, last, sep, D =>
    if b = 0 then groupFL last sep D
    else if 127 ≤ b then D
    else if D.length ≤ b then D
    else D.take b ++ sep ++ docGroupL gs b sep (D.drop b)

/-! ## The generator, one call at a time -/

theorem groupNext_cases (gr : List Nat) (i prev : Nat) :
    (gr[i]? = none ∧ groupNext gr i prev = (prev, i, prev)) ∨
    (gr[i]? = some 0 ∧ groupNext gr i prev = (prev, i, prev)) ∨
    (gr[i]? = some 127 ∧ groupNext gr i prev = (0, i, prev)) ∨
    (∃ ch, gr[i]? = some ch ∧ ch ≠ 0 ∧ ch < 127 ∧ groupNext gr i prev = (ch, i + 1, ch)) ∨
    (∃ ch, gr[i]? = some ch ∧ 128 ≤ ch ∧ groupNext gr i prev = (0, i + 1, ch)) := by
  unfold groupNext
  split
  · rename_i h; exact Or.inl ⟨h, rfl⟩
  · rename_i h; exact Or.inr (Or.inl ⟨h, rfl⟩)
  · rename_i h; exact Or.inr (Or.inr (Or.inl ⟨h, rfl⟩))
  · rename_i ch h1 h2 h3
    by_cases hc : ch < 128
    · rw [if_pos hc]
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ch, h3, h1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hc) h2, rfl⟩)))
    · rw [if_neg hc]
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨ch, h3, by omega, rfl⟩)))

theorem drop_some {gr : List Nat} {i x : Nat} (h : gr[i]? = some x) : gr.drop i = x :: gr.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.drop_eq_getElem_cons hi, hx]

theorem drop_none {gr : List Nat} {i : Nat} (h : gr[i]? = none) : gr.drop i = [] :=
  List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 h)

/-- `groupFR` peeled once. -/
theorem groupFR_step (g : Nat) (sep D : Str) (hg : 0 < g) :
    groupFR g sep D = if D.length ≤ g then D
      else groupFR g sep (D.take (D.length - g)) ++ sep ++ D.drop (D.length - g) := by
  by_cases h : D.length ≤ g
  · rw [if_pos h, groupFR_short h]
  · rw [if_neg h, groupFR_split hg (by omega)]

theorem groupFL_step (g : Nat) (sep D : Str) (hg : 0 < g) :
    groupFL g sep D = if D.length ≤ g then D else D.take g ++ sep ++ groupFL g sep (D.drop g) := by
  by_cases h : D.length ≤ g
  · rw [if_pos h, groupFL_short h]
  · rw [if_neg h, groupFL_split hg (by omega)]

/-- What one call of the generator means for the grouping still to come: none (length 0), or a
group of `len0` digits and then the grouping from the generator's new state. -/
theorem docR_step (gr : List Nat) (sep : Str) (i prev : Nat) (hp : prev < 127) (len0 i' prev' : Nat)
    (hN : groupNext gr i prev = (len0, i', prev')) :
    (len0 = 0 → ∀ D, docGroupR (gr.drop i) prev sep D = D) ∧
    (0 < len0 → len0 < 127 ∧ prev' < 127 ∧ ∀ D, docGroupR (gr.drop i) prev sep D =
      if D.length ≤ len0 then D
      else docGroupR (gr.drop i') prev' sep (D.take (D.length - len0)) ++ sep ++ D.drop (D.length - len0)) := by
  rcases groupNext_cases gr i prev with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨ch, h1, h0, hlt, h2⟩ |
      ⟨ch, h1, hge, h2⟩
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    have hd : ∀ D, docGroupR (gr.drop i) prev sep D = groupFR prev sep D := by
      intro D; simp only [drop_none h1, docGroupR]
    refine ⟨fun h D => by rw [hd D, h, groupFR_zero], fun h => ⟨hp, hp, fun D => ?_⟩⟩
    rw [hd D, hd (D.take (D.length - prev)), groupFR_step prev sep D h]
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    have hd : ∀ D, docGroupR (gr.drop i) prev sep D = groupFR prev sep D := by
      intro D; rw [drop_some h1]; simp [docGroupR]
    refine ⟨fun h D => by rw [hd D, h, groupFR_zero], fun h => ⟨hp, hp, fun D => ?_⟩⟩
    rw [hd D, hd (D.take (D.length - prev)), groupFR_step prev sep D h]
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    refine ⟨fun _ D => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
    rw [drop_some h1]; simp [docGroupR]
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    refine ⟨fun h => absurd h h0, fun _ => ⟨hlt, hlt, fun D => ?_⟩⟩
    rw [drop_some h1]
    simp only [docGroupR, if_neg h0, if_neg (show ¬ 127 ≤ ch by omega)]
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    refine ⟨fun _ D => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
    rw [drop_some h1]
    simp only [docGroupR, if_neg (show ¬ ch = 0 by omega), if_pos (show 127 ≤ ch by omega)]

theorem docL_step (gr : List Nat) (sep : Str) (i prev : Nat) (hp : prev < 127) (len0 i' prev' : Nat)
    (hN : groupNext gr i prev = (len0, i', prev')) :
    (len0 = 0 → ∀ D, docGroupL (gr.drop i) prev sep D = D) ∧
    (0 < len0 → len0 < 127 ∧ prev' < 127 ∧ ∀ D, docGroupL (gr.drop i) prev sep D =
      if D.length ≤ len0 then D else D.take len0 ++ sep ++ docGroupL (gr.drop i') prev' sep (D.drop len0)) := by
  rcases groupNext_cases gr i prev with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨ch, h1, h0, hlt, h2⟩ |
      ⟨ch, h1, hge, h2⟩
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    have hd : ∀ D, docGroupL (gr.drop i) prev sep D = groupFL prev sep D := by
      intro D; simp only [drop_none h1, docGroupL]
    refine ⟨fun h D => ?_, fun h => ⟨hp, hp, fun D => ?_⟩⟩
    · rw [hd D, h, groupFL, if_pos (Or.inr rfl)]
    · rw [hd D, hd (D.drop prev), groupFL_step prev sep D h]
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    have hd : ∀ D, docGroupL (gr.drop i) prev sep D = groupFL prev sep D := by
      intro D; rw [drop_some h1]; simp [docGroupL]
    refine ⟨fun h D => ?_, fun h => ⟨hp, hp, fun D => ?_⟩⟩
    · rw [hd D, h, groupFL, if_pos (Or.inr rfl)]
    · rw [hd D, hd (D.drop prev), groupFL_step prev sep D h]
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    refine ⟨fun _ D => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
    rw [drop_some h1]; simp [docGroupL]
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    refine ⟨fun h => absurd h h0, fun _ => ⟨hlt, hlt, fun D => ?_⟩⟩
    rw [drop_some h1]
    simp only [docGroupL, if_neg h0, if_neg (show ¬ 127 ≤ ch by omega)]
  · rw [hN] at h2
    simp only [Prod.mk.injEq] at h2
    obtain ⟨e1, e2, e3⟩ := h2
    rw [e1, e2, e3]
    refine ⟨fun _ D => ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
    rw [drop_some h1]
    simp only [docGroupL, if_neg (show ¬ ch = 0 by omega), if_pos (show 127 ≤ ch by omega)]

/-! ## The backward loop: the integer digits -/

/-- The grouping still to come from the generator state `(i, prev)`, of digits given least
significant first (the order the backward loop consumes them in). -/
def GR (gr : List Nat) (sep : Str) (i prev : Nat) (R : Str) : Str := docGroupR (gr.drop i) prev sep R.reverse

theorem rev_take_sub (R : Str) (k : Nat) (h : k ≤ R.length) :
    R.reverse.take (R.length - k) = (R.drop k).reverse := by
  rw [List.take_reverse]; congr 2; omega

theorem rev_drop_sub (R : Str) (k : Nat) (h : k ≤ R.length) :
    R.reverse.drop (R.length - k) = (R.take k).reverse := by
  rw [List.drop_reverse]; congr 2; omega

theorem GR_zero {gr : List Nat} {sep : Str} {i prev len0 i' prev' : Nat} (hp : prev < 127)
    (hN : groupNext gr i prev = (len0, i', prev')) (h0 : len0 = 0) (R : Str) :
    GR gr sep i prev R = R.reverse := (docR_step gr sep i prev hp len0 i' prev' hN).1 h0 _

theorem GR_short {gr : List Nat} {sep : Str} {i prev len0 i' prev' : Nat} (hp : prev < 127)
    (hN : groupNext gr i prev = (len0, i', prev')) (h0 : 0 < len0) {R : Str} (h : R.length ≤ len0) :
    GR gr sep i prev R = R.reverse := by
  unfold GR
  rw [((docR_step gr sep i prev hp len0 i' prev' hN).2 h0).2.2,
    if_pos (show R.reverse.length ≤ len0 by simpa using h)]

theorem GR_split {gr : List Nat} {sep : Str} {i prev len0 i' prev' : Nat} (hp : prev < 127)
    (hN : groupNext gr i prev = (len0, i', prev')) (h0 : 0 < len0) {R : Str} (h : len0 < R.length) :
    GR gr sep i prev R = GR gr sep i' prev' (R.drop len0) ++ sep ++ (R.take len0).reverse := by
  unfold GR
  rw [((docR_step gr sep i prev hp len0 i' prev' hN).2 h0).2.2,
    if_neg (show ¬ R.reverse.length ≤ len0 by simp only [List.length_reverse]; omega)]
  simp only [List.length_reverse]
  rw [rev_take_sub R len0 (by omega), rev_drop_sub R len0 (by omega)]

/-- The loop of `_PyUnicode_InsertThousandsGrouping` walking backwards, from any generator state:
it ends with the remaining digits `R` (least significant first), padded with the fewest zeros that
reach `mw`, grouped as the rest of the grouping string says, in front of what it had written. -/
theorem backLoopG (gr : List Nat) (sep : Str) :
    ∀ (fuel i prev : Nat) (useSep : Bool) (R : Str) (mw : Int) (count : Nat) (out : Str) (it : Nat),
      prev < 127 → R.length + mw.toNat + 1 < fuel →
      ∃ k n it', groupLoop gr sep fuel i prev useSep R.length mw R count out it =
          .ok (n, GR gr sep i prev (R ++ List.replicate k 48) ++ (if useSep then sep else []) ++ out, it') ∧
        R ++ List.replicate k 48 ≠ [] ∧ mw ≤ (GR gr sep i prev (R ++ List.replicate k 48)).length ∧
        (k = 0 ∨ R ++ List.replicate (k - 1) 48 = [] ∨
          ((GR gr sep i prev (R ++ List.replicate (k - 1) 48)).length : Int) < mw) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro i prev useSep R mw count out it hp hfuel
    generalize hN : groupNext gr i prev = r
    obtain ⟨len0, i', prev'⟩ := r
    by_cases h00 : len0 = 0
    · -- the generator has no more lengths: the part after the loop, unicode_formatter.c:225-236
      subst h00
      obtain ⟨L, hL⟩ : ∃ L : Nat, (L : Int) = max (max (R.length : Int) mw) 1 :=
        ⟨(max (max (R.length : Int) mw) 1).toNat, by omega⟩
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = L - R.length := ⟨_, rfl⟩
      have e1 : max 0 ((L : Int) - R.length) = (Z : Int) := by omega
      have e2 : max 0 (min (R.length : Int) (L : Int)) = (R.length : Int) := by omega
      simp only [groupLoop, hN, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, ← hL, e1, e2, groupPiece,
        Int.toNat_natCast]
      have hG := GR_zero (sep := sep) hp hN rfl (R ++ List.replicate Z 48)
      refine ⟨Z, (count + (if useSep = true then sep.length else 0)) + Z + R.length, it, ?_, ?_, ?_, ?_⟩
      · rw [hG]; simp [List.append_assoc]
      · intro e
        have := congrArg List.length e
        simp only [List.length_append, List.length_replicate, List.length_nil] at this
        omega
      · rw [hG]; simp only [List.length_reverse, List.length_append, List.length_replicate]; omega
      · by_cases hz : Z = 0
        · exact Or.inl hz
        · right
          by_cases hR : R.length = 0 ∧ Z = 1
          · left
            rw [List.eq_nil_of_length_eq_zero hR.1, hR.2]; rfl
          · right
            rw [GR_zero (sep := sep) hp hN rfl]
            simp only [List.length_reverse, List.length_append, List.length_replicate]
            omega
    · have hpos : 0 < len0 := Nat.pos_of_ne_zero h00
      obtain ⟨hlt, hp', -⟩ := (docR_step gr sep i prev hp len0 i' prev' hN).2 hpos
      obtain ⟨L, hL⟩ : ∃ L : Nat, (L : Int) = min (len0 : Int) (max (max (R.length : Int) mw) 1) :=
        ⟨(min (len0 : Int) (max (max (R.length : Int) mw) 1)).toNat, by omega⟩
      have hL1 : 1 ≤ L := by omega
      have hLg : L ≤ len0 := by omega
      obtain ⟨C, hC⟩ : ∃ C, C = min R.length L := ⟨_, rfl⟩
      obtain ⟨Z, hZ⟩ : ∃ Z, Z = L - C := ⟨_, rfl⟩
      have e1 : max 0 ((L : Int) - R.length) = (Z : Int) := by omega
      have e2 : max 0 (min (R.length : Int) (L : Int)) = (C : Int) := by omega
      simp only [groupLoop, hN, gt_iff_lt, hpos, ↓reduceIte, ← hL, e1, e2, groupPiece, Int.toNat_natCast]
      have hgroup : (R.take C ++ List.replicate Z 48).reverse =
          List.replicate Z 48 ++ (R.take C).reverse := by simp
      by_cases hb : ((R.length : Int) - C ≤ 0 ∧ mw - L ≤ 0)
      · rw [if_pos hb]
        have hCn : C = R.length := by omega
        have hlen : (R ++ List.replicate Z 48).length = L := by simp; omega
        have hshort : GR gr sep i prev (R ++ List.replicate Z 48) = List.replicate Z 48 ++ R.reverse := by
          rw [GR_short hp hN hpos (by omega)]; simp
        refine ⟨Z, (count + (if useSep = true then sep.length else 0)) + Z + C, it + 1, ?_, ?_, ?_, ?_⟩
        · (rw [hshort, hCn, List.take_length]) <;> simp [List.append_assoc]
        · intro e; rw [e] at hlen; simp at hlen; omega
        · rw [GR_short hp hN hpos (by omega), List.length_reverse, hlen]; omega
        · by_cases hz : Z = 0
          · exact Or.inl hz
          · right
            by_cases hL1' : L = 1
            · left
              have hR0 : R.length = 0 := by omega
              have hR : R = [] := List.eq_nil_of_length_eq_zero hR0
              subst hR
              rw [show Z - 1 = 0 by omega]
              rfl
            · right
              have hl2 : (R ++ List.replicate (Z - 1) 48).length = L - 1 := by
                simp only [List.length_append, List.length_replicate]; omega
              rw [GR_short hp hN hpos (by omega), List.length_reverse, hl2]
              omega
      · rw [if_neg hb]
        have hLg' : L = len0 := by omega
        have hcase : C = len0 ∨ C = R.length := by omega
        have hfuel' : (R.drop C).length + (mw - L - sep.length).toNat + 1 < fuel := by
          simp only [List.length_drop]; omega
        have hrem : (R.length : Int) - C = ((R.drop C).length : Int) := by simp; omega
        rw [hrem]
        obtain ⟨k', n, it', hrun, hne, hmw, hmin⟩ := ih i' prev' true (R.drop C) (mw - L - sep.length) _
          (List.replicate Z 48 ++ (R.take C).reverse ++ (if useSep = true then sep else []) ++ out)
          (it + 1) hp' hfuel'
        have hC' : C = min R.length len0 := by omega
        have hZ' : Z = len0 - C := by omega
        have htake := rev_zeros_take (k := k') hC' hZ' hcase
        have hdrop := rev_zeros_drop (k := k') hC' hZ' hcase
        have hlong : len0 < (R ++ List.replicate (Z + k') 48).length := by
          have : 0 < (R.drop C ++ List.replicate k' 48).length := by
            cases h : R.drop C ++ List.replicate k' 48 with
            | nil => exact absurd h hne
            | cons _ _ => simp
          simp only [List.length_append, List.length_replicate, List.length_drop] at this ⊢
          omega
        have hsplit : GR gr sep i prev (R ++ List.replicate (Z + k') 48) =
            GR gr sep i' prev' (R.drop C ++ List.replicate k' 48) ++ sep ++
              (List.replicate Z 48 ++ (R.take C).reverse) := by
          rw [GR_split hp hN hpos hlong, hdrop, htake, hgroup]
        refine ⟨Z + k', n, it', ?_, ?_, ?_, ?_⟩
        · rw [hrun, hsplit]
          simp [List.append_assoc]
        · intro e; rw [e] at hlong; simp at hlong
        · rw [hsplit]; simp only [List.length_append, List.length_replicate, List.length_reverse,
            List.length_take]; omega
        · by_cases hk : Z + k' = 0
          · exact Or.inl hk
          right
          have hlenC : (R.drop C).length = R.length - C := List.length_drop ..
          by_cases hE : R.drop C ++ List.replicate (k' - 1) 48 = []
          · have hk0 : k' ≠ 0 := by
              intro h; subst h; exact hne (by simpa using hE)
            have h1 := List.append_eq_nil_iff.1 hE
            have hRC : C = R.length := by
              have := congrArg List.length h1.1; rw [hlenC] at this; simp at this; omega
            have h2 := h1.2
            simp only [List.replicate_eq_nil_iff] at h2
            right
            have hl : (R ++ List.replicate (Z + k' - 1) 48).length = len0 := by
              simp only [List.length_append, List.length_replicate]; omega
            rw [GR_short hp hN hpos (by omega), List.length_reverse, hl]
            omega
          · right
            rcases hmin with h0 | h0 | h0
            · subst h0
              exfalso
              have hZ0 : Z ≠ 0 := by omega
              apply hE
              have : R.drop C = [] := by
                rw [List.drop_eq_nil_iff]; omega
              simp [this]
            · exact absurd h0 hE
            · have hk0 : k' ≠ 0 := by
                intro h; subst h
                have hZ0 : Z ≠ 0 := by omega
                apply hE
                have : R.drop C = [] := by
                  rw [List.drop_eq_nil_iff]; omega
                simp [this]
              have hlong2 : len0 < (R ++ List.replicate (Z + (k' - 1)) 48).length := by
                have : 0 < (R.drop C ++ List.replicate (k' - 1) 48).length := by
                  cases h : R.drop C ++ List.replicate (k' - 1) 48 with
                  | nil => exact absurd h hE
                  | cons _ _ => simp
                simp only [List.length_append, List.length_replicate, List.length_drop] at this ⊢
                omega
              have htake2 := rev_zeros_take (k := k' - 1) hC' hZ' hcase
              have hdrop2 := rev_zeros_drop (k := k' - 1) hC' hZ' hcase
              rw [show Z + k' - 1 = Z + (k' - 1) by omega, GR_split hp hN hpos hlong2, hdrop2, htake2,
                hgroup]
              simp only [List.length_append, List.length_replicate, List.length_reverse, List.length_take]
              push_cast
              omega

/-! ## The forward loop: the fraction -/

/-- The grouping still to come from the generator state `(i, prev)`, counted from the left. -/
def GL (gr : List Nat) (sep : Str) (i prev : Nat) (D : Str) : Str := docGroupL (gr.drop i) prev sep D

theorem fwdLoopG (gr : List Nat) (sep : Str) :
    ∀ (fuel i prev : Nat) (useSep : Bool) (D : Str) (mw : Int) (count : Nat) (out : Str),
      prev < 127 → mw ≤ D.length → D ≠ [] → D.length < fuel →
      ∃ n, groupLoopFwd gr sep fuel i prev useSep D.length mw D count out =
        .ok (n, out ++ (if useSep then sep else []) ++ GL gr sep i prev D) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro i prev useSep D mw count out hp hmw hne hfuel
    have hD0 : 0 < D.length := List.length_pos_iff.2 hne
    generalize hN : groupNext gr i prev = r
    obtain ⟨len0, i', prev'⟩ := r
    have hst := docL_step gr sep i prev hp len0 i' prev' hN
    by_cases h00 : len0 = 0
    · subst h00
      have e1 : max (max (D.length : Int) mw) 1 = D.length := by omega
      have e2 : max 0 ((D.length : Int) - D.length) = 0 := by omega
      have e3 : max 0 (min (D.length : Int) (D.length : Int)) = D.length := by omega
      simp only [groupLoopFwd, hN, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, e1, e2, e3, groupPieceFwd,
        Int.toNat_zero, Int.toNat_natCast, List.replicate_zero, List.append_nil, List.take_length]
      exact ⟨_, by rw [GL, hst.1 rfl]⟩
    · have hpos : 0 < len0 := Nat.pos_of_ne_zero h00
      obtain ⟨hlt, hp', hspl⟩ := hst.2 hpos
      obtain ⟨L, hL⟩ : ∃ L, L = min len0 D.length := ⟨_, rfl⟩
      have e1 : min (len0 : Int) (max (max (D.length : Int) mw) 1) = L := by omega
      have e2 : max 0 ((L : Int) - D.length) = 0 := by omega
      have e3 : max 0 (min (D.length : Int) (L : Int)) = L := by omega
      simp only [groupLoopFwd, hN, gt_iff_lt, hpos, ↓reduceIte, e1, e2, e3,
        groupPieceFwd, Int.toNat_zero, Int.toNat_natCast, List.replicate_zero, List.append_nil]
      by_cases hb : D.length ≤ len0
      · have hc : ((D.length : Int) - L ≤ 0 ∧ mw - L ≤ 0) := by omega
        rw [if_pos hc, GL, hspl, if_pos hb, show L = D.length by omega, List.take_length]
        exact ⟨_, rfl⟩
      · have hc : ¬ ((D.length : Int) - L ≤ 0 ∧ mw - L ≤ 0) := by omega
        rw [if_neg hc]
        have hLg : L = len0 := by omega
        have hcast : (D.length : Int) - L = ((D.drop L).length : Int) := by
          simp only [List.length_drop]; omega
        rw [hcast]
        obtain ⟨n, hn⟩ := ih i' prev' true (D.drop L) (mw - L - sep.length) _
          (out ++ (if useSep = true then sep else []) ++ D.take L) hp'
          (by simp only [List.length_drop]; omega)
          (by intro h; have := congrArg List.length h; simp only [List.length_drop, List.length_nil] at this; omega)
          (by simp only [List.length_drop]; omega)
        refine ⟨n, ?_⟩
        rw [hn, GL, GL, hspl, if_neg hb, hLg]
        simp [List.append_assoc]

/-! ## Lengths, and the documented zero padding -/

/-- How many separators `docGroupR` puts between `n` digits. -/
def nsepR : List Nat → Nat → Nat → Nat
  | [], last, n => (n - 1) / last
  | b :: gs, last, n =>
    if b = 0 then (n - 1) / last
    else if 127 ≤ b then 0
    else if n ≤ b then 0
    else nsepR gs b (n - b) + 1

theorem docGroupR_length : ∀ (gr : List Nat) (last : Nat) (sep D : Str),
    (docGroupR gr last sep D).length = D.length + nsepR gr last D.length * sep.length
  | [], last, sep, D => by simp only [docGroupR, nsepR]; exact groupFR_length last sep D
  | b :: gs, last, sep, D => by
    simp only [docGroupR, nsepR]
    by_cases h0 : b = 0
    · simp only [h0, ↓reduceIte]; exact groupFR_length last sep D
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : 127 ≤ b
      · simp [h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : D.length ≤ b
        · simp [h2]
        · rw [if_neg h2, if_neg h2]
          have := docGroupR_length gs b sep (D.take (D.length - b))
          simp only [List.length_append, List.length_drop, this, List.length_take]
          rw [Nat.min_eq_left (by omega), Nat.add_mul, Nat.one_mul]
          omega

theorem nsepR_mono : ∀ (gr : List Nat) (last n m : Nat), n ≤ m → nsepR gr last n ≤ nsepR gr last m
  | [], last, n, m, h => by simp only [nsepR]; exact Nat.div_le_div_right (by omega)
  | b :: gs, last, n, m, h => by
    simp only [nsepR]
    by_cases h0 : b = 0
    · simp only [h0, ↓reduceIte]; exact Nat.div_le_div_right (by omega)
    · rw [if_neg h0, if_neg h0]
      by_cases h1 : 127 ≤ b
      · simp [h1]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : n ≤ b
        · rw [if_pos h2]; exact Nat.zero_le _
        · rw [if_neg h2, if_neg (show ¬ m ≤ b by omega)]
          have := nsepR_mono gs b (n - b) (m - b) (by omega)
          omega

/-- The digits `ds` with `k` leading zeros, grouped as `gr` says. -/
def padGroupB (gr : List Nat) (sep ds : Str) (k : Nat) : Str :=
  docGroupR gr 0 sep (List.replicate k 48 ++ ds)

theorem lenB_mono (gr : List Nat) (sep ds : Str) {j k : Nat} (h : j ≤ k) :
    (padGroupB gr sep ds j).length ≤ (padGroupB gr sep ds k).length := by
  simp only [padGroupB, docGroupR_length, List.length_append, List.length_replicate]
  have := nsepR_mono gr 0 (j + ds.length) (k + ds.length) (by omega)
  have := Nat.mul_le_mul_right sep.length this
  omega

theorem lenB_ge (gr : List Nat) (sep ds : Str) (k : Nat) : k ≤ (padGroupB gr sep ds k).length := by
  simp only [padGroupB, docGroupR_length, List.length_append, List.length_replicate]; omega

/-- How many leading zeros the documented zero padding adds: the fewest that make the grouped
digits at least `w` long. -/
def zerosForB (gr : List Nat) (sep ds : Str) (w : Int) : Nat :=
  firstFromK (fun k => decide (w ≤ ((padGroupB gr sep ds k).length : Int))) w.toNat 0

/-- The digits `ds` zero padded to `w` and grouped as `gr` says. -/
def zeroGroupedB (gr : List Nat) (sep ds : Str) (w : Int) : Str :=
  padGroupB gr sep ds (zerosForB gr sep ds w)

theorem zerosForB_unique (gr : List Nat) (sep ds : Str) (w : Int) (k : Nat)
    (h1 : w ≤ (padGroupB gr sep ds k).length)
    (h2 : k = 0 ∨ ((padGroupB gr sep ds (k - 1)).length : Int) < w) :
    zerosForB gr sep ds w = k := by
  have hp : (fun k => decide (w ≤ ((padGroupB gr sep ds k).length : Int))) (0 + w.toNat) = true := by
    have := lenB_ge gr sep ds w.toNat
    simp only [Nat.zero_add, decide_eq_true_eq]; omega
  obtain ⟨a, -, c⟩ := firstFrom_spec (fun k => decide (w ≤ ((padGroupB gr sep ds k).length : Int))) w.toNat 0 hp
  unfold zerosForB
  generalize hm : firstFromK _ w.toNat 0 = m at a c
  simp only [decide_eq_true_eq] at a
  rcases Nat.lt_trichotomy k m with hlt | heq | hgt
  · have := c k (by omega) hlt
    simp only [decide_eq_false_iff_not] at this
    omega
  · exact heq.symm
  · rcases h2 with h2 | h2
    · omega
    · have := lenB_mono gr sep ds (show m ≤ k - 1 by omega)
      omega

theorem zerosForB_reach (gr : List Nat) (sep ds : Str) (w : Int) :
    w ≤ (zeroGroupedB gr sep ds w).length := by
  have hp : (fun k => decide (w ≤ ((padGroupB gr sep ds k).length : Int))) (0 + w.toNat) = true := by
    have := lenB_ge gr sep ds w.toNat
    simp only [Nat.zero_add, decide_eq_true_eq]; omega
  obtain ⟨a, -, -⟩ := firstFrom_spec (fun k => decide (w ≤ ((padGroupB gr sep ds k).length : Int))) w.toNat 0 hp
  simpa [zeroGroupedB, zerosForB] using a

theorem zerosForB_nonpos (gr : List Nat) (sep ds : Str) (w : Int) (hw : w ≤ 0) : zerosForB gr sep ds w = 0 :=
  zerosForB_unique gr sep ds w 0 (by omega) (Or.inl rfl)

theorem zeroGroupedB_nonpos (gr : List Nat) (sep ds : Str) (w : Int) (hw : w ≤ 0) :
    zeroGroupedB gr sep ds w = docGroupR gr 0 sep ds := by
  simp [zeroGroupedB, zerosForB_nonpos gr sep ds w hw, padGroupB]

/-! ## The statement -/

/-- `GroupGenerator_next` as `_PyUnicode_InsertThousandsGrouping` drives it, for every grouping
string `gr` (any bytes: sizes, `CHAR_MAX`, bytes from 128 up, NULs anywhere), separator and
`min_width`. Backwards (the integer part, unicode_formatter.c:850-855 and :973-978): the digits
with the fewest leading zeros that reach `min_width`, grouped as `docGroupR` reads the string, and
the count it returns is the length of that text. Forwards (the fraction, :822-826 and :985-988,
whose `min_width` is the fraction's length): the fraction grouped from the left as `docGroupL` reads
the string. `ds` is non-empty, as both callers ensure (`n_digits != 0`, `n_frac != 0`). -/
def GroupingLocaleDoc : Prop :=
  ∀ (gr : List Nat) (sep ds : Str) (w : Int), ds ≠ [] →
    (∃ k it, insertThousandsGrouping ds w gr sep =
        .ok ((docGroupR gr 0 sep (List.replicate k 48 ++ ds)).length,
          docGroupR gr 0 sep (List.replicate k 48 ++ ds), it) ∧
      w ≤ (docGroupR gr 0 sep (List.replicate k 48 ++ ds)).length ∧
      (k = 0 ∨ ((docGroupR gr 0 sep (List.replicate (k - 1) 48 ++ ds)).length : Int) < w)) ∧
    ∃ n, insertGroupingFwd ds ds.length gr sep = .ok (n, docGroupL gr 0 sep ds)

theorem groupingLocaleDoc_proven : GroupingLocaleDoc := by
  intro gr sep ds w hne
  have hrev : ∀ j, ds.reverse ++ List.replicate j 48 = (List.replicate j 48 ++ ds).reverse := by
    intro j; simp
  refine ⟨?_, ?_⟩
  · obtain ⟨k, n, it, hrun, hne', hmw, hmin⟩ := backLoopG gr sep
      (ds.length + (max 0 w).toNat + 2) 0 0 false ds.reverse (max 0 w) 0 [] 0 (by omega)
      (by simp only [List.length_reverse]; omega)
    have hG : ∀ j, GR gr sep 0 0 (ds.reverse ++ List.replicate j 48) =
        docGroupR gr 0 sep (List.replicate j 48 ++ ds) := by
      intro j; rw [GR, hrev, List.reverse_reverse, List.drop_zero]
    have hrun' : insertThousandsGrouping ds w gr sep =
        .ok (n, docGroupR gr 0 sep (List.replicate k 48 ++ ds), it) := by
      unfold insertThousandsGrouping
      have : ((ds.reverse.length : Nat) : Int) = (ds.length : Int) := by simp
      rw [this] at hrun
      rw [hrun, hG]
      simp
    have hn := insert_len hrun'
    refine ⟨k, it, by rw [hrun', hn], ?_, ?_⟩
    · rw [← hG]; omega
    · rcases hmin with h | h | h
      · exact Or.inl h
      · exfalso; apply hne; simpa using (List.append_eq_nil_iff.1 h).1
      · right
        rw [hG] at h
        have : (ds.length : Int) ≤ (docGroupR gr 0 sep (List.replicate (k - 1) 48 ++ ds)).length := by
          rw [docGroupR_length]; simp only [List.length_append, List.length_replicate]; omega
        have : 0 < ds.length := List.length_pos_iff.2 hne
        omega
  · obtain ⟨n, h⟩ := fwdLoopG gr sep (ds.length + (max 0 (ds.length : Int)).toNat + 2) 0 0 false ds
      (max 0 (ds.length : Int)) 0 [] (by omega) (by omega) hne (by omega)
    refine ⟨n, ?_⟩
    have e : max 0 (ds.length : Int) = ds.length := by omega
    simp only [insertGroupingFwd]
    rw [e] at h ⊢
    rw [h]
    simp [GL]

/-- Grouping by a single size is `groupFR`: the fixed groupings `"\3"` and `"\4"`. -/
theorem docGroupR_single (g : Nat) (h0 : 0 < g) (h1 : g < 127) (sep D : Str) :
    docGroupR [g] 0 sep D = groupFR g sep D := by
  simp only [docGroupR, if_neg (show ¬ g = 0 by omega), if_neg (show ¬ 127 ≤ g by omega)]
  exact (groupFR_step g sep D h0).symm

/-- No separator, no change: the fraction under `'n'`, whose separator is empty. -/
theorem docGroupL_nosep : ∀ (gr : List Nat) (last : Nat) (D : Str), docGroupL gr last [] D = D
  | [], last, D => groupFL_nosep last _ D rfl
  | b :: gs, last, D => by
    simp only [docGroupL]
    by_cases h0 : b = 0
    · rw [if_pos h0]; exact groupFL_nosep last _ D rfl
    · rw [if_neg h0]
      by_cases h1 : 127 ≤ b
      · rw [if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : D.length ≤ b
        · rw [if_pos h2]
        · rw [if_neg h2, docGroupL_nosep gs b (D.drop b)]
          simp

/-! ## Wrong generators the statement rejects

A generator that never advances (always `grouping[0]`), one that never groups (always 0), one that
reads the bytes as unsigned `char`, and one that ignores `CHAR_MAX`: each changes one of these, all
checked against CPython 3.15.2 under `setlocale(LC_NUMERIC, ...)` (difftest `fmt_loc`). -/

/-- `"\3\2"` (en_IN): `format(1234567, 'n')` is `'12,34,567'`, not `'1,234,567'` (never advancing)
or `'1234567'` (never grouping). -/
theorem witness_group32 :
    (insertThousandsGrouping [49, 50, 51, 52, 53, 54, 55] 0 [3, 2] [44]).map (·.2.1) =
      .ok [49, 50, 44, 51, 52, 44, 53, 54, 55] := by decide +kernel

/-- `"\3\2"`, width 15 with `0`: `format(1234567, '015n')` is `'00,00,12,34,567'`. -/
theorem witness_group32_pad :
    (insertThousandsGrouping [49, 50, 51, 52, 53, 54, 55] 15 [3, 2] [44]).map (·.2.1) =
      .ok [48, 48, 44, 48, 48, 44, 49, 50, 44, 51, 52, 44, 53, 54, 55] := by decide +kernel

/-- `"\2\x7f"`: after one group of 2, `CHAR_MAX` stops grouping: `'12345,67'`. -/
theorem witness_group_charmax :
    (insertThousandsGrouping [49, 50, 51, 52, 53, 54, 55] 0 [2, 127] [44]).map (·.2.1) =
      .ok [49, 50, 51, 52, 53, 44, 54, 55] := by decide +kernel

/-- `"\1\xc8\1"` (a negative `char` after the first size): one group of 1 and then nothing, where
an unsigned reading would group by 200 and then by 1: `format(10**203, 'n')` has one separator. -/
theorem witness_group_negative :
    (insertThousandsGrouping (49 :: List.replicate 203 48) 0 [1, 200, 1] [44]).map (·.2.1) =
      .ok (49 :: List.replicate 202 48 ++ [44, 48]) := by decide +kernel

/-- `"\1\x7f"`: `CHAR_MAX` ends grouping, where a generator that took 127 as a size would put a
second separator 127 digits further: `format(10**129, 'n')` has one separator on 3.15.2. -/
theorem witness_group_charmax_long :
    (insertThousandsGrouping (49 :: List.replicate 129 48) 0 [1, 127] [44]).map (·.2.1) =
      .ok (49 :: List.replicate 128 48 ++ [44, 48]) := by decide +kernel

end PyLean.UnicodeObj
