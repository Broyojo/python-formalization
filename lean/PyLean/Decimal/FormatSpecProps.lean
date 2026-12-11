import PyLean.Decimal.FormatOut

/-!
`_parse_format_specifier` (Lib/_pydecimal.py:6261-6342) against the grammar its comment states
(:6224-6249): `[[fill]align][sign][z][#][0][minimumwidth][,][.precision][type]`.

`renderSpec` writes the pieces of a match back out; `ValidMatch` says each piece is drawn from
its character class. The matcher is then pinned by two facts: every valid choice of pieces is
read back as exactly those pieces, and anything it reads comes from valid pieces that spell
the input. With them, `ParseSpecExact` states the whole function: a string no choice of pieces
spells raises `Invalid format specifier`, and a string that some pieces spell gives the
documented dict or the first of the documented errors.
-/

namespace PyLean.Decimal

open PyLean

/-- The pieces, written out in grammar order. A precision part is a `.` followed by the
precision digits and the fractional separator. -/
def renderSpec (m : SpecMatch) : List Nat :=
  m.fill.toList ++ m.align.toList ++ m.sign.toList ++ (if m.noNeg0 then [cp 'z'] else []) ++
  (if m.alt then [cp '#'] else []) ++ (if m.zeropad then [cp '0'] else []) ++ m.width.getD [] ++
  m.thousands.toList ++
  (if m.prec.isSome || m.fracSep.isSome then cp '.' :: (m.prec.getD [] ++ m.fracSep.toList) else []) ++
  m.type.toList

/-- Each piece is drawn from its class. A fill needs an alignment; a run of digits is
non-empty; and without the `0` flag the width cannot begin with `0` (that `0` would be the
flag). -/
def ValidMatch (m : SpecMatch) : Prop :=
  (m.fill.isSome → m.align.isSome) ∧ (∀ a ∈ m.align, isAlignCp a = true) ∧
  (∀ c ∈ m.sign, isSignCp c = true) ∧
  (∀ w ∈ m.width, w ≠ [] ∧ ∀ c ∈ w, isDigitCp c = true) ∧
  (m.zeropad = false → ∀ w ∈ m.width, w.head? ≠ some (cp '0')) ∧
  (∀ c ∈ m.thousands, isSepCp c = true) ∧
  (∀ w ∈ m.prec, w ≠ [] ∧ ∀ c ∈ w, isDigitCp c = true) ∧
  (∀ c ∈ m.fracSep, isSepCp c = true) ∧ (∀ c ∈ m.type, isTypeCp c = true)

/-! ## Character classes -/

def HeadNot (p : Nat → Bool) (l : List Nat) : Prop := ∀ c ∈ l.head?, p c = false
def AllNot (p : Nat → Bool) (l : List Nat) : Prop := ∀ c ∈ l, p c = false

theorem allNot_append {p : Nat → Bool} {a b : List Nat} :
    AllNot p (a ++ b) ↔ AllNot p a ∧ AllNot p b := by
  simp only [AllNot, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun ⟨h1, h2⟩ c hc => hc.elim (h1 c) (h2 c)⟩

theorem headNot_of_allNot {p : Nat → Bool} {l : List Nat} (h : AllNot p l) : HeadNot p l := by
  intro c hc; exact h c (List.mem_of_head? hc)

theorem headNot_append {p : Nat → Bool} {a b : List Nat} (ha : HeadNot p a)
    (hb : a = [] → HeadNot p b) : HeadNot p (a ++ b) := by
  cases a with
  | nil => exact hb rfl
  | cons x r => exact ha

theorem isDigitCp_of_small (c : Nat) (hc : c < 48 ∨ (57 < c ∧ c < 0x660)) : isDigitCp c = false := by
  unfold isDigitCp
  rw [List.any_eq_false]
  intro z hz
  have hz' : z = 48 ∨ 0x660 ≤ z := (by decide : ∀ z ∈ ndZeros, z = 48 ∨ 0x660 ≤ z) z hz
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_and, Nat.not_le]
  omega

theorem align_cases {c : Nat} (h : isAlignCp c = true) : c = 60 ∨ c = 62 ∨ c = 61 ∨ c = 94 := by
  simp only [isAlignCp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((h | h) | h) | h <;> (rw [h]; decide)

theorem sign_cases {c : Nat} (h : isSignCp c = true) : c = 45 ∨ c = 43 ∨ c = 32 := by
  simp only [isSignCp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h <;> (rw [h]; decide)

theorem sep_cases {c : Nat} (h : isSepCp c = true) : c = 44 ∨ c = 95 := by
  simp only [isSepCp, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> (rw [h]; decide)

theorem type_cases {c : Nat} (h : isTypeCp c = true) :
    c = 101 ∨ c = 69 ∨ c = 102 ∨ c = 70 ∨ c = 103 ∨ c = 71 ∨ c = 110 ∨ c = 37 := by
  have : c ∈ [101, 69, 102, 70, 103, 71, 110, 37] := by
    revert h; unfold isTypeCp
    intro h
    rw [List.any_eq_true] at h
    obtain ⟨t, ht, he⟩ := h
    simp only [beq_iff_eq] at he
    subst he
    revert t; decide
  simpa using this

/-- Membership of a code point in the classes that can follow a given piece. -/
theorem fs_digit_facts {c : Nat} (h : isDigitCp c = true) :
    isAlignCp c = false ∧ isSignCp c = false ∧ c ≠ cp 'z' ∧ c ≠ cp '#' ∧ isSepCp c = false ∧
    c ≠ cp '.' ∧ isTypeCp c = false := by
  have hn : ¬ (c < 48 ∨ (57 < c ∧ c < 0x660)) := by
    intro hs; rw [isDigitCp_of_small c hs] at h; cases h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hb : isAlignCp c; rfl; rcases align_cases hb with h | h | h | h <;> omega
  · cases hb : isSignCp c; rfl; rcases sign_cases hb with h | h | h <;> omega
  · show c ≠ 122; omega
  · show c ≠ 35; omega
  · cases hb : isSepCp c; rfl; rcases sep_cases hb with h | h <;> omega
  · show c ≠ 46; omega
  · cases hb : isTypeCp c; rfl
    rcases type_cases hb with h | h | h | h | h | h | h | h <;> omega

/-! ## Each piece is read back -/

theorem optCp_opt (p : Nat → Bool) (o : Option Nat) (r : List Nat) (ho : ∀ c ∈ o, p c = true)
    (hr : o = none → HeadNot p r) : optCp p (o.toList ++ r) = (o, r) := by
  cases o with
  | none =>
    have h := hr rfl
    cases r with
    | nil => rfl
    | cons x r' =>
      have hx : p x = false := h x rfl
      simp [optCp, hx]
  | some c => simp [optCp, ho c rfl]

def optB (b : Bool) (x : Nat) : Option Nat := if b then some x else none

theorem optB_toList (b : Bool) (x : Nat) : (optB b x).toList = if b then [x] else [] := by
  cases b <;> rfl

theorem optB_isSome (b : Bool) (x : Nat) : (optB b x).isSome = b := by cases b <;> rfl

theorem takeWhile_digits (w r : List Nat) (hw : ∀ c ∈ w, isDigitCp c = true)
    (hr : HeadNot isDigitCp r) : (w ++ r).takeWhile isDigitCp = w ∧ (w ++ r).dropWhile isDigitCp = r := by
  induction w with
  | nil =>
    cases r with
    | nil => exact ⟨rfl, rfl⟩
    | cons x r' =>
      have hx : isDigitCp x = false := hr x rfl
      simp [List.takeWhile, List.dropWhile, hx]
  | cons a w ih =>
    have ha := hw a (by simp)
    obtain ⟨h1, h2⟩ := ih (fun c hc => hw c (by simp [hc]))
    simp [List.takeWhile, List.dropWhile, ha, h1, h2]

theorem matchDigits_opt (w : Option (List Nat)) (r : List Nat)
    (hw : ∀ x ∈ w, x ≠ [] ∧ ∀ c ∈ x, isDigitCp c = true) (hr : HeadNot isDigitCp r) :
    matchDigits (w.getD [] ++ r) = (w, r) := by
  cases w with
  | none =>
    obtain ⟨h1, h2⟩ := takeWhile_digits [] r (by simp) hr
    simp only [Option.getD_none, List.nil_append] at h1 h2
    simp [matchDigits, h1, h2]
  | some x =>
    obtain ⟨hne, hd⟩ := hw x rfl
    obtain ⟨h1, h2⟩ := takeWhile_digits x r hd hr
    simp [matchDigits, h1, h2, hne]

/-- The `.precision` part. -/
def precPart (prec : Option (List Nat)) (fs : Option Nat) : List Nat :=
  if prec.isSome || fs.isSome then cp '.' :: (prec.getD [] ++ fs.toList) else []

theorem matchPrec_opt (prec : Option (List Nat)) (fs : Option Nat) (ty : List Nat)
    (hp : ∀ x ∈ prec, x ≠ [] ∧ ∀ c ∈ x, isDigitCp c = true) (hf : ∀ c ∈ fs, isSepCp c = true)
    (hty1 : ty.length ≤ 1) (htyd : HeadNot isDigitCp ty) (htys : HeadNot isSepCp ty) :
    matchPrec (precPart prec fs ++ ty) = ((prec, fs), ty) := by
  by_cases hs : (prec.isSome || fs.isSome) = true
  · simp only [precPart, hs, ite_true, List.cons_append]
    have hds : HeadNot isDigitCp (fs.toList ++ ty) := by
      apply headNot_append
      · intro c hc; cases fs with
        | none => cases hc
        | some x =>
          simp at hc; subst hc
          have := hf _ rfl
          rcases sep_cases this with h | h <;> (rw [h]; decide)
      · intro _; exact htyd
    have hsep : fs = none → HeadNot isSepCp ty := fun _ => htys
    -- the character after '.'
    obtain ⟨c, r, hcr, hc⟩ : ∃ c r, prec.getD [] ++ fs.toList ++ ty = c :: r ∧
        (isDigitCp c || isSepCp c) = true := by
      cases prec with
      | some x =>
        obtain ⟨hne, hd⟩ := hp x rfl
        cases x with
        | nil => exact absurd rfl hne
        | cons a x' => exact ⟨a, x' ++ fs.toList ++ ty, by simp, by simp [hd a (by simp)]⟩
      | none =>
        cases fs with
        | none => simp at hs
        | some y => exact ⟨y, ty, by simp, by simp [hf y rfl]⟩
    have hm := matchDigits_opt prec (fs.toList ++ ty) hp hds
    have ho := optCp_opt isSepCp fs ty hf hsep
    rw [hcr]
    simp only [matchPrec, beq_self_eq_true, hc, Bool.and_self, ite_true]
    rw [← hcr, List.append_assoc, hm]
    simp only
    rw [ho]
  · simp only [Bool.not_eq_true] at hs
    simp only [precPart, hs, Bool.false_eq_true, ite_false, List.nil_append]
    have hp0 : prec = none := by cases prec <;> simp_all
    have hf0 : fs = none := by cases fs <;> simp_all
    subst hp0; subst hf0
    match ty, hty1 with
    | [], _ => rfl
    | [t], _ => rfl

theorem matchFillAlign_opt (f a : Option Nat) (rest : List Nat) (hfa : f.isSome → a.isSome)
    (ha : ∀ x ∈ a, isAlignCp x = true) (hr : AllNot isAlignCp rest) :
    matchFillAlign (f.toList ++ a.toList ++ rest) = ((f, a), rest) := by
  cases a with
  | some x =>
    have hx := ha x rfl
    cases f with
    | some y => simp [matchFillAlign, hx]
    | none =>
      cases rest with
      | nil => simp [matchFillAlign, hx]
      | cons z r =>
        have hz : isAlignCp z = false := hr z (by simp)
        simp [matchFillAlign, hx, hz]
  | none =>
    cases f with
    | some y => simp at hfa
    | none =>
      match rest, hr with
      | [], _ => rfl
      | [x], hr =>
        have hx : isAlignCp x = false := hr x (by simp)
        simp [matchFillAlign, hx]
      | x :: y :: r, hr =>
        have hx : isAlignCp x = false := hr x (by simp)
        have hy : isAlignCp y = false := hr y (by simp)
        simp [matchFillAlign, hx, hy]

theorem allNot_optB (p : Nat → Bool) (b : Bool) (x : Nat) (h : p x = false) :
    AllNot p (optB b x).toList := by
  cases b <;> simp [optB, AllNot, h]

theorem allNot_opt (p q : Nat → Bool) (o : Option Nat) (ho : ∀ c ∈ o, q c = true)
    (h : ∀ c, q c = true → p c = false) : AllNot p o.toList := by
  cases o with
  | none => simp [AllNot]
  | some c => simp [AllNot, h c (ho c rfl)]

theorem allNot_digits (p : Nat → Bool) (w : Option (List Nat))
    (hw : ∀ x ∈ w, x ≠ [] ∧ ∀ c ∈ x, isDigitCp c = true) (h : ∀ c, isDigitCp c = true → p c = false) :
    AllNot p (w.getD []) := by
  cases w with
  | none => simp [AllNot]
  | some x => intro c hc; exact h c ((hw x rfl).2 c hc)

theorem allNot_prec (p : Nat → Bool) (prec : Option (List Nat)) (fs : Option Nat)
    (hp : ∀ x ∈ prec, x ≠ [] ∧ ∀ c ∈ x, isDigitCp c = true) (hf : ∀ c ∈ fs, isSepCp c = true)
    (hdot : p (cp '.') = false) (hd : ∀ c, isDigitCp c = true → p c = false)
    (hs : ∀ c, isSepCp c = true → p c = false) : AllNot p (precPart prec fs) := by
  unfold precPart
  split
  · intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with h | h | h
    · subst h; exact hdot
    · exact allNot_digits p prec hp hd c h
    · exact allNot_opt p isSepCp fs hf hs c h
  · simp [AllNot]

theorem headNot_prec (p : Nat → Bool) (prec : Option (List Nat)) (fs : Option Nat) (ty : List Nat)
    (hdot : p (cp '.') = false) (hty : HeadNot p ty) : HeadNot p (precPart prec fs ++ ty) := by
  unfold precPart
  split
  · intro c hc; simp at hc; subst hc; exact hdot
  · simpa using hty

theorem sep_not (p : Nat → Bool) (h44 : p 44 = false) (h95 : p 95 = false) :
    ∀ c, isSepCp c = true → p c = false := by
  intro c h; rcases sep_cases h with h | h <;> (subst h; assumption)

theorem type_not (p : Nat → Bool) (h1 : p 101 = false) (h2 : p 69 = false) (h3 : p 102 = false)
    (h4 : p 70 = false) (h5 : p 103 = false) (h6 : p 71 = false) (h7 : p 110 = false)
    (h8 : p 37 = false) : ∀ c, isTypeCp c = true → p c = false := by
  intro c h
  rcases type_cases h with h | h | h | h | h | h | h | h <;> (subst h; assumption)

theorem sign_not (p : Nat → Bool) (h1 : p 45 = false) (h2 : p 43 = false) (h3 : p 32 = false) :
    ∀ c, isSignCp c = true → p c = false := by
  intro c h; rcases sign_cases h with h | h | h <;> (subst h; assumption)

theorem type_not_digit : ∀ c, isTypeCp c = true → isDigitCp c = false :=
  type_not _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem type_not_sep : ∀ c, isTypeCp c = true → isSepCp c = false :=
  type_not _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem optB_mem (b : Bool) (x : Nat) : ∀ c ∈ optB b x, (c == x) = true := by
  intro c hc; cases b <;> simp_all [optB]

theorem renderSpec_eq (m : SpecMatch) : renderSpec m =
    m.fill.toList ++ m.align.toList ++ (m.sign.toList ++ ((optB m.noNeg0 (cp 'z')).toList ++
      ((optB m.alt (cp '#')).toList ++ ((optB m.zeropad (cp '0')).toList ++ (m.width.getD [] ++
      (m.thousands.toList ++ (precPart m.prec m.fracSep ++ m.type.toList))))))) := by
  simp only [renderSpec, optB_toList, precPart, List.append_assoc]

/-- Every valid choice of pieces is read back as exactly those pieces. -/
theorem matchSpec_render (m : SpecMatch) (hv : ValidMatch m) : matchSpec (renderSpec m) = some m := by
  obtain ⟨hfa, ha, hsg, hw, hz0, hth, hp, hf, hty⟩ := hv
  have tyAll : ∀ p : Nat → Bool, (∀ c, isTypeCp c = true → p c = false) → AllNot p m.type.toList :=
    fun p h => allNot_opt p isTypeCp m.type hty h
  have hty1 : m.type.toList.length ≤ 1 := by cases m.type <;> simp
  -- the tail after each piece avoids that piece's class
  have r1 : AllNot isAlignCp (m.sign.toList ++ ((optB m.noNeg0 (cp 'z')).toList ++
      ((optB m.alt (cp '#')).toList ++ ((optB m.zeropad (cp '0')).toList ++ (m.width.getD [] ++
      (m.thousands.toList ++ (precPart m.prec m.fracSep ++ m.type.toList))))))) := by
    simp only [allNot_append]
    refine ⟨allNot_opt _ _ _ hsg (sign_not _ (by decide) (by decide) (by decide)),
      allNot_optB _ _ _ (by decide), allNot_optB _ _ _ (by decide), allNot_optB _ _ _ (by decide),
      allNot_digits _ _ hw (fun c h => (fs_digit_facts h).1),
      allNot_opt _ _ _ hth (sep_not _ (by decide) (by decide)),
      allNot_prec _ _ _ hp hf (by decide) (fun c h => (fs_digit_facts h).1) (sep_not _ (by decide) (by decide)),
      tyAll _ (type_not _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))⟩
  have r2 : AllNot isSignCp ((optB m.noNeg0 (cp 'z')).toList ++
      ((optB m.alt (cp '#')).toList ++ ((optB m.zeropad (cp '0')).toList ++ (m.width.getD [] ++
      (m.thousands.toList ++ (precPart m.prec m.fracSep ++ m.type.toList)))))) := by
    simp only [allNot_append]
    refine ⟨allNot_optB _ _ _ (by decide), allNot_optB _ _ _ (by decide), allNot_optB _ _ _ (by decide),
      allNot_digits _ _ hw (fun c h => (fs_digit_facts h).2.1),
      allNot_opt _ _ _ hth (sep_not _ (by decide) (by decide)),
      allNot_prec _ _ _ hp hf (by decide) (fun c h => (fs_digit_facts h).2.1) (sep_not _ (by decide) (by decide)),
      tyAll _ (type_not _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))⟩
  have r3 : AllNot (· == cp 'z') ((optB m.alt (cp '#')).toList ++ ((optB m.zeropad (cp '0')).toList ++
      (m.width.getD [] ++ (m.thousands.toList ++ (precPart m.prec m.fracSep ++ m.type.toList))))) := by
    simp only [allNot_append]
    refine ⟨allNot_optB _ _ _ (by decide), allNot_optB _ _ _ (by decide),
      allNot_digits _ _ hw (fun c h => by simpa using (fs_digit_facts h).2.2.1),
      allNot_opt _ _ _ hth (sep_not _ (by decide) (by decide)),
      allNot_prec _ _ _ hp hf (by decide) (fun c h => by simpa using (fs_digit_facts h).2.2.1)
        (sep_not _ (by decide) (by decide)),
      tyAll _ (type_not _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))⟩
  have r4 : AllNot (· == cp '#') ((optB m.zeropad (cp '0')).toList ++
      (m.width.getD [] ++ (m.thousands.toList ++ (precPart m.prec m.fracSep ++ m.type.toList)))) := by
    simp only [allNot_append]
    refine ⟨allNot_optB _ _ _ (by decide),
      allNot_digits _ _ hw (fun c h => by simpa using (fs_digit_facts h).2.2.2.1),
      allNot_opt _ _ _ hth (sep_not _ (by decide) (by decide)),
      allNot_prec _ _ _ hp hf (by decide) (fun c h => by simpa using (fs_digit_facts h).2.2.2.1)
        (sep_not _ (by decide) (by decide)),
      tyAll _ (type_not _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide))⟩
  have hthNot : ∀ p : Nat → Bool, p 44 = false → p 95 = false → p (cp '.') = false →
      (∀ c, isTypeCp c = true → p c = false) →
      HeadNot p (m.thousands.toList ++ (precPart m.prec m.fracSep ++ m.type.toList)) := by
    intro p h44 h95 hdot ht
    apply headNot_append
    · exact headNot_of_allNot (allNot_opt _ _ _ hth (sep_not _ h44 h95))
    · intro _; exact headNot_prec _ _ _ _ hdot (headNot_of_allNot (tyAll _ ht))
  have r5 : m.zeropad = false → HeadNot (· == cp '0') (m.width.getD [] ++
      (m.thousands.toList ++ (precPart m.prec m.fracSep ++ m.type.toList))) := by
    intro hzp
    apply headNot_append
    · intro c hc
      cases hwm : m.width with
      | none => rw [hwm] at hc; cases hc
      | some x =>
        rw [hwm] at hc
        have := hz0 hzp x hwm
        simp only [Option.getD_some] at hc
        rw [hc] at this
        simpa using this
    · intro _
      exact hthNot _ (by decide) (by decide) (by decide)
        (type_not _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide))
  have r6 : HeadNot isDigitCp (m.thousands.toList ++ (precPart m.prec m.fracSep ++ m.type.toList)) :=
    hthNot _ (by decide) (by decide) (by decide) type_not_digit
  have r7 : HeadNot isSepCp (precPart m.prec m.fracSep ++ m.type.toList) :=
    headNot_prec _ _ _ _ (by decide) (headNot_of_allNot (tyAll _ type_not_sep))
  have htyd : HeadNot isDigitCp m.type.toList := headNot_of_allNot (tyAll _ type_not_digit)
  have htys : HeadNot isSepCp m.type.toList := headNot_of_allNot (tyAll _ type_not_sep)
  rw [renderSpec_eq]
  unfold matchSpec
  rw [matchFillAlign_opt _ _ _ hfa ha r1]
  dsimp only
  rw [optCp_opt _ _ _ hsg (fun _ => headNot_of_allNot r2)]
  dsimp only
  rw [optCp_opt _ (optB m.noNeg0 _) _ (optB_mem _ _) (fun _ => headNot_of_allNot r3)]
  dsimp only
  rw [optCp_opt _ (optB m.alt _) _ (optB_mem _ _) (fun _ => headNot_of_allNot r4)]
  dsimp only
  rw [optCp_opt _ (optB m.zeropad _) _ (optB_mem _ _)
    (fun h => r5 (by cases hz : m.zeropad <;> simp_all [optB]))]
  dsimp only
  rw [matchDigits_opt _ _ hw r6]
  dsimp only
  rw [optCp_opt isSepCp m.thousands _ hth (fun _ => r7)]
  dsimp only
  rw [matchPrec_opt _ _ _ hp hf hty1 htyd htys]
  dsimp only
  rw [show m.type.toList = m.type.toList ++ [] by simp,
    optCp_opt isTypeCp m.type [] hty (fun _ c hc => by cases hc)]
  simp only [optB_isSome, ite_true]

/-! ## Whatever is read comes from valid pieces that spell the input -/

theorem optCp_inv {p : Nat → Bool} {s r : List Nat} {o : Option Nat} (h : optCp p s = (o, r)) :
    o.toList ++ r = s ∧ (∀ c ∈ o, p c = true) ∧ (o = none → HeadNot p r) := by
  cases s with
  | nil => simp [optCp] at h; obtain ⟨rfl, rfl⟩ := h; simp [HeadNot]
  | cons x t =>
    simp only [optCp] at h
    by_cases hx : p x = true
    · rw [if_pos hx] at h; cases h; simp [hx]
    · rw [if_neg hx] at h; cases h
      refine ⟨rfl, by simp, fun _ c hc => ?_⟩
      simp at hc; subst hc; simpa using hx

theorem fs_mem_takeWhile {p : Nat → Bool} {l : List Nat} {c : Nat} (h : c ∈ l.takeWhile p) :
    p c = true := by
  induction l with
  | nil => simp at h
  | cons x t ih =>
    simp only [List.takeWhile] at h
    cases hx : p x
    · rw [hx] at h; simp at h
    · rw [hx] at h
      simp only [List.mem_cons] at h
      rcases h with h | h
      · subst h; exact hx
      · exact ih h

theorem matchDigits_inv {s r : List Nat} {w : Option (List Nat)} (h : matchDigits s = (w, r)) :
    w.getD [] ++ r = s ∧ (∀ x ∈ w, x ≠ [] ∧ ∀ c ∈ x, isDigitCp c = true) ∧
    (∀ x ∈ w, x.head? = s.head?) := by
  simp only [matchDigits] at h
  have hsplit := List.takeWhile_append_dropWhile (p := isDigitCp) (l := s)
  by_cases he : s.takeWhile isDigitCp = []
  · rw [if_pos he] at h; cases h
    rw [he, List.nil_append] at hsplit
    simp [hsplit]
  · rw [if_neg he] at h; cases h
    refine ⟨hsplit, fun x hx => ?_, fun x hx => ?_⟩
    · simp at hx; subst hx
      exact ⟨he, fun c hc => fs_mem_takeWhile hc⟩
    · simp at hx; subst hx
      conv => rhs; rw [← hsplit]
      cases ht : s.takeWhile isDigitCp with
      | nil => exact absurd ht he
      | cons a t => rfl

theorem matchPrec_inv {s r : List Nat} {p : Option (List Nat)} {f : Option Nat}
    (h : matchPrec s = ((p, f), r)) :
    precPart p f ++ r = s ∧ (∀ x ∈ p, x ≠ [] ∧ ∀ c ∈ x, isDigitCp c = true) ∧
    (∀ c ∈ f, isSepCp c = true) := by
  match s, h with
  | [], h => simp [matchPrec] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp [precPart]
  | [x], h => simp [matchPrec] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp [precPart]
  | d :: c :: t, h =>
    simp only [matchPrec] at h
    by_cases hc : (d == cp '.' && (isDigitCp c || isSepCp c)) = true
    · rw [if_pos hc] at h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hc
      obtain ⟨hd, hc⟩ := hc
      rcases hm : matchDigits (c :: t) with ⟨p', r'⟩
      rcases ho : optCp isSepCp r' with ⟨f', r''⟩
      rw [hm, ho] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      obtain ⟨hm1, hm2, hm3⟩ := matchDigits_inv hm
      obtain ⟨ho1, ho2, _⟩ := optCp_inv ho
      refine ⟨?_, hm2, ho2⟩
      have hsome : (p'.isSome || f'.isSome) = true := by
        rcases hc with hc | hc
        · cases p' with
          | some _ => rfl
          | none =>
            simp only [Option.getD_none, List.nil_append] at hm1
            subst hm1
            exfalso
            simp [matchDigits, List.takeWhile, hc] at hm
        · cases p' with
          | some _ => rfl
          | none =>
            simp only [Option.getD_none, List.nil_append] at hm1
            subst hm1
            cases f' with
            | some _ => simp
            | none =>
              simp [optCp, hc] at ho
      simp only [precPart, hsome, ite_true, hd, List.cons_append, List.append_assoc, ho1, hm1]
    · rw [if_neg hc] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      simp [precPart]

theorem matchFillAlign_inv {s r : List Nat} {f a : Option Nat}
    (h : matchFillAlign s = ((f, a), r)) :
    f.toList ++ a.toList ++ r = s ∧ (f.isSome → a.isSome) ∧ (∀ x ∈ a, isAlignCp x = true) := by
  match s, h with
  | [], h => simp [matchFillAlign] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp
  | [x], h =>
    simp only [matchFillAlign] at h
    by_cases hx : isAlignCp x = true
    · rw [if_pos hx] at h; simp only [Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp [hx]
    · rw [if_neg hx] at h; simp only [Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp
  | x :: y :: t, h =>
    simp only [matchFillAlign] at h
    by_cases hy : isAlignCp y = true
    · rw [if_pos hy] at h; simp only [Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp [hy]
    · rw [if_neg hy] at h
      by_cases hx : isAlignCp x = true
      · rw [if_pos hx] at h; simp only [Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp [hx]
      · rw [if_neg hx] at h; simp only [Prod.mk.injEq] at h; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; simp

theorem optCp_eq_optB {p : Nat → Bool} {x : Nat} (hp : ∀ c, p c = true ↔ c = x) {s r : List Nat}
    {o : Option Nat} (h : optCp p s = (o, r)) : o = optB o.isSome x := by
  obtain ⟨_, h2, _⟩ := optCp_inv h
  cases o with
  | none => rfl
  | some c => simp [optB, (hp c).1 (h2 c rfl)]

/-- Anything the matcher reads comes from valid pieces that spell the input. -/
theorem matchSpec_sound (s : List Nat) (m : SpecMatch) (h : matchSpec s = some m) :
    ValidMatch m ∧ renderSpec m = s := by
  unfold matchSpec at h
  rcases h1 : matchFillAlign s with ⟨⟨f, a⟩, s1⟩
  rcases h2 : optCp isSignCp s1 with ⟨sg, s2⟩
  rcases h3 : optCp (· == cp 'z') s2 with ⟨z, s3⟩
  rcases h4 : optCp (· == cp '#') s3 with ⟨al, s4⟩
  rcases h5 : optCp (· == cp '0') s4 with ⟨zp, s5⟩
  rcases h6 : matchDigits s5 with ⟨w, s6⟩
  rcases h7 : optCp isSepCp s6 with ⟨th, s7⟩
  rcases h8 : matchPrec s7 with ⟨⟨pr, fs⟩, s8⟩
  rcases h9 : optCp isTypeCp s8 with ⟨ty, s9⟩
  rw [h1] at h; dsimp only at h
  rw [h2] at h; dsimp only at h
  rw [h3] at h; dsimp only at h
  rw [h4] at h; dsimp only at h
  rw [h5] at h; dsimp only at h
  rw [h6] at h; dsimp only at h
  rw [h7] at h; dsimp only at h
  rw [h8] at h; dsimp only at h
  rw [h9] at h; dsimp only at h
  by_cases he : s9 = []
  · rw [if_pos he] at h
    cases h
    subst he
    obtain ⟨e1, v1a, v1b⟩ := matchFillAlign_inv h1
    obtain ⟨e2, v2, _⟩ := optCp_inv h2
    obtain ⟨e3, _, _⟩ := optCp_inv h3
    obtain ⟨e4, _, _⟩ := optCp_inv h4
    obtain ⟨e5, _, n5⟩ := optCp_inv h5
    obtain ⟨e6, v6, w6⟩ := matchDigits_inv h6
    obtain ⟨e7, v7, _⟩ := optCp_inv h7
    obtain ⟨e8, v8a, v8b⟩ := matchPrec_inv h8
    obtain ⟨e9, v9, _⟩ := optCp_inv h9
    have hz := optCp_eq_optB (x := cp 'z') (fun c => by simp) h3
    have hal := optCp_eq_optB (x := cp '#') (fun c => by simp) h4
    have hzp := optCp_eq_optB (x := cp '0') (fun c => by simp) h5
    refine ⟨⟨v1a, v1b, v2, v6, fun hzpf x hx => ?_, v7, v8a, v8b, v9⟩, ?_⟩
    · -- no `0` flag: the width does not begin with `0`
      simp only [Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hzpf
      rw [w6 x hx]
      intro hh
      have := n5 hzpf _ hh
      simp at this
    · rw [renderSpec_eq]
      dsimp only
      simp only [← hz, ← hal, ← hzp]
      subst e1 e2 e3 e4 e5 e6 e7 e8 e9
      simp only [List.append_assoc, List.append_nil]
  · rw [if_neg he] at h; cases h

/-! ## The whole function -/

/-- What `_parse_format_specifier` returns for the pieces `m`, as its docstring (:6262-6277)
and comments describe the dict: fill `' '`, alignment `'>'` and sign `'-'` by default; the
width and precision as ints (`int()` refusing more than 4300 digits); a precision of 0 read as 1
for no type or `g`, `G`, `n`; type `n` becoming `g` with the locale's separator, grouping and
decimal point; otherwise the explicit separator (or none), grouping `[3, 0]` and `'.'`. The
errors, in source order: the `0` flag with a fill, then with an alignment, the digit limits,
then `n` with an explicit separator. -/
def expectedParse (s : List Nat) (m : SpecMatch) (lc : Lconv) : Py FSpec :=
  let isN := m.type = some (cp 'n')
  if m.zeropad ∧ m.fill.isSome then .error (.valueError (specMsg fillConflictMsg s))
  else if m.zeropad ∧ m.align.isSome then .error (.valueError (specMsg alignConflictMsg s))
  else if maxStrDigits < (m.width.getD []).length then
    .error (.valueError (limitToIntMsg (m.width.getD []).length))
  else if maxStrDigits < (m.prec.getD []).length then
    .error (.valueError (limitToIntMsg (m.prec.getD []).length))
  else if isN ∧ m.thousands.isSome then .error (.valueError (specMsg nSepConflictMsg s))
  else .ok {
    fill := m.fill.getD (cp ' '), align := m.align.getD (cp '>'), sign := m.sign.getD (cp '-'),
    noNeg0 := m.noNeg0, alt := m.alt, zeropad := m.zeropad,
    minimumwidth := cpDigitsValue (m.width.getD [])
    thousandsSep := if isN then lc.thousandsSep else m.thousands.toList
    grouping := if isN then lc.grouping else [3, 0]
    decimalPoint := if isN then lc.decimalPoint else [cp '.']
    precision := m.prec.map (fun p =>
      if cpDigitsValue p = 0 ∧ (m.type = none ∨ m.type = some (cp 'g') ∨ m.type = some (cp 'G') ∨ isN)
      then 1 else cpDigitsValue p)
    fracSep := m.fracSep.toList
    type := if isN then some (cp 'g') else m.type }

/-- For every specifier and locale: a string that no valid choice of
`[[fill]align][sign][z][#][0][minimumwidth][,][.precision][type]` pieces spells raises
`ValueError('Invalid format specifier: ' + spec)`; a string that valid pieces spell is parsed
as exactly those pieces (the `0`-flag / width overlap resolved as the flag), giving
`expectedParse`. -/
def ParseSpecExact : Prop :=
  (∀ (s : List Nat) (lc : Lconv), (¬ ∃ m, ValidMatch m ∧ renderSpec m = s) →
    parseSpec s lc = .error (.valueError (specMsg invalidSpecMsg s))) ∧
  (∀ (m : SpecMatch) (lc : Lconv), ValidMatch m →
    parseSpec (renderSpec m) lc = expectedParse (renderSpec m) m lc)

theorem cpDigitsValue_zero : cpDigitsValue [cp '0'] = 0 := by decide

theorem parseSpecExact_proven : ParseSpecExact := by
  refine ⟨fun s lc hn => ?_, fun m lc hv => ?_⟩
  · cases hm : matchSpec s with
    | none => simp [parseSpec, hm]; rfl
    | some m => exact absurd ⟨m, matchSpec_sound s m hm⟩ hn
  · simp only [parseSpec, matchSpec_render m hv, expectedParse]
    generalize renderSpec m = s
    obtain ⟨fill, align, sign, z, alt, zp, w, th, pr, fs, ty⟩ := m
    have hwl : (w.getD [cp '0']).length > maxStrDigits ↔ maxStrDigits < (w.getD []).length := by
      cases w <;> simp [maxStrDigits]
    have hwv : cpDigitsValue (w.getD [cp '0']) = cpDigitsValue (w.getD []) := by
      cases w <;> simp [cpDigitsValue_zero] <;> rfl
    dsimp only
    by_cases c1 : zp = true ∧ fill.isSome = true
    · obtain ⟨rfl, hf⟩ := c1; simp [hf]; rfl
    by_cases c2 : zp = true ∧ align.isSome = true
    · obtain ⟨rfl, ha⟩ := c2
      have hf : fill.isSome = false := by simpa using c1
      simp [hf, ha]; rfl
    rw [if_neg c1, if_neg c2]
    have hfz : zp = true → fill.isSome = false ∧ align.isSome = false := by
      intro h; subst h; exact ⟨by simpa using c1, by simpa using c2⟩
    have hil : intLimit (w.getD [cp '0']).length =
        if maxStrDigits < (w.getD []).length then .error (.valueError (limitToIntMsg (w.getD [cp '0']).length))
        else .ok () := by
      simp only [intLimit]
      by_cases h : maxStrDigits < (w.getD []).length
      · rw [if_pos (hwl.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hwl.mp h')), if_neg h]
    have hwlen : maxStrDigits < (w.getD []).length → (w.getD [cp '0']).length = (w.getD []).length := by
      cases w <;> simp [maxStrDigits]
    cases zp
    next =>
      simp only [Bool.false_eq_true, ite_false]
      rw [hil]
      (by_cases c3 : maxStrDigits < (w.getD []).length
       · rw [if_pos c3, if_pos c3, hwlen c3]; rfl
       · rw [if_neg c3, if_neg c3]
         simp only [bind, Except.bind, hwv]
         cases pr with
         | none =>
           simp only [Option.getD_none, List.length_nil, Nat.not_lt_zero, ite_false, Option.map_none]
           simp only [pure, Except.pure]
           cases fs <;> cases th <;> by_cases cn : ty = some (cp 'n') <;>
             simp [cn, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] <;>
             (try split) <;> simp_all
         | some p =>
           simp only [Option.getD_some, intLimit, gt_iff_lt]
           by_cases c4 : maxStrDigits < p.length
           · rw [if_pos c4, if_pos c4]
           · rw [if_neg c4, if_neg c4]
             simp only [Option.map_some]
             simp only [pure, Except.pure]
             cases fs <;> cases th <;> by_cases cn : ty = some (cp 'n') <;>
               simp [cn, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] <;>
               (try split) <;> simp_all)
    next =>
      obtain ⟨hf, ha⟩ := hfz rfl
      simp only [ite_true, hf, ha, Bool.false_eq_true, ite_false]
      rw [hil]
      (by_cases c3 : maxStrDigits < (w.getD []).length
       · rw [if_pos c3, if_pos c3, hwlen c3]; rfl
       · rw [if_neg c3, if_neg c3]
         simp only [bind, Except.bind, hwv]
         cases pr with
         | none =>
           simp only [Option.getD_none, List.length_nil, Nat.not_lt_zero, ite_false, Option.map_none]
           simp only [pure, Except.pure]
           cases fs <;> cases th <;> by_cases cn : ty = some (cp 'n') <;>
             simp [cn, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] <;>
             (try split) <;> simp_all
         | some p =>
           simp only [Option.getD_some, intLimit, gt_iff_lt]
           by_cases c4 : maxStrDigits < p.length
           · rw [if_pos c4, if_pos c4]
           · rw [if_neg c4, if_neg c4]
             simp only [Option.map_some]
             simp only [pure, Except.pure]
             cases fs <;> cases th <;> by_cases cn : ty = some (cp 'n') <;>
               simp [cn, throw, throwThe, MonadExceptOf.throw, Except.bind, bind] <;>
               (try split) <;> simp_all)

end PyLean.Decimal
