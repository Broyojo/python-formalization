import PyLean.Fractions.ObjNew
import PyLean.Fractions.StrProps

/-!
`Fraction(s)` for a string: `_RATIONAL_FORMAT` (fractions.py:56-68) as a grammar, and the
number a string stands for (fractions.py:252-278).
-/

namespace PyLean.Fractions

open PyLean

/-- Only whitespace (`\s*`). -/
def Ws (l : List Char) : Prop := ∀ c ∈ l, isWs c = true

/-- `\d+(_\d+)*`: digits (any Unicode decimal digit), with single underscores between them. -/
inductive Run : List Char → Prop
  | one {d : Char} : isDigit d = true → Run [d]
  | cons {d : Char} {l : List Char} : isDigit d = true → Run l → Run (d :: l)
  | under {d : Char} {l : List Char} : isDigit d = true → Run l → Run (d :: '_' :: l)

/-- An optional sign as text. -/
def SignOpt (l : List Char) : Prop := l = [] ∨ l = ['+'] ∨ l = ['-']

/-- The exponent part as text: nothing, or `e`/`E`, an optional sign and digits. -/
def ExpPart : Option (List Char) → List Char → Prop
  | none, x => x = []
  | some e, x => ∃ c sg ds, (c = 'e' ∨ c = 'E') ∧ SignOpt sg ∧ Run ds ∧ e = sg ++ ds ∧ x = c :: e

/-- `s` spells the groups `m`: whitespace, a sign, then either `num / den` with whitespace
allowed around the slash, or `num`, `num.`, `num.dec`, `.dec` with an optional exponent, then
whitespace. -/
def Spells (s : List Char) (m : Groups) : Prop :=
  ∃ w1 sg w2, Ws w1 ∧ Ws w2 ∧ SignOpt sg ∧ m.neg = decide (sg = ['-']) ∧
    ((∃ den a b, m.denom = some den ∧ m.decimal = none ∧ m.exp = none ∧ Run m.num ∧ Run den ∧ Ws a ∧ Ws b ∧
        s = w1 ++ (sg ++ (m.num ++ (a ++ '/' :: (b ++ (den ++ w2)))))) ∨
     (m.denom = none ∧ (Run m.num ∨ (m.num = [] ∧ ∃ l, m.decimal = some l ∧ Run l)) ∧
        (∀ l, m.decimal = some l → l = [] ∨ Run l) ∧
        ∃ x, ExpPart m.exp x ∧
          s = w1 ++ (sg ++ (m.num ++ (m.decimal.elim [] ('.' :: ·) ++ (x ++ w2))))))

/-- The number of digits in a run. -/
def digitCount (l : List Char) : Nat := (l.filter isDigit).length

/-- The exponent's value. -/
def expValue : Option (List Char) → Int
  | none => 0
  | some ('-' :: ds) => -digitsValue ds
  | some ('+' :: ds) => digitsValue ds
  | some ds => digitsValue ds

/-- The digits of the fractional part, underscores removed. -/
def decDigits (m : Groups) : List Char := (m.decimal.getD []).filter (· ≠ '_')

/-- The two ints a matched string stands for: `±num/den`, or `±(num + dec/10**k) * 10**e` with
`k` the number of digits of `dec`, over powers of ten; or the 4300-digit `ValueError` of the
first group that is too long, in the order `num`, `den` or `dec`, `exp`. -/
def spelledRatio (m : Groups) : Py (Int × Int) :=
  let sgn : Int := if m.neg then -1 else 1
  let tooLong := fun (k : Nat) => (.error (.valueError (limitToIntMsg k)) : Py (Int × Int))
  if digitCount m.num > maxStrDigits then tooLong (digitCount m.num)
  else match m.denom with
    | some den =>
      if digitCount den > maxStrDigits then tooLong (digitCount den)
      else .ok (sgn * digitsValue m.num, digitsValue den)
    | none =>
      let k := (decDigits m).length
      if k > maxStrDigits then tooLong k
      else if digitCount (m.exp.getD []) > maxStrDigits then tooLong (digitCount (m.exp.getD []))
      else .ok (sgn * ((digitsValue m.num * 10 ^ k + digitsValue (decDigits m)) * 10 ^ (expValue m.exp).toNat),
        10 ^ k * 10 ^ (-expValue m.exp).toNat)

/-- `_RATIONAL_FORMAT` matches exactly the strings of the grammar, with the groups they spell,
and the string branch reads the number `spelledRatio` from them. -/
def StringGrammar : Prop :=
  (∀ s m, matchRational s = some m ↔ Spells s m) ∧ (∀ s m, Spells s m → strRatio m = spelledRatio m)

/-! ## Characters -/

theorem digit_not_ws {c : Char} (h : isDigit c = true) : isWs c = false := by
  cases hw : isWs c with
  | false => rfl
  | true =>
    exfalso
    simp only [isWs, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    simp only [isDigit, digitVal] at h
    generalize c.toNat = n at hw h
    have hn : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 133 ∨
        n = 160 ∨ n = 5760 ∨ n = 8192 ∨ n = 8193 ∨ n = 8194 ∨ n = 8195 ∨ n = 8196 ∨ n = 8197 ∨ n = 8198 ∨
        n = 8199 ∨ n = 8200 ∨ n = 8201 ∨ n = 8202 ∨ n = 8232 ∨ n = 8233 ∨ n = 8239 ∨ n = 8287 ∨ n = 12288 := by omega
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem digit_ne {c : Char} (h : isDigit c = true) :
    c ≠ '_' ∧ c ≠ '-' ∧ c ≠ '+' ∧ c ≠ '.' ∧ c ≠ '/' ∧ c ≠ 'e' ∧ c ≠ 'E' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

theorem ws_ne {c : Char} (h : isWs c = true) :
    isDigit c = false ∧ c ≠ '_' ∧ c ≠ '-' ∧ c ≠ '+' ∧ c ≠ '.' ∧ c ≠ '/' ∧ c ≠ 'e' ∧ c ≠ 'E' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hd : isDigit c with
    | false => rfl
    | true => rw [digit_not_ws hd] at h; cases h
  all_goals (rintro rfl; revert h; decide)

/-! ## Whitespace and runs -/

theorem skipWs_sound (s : List Char) : ∃ w, Ws w ∧ s = w ++ skipWs s := by
  induction s with
  | nil => exact ⟨[], by simp [Ws], rfl⟩
  | cons c t ih =>
    by_cases h : isWs c = true
    · obtain ⟨w, h1, h2⟩ := ih
      refine ⟨c :: w, ?_, ?_⟩
      · intro x hx; rcases List.mem_cons.mp hx with rfl | hx; exact h; exact h1 x hx
      · simp only [skipWs, h, ↓reduceIte, List.cons_append]; rw [← h2]
    · exact ⟨[], by simp [Ws], by simp [skipWs, h]⟩

theorem skipWs_complete (w r : List Char) (hw : Ws w) (hr : ∀ c t, r = c :: t → isWs c = false) :
    skipWs (w ++ r) = r := by
  induction w with
  | nil =>
    cases r with
    | nil => rfl
    | cons c t => simp [skipWs, hr c t rfl]
  | cons c t ih =>
    simp only [List.cons_append, skipWs, hw c (by simp), ↓reduceIte]
    exact ih (fun x hx => hw x (by simp [hx]))

theorem skipWs_all (w : List Char) (hw : Ws w) : skipWs w = [] := by
  have := skipWs_complete w [] hw (by intro c t h; cases h)
  simpa using this

theorem skipWs_nil {s : List Char} (h : skipWs s = []) : Ws s := by
  obtain ⟨w, h1, h2⟩ := skipWs_sound s
  rw [h, List.append_nil] at h2; rw [h2]; exact h1

theorem runTail_sound (s : List Char) : ∀ l r, runTail s = (l, r) →
    s = l ++ r ∧ ∀ d, isDigit d = true → Run (d :: l) := by
  fun_induction runTail s with
  | case1 => intro l r h; cases h; exact ⟨rfl, fun d hd => .one hd⟩
  | case2 c cs hc r0 ih =>
    intro l r h; cases h
    obtain ⟨h1, h2⟩ := ih _ _ rfl
    exact ⟨by rw [List.cons_append, ← h1], fun d hd => .cons hd (h2 c hc)⟩
  | case3 =>
    rename_i ih
    intro l r h; cases h
    obtain ⟨h1, h2⟩ := ih _ _ rfl
    exact ⟨by rw [List.cons_append, List.cons_append, ← h1], fun x hx => .under hx (h2 _ (by assumption))⟩
  | case4 => intro l r h; cases h; exact ⟨rfl, fun d hd => .one hd⟩
  | case5 => intro l r h; cases h; exact ⟨rfl, fun d hd => .one hd⟩
  | case6 => intro l r h; cases h; exact ⟨rfl, fun d hd => .one hd⟩

theorem digitRun_sound (s : List Char) : ∀ l r, digitRun s = (l, r) → s = l ++ r ∧ (l = [] ∨ Run l) := by
  intro l r h
  cases s with
  | nil => cases h; exact ⟨rfl, Or.inl rfl⟩
  | cons c cs =>
    by_cases hc : isDigit c = true
    · simp only [digitRun, hc, ↓reduceIte] at h
      cases h
      obtain ⟨h1, h2⟩ := runTail_sound cs _ _ rfl
      exact ⟨by rw [List.cons_append, ← h1], Or.inr (h2 c hc)⟩
    · simp only [digitRun, hc] at h
      cases h; exact ⟨rfl, Or.inl rfl⟩

/-- What may follow a run: not a digit and not an underscore. -/
def Stop (r : List Char) : Prop := ∀ c t, r = c :: t → isDigit c = false ∧ c ≠ '_'

theorem runTail_stop {r : List Char} (h : Stop r) : runTail r = ([], r) := by
  cases r with
  | nil => rfl
  | cons c t =>
    obtain ⟨h1, h2⟩ := h c t rfl
    unfold runTail; simp [h1, h2]

theorem run_head {l : List Char} (h : Run l) : ∃ c t, l = c :: t ∧ isDigit c = true := by
  cases h with
  | one h => exact ⟨_, _, rfl, h⟩
  | cons h _ => exact ⟨_, _, rfl, h⟩
  | under h _ => exact ⟨_, _, rfl, h⟩

theorem runTail_digit {c : Char} (hc : isDigit c = true) (t : List Char) :
    runTail (c :: t) = (c :: (runTail t).1, (runTail t).2) := by
  conv => lhs; unfold runTail
  simp [hc]

theorem runTail_complete {l : List Char} (hl : Run l) (r : List Char) (hr : Stop r) : runTail (l ++ r) = (l, r) := by
  induction hl with
  | one h => simp [runTail_digit h, runTail_stop hr]
  | cons h _ ih => simp [runTail_digit h, ih]
  | @under d l h hl' ih =>
    obtain ⟨c, t, rfl, hc⟩ := run_head hl'
    rw [List.cons_append, runTail_digit hc] at ih
    have hu : isDigit '_' = false := by decide
    rw [List.cons_append, runTail_digit h, List.cons_append, List.cons_append]
    have : runTail ('_' :: c :: (t ++ r)) = ('_' :: c :: (runTail (t ++ r)).1, (runTail (t ++ r)).2) := by
      conv => lhs; unfold runTail
      simp [hu, hc]
    rw [this]
    simp only [Prod.mk.injEq, List.cons.injEq, true_and] at ih ⊢
    exact ih

theorem digitRun_complete {l : List Char} (hl : Run l) (r : List Char) (hr : Stop r) : digitRun (l ++ r) = (l, r) := by
  have h := runTail_complete hl r hr
  obtain ⟨c, t, rfl, hc⟩ := run_head hl
  rw [List.cons_append, runTail_digit hc] at h
  simp only [List.cons_append, digitRun, hc, ↓reduceIte]
  exact h

theorem digitRun_stop {r : List Char} (h : Stop r) : digitRun r = ([], r) := by
  cases r with
  | nil => rfl
  | cons c t => simp [digitRun, (h c t rfl).1]

theorem stop_ws {w : List Char} (h : Ws w) : Stop w := by
  intro c t e; subst e
  have := ws_ne (h c (by simp)); exact ⟨this.1, this.2.1⟩

theorem stop_append {w r : List Char} (h : Ws w) (hr : Stop r) : Stop (w ++ r) := by
  cases w with
  | nil => exact hr
  | cons c t => intro c' t' e; cases e; have := ws_ne (h c (by simp)); exact ⟨this.1, this.2.1⟩

theorem stop_cons {c : Char} {t : List Char} (h : isDigit c = false ∧ c ≠ '_') : Stop (c :: t) := by
  intro c' t' e; cases e; exact h

/-! ## Signs and exponents -/

theorem splitSign_sound (s : List Char) : ∀ b r, splitSign s = (b, r) →
    ∃ sg, SignOpt sg ∧ b = decide (sg = ['-']) ∧ s = sg ++ r := by
  intro b r h
  unfold splitSign at h
  split at h
  · cases h; exact ⟨['-'], by simp [SignOpt], by decide, rfl⟩
  · cases h; exact ⟨['+'], by simp [SignOpt], by decide, rfl⟩
  · cases h; exact ⟨[], by simp [SignOpt], by decide, rfl⟩

theorem splitSign_complete (sg r : List Char) (h : SignOpt sg) (hr : ∀ c t, r = c :: t → c ≠ '-' ∧ c ≠ '+') :
    splitSign (sg ++ r) = (decide (sg = ['-']), r) := by
  rcases h with rfl | rfl | rfl
  · simp only [List.nil_append]
    unfold splitSign
    split
    · exact absurd rfl (hr _ _ rfl).1
    · exact absurd rfl (hr _ _ rfl).2
    · rfl
  · rfl
  · rfl

theorem expGroup_sound (s : List Char) : ∀ e r, expGroup s = (e, r) → ∃ x, ExpPart e x ∧ s = x ++ r := by
  intro e r h
  unfold expGroup at h
  split at h
  · rename_i c t
    split at h
    · rename_i hc
      have key : ∀ (sg t' : List Char), SignOpt sg → t = sg ++ t' →
          (if (digitRun t').1 = [] then (none, c :: t) else (some (sg ++ (digitRun t').1), (digitRun t').2)) = (e, r) →
          ∃ x, ExpPart e x ∧ c :: t = x ++ r := by
        intro sg t' hsg ht h
        rcases hdr : digitRun t' with ⟨ds, r'⟩
        simp only [hdr] at h
        split at h
        · cases h; exact ⟨[], rfl, rfl⟩
        · rename_i hne
          cases h
          obtain ⟨h1, h2⟩ := digitRun_sound t' _ _ hdr
          refine ⟨c :: (sg ++ ds), ⟨c, sg, _, hc, hsg, h2.resolve_left hne, rfl, rfl⟩, ?_⟩
          rw [ht, List.cons_append, List.append_assoc, ← h1]
      split at h
      rename_i sg t' hm
      split at hm
      · cases hm; exact key ['+'] _ (by simp [SignOpt]) rfl h
      · cases hm; exact key ['-'] _ (by simp [SignOpt]) rfl h
      · cases hm; exact key [] _ (by simp [SignOpt]) rfl h
    · cases h; exact ⟨[], rfl, rfl⟩
  · cases h; exact ⟨[], rfl, rfl⟩

theorem expGroup_complete (e : Option (List Char)) (x w : List Char) (h : ExpPart e x) (hw : Ws w) :
    expGroup (x ++ w) = (e, w) := by
  cases e with
  | none =>
    simp only [ExpPart] at h; subst h
    cases w with
    | nil => rfl
    | cons c t =>
      have := ws_ne (hw c (by simp))
      simp [expGroup, this]
  | some e =>
    obtain ⟨c, sg, ds, hc, hsg, hds, rfl, rfl⟩ := h
    have hd := digitRun_complete hds w (stop_ws hw)
    obtain ⟨d, t, rfl, hdig⟩ := run_head hds
    have hne := digit_ne hdig
    simp only [List.cons_append] at hd
    rcases hsg with rfl | rfl | rfl
    · simp only [List.nil_append, List.cons_append, expGroup, hc, ↓reduceIte]
      split
      · rename_i h; exact absurd (List.cons.inj h).1 hne.2.2.1
      · rename_i h; exact absurd (List.cons.inj h).1 hne.2.1
      · simp [hd]
    · simp [expGroup, hc, hd]
    · simp [expGroup, hc, hd]

/-! ## The whole pattern -/

theorem lookahead_sound {s : List Char} (h : lookahead s = true) :
    ∃ c t, s = c :: t ∧ (isDigit c = true ∨ (c = '.' ∧ ∃ d t', t = d :: t' ∧ isDigit d = true)) := by
  cases s with
  | nil => cases h
  | cons c t =>
    refine ⟨c, t, rfl, ?_⟩
    simp only [lookahead, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right; refine ⟨h1, ?_⟩
      cases t with
      | nil => cases h2
      | cons d t' => exact ⟨d, t', rfl, h2⟩

/-- The slash branch, as a function. -/
def slashPart (s3 : List Char) : Option (List Char) := match skipWs s3 with
  | '/' :: r =>
    let (den, r') := digitRun (skipWs r)
    if den ≠ [] ∧ skipWs r' = [] then some den else none
  | _ => none

/-- The point branch, as a function. -/
def pointPart (s3 : List Char) : Option (List Char) × List Char := match s3 with
  | '.' :: r => let (ds, r') := digitRun r; (some ds, r')
  | r => (none, r)

theorem matchRational_eq (s : List Char) : matchRational s =
    let (neg, s2) := splitSign (skipWs s)
    if !lookahead s2 then none
    else
      let (num, s3) := digitRun s2
      match slashPart s3 with
      | some den => some ⟨neg, num, some den, none, none⟩
      | none =>
        if skipWs s3 = [] then some ⟨neg, num, none, none, none⟩
        else
          let (dec, s4) := pointPart s3
          let (ex, s5) := expGroup s4
          if skipWs s5 = [] then some ⟨neg, num, none, dec, ex⟩ else none := rfl

theorem slashPart_sound {s3 den : List Char} (h : slashPart s3 = some den) :
    Run den ∧ ∃ a b w, Ws a ∧ Ws b ∧ Ws w ∧ s3 = a ++ '/' :: (b ++ (den ++ w)) := by
  unfold slashPart at h
  obtain ⟨a, ha, he⟩ := skipWs_sound s3
  split at h
  · rename_i r hr
    rcases hd : digitRun (skipWs r) with ⟨dn, r'⟩
    simp only [hd] at h
    split at h
    · rename_i hc; cases h
      obtain ⟨b, hb, hbe⟩ := skipWs_sound r
      obtain ⟨d1, d2⟩ := digitRun_sound _ _ _ hd
      exact ⟨d2.resolve_left hc.1, a, b, r', ha, hb, skipWs_nil hc.2, by rw [← d1, ← hbe, ← hr]; exact he⟩
    · cases h
  · cases h

theorem pointPart_sound (s3 : List Char) : ∀ dec s4, pointPart s3 = (dec, s4) →
    s3 = dec.elim [] ('.' :: ·) ++ s4 ∧ (∀ l, dec = some l → l = [] ∨ Run l) := by
  intro dec s4 h
  unfold pointPart at h
  split at h
  · rename_i r
    rcases hd : digitRun r with ⟨ds, r'⟩
    simp only [hd] at h; cases h
    obtain ⟨d1, d2⟩ := digitRun_sound _ _ _ hd
    exact ⟨by simp [d1], by intro l hl; cases hl; exact d2⟩
  · cases h; exact ⟨rfl, by simp⟩

theorem match_sound {s : List Char} {m : Groups} (h : matchRational s = some m) : Spells s m := by
  rw [matchRational_eq] at h
  obtain ⟨w1, hw1, he1⟩ := skipWs_sound s
  rcases hs : splitSign (skipWs s) with ⟨neg, s2⟩
  obtain ⟨sg, hsg, hneg, he2⟩ := splitSign_sound _ _ _ hs
  rcases hd : digitRun s2 with ⟨num, s3⟩
  obtain ⟨he3, hnum⟩ := digitRun_sound _ _ _ hd
  simp only [hs, hd] at h
  split at h
  · cases h
  rename_i hla
  have hla : lookahead s2 = true := by simpa using hla
  obtain ⟨c, t, hct, hla⟩ := lookahead_sound hla
  -- an empty numerator is followed by `.digit`
  have hempty : num = [] → ∃ d t', s3 = '.' :: d :: t' ∧ isDigit d = true := by
    intro h0; subst h0
    rw [List.nil_append] at he3; subst he3
    rcases hla with h1 | ⟨rfl, d, t', rfl, h2⟩
    · rw [hct] at hd; simp [digitRun, h1] at hd
    · exact ⟨d, t', hct, h2⟩
  split at h
  · rename_i den hsl; cases h
    obtain ⟨h1, a, b, w, ha, hb, hw, he4⟩ := slashPart_sound hsl
    refine ⟨w1, sg, w, hw1, hw, hsg, hneg, Or.inl ⟨den, a, b, rfl, rfl, rfl, ?_, h1, ha, hb, ?_⟩⟩
    · rcases hnum with h0 | h0
      · exfalso
        obtain ⟨d, t', h2, -⟩ := hempty h0
        rw [h2] at hsl; revert hsl
        have : isWs '.' = false := by decide
        simp [slashPart, skipWs, this]
      · exact h0
    · rw [← he4, ← he3, ← he2]; exact he1
  · split at h
    · rename_i hz; cases h
      refine ⟨w1, sg, s3, hw1, skipWs_nil hz, hsg, hneg, Or.inr ⟨rfl, ?_, by simp, [], rfl, ?_⟩⟩
      · rcases hnum with h0 | h0
        · exfalso
          obtain ⟨d, t', h2, -⟩ := hempty h0
          have : isWs '.' = false := by decide
          rw [h2] at hz; simp [skipWs, this] at hz
        · exact Or.inl h0
      · simp only [Option.elim, List.nil_append]; rw [← he3, ← he2]; exact he1
    · rcases hp : pointPart s3 with ⟨dec, s4⟩
      rcases hx : expGroup s4 with ⟨ex, s5⟩
      simp only [hp, hx] at h
      split at h
      · rename_i hz; cases h
        obtain ⟨p1, p2⟩ := pointPart_sound _ _ _ hp
        obtain ⟨x, x1, x2⟩ := expGroup_sound _ _ _ hx
        refine ⟨w1, sg, s5, hw1, skipWs_nil hz, hsg, hneg, Or.inr ⟨rfl, ?_, p2, x, x1, ?_⟩⟩
        · rcases hnum with h0 | h0
          · right; refine ⟨h0, ?_⟩
            obtain ⟨d, t', h2, h3⟩ := hempty h0
            rw [h2] at hp
            simp only [pointPart, digitRun, h3, ↓reduceIte, Prod.mk.injEq] at hp
            exact ⟨_, hp.1.symm, (runTail_sound t' _ _ rfl).2 d h3⟩
          · exact Or.inl h0
        · dsimp only; rw [← x2, ← p1, ← he3, ← he2]; exact he1
      · cases h

theorem match_complete {s : List Char} {m : Groups} (h : Spells s m) : matchRational s = some m := by
  obtain ⟨neg, num, denom, decimal, exp⟩ := m
  obtain ⟨w1, sg, w2, hw1, hw2, hsg, hneg, h⟩ := h
  dsimp only at hneg h
  have start : ∀ r c t, r = c :: t → isWs c = false → c ≠ '-' → c ≠ '+' →
      splitSign (skipWs (w1 ++ (sg ++ r))) = (neg, r) := by
    intro r c t e h1 h2 h3
    rw [skipWs_complete w1 _ hw1, hneg, splitSign_complete sg r hsg]
    · intro c' t' e'; rw [e] at e'; cases e'; exact ⟨h2, h3⟩
    · intro c' t' e'
      rcases hsg with rfl | rfl | rfl
      · rw [List.nil_append, e] at e'; cases e'; exact h1
      · cases e'; decide
      · cases e'; decide
  rcases h with ⟨den, a, b, rfl, rfl, rfl, hnum, hden, ha, hb, rfl⟩ | ⟨rfl, hnum, hdec, x, hx, rfl⟩
  · obtain ⟨c, t, hc, hcd⟩ := run_head hnum
    have hne := digit_ne hcd
    obtain ⟨c', t', hc', hcd'⟩ := run_head hden
    have h1 := start (num ++ (a ++ '/' :: (b ++ (den ++ w2)))) c _ (by rw [hc]; rfl) (digit_not_ws hcd) hne.2.1 hne.2.2.1
    have h2 : lookahead (num ++ (a ++ '/' :: (b ++ (den ++ w2)))) = true := by rw [hc]; simp [lookahead, hcd]
    have h3 := digitRun_complete hnum (a ++ '/' :: (b ++ (den ++ w2))) (stop_append ha (stop_cons (by decide)))
    have h4 : slashPart (a ++ '/' :: (b ++ (den ++ w2))) = some den := by
      unfold slashPart
      rw [skipWs_complete a _ ha (by intro c t e; cases e; decide)]
      show (if (digitRun (skipWs (b ++ (den ++ w2)))).1 ≠ [] ∧ skipWs (digitRun (skipWs (b ++ (den ++ w2)))).2 = []
        then some (digitRun (skipWs (b ++ (den ++ w2)))).1 else none) = some den
      rw [skipWs_complete b (den ++ w2) hb (by intro c t e; rw [hc'] at e; cases e; exact digit_not_ws hcd'),
        digitRun_complete hden w2 (stop_ws hw2)]
      simp [skipWs_all w2 hw2, hc']
    rw [matchRational_eq]
    simp only [h1, h2, h3, h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · -- the rest after the numerator
    generalize hs3 : decimal.elim [] ('.' :: ·) ++ (x ++ w2) = s3
    have hxhead : ∀ c t, x = c :: t → c = 'e' ∨ c = 'E' := by
      intro c t e
      cases exp with
      | none => simp only [ExpPart] at hx; rw [hx] at e; cases e
      | some _ => obtain ⟨c0, _, _, h0, _, _, _, h1⟩ := hx; rw [h1] at e; cases e; exact h0
    have hxw : ∀ c t, x ++ w2 = c :: t → isWs c = true ∨ c = 'e' ∨ c = 'E' := by
      intro c t e
      cases x with
      | nil => left; rw [List.nil_append] at e; exact hw2 c (by simp [e])
      | cons c0 t0 => cases e; exact Or.inr (hxhead c t0 rfl)
    have hxstop : Stop (x ++ w2) := by
      intro c t e
      rcases hxw c t e with h | rfl | rfl
      · have := ws_ne h; exact ⟨this.1, this.2.1⟩
      · decide
      · decide
    have hstop : Stop s3 := by
      rw [← hs3]
      cases decimal with
      | none => exact hxstop
      | some l => exact stop_cons (by decide)
    have hpoint : pointPart s3 = (decimal, x ++ w2) := by
      rw [← hs3]
      cases decimal with
      | none =>
        simp only [Option.elim, List.nil_append]
        unfold pointPart
        split
        · rename_i r e
          rcases hxw _ _ e with h | h | h
          · exact absurd rfl (ws_ne h).2.2.2.2.1
          · cases h
          · cases h
        · rfl
      | some l =>
        simp only [Option.elim, List.cons_append, pointPart]
        rcases hdec l rfl with rfl | hl
        · simp [digitRun_stop hxstop]
        · simp [digitRun_complete hl _ hxstop]
    have hslash : slashPart s3 = none := by
      have : ∀ r, skipWs s3 ≠ '/' :: r := by
        intro r e
        obtain ⟨w, hw, he⟩ := skipWs_sound s3
        rw [e] at he
        have hp := hpoint
        cases w with
        | nil =>
          rw [List.nil_append] at he
          rw [← hs3] at he
          cases decimal with
          | some l => cases he
          | none =>
            rcases hxw _ _ he with h | h | h
            · exact absurd rfl (ws_ne h).2.2.2.2.2.1
            · cases h
            · cases h
        | cons c t =>
          rw [← hs3] at he
          have hcw := hw c (by simp)
          cases decimal with
          | some l =>
            simp only [Option.elim, List.cons_append] at he
            rw [← (List.cons.inj he).1] at hcw; exact absurd hcw (by decide)
          | none =>
            simp only [Option.elim, List.nil_append] at he
            cases hx' : x with
            | cons c0 t0 =>
              rw [hx'] at he
              rw [← (List.cons.inj he).1] at hcw
              rcases hxhead _ _ hx' with h | h <;> rw [h] at hcw <;> exact absurd hcw (by decide)
            | nil =>
              rw [hx', List.nil_append] at he
              have : '/' ∈ w2 := by rw [he]; simp
              exact absurd rfl (ws_ne (hw2 _ this)).2.2.2.2.2.1
      unfold slashPart
      split
      · rename_i e; exact absurd e (this _)
      · rfl
    have hexp := expGroup_complete exp x w2 hx hw2
    have hz : skipWs s3 = [] → decimal = none ∧ exp = none := by
      intro e
      have hall := skipWs_nil e
      rw [← hs3] at hall
      cases decimal with
      | some l => exact absurd (hall '.' (by simp)) (by decide)
      | none =>
        refine ⟨rfl, ?_⟩
        cases exp with
        | none => rfl
        | some e0 =>
          obtain ⟨c0, _, _, h0, _, _, _, h1⟩ := hx
          have := hall c0 (by simp [h1])
          rcases h0 with rfl | rfl <;> exact absurd this (by decide)
    have fin : ∀ s2, splitSign (skipWs (w1 ++ (sg ++ s2))) = (neg, s2) → lookahead s2 = true →
        digitRun s2 = (num, s3) → matchRational (w1 ++ (sg ++ s2)) = some ⟨neg, num, none, decimal, exp⟩ := by
      intro s2 h1 h2 h3
      rw [matchRational_eq]
      simp only [h1, h2, h3, hslash, hpoint, hexp, skipWs_all w2 hw2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i e; obtain ⟨rfl, rfl⟩ := hz e; rfl
      · rfl
    rcases hnum with hnum | ⟨rfl, l, rfl, hl⟩
    · obtain ⟨c, t, hc, hcd⟩ := run_head hnum
      have hne := digit_ne hcd
      exact fin _ (start _ c _ (by rw [hc]; rfl) (digit_not_ws hcd) hne.2.1 hne.2.2.1) (by rw [hc]; simp [lookahead, hcd])
        (digitRun_complete hnum _ hstop)
    · obtain ⟨c, t, hc, hcd⟩ := run_head hl
      refine fin _ (start _ '.' _ (by rw [← hs3]; rfl) (by decide) (by decide) (by decide)) ?_ (digitRun_stop hstop)
      rw [← hs3, hc]; simp [lookahead, hcd]

/-! ## The value -/

theorem run_pyInt {l : List Char} (h : Run l) : pyIntOfDigits l =
    if digitCount l > maxStrDigits then .error (.valueError (limitToIntMsg (digitCount l))) else .ok (digitsValue l) := by
  obtain ⟨c, t, rfl, hc⟩ := run_head h
  have hne := digit_ne hc
  have hs := splitSign_complete [] (c :: t) (Or.inl rfl) (by intro c' t' e; cases e; exact ⟨hne.2.1, hne.2.2.1⟩)
  simp only [List.nil_append] at hs
  simp only [pyIntOfDigits, hs]
  rfl

theorem run_filter {l : List Char} (h : Run l) : Run (l.filter (· ≠ '_')) ∧
    l.filter isDigit = l.filter (· ≠ '_') := by
  have hu : isDigit '_' = false := by decide
  induction h with
  | one h => have := (digit_ne h).1; simp [this, h]; exact .one h
  | cons h _ ih => have := (digit_ne h).1; simp [this, h]; simp at ih; exact ⟨.cons h ih.1, ih.2⟩
  | under h _ ih => have := (digit_ne h).1; simp [this, h, hu]; simp at ih; exact ⟨.cons h ih.1, ih.2⟩

theorem strRatio_eq {s : List Char} {m : Groups} (h : Spells s m) : strRatio m = spelledRatio m := by
  obtain ⟨neg, num, denom, decimal, exp⟩ := m
  obtain ⟨w1, sg, w2, -, -, -, -, h⟩ := h
  dsimp only at h
  have hnumv : (num = [] ∨ Run num) → pyIntOfDigits (if num = [] then ['0'] else num) =
      if digitCount num > maxStrDigits then .error (.valueError (limitToIntMsg (digitCount num)))
      else .ok (digitsValue num) := by
    rintro (rfl | h)
    · rfl
    · obtain ⟨c, t, rfl, -⟩ := run_head h
      simp only [List.cons_ne_nil, ↓reduceIte]; exact run_pyInt h
  have hsgn : ∀ a : Int, (if neg = true then -a else a) = (if neg = true then -1 else 1) * a := by
    intro a; cases neg <;> simp
  rcases h with ⟨den, a, b, rfl, rfl, rfl, hnum, hden, -, -, -⟩ | ⟨rfl, hnum, hdec, x, hx, -⟩
  · simp only [strRatio, spelledRatio, hnumv (Or.inr hnum), run_pyInt hden]
    by_cases h1 : digitCount num > maxStrDigits
    · simp only [h1, ↓reduceIte]; rfl
    by_cases h2 : digitCount den > maxStrDigits
    · simp only [h1, h2, ↓reduceIte]; rfl
    simp only [h1, h2, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    cases neg <;> simp
  · have hnum' : num = [] ∨ Run num := by rcases hnum with h | ⟨h, -⟩; exact Or.inr h; exact Or.inl h
    -- the fractional digits
    have hdecv : ∀ dec, decimal = some dec → dec ≠ [] → pyIntOfDigits (dec.filter (· ≠ '_')) =
        if (dec.filter (· ≠ '_')).length > maxStrDigits then
          .error (.valueError (limitToIntMsg (dec.filter (· ≠ '_')).length))
        else .ok (digitsValue (dec.filter (· ≠ '_'))) := by
      intro dec hd hne
      obtain ⟨f1, f2⟩ := run_filter ((hdec dec hd).resolve_left hne)
      have hcnt : digitCount (dec.filter (· ≠ '_')) = (dec.filter (· ≠ '_')).length := by
        unfold digitCount
        rw [← f2, List.filter_filter]; simp
      rw [run_pyInt f1, hcnt]
    -- the exponent
    have hexpv : ∀ e, exp = some e → pyIntOfDigits e =
        if digitCount e > maxStrDigits then .error (.valueError (limitToIntMsg (digitCount e))) else .ok (expValue (some e)) := by
      intro e he
      subst he
      obtain ⟨c, sg, ds, -, hsg, hds, rfl, -⟩ := hx
      obtain ⟨c, t, rfl, hc⟩ := run_head hds
      have hne := digit_ne hc
      have hs := splitSign_complete sg (c :: t) hsg (by intro c' t' e; cases e; exact ⟨hne.2.1, hne.2.2.1⟩)
      have p1 : isDigit '+' = false := by decide
      have p2 : isDigit '-' = false := by decide
      have hev : expValue (some (c :: t)) = digitsValue (c :: t) := by
        unfold expValue
        split
        · rename_i h; cases h
        · rename_i h; simp only [Option.some.injEq] at h; exact absurd (List.cons.inj h).1 hne.2.1
        · rename_i h; simp only [Option.some.injEq] at h; exact absurd (List.cons.inj h).1 hne.2.2.1
        · rename_i h; simp only [Option.some.injEq] at h; rw [h]
      rcases hsg with rfl | rfl | rfl
      · rw [List.nil_append, hev]; exact run_pyInt hds
      · have : digitCount (['+'] ++ c :: t) = digitCount (c :: t) := by simp [digitCount, p1]
        simp only [pyIntOfDigits, hs, this]; rfl
      · have : digitCount (['-'] ++ c :: t) = digitCount (c :: t) := by simp [digitCount, p2]
        simp only [pyIntOfDigits, hs, this]; rfl
    have hmax : ¬ (0 > maxStrDigits) := by decide
    simp only [strRatio, spelledRatio, hnumv hnum', ← hsgn]
    by_cases h1 : digitCount num > maxStrDigits
    · simp only [h1, ↓reduceIte]; rfl
    simp only [h1, ↓reduceIte, bind, Except.bind]
    -- the common end: numerator `N` over `K`, then the exponent
    have fin : ∀ N K : Int, (match exp with
          | none => (.ok (if neg = true then -N else N, K) : Py (Int × Int))
          | some e => match pyIntOfDigits e with
            | .error err => .error err
            | .ok v => if v ≥ 0 then .ok (if neg = true then -(N * 10 ^ v.toNat) else N * 10 ^ v.toNat, K)
                else .ok (if neg = true then -N else N, K * 10 ^ (-v).toNat)) =
        if digitCount (exp.getD []) > maxStrDigits then .error (.valueError (limitToIntMsg (digitCount (exp.getD []))))
        else .ok (if neg = true then -(N * 10 ^ (expValue exp).toNat) else N * 10 ^ (expValue exp).toNat, K * 10 ^ (-expValue exp).toNat) := by
      intro N K
      cases exp with
      | none =>
        have : ¬ digitCount [] > maxStrDigits := hmax
        simp only [Option.getD_none, this, ↓reduceIte]
        simp [expValue]
      | some e =>
        simp only [hexpv e rfl, Option.getD_some]
        by_cases h2 : digitCount e > maxStrDigits
        · simp only [h2, ↓reduceIte]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : expValue (some e) ≥ 0
          · have : (-expValue (some e)).toNat = 0 := by omega
            simp [h3, this]
          · have : (expValue (some e)).toNat = 0 := by omega
            simp [h3, this]
    cases decimal with
    | none =>
      have := fin (digitsValue num) 1
      simp only [decDigits, Option.getD_none, List.filter_nil, List.length_nil, hmax, ↓reduceIte, digitsValue,
        List.foldl_nil, Int.natCast_zero, Int.pow_zero, Int.mul_one, Int.add_zero] at this ⊢
      rw [← this]
      cases exp with
      | none => cases neg <;> rfl
      | some e =>
        dsimp only
        cases pyIntOfDigits e with
        | error err => rfl
        | ok v => by_cases h3 : v ≥ 0 <;> cases neg <;> simp [h3, pure, Except.pure]
    | some dec =>
      by_cases hne : dec = []
      · subst hne
        have := fin (digitsValue num) 1
        simp only [decDigits, Option.getD_some, List.filter_nil, List.length_nil, hmax, ↓reduceIte, digitsValue,
          List.foldl_nil, Int.natCast_zero, Int.pow_zero, Int.mul_one, Int.add_zero] at this ⊢
        rw [← this]
        cases exp with
        | none => cases neg <;> rfl
        | some e =>
          dsimp only
          cases pyIntOfDigits e with
          | error err => rfl
          | ok v => by_cases h3 : v ≥ 0 <;> cases neg <;> simp [h3, pure, Except.pure]
      · have hd := hdecv dec rfl hne
        simp only [decDigits, Option.getD_some]
        obtain ⟨f, hf⟩ : ∃ f, dec.filter (· ≠ '_') = f := ⟨_, rfl⟩
        simp only [hf] at hd ⊢
        have := fin (digitsValue num * 10 ^ f.length + digitsValue f) (10 ^ f.length)
        by_cases h2 : f.length > maxStrDigits
        · simp only [ne_eq, hne, not_false_eq_true, h2, ↓reduceIte] at hd ⊢
          simp only [hd]
        · simp only [h2, ↓reduceIte] at hd ⊢
          rw [← this]
          simp only [ne_eq, hne, not_false_eq_true, ↓reduceIte, hd]
          cases exp with
          | none => cases neg <;> simp [pure, Except.pure]
          | some e =>
            dsimp only
            cases pyIntOfDigits e with
            | error err => rfl
            | ok v => by_cases h3 : v ≥ 0 <;> cases neg <;> simp [h3, pure, Except.pure]

theorem stringGrammar_proven : StringGrammar :=
  ⟨fun _ _ => ⟨match_sound, match_complete⟩, fun _ _ => strRatio_eq⟩

end PyLean.Fractions

namespace PyLean.Fractions.Obj

open PyLean PyLean.Binary64

/-- `cls(s)` for every string `s` and concrete `cls`. A string outside the grammar is the
`ValueError` `Invalid literal for Fraction: <repr(s)>` (an exception of `repr` propagates). A
string that spells the groups `m` stands for the ratio `spelledRatio m`: its digit-limit
`ValueError` propagates, a zero denominator (`'1/0'`) is the `ZeroDivisionError`, and otherwise
the new object of class `cls` holds the ratio in lowest terms with a positive denominator. -/
def NewString : Prop :=
  StringGrammar ∧
  ∀ (rt : Rt) (D : DecTwin) (c : Nat) (w : W) (s : List Char), (rt.cls c).abstract = [] →
    ((∀ m, ¬Spells s m) →
      (∀ e w1, rt.repr (.str s) w = .error e w1 → newF rt D c (.str s) .none w = .error e w1) ∧
      (∀ r w1, rt.repr (.str s) w = .ok r w1 → newF rt D c (.str s) .none w =
        .error (.valueError (String.ofList ("Invalid literal for Fraction: ".toList ++ r))) w1)) ∧
    (∀ m, Spells s m →
      (∀ e, spelledRatio m = .error e → newF rt D c (.str s) .none w = .error e w) ∧
      (∀ n d, spelledRatio m = .ok (n, d) → ReducedInto c n d w (newF rt D c (.str s) .none w)))

theorem newString_proven : NewString := by
  refine ⟨stringGrammar_proven, fun rt D c w s h => ?_⟩
  have key : StringInto rt c (.str s) s w (newF rt D c (.str s) .none w) :=
    (newOneArg_proven rt D c w h).2.2.2.2.2.2.2.2.1 s
  refine ⟨fun hs => key.1 ?_, fun m hm => ?_⟩
  · cases hm : matchRational s with
    | none => rfl
    | some m => exact absurd (match_sound hm) (hs m)
  · rw [← strRatio_eq hm]; exact key.2 m (match_complete hm)

end PyLean.Fractions.Obj
