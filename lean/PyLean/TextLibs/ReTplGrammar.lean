import PyLean.TextLibs.ReParserWrong

/-!
The grammar of a replacement template (`parse_template`, `Lib/re/_parser.py:989-1065`), as rules on the text alone:
which templates are read, and as what. `TemplateLaw` has the exceptions of the others.
-/

namespace PyLean.TextLibs.Re.Psr

open PyLean PyLean.TextLibs.Re
open PyLean.UnicodeObj (pyUnicodeIsIdentifier scanIdentifier isXidStart isXidContinue)

/-- The next character is not one of these. -/
def Stops (set : Nat → Bool) (r : Str) : Prop := ∀ c, r.head? = some c → set c = false

/-- The pieces of a template: `lim` is `sys.get_int_max_str_digits()`, `gs` the number of groups, `gi` the names. `istext` is true for a str template. -/
inductive Tpl (lim gs : Nat) (gi : List (Str × Nat)) (istext : Bool) : Str → List Piece → Prop
  | done : Tpl lim gs gi istext [] []
  /-- A character other than a backslash is itself. -/
  | char {c r ps} (h : c ≠ 92) (hr : Tpl lim gs gi istext r ps) : Tpl lim gs gi istext (c :: r) (.text [c] :: ps)
  /-- \a \b \f \n \r \t \v and the double backslash -/
  | esc {c v r ps} (h : (c, v) ∈ [(97, 7), (98, 8), (102, 12), (110, 10), (114, 13), (116, 9), (118, 11), (92, 92)]) (hr : Tpl lim gs gi istext r ps) : Tpl lim gs gi istext (92 :: c :: r) (.text [v] :: ps)
  /-- A backslash before a character that is no ASCII letter or digit and no backslash is kept. -/
  | keep {c r ps} (h1 : isLetter c = false) (h2 : isDigit c = false) (h3 : c ≠ 92) (hr : Tpl lim gs gi istext r ps) : Tpl lim gs gi istext (92 :: c :: r) (.text [92, c] :: ps)
  /-- \0 with the octal digits after it, at most two -/
  | zero {d r ps} (h1 : ∀ c ∈ d, isOct c = true) (h2 : d.length = 2 ∨ d.length < 2 ∧ Stops isOct r) (hr : Tpl lim gs gi istext r ps) : Tpl lim gs gi istext (92 :: 48 :: d ++ r) (.text [intOf 8 d] :: ps)
  /-- Three octal digits, the first not 0, up to 0o377 -/
  | octal {c d e r ps} (h1 : isOct c = true ∧ isOct d = true ∧ isOct e = true) (h2 : c ≠ 48) (h3 : ((c - 48) * 8 + (d - 48)) * 8 + (e - 48) < 256) (hr : Tpl lim gs gi istext r ps) :
      Tpl lim gs gi istext (92 :: c :: d :: e :: r) (.text [((c - 48) * 8 + (d - 48)) * 8 + (e - 48)] :: ps)
  /-- A group of one digit, with no digit after it -/
  | one {c r ps} (h1 : isDigit c = true) (h2 : c ≠ 48) (h3 : Stops isDigit r) (h4 : c - 48 ≤ gs) (hr : Tpl lim gs gi istext r ps) : Tpl lim gs gi istext (92 :: c :: r) (.group (c - 48) :: ps)
  /-- A group of two digits, which with the next character are not three octal ones -/
  | two {c d r ps} (h1 : isDigit c = true ∧ isDigit d = true) (h2 : c ≠ 48) (h3 : isOct c = true → isOct d = true → Stops isOct r) (h4 : (c - 48) * 10 + (d - 48) ≤ gs) (hr : Tpl lim gs gi istext r ps) :
      Tpl lim gs gi istext (92 :: c :: d :: r) (.group ((c - 48) * 10 + (d - 48)) :: ps)
  /-- \g<number>, with ASCII digits -/
  | number {n r ps} (h1 : n ≠ []) (h2 : ∀ c ∈ n, isDigit c = true) (h3 : lim = 0 ∨ n.length ≤ lim) (h4 : intOf 10 n < MAXGROUPS) (h5 : intOf 10 n ≤ gs) (hr : Tpl lim gs gi istext r ps) :
      Tpl lim gs gi istext (92 :: 103 :: 60 :: (n ++ 62 :: r)) (.group (intOf 10 n) :: ps)
  /-- \g<name>, with an identifier (of ASCII in a bytes template) that is in `groupindex` -/
  | name {n g r ps} (h1 : pyUnicodeIsIdentifier n = true) (h2 : istext = true ∨ ∀ c ∈ n, c < 128) (h3 : gi.lookup n = some g) (h4 : g ≤ gs) (hr : Tpl lim gs gi istext r ps) :
      Tpl lim gs gi istext (92 :: 103 :: 60 :: (n ++ 62 :: r)) (.group g :: ps)

theorem scanCont_le : ∀ (s : Str) (i : Nat), UnicodeObj.scanContinue i s ≤ i + s.length ∧ (UnicodeObj.scanContinue i s = i + s.length → ∀ d ∈ s, isXidContinue d = true)
  | [], i => by simp [UnicodeObj.scanContinue]
  | c :: s, i => by
    unfold UnicodeObj.scanContinue
    have ih := scanCont_le s (i + 1)
    by_cases h : isXidContinue c = true
    · simp only [h, List.length_cons]
      refine ⟨by simp; omega, fun e d hd => ?_⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact h
      · exact ih.2 (by simp at e; omega) d hd
    · simp only [h, List.length_cons]
      exact ⟨by simp, fun e => by simp at e⟩
theorem ident_chars {s : Str} (h : pyUnicodeIsIdentifier s = true) : s ≠ [] ∧ ∀ d ∈ s, isXidStart d = true ∨ d = 95 ∨ isXidContinue d = true := by
  unfold pyUnicodeIsIdentifier at h
  cases s with
  | nil => simp at h
  | cons c r =>
    refine ⟨by simp, ?_⟩
    simp only [scanIdentifier, Bool.and_eq_true, beq_iff_eq] at h
    split at h
    · simp at h
    · rename_i hc
      intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · by_cases hs : isXidStart d = true
        · exact .inl hs
        · right; left; simp [hs] at hc; exact hc
      · exact .inr (.inr ((scanCont_le r 1).2 (by have := h.2; simp at this; omega) d hd))
theorem ident_ne {s : Str} (h : pyUnicodeIsIdentifier s = true) : 62 ∉ s ∧ 92 ∉ s := by
  have := (ident_chars h).2
  constructor
  · intro hm; exact absurd (this 62 hm) (by decide +kernel)
  · intro hm; exact absurd (this 92 hm) (by decide +kernel)
theorem split_of : ∀ {n r : Str}, 62 ∉ n → 92 ∉ n → untilSplit 62 (n ++ 62 :: r) = (n, 62 :: r)
  | [], [], _, _ => by simp [untilSplit]
  | [], _ :: _, _, _ => by simp [untilSplit]
  | c :: n, r, h1, h2 => by
    have hc : c ≠ 92 ∧ c ≠ 62 := ⟨fun e => h2 (by simp [e]), fun e => h1 (by simp [e])⟩
    have ih := split_of (n := n) (r := r) (fun h => h1 (by simp [h])) (fun h => h2 (by simp [h]))
    obtain ⟨d, m, hd⟩ : ∃ d m, n ++ 62 :: r = d :: m := by cases n <;> simp
    rw [List.cons_append, hd, untilSplit, if_neg hc.1, if_neg hc.2, ← hd, ih]
theorem while_of {set : Nat → Bool} {k : Nat} {d r : Str} (h1 : ∀ c ∈ d, set c = true ∧ c ≠ 92) (h2 : d.length = k ∨ d.length < k ∧ Stops set r) : whileText set k (d ++ r) = d := by
  unfold whileText
  rw [List.take_append]
  rcases h2 with h2 | ⟨h2, h3⟩
  · subst h2
    simp only [List.take_length, Nat.sub_self, List.take_zero, List.append_nil]
    have := List.takeWhile_append_of_pos (p := fun c => set c && c != 92) (l₁ := d) (l₂ := []) (fun c hc => by simp [h1 c hc])
    simpa using this
  · rw [List.take_of_length_le (by omega), List.takeWhile_append_of_pos (fun c hc => by simp [h1 c hc])]
    cases r with
    | nil => simp
    | cons c r =>
      have := h3 c rfl
      obtain ⟨m, hm⟩ : ∃ m, k - d.length = m + 1 := ⟨k - d.length - 1, by omega⟩
      rw [hm, List.take_succ_cons, List.takeWhile_cons, if_neg (by simp [this]), List.append_nil]
theorem while_split {set : Nat → Bool} {k : Nat} {s : Str} (hset : set 92 = false) : ∃ r, s = whileText set k s ++ r ∧ (∀ c ∈ whileText set k s, set c = true) ∧ ((whileText set k s).length = k ∨ (whileText set k s).length < k ∧ Stops set r) := by
  induction k generalizing s with
  | zero => exact ⟨s, by simp [whileText], by simp [whileText], .inl (by simp [whileText])⟩
  | succ k ih =>
    cases s with
    | nil => exact ⟨[], by simp [whileText], by simp [whileText], .inr ⟨by simp [whileText], fun c h => by cases h⟩⟩
    | cons c s =>
      have hw : whileText set (k + 1) (c :: s) = if set c = true then c :: whileText set k s else [] := by
        unfold whileText; rw [List.take_succ_cons, List.takeWhile_cons]
        by_cases hc : set c = true
        · have : c ≠ 92 := fun e => by rw [e, hset] at hc; cases hc
          simp [hc, this]
        · simp [hc]
      rw [hw]
      by_cases hc : set c = true
      · rw [if_pos hc]
        obtain ⟨r, h1, h2, h3⟩ := ih (s := s)
        refine ⟨r, by rw [List.cons_append, ← h1], fun d hd => ?_, ?_⟩
        · rcases List.mem_cons.1 hd with rfl | hd
          · exact hc
          · exact h2 d hd
        · simp only [List.length_cons]; rcases h3 with h3 | ⟨h3, h4⟩
          · exact .inl (by omega)
          · exact .inr ⟨by omega, h4⟩
      · rw [if_neg hc]; exact ⟨c :: s, rfl, by simp, .inr ⟨by simp, fun d hd => by cases hd; simpa using hc⟩⟩
theorem oct_dig {c : Nat} (h : isOct c = true) : isDigit c = true := isDigit_of_oct h
theorem dig_ne {c : Nat} (h : isDigit c = true) : c ≠ 92 ∧ c ≠ 103 ∧ c ≠ 62 := by unfold isDigit at h; simp at h; omega
theorem not_lone {lim gs : Nat} {gi : List (Str × Nat)} {b : Bool} {s : Str} {ps : List Piece} (h : Tpl lim gs gi b s ps) : s ≠ [92] := by
  intro e; subst e; cases h; rename_i h _; exact h rfl
theorem drop_at {s : Str} {i : Nat} {p r : Str} (h : s.drop i = p ++ r) : s.drop (i + p.length) = r := by rw [← List.drop_drop, h]; simp
theorem run_step {E : Env} {gs : Nat} {gi : List (Str × Nat)} {t : Tk} {i j : Nat} {p : Piece} {ps : List Piece} (hi : i < t.dec.length) (h : tplStep E gs gi t i = .ok (p, j)) (h2 : tplRun E gs gi t j = .ok ps) : tplRun E gs gi t i = .ok (p :: ps) := by
  rw [tplRun, dif_pos hi, h]; simp only; rw [if_pos (tplStep_lt hi h).1, h2]; rfl
theorem lookup_mem {l : List (Nat × Nat)} {c v : Nat} (h : l.lookup c = some v) : (c, v) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; simp at e; subst e; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem step_bs {E : Env} {gs : Nat} {gi : List (Str × Nat)} {t : Tk} {i c : Nat} {r : Str} (e : t.dec.drop i = 92 :: c :: r) : tplStep E gs gi t i =
    if lone t.dec (i + 2) then .error (badEnd t) else if c = 103 then tplG E gs gi t (i + 2)
    else if c = 48 then if lone t.dec (i + 2 + (whileText isOct 2 (t.dec.drop (i + 2))).length) then .error (badEnd t) else .ok (.text [intOf 8 (whileText isOct 2 (t.dec.drop (i + 2)))], i + 2 + (whileText isOct 2 (t.dec.drop (i + 2))).length)
    else if isDigit c then tplDigit gs t (i + 2) c
    else match charEsc.lookup c with
      | some v => .ok (.text [v], i + 2)
      | none => if isLetter c then .error (perr t (lit "bad escape " ++ [92, c]) i) else .ok (.text [92, c], i + 2) := by
  unfold tplStep; rw [e]; rfl

/-- What the rules read is what `tplRun` gives. -/
theorem run_of_tpl {E : Env} {gs : Nat} {gi : List (Str × Nat)} {t : Tk} {s : Str} {ps : List Piece} (h : Tpl E.maxDigits gs gi t.istext s ps) : ∀ i, t.dec.drop i = s → tplRun E gs gi t i = .ok ps := by
  have lt : ∀ {i : Nat} {c : Nat} {r : Str}, t.dec.drop i = c :: r → i < t.dec.length := by
    intro i c r h; have := congrArg List.length h; simp at this; omega
  have nl : ∀ {j : Nat} {r : Str} {qs : List Piece}, Tpl E.maxDigits gs gi t.istext r qs → t.dec.drop j = r → ¬lone t.dec j := fun h e => by unfold lone; rw [e]; exact not_lone h
  have gG : ∀ {i : Nat} {n r : Str} {qs : List Piece} {g : Nat}, Tpl E.maxDigits gs gi t.istext r qs → t.dec.drop i = 92 :: 103 :: 60 :: (n ++ 62 :: r) → n ≠ [] → 62 ∉ n → 92 ∉ n → g ≤ gs →
      ((n.all isDigit = true ∧ intDec E.maxDigits n = .ok g ∧ g < MAXGROUPS) ∨ (n.all isDigit = false ∧ (∀ p, nameCheck t n p = .ok ()) ∧ gi.lookup n = some g)) → tplRun E gs gi t (i + 2 + 1 + n.length + 1) = .ok qs → tplRun E gs gi t i = .ok (.group g :: qs) := by
    intro i n r qs g hr e hne h1 h2 hg hk hq
    have e1 : t.dec.drop (i + 1) = 103 :: 60 :: (n ++ 62 :: r) := drop_at (p := [92]) e
    have e2 : t.dec.drop (i + 2) = 60 :: (n ++ 62 :: r) := drop_at (p := [92, 103]) e
    have e3 : t.dec.drop (i + 2 + 1) = n ++ 62 :: r := drop_at (p := [60]) e2
    refine run_step (lt e) ?_ hq
    rw [step_bs e, if_neg (by unfold lone; rw [e2]; simp), if_pos rfl]
    unfold tplG
    rw [if_neg (by rw [tokAt_cons e2 (by decide)]; simp), if_neg (by unfold lone; rw [e3]; cases n with | nil => simp | cons a n => cases n <;> simp)]
    unfold untilSpec
    rw [e3, split_of h1 h2]; simp only
    rw [if_neg (by simp only [not_or]; exact ⟨by decide, not_lone hr⟩), if_neg hne]
    simp only
    rcases hk with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · rw [if_pos k1, k2]; simp only
      rw [if_neg (by omega)]; unfold groupPiece; rw [if_neg (by omega)]
    · rw [if_neg (by simp [k1]), k2]; simp only
      rw [k3]; simp only; unfold groupPiece; rw [if_neg (by omega)]
  induction h with
  | done => intro i e; rw [tplRun, dif_neg (by have := congrArg List.length e; simp at this; omega)]
  | @char c r ps h hr ih =>
    intro i e
    refine run_step (lt e) ?_ (ih (i + 1) (drop_at (p := [c]) e))
    unfold tplStep; rw [e]; simp only; rw [if_pos h, if_neg (not_lone hr)]
  | @esc c v r ps h hr ih =>
    intro i e
    have e2 : t.dec.drop (i + 2) = r := drop_at (p := [92, c]) e
    refine run_step (lt e) ?_ (ih (i + 2) e2)
    have hc : c ≠ 103 ∧ c ≠ 48 ∧ isDigit c = false ∧ charEsc.lookup c = some v := by
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rw [step_bs e]
    rw [if_neg (nl hr e2), if_neg hc.1, if_neg hc.2.1, if_neg (by simp [hc.2.2.1]), hc.2.2.2]
  | @keep c r ps h1 h2 h3 hr ih =>
    intro i e
    have e2 : t.dec.drop (i + 2) = r := drop_at (p := [92, c]) e
    refine run_step (lt e) ?_ (ih (i + 2) e2)
    have hl : charEsc.lookup c = none := by
      cases h : charEsc.lookup c with
      | none => rfl
      | some v =>
        exfalso; have := lookup_mem h
        simp only [charEsc, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
        rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | exact absurd h1 (by decide) | exact h3 rfl
    rw [step_bs e]
    rw [if_neg (nl hr e2), if_neg (by intro h; rw [h] at h1; exact absurd h1 (by decide)), if_neg (by intro h; rw [h] at h2; exact absurd h2 (by decide)), if_neg (by simp [h2]), hl]
    simp only; rw [if_neg (by simp [h1])]
  | @zero d r ps h1 h2 hr ih =>
    intro i e
    have e2 : t.dec.drop (i + 2) = d ++ r := drop_at (p := [92, 48]) e
    have e3 : t.dec.drop (i + 2 + d.length) = r := drop_at e2
    refine run_step (lt e) ?_ (ih _ e3)
    have hw : whileText isOct 2 (d ++ r) = d := while_of (fun c hc => ⟨h1 c hc, (dig_ne (oct_dig (h1 c hc))).1⟩) h2
    rw [step_bs e]
    rw [e2, hw, if_neg (by unfold lone; rw [e2]; intro h; cases d with
      | nil => exact not_lone hr h
      | cons a d => injection h with h _; exact (dig_ne (oct_dig (h1 a (by simp)))).1 h), if_neg (by decide), if_pos rfl, if_neg (nl hr e3)]
  | @octal c d e r ps h1 h2 h3 hr ih =>
    intro i e0
    have e2 : t.dec.drop (i + 2) = d :: e :: r := drop_at (p := [92, c]) e0
    have e3 : t.dec.drop (i + 2 + 1) = e :: r := drop_at (p := [d]) e2
    have e4 : t.dec.drop (i + 2 + 2) = r := drop_at (p := [d, e]) e2
    refine run_step (lt e0) ?_ (ih _ e4)
    obtain ⟨a, b, f⟩ := h1
    have w1 : whileText isDigit 1 (d :: e :: r) = [d] := while_of (d := [d]) (by simpa using ⟨oct_dig b, (dig_ne (oct_dig b)).1⟩) (.inl rfl)
    have w2 : whileText isOct 1 (e :: r) = [e] := while_of (d := [e]) (by simpa using ⟨f, (dig_ne (oct_dig f)).1⟩) (.inl rfl)
    rw [step_bs e0]
    rw [if_neg (by unfold lone; rw [e2]; simp), if_neg (dig_ne (oct_dig a)).2.1, if_neg h2, if_pos (oct_dig a)]
    unfold tplDigit
    rw [e2, w1]; simp only
    rw [if_neg (by unfold lone; rw [e3]; simpa using fun h _ => (dig_ne (oct_dig f)).1 h), if_pos ⟨a, b⟩, e3, w2]; simp only
    rw [if_neg (nl hr e4), if_neg (by omega)]
  | @one c r ps h1 h2 h3 h4 hr ih =>
    intro i e
    have e2 : t.dec.drop (i + 2) = r := drop_at (p := [92, c]) e
    refine run_step (lt e) ?_ (ih _ e2)
    have w1 : whileText isDigit 1 r = [] := while_of (d := []) (by simp) (.inr ⟨by simp, h3⟩)
    rw [step_bs e]
    rw [if_neg (nl hr e2), if_neg (dig_ne h1).2.1, if_neg h2, if_pos h1]
    unfold tplDigit groupPiece
    rw [e2, w1]; simp only; rw [if_neg (by omega)]
  | @two c d r ps h1 h2 h3 h4 hr ih =>
    intro i e
    have e2 : t.dec.drop (i + 2) = d :: r := drop_at (p := [92, c]) e
    have e3 : t.dec.drop (i + 2 + 1) = r := drop_at (p := [d]) e2
    refine run_step (lt e) ?_ (ih _ e3)
    have w1 : whileText isDigit 1 (d :: r) = [d] := while_of (d := [d]) (by simpa using ⟨h1.2, (dig_ne h1.2).1⟩) (.inl rfl)
    have w2 : (if isOct c ∧ isOct d then whileText isOct 1 r else []) = [] := by
      split
      · rename_i h; exact while_of (d := []) (by simp) (.inr ⟨by simp, h3 h.1 h.2⟩)
      · rfl
    rw [step_bs e]
    rw [if_neg (by unfold lone; rw [e2]; simpa using fun h _ => (dig_ne h1.2).1 h), if_neg (dig_ne h1.1).2.1, if_neg h2, if_pos h1.1]
    unfold tplDigit groupPiece
    rw [e2, w1]; simp only
    rw [if_neg (nl hr e3), e3, w2]; simp only; rw [if_neg (by omega)]
  | @number n r ps h1 h2 h3 h4 h5 hr ih =>
    intro i e
    refine gG hr e h1 (fun h => (dig_ne (h2 _ h)).2.2 rfl) (fun h => (dig_ne (h2 _ h)).1 rfl) h5 (.inl ⟨by simpa using h2, ?_, h4⟩) (ih _ ?_)
    · unfold intDec; rw [if_neg (by omega)]
    · have := drop_at (p := 92 :: 103 :: 60 :: (n ++ [62])) (r := r) (by rw [e]; simp)
      rw [← this]; congr 1; simp; omega
  | @name n g r ps h1 h2 h3 h4 hr ih =>
    intro i e
    obtain ⟨a, b⟩ := ident_ne h1
    have hnd : n.all isDigit = false := by
      cases hn : n.all isDigit with
      | false => rfl
      | true =>
        exfalso
        cases n with
        | nil => exact (ident_chars h1).1 rfl
        | cons c n =>
          have hc : isDigit c = true := by simp at hn; exact hn.1
          unfold pyUnicodeIsIdentifier at h1
          simp only [scanIdentifier] at h1
          have : ∀ c, 48 ≤ c → c ≤ 57 → (!isXidStart c && c != 0x5F) = true := by
            intro c h1 h2
            have : c = 48 ∨ c = 49 ∨ c = 50 ∨ c = 51 ∨ c = 52 ∨ c = 53 ∨ c = 54 ∨ c = 55 ∨ c = 56 ∨ c = 57 := by omega
            rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
          unfold isDigit at hc; simp at hc
          rw [if_pos (this c hc.1 hc.2)] at h1; simp at h1
    refine gG hr e (ident_chars h1).1 a b h4 (.inr ⟨hnd, fun p => ?_, h3⟩) (ih _ ?_)
    · unfold nameCheck
      rw [if_neg, if_neg (by simp [h1])]
      rcases h2 with h2 | h2
      · simp [h2]
      · have : n.all (· < 128) = true := by simpa using h2
        simp [this]
    · have := drop_at (p := 92 :: 103 :: 60 :: (n ++ [62])) (r := r) (by rw [e]; simp)
      rw [← this]; congr 1; simp; omega

theorem group_ok {t : Tk} {gs g pos j k : Nat} {p : Piece} (h : groupPiece t gs g pos j = .ok (p, k)) : g ≤ gs ∧ p = .group g ∧ k = j := by
  unfold groupPiece at h; split at h
  · cases h
  · cases h; exact ⟨by omega, rfl, rfl⟩
/-- One step of `tplRun` is a rule. -/
theorem step_rule {E : Env} {gs : Nat} {gi : List (Str × Nat)} {t : Tk} {i j : Nat} {p : Piece} {ps : List Piece} (hi : i < t.dec.length) (hn : ¬lone t.dec i) (h : tplStep E gs gi t i = .ok (p, j)) (hr : Tpl E.maxDigits gs gi t.istext (t.dec.drop j) ps) : Tpl E.maxDigits gs gi t.istext (t.dec.drop i) (p :: ps) := by
  obtain ⟨s, e⟩ : ∃ s, t.dec.drop i = s := ⟨_, rfl⟩
  have h0 := h
  unfold tplStep at h
  rw [e] at h ⊢
  cases s with
  | nil => have := congrArg List.length e; simp at this; omega
  | cons c r =>
    dsimp only at h
    by_cases hc : c ≠ 92
    · rw [if_pos hc] at h
      split at h
      · cases h
      · clear h0; cases h; have e1 : t.dec.drop (i + 1) = r := drop_at (p := [c]) e
        rw [e1] at hr; exact .char hc hr
    · have hc : c = 92 := by simpa using hc
      subst hc
      cases r with
      | nil =>
        exact absurd e hn
      | cons c r =>
        clear h
        rename tplStep E gs gi t i = .ok (p, j) => h
        rw [step_bs e] at h
        split at h
        · cases h
        · have e2 : t.dec.drop (i + 2) = r := drop_at (p := [92, c]) e
          split at h
          · rename_i hg; subst hg
            unfold tplG at h
            split at h
            · cases h
            · rename_i h60
              cases r with
              | nil => simp [tokAt, e2] at h60
              | cons x r =>
                have hx : x = 60 := by
                  simp only [ne_eq, Classical.not_not] at h60
                  unfold tokAt at h60; rw [e2] at h60
                  cases r with
                  | nil => dsimp only at h60; split at h60 <;> simp at h60; exact h60
                  | cons y r => dsimp only at h60; split at h60 <;> simp at h60; exact h60
                subst hx
                have e3 : t.dec.drop (i + 2 + 1) = r := drop_at (p := [60]) e2
                split at h
                · cases h
                · cases hu : untilSpec 62 (lit "group name") t (i + 2 + 1) with
                  | error e => rw [hu] at h; cases h
                  | ok q =>
                    obtain ⟨n, t'⟩ := q
                    rw [hu] at h
                    obtain ⟨_, _, hne, _⟩ := untilSpec_ok hu
                    obtain ⟨r', hr'⟩ : ∃ r', r = n ++ 62 :: r' := by
                      have hs := untilSplit_spec 62 r
                      unfold untilSpec at hu; rw [e3] at hu
                      obtain ⟨⟨a, b⟩, hab⟩ : ∃ q, untilSplit 62 r = q := ⟨_, rfl⟩
                      rw [hab] at hu hs; dsimp only at hu hs
                      cases b with
                      | nil => dsimp only at hu; split at hu <;> cases hu
                      | cons y b =>
                        dsimp only at hu
                        split at hu
                        · cases hu
                        · rename_i hy
                          split at hu
                          · cases hu
                          · cases hu
                            rcases hs.2 with h | h | ⟨z, h⟩
                            · cases h
                            · injection h with h _; exact absurd (.inl h) hy
                            · injection h with h _; subst h; exact ⟨b, hs.1.symm⟩
                    subst hr'
                    have e4 : t.dec.drop (i + 2 + 1 + n.length + 1) = r' := by
                      have := drop_at (p := n ++ [62]) (r := r') (s := t.dec) (i := i + 2 + 1) (by rw [e3]; simp)
                      rw [← this]; congr 1; simp; omega
                    dsimp only at h
                    split at h
                    · rename_i hd
                      cases hz : intDec E.maxDigits n with
                      | error e => rw [hz] at h; cases h
                      | ok g =>
                        rw [hz] at h; dsimp only at h
                        split at h
                        · cases h
                        · rename_i hm
                          obtain ⟨g1, rfl, rfl⟩ := group_ok h
                          rw [e4] at hr
                          unfold intDec at hz
                          split at hz
                          · cases hz
                          · cases hz; exact .number hne (by simpa using hd) (by omega) (by omega) g1 hr
                    · cases hz : nameCheck t n ((i + 2 + 1 : Nat) : Int) with
                      | error e => rw [hz] at h; cases h
                      | ok u =>
                        rw [hz] at h; dsimp only at h
                        cases hl : gi.lookup n with
                        | none => rw [hl] at h; cases h
                        | some g =>
                          rw [hl] at h
                          obtain ⟨g1, rfl, rfl⟩ := group_ok h
                          rw [e4] at hr
                          unfold nameCheck at hz
                          split at hz
                          · cases hz
                          · rename_i ha
                            split at hz
                            · cases hz
                            · rename_i hb
                              refine .name (by simpa using hb) ?_ hl g1 hr
                              cases hi : t.istext with
                              | true => exact .inl rfl
                              | false => rw [hi] at ha; exact .inr (by simpa using ha)
          · split at h
            · rename_i hz; subst hz
              split at h
              · cases h
              · cases h
                rw [e2] at hr ⊢
                obtain ⟨r', a, b, c⟩ := while_split (set := isOct) (k := 2) (s := r) rfl
                have : t.dec.drop (i + 2 + (whileText isOct 2 r).length) = r' := drop_at (by rw [e2]; exact a)
                rw [this] at hr
                have := Tpl.zero b c hr
                rwa [List.cons_append, List.cons_append, ← a] at this
            · rename_i h48
              split at h
              · rename_i hd
                unfold tplDigit at h
                rw [e2] at h
                obtain ⟨r', a, b, c'⟩ := while_split (set := isDigit) (k := 1) (s := r) rfl
                cases hw : whileText isDigit 1 r with
                | nil =>
                  rw [hw] at h a c'
                  obtain ⟨g1, rfl, rfl⟩ := group_ok h
                  rw [e2] at hr
                  simp only [List.nil_append] at a; subst a
                  exact .one hd h48 (by simpa using c') g1 hr
                | cons d q =>
                  rw [hw] at h a b
                  have hq : q = [] := by have := whileText_length isDigit 1 r; rw [hw] at this; simp at this; exact this
                  subst hq
                  simp only [List.cons_append, List.nil_append] at a
                  subst a
                  have hd2 : isDigit d = true := b d (by simp)
                  have e3 : t.dec.drop (i + 2 + 1) = r' := drop_at (p := [d]) e2
                  dsimp only at h
                  split at h
                  · cases h
                  · rw [e3] at h
                    by_cases ho : isOct c = true ∧ isOct d = true
                    · rw [if_pos ho] at h
                      obtain ⟨r2, a2, b2, c2⟩ := while_split (set := isOct) (k := 1) (s := r') rfl
                      cases hw2 : whileText isOct 1 r' with
                      | nil =>
                        rw [hw2] at h a2 c2
                        obtain ⟨g1, rfl, rfl⟩ := group_ok h
                        rw [e3] at hr
                        simp only [List.nil_append] at a2; subst a2
                        exact .two ⟨hd, hd2⟩ h48 (fun _ _ => by simpa using c2) g1 hr
                      | cons x q =>
                        rw [hw2] at h a2 b2
                        have hq : q = [] := by have := whileText_length isOct 1 r'; rw [hw2] at this; simp at this; exact this
                        subst hq
                        simp only [List.cons_append, List.nil_append] at a2
                        subst a2
                        dsimp only at h
                        split at h
                        · cases h
                        · split at h
                          · cases h
                          · rename_i hv
                            cases h
                            rw [show t.dec.drop (i + 2 + 2) = r2 from drop_at (p := [d, x]) e2] at hr
                            exact .octal ⟨ho.1, ho.2, b2 x (by simp)⟩ h48 (by omega) hr
                    · rw [if_neg ho] at h
                      obtain ⟨g1, rfl, rfl⟩ := group_ok h
                      rw [e3] at hr
                      exact .two ⟨hd, hd2⟩ h48 (fun a b => absurd ⟨a, b⟩ ho) g1 hr
              · rename_i hd
                cases hl : charEsc.lookup c with
                | some v => rw [hl] at h; cases h; rw [e2] at hr; exact .esc (lookup_mem hl) hr
                | none =>
                  rw [hl] at h; dsimp only at h
                  split at h
                  · cases h
                  · rename_i hz
                    cases h; rw [e2] at hr
                    exact .keep (by simpa using hz) (by simpa using hd) (by rintro rfl; exact absurd hl (by decide)) hr
theorem tpl_of_run {E : Env} {gs : Nat} {gi : List (Str × Nat)} {t : Tk} : ∀ (k i : Nat) (ps : List Piece), ¬lone t.dec i → t.dec.length - i ≤ k → tplRun E gs gi t i = .ok ps → Tpl E.maxDigits gs gi t.istext (t.dec.drop i) ps := by
  intro k
  induction k with
  | zero =>
    intro i ps hn hk h; rw [tplRun, dif_neg (by omega)] at h; cases h
    rw [List.drop_eq_nil_of_le (by omega)]; exact .done
  | succ k ih =>
    intro i ps hn hk h
    rw [tplRun] at h
    by_cases hi : i < t.dec.length
    · rw [dif_pos hi] at h
      cases hs : tplStep E gs gi t i with
      | error e => rw [hs] at h; cases h
      | ok q =>
        obtain ⟨p, j⟩ := q
        rw [hs] at h
        have hij := (tplStep_lt hi hs).1
        simp only [if_pos hij] at h
        cases hr : tplRun E gs gi t j with
        | error e => rw [hr] at h; cases h
        | ok qs => rw [hr] at h; cases h; exact step_rule hi hn hs (ih j qs (tplStep_lt hi hs).2 (by omega) hr)
    · rw [dif_neg hi] at h; cases h
      rw [List.drop_eq_nil_of_le (by omega)]; exact .done

/-- The list of the answer: the text of the pieces up to a group, the group, and so on; a text at the end, empty or not -/
inductive Joined (mk : Str → Src) : List Piece → List Part → Prop
  | last (xs : List Str) : Joined mk (xs.map .text) [.text (mk xs.flatten)]
  | group (xs : List Str) (g : Nat) {ps r} (h : Joined mk ps r) : Joined mk (xs.map .text ++ .group g :: ps) (.text (mk xs.flatten) :: .group g :: r)
theorem assemble_texts (mk : Str → Src) (ps : List Piece) : ∀ (xs : List Str) (l : Str), assemble mk l (xs.map .text ++ ps) = assemble mk (l ++ xs.flatten) ps
  | [], l => by simp
  | x :: xs, l => by simp only [List.map_cons, List.cons_append, assemble]; rw [assemble_texts mk ps xs (l ++ x)]; simp
theorem joined_eq {mk : Str → Src} {ps : List Piece} {r : List Part} (h : Joined mk ps r) : assemble mk [] ps = r := by
  induction h with
  | last xs => have := assemble_texts mk [] xs []; simp only [List.append_nil, List.nil_append] at this; rw [this]; rfl
  | group xs g _ ih => rw [assemble_texts]; simp only [List.nil_append, assemble, ih]
theorem joined_ex (mk : Str → Src) : ∀ ps : List Piece, ∃ r, Joined mk ps r := by
  intro ps
  have : ∀ ps : List Piece, ∀ xs : List Str, ∃ r, Joined mk (xs.map .text ++ ps) r := by
    intro ps; induction ps with
    | nil => intro xs; exact ⟨_, by rw [List.append_nil]; exact .last xs⟩
    | cons p ps ih =>
      intro xs
      cases p with
      | text x => obtain ⟨r, h⟩ := ih (xs ++ [x]); exact ⟨r, by simpa using h⟩
      | group g => obtain ⟨r, h⟩ := ih []; exact ⟨_, .group xs g h⟩
  exact this ps []

def IsText : Src → Bool | .str _ => true | _ => false
abbrev TplF := Env → Src → Nat → List (Str × Nat) → Except Exc (List Part)
/-- **The templates that are read, and their lists**: `parse_template` gives a list exactly for the templates (a str or bytes) that the rules of `Tpl` read, and it is the joined pieces, with texts of the type of the template. Each other argument raises. -/
def TplGrammar (f : TplF) : Prop := ∀ (E : Env) (src : Src) (gs : Nat) (gi : List (Str × Nat)) (r : List Part), src.Bytes →
  (f E src gs gi = .ok r ↔ (∀ ty, src ≠ .other ty) ∧ ∃ ps, Tpl E.maxDigits gs gi (IsText src) src.cps ps ∧ Joined (ownType src) ps r)
theorem new_text {src : Src} {t : Tk} (h : Tk.new src = .ok t) : t.istext = IsText src := by
  cases src with
  | str s => rw [initLaw_proven.1] at h; split at h <;> cases h; rfl
  | bytes s => rw [initLaw_proven.2.1] at h; split at h <;> cases h; rfl
  | other ty => cases h
theorem parse_grammar : TplGrammar parseTemplate := by
  intro E src gs gi r hb
  rw [parseTemplate_eq E src gs gi hb]
  refine ⟨fun h => ?_, ?_⟩
  · cases hn : Tk.new src with
    | error e => rw [hn] at h; cases h
    | ok t =>
      rw [hn] at h; dsimp only at h
      refine ⟨fun ty e => (by subst e; cases hn), ?_⟩
      cases hr : tplRun E gs gi t 0 with
      | error e => rw [hr] at h; cases h
      | ok ps =>
        rw [hr] at h; cases h
        have := tpl_of_run _ 0 ps (initLaw_proven.2.2.2 src t hn).1 (Nat.le_refl _) hr
        rw [List.drop_zero, new_dec hn, new_text hn] at this
        obtain ⟨r, hj⟩ := joined_ex (ownType src) ps
        exact ⟨ps, this, by rw [joined_eq hj]; exact hj⟩
  · rintro ⟨ho, ps, hp, hj⟩
    cases hn : Tk.new src with
    | error e =>
      exfalso
      have hl : src.cps ≠ [92] := not_lone hp
      cases src with
      | str s => rw [initLaw_proven.1, if_neg (show s ≠ [92] from hl)] at hn; cases hn
      | bytes s => rw [initLaw_proven.2.1, if_neg (show s ≠ [92] from hl)] at hn; cases hn
      | other ty => exact ho ty rfl
    | ok t =>
      dsimp only
      rw [← new_dec hn, ← new_text hn] at hp
      rw [run_of_tpl hp 0 rfl]
      exact congrArg Except.ok (joined_eq hj)

/-- The entry: the grammar for the templates that are read; `TemplateLaw` for the first exception, with its text and position, of each other one. -/
def TplRules : Prop := TplGrammar parseTemplate ∧ (∀ f, TplGrammar f → ∀ E src gs gi r, src.Bytes → (f E src gs gi = .ok r ↔ parseTemplate E src gs gi = .ok r)) ∧ TemplateLaw
theorem tplRules_proven : TplRules := ⟨parse_grammar, fun f h E src gs gi r hb => (h E src gs gi r hb).trans (parse_grammar E src gs gi r hb).symm, templateLaw_proven⟩

/-! ### Wrong functions -/

/-- `\g<...>` is not known, and is kept as text. -/
def tplNoG : TplF := fun E s gs gi => if s.cps.take 3 = [92, 103, 60] then .ok [.text s] else parseTemplate E s gs gi
/-- A name in `\g<...>` is never found. -/
def tplNoName : TplF := fun E s gs _ => parseTemplate E s gs []
/-- Groups have one digit. -/
def tplOneDigit : TplF := fun E s gs gi => match s with
  | .str (92 :: c :: d :: r) => if isDigit c ∧ c ≠ 48 ∧ isDigit d then (parseTemplate E (.str (d :: r)) gs gi).map fun l => .text (.str []) :: .group (c - 48) :: l else parseTemplate E s gs gi
  | _ => parseTemplate E s gs gi
/-- Three octal digits are a group of two and a character. -/
def tplNoOctal : TplF := fun E s gs gi => match s with
  | .str [92, c, d, e] => if isOct c ∧ c ≠ 48 ∧ isOct d ∧ isOct e then (parseTemplate E (.str [92, c, d]) gs gi).map fun l => l.dropLast ++ [.text (.str [e])] else parseTemplate E s gs gi
  | _ => parseTemplate E s gs gi
/-- Empty texts are left out. -/
def tplNoEmpty : TplF := fun E s gs gi => (parseTemplate E s gs gi).map (·.filter (· ≠ .text (.str [])))
/-- The number of groups is not looked at. -/
def tplHigh : TplF := fun E s _ gi => parseTemplate E s 99 gi
/-- A backslash before any other letter is kept. -/
def tplLetter : TplF := fun E s gs gi => match parseTemplate E s gs gi with | .error (.pat _ _ _) => .ok [.text s] | r => r
/-- A name of a bytes template may have characters that are not ASCII. -/
def tplLatin : TplF := fun E s gs gi => match s with
  | .bytes b => (parseTemplate E (.str b) gs gi).map (·.map fun | .text x => .text (.bytes x.cps) | p => p)
  | _ => parseTemplate E s gs gi
/-- The digits of `\g<number>` have no limit. -/
def tplNoLimit : TplF := fun E s gs gi => parseTemplate { E with maxDigits := 0 } s gs gi

def okOf (r : Except Exc (List Part)) : Option (List Part) := match r with | .ok l => some l | .error _ => none
theorem tpl_wrong {f : TplF} (E : Env) (src : Src) (gs : Nat) (gi : List (Str × Nat)) (hb : src.Bytes) (h : okOf (f E src gs gi) ≠ okOf (parseTemplate E src gs gi)) : ¬TplGrammar f := fun hf => h (by
  have := fun r => tplRules_proven.2.1 f hf E src gs gi r hb
  cases h1 : f E src gs gi with
  | ok l => rw [(this l).1 h1]
  | error e => cases h2 : parseTemplate E src gs gi with
    | error _ => rfl
    | ok l => rw [(this l).2 h2] at h1; cases h1)
def TplWrong : Prop := ¬TplGrammar tplNoG ∧ ¬TplGrammar tplNoName ∧ ¬TplGrammar tplOneDigit ∧ ¬TplGrammar tplNoOctal ∧ ¬TplGrammar tplNoEmpty ∧ ¬TplGrammar tplHigh ∧ ¬TplGrammar tplLetter ∧ ¬TplGrammar tplLatin ∧ ¬TplGrammar tplNoLimit
theorem tplWrong_proven : TplWrong :=
  ⟨tpl_wrong {} (.str (lit "\\g<a>")) 1 [(lit "a", 1)] trivial (by decide +kernel), tpl_wrong {} (.str (lit "\\g<a>")) 1 [(lit "a", 1)] trivial (by decide +kernel), tpl_wrong {} (.str (lit "\\10")) 10 [] trivial (by decide +kernel),
   tpl_wrong {} (.str (lit "\\101")) 10 [] trivial (by decide +kernel), tpl_wrong {} (.str (lit "\\1")) 1 [] trivial (by decide +kernel), tpl_wrong {} (.str (lit "\\2")) 1 [] trivial (by decide +kernel),
   tpl_wrong {} (.str (lit "\\q")) 1 [] trivial (by decide +kernel), tpl_wrong {} (.bytes [92, 103, 60, 233, 62]) 1 [([233], 1)] (by simp [Src.Bytes]) (by decide +kernel), tpl_wrong { maxDigits := 1 } (.str (lit "\\g<01>")) 1 [] trivial (by decide +kernel)⟩

end PyLean.TextLibs.Re.Psr
