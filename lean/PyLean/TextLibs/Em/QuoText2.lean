import PyLean.TextLibs.Em.QuoText

/-! The round trip of `encodeT` and `decodeT`, and the length of the lines. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.TextLibs.Ck
open PyLean.UnicodeObj (isSpace isLinebreak)

theorem join_append (sep : PStr) : ∀ (a b : List PStr), a ≠ [] → b ≠ [] → joinT sep (a ++ b) = joinT sep a ++ sep ++ joinT sep b
  | [], _, h, _ => absurd rfl h
  | [x], y :: b, _, _ => by simp [joinT]
  | x :: y :: a, b, _, hb => by
    have ih := join_append sep (y :: a) b (by simp) hb
    simp only [List.cons_append] at ih ⊢
    simp only [joinT, ih, List.append_assoc]

theorem rstrip_last (u : PStr) (x : Nat) (h : isSpace x = false) : Email.rstrip (u ++ [x]) = u ++ [x] := by
  simp [Email.rstrip, h]

def IsEol (eol : PStr) : Prop := eol = [10] ∨ eol = [13, 10]
def NoBreak (l : PStr) : Prop := ∀ x ∈ l, isLinebreak x = false

theorem nb_enc {t : PStr} (h : Oct t) : NoBreak (enc t) := enc_no_break h
theorem nb_append {a b : PStr} (ha : NoBreak a) (hb : NoBreak b) : NoBreak (a ++ b) := fun x hx => by
  rcases List.mem_append.1 hx with h | h
  · exact ha x h
  · exact hb x h
theorem nb_eq : NoBreak [61] := fun x hx => by simp at hx; subst hx; decide +kernel

theorem de_soft (eol t : PStr) (h : Oct t) : deLineT eol (enc t ++ [61]) = t := by
  have : Email.rstrip (enc t ++ [61]) = enc t ++ [61] := rstrip_last _ _ (by decide +kernel)
  simp only [deLineT, this]
  rw [if_neg (by simp), deGo_enc _ _ _ h]; simp [deGo]

/-- The last character of an escaped line is white space only if it is that of the line. -/
theorem enc_last (t : PStr) (c : Nat) (hc : c < 256) (h : ¬(c = 32 ∨ c = 9)) : ∃ u x, enc (t ++ [c]) = u ++ [x] ∧ isSpace x = false ∧ ¬(x = 32 ∨ x = 9) := by
  obtain ⟨h1, h2, h3⟩ := char_facts c hc
  cases hs : bodySafe c with
  | true =>
    obtain ⟨e, -, -, b⟩ := h1 hs
    refine ⟨enc t, c, by simp [enc_append, enc, e], ?_, h⟩
    cases hb : isSpace c with
    | true => exact absurd (b hb) h
    | false => rfl
  | false =>
    have e := (h2 hs).1
    refine ⟨enc t ++ [61, hexUp (c / 16)], hexUp (c % 16), by simp [enc_append, enc, e, escT], h3.2.2.1, ?_⟩
    rintro (e | e) <;> rw [e] at h3 <;> exact absurd h3.2.2.1 (by decide +kernel)

theorem de_line (eol t : PStr) (h : Oct t) (hl : ∀ c, t.getLast? = some c → ¬(c = 32 ∨ c = 9)) : deLineT eol (enc t) = t ++ eol := by
  rcases List.eq_nil_or_concat t with rfl | ⟨a, c, rfl⟩
  · simp [deLineT, enc, Email.rstrip]
  · obtain ⟨u, x, e, hx, -⟩ := enc_last a c (h c (by simp)) (hl c (by simp))
    have r : Email.rstrip (enc (a ++ [c])) = enc (a ++ [c]) := by rw [e]; exact rstrip_last _ _ hx
    simp only [List.concat_eq_append] at *
    simp only [deLineT, r]
    rw [if_neg (by rw [e]; simp)]
    have := deGo_enc eol (a ++ [c]) [] h
    simpa [deGo] using this

theorem ws_facts (c : Nat) (h : c = 32 ∨ c = 9) : enc [c] = [c] ∧ NoBreak (escT c) ∧ NoBreak [c] ∧
    (∀ eol a, Oct a → deLineT eol (enc a ++ escT c) = a ++ [c] ++ eol) := by
  have hb : NoBreak (escT c) := by
    intro x hx; rcases h with rfl | rfl <;> simp [escT, hexUp] at hx <;> rcases hx with rfl | rfl | rfl <;> decide +kernel
  refine ⟨by rcases h with rfl | rfl <;> decide +kernel, hb, ?_, fun eol a ha => ?_⟩
  · intro x hx; simp at hx; subst hx; rcases h with rfl | rfl <;> decide +kernel
  · have r : Email.rstrip (enc a ++ escT c) = enc a ++ escT c := by
      have : enc a ++ escT c = (enc a ++ [61, hexUp (c / 16)]) ++ [hexUp (c % 16)] := by simp [escT]
      rw [this]; exact rstrip_last _ _ (by rcases h with rfl | rfl <;> decide +kernel)
    simp only [deLineT, r]
    rw [if_neg (by simp [escT]), deGo_enc _ _ _ ha]
    rcases h with rfl | rfl <;> simp [escT, hexUp, deGo, hexD]

/-- The lines that the pieces of the line `t` make when they are joined. -/
structure Phys (m : Nat) (eol t : PStr) (pieces P : List PStr) : Prop where
  ne : pieces ≠ []
  neP : P ≠ []
  join : joinT eol pieces = joinT eol P
  short : ∀ l ∈ P, l.length ≤ m ∧ NoBreak l
  back : P.flatMap (deLineT eol) = t ++ eol
  single : P = [[]] → t = []

theorem beGo_phys (m : Nat) (hm : 4 ≤ m) (eol : PStr) : ∀ (n : Nat) (t : PStr), Oct t → (enc t).length < n →
    ∃ P, Phys m eol t (beGo m (61 :: eol) n (enc t)) P
  | 0, _, _, h => by omega
  | n + 1, t, ho, hn => by
    by_cases hl : m < (enc t).length
    · obtain ⟨a, b, rfl, ha, hs, hg⟩ := soft_cut m hm t ho hl
      have hoa : Oct a := fun x hx => ho x (by simp [hx])
      have hob : Oct b := fun x hx => ho x (by simp [hx])
      have : 0 < (enc a).length := by
        cases a with
        | nil => exact absurd rfl ha
        | cons c a => rw [enc_cons]; simp only [List.length_append, bodyCh]; split <;> simp [escT] <;> omega
      obtain ⟨P, h1, h2, h3, h4, h5, -⟩ := beGo_phys m hm eol n b hob (by rw [enc_append] at hn; simp at hn; omega)
      refine ⟨(enc a ++ [61]) :: P, ?_, by simp, ?_, ?_, ?_, ?_⟩
      · rw [hg]; simp
      · rw [hg]
        have e1 := join_append eol [enc a ++ [61]] _ (by simp) h1
        have e2 := join_append eol [enc a ++ [61]] _ (by simp) h2
        simp only [List.singleton_append] at e1 e2
        rw [e1, e2, h3]
      · intro l hl
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨by simpa using hs, nb_append (nb_enc hoa) nb_eq⟩
        · exact h4 l hl
      · rw [List.flatMap_cons, h5, de_soft _ _ hoa]; simp
      · intro h; simp at h
    · rw [beGo, if_neg hl]
      rcases List.eq_nil_or_concat t with rfl | ⟨a, c, rfl⟩
      · exact ⟨[[]], by simp [enc], by simp, by simp [enc], by simp [NoBreak], by simp [deLineT, Email.rstrip], fun _ => rfl⟩
      simp only [List.concat_eq_append] at *
      have hoa : Oct a := fun x hx => ho x (by simp [hx])
      by_cases hc : c = 32 ∨ c = 9
      · obtain ⟨f1, f2, f3, f4⟩ := ws_facts c hc
        have e : enc (a ++ [c]) = enc a ++ [c] := by rw [enc_append, f1]
        rw [e] at hl ⊢
        have len : (enc a ++ [c]).length = (enc a).length + 1 := by simp
        have g : (enc a ++ [c]).getLast? = some c := by simp
        have dl : (enc a ++ [c]).dropLast = enc a := by simp
        simp only [g, if_pos hc, dl, len]
        rw [len] at hl
        by_cases r3 : (enc a).length + 1 + 2 ≤ m
        · rw [if_pos r3]
          refine ⟨[enc a ++ escT c], by simp, by simp, rfl, ?_, ?_, ?_⟩
          · intro l hl'; simp at hl'; subst hl'; exact ⟨by simp [escT]; omega, nb_append (nb_enc hoa) f2⟩
          · simp [f4 eol a hoa]
          · intro h; simp [escT] at h
        · rw [if_neg r3]
          by_cases r2 : (enc a).length + 1 + 1 = m
          · rw [if_pos r2]
            refine ⟨[enc (a ++ [c]) ++ [61], []], by simp, by simp, by simp [joinT, e], ?_, ?_, by simp⟩
            · intro l hl'; simp at hl'; rcases hl' with rfl | rfl
              · exact ⟨by rw [e]; simp; omega, nb_append (nb_enc ho) nb_eq⟩
              · simp [NoBreak]
            · have := de_soft eol (a ++ [c]) ho
              simp only [List.flatMap_cons, List.flatMap_nil, this]; simp [deLineT, Email.rstrip]
          · rw [if_neg r2]
            refine ⟨[enc a ++ [61], escT c], by simp, by simp, by simp [joinT], ?_, ?_, by simp⟩
            · intro l hl'; simp at hl'; rcases hl' with rfl | rfl
              · exact ⟨by simp; omega, nb_append (nb_enc hoa) nb_eq⟩
              · exact ⟨by simp [escT]; omega, f2⟩
            · have := f4 eol [] (by simp [Oct])
              simp only [enc, List.flatMap_nil, List.nil_append] at this
              simp only [List.flatMap_cons, List.flatMap_nil, de_soft _ _ hoa, this]; simp
      · obtain ⟨u, x, e, hx, hx'⟩ := enc_last a c (ho c (by simp)) hc
        have g : (enc (a ++ [c])).getLast? = some x := by rw [e]; simp
        simp only [g, if_neg hx']
        refine ⟨[enc (a ++ [c])], by simp, by simp, rfl, ?_, ?_, ?_⟩
        · intro l hl'; simp at hl'; subst hl'; exact ⟨by omega, nb_enc ho⟩
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          exact de_line eol _ ho (by simpa using fun h => hc h)
        · intro h; rw [e] at h; simp at h

/-! ### Lines -/

theorem lines_break (eol t : PStr) (h : IsEol eol) : linesT (eol ++ t) = [] :: linesT t := by
  rcases h with rfl | rfl
  · show linesT (10 :: t) = _
    rw [linesT.eq_3 _ _ (by simp)]; rfl
  · rfl

theorem lines_plain : ∀ (l t : PStr), NoBreak l → (t = [] ∨ ∃ eol u, IsEol eol ∧ t = eol ++ u) → l ++ t ≠ [] →
    linesT (l ++ t) = if t = [] then [l] else l :: (linesT t).drop 1
  | [], t, _, ht, hne => by
    rcases ht with rfl | ⟨eol, u, he, rfl⟩
    · simp at hne
    · simp only [List.nil_append, lines_break _ _ he]
      rw [if_neg (by rcases he with rfl | rfl <;> simp)]; simp
  | c :: l, t, hb, ht, _ => by
    have hc : isLinebreak c = false := hb c (by simp)
    have h13 : c ≠ 13 := by rintro rfl; exact absurd hc (by decide +kernel)
    show linesT (c :: (l ++ t)) = _
    rw [linesT.eq_3 _ _ (by rintro _ rfl; exact absurd rfl h13), hc]
    simp only [Bool.false_eq_true, ite_false]
    by_cases hn : l ++ t = []
    · simp at hn; obtain ⟨rfl, rfl⟩ := hn; simp [linesT]
    · rw [lines_plain l t (fun x hx => hb x (by simp [hx])) ht hn]
      by_cases h0 : t = [] <;> simp [h0]

/-- The lines of lines that are joined: a last one that is empty is none. -/
theorem lines_join (eol : PStr) (he : IsEol eol) : ∀ P : List PStr, P ≠ [] → (∀ l ∈ P, NoBreak l) →
    linesT (joinT eol P) = if P.getLast? = some [] then P.dropLast else P
  | [], h, _ => absurd rfl h
  | [l], _, hb => by
    simp only [joinT, List.getLast?_singleton, Option.some.injEq, List.dropLast_singleton]
    by_cases hl : l = []
    · subst hl; simp [linesT]
    · have := lines_plain l [] (hb l (by simp)) (.inl rfl) (by simpa using hl)
      simpa [hl] using this
  | l :: k :: P, _, hb => by
    have ih := lines_join eol he (k :: P) (by simp) fun x hx => hb x (by simp only [List.mem_cons] at hx ⊢; exact .inr hx)
    have ne : eol ++ joinT eol (k :: P) ≠ [] := by rcases he with rfl | rfl <;> simp
    simp only [joinT, List.append_assoc]
    rw [lines_plain l _ (hb l (by simp)) (.inr ⟨eol, _, he, rfl⟩) (by simp at ne ⊢; exact fun _ => ne), if_neg ne, lines_break _ _ he, List.drop_one, List.tail_cons, ih]
    have : (l :: k :: P).getLast? = (k :: P).getLast? := by simp [List.getLast?_cons_cons]
    rw [this]
    split <;> rfl

/-! ### The lines of a text before and after the escapes -/

theorem ends_cons (c : Nat) (t : PStr) (h : t ≠ []) : endsNl (c :: t) = endsNl t := by
  cases t with
  | nil => exact absurd rfl h
  | cons d t => simp [endsNl, List.getLast?_cons_cons]

theorem encCh_ne (c : Nat) : encCh c ≠ [] := by
  unfold encCh bodyCh escT; split
  · simp
  · split <;> simp

theorem trans_nil (t : PStr) : transT encCh t = [] ↔ t = [] := by
  cases t with
  | nil => simp [transT]
  | cons c t =>
    simp only [transT, List.flatMap_cons, List.append_eq_nil_iff, reduceCtorEq, iff_false, not_and]
    intro h; split at h
    · exact absurd h (encCh_ne c)
    · simp at h

theorem ends_append (a b : PStr) (h : b ≠ []) : endsNl (a ++ b) = endsNl b := by
  obtain ⟨u, x, rfl⟩ := (List.eq_nil_or_concat b).resolve_left h
  simp only [endsNl, List.concat_eq_append, ← List.append_assoc, List.getLast?_concat]

theorem trans_cons (c : Nat) (t : PStr) (h : c < 256) : transT encCh (c :: t) = encCh c ++ transT encCh t := by simp [transT, h]

theorem ends_trans : ∀ (t : PStr), Oct t → endsNl (transT encCh t) = endsNl t
  | [], _ => rfl
  | c :: t, h => by
    have hc := h c (by simp)
    have ih := ends_trans t fun x hx => h x (by simp [hx])
    rw [trans_cons _ _ hc]
    by_cases ht : t = []
    · subst ht
      show endsNl (encCh c ++ []) = _
      by_cases hn : c = 13 ∨ c = 10
      · simp [encCh, hn, endsNl]
      · have b := enc_no_break (t := [c]) (by intro x hx; simp at hx; subst hx; exact hc)
        have ne : bodyCh c ≠ [] := by unfold bodyCh escT; split <;> simp
        simp only [encCh, if_neg hn, List.append_nil]
        simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil] at b
        have e : endsNl [c] = false := by simp [endsNl]; omega
        rw [e]
        unfold endsNl
        cases hg : (bodyCh c).getLast? with
        | none => rfl
        | some x =>
          have := b x (List.mem_of_getLast? hg)
          simp only [decide_eq_false_iff_not]
          rintro (rfl | rfl) <;> exact absurd this (by decide +kernel)
    · rw [ends_append _ _ (fun h => ht ((trans_nil t).1 h)), ih, ends_cons _ _ ht]

theorem lines_trans : ∀ (t : PStr), Oct t → linesT (transT encCh t) = (mailLines t).map enc
  | [], _ => rfl
  | [c], h => by
    have hc := h c (by simp)
    rw [trans_cons _ _ hc]
    show linesT (encCh c ++ []) = _
    by_cases hn : c = 13 ∨ c = 10
    · rcases hn with rfl | rfl <;> decide +kernel
    · have b := enc_no_break (t := [c]) (by intro x hx; simp at hx; subst hx; exact hc)
      have ne : bodyCh c ≠ [] := by unfold bodyCh escT; split <;> simp
      simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil] at b
      rw [encCh, if_neg hn, lines_plain _ [] b (.inl rfl) (by simpa using ne)]
      rw [mailLines.eq_3 _ _ (by simp), if_neg hn]; simp [mailLines, enc]
  | c :: d :: t, h => by
    have hc := h c (by simp)
    have ih := lines_trans (d :: t) fun x hx => h x (by simp only [List.mem_cons] at hx ⊢; exact .inr hx)
    have ih2 := lines_trans t fun x hx => h x (by simp [hx])
    rw [trans_cons _ _ hc]
    have hd := encCh_ne d
    by_cases h1 : c = 13 ∧ d = 10
    · obtain ⟨rfl, rfl⟩ := h1
      rw [trans_cons 10 t (by omega)]
      show linesT (13 :: 10 :: transT encCh t) = _
      rw [linesT, ih2, mailLines]; rfl
    · by_cases hn : c = 13 ∨ c = 10
      · have e : encCh c = [c] := by simp [encCh, hn]
        rw [e]; show linesT (c :: transT encCh (d :: t)) = _
        rw [linesT.eq_3, mailLines.eq_3, if_pos hn, if_pos (by rcases hn with rfl | rfl <;> decide +kernel), ih]
        · rfl
        · rintro u rfl e2; exact h1 ⟨rfl, by simpa using (List.cons.inj e2).1⟩
        · rintro u rfl e2
          rw [trans_cons _ _ (h d (by simp))] at e2
          refine h1 ⟨rfl, ?_⟩
          by_cases hdn : d = 13 ∨ d = 10
          · simp [encCh, hdn] at e2; exact e2.1
          · simp only [encCh, if_neg hdn] at e2
            have b := enc_no_break (t := [d]) (by intro x hx; simp at hx; subst hx; exact h x (by simp))
            simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil] at b
            cases hq : bodyCh d with
            | nil => simp only [encCh, if_neg hdn] at hd; exact absurd hq hd
            | cons q r => rw [hq] at e2 b; simp at e2; have := b q (by simp); rw [e2.1] at this; exact absurd this (by decide +kernel)
      · have b := enc_no_break (t := [c]) (by intro x hx; simp at hx; subst hx; exact hc)
        simp only [enc, List.flatMap_cons, List.flatMap_nil, List.append_nil] at b
        have cons : ∀ (l : PStr) (u : PStr), NoBreak l → l ≠ [] → u ≠ [] → linesT (l ++ u) = match linesT u with | [] => [l] | k :: r => (l ++ k) :: r := by
          intro l
          induction l with
          | nil => intro u _ h; exact absurd rfl h
          | cons a l ih =>
            intro u hb _ hu
            have ha : isLinebreak a = false := hb a (by simp)
            have h13 : a ≠ 13 := by rintro rfl; exact absurd ha (by decide +kernel)
            show linesT (a :: (l ++ u)) = _
            rw [linesT.eq_3 _ _ (by rintro _ rfl; exact absurd rfl h13), ha]
            simp only [Bool.false_eq_true, ite_false]
            by_cases hl : l = []
            · subst hl; simp only [List.nil_append]
              cases linesT u <;> rfl
            · rw [ih u (fun x hx => hb x (by simp [hx])) hl hu]
              cases linesT u <;> rfl
        have ne : bodyCh c ≠ [] := by unfold bodyCh escT; split <;> simp
        rw [encCh, if_neg hn, cons _ _ b ne (fun e => by simp [trans_nil] at e), ih, mailLines.eq_3 c (d :: t) (by rintro _ rfl; exact absurd (Or.inl rfl) hn), if_neg hn]
        cases mailLines (d :: t) with
        | nil => simp [enc]
        | cons k r => simp [enc_cons]

theorem withEol_lines (eol : PStr) : ∀ (t : PStr), (mailLines t).flatMap (· ++ eol) = withEol eol t ++ if t = [] ∨ endsNl t then [] else eol
  | [] => rfl
  | [c] => by
    rw [mailLines.eq_3 _ _ (by simp), withEol.eq_3 _ _ _ (by simp)]
    by_cases hn : c = 13 ∨ c = 10 <;> simp [hn, mailLines, withEol, endsNl]
  | c :: d :: t => by
    have ih := withEol_lines eol (d :: t)
    by_cases h1 : c = 13 ∧ d = 10
    · obtain ⟨rfl, rfl⟩ := h1
      have ih2 := withEol_lines eol t
      rw [mailLines, withEol, List.flatMap_cons, ih2]
      by_cases ht : t = []
      · subst ht; simp [endsNl]
      · rw [ends_cons 13 _ (by simp), ends_cons 10 _ ht]; simp [ht]
    · rw [mailLines.eq_3 _ _ (by rintro u rfl e; exact h1 ⟨rfl, (List.cons.inj e).1⟩), withEol.eq_3 _ _ _ (by rintro u rfl e; exact h1 ⟨rfl, (List.cons.inj e).1⟩),
        ends_cons _ _ (by simp)]
      by_cases hn : c = 13 ∨ c = 10
      · simp only [if_pos hn, List.flatMap_cons, ih]; simp
      · simp only [if_neg hn]
        have hne : mailLines (d :: t) ≠ [] := by
          unfold mailLines; split
          · simp_all
          · simp
          · split
            · simp
            · split <;> simp
        cases hm : mailLines (d :: t) with
        | nil => exact absurd hm hne
        | cons k r => rw [hm] at ih; simp only [List.flatMap_cons] at ih ⊢; simp only [List.cons_append, ih]; simp

theorem last_line : ∀ (t : PStr), t ≠ [] → endsNl t = false → ∃ a l, mailLines t = a ++ [l] ∧ l ≠ []
  | [], h, _ => absurd rfl h
  | [c], _, h => by
    have hn : ¬(c = 13 ∨ c = 10) := by simpa [endsNl] using h
    exact ⟨[], [c], by rw [mailLines.eq_3 _ _ (by simp), if_neg hn]; rfl, by simp⟩
  | c :: d :: t, _, h => by
    rw [ends_cons _ _ (by simp)] at h
    obtain ⟨a, l, e, hl⟩ := last_line (d :: t) (by simp) h
    by_cases h1 : c = 13 ∧ d = 10
    · obtain ⟨rfl, rfl⟩ := h1
      have ht : t ≠ [] := by rintro rfl; simp [endsNl] at h
      rw [ends_cons _ _ ht] at h
      obtain ⟨a, l, e, hl⟩ := last_line t ht h
      exact ⟨[] :: a, l, by rw [mailLines, e]; rfl, hl⟩
    · rw [mailLines.eq_3 _ _ (by rintro u rfl e; exact h1 ⟨rfl, (List.cons.inj e).1⟩), e]
      split
      · exact ⟨[] :: a, l, rfl, hl⟩
      · cases a with
        | nil => exact ⟨[], c :: l, rfl, by simp⟩
        | cons k a => exact ⟨(c :: k) :: a, l, rfl, hl⟩

theorem oct_lines : ∀ (t : PStr), Oct t → ∀ l ∈ mailLines t, Oct l
  | [], _, l, h => by simp [mailLines] at h
  | [c], ho, l, h => by
    rw [mailLines.eq_3 _ _ (by simp)] at h
    split at h
    · simp [mailLines] at h; subst h; simp [Oct]
    · simp [mailLines] at h; subst h; exact ho
  | c :: d :: t, ho, l, h => by
    have ih := oct_lines (d :: t) (fun x hx => ho x (by simp only [List.mem_cons] at hx ⊢; exact .inr hx))
    have ih2 := oct_lines t (fun x hx => ho x (by simp [hx]))
    by_cases h1 : c = 13 ∧ d = 10
    · obtain ⟨rfl, rfl⟩ := h1
      rw [mailLines] at h
      rcases List.mem_cons.1 h with rfl | h
      · simp [Oct]
      · exact ih2 l h
    · rw [mailLines.eq_3 _ _ (by rintro u rfl e; exact h1 ⟨rfl, (List.cons.inj e).1⟩)] at h
      split at h
      · rcases List.mem_cons.1 h with rfl | h
        · simp [Oct]
        · exact ih l h
      · split at h
        · simp at h; subst h; intro x hx; simp at hx; subst hx; exact ho x (by simp)
        · rename_i k r hm
          rcases List.mem_cons.1 h with rfl | h
          · intro x hx
            rcases List.mem_cons.1 hx with rfl | hx
            · exact ho x (by simp)
            · exact ih k (by rw [hm]; simp) x hx
          · exact ih l (by rw [hm]; simp [h])

/-! ### All lines -/

theorem all_phys (m : Nat) (hm : 4 ≤ m) (eol : PStr) : ∀ (L : List PStr), L ≠ [] → (∀ l ∈ L, Oct l) →
    ∃ P, P ≠ [] ∧ (L.map enc).flatMap (fun l => beGo m (61 :: eol) (l.length + 1) l) ≠ [] ∧
      joinT eol ((L.map enc).flatMap fun l => beGo m (61 :: eol) (l.length + 1) l) = joinT eol P ∧ (∀ l ∈ P, l.length ≤ m ∧ NoBreak l) ∧
      P.flatMap (deLineT eol) = L.flatMap (· ++ eol) ∧ (P = [[]] → L = [[]])
  | [], h, _ => absurd rfl h
  | [l], _, ho => by
    obtain ⟨P, h1, h2, h3, h4, h5, h6⟩ := beGo_phys m hm eol ((enc l).length + 1) l (ho l (by simp)) (by omega)
    exact ⟨P, h2, by simpa using h1, by simpa using h3, h4, by simpa using h5, fun h => by rw [h6 h]⟩
  | l :: k :: L, _, ho => by
    obtain ⟨P, h1, h2, h3, h4, h5, -⟩ := beGo_phys m hm eol ((enc l).length + 1) l (ho l (by simp)) (by omega)
    obtain ⟨Q, q1, q2, q3, q4, q5, -⟩ := all_phys m hm eol (k :: L) (by simp) fun x hx => ho x (by simp only [List.mem_cons] at hx ⊢; exact .inr hx)
    refine ⟨P ++ Q, by simp [h2], ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_cons, List.flatMap_cons]; simp [h1]
    · rw [List.map_cons, List.flatMap_cons, join_append _ _ _ h1 q2, join_append _ _ _ h2 q1, h3, q3]
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact h4 x h
      · exact q4 x h
    · rw [List.flatMap_append, h5, q5]; simp
    · intro h
      have := congrArg List.length h
      have p1 := List.length_pos_iff.2 h2
      have p2 := List.length_pos_iff.2 q1
      simp at this; omega

theorem mail_ne {t : PStr} (h : t ≠ []) : mailLines t ≠ [] := by
  unfold mailLines; split
  · exact absurd rfl h
  · simp
  · split
    · simp
    · split <;> simp

theorem join_end (eol : PStr) (P : List PStr) (h : P ≠ []) : joinT eol (P ++ [[]]) = joinT eol P ++ eol := by
  rw [join_append _ _ _ h (by simp)]; simp [joinT]

theorem cut_eol (d eol : PStr) (he : eol ≠ []) : pySlice (d ++ eol) 0 (-eol.length) = d := by
  have hp := List.length_pos_iff.2 he
  have b0 : sliceBound (d ++ eol).length 0 = 0 := by simp [sliceBound]
  have b1 : sliceBound (d ++ eol).length (-eol.length) = d.length := by
    simp only [sliceBound, List.length_append]; rw [if_pos (by omega)]; omega
  simp only [pySlice, b0, b1]; simp

/-- For a text of characters below U+0100: the lines are short, and `decode` gives the text with its line ends replaced by `eol`. -/
theorem round_trip (m : Nat) (hm : 4 ≤ m) (eol : PStr) (he : IsEol eol) (t : PStr) (ht : t ≠ []) (ho : Oct t) :
    (∀ l ∈ linesT (encodeT m eol t), l.length ≤ m) ∧ encodeT m eol t ≠ [] ∧ decodeT eol (encodeT m eol t) = withEol eol t := by
  have ene : eol ≠ [] := by rcases he with rfl | rfl <;> simp
  obtain ⟨P, p1, p2, p3, p4, p5, p6⟩ := all_phys m hm eol (mailLines t) (mail_ne ht) (oct_lines t ho)
  have w := withEol_lines eol t
  rw [← lines_trans t ho] at p2 p3
  have hdl : ∀ Q : List PStr, (Q.flatMap (deLineT eol)) ++ deLineT eol [] = (Q ++ [[]]).flatMap (deLineT eol) := by intro Q; simp
  have d0 : deLineT eol [] = eol := by simp [deLineT, Email.rstrip]
  have eend : ∀ u : PStr, endsNl (u ++ eol) = true := by intro u; rw [ends_append _ _ ene]; rcases he with rfl | rfl <;> rfl
  unfold encodeT
  simp only [ends_trans t ho]
  cases hn : endsNl t with
  | true =>
    simp only [ite_true]
    rw [join_end _ _ p2, p3]
    rw [hn] at w; simp only [or_true, ite_true, List.append_nil] at w
    have hl : linesT (joinT eol P ++ eol) = P := by
      rw [← join_end _ _ p1, lines_join eol he _ (by simp) (by intro l hl; rcases List.mem_append.1 hl with h | h; exact (p4 l h).2; simp at h; subst h; simp [NoBreak])]
      simp
    refine ⟨by rw [hl]; exact fun l h => (p4 l h).1, by simp [ene], ?_⟩
    simp only [decodeT, hl, eend, ite_true, p5, w]
    rw [if_neg (by simp [ene])]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [p3]
    rw [hn] at w; simp only [ht, or_self, Bool.false_eq_true, ite_false] at w
    have hl := lines_join eol he P p1 fun l h => (p4 l h).2
    rw [w] at p5
    obtain ⟨Q, q, rfl⟩ := (List.eq_nil_or_concat P).resolve_left p1
    simp only [List.concat_eq_append] at *
    have gl : (Q ++ [q]).getLast? = some q := by simp
    rw [gl] at hl
    by_cases hq : q = []
    · subst hq
      have hQ : Q ≠ [] := by
        rintro rfl
        obtain ⟨a, l, e, hne⟩ := last_line t ht hn
        have := p6 rfl; rw [e] at this
        rcases a with _ | ⟨b, a⟩ <;> simp at this
        exact hne this
      rw [← hdl, d0] at p5
      have p5' := List.append_cancel_right p5
      simp only [ite_true, List.dropLast_concat] at hl
      refine ⟨by rw [hl]; exact fun l h => (p4 l (by simp [h])).1, by rw [join_end _ _ hQ]; simp [ene], ?_⟩
      simp only [decodeT, hl, p5']
      rw [join_end _ _ hQ, eend, if_neg (by simp [ene])]; rfl
    · rw [if_neg (by simpa using hq)] at hl
      have last : ∃ u, joinT eol (Q ++ [q]) = u ++ q := by
        rcases List.eq_nil_or_concat Q with rfl | ⟨Q', q', rfl⟩
        · exact ⟨[], by simp [joinT]⟩
        · exact ⟨_, join_append _ _ _ (by simp) (by simp)⟩
      obtain ⟨u, hu⟩ := last
      have e : endsNl (joinT eol (Q ++ [q])) = false := by
        rw [hu, ends_append _ _ hq]
        unfold endsNl
        cases hg : q.getLast? with
        | none => rfl
        | some x =>
          have := (p4 q (by simp)).2 x (List.mem_of_getLast? hg)
          simp only [decide_eq_false_iff_not]
          rintro (rfl | rfl) <;> exact absurd this (by decide +kernel)
      have ne : joinT eol (Q ++ [q]) ≠ [] := by rw [hu]; simp [hq]
      refine ⟨by rw [hl]; exact fun l h => (p4 l h).1, ne, ?_⟩
      simp only [decodeT, hl, p5, e, if_neg ne, Bool.false_eq_true, ite_false]
      rw [if_pos (by simp), cut_eol _ _ ene]

end PyLean.TextLibs.Em
