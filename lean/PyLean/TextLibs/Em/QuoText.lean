import PyLean.TextLibs.Em.QuoReal

/-! `body_encode` and `decode` of quoprimime as functions of texts, and why the second gives back what the first took. -/

namespace PyLean.TextLibs.Em

open PyLean PyLean.JsonMod PyLean.TextLibs.Ck
open PyLean.UnicodeObj (isSpace isLinebreak)

/-! ### What the bodies compute -/

/-- The passes of `body_encode` over the rest `r` of a line, `m` for `maxlinelen`; `n` bounds them. -/
def beGo (m : Nat) (soft : PStr) : Nat → PStr → List PStr
  | 0, _ => []
  | n + 1, r =>
    if m < r.length then
      if r[m - 3]? = some 61 then r.take (m - 2) :: beGo m soft n (r.drop (m - 3))
      else if r[m - 2]? = some 61 then r.take (m - 1) :: beGo m soft n (r.drop (m - 2))
      else (r.take (m - 1) ++ [61]) :: beGo m soft n (r.drop (m - 1))
    else match r.getLast? with
      | none => [r]
      | some x =>
        if x = 32 ∨ x = 9 then
          [r.dropLast ++ (if r.length + 2 ≤ m then escT x else if r.length + 1 = m then x :: soft else soft ++ escT x)]
        else [r]

def endsNl (t : PStr) : Bool := match t.getLast? with | some c => c = 13 ∨ c = 10 | none => false

/-- `body_encode(t, m, eol)` for a text `t` that is not empty. -/
def encodeT (m : Nat) (eol t : PStr) : PStr :=
  let b := transT encCh t
  let l := (linesT b).flatMap fun l => beGo m (61 :: eol) (l.length + 1) l
  joinT eol (if endsNl b then l ++ [[]] else l)

/-- The passes of `decode` over the rest of a line, what they add. -/
def deGo (eol : PStr) : PStr → PStr
  | [] => eol
  | [61] => []
  | 61 :: a :: b :: t => match hexD a, hexD b with
    | some x, some y => (16 * x + y) :: deGo eol t
    | _, _ => 61 :: deGo eol (a :: b :: t)
  | c :: t => c :: deGo eol t

def deLineT (eol l : PStr) : PStr := let l := Email.rstrip l; if l = [] then eol else deGo eol l

/-- `decode(t, eol)` -/
def decodeT (eol t : PStr) : PStr :=
  if t = [] then [] else
  let d := (linesT t).flatMap (deLineT eol)
  if endsNl t then d else if eol.isSuffixOf d then pySlice d 0 (-eol.length) else d

/-! ### Independent of the code -/

/-- The text with every line end (`'\n'`, `'\r'`, `'\r\n'`) replaced by `eol`. -/
def withEol (eol : PStr) : PStr → PStr
  | [] => []
  | 13 :: 10 :: t => eol ++ withEol eol t
  | c :: t => if c = 13 ∨ c = 10 then eol ++ withEol eol t else c :: withEol eol t

/-- The lines between them. -/
def mailLines : PStr → List PStr
  | [] => []
  | 13 :: 10 :: t => [] :: mailLines t
  | c :: t => if c = 13 ∨ c = 10 then [] :: mailLines t else match mailLines t with
    | [] => [[c]]
    | l :: r => (c :: l) :: r

/-! ### Characters -/

theorem char1 : ∀ c, c < 256 → (bodySafe c = true → bodyCh c = [c] ∧ c ≠ 61 ∧ isLinebreak c = false ∧ (isSpace c = true → c = 32 ∨ c = 9)) := by
  decide +kernel
theorem char2 : ∀ c, c < 256 → (bodySafe c = false → bodyCh c = escT c ∧ hexD (hexUp (c / 16)) = some (c / 16) ∧ hexD (hexUp (c % 16)) = some (c % 16)) := by
  decide +kernel
theorem char3 : ∀ c, c < 256 → (isLinebreak (hexUp (c / 16)) = false ∧ isLinebreak (hexUp (c % 16)) = false ∧ isSpace (hexUp (c % 16)) = false ∧
    hexUp (c / 16) ≠ 61 ∧ hexUp (c % 16) ≠ 61) := by decide +kernel
theorem char_facts (c : Nat) (h : c < 256) : type_of% (char1 c h) ∧ type_of% (char2 c h) ∧ type_of% (char3 c h) := ⟨char1 c h, char2 c h, char3 c h⟩

/-- The escaped form of the characters of a line. -/
def enc (t : PStr) : PStr := t.flatMap bodyCh
def Oct (t : PStr) : Prop := ∀ c ∈ t, c < 256

theorem enc_cons (c : Nat) (t : PStr) : enc (c :: t) = bodyCh c ++ enc t := by simp [enc]
theorem enc_append (a b : PStr) : enc (a ++ b) = enc a ++ enc b := by simp [enc]

theorem enc_no_break {t : PStr} (h : Oct t) : ∀ x ∈ enc t, isLinebreak x = false := by
  intro x hx
  simp only [enc, List.mem_flatMap] at hx
  obtain ⟨c, hc, hx⟩ := hx
  obtain ⟨h1, h2, h3⟩ := char_facts c (h c hc)
  cases hs : bodySafe c with
  | true => obtain ⟨e, -, b, -⟩ := h1 hs; rw [e] at hx; simp at hx; subst hx; exact b
  | false =>
    rw [(h2 hs).1] at hx; simp only [escT, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · exact h3.1
    · exact h3.2.1

theorem deGo_enc (eol : PStr) : ∀ (t u : PStr), Oct t → deGo eol (enc t ++ u) = t ++ deGo eol u
  | [], u, _ => by simp [enc]
  | c :: t, u, h => by
    obtain ⟨h1, h2, h3⟩ := char_facts c (h c (by simp))
    have ih := deGo_enc eol t u fun x hx => h x (by simp [hx])
    rw [enc_cons]
    cases hs : bodySafe c with
    | true =>
      obtain ⟨e, ne, -, -⟩ := h1 hs
      rw [e]
      show deGo eol (c :: (enc t ++ u)) = _
      rw [deGo.eq_4 _ _ _ (by rintro rfl; exact absurd rfl ne) (by rintro _ _ _ rfl; exact absurd rfl ne), ih]; rfl
    | false =>
      obtain ⟨e, a, b⟩ := h2 hs
      rw [e]
      show deGo eol (61 :: hexUp (c / 16) :: hexUp (c % 16) :: (enc t ++ u)) = _
      rw [deGo]
      simp only [a, b, ih, List.cons_append]
      congr 1; omega

/-! ### Where a line is cut -/

/-- An `=` begins an escape: the text before it is whole characters. -/
theorem cut_at : ∀ (t : PStr) (p : Nat), Oct t → (enc t)[p]? = some 61 → ∃ a b, t = a ++ b ∧ (enc t).take p = enc a ∧ (enc t).drop p = enc b
  | [], p, _, h => by simp [enc] at h
  | c :: t, 0, _, _ => ⟨[], c :: t, rfl, by simp [enc], by simp⟩
  | c :: t, p + 1, ho, h => by
    obtain ⟨h1, h2, h3⟩ := char_facts c (ho c (by simp))
    have ho' : Oct t := fun x hx => ho x (by simp [hx])
    rw [enc_cons] at h
    cases hs : bodySafe c with
    | true =>
      have e := (h1 hs).1
      rw [e] at h
      obtain ⟨a, b, r1, r2, r3⟩ := cut_at t p ho' (by simpa using h)
      exact ⟨c :: a, b, by simp [r1], by simp [enc_cons, e, r2], by simp [enc_cons, e, r3]⟩
    | false =>
      have e := (h2 hs).1
      rw [e] at h
      match p, h with
      | 0, h => simp [escT] at h; exact absurd h h3.2.2.2.1
      | 1, h => simp [escT] at h; exact absurd h h3.2.2.2.2
      | p + 2, h =>
        obtain ⟨a, b, r1, r2, r3⟩ := cut_at t p ho' (by simpa [escT] using h)
        exact ⟨c :: a, b, by simp [r1], by simp [enc_cons, e, escT, r2], by simp [enc_cons, e, escT, r3]⟩

/-- A place after two characters other than `=` is between two whole characters. -/
theorem cut_after : ∀ (t : PStr) (p : Nat), Oct t → p ≤ (enc t).length → (1 ≤ p → (enc t)[p - 1]? ≠ some 61) → (2 ≤ p → (enc t)[p - 2]? ≠ some 61) →
    ∃ a b, t = a ++ b ∧ (enc t).take p = enc a ∧ (enc t).drop p = enc b
  | t, 0, _, _, _, _ => ⟨[], t, rfl, by simp [enc], by simp⟩
  | [], p + 1, _, h, _, _ => by simp [enc] at h
  | c :: t, p + 1, ho, hl, g1, g2 => by
    obtain ⟨h1, h2, h3⟩ := char_facts c (ho c (by simp))
    have ho' : Oct t := fun x hx => ho x (by simp [hx])
    rw [enc_cons] at hl g1 g2
    cases hs : bodySafe c with
    | true =>
      have e := (h1 hs).1
      rw [e] at hl g1 g2
      obtain ⟨a, b, r1, r2, r3⟩ := cut_after t p ho' (by simpa using hl)
        (fun hp => by obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩; simpa using g1 (by omega))
        (fun hp => by obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩; simpa using g2 (by omega))
      exact ⟨c :: a, b, by simp [r1], by simp [enc_cons, e, r2], by simp [enc_cons, e, r3]⟩
    | false =>
      have e := (h2 hs).1
      rw [e] at hl g1 g2
      match p, hl, g1, g2 with
      | 0, _, g1, _ => simp [escT] at g1
      | 1, _, _, g2 => simp [escT] at g2
      | p + 2, hl, g1, g2 =>
        obtain ⟨a, b, r1, r2, r3⟩ := cut_after t p ho' (by simp [escT] at hl; omega)
          (fun hp => by obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩; simpa [escT] using g1 (by omega))
          (fun hp => by obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩; simpa [escT] using g2 (by omega))
        exact ⟨c :: a, b, by simp [r1], by simp [enc_cons, e, escT, r2], by simp [enc_cons, e, escT, r3]⟩

/-- What a pass cuts off: whole characters `a`, at least one, and an `=`, together at most `m`. -/
theorem soft_cut (m : Nat) (hm : 4 ≤ m) (t : PStr) (ho : Oct t) (hl : m < (enc t).length) : ∃ a b, t = a ++ b ∧ a ≠ [] ∧ (enc a).length + 1 ≤ m ∧
    ∀ soft n, beGo m soft (n + 1) (enc t) = (enc a ++ [61]) :: beGo m soft n (enc b) := by
  have pos : ∀ (a : PStr) p, 0 < p → p ≤ (enc t).length → (enc t).take p = enc a → a ≠ [] := by
    rintro a p h1 h2 h3 rfl
    have := congrArg List.length h3; simp [enc] at this; simp [enc] at h2; omega
  by_cases c1 : (enc t)[m - 3]? = some 61
  · obtain ⟨a, b, e1, e2, e3⟩ := cut_at t _ ho c1
    refine ⟨a, b, e1, pos a (m - 3) (by omega) (by omega) e2, by rw [← e2]; simp; omega, fun soft n => ?_⟩
    rw [beGo, if_pos hl, if_pos c1, e3, show m - 2 = m - 3 + 1 by omega, List.take_add_one, e2, c1]; rfl
  · by_cases c2 : (enc t)[m - 2]? = some 61
    · obtain ⟨a, b, e1, e2, e3⟩ := cut_at t _ ho c2
      refine ⟨a, b, e1, pos a (m - 2) (by omega) (by omega) e2, by rw [← e2]; simp; omega, fun soft n => ?_⟩
      rw [beGo, if_pos hl, if_neg c1, if_pos c2, e3, show m - 1 = m - 2 + 1 by omega, List.take_add_one, e2, c2]; rfl
    · obtain ⟨a, b, e1, e2, e3⟩ := cut_after t (m - 1) ho (by omega) (fun _ => by simpa [show m - 1 - 1 = m - 2 by omega] using c2)
        (fun _ => by simpa [show m - 1 - 2 = m - 3 by omega] using c1)
      refine ⟨a, b, e1, pos a (m - 1) (by omega) (by omega) e2, by rw [← e2]; simp; omega, fun soft n => ?_⟩
      rw [beGo, if_pos hl, if_neg c1, if_neg c2, e2, e3]

end PyLean.TextLibs.Em
