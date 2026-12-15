import PyLean.TextLibs.StringModTpl
import PyLean.StrSearch.Strip

/-!
The line and column of `Template._invalid` (`Lib/string/__init__.py:116-126`) without
`splitlines`: a line break is a character for which `str.splitlines` breaks (`\n`, `\r`, `\v`,
`\f`, `\x1c`-`\x1e`, `\x85`, U+2028, U+2029), a `\r\n` counting as one; the line is one more than
the breaks that end before the last character of `template[:i]`, the column the number of
characters after the last of them.
-/

namespace PyLean.TextLibs.StringMod

open PyLean
open PyLean.StrSearch (uniLinebreak splitlines lineBreak lineBreak_append lineBreak_snd_len strSplitlines)

/-- The positions just after each line break of `l` (counted from `o`); `\r\n` is one break. -/
def breakEnds (o : Nat) : List Nat → List Nat
  | [] => []
  | c :: t =>
    if c = 13 ∧ t.head? = some 10 then (o + 2) :: breakEnds (o + 2) t.tail
    else if uniLinebreak c then (o + 1) :: breakEnds (o + 1) t
    else breakEnds (o + 1) t
termination_by l => l.length
decreasing_by all_goals simp_wf; all_goals (try have := List.length_tail (l := t)); all_goals omega

/-- `(lineno, colno)` of a placeholder whose `invalid` group starts at `i`, for `pre` the text
before it: `(1, 1)` for no text; else one more than the line breaks that end before the end of
`pre`, and the characters after the last of them. -/
def lineColSpec (pre : Str) : Nat × Nat :=
  if pre = [] then (1, 1)
  else
    let es := (breakEnds 0 pre).filter (· < pre.length)
    (es.length + 1, pre.length - es.getLastD 0)

theorem mem_takeWhile_p {p : Nat → Bool} : ∀ {l : List Nat} {x : Nat}, x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | y :: l, x, h => by
    by_cases hy : p y = true
    · rw [List.takeWhile_cons_of_pos hy] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact hy
      · exact mem_takeWhile_p h
    · rw [List.takeWhile_cons_of_neg hy] at h; simp at h

theorem breakEnds_shift :∀ (n : Nat) (l : List Nat), l.length ≤ n → ∀ o,
    breakEnds o l = (breakEnds 0 l).map (· + o) := by
  intro n
  induction n with
  | zero =>
    intro l hl o
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [breakEnds]
  | succ n ih =>
    intro l hl o
    cases l with
    | nil => simp [breakEnds]
    | cons c t =>
      simp only [List.length_cons] at hl
      have ht : t.tail.length ≤ n := by have := List.length_tail (l := t); omega
      rw [breakEnds.eq_2, breakEnds.eq_2]
      by_cases h1 : c = 13 ∧ t.head? = some 10
      · simp only [h1, and_self, ↓reduceIte, List.map_cons]
        rw [ih _ ht (o + 2), ih _ ht (0 + 2)]
        simp only [List.map_map, List.cons.injEq]
        constructor
        · omega
        · apply List.map_congr_left; intro x _; simp; omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : uniLinebreak c = true
        · simp only [h2, ↓reduceIte, List.map_cons]
          rw [ih _ (by omega) (o + 1), ih _ (by omega) (0 + 1)]
          simp only [List.map_map, List.cons.injEq]
          constructor
          · omega
          · apply List.map_congr_left; intro x _; simp; omega
        · simp only [h2, ↓reduceIte, Bool.false_eq_true]
          rw [ih _ (by omega) (o + 1), ih _ (by omega) (0 + 1)]
          simp only [List.map_map]
          apply List.map_congr_left; intro x _; simp; omega

theorem breakEnds_noBreak (t : List Nat) : ∀ (l : List Nat) (o : Nat),
    (∀ x ∈ l, uniLinebreak x = false) → breakEnds o (l ++ t) = breakEnds (o + l.length) t := by
  intro l
  induction l with
  | nil => intro o _; simp
  | cons x l ih =>
    intro o h
    have hx := h x (by simp)
    have hx13 : x ≠ 13 := by intro e; subst e; simp [uniLinebreak] at hx
    rw [List.cons_append, breakEnds]
    simp only [hx13, false_and, ↓reduceIte, hx, Bool.false_eq_true]
    rw [ih (o + 1) (fun y hy => h y (by simp [hy]))]
    congr 1; simp only [List.length_cons]; omega

theorem filter_map_add (L : List Nat) (a n : Nat) :
    (L.map (· + a)).filter (· < n + a) = (L.filter (· < n)).map (· + a) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h : x < n
    · have : x + a < n + a := by omega
      simp [h, this, ih]
    · have : ¬ x + a < n + a := by omega
      simp [h, this, ih]

theorem getLastD_map_add (a : Nat) : ∀ (L : List Nat) (b : Nat),
    (L.map (· + a)).getLastD (b + a) = L.getLastD b + a := by
  intro L
  induction L with
  | nil => intro b; rfl
  | cons x L ih => intro b; simp only [List.map_cons, List.getLastD_cons]; exact ih x

/-- The step of `splitlines`: the first line and the rest, and the break ends. -/
theorem lineBreak_ends (s : List Nat) (hs : (s.dropWhile (fun x => !uniLinebreak x)) ≠ []) :
    breakEnds 0 s = (lineBreak uniLinebreak true s).1.length ::
      (breakEnds 0 (lineBreak uniLinebreak true s).2).map (· + (lineBreak uniLinebreak true s).1.length) := by
  have e := List.takeWhile_append_dropWhile (p := fun x => !uniLinebreak x) (l := s)
  have hpfx : ∀ x ∈ s.takeWhile (fun x => !uniLinebreak x), uniLinebreak x = false := by
    intro x hx
    have := mem_takeWhile_p hx
    simpa using this
  match hd : s.dropWhile (fun x => !uniLinebreak x), hs with
  | c :: cs, _ =>
    have hc : uniLinebreak c = true := by
      have := List.head_dropWhile_not (fun x => !uniLinebreak x) (l := s) (by rw [hd]; simp)
      simp only [hd, List.head_cons] at this
      simpa using this
    conv => lhs; rw [← e, hd, breakEnds_noBreak _ _ 0 hpfx]
    unfold lineBreak
    simp only [hd]
    by_cases h1 : c = 13 ∧ cs.head? = some 10
    · simp only [h1, and_self, ↓reduceIte]
      rw [breakEnds]
      simp only [h1, and_self, ↓reduceIte, List.length_append, List.length_cons, List.length_nil]
      rw [breakEnds_shift _ cs.tail (Nat.le_refl _) (0 + (s.takeWhile _).length + 2)]
      have : cs.drop 1 = cs.tail := by cases cs <;> rfl
      rw [this]
      simp only [List.cons.injEq]
      constructor
      · omega
      · apply List.map_congr_left; intro x _; omega
    · simp only [h1, ↓reduceIte]
      rw [breakEnds]
      simp only [h1, ↓reduceIte, hc, List.length_append, List.length_cons, List.length_nil]
      rw [breakEnds_shift _ cs (Nat.le_refl _) (0 + (s.takeWhile _).length + 1)]
      simp only [List.cons.injEq]
      constructor
      · omega
      · apply List.map_congr_left; intro x _; omega

theorem lineBreak_none (s : List Nat) (hs : (s.dropWhile (fun x => !uniLinebreak x)) = []) :
    lineBreak uniLinebreak true s = (s, []) ∧ breakEnds 0 s = [] := by
  have e := List.takeWhile_append_dropWhile (p := fun x => !uniLinebreak x) (l := s)
  have hpfx : ∀ x ∈ s.takeWhile (fun x => !uniLinebreak x), uniLinebreak x = false := by
    intro x hx
    have := mem_takeWhile_p hx
    simpa using this
  rw [hs, List.append_nil] at e
  constructor
  · unfold lineBreak; simp only [hs]; rw [e]
  · have := breakEnds_noBreak [] _ 0 hpfx
    rw [List.append_nil, e] at this
    rw [this]; simp [breakEnds]

/-- `splitlines(keepends=True)` against the break ends. -/
theorem splitlines_breakEnds : ∀ (n : Nat) (s : List Nat), s.length ≤ n → s ≠ [] →
    (splitlines uniLinebreak true s).length = ((breakEnds 0 s).filter (· < s.length)).length + 1 ∧
    (splitlines uniLinebreak true s).dropLast.flatten.length =
      ((breakEnds 0 s).filter (· < s.length)).getLastD 0 := by
  intro n
  induction n with
  | zero => intro s hs hne; exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ n ih =>
    intro s hs hne
    have happ := lineBreak_append uniLinebreak s
    rw [splitlines]
    simp only [hne, ↓reduceDIte]
    by_cases hd : (s.dropWhile (fun x => !uniLinebreak x)) = []
    · obtain ⟨h1, h2⟩ := lineBreak_none s hd
      rw [h1, h2]
      simp [splitlines]
    · rw [lineBreak_ends s hd]
      generalize hl : (lineBreak uniLinebreak true s).1 = line at happ ⊢
      generalize hr : (lineBreak uniLinebreak true s).2 = rest at happ ⊢
      subst happ
      by_cases hrest : rest = []
      · subst hrest
        simp [splitlines, breakEnds]
      · have hlen : rest.length ≤ n := by
          have := lineBreak_snd_len uniLinebreak true hne
          rw [hr] at this; simp only [List.length_append] at hs this; omega
        obtain ⟨ih1, ih2⟩ := ih rest hlen hrest
        have hlpos : line.length + rest.length = (line ++ rest).length := by simp
        simp only [List.length_append]
        have hlt : line.length < line.length + rest.length := by
          have := List.length_pos_iff.mpr hrest; omega
        rw [List.filter_cons]
        simp only [hlt, decide_true, ↓reduceIte]
        rw [show line.length + rest.length = rest.length + line.length by omega, filter_map_add]
        have hsr : splitlines uniLinebreak true rest ≠ [] := by
          intro h; rw [h] at ih1; simp at ih1
        constructor
        · simp [ih1]
        · rw [List.dropLast_cons_of_ne_nil hsr, List.flatten_cons, List.length_append, ih2,
            List.getLastD_cons]
          have := getLastD_map_add line.length ((breakEnds 0 rest).filter (· < rest.length)) 0
          rw [Nat.zero_add] at this
          rw [this]; omega

/-- `_invalid`'s line and column, for every template and every start `i` of the `invalid` group
(a position of the template, so `i ≤ len(template)`). -/
theorem invalidLC_spec (tmpl : Str) (i : Nat) (hi : i ≤ tmpl.length) :
    invalidLC tmpl i = lineColSpec (tmpl.take i) := by
  unfold invalidLC lineColSpec
  have hlen : (tmpl.take i).length = i := by simp; omega
  by_cases h : tmpl.take i = []
  · simp [h, strSplitlines, splitlines]
  · obtain ⟨h1, h2⟩ := splitlines_breakEnds _ (tmpl.take i) (Nat.le_refl _) h
    have hne : (strSplitlines (tmpl.take i) true).isEmpty = false := by
      unfold strSplitlines
      cases hh : splitlines uniLinebreak true (tmpl.take i) with
      | nil => rw [hh] at h1; simp at h1
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte, h]
    unfold strSplitlines
    rw [h1, h2, hlen]

end PyLean.TextLibs.StringMod
