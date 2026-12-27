import PyLean.CoreLibs.ArgMod.HelpRows
import PyLean.CoreLibs.ArgMod.BuildRows2

/-! `HelpFormatter`, continued: markup, `%`, lines, one action, sections, the filling of the formatter and its theme. -/

namespace PyLean.CoreLibs.ArgMod.Help

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### Markup -/

theorem mark_fuel (a b : PStr) (n : Nat) : ∀ (m : Nat) (s : PStr), s.length ≤ n → s.length ≤ m → markLoop a b n s = markLoop a b m s := by
  induction n with
  | zero => intro m s h _; have : s = [] := List.length_eq_zero_iff.1 (by omega); subst this; cases m <;> simp [markLoop]
  | succ n ih =>
    intro m s h h'
    cases s with
    | nil => cases m <;> simp [markLoop]
    | cons c s =>
      cases m with
      | zero => simp at h'
      | succ m =>
        simp only [List.length_cons] at h h'
        have h1 := ih m s (by omega) (by omega)
        have hd : ∀ (t : PStr) (k : Nat), t.length ≤ s.length → markLoop a b n ((t.dropWhile (· ≠ 96)).drop k) = markLoop a b m ((t.dropWhile (· ≠ 96)).drop k) := by
          intro t k ht
          have := (List.dropWhile_suffix (l := t) (· ≠ 96)).length_le
          apply ih <;> simp only [List.length_drop] <;> omega
        simp only [markLoop]
        have hl : (if s.head? = some 96 then s.drop 1 else s).length ≤ s.length := by split <;> simp
        rw [h1, hd _ _ hl]
theorem mark_eq (a b : PStr) (n : Nat) (s : PStr) (h : s.length ≤ n) : markLoop a b n s = markLoop a b s.length s := mark_fuel a b n _ s h (Nat.le_refl _)
theorem no_tick : ∀ t : PStr, 96 ∉ t.takeWhile (· ≠ 96)
  | [] => by simp
  | c :: t => by
    by_cases h : c = 96
    · simp [h]
    · simp only [List.takeWhile_cons, ne_eq, h, not_false_eq_true, decide_true, if_true, List.mem_cons, not_or]
      exact ⟨fun e => h e.symm, by simpa using no_tick t⟩
theorem take_body (body rest : PStr) (h : 96 ∉ body) : (body ++ 96 :: rest).takeWhile (· ≠ 96) = body ∧ (body ++ 96 :: rest).dropWhile (· ≠ 96) = 96 :: rest := by
  have hp : ∀ x ∈ body, (decide (x ≠ 96)) = true := fun x hx => by simp; intro e; subst e; exact h hx
  constructor
  · rw [List.takeWhile_append_of_pos hp]; simp
  · rw [List.dropWhile_append_of_pos hp]; simp

/-- `_apply_text_markup`: nothing is changed without colours. Else, from the left: `` `x` `` and ``` ``x`` ``` where `x` is not empty and has no backtick give `x` between the two codes; every other
character stays. -/
def MarkRow (f : Fmt → PStr → PStr) : Prop := ∀ F,
  (F.t.reset = [] → ∀ s, f F s = s) ∧
  (F.t.reset ≠ [] → f F [] = [] ∧ (∀ c s, c ≠ 96 → f F (c :: s) = c :: f F s) ∧
    (∀ x s, x ≠ [] → 96 ∉ x → f F (96 :: (x ++ 96 :: s)) = F.t.progExtra ++ x ++ F.t.reset ++ f F s) ∧
    (∀ x s, x ≠ [] → 96 ∉ x → f F (96 :: 96 :: (x ++ 96 :: 96 :: s)) = F.t.progExtra ++ x ++ F.t.reset ++ f F s) ∧
    (∀ s, (∀ x r, x ≠ [] → 96 ∉ x → s ≠ x ++ 96 :: r ∧ s ≠ 96 :: (x ++ 96 :: 96 :: r)) → f F (96 :: s) = 96 :: f F s))
theorem mark_row : MarkRow markup := by
  intro F
  refine ⟨fun h s => by simp [markup, h], fun h => ?_⟩
  simp only [markup, h, if_false]
  refine ⟨rfl, fun c s hc => by simp [markLoop, hc], fun x s hx h96 => ?_, fun x s hx h96 => ?_, fun s hs => ?_⟩
  · have hh : (x ++ 96 :: s).head? ≠ some 96 := by
      cases x with
      | nil => exact absurd rfl hx
      | cons d x => simp at h96 ⊢; exact fun e => h96.1 e.symm
    simp only [List.length_cons, markLoop, ne_eq, not_true, if_false, hh, (take_body x s h96).1, (take_body x s h96).2]
    rw [if_pos ⟨hx, by simp⟩]
    simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero]
    rw [mark_eq _ _ _ s (by simp; omega)]
  · simp only [List.length_cons, markLoop, ne_eq, not_true, if_false, List.head?_cons, if_true, List.drop_succ_cons, List.drop_zero, (take_body x (96 :: s) h96).1, (take_body x (96 :: s) h96).2]
    rw [if_pos ⟨hx, by simp⟩]
    simp only [List.length_cons, List.length_nil, List.drop_succ_cons, List.drop_zero]
    rw [mark_eq _ _ _ s (by simp; omega)]
  · simp only [List.length_cons, markLoop, ne_eq, not_true, if_false]
    rw [if_neg]
    rintro ⟨hx, hr⟩
    have hsplit : ∀ t : PStr, t = t.takeWhile (· ≠ 96) ++ t.dropWhile (· ≠ 96) := fun t => (List.takeWhile_append_dropWhile).symm
    have hno := no_tick
    by_cases h2 : s.head? = some 96
    · obtain ⟨s', rfl⟩ : ∃ s', s = 96 :: s' := by cases s with | nil => simp at h2 | cons d s => exact ⟨s, by simpa using h2⟩
      simp only [List.head?_cons, if_true, List.drop_succ_cons, List.drop_zero] at hx hr
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 hr
      refine (hs _ r hx (hno s')).2 ?_
      have := hsplit s'
      rw [← hr] at this
      simpa using this
    · simp only [h2, if_false] at hx hr
      obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 hr
      refine (hs _ r hx (hno s)).1 ?_
      have := hsplit s
      rw [← hr] at this
      simpa using this
def FC : Fmt := { prog := cs "p", t := { progExtra := [7], reset := [7], long := [7] } }
theorem mark_wrong : ¬ MarkRow (fun F s => markLoop F.t.progExtra F.t.reset s.length s) ∧ ¬ MarkRow (fun _ s => s) ∧ ¬ MarkRow (fun F s => markup F (s.filter (· ≠ 96))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h F0).1 rfl (cs "`a`")) (by decide +kernel)
  · exact absurd (((h FC).2 (by decide)).2.2.1 [97] [] (by decide) (by decide)) (by decide +kernel)
  · exact absurd (((h FC).2 (by decide)).2.2.1 [97] [] (by decide) (by decide)) (by decide +kernel)

/-! ### Lines -/

/-- The words dealt out to lines with these numbers of words. -/
def deal : List Nat → List PStr → List PStr
  | [], _ => []
  | n :: l, w => join [32] (w.take n) :: deal l (w.drop n)
theorem recolor_eq (l : List PStr) : ∀ plain col, recolor plain col l = if (l.map words).flatten.isPrefixOf plain then some (deal (l.map fun x => (words x).length) col) else none := by
  induction l with
  | nil => intro p c; simp [recolor, deal]
  | cons x l ih =>
    intro p c
    simp only [recolor, ih, List.map_cons, List.flatten_cons, deal]
    by_cases h : p.take (words x).length = words x
    · have hp : p = words x ++ p.drop (words x).length := by conv => lhs; rw [← List.take_append_drop (words x).length p, h]
      have : (words x ++ (l.map words).flatten).isPrefixOf p = (l.map words).flatten.isPrefixOf (p.drop (words x).length) := by
        rw [Bool.eq_iff_iff, List.isPrefixOf_iff_prefix, List.isPrefixOf_iff_prefix]
        conv => lhs; rw [hp]
        exact List.prefix_append_right_inj _
      rw [this, if_neg (fun x => x h)]
      split <;> simp
    · have : (words x ++ (l.map words).flatten).isPrefixOf p = false := by
        rw [Bool.eq_false_iff]
        intro hh
        obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 hh
        apply h; rw [← hr]; simp
      simp [h, this]

/-- `_split_lines`: the lines as they are in the class for raw text. Else blanks as in `_fill_text`, then: without colours the lines of `textwrap`; with colours nothing but the text if nothing
of it is visible, else the lines of the visible text, with the coloured words dealt out to them (words that are only codes are left out if the numbers differ), or as they are, without colours, if
`textwrap` has split a word. -/
def SplitRow (f : ∀ {U : Type}, Env U → Fmt → PStr → Int → R U (List PStr)) : Prop := ∀ {U : Type} (E : Env U) F s w,
  (F.style.rawText = true → f E F s w = .ok (E.lines s false)) ∧
  (F.style.rawText = false →
    let t := strip (oneSpace s)
    let p := strip (oneSpace (E.decolor t))
    (E.decolor t = t → f E F s w = E.wrap t w) ∧
    (E.decolor t ≠ t → (p = [] → f E F s w = .ok [t]) ∧
      (p ≠ [] → (∀ e, E.wrap p w = .error e → f E F s w = .error e) ∧
        ∀ l, E.wrap p w = .ok l →
          ((l.map words).flatten <+: words p → f E F s w = .ok (deal (l.map fun x => (words x).length) (if (words t).length = (words p).length then words t else (words t).filter fun x => decide (E.decolor x ≠ [])))) ∧
          (¬ (l.map words).flatten <+: words p → f E F s w = .ok l))))
theorem split_row : SplitRow splitLines := by
  intro U E F s w
  refine ⟨fun h => by simp [splitLines, h], fun h => ?_⟩
  dsimp only
  refine ⟨fun h1 => by simp [splitLines, h, h1], fun h1 => ⟨fun h2 => by simp [splitLines, h, h1, h2], fun h2 => ⟨fun e he => by simp [splitLines, h, h1, h2, he, bind, Except.bind], fun l hl => ⟨fun h3 => ?_, fun h3 => ?_⟩⟩⟩⟩
  · simp only [splitLines, h, h1, h2, hl, bind, Except.bind, recolor_eq, if_false, Bool.false_eq_true, List.isPrefixOf_iff_prefix.2 h3, if_true, Option.getD_some]
    split <;> simp_all
  · have : (l.map words).flatten.isPrefixOf (words (strip (oneSpace (E.decolor (strip (oneSpace s)))))) = false := by rw [Bool.eq_false_iff]; exact fun hh => h3 (List.isPrefixOf_iff_prefix.1 hh)
    simp [splitLines, h, h1, h2, hl, bind, Except.bind, recolor_eq, this]
theorem split_wrong :
    ¬ SplitRow (fun E _ s w => E.wrap (strip (oneSpace s)) w) ∧ ¬ SplitRow (fun E F s w => splitLines E F (E.decolor s) w) ∧ ¬ SplitRow (fun E F s w => if F.style.rawText then .ok (E.lines s true) else splitLines E F s w) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((((h E0 F0 [7, 97, 7, 32, 7] 5).2 rfl).2 (by decide +kernel)).2 (by decide +kernel) |>.2 [[97]] (by decide +kernel) |>.1 (List.isPrefixOf_iff_prefix.1 (by decide +kernel))) (by decide +kernel)
  · exact absurd ((((h E0 F0 [7, 97, 7] 5).2 rfl).2 (by decide +kernel)).2 (by decide +kernel) |>.2 [[97]] (by decide +kernel) |>.1 (List.isPrefixOf_iff_prefix.1 (by decide +kernel))) (by decide +kernel)
  · exact absurd ((h E0 { F0 with style := { rawText := true } } [97] 5).1 rfl) (by decide +kernel)

/-! ### `%` -/

section
variable {U : Type}
theorem colorize_fuel (E : Env U) (F : Fmt) (p : List (PStr × Val U)) (n : Nat) : ∀ (m : Nat) (s : PStr), s.length ≤ n → s.length ≤ m → colorize E F p n s = colorize E F p m s := by
  induction n with
  | zero => intro m s h _; have : s = [] := List.length_eq_zero_iff.1 (by omega); subst this; cases m <;> simp [colorize]
  | succ n ih =>
    intro m s h h'
    cases s with
    | nil => cases m <;> simp [colorize]
    | cons c s =>
      cases m with
      | zero => simp at h'
      | succ m =>
        simp only [List.length_cons] at h h'
        have hd : ∀ k, colorize E F p n (s.drop k) = colorize E F p m (s.drop k) := fun k => ih m _ (by simp; omega) (by simp; omega)
        have h0 := hd 0
        simp only [List.drop_zero] at h0
        simp only [colorize, h0, hd]
/-- `re.sub(fmt_spec, colorize, help_string)`: from the left, `%%` gives `%`; `%(key)...` gives the value of the key alone, formatted, between the codes; another specifier is formatted with the
whole dict, without codes; every other character stays. `specAt` finds the key and the length of the specifier. -/
def ColorizeRow (f : ∀ {U : Type}, Env U → Fmt → List (PStr × Val U) → PStr → R U PStr) : Prop := ∀ {U : Type} (E : Env U) F p,
  f E F p [] = .ok [] ∧ (∀ c s, c ≠ 37 → f E F p (c :: s) = (f E F p s).map (c :: ·)) ∧ (∀ s, f E F p (37 :: 37 :: s) = (f E F p s).map (37 :: ·)) ∧
  (∀ s, s.head? ≠ some 37 → (specAt s = none → f E F p (37 :: s) = (f E F p s).map (37 :: ·)) ∧
    (∀ m, specAt s = some (none, m) → f E F p (37 :: s) = (E.mod (37 :: s.take m) p).bind fun x => (f E F p (s.drop m)).map (x ++ ·)) ∧
    (∀ k m, specAt s = some (some k, m) → (p.lookup k = none → f E F p (37 :: s) = .error (.py "KeyError" k)) ∧
      ∀ v, p.lookup k = some v → f E F p (37 :: s) = (E.mod (37 :: s.take m) [(k, v)]).bind fun x => (f E F p (s.drop m)).map (F.t.value ++ x ++ F.t.reset ++ ·)))
def colorOf (E : Env U) (F : Fmt) (p : List (PStr × Val U)) (s : PStr) : R U PStr := colorize E F p s.length s
theorem colorize_row : ColorizeRow colorOf := by
  intro U E F p
  have hf : ∀ (s : PStr) k, colorize E F p s.length (s.drop k) = colorOf E F p (s.drop k) := fun s k => colorize_fuel E F p _ _ _ (by simp) (Nat.le_refl _)
  have h1 : ∀ s c, colorize E F p (s.length + 1) (c :: s) = colorOf E F p (c :: s) := fun _ _ => rfl
  dsimp only
  refine ⟨rfl, fun c s hc => ?_, fun s => ?_, fun s hs => ⟨fun h => ?_, fun m h => ?_, fun k m h => ⟨fun hk => ?_, fun v hk => ?_⟩⟩⟩
  · rw [← h1]; simp only [colorize, ne_eq, hc, not_false_eq_true, if_true]; simp only [colorOf, bind, Except.bind, Except.map]
  · rw [← h1]; simp only [colorize, ne_eq, not_true, if_false, List.head?_cons, if_true, hf]; simp only [List.drop_succ_cons, List.drop_zero, bind, Except.bind, Except.map]
  · rw [← h1]; simp only [colorize, ne_eq, not_true, if_false, hs, h]; simp only [colorOf, bind, Except.bind, Except.map]
  · rw [← h1]; simp only [colorize, ne_eq, not_true, if_false, hs, h, hf]; simp only [bind, Except.bind, Except.map]
  · rw [← h1]; simp only [colorize, ne_eq, not_true, if_false, hs, h, hk]
  · rw [← h1]; simp only [colorize, ne_eq, not_true, if_false, hs, h, hk, hf]; simp only [bind, Except.bind, Except.map]

/-- `_expand_help`: a help of None is the text `None`; without `%` only the markup; else the errors of the dict and of the operator `%` on the whole text, and that text without colours; with
colours the text is made again, piece by piece, and marked up. -/
def ExpandRow (f : ∀ {U : Type}, OnAct U PStr) : Prop := ∀ {U : Type} (E : Env U) F (a : Act U),
  let h := (helpString F a).getD (cs "None")
  (37 ∉ h → f E F a = .ok (markup F h)) ∧
  (37 ∈ h → (∀ e, params E F a = .error e → f E F a = .error e) ∧ ∀ p, params E F a = .ok p → (∀ e, E.mod h p = .error e → f E F a = .error e) ∧
    ∀ r, E.mod h p = .ok r → (F.t.reset = [] → f E F a = .ok r) ∧ (F.t.reset ≠ [] → f E F a = (colorOf E F p h).map (markup F)))
theorem expand_row : ExpandRow expandHelp := by
  intro U E F a
  dsimp only
  refine ⟨fun h => by simp [expandHelp, h], fun h => ⟨fun e h1 => by simp [expandHelp, h, h1, bind, Except.bind], fun p h1 => ⟨fun e h2 => by simp [expandHelp, h, h1, h2, bind, Except.bind], fun r h2 => ⟨fun h3 => by simp [expandHelp, h, h1, h2, h3, bind, Except.bind], fun h3 => ?_⟩⟩⟩⟩
  simp only [expandHelp, h, not_true, if_false, h1, h2, h3, bind, Except.bind, colorOf, Except.map]
/-- The dict of the help text: `prog` and the attributes of the action, which have different names, without those that are `SUPPRESS`, and `__name__` for a value that has one; `choices`, if it is
there and not None, as one text with commas. -/
def ParamsRow (f : ∀ {U : Type}, OnAct U (List (PStr × Val U))) : Prop := ∀ {U : Type} (E : Env U) F (a : Act U), ((E.vars a).map (·.1)).Nodup →
  let get (k : PStr) : Option (Val U) := (if k = cs "prog" then some (.str F.prog) else (E.vars a).lookup k).bind (keep E)
  (get (cs "choices") = none ∨ get (cs "choices") = some .none → ∃ p, f E F a = .ok p ∧ ∀ k, p.lookup k = get k) ∧
  (∀ l, get (cs "choices") = some (.list l) → (∀ e, l.mapM E.str = .error e → f E F a = .error e) ∧
    ∀ t, l.mapM E.str = .ok t → ∃ p, f E F a = .ok p ∧ ∀ k, p.lookup k = if k = cs "choices" then some (.str (join (cs ", ") t)) else get k) ∧
  (∀ s, get (cs "choices") = some (.str s) → ∃ p, f E F a = .ok p ∧ ∀ k, p.lookup k = if k = cs "choices" then some (.str (join (cs ", ") (s.map fun c => [c]))) else get k)
theorem put_keys (k : PStr) (v : Val U) : ∀ l : List (PStr × Val U), (∀ x, x ∈ (put k v l).map (·.1) ↔ x = k ∨ x ∈ l.map (·.1)) ∧ ((l.map (·.1)).Nodup → ((put k v l).map (·.1)).Nodup)
  | [] => by simp [put]
  | (n, w) :: l => by
    have ih := put_keys k v l
    unfold put
    by_cases h : n = k
    · subst h; simp
    · simp only [h, if_false, List.map_cons, List.mem_cons, List.nodup_cons, ih.1]
      exact ⟨fun x => by grind, fun hh => ⟨by grind, ih.2 hh.2⟩⟩
theorem lookup_keep (g : Val U → Option (Val U)) (k : PStr) : ∀ l : List (PStr × Val U), (l.map (·.1)).Nodup → (l.filterMap fun q => (g q.2).map (q.1, ·)).lookup k = (l.lookup k).bind g
  | [], _ => rfl
  | (n, v) :: l, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    have ih := lookup_keep g k l h.2
    have hn : k = n → l.lookup k = none := fun e => by subst e; rw [List.lookup_eq_none_iff]; intro q hq; simp; intro e; exact h.1 (e ▸ List.mem_map_of_mem hq)
    rw [List.filterMap_cons, List.lookup_cons]
    by_cases e : k = n
    · have h2 := hn e
      subst e
      cases hg : g v <;> simp [hg, ih, h2]
    · have : (k == n) = false := by simpa using e
      cases hg : g v <;> simp [hg, ih, this, List.lookup_cons]
theorem params_row : ParamsRow params := by
  intro U E F a hv
  have hl : ∀ k, ((put (cs "prog") (.str F.prog) (E.vars a)).filterMap fun q => (keep E q.2).map (q.1, ·)).lookup k = (if k = cs "prog" then some (.str F.prog) else (E.vars a).lookup k).bind (keep E) := by
    intro k; rw [lookup_keep _ _ _ ((put_keys _ _ _).2 hv), Build.lookup_put]
  dsimp only
  let base := (put (cs "prog") (.str F.prog) (E.vars a)).filterMap fun q => (keep E q.2).map (q.1, ·)
  refine ⟨fun h => ⟨base, ?_, hl⟩, fun l h => ⟨fun e he => ?_, fun t ht => ⟨put (cs "choices") (.str (join (cs ", ") t)) base, ?_, fun k => ?_⟩⟩, fun s h => ⟨put (cs "choices") (.str (join (cs ", ") (s.map fun c => [c]))) base, ?_, fun k => ?_⟩⟩
  · rw [← hl] at h; unfold params; dsimp only; rcases h with h | h <;> rw [h]
  · rw [← hl] at h; unfold params; dsimp only; rw [h]; simp [he, bind, Except.bind]
  · rw [← hl] at h; unfold params; dsimp only; rw [h]; simp [ht, bind, Except.bind, base]
  · rw [Build.lookup_put, hl]
  · rw [← hl] at h; unfold params; dsimp only; rw [h]; simp [bind, Except.bind, base]
  · rw [Build.lookup_put, hl]
end
theorem expand_wrong :
    ¬ ExpandRow (fun E F a => .ok (markup F ((helpString F a).getD []))) ∧ ¬ ExpandRow (fun E F a => do E.mod ((helpString F a).getD []) (← params E F a)) ∧ ¬ ExpandRow (fun E F a => (expandHelp E F a).map (oneSpace ·)) ∧
    ¬ ExpandRow (fun E F a => do .ok (markup F (← E.mod ((helpString F a).getD []) (← params E F a)))) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (((h E0 F0 { AT with help := some (cs "%") }).2 (by decide +kernel)).2 _ rfl |>.2 (cs "%p") (by decide +kernel) |>.1 rfl) (by decide +kernel)
  · exact absurd ((h E0 F0 AT).1 (by decide +kernel)) (by decide +kernel)
  · exact absurd ((h E0 F0 { AT with help := some [32, 32] }).1 (by decide +kernel)) (by decide +kernel)
  · exact absurd (((h E0 FC { AT with help := some (cs "%(prog)s") }).2 (by decide +kernel)).2 _ rfl |>.2 _ rfl |>.2 (by decide)) (by decide +kernel)
def txt : Option (Val Nat) → Option PStr
  | some (.str s) => some s
  | _ => none
theorem params_wrong :
    ¬ ParamsRow (fun E _ a => .ok (E.vars a)) ∧ ¬ ParamsRow (fun E F a => .ok (put (cs "prog") (.str F.prog) (E.vars a))) ∧ ¬ ParamsRow (fun _ _ _ => .ok []) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨p, h1, h2⟩ := (h E0 F0 AT (by decide +kernel)).1 (.inl (by decide +kernel)); cases h1; exact absurd (congrArg txt (h2 (cs "prog"))) (by decide +kernel)
  · obtain ⟨p, h1, h2⟩ := (h E0 F0 { AT with dest := SUPPRESS } (by decide +kernel)).1 (.inl (by decide +kernel)); cases h1; exact absurd (congrArg txt (h2 (cs "dest"))) (by decide +kernel)
  · obtain ⟨p, h1, h2⟩ := (h E0 F0 AT (by decide +kernel)).1 (.inl (by decide +kernel)); cases h1; exact absurd (congrArg txt (h2 (cs "prog"))) (by decide +kernel)
end PyLean.CoreLibs.ArgMod.Help
