import PyLean.CoreLibs.ArgMod.HelpRows2

/-! `HelpFormatter`, continued: one action, sections, the filling of the formatter and its theme. -/

namespace PyLean.CoreLibs.ArgMod.Help

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.ArgMod
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ### An action -/

theorem replace_self (s : PStr) (n : Nat) : ∀ t : PStr, t.length ≤ n → replaceAll s s (n + 1) t = t := by
  induction n with
  | zero => intro t h; have : t = [] := List.length_eq_zero_iff.1 (by omega); subst this; simp only [replaceAll]; split <;> simp_all
  | succ n ih =>
    intro t h
    cases t with
    | nil => simp only [replaceAll]; split <;> simp_all
    | cons c t =>
      simp only [List.length_cons] at h
      rw [replaceAll]
      by_cases h0 : s = []
      · subst h0; rw [if_pos rfl, ih t (by omega)]; rfl
      · rw [if_neg h0]
        by_cases hp : s.isPrefixOf (c :: t)
        · obtain ⟨r, hr⟩ := List.isPrefixOf_iff_prefix.1 hp
          have hs : 0 < s.length := List.length_pos_iff.2 h0
          have hl : s.length + r.length = t.length + 1 := by have := congrArg List.length hr; simpa using this
          rw [if_pos hp, ← hr, List.drop_left, ih r (by omega)]
        · rw [if_neg hp, ih t (by omega)]
section
variable {U : Type}
/-- The first line of an entry, where help follows: beside the help in a column of `aw`, or on a line of its own. -/
def headText (E : Env U) (ind aw : Int) (h : PStr) : PStr :=
  if ((E.decolor h).length : Int) ≤ aw then
    let s := spaces ind ++ (E.decolor h ++ List.replicate (aw.toNat - (E.decolor h).length) 32) ++ cs "  "
    replaceAll (E.decolor h) h (s.length + 1) s
  else spaces ind ++ h ++ [10]
/-- Without colours the replacement of the header by its coloured form does nothing. -/
theorem headText_plain (E : Env U) (ind aw : Int) (h : PStr) (hc : E.decolor h = h) (hw : (h.length : Int) ≤ aw) :
    headText E ind aw h = spaces ind ++ (h ++ List.replicate (aw.toNat - h.length) 32) ++ cs "  " := by
  unfold headText; rw [hc, if_pos hw]; exact replace_self _ _ _ (Nat.le_refl _)
theorem join_flat (l : List PStr) (h : ∀ p ∈ l, p ≠ SUPPRESS) : joinParts l = l.flatten := by
  induction l with
  | nil => rfl
  | cons p l ih => rw [join_row.2, if_neg (h p (by simp)), ih fun q hq => h q (by simp [hq])]; simp
theorem ends_ne (s : PStr) (c : Nat) (h : c ≠ 61) : s ++ [c] ≠ SUPPRESS := by
  intro e; have := congrArg List.getLast? e; rw [List.getLast?_append] at this
  simp [show SUPPRESS.getLast? = some 61 by decide] at this; exact h this
/-- `_format_action` without the actions below it. The column of the help is `pos`, that of the names `aw` wide. No help: the names on a line. A blank help: the first line and an empty help. Else the
expanded help, cut into lines at least 11 wide, the first after the names if they fit, the others at `pos`; an expansion that is empty leaves the names alone, without the end of the line if they fit, and one
that has no line at all is an IndexError. -/
def ActionRow (f : ∀ {U : Type}, Env U → Fmt → Int → Int → Act U → R U PStr) : Prop := ∀ {U : Type} (E : Env U) F most ind (a : Act U),
  let pos := min (most + 2) F.maxHelp
  let aw := pos - ind - 2
  (∀ e, invocation E F a = .error e → f E F most ind a = .error e) ∧
  ∀ h, invocation E F a = .ok h →
    (a.help.getD [] = [] → f E F most ind a = .ok (spaces ind ++ h ++ [10])) ∧
    (a.help.getD [] ≠ [] →
      let short : Prop := ((E.decolor h).length : Int) ≤ aw
      (strip (a.help.getD []) = [] → f E F most ind a = .ok (joinParts [headText E ind aw h] ++ (if (headText E ind aw h).getLast? = some 10 then [] else [10]))) ∧
      (strip (a.help.getD []) ≠ [] → (∀ e, expandHelp E F a = .error e → f E F most ind a = .error e) ∧
        ∀ t, expandHelp E F a = .ok t → (t = [] → f E F most ind a = .ok (joinParts [headText E ind aw h])) ∧
          (t ≠ [] → (∀ e, splitLines E F t (max (F.width - pos) 11) = .error e → f E F most ind a = .error e) ∧
            (splitLines E F t (max (F.width - pos) 11) = .ok [] → f E F most ind a = .error (.py "IndexError" (cs "list index out of range"))) ∧
            ∀ x l, splitLines E F t (max (F.width - pos) 11) = .ok (x :: l) →
              f E F most ind a = .ok (joinParts [headText E ind aw h] ++ ((if short then [] else spaces pos) ++ x ++ [10]) ++ (l.map fun y => spaces pos ++ y ++ [10]).flatten))))
theorem strip_nil : strip [] = [] := rfl
theorem spaces_ne (n : Int) : spaces n ≠ SUPPRESS := by
  intro e; have := congrArg List.head? e
  unfold spaces at this; cases h : n.natAbs with
  | zero => rw [h] at this; exact absurd this (by decide)
  | succ k => rw [h, List.replicate_succ, List.head?_cons] at this; exact absurd this (by decide)
theorem action_row : ActionRow oneAction := by
  intro U E F most ind a
  dsimp only
  refine ⟨fun e h => by simp [oneAction, h, bind, Except.bind], fun h hh => ⟨fun h1 => ?_, fun h1 => ⟨fun h2 => ?_, fun h2 => ⟨fun e h3 => ?_, fun t h3 => ⟨fun h4 => ?_, fun h4 => ⟨fun e h5 => ?_, fun h5 => ?_, fun x l h5 => ?_⟩⟩⟩⟩⟩⟩
  · simp only [oneAction, hh, bind, Except.bind, h1, strip_nil, ne_eq, not_true, false_and, if_false, nl]
    rw [if_pos (by simp), join_flat _ (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ends_ne _ 10 (by decide))]; simp
  all_goals simp only [oneAction, hh, bind, Except.bind, h1, h2, ne_eq, not_false_eq_true, not_true, true_and, if_false, if_true, nl]
  · change Except.ok (joinParts (if (headText E ind (min (most + 2) F.maxHelp - ind - 2) h).getLast? = some 10 then [headText E ind (min (most + 2) F.maxHelp - ind - 2) h] else [headText E ind (min (most + 2) F.maxHelp - ind - 2) h, [10]])) = _
    split
    · simp
    · rw [join_row.2 _ [[10]], show joinParts [[10]] = [10] by decide, join_row.2 _ ([] : List PStr), join_row.1]; split <;> simp
  · rw [h3]
  · rw [h3]; simp only [h4, if_true]; rfl
  · rw [h3]; simp only [h4, if_false, h5]
  · rw [h3]; simp only [h4, if_false, h5]; rfl
  · rw [h3]; simp only [h4, if_false, h5]
    change Except.ok (joinParts (headText E ind (min (most + 2) F.maxHelp - ind - 2) h :: _)) = _
    rw [join_row.2, join_row.2 _ [], join_row.1, join_flat]
    · congr 1; split <;> split <;> simp [spaces]
    · intro p hp
      simp only [List.mem_cons, List.mem_map] at hp
      rcases hp with hp | ⟨y, _, hp⟩ <;> subst hp <;> exact ends_ne _ 10 (by decide)

/-- What `_format_action` puts together: the entry, and those of `_get_subactions()`, if it has them, with one more indent. -/
def WithSubsRow (f : ∀ {U : Type}, Env U → Fmt → Int → Int → Act U → R U PStr) : Prop := ∀ {U : Type} (E : Env U) F most ind (a : Act U),
  (∀ e, oneAction E F most ind a = .error e → f E F most ind a = .error e) ∧
  ∀ h, oneAction E F most ind a = .ok h → (E.subs a = none → f E F most ind a = .ok (joinParts [h])) ∧
    ∀ l, E.subs a = some l → (∀ e, l.mapM (oneAction E F most (ind + F.inc)) = .error e → f E F most ind a = .error e) ∧
      ∀ r, l.mapM (oneAction E F most (ind + F.inc)) = .ok r → f E F most ind a = .ok (joinParts (h :: r))
theorem withSubs_row : WithSubsRow formatAction := by
  intro U E F most ind a
  refine ⟨fun e h => by simp [formatAction, h, bind, Except.bind], fun h hh => ⟨fun h1 => by simp [formatAction, hh, h1, bind, Except.bind, pure, Except.pure], fun l h1 => ⟨fun e h2 => ?_, fun r h2 => ?_⟩⟩⟩ <;> simp [formatAction, hh, h1, h2, bind, Except.bind]

/-- The entry of an action with a help text ends its line. False: an expansion that is empty gives no line end, so the next entry is on the same line. -/
def OwnLine : Prop := ∀ {U : Type} (E : Env U) F most ind (a : Act U) r, a.help.getD [] ≠ [] → oneAction E F most ind a = .ok r → r.getLast? = some 10
end
/-- An outside in which `%` gives the empty text. -/
def E1 : Env Nat := { E0 with mod := fun _ _ => .ok [], wrap := fun _ _ => .ok [] }
theorem ownLine_refuted : ¬ OwnLine := fun h => absurd (h E1 F0 22 2 { AT with help := some (cs "%(default)s") } _ (by decide) rfl) (by decide +kernel)
/-- The same with a default of blanks is an IndexError. -/
theorem blank_index : oneAction { E1 with mod := fun _ _ => .ok [32] } F0 22 2 { AT with help := some (cs "%(default)s") } = .error (.py "IndexError" (cs "list index out of range")) := by decide +kernel
theorem action_wrong :
    ¬ ActionRow (fun E F most ind a => oneAction E F most (ind + 1) a) ∧ ¬ ActionRow (fun E F most ind a => oneAction E F most ind { a with help := none }) ∧ ¬ ActionRow (fun E F most ind a => oneAction E { F with maxHelp := 3 } most ind a) ∧
    ¬ ActionRow (fun E F most ind a => (oneAction E F most ind a).map fun s => if s.getLast? = some 10 then s else s ++ [10]) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (((h E0 F0 22 2 { AT with help := none }).2 (cs "-a, --bb M") (by decide +kernel)).1 rfl) (by decide +kernel)
  · exact absurd ((((h E0 F0 22 2 AT).2 (cs "-a, --bb M") (by decide +kernel)).2 (by decide)).2 (by decide +kernel) |>.2 (cs "h") (by decide +kernel) |>.2 (by decide) |>.2.2 (cs "h") [] (by decide +kernel)) (by decide +kernel)
  · exact absurd ((((h E0 F0 22 2 AT).2 (cs "-a, --bb M") (by decide +kernel)).2 (by decide)).2 (by decide +kernel) |>.2 (cs "h") (by decide +kernel) |>.2 (by decide) |>.2.2 (cs "h") [] (by decide +kernel)) (by decide +kernel)
  · exact absurd ((((h E1 F0 22 2 { AT with help := some (cs "%") }).2 (cs "-a, --bb M") (by decide +kernel)).2 (by decide)).2 (by decide +kernel) |>.2 [] (by decide +kernel) |>.1 rfl) (by decide +kernel)
theorem withSubs_wrong :
    ¬ WithSubsRow (fun E F most ind a => oneAction E F most ind a) ∧ ¬ WithSubsRow (fun E F most ind a => formatAction E { F with inc := 0 } most ind a) ∧ ¬ WithSubsRow (fun E F most ind a => (formatAction E F most ind a).map (· ++ [10])) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (((h E0 F0 22 2 { AT with id := 9 }).2 _ rfl).2 _ rfl |>.2 _ rfl) (by decide +kernel)
  · exact absurd (((h E0 F0 22 2 { AT with id := 9 }).2 _ rfl).2 _ rfl |>.2 _ rfl) (by decide +kernel)
  · exact absurd (((h E0 F0 22 2 AT).2 _ rfl).1 rfl) (by decide +kernel)

/-! ### Sections -/

section
variable {U : Type}
/-- `_Section.format_help`: the items in turn, indented once more unless the section is the root; nothing if they give nothing; else an empty line, the heading at the outer indent, unless it is None
or `SUPPRESS`, the items, and an empty line. -/
def SectionRow (f : ∀ {U : Type}, Env U → Fmt → List (Sec U) → Int → (Int → Nat → R U PStr) → Int → Nat → R U PStr) : Prop :=
  ∀ {U : Type} (E : Env U) F secs most child ind n (s : Sec U), secs[n]? = some s →
    let texts := s.items.mapM (itemText E F most child (if s.parent = none then ind else ind + F.inc))
    (∀ e, texts = .error e → f E F secs most child ind n = .error e) ∧
    ∀ l, texts = .ok l → (joinParts l = [] → f E F secs most child ind n = .ok []) ∧
      (joinParts l ≠ [] →
        (s.heading = none ∨ s.heading = some SUPPRESS → f E F secs most child ind n = .ok ([10] ++ joinParts [joinParts l] ++ [10])) ∧
        ∀ h, s.heading = some h → h ≠ SUPPRESS → f E F secs most child ind n = .ok ([10] ++ (spaces ind ++ F.t.heading ++ h ++ cs ":" ++ F.t.reset ++ [10]) ++ joinParts [joinParts l] ++ [10]))
theorem join_nl (l : List PStr) : joinParts ([10] :: l) = 10 :: joinParts l := by rw [join_row.2, if_neg (by decide)]; rfl
theorem section_row : SectionRow sectionStep := by
  intro U E F secs most child ind n s hs
  have hi : (if s.parent.isSome then ind + F.inc else ind) = if s.parent = none then ind else ind + F.inc := by cases s.parent <;> simp
  have key : sectionStep E F secs most child ind n = (s.items.mapM (itemText E F most child (if s.parent = none then ind else ind + F.inc))).bind fun l =>
      if joinParts l = [] then .ok [] else .ok (joinParts [nl, (match s.heading with | none => [] | some h => if h = SUPPRESS then [] else spaces ind ++ F.t.heading ++ (h ++ cs ":") ++ F.t.reset ++ nl), joinParts l, nl]) := by
    rw [← hi]; unfold sectionStep; rw [hs]; rfl
  dsimp only
  rw [key]
  have hend : ∀ x : PStr, joinParts [x, [10]] = joinParts [x] ++ [10] := by
    intro x; rw [join_row.2 x, join_row.2 x, join_row.1, show joinParts [[10]] = [10] by decide]; split <;> simp
  refine ⟨fun e h => by rw [h]; rfl, fun l h => ⟨fun h1 => by rw [h]; simp [Except.bind, h1], fun h1 => ⟨fun h2 => ?_, fun x h2 h3 => ?_⟩⟩⟩
  · rw [h]; simp only [Except.bind, h1, if_false, nl, join_nl]
    rcases h2 with h2 | h2 <;> rw [h2] <;> simp only [if_true] <;> rw [join_row.2 [], if_neg (by decide), hend] <;> simp
  · rw [h]; simp only [Except.bind, h1, if_false, nl, join_nl, h2, h3]
    rw [join_row.2 _ [_, _], if_neg (ends_ne _ 10 (by decide)), hend]; simp
theorem section_wrong :
    ¬ SectionRow (fun E F secs most child ind n => sectionStep E { F with inc := 0 } secs most child ind n) ∧ ¬ SectionRow (fun E F secs most child ind n => sectionStep E F (secs.map fun s => { s with heading := none }) most child ind n) ∧
    ¬ SectionRow (fun E F secs most child ind n => sectionStep E F (secs.map fun s => { s with parent := none }) most child (ind + F.inc) n) := by
  let S : List (Sec Nat) := [{ parent := some 0, heading := some [104], items := [.text [97]] }]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> exact absurd (((h E0 F0 S 0 (fun _ _ => .ok []) 0 0 _ rfl).2 _ rfl).2 (by decide +kernel) |>.2 [104] rfl (by decide)) (by decide +kernel)

/-- A run of at least three newlines becomes two; everything else stays. -/
def BreaksRow (f : PStr → PStr) : Prop := f [] = [] ∧ (∀ c s, c ≠ 10 → f (c :: s) = c :: f s) ∧
  ∀ n s, 0 < n → s.head? ≠ some 10 → f (List.replicate n 10 ++ s) = List.replicate (min n 2) 10 ++ f s
theorem breaks_out (k : Nat) (s : PStr) (h : s.head? ≠ some 10) : breaks k s = breaks 0 s := by
  cases s with
  | nil => rfl
  | cons c s => have : c ≠ 10 := fun e => h (by simp [e]); simp [breaks, this]
theorem breaks_run (n : Nat) : ∀ k (s : PStr), k ≤ 2 → s.head? ≠ some 10 → breaks k (List.replicate n 10 ++ s) = List.replicate (min n (2 - k)) 10 ++ breaks 0 s := by
  induction n with
  | zero => intro k s _ h; simp [breaks_out k s h]
  | succ n ih =>
    intro k s hk h
    rw [List.replicate_succ, List.cons_append]
    by_cases h2 : 2 ≤ k
    · have : k = 2 := by omega
      subst this
      simp only [breaks, if_true, Nat.le_refl]
      rw [ih 2 s hk h]; simp
    · simp only [breaks, if_true, h2, if_false]
      rw [ih (k + 1) s (by omega) h, show min (n + 1) (2 - k) = min n (2 - (k + 1)) + 1 by omega, List.replicate_succ]; rfl
theorem breaks_row : BreaksRow (breaks 0) := ⟨rfl, fun c s h => by simp [breaks, h], fun n s _ h => breaks_run n 0 s (by omega) h⟩
/-- `HelpFormatter.format_help`: the text of the root section; if there is any, long breaks are shortened, newlines at both ends go, and one comes at the end. -/
def HelpRow (f : ∀ {U : Type}, Env U → Fmt → FSt U → R U PStr) : Prop := ∀ {U : Type} (E : Env U) F (s : FSt U),
  let root := sectionHelp E F s.secs s.most (s.secs.length + 1) s.ind 0
  (∀ e, root = .error e → f E F s = .error e) ∧ (root = .ok [] → f E F s = .ok []) ∧ ∀ t, root = .ok t → t ≠ [] → f E F s = .ok (stripBy (fun c => decide (c = 10)) (breaks 0 t) ++ [10])
theorem help_row : HelpRow formatHelp := by
  intro U E F s
  refine ⟨fun e h => by simp only [formatHelp]; rw [h]; rfl, fun h => by simp only [formatHelp]; rw [h]; rfl, fun t h h1 => by simp only [formatHelp]; rw [h]; simp [bind, Except.bind, h1, nl]⟩
def S0 : FSt Nat := { secs := [{ items := [.text [97]] }] }
theorem help_wrong :
    ¬ HelpRow (fun E F s => do .ok (breaks 0 (← sectionHelp E F s.secs s.most (s.secs.length + 1) s.ind 0))) ∧ ¬ HelpRow (fun E F s => (formatHelp E F s).map (· ++ [10])) ∧ ¬ HelpRow (fun E F s => do .ok (stripBy (fun c => decide (c = 10)) (← sectionHelp E F s.secs s.most (s.secs.length + 1) s.ind 0) ++ [10])) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd ((h E0 F0 S0).2.2 _ rfl (by decide +kernel)) (by decide +kernel)
  · exact absurd ((h E0 F0 {}).2.1 (by decide +kernel)) (by decide +kernel)
  · exact absurd ((h E0 F0 { secs := [{ items := [.text [97], .sec 1] }, { parent := some 0, items := [.text [98]] }] }).2.2 _ rfl (by decide +kernel)) (by decide +kernel)
end
end PyLean.CoreLibs.ArgMod.Help
