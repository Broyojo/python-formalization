import PyLean.CoreLibs.InspectMod.ObjWrong

/-! Lib/inspect.py, CPython 3.15.2: `cleandoc`, `indentsize`, `getmodulename`: functions of a str. -/

namespace PyLean.CoreLibs.InspectMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

/-! ### `cleandoc`, :821-846 -/

/-- `str.expandtabs()`: a tab moves to the next multiple of 8, and a line break of either kind begins at 0. -/
def expand : Nat → PStr → PStr
  | _, [] => []
  | n, c :: s => if c = 9 then List.replicate (8 - n % 8) 32 ++ expand (n + (8 - n % 8)) s else if c = 10 ∨ c = 13 then c :: expand 0 s else c :: expand (n + 1) s
/-- `str.split('\n')`. -/
def lines : PStr → List PStr
  | [] => [[]]
  | c :: s => match lines s with
    | [] => [[c]]
    | l :: r => if c = 10 then [] :: l :: r else (c :: l) :: r
/-- `line.lstrip(' ')`, and how many spaces that takes away. -/
def lstrip (l : PStr) : PStr := l.dropWhile (· = 32)
def indent (l : PStr) : Nat := l.length - (lstrip l).length
/-- The loop for the margin, where `none` is `sys.maxsize`. -/
def marginLoop : List PStr → Option Nat → Option Nat
  | [], m => m
  | l :: r, m => marginLoop r (if (lstrip l).length ≠ 0 then (match m with | none => some (indent l) | some m => some (min m (indent l))) else m)
/-- `while lines and not lines[-1]: lines.pop()`, and the same at the front. -/
def popEnd : List PStr → List PStr
  | [] => []
  | l :: r => match popEnd r with
    | [] => if l = [] then [] else [l]
    | x :: r => l :: x :: r
def popFront : List PStr → List PStr
  | [] => []
  | l :: r => if l = [] then popFront r else l :: r
def cleanLines : List PStr → List PStr
  | [] => []
  | f :: r => popFront (popEnd (lstrip f :: match marginLoop r none with | some m => r.map (·.drop m) | none => r))
def cleandoc (s : PStr) : PStr := join [10] (cleanLines (lines (expand 0 s)))

/-- A line with something else than spaces. -/
def solid (l : PStr) : Prop := ∃ c ∈ l, c ≠ 32
instance (l : PStr) : Decidable (solid l) := inferInstanceAs (Decidable (∃ c ∈ l, c ≠ 32))
/-- `m` spaces are in front of every solid line, and in front of one there are no more. -/
def Margin (r : List PStr) (m : Nat) : Prop := (∀ l ∈ r, solid l → ∃ t, l = List.replicate m 32 ++ t) ∧ ∃ t, t.head? ≠ some 32 ∧ solid t ∧ List.replicate m 32 ++ t ∈ r
/-- Without the empty lines at both ends. -/
def Trim (l t : List PStr) : Prop := ∃ a b, l = List.replicate a [] ++ t ++ List.replicate b [] ∧ t.head? ≠ some [] ∧ t.getLast? ≠ some []
/-- The text with its tabs expanded has the first line `f` and the others `r`. The first one loses all the spaces in front, the others the margin, if a solid one is there; then empty lines at both ends go. -/
def CleanIs (s r : PStr) : Prop := ∃ f ls ls' t, lines (expand 0 s) = f :: ls ∧ ((∃ m, Margin ls m ∧ ls' = ls.map (·.drop m)) ∨ (∀ l ∈ ls, ¬ solid l) ∧ ls' = ls) ∧ Trim (lstrip f :: ls') t ∧ r = join [10] t

theorem lstrip_split : ∀ l : PStr, l = List.replicate (indent l) 32 ++ lstrip l
  | [] => rfl
  | c :: l => by
    have ih := lstrip_split l
    by_cases h : c = 32
    · subst h
      have e : lstrip (32 :: l) = lstrip l := by simp [lstrip]
      have hl : (lstrip l).length ≤ l.length := by unfold lstrip; exact (List.dropWhile_sublist _).length_le
      have e2 : indent (32 :: l) = indent l + 1 := by unfold indent; rw [e]; simp; omega
      rw [e, e2, List.replicate_succ, List.cons_append, ← ih]
    · have e : lstrip (c :: l) = c :: l := by simp [lstrip, h]
      have e2 : indent (c :: l) = 0 := by unfold indent; rw [e]; omega
      rw [e, e2]; rfl
theorem lstrip_head (l : PStr) : (lstrip l).head? ≠ some 32 := by
  induction l with
  | nil => simp [lstrip]
  | cons c l ih =>
    by_cases h : c = 32
    · have e : lstrip (c :: l) = lstrip l := by simp [lstrip, h]
      rw [e]; exact ih
    · have e : lstrip (c :: l) = c :: l := by simp [lstrip, h]
      rw [e]; simpa using h
theorem solid_iff (l : PStr) : solid l ↔ lstrip l ≠ [] := by
  unfold solid
  constructor
  · rintro ⟨c, hc, h⟩ e
    rw [lstrip_split l, e, List.append_nil] at hc
    exact h (List.eq_of_mem_replicate hc)
  · intro h
    cases hl : lstrip l with
    | nil => exact absurd hl h
    | cons c r =>
      have := lstrip_head l
      rw [hl] at this
      refine ⟨c, ?_, by simpa using this⟩
      rw [lstrip_split l, hl]; simp
/-- The spaces in front, when the rest is known. -/
theorem indent_of (n : Nat) (t : PStr) (h : t.head? ≠ some 32) : indent (List.replicate n 32 ++ t) = n ∧ lstrip (List.replicate n 32 ++ t) = t := by
  have e : lstrip (List.replicate n 32 ++ t) = t := by
    induction n with
    | zero => cases t with
      | nil => rfl
      | cons c t => have : c ≠ 32 := by simpa using h
                    simp [lstrip, this]
    | succ n ih => rw [List.replicate_succ, List.cons_append]; have : lstrip (32 :: (List.replicate n 32 ++ t)) = lstrip (List.replicate n 32 ++ t) := by simp [lstrip]
                   rw [this, ih]
  exact ⟨by unfold indent; rw [e]; simp, e⟩
theorem marginLoop_min : ∀ (r : List PStr) (m : Option Nat), (∀ x, marginLoop r m = some x → (∀ y, m = some y → x ≤ y) ∧ (∀ l ∈ r, solid l → x ≤ indent l) ∧ (m = some x ∨ ∃ l ∈ r, solid l ∧ indent l = x)) ∧
    (marginLoop r m = none → m = none ∧ ∀ l ∈ r, ¬ solid l)
  | [], m => by unfold marginLoop; exact ⟨fun x h => ⟨fun y h' => by rw [h] at h'; cases h'; exact Nat.le_refl _, by simp, .inl h⟩, fun h => ⟨h, by simp⟩⟩
  | l :: r, m => by
    unfold marginLoop
    by_cases hs : solid l
    · have hs' := (solid_iff l).1 hs
      rw [if_pos (by simpa using hs')]
      have ih := marginLoop_min r (match m with | none => some (indent l) | some m => some (min m (indent l)))
      refine ⟨fun x h => ?_, fun h => ?_⟩
      · obtain ⟨a, b, c⟩ := ih.1 x h
        cases m with
        | none =>
          have := a _ rfl
          refine ⟨by simp, fun k hk hsk => ?_, ?_⟩
          · rcases List.mem_cons.1 hk with rfl | hk
            · exact this
            · exact b k hk hsk
          · rcases c with c | ⟨k, hk, c⟩
            · exact .inr ⟨l, by simp, hs, by simpa using c⟩
            · exact .inr ⟨k, List.mem_cons_of_mem _ hk, c⟩
        | some y =>
          have := a _ rfl
          refine ⟨fun z hz => by cases hz; omega, fun k hk hsk => ?_, ?_⟩
          · rcases List.mem_cons.1 hk with rfl | hk
            · omega
            · exact b k hk hsk
          · rcases c with c | ⟨k, hk, c⟩
            · have c : min y (indent l) = x := by simpa using c
              by_cases hy : y ≤ indent l
              · exact .inl (by rw [← c]; congr 1; omega)
              · exact .inr ⟨l, by simp, hs, by omega⟩
            · exact .inr ⟨k, List.mem_cons_of_mem _ hk, c⟩
      · have := (ih.2 h).1
        cases m <;> simp at this
    · have hs' : lstrip l = [] := Classical.byContradiction fun h => hs ((solid_iff l).2 h)
      rw [if_neg (by simp [hs'])]
      have ih := marginLoop_min r m
      refine ⟨fun x h => ?_, fun h => ⟨(ih.2 h).1, fun k hk => ?_⟩⟩
      · obtain ⟨a, b, c⟩ := ih.1 x h
        refine ⟨a, fun k hk hsk => ?_, c.imp id fun ⟨k, hk, c⟩ => ⟨k, List.mem_cons_of_mem _ hk, c⟩⟩
        rcases List.mem_cons.1 hk with rfl | hk
        · exact absurd hsk hs
        · exact b k hk hsk
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact hs
        · exact (ih.2 h).2 k hk
theorem margin_iff (r : List PStr) (m : Nat) : Margin r m ↔ marginLoop r none = some m := by
  have key := marginLoop_min r none
  constructor
  · rintro ⟨h1, t, ht, hs, hm⟩
    have hs2 : solid (List.replicate m 32 ++ t) := by obtain ⟨c, hc, h⟩ := hs; exact ⟨c, List.mem_append_right _ hc, h⟩
    cases h : marginLoop r none with
    | none => exact absurd hs2 ((key.2 h).2 _ hm)
    | some x =>
      obtain ⟨_, b, c⟩ := key.1 x h
      have b1 := b _ hm hs2
      rw [(indent_of m t ht).1] at b1
      rcases c with c | ⟨l, hl, hs, c⟩
      · simp at c
      · obtain ⟨u, e⟩ := h1 l hl hs
        have : m ≤ indent l := by
          have e1 : l = List.replicate (m + indent u) 32 ++ lstrip u := by rw [← List.replicate_append_replicate, List.append_assoc, ← lstrip_split]; exact e
          rw [e1, (indent_of _ _ (lstrip_head u)).1]; omega
        congr 1; omega
  · intro h
    obtain ⟨_, b, c⟩ := key.1 m h
    refine ⟨fun l hl hs => ⟨List.replicate (indent l - m) 32 ++ lstrip l, ?_⟩, ?_⟩
    · have := b l hl hs
      rw [← List.append_assoc, List.replicate_append_replicate, Nat.add_sub_cancel' this, ← lstrip_split]
    · rcases c with c | ⟨l, hl, hs, c⟩
      · simp at c
      · refine ⟨lstrip l, lstrip_head l, ?_, by rw [← c, ← lstrip_split]; exact hl⟩
        have := (solid_iff l).1 hs
        have h1 := lstrip_head l
        cases hx : lstrip l with
        | nil => exact absurd hx this
        | cons a b => rw [hx] at h1; exact ⟨a, by simp, by simpa using h1⟩
theorem popEnd_is : ∀ l : List PStr, (∃ b, l = popEnd l ++ List.replicate b []) ∧ (popEnd l).getLast? ≠ some []
  | [] => ⟨⟨0, rfl⟩, by simp [popEnd]⟩
  | x :: r => by
    obtain ⟨⟨b, e⟩, h⟩ := popEnd_is r
    unfold popEnd
    cases hp : popEnd r with
    | nil =>
      rw [hp] at e
      by_cases hx : x = []
      · simp only [hx, if_true]
        exact ⟨⟨b + 1, by rw [List.replicate_succ, List.nil_append]; congr 1 <;> simpa using e⟩, by simp⟩
      · simp only [hx, if_false]; exact ⟨⟨b, by rw [List.singleton_append]; congr 1 <;> simpa using e⟩, by simpa using hx⟩
    | cons y z =>
      rw [hp] at e h
      exact ⟨⟨b, by dsimp only; rw [List.cons_append]; congr 1⟩, by dsimp only; rw [List.getLast?_cons_cons]; exact h⟩
theorem popFront_is : ∀ l : List PStr, (∃ a, l = List.replicate a [] ++ popFront l) ∧ (popFront l).head? ≠ some [] ∧ (popFront l = [] ∨ (popFront l).getLast? = l.getLast?)
  | [] => ⟨⟨0, rfl⟩, by simp [popFront], .inl rfl⟩
  | x :: r => by
    obtain ⟨⟨a, e⟩, h, h'⟩ := popFront_is r
    unfold popFront
    by_cases hx : x = []
    · rw [if_pos hx]
      refine ⟨⟨a + 1, by rw [hx, List.replicate_succ, List.cons_append]; congr 1⟩, h, ?_⟩
      rcases h' with h' | h'
      · exact .inl h'
      · cases r with
        | nil => exact .inl rfl
        | cons y z => rw [List.getLast?_cons_cons]; exact .inr h'
    · rw [if_neg hx]; exact ⟨⟨0, rfl⟩, by simpa using hx, .inr rfl⟩
theorem trim_is (l : List PStr) : Trim l (popFront (popEnd l)) := by
  obtain ⟨⟨b, e⟩, h⟩ := popEnd_is l
  obtain ⟨⟨a, e'⟩, h1, h2⟩ := popFront_is (popEnd l)
  refine ⟨a, b, by rw [← e', ← e], h1, ?_⟩
  rcases h2 with h2 | h2
  · rw [h2]; simp
  · rw [h2]; exact h
theorem popEnd_app (b : Nat) : ∀ t : List PStr, t.getLast? ≠ some [] → popEnd (t ++ List.replicate b []) = t
  | [], _ => by
    rw [List.nil_append]
    induction b with
    | zero => rfl
    | succ b ih => rw [List.replicate_succ]; unfold popEnd; rw [ih]; rfl
  | [x], h => by have ih := popEnd_app b [] (by simp); rw [List.singleton_append]; unfold popEnd; rw [List.nil_append] at ih; rw [ih]; simp at h; simp [h]
  | x :: y :: t, h => by rw [List.getLast?_cons_cons] at h; have ih := popEnd_app b (y :: t) h; rw [List.cons_append]; unfold popEnd; rw [ih]
theorem popFront_app (a : Nat) (t : List PStr) (h : t.head? ≠ some []) : popFront (List.replicate a [] ++ t) = t := by
  induction a with
  | zero => cases t with
    | nil => rfl
    | cons x t => rw [List.replicate_zero, List.nil_append]; unfold popFront; rw [if_neg (by simpa using h)]
  | succ a ih => rw [List.replicate_succ, List.cons_append]; unfold popFront; rw [if_pos rfl]; exact ih
theorem trim_only {l t : List PStr} (h : Trim l t) : t = popFront (popEnd l) := by
  obtain ⟨a, b, e, h1, h2⟩ := h
  by_cases ht : t = []
  · subst ht
    have : popEnd l = [] := by rw [e, List.append_nil, List.replicate_append_replicate]; exact popEnd_app (a + b) [] (by simp)
    rw [this]; rfl
  · rw [e, popEnd_app b _ (by rw [List.getLast?_append]; cases hx : t.getLast? with
      | none => simp at hx; exact absurd hx ht
      | some x => rw [hx] at h2; simpa using h2), popFront_app a t h1]
theorem lines_ne (s : PStr) : ∃ f r, lines s = f :: r := by
  cases s with
  | nil => exact ⟨_, _, rfl⟩
  | cons c s => unfold lines; cases lines s with
    | nil => exact ⟨_, _, rfl⟩
    | cons l r => dsimp only; split <;> exact ⟨_, _, rfl⟩
theorem cleandocE : OnlyP CleanIs cleandoc := fun s r => by
  unfold CleanIs cleandoc
  obtain ⟨f, ls, e⟩ := lines_ne (expand 0 s)
  constructor
  · rintro ⟨f', ls1, ls', t, e1, h, ht, rfl⟩
    rw [e1]
    unfold cleanLines
    dsimp only
    rw [trim_only ht]
    rcases h with ⟨m, hm, rfl⟩ | ⟨hm, rfl⟩
    · rw [(margin_iff _ _).1 hm]
    · cases hx : marginLoop ls' none with
      | none => rfl
      | some m => obtain ⟨_, t, _, hs, hm'⟩ := (margin_iff _ _).2 hx
                  obtain ⟨c, hc, h⟩ := hs
                  exact absurd ⟨c, List.mem_append_right _ hc, h⟩ (hm _ hm')
  · intro hr
    rw [e] at hr
    refine ⟨f, ls, _, _, e, ?_, trim_is _, hr⟩
    cases hx : marginLoop ls none with
    | some m => exact .inl ⟨m, (margin_iff _ _).2 hx, rfl⟩
    | none => exact .inr ⟨((marginLoop_min ls none).2 hx).2, rfl⟩

/-! ### Twice is as good as once, if the first line is solid -/

theorem expand_id : ∀ (s : PStr) (n : Nat), 9 ∉ s → expand n s = s
  | [], _, _ => rfl
  | c :: s, n, h => by
    simp only [List.mem_cons, not_or] at h
    unfold expand
    rw [if_neg (fun e => h.1 e.symm)]
    split <;> rw [expand_id s _ h.2]
theorem expand_no : ∀ (s : PStr) (n : Nat), 9 ∉ expand n s
  | [], _ => by simp [expand]
  | c :: s, n => by
    unfold expand
    split
    · rw [List.mem_append]; rintro (h | h)
      · simp at h
      · exact expand_no s _ h
    · split
      · rw [List.mem_cons]; rintro (h | h)
        · omega
        · exact expand_no s _ h
      · rename_i h1 _; rw [List.mem_cons]; rintro (h | h)
        · exact h1 h.symm
        · exact expand_no s _ h
theorem lines_mem : ∀ (s : PStr), (∀ l ∈ lines s, 10 ∉ l ∧ ∀ c ∈ l, c ∈ s)
  | [] => by simp [lines]
  | c :: s => by
    have ih := lines_mem s
    obtain ⟨f, r, e⟩ := lines_ne s
    unfold lines
    rw [e] at ih ⊢
    dsimp only
    have h1 := ih f (by simp)
    split
    · intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · simp
      · exact ⟨(ih l hl).1, fun x hx => List.mem_cons_of_mem _ ((ih l hl).2 x hx)⟩
    · intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · refine ⟨by simp only [List.mem_cons, not_or]; exact ⟨fun e => by simp_all, h1.1⟩, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · simp
        · exact List.mem_cons_of_mem _ (h1.2 x hx)
      · have := ih l (List.mem_cons_of_mem _ hl)
        exact ⟨this.1, fun x hx => List.mem_cons_of_mem _ (this.2 x hx)⟩
theorem lines_one : ∀ l : PStr, 10 ∉ l → lines l = [l]
  | [], _ => rfl
  | c :: l, h => by simp only [List.mem_cons, not_or] at h; unfold lines; rw [lines_one l h.2]
                    have hc : c ≠ 10 := fun e => h.1 e.symm
                    simp [hc]
theorem lines_app : ∀ (l s : PStr), 10 ∉ l → lines (l ++ 10 :: s) = l :: lines s
  | [], s, _ => by obtain ⟨f, r, e⟩ := lines_ne s; rw [List.nil_append]; conv => lhs; unfold lines
                   rw [e]; simp
  | c :: l, s, h => by simp only [List.mem_cons, not_or] at h; rw [List.cons_append]; conv => lhs; unfold lines
                       rw [lines_app l s h.2]
                       have hc : c ≠ 10 := fun e => h.1 e.symm
                       simp [hc]
theorem lines_join : ∀ (t : List PStr), t ≠ [] → (∀ l ∈ t, 10 ∉ l) → lines (join [10] t) = t
  | [], h, _ => absurd rfl h
  | [x], _, h => by simp only [join]; exact lines_one x (h x (by simp))
  | x :: y :: t, _, h => by
    have : join [10] (x :: y :: t) = x ++ 10 :: join [10] (y :: t) := by simp [join]
    rw [this, lines_app x _ (h x (by simp)), lines_join (y :: t) (by simp) fun l hl => h l (List.mem_cons_of_mem _ hl)]
theorem join_mem (c : Nat) (hc : c ≠ 10) : ∀ (t : List PStr), c ∈ join [10] t → ∃ l ∈ t, c ∈ l
  | [], h => by simp [join] at h
  | [x], h => ⟨x, by simp, by simpa [join] using h⟩
  | x :: y :: t, h => by
    have e : join [10] (x :: y :: t) = x ++ 10 :: join [10] (y :: t) := by simp [join]
    rw [e, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact ⟨x, by simp, h⟩
    · exact absurd h hc
    · obtain ⟨l, hl, h⟩ := join_mem c hc (y :: t) h; exact ⟨l, List.mem_cons_of_mem _ hl, h⟩
theorem lstrip_idem (l : PStr) : lstrip (lstrip l) = lstrip l := by have := (indent_of 0 (lstrip l) (lstrip_head l)).2; simpa using this
theorem popEnd_cons {x : PStr} (r : List PStr) (h : x ≠ []) : popEnd (x :: r) = x :: popEnd r := by
  conv => lhs; unfold popEnd
  cases popEnd r <;> simp [h]
theorem popEnd_idem (l : List PStr) : popEnd (popEnd l) = popEnd l := by have := popEnd_app 0 (popEnd l) (popEnd_is l).2; simpa using this
theorem popEnd_sub {l : List PStr} {x : PStr} (h : x ∈ popEnd l) : x ∈ l := by obtain ⟨⟨b, e⟩, _⟩ := popEnd_is l; rw [e]; exact List.mem_append_left _ h
theorem popEnd_keep {l : List PStr} {x : PStr} (h : x ∈ l) (hx : x ≠ []) : x ∈ popEnd l := by
  obtain ⟨⟨b, e⟩, _⟩ := popEnd_is l; rw [e] at h
  exact (List.mem_append.1 h).resolve_right fun h => hx (List.eq_of_mem_replicate h)
theorem solid_ne {l : PStr} (h : solid l) : l ≠ [] := by rintro rfl; obtain ⟨c, hc, _⟩ := h; simp at hc
/-- For a text whose first line, with tabs expanded, is not blank. -/
theorem cleandoc_twice (s : PStr) (h : solid ((lines (expand 0 s)).headD [])) : cleandoc (cleandoc s) = cleandoc s := by
  obtain ⟨f, ls, e⟩ := lines_ne (expand 0 s)
  rw [e] at h
  have hf := (solid_iff f).1 h
  have hm := lines_mem (expand 0 s)
  rw [e] at hm
  generalize hb : (match marginLoop ls none with | some m => ls.map (fun l : PStr => l.drop m) | none => ls) = body
  have e1 : cleanLines (f :: ls) = lstrip f :: popEnd body := by
    unfold cleanLines; dsimp only; rw [hb, popEnd_cons _ hf]; unfold popFront; rw [if_neg hf]
  have hbody : ∀ l ∈ body, 10 ∉ l ∧ ∀ c ∈ l, c ∈ expand 0 s := by
    rw [← hb]
    cases marginLoop ls none with
    | none => exact fun l hl => hm l (List.mem_cons_of_mem _ hl)
    | some m =>
      intro l hl
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
      have := hm k (List.mem_cons_of_mem _ hk)
      exact ⟨fun h => this.1 (List.mem_of_mem_drop h), fun c hc => this.2 c (List.mem_of_mem_drop hc)⟩
  have hfirst : 10 ∉ lstrip f ∧ ∀ c ∈ lstrip f, c ∈ expand 0 s := by
    have := hm f (by simp)
    exact ⟨fun h => this.1 ((List.dropWhile_sublist _).subset h), fun c hc => this.2 c ((List.dropWhile_sublist _).subset hc)⟩
  have hall : ∀ l ∈ lstrip f :: popEnd body, 10 ∉ l ∧ ∀ c ∈ l, c ∈ expand 0 s := fun l hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hfirst
    · exact hbody l (popEnd_sub hl)
  have ec : cleandoc s = join [10] (lstrip f :: popEnd body) := by unfold cleandoc; rw [e, e1]
  rw [ec]
  unfold cleandoc
  rw [expand_id _ _ (fun h => by obtain ⟨l, hl, h⟩ := join_mem 9 (by decide) _ h; exact expand_no s 0 ((hall l hl).2 9 h)), lines_join _ (by simp) fun l hl => (hall l hl).1]
  congr 1
  unfold cleanLines
  dsimp only
  rw [lstrip_idem]
  have key : (match marginLoop (popEnd body) none with | some m => (popEnd body).map (fun l : PStr => l.drop m) | none => popEnd body) = popEnd body := by
    cases hx : marginLoop (popEnd body) none with
    | none => rfl
    | some x =>
      have : x = 0 := by
        obtain ⟨_, b, _⟩ := (marginLoop_min (popEnd body) none).1 x hx
        obtain ⟨_, t, ht, hs, hmem⟩ := (margin_iff _ _).2 hx
        have hmem := popEnd_sub hmem
        have hs2 : solid (List.replicate x 32 ++ t) := by obtain ⟨c, hc, h⟩ := hs; exact ⟨c, List.mem_append_right _ hc, h⟩
        cases hl : marginLoop ls none with
        | none =>
          rw [hl] at hb; dsimp only at hb; subst hb
          exact absurd hs2 (((marginLoop_min ls none).2 hl).2 _ hmem)
        | some m =>
          rw [hl] at hb; dsimp only at hb
          obtain ⟨_, u, hu, hsu, hum⟩ := (margin_iff _ _).2 hl
          have : u ∈ body := by rw [← hb]; exact List.mem_map.2 ⟨_, hum, by simp⟩
          have := b u (popEnd_keep this (solid_ne hsu)) hsu
          have i0 := (indent_of 0 u hu).1
          rw [List.replicate_zero, List.nil_append] at i0
          omega
      subst this
      dsimp only
      conv => rhs; rw [← List.map_id (popEnd body)]
      exact List.map_congr_left fun l _ => rfl
  rw [key, popEnd_cons _ hf, popEnd_idem]
  unfold popFront; rw [if_neg hf]

/-! ### `indentsize`, :702-705, and `getmodulename`, :877-887 -/

/-- `len(expline) - len(expline.lstrip())`, for the white space of a str. -/
def indentsize (space : Nat → Bool) (s : PStr) : Nat := (expand 0 s).length - ((expand 0 s).dropWhile space).length
/-- How many white space characters are in front, after tabs are expanded. -/
def IndentIs (space : Nat → Bool) (s : PStr) (n : Nat) : Prop := ∃ a b, expand 0 s = a ++ b ∧ a.length = n ∧ (∀ c ∈ a, space c = true) ∧ ∀ c, b.head? = some c → space c = false
theorem take_true {A : Type} {p : A → Bool} {c : A} : ∀ {l : List A}, c ∈ l.takeWhile p → p c = true
  | [], h => by simp at h
  | a :: l, h => by
    rw [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.1 h with rfl | h
      · assumption
      · exact take_true h
    · simp at h
theorem split_drop (p : Nat → Bool) (a b : PStr) (h1 : ∀ c ∈ a, p c = true) (h2 : ∀ c, b.head? = some c → p c = false) : (a ++ b).dropWhile p = b := by
  induction a with
  | nil => cases b with
    | nil => rfl
    | cons c b => rw [List.nil_append, List.dropWhile_cons, h2 c rfl]; rfl
  | cons c a ih => rw [List.cons_append, List.dropWhile_cons, h1 c (by simp)]; exact ih fun c h => h1 c (List.mem_cons_of_mem _ h)
theorem indentsizeE (space : Nat → Bool) : OnlyP (IndentIs space) (indentsize space) := fun s n => by
  unfold IndentIs indentsize
  constructor
  · rintro ⟨a, b, e, rfl, h1, h2⟩
    rw [e, split_drop space a b h1 h2]; simp
  · rintro rfl
    refine ⟨(expand 0 s).takeWhile space, (expand 0 s).dropWhile space, (List.takeWhile_append_dropWhile ..).symm, ?_, fun c hc => (take_true hc), fun c hc => ?_⟩
    · have := congrArg List.length (List.takeWhile_append_dropWhile (p := space) (l := expand 0 s)); rw [List.length_append] at this; omega
    · have := List.head?_dropWhile_not space (expand 0 s)
      rw [hc] at this; simpa using this

/-- `os.path.basename(path)` of posixpath, then the suffixes with the longest first, those of one length in the order of the strs. `sufs` is that list, sorted. -/
def basename (p : PStr) : PStr := (p.reverse.takeWhile (· ≠ 47)).reverse
def modLoop (f : PStr) : List PStr → Option PStr
  | [] => none
  | s :: l => if s.isSuffixOf f then some (if s.length = 0 then [] else f.take (f.length - s.length)) else modLoop f l
/-- `sorted((-len(s), s) for s in sufs)`. -/
def lexLe : PStr → PStr → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: l, b :: m => decide (a < b) || (decide (a = b) && lexLe l m)
def sufLe (a b : PStr) : Bool := decide (b.length < a.length) || (decide (a.length = b.length) && lexLe a b)
def insertSuf (x : PStr) : List PStr → List PStr
  | [] => [x]
  | y :: l => if sufLe x y then x :: y :: l else y :: insertSuf x l
def sortSufs (l : List PStr) : List PStr := l.foldr insertSuf []
def getmodulename (sufs : List PStr) (path : PStr) : Option PStr := modLoop (basename path) (sortSufs sufs)
/-- The last part of the path without the longest suffix that it ends with; None if there is none. No suffix is empty. -/
def ModNameIs (sufs : List PStr) (path : PStr) (r : Option PStr) : Prop := ∃ dir f, path = dir ++ f ∧ 47 ∉ f ∧ (dir = [] ∨ dir.getLast? = some 47) ∧
  ((∃ m s, r = some m ∧ s ∈ sufs ∧ f = m ++ s ∧ ∀ s' ∈ sufs, s' <:+ f → s'.length ≤ s.length) ∨ (r = none ∧ ∀ s ∈ sufs, ¬ s <:+ f))
theorem mem_insert (x y : PStr) : ∀ l, y ∈ insertSuf x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insertSuf]
  | z :: l => by unfold insertSuf; split
                 · simp
                 · rw [List.mem_cons, mem_insert x y l, List.mem_cons]; constructor
                   · rintro (h | h | h) <;> simp [h]
                   · rintro (h | h | h) <;> simp [h]
theorem mem_sort (y : PStr) : ∀ l, y ∈ sortSufs l ↔ y ∈ l
  | [] => by simp [sortSufs]
  | x :: l => by show y ∈ insertSuf x (sortSufs l) ↔ _; rw [mem_insert, mem_sort y l, List.mem_cons]
theorem insert_sorted (x : PStr) : ∀ l : List PStr, l.Pairwise (fun a b => b.length ≤ a.length) → (insertSuf x l).Pairwise fun a b => b.length ≤ a.length
  | [], _ => by simp [insertSuf]
  | y :: l, h => by
    have h' := List.pairwise_cons.1 h
    unfold insertSuf
    split
    · rename_i hs
      have : y.length ≤ x.length := by
        unfold sufLe at hs; simp at hs; omega
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, h⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact this
      · exact Nat.le_trans (h'.1 z hz) this
    · rename_i hs
      have : x.length ≤ y.length := by
        unfold sufLe at hs; simp at hs; omega
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, insert_sorted x l h'.2⟩
      rcases (mem_insert x z l).1 hz with rfl | hz
      · exact this
      · exact h'.1 z hz
theorem sort_sorted : ∀ l : List PStr, (sortSufs l).Pairwise fun a b => b.length ≤ a.length
  | [] => by simp [sortSufs]
  | x :: l => insert_sorted x _ (sort_sorted l)
theorem modLoop_is (f : PStr) : ∀ l : List PStr, l.Pairwise (fun a b => b.length ≤ a.length) → (∀ s ∈ l, s ≠ []) →
    (∃ m s, modLoop f l = some m ∧ s ∈ l ∧ f = m ++ s ∧ ∀ s' ∈ l, s' <:+ f → s'.length ≤ s.length) ∨ (modLoop f l = none ∧ ∀ s ∈ l, ¬ s <:+ f)
  | [], _, _ => .inr ⟨rfl, by simp⟩
  | s :: l, h, hne => by
    have h' := List.pairwise_cons.1 h
    unfold modLoop
    by_cases hs : s.isSuffixOf f = true
    · obtain ⟨m, e⟩ := List.isSuffixOf_iff_suffix.1 hs
      left
      refine ⟨m, s, ?_, by simp, e.symm, fun s' hs' _ => ?_⟩
      · rw [if_pos hs, if_neg (by simpa using hne s (by simp))]; congr 1; rw [← e]; simp
      · rcases List.mem_cons.1 hs' with rfl | hs'
        · exact Nat.le_refl _
        · exact h'.1 s' hs'
    · have hn : ¬ s <:+ f := fun h => hs (List.isSuffixOf_iff_suffix.2 h)
      rw [if_neg hs]
      rcases modLoop_is f l h'.2 fun x hx => hne x (List.mem_cons_of_mem _ hx) with ⟨m, t, a, b, c, d⟩ | ⟨a, b⟩
      · refine .inl ⟨m, t, a, List.mem_cons_of_mem _ b, c, fun s' hs' hf => ?_⟩
        rcases List.mem_cons.1 hs' with rfl | hs'
        · exact absurd hf hn
        · exact d s' hs' hf
      · refine .inr ⟨a, fun s' hs' => ?_⟩
        rcases List.mem_cons.1 hs' with rfl | hs'
        · exact hn
        · exact b s' hs'
theorem base_split (p : PStr) : ∃ dir, p = dir ++ basename p ∧ 47 ∉ basename p ∧ (dir = [] ∨ dir.getLast? = some 47) := by
  refine ⟨(p.reverse.dropWhile (· ≠ 47)).reverse, ?_, ?_, ?_⟩
  · unfold basename; rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
  · unfold basename; rw [List.mem_reverse]; intro h; have := take_true h; simp at this
  · cases h : p.reverse.dropWhile (· ≠ 47) with
    | nil => exact .inl rfl
    | cons c r =>
      right
      have := List.head?_dropWhile_not (fun x : Nat => decide (x ≠ 47)) p.reverse
      rw [h] at this; simp at this
      rw [List.getLast?_reverse]; simp [this]
theorem base_only {p dir f : PStr} (e : p = dir ++ f) (h1 : 47 ∉ f) (h2 : dir = [] ∨ dir.getLast? = some 47) : f = basename p := by
  have g : ∀ l r : PStr, 47 ∉ l → (r = [] ∨ r.head? = some 47) → (l ++ r).takeWhile (fun x => decide (x ≠ 47)) = l := by
    intro l; induction l with
    | nil => intro r _ h; rcases h with rfl | h
             · rfl
             · cases r with
               | nil => simp at h
               | cons c r => simp at h; subst h; simp
    | cons c l ih => intro r h h'; simp only [List.mem_cons, not_or] at h; rw [List.cons_append, List.takeWhile_cons, ih r h.2 h']
                     have hc : c ≠ 47 := fun e => h.1 e.symm
                     simp [hc]
  unfold basename
  rw [e, List.reverse_append, g f.reverse dir.reverse (by simpa using h1) (h2.imp (fun h => by rw [h]; rfl) fun h => by rw [List.head?_reverse]; exact h), List.reverse_reverse]
def IsModName (f : List PStr → PStr → Option PStr) : Prop := ∀ sufs, (∀ s ∈ sufs, s ≠ []) → ∀ path r, ModNameIs sufs path r ↔ r = f sufs path
theorem getmodulename_is : IsModName getmodulename := fun sufs hne path r => by
  unfold ModNameIs getmodulename
  have key := modLoop_is (basename path) (sortSufs sufs) (sort_sorted sufs) fun s hs => hne s ((mem_sort s sufs).1 hs)
  simp only [mem_sort] at key
  constructor
  · rintro ⟨dir, f, e, h1, h2, h⟩
    rw [base_only e h1 h2] at h
    rcases h with ⟨m, s, rfl, a, b, c⟩ | ⟨rfl, a⟩ <;> rcases key with ⟨m', s', x, y, z, w⟩ | ⟨x, y⟩
    · rw [x]; congr 1
      have l1 := c s' y ⟨m', z.symm⟩
      have l2 := w s a ⟨m, b.symm⟩
      have : m ++ s = m' ++ s' := by rw [← b, ← z]
      exact List.append_inj_left' this (by omega)
    · exact absurd ⟨m, b.symm⟩ (y s a)
    · exact absurd ⟨m', z.symm⟩ (a s' y)
    · exact x.symm
  · rintro rfl
    obtain ⟨dir, e, h1, h2⟩ := base_split path
    exact ⟨dir, basename path, e, h1, h2, key⟩
end PyLean.CoreLibs.InspectMod
