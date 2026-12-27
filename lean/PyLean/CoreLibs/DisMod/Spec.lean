import PyLean.CoreLibs.DisMod.Code

/-! Lib/dis.py, CPython 3.15.2: what the functions of Fmt.lean and Code.lean have to do. -/

namespace PyLean.CoreLibs.DisMod

open PyLean PyLean.CoreLibs.Cli PyLean.CoreLibs.InspectMod

variable {U : Type}
/-- `m` is done first; what it raises is the outcome, else `k` says it. -/
def After {α β : Type} (m : R α) (r : R β) (k : α → Prop) : Prop := (∀ e, m = .error e → r = .error e) ∧ ∀ a, m = .ok a → k a
theorem after_iff {α β : Type} (m : R α) (r : R β) (f : α → R β) : After m r (fun a => r = f a) ↔ r = (do let a ← m; f a) := by
  unfold After; cases m with
  | error e => obtain ⟨a, b⟩ := e; simp [Bind.bind, Except.bind]
  | ok a => simp [Bind.bind, Except.bind]
/-- The same where a text is printed. -/
def AfterT {α : Type} (m : R α) (r : Text) (k : α → Prop) : Prop := (∀ e, m = .error e → r = ([], some e)) ∧ ∀ a, m = .ok a → k a
theorem afterT_iff {α : Type} (m : R α) (r : Text) (f : α → Text) : AfterT m r (fun a => r = f a) ↔ r = andThen m f := by
  unfold AfterT andThen; cases m with
  | error e => obtain ⟨a, b⟩ := e; simp
  | ok a => simp
/-- The texts one after the other, up to the first with an exception. -/
def SeqIs (ts : List Text) (r : Text) : Prop := ((∀ t ∈ ts, t.2 = none) ∧ r = ((ts.map (·.1)).flatten, none)) ∨ ∃ p t q e, ts = p ++ t :: q ∧ (∀ t ∈ p, t.2 = none) ∧ t.2 = some e ∧ r = ((p.map (·.1)).flatten ++ t.1, some e)
def seqAll : List Text → Text
  | [] => ([], none)
  | t :: l => Text.seq t (seqAll l)
theorem seqE : OnlyP SeqIs seqAll := by
  intro ts
  induction ts with
  | nil => intro r; simp [SeqIs, seqAll]
  | cons t ts ih =>
    intro r
    unfold seqAll Text.seq
    cases h : t.2 with
    | some e =>
      dsimp only
      constructor
      · rintro (⟨h1, _⟩ | ⟨p, t', q, e', h1, h2, h3, h4⟩)
        · have := h1 t (by simp); rw [h] at this; cases this
        · cases p with
          | nil => simp only [List.nil_append, List.cons.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1; rw [h] at h3; cases h3; simpa using h4
          | cons a p => simp only [List.cons_append, List.cons.injEq] at h1; have := h2 a (by simp); rw [← h1.1, h] at this; cases this
      · rintro rfl; exact .inr ⟨[], t, ts, e, rfl, by simp, h, by simp⟩
    | none =>
      dsimp only
      constructor
      · rintro (⟨h1, rfl⟩ | ⟨p, t', q, e', h1, h2, h3, h4⟩)
        · have := (ih _).1 (.inl ⟨fun x hx => h1 x (by simp [hx]), rfl⟩); rw [← this]; simp
        · cases p with
          | nil => simp only [List.nil_append, List.cons.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1; rw [h] at h3; cases h3
          | cons a p =>
            simp only [List.cons_append, List.cons.injEq] at h1; obtain ⟨rfl, rfl⟩ := h1
            have := (ih _).1 (.inr ⟨p, t', q, e', rfl, fun x hx => h2 x (by simp [hx]), h3, rfl⟩); rw [← this, h4]; simp
      · rintro rfl
        rcases (ih _).2 rfl with ⟨h1, h2⟩ | ⟨p, t', q, e', h1, h2, h3, h4⟩
        · rw [h2]; exact .inl ⟨fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact h; exact h1 x hx, by simp⟩
        · rw [h4]; exact .inr ⟨t :: p, t', q, e', by rw [h1]; rfl, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact h; exact h2 x hx, h3, by simp⟩

/-! ### Widths, instructions, the exception table -/

/-- Without lines 0. Lines that are None or 0 do not count; if there are others, the greatest gives the width, 3 at least; 4, the width of `  --`, at least if None is there. If the greatest is -1 it is 0. -/
def WidthIs (s : Option (List (Option Int))) (r : Nat) : Prop := (s = none → r = 0) ∧ ∀ l, s = some l → ((∀ n, some n ∈ l → n = 0) → r = 0) ∧
  ∀ M, some M ∈ l → M ≠ 0 → (∀ n, some n ∈ l → n ≠ 0 → n ≤ M) → (M = -1 → r = 0) ∧ (M ≠ -1 → r = max (if none ∈ l then 4 else 3) (dec M).length)
theorem maxD_max : ∀ (l : List Int), l ≠ [] → maxD l ∈ l ∧ ∀ x ∈ l, x ≤ maxD l
  | [], h => absurd rfl h
  | [a], _ => by simp [maxD]
  | a :: b :: l, _ => by
    obtain ⟨h1, h2⟩ := maxD_max (b :: l) (by simp)
    have e : maxD (a :: b :: l) = max a (maxD (b :: l)) := rfl
    rw [e]
    constructor
    · by_cases h : a ≤ maxD (b :: l)
      · rw [Int.max_eq_right h]; exact List.mem_cons_of_mem _ h1
      · rw [Int.max_eq_left (by omega)]; simp
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h2 x hx; omega
theorem widthE : OnlyP WidthIs linenoWidth := by
  intro s r
  cases s with
  | none => simp [WidthIs, linenoWidth]
  | some l =>
    unfold WidthIs linenoWidth
    simp only [reduceCtorEq, false_implies, true_and, Option.some.injEq, forall_eq']
    have hm : ∀ n, n ∈ (l.filterMap fun x => if x = some 0 then none else x) ↔ some n ∈ l ∧ n ≠ 0 := by
      intro n; simp only [List.mem_filterMap]
      constructor
      · rintro ⟨x, h1, h2⟩; split at h2
        · cases h2
        · rename_i h3; subst h2; exact ⟨h1, fun h => h3 (by rw [h])⟩
      · rintro ⟨h1, h2⟩; exact ⟨some n, h1, by simp [h2]⟩
    by_cases hl : (l.filterMap fun x => if x = some 0 then none else x) = []
    · rw [hl]
      have h0 : ∀ n, some n ∈ l → n = 0 := fun n hn => by
        by_cases h : n = 0
        · exact h
        · have := (hm n).2 ⟨hn, h⟩; rw [hl] at this; simp at this
      simp only [maxD, ite_true]
      exact ⟨fun h => h.1 h0, fun e => ⟨fun _ => e, fun M h1 h2 => absurd (h0 M h1) h2⟩⟩
    · obtain ⟨h1, h2⟩ := maxD_max _ hl
      revert h1 h2; generalize maxD _ = M; intro h1 h2
      have h3 := (hm M).1 h1
      have hM : ∀ M', some M' ∈ l → M' ≠ 0 → (∀ n, some n ∈ l → n ≠ 0 → n ≤ M') → M' = M := fun M' a b c => by
        have := h2 M' ((hm M').2 ⟨a, b⟩); have := c M h3.1 h3.2; omega
      have key : (((M = -1 → r = 0) ∧ (M ≠ -1 → r = max (if none ∈ l then 4 else 3) (dec M).length)) ↔ r = if M = -1 then 0 else if max 3 (dec M).length < 4 ∧ none ∈ l then 4 else max 3 (dec M).length) := by
        by_cases h : M = -1
        · simp [h]
        · simp only [h, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, ite_false]
          by_cases hn : none ∈ l
          · simp only [hn, ite_true, and_true]; split <;> constructor <;> omega
          · simp [hn]
      exact Iff.trans ⟨fun h => h.2 M h3.1 h3.2 (fun n a b => h2 n ((hm n).2 ⟨a, b⟩)), fun h => ⟨fun h0 => absurd (h0 M h3.1) h3.2, fun M' a b c => by rw [hM M' a b c]; exact h⟩⟩ key
/-- The width of the numbers of a position, where None has the width 1. -/
def posW (p : Pos) : Nat := (orQ p.line).length + (orQ p.endLine).length + (orQ p.col).length + (orQ p.endCol).length
/-- 0 if there is no number at all; else one more than the widest text, three separators included, and 5 at least. -/
def PosWidthIs (l : List Pos) (r : Nat) : Prop := ((∀ p ∈ l, p = {}) → r = 0) ∧ ((∃ p ∈ l, p ≠ {}) → ∃ w, (∀ p ∈ l, posW p ≤ w) ∧ (∃ p ∈ l, posW p = w) ∧ r = max 5 (w + 4))
theorem pos_any (p : Pos) : p.parts.any Option.isSome = true ↔ p ≠ {} := by
  obtain ⟨a, b, c, d⟩ := p; cases a <;> cases b <;> cases c <;> cases d <;> simp [Pos.parts]
theorem posW_eq (p : Pos) : (p.parts.map numW).sum = posW p := by
  obtain ⟨a, b, c, d⟩ := p
  have h : ∀ x : Option Int, numW x = (orQ x).length := fun x => by cases x <;> rfl
  simp only [Pos.parts, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h, posW]; omega
theorem fold_pos : ∀ (l : List Pos) (b : Bool) (w : Nat), ((l.foldl posStep (b, w)).1 = true ↔ b = true ∨ ∃ p ∈ l, p ≠ {}) ∧ w ≤ (l.foldl posStep (b, w)).2 ∧ (∀ p ∈ l, posW p ≤ (l.foldl posStep (b, w)).2) ∧ ((l.foldl posStep (b, w)).2 = w ∨ ∃ p ∈ l, posW p = (l.foldl posStep (b, w)).2)
  | [], b, w => by simp
  | p :: l, b, w => by
    have e : posStep (b, w) p = (b || p.parts.any Option.isSome, max (posW p) w) := by unfold posStep; rw [posW_eq]
    obtain ⟨h1, h2, h3, h4⟩ := fold_pos l (b || p.parts.any Option.isSome) (max (posW p) w)
    rw [List.foldl_cons, e]
    revert h1 h2 h3 h4; generalize List.foldl posStep _ l = s; intro h1 h2 h3 h4
    refine ⟨h1.trans ?_, by omega, ?_, ?_⟩
    · rw [Bool.or_eq_true, pos_any]; simp [or_assoc]
    · intro q hq; rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · exact h3 q hq
    · rcases h4 with h4 | ⟨q, h5, h6⟩
      · by_cases h : posW p ≤ w
        · left; omega
        · right; exact ⟨p, by simp, by omega⟩
      · right; exact ⟨q, by simp [h5], h6⟩
theorem posWidthE : OnlyP PosWidthIs positionsWidth := by
  intro l r
  obtain ⟨h1, _, h3, h4⟩ := fold_pos l false 0
  unfold PosWidthIs positionsWidth; dsimp only
  revert h1 h3 h4
  generalize l.foldl posStep (false, 0) = s
  intro h1 h3 h4
  by_cases h : ∃ p ∈ l, p ≠ {}
  · have hs : s.1 = true := h1.2 (.inr h)
    have hn : ¬ ∀ p ∈ l, p = {} := fun h' => by obtain ⟨p, a, b⟩ := h; exact b (h' p a)
    have hm : ∃ p ∈ l, posW p = s.2 := by
      rcases h4 with h4 | h4
      · obtain ⟨p, a, _⟩ := h; have := h3 p a; exact ⟨p, a, by omega⟩
      · exact h4
    simp only [hn, false_implies, true_and, h, true_implies, hs, ite_true]
    constructor
    · rintro ⟨w, a, ⟨p, b, c⟩, rfl⟩
      obtain ⟨q, d, e⟩ := hm; have := a q d; have := h3 p b; omega
    · rintro rfl; exact ⟨s.2, h3, hm, by omega⟩
  · have hs : s.1 = false := by cases hb : s.1 with
      | false => rfl
      | true => rcases h1.1 hb with h' | h'
                · cases h'
                · exact absurd h' h
    have hn : ∀ p ∈ l, p = {} := fun p a => Classical.byContradiction fun b => h ⟨p, a, b⟩
    simp only [h, false_implies, and_true, hs]
    exact ⟨fun k => k hn, fun k _ => k⟩
/-- `lasti` is at the instruction or in its caches; the opcode is only looked at if `lasti` is not before the instruction. -/
def CurrentIs (i : Int × Instr U) (r : R Bool) : Prop := (i.1 < i.2.offset → r = .ok false) ∧ (i.2.offset ≤ i.1 → (∀ e, DeoptIs i.2.opcode (.error e) → r = .error e) ∧
  ∀ d, DeoptIs i.2.opcode (.ok d) → ∀ n, At d n → r = .ok (decide (i.1 ≤ i.2.offset + 2 * cacheN n)))
theorem currentE : OnlyP (CurrentIs (U := U)) fun i => current i.1 i.2 := by
  rintro ⟨l, i⟩ r
  unfold CurrentIs current; dsimp only
  simp only [deopt_err, deopt_ok]
  by_cases h : i.offset ≤ l
  · rw [ite_eq_left h]; simp only [show ¬ l < i.offset by omega, false_implies, true_and, h, true_implies]
    cases hd : deoptop i.opcode with
    | error e => obtain ⟨a, b⟩ := e; simp [Bind.bind, Except.bind]
    | ok d =>
      obtain ⟨n, hn⟩ := deoptop_at _ _ hd
      have e : (do let n ← place (← (Except.ok d : R Int)); pure (decide (l ≤ i.offset + 2 * cacheN n)) : R Bool) = .ok (decide (l ≤ i.offset + 2 * cacheN n)) := by
        show (do let n ← place d; pure _ : R Bool) = _; rw [place_at d n hn]; rfl
      rw [e]; simp only [reduceCtorEq, false_implies, implies_true, true_and, Except.ok.injEq, forall_eq']
      exact ⟨fun k => k n hn, fun k m hm => by rw [at_one hm hn]; exact k⟩
  · rw [ite_eq_right h]; simp [h, show l < i.offset by omega]
/-- The heading and a line for each entry; nothing without entries. -/
def TableLines (es : List ((Int × Int × Int) × Entry)) (r : List PStr) : Prop := (es = [] → r = []) ∧ (es ≠ [] → ∃ ls : List PStr, r = cs "ExceptionTable:" :: ls ∧ ls.length = es.length ∧
  ∀ (k : Nat) a b c e, es[k]? = some ((a, b, c), e) → ls[k]? = some (cs ("  L" ++ toString a ++ " to L" ++ toString b ++ " -> L" ++ toString c ++ " [" ++ toString (e.depth : Int) ++ "]" ++ if e.lasti then " lasti" else "")))
theorem cs_app (a b : String) : cs (a ++ b) = cs a ++ cs b := by simp [cs]
theorem tableLinesE : OnlyP TableLines printTable := by
  intro es r
  unfold TableLines printTable
  by_cases h : es = []
  · simp [h]
  · simp only [h, false_implies, true_and, ne_eq, not_false_eq_true, true_implies, ite_true]
    have he : ∀ (l : Bool), (if l then cs " lasti" else []) = cs (if l then " lasti" else "") := fun l => by cases l <;> rfl
    constructor
    · rintro ⟨ls, rfl, h1, h2⟩
      congr 1; apply List.ext_getElem?; intro k
      cases hk : es[k]? with
      | none => rw [List.getElem?_eq_none (by rw [h1]; exact List.getElem?_eq_none_iff.1 hk)]; simp [hk]
      | some p => obtain ⟨⟨a, b, c⟩, e⟩ := p; rw [h2 k a b c e hk]; simp only [List.getElem?_map, hk, Option.map_some, cs_app, he, dec]
    · rintro rfl
      exact ⟨_, rfl, by simp, fun k a b c e hk => by simp only [List.getElem?_map, hk, Option.map_some, cs_app, he, dec]⟩
/-- Each instruction in its turn, up to the first exception; then, only if there was none, the exception table. -/
def PrintIs (i : Fmt × Int × List ((Int × Int × Int) × Entry) × Gen (Instr U)) (r : Text) : Prop := ∃ (f : Instr U → R (List PStr)) (g : Gen (List PStr)) (t : List PStr),
  (∀ x, (∀ e, CurrentIs (i.2.1, x) (.error e) → f x = .error e) ∧ ∀ b, CurrentIs (i.2.1, x) (.ok b) → ∃ ls, InstrLinesIs (i.1, x, b) ls ∧ f x = .ok ls) ∧ StopIs f i.2.2.2.2 i.2.2.2.1 g ∧ TableLines i.2.2.1 t ∧ r = (g.1.flatten ++ (match g.2 with | none => t | some _ => []), g.2)
theorem printE : OnlyP (PrintIs (U := U)) fun i => printInstrs i.1 i.2.1 i.2.2.1 i.2.2.2 := by
  rintro ⟨f, lasti, es, us, e⟩ r
  have hf : ∀ F : Instr U → R (List PStr), (∀ x, (∀ e, CurrentIs (lasti, x) (.error e) → F x = .error e) ∧ ∀ b, CurrentIs (lasti, x) (.ok b) → ∃ ls, InstrLinesIs (f, x, b) ls ∧ F x = .ok ls) ↔ F = (fun x => (do let b ← current lasti x; pure (printInstr f x b) : R (List PStr))) := by
    intro F; rw [funext_iff]; refine forall_congr' fun x => ?_
    simp only [currentE _ _, instrLinesE _ _, exists_eq_left]
    cases current lasti x with
    | error e => obtain ⟨a, b⟩ := e; simp [Bind.bind, Except.bind]
    | ok b => simp [Bind.bind, Except.bind, pure, Except.pure]
  have hg : ∀ us : List (Instr U), printAll f lasti es e us = (let g := mapStop (fun x => (do let b ← current lasti x; pure (printInstr f x b) : R (List PStr))) e us; (g.1.flatten ++ (match g.2 with | none => printTable es | some _ => []), g.2)) := by
    intro us; induction us with
    | nil => unfold printAll mapStop; cases e <;> simp
    | cons u us ih =>
      unfold printAll mapStop
      cases hc : current lasti u with
      | error e => simp [Bind.bind, Except.bind]
      | ok b => simp only [ih]; simp only [Bind.bind, Except.bind, pure, Except.pure, Gen.cons, List.flatten_cons, List.append_assoc]
  unfold PrintIs printInstrs; dsimp only
  rw [hg]
  constructor
  · rintro ⟨F, g, t, h1, h2, h3, rfl⟩
    have := (hf F).1 h1; subst this
    rw [← (stopE _ _ _ _).1 h2, (tableLinesE _ _).1 h3]
  · intro h; exact ⟨_, _, _, (hf _).2 rfl, (stopE _ _ _ _).2 rfl, (tableLinesE _ _).2 rfl, h⟩
end PyLean.CoreLibs.DisMod
