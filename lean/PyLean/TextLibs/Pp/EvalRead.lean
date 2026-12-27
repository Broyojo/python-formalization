import PyLean.TextLibs.Pp.EvalLit
import PyLean.TextLibs.Pp.Round

/-!
What `evalText` gives for a text that the grammar of Round.lean allows for a value: that value, but for the order of the items of dicts. With Round.lean:
`eval(pformat(x)) == x`.
-/

namespace PyLean.TextLibs.Pp

open PyLean PyLean.CoreLibs.Cli Ev
open PyLean.UnicodeObj (unicodeRepr)

/-- What can be behind an expression: the end, white space, a comma, a colon, a closing bracket; and no literal behind white space. -/
def Stop (b : Bool) (t : T) : Prop := (∀ c r, t = c :: r → c = 32 ∨ c = 10 ∨ c = 44 ∨ c = 58 ∨ c = 41 ∨ c = 93 ∨ c = 125) ∧ NoQuote (skip b t)
theorem Stop.word {b : Bool} {t : T} (h : Stop b t) : EndWord t := by
  intro c r e; rcases h.1 c r e with h | h | h | h | h | h | h <;> subst h <;> decide
theorem Stop.quote {b : Bool} {t : T} (h : Stop b t) : NoQuote t := by
  intro c r e; have := h.1 c r e; omega
theorem skip_ws {w : T} (h : WS w) (t : T) : skip true (w ++ t) = skip true t := by
  induction w with
  | nil => rfl
  | cons c r ih =>
    rw [List.cons_append, skip, if_pos (by have := h c (by simp); simpa using this)]
    exact ih fun c hc => h c (by simp [hc])
/-- A closing bracket, a comma, a colon. -/
def Mark (c : Nat) : Prop := c = 44 ∨ c = 58 ∨ c = 41 ∨ c = 93 ∨ c = 125
theorem skip_mark {c : Nat} (h : Mark c) (r : T) : skip true (c :: r) = c :: r := by
  unfold Mark at h; rw [skip, if_neg (by simp; omega)]
theorem stop_mark {w : T} (hw : WS w) {c : Nat} (h : Mark c) (r : T) : Stop true (w ++ c :: r) := by
  constructor
  · intro d q e
    cases w with
    | nil => cases e; unfold Mark at h; omega
    | cons x w => cases e; have := hw d (by simp); omega
  · rw [skip_ws hw, skip_mark h]; intro d q e; cases e; unfold Mark at h; omega

/-! ### Literals beside each other -/

theorem lits_len {u s : T} (h : Lits unicodeRepr u s) : 0 < u.length := by
  have e : ∀ s : T, 0 < (unicodeRepr s).length := fun s => by
    unfold UnicodeObj.unicodeRepr UnicodeObj.unicodeReprFull UnicodeObj.reprFinish UnicodeObj.stringlibRepr
    dsimp only; split <;> simp
  cases h with
  | one => exact e _
  | cons => have := e; simp only [List.length_append]; rename_i s _ _ _ _ _ _; have := e s; omega
theorem lits_read {rest : T} (hr : Stop true rest) {u s : T} (h : Lits unicodeRepr u s) : (∀ c ∈ s, c ≤ 0x10FFFF) → ∀ n, u.length < n → lits true n (u ++ rest) = some (s, rest) := by
  induction h with
  | one s =>
    intro hs n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [lits, lit_repr hs hr.quote]
    dsimp only
    split
    · rename_i c r e; have := hr.2 c r e; rw [if_neg (by omega)]
    · rfl
  | @cons s w u s' hw hne hu ih =>
    intro hs n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hs1 : ∀ c ∈ s, c ≤ 0x10FFFF := fun c hc => hs c (by simp [hc])
    have hs2 : ∀ c ∈ s', c ≤ 0x10FFFF := fun c hc => hs c (by simp [hc])
    obtain ⟨q, r, e, hq⟩ : ∃ q r, u ++ rest = q :: r ∧ (q = 39 ∨ q = 34) := by
      cases hu with
      | one => obtain ⟨q, r, e, hq⟩ := repr_head s' hs2; exact ⟨q, r ++ rest, by rw [e]; rfl, hq⟩
      | @cons t _ _ _ => obtain ⟨q, r, e, hq⟩ := repr_head t fun c hc => hs2 c (by simp [hc]); exact ⟨q, _, by rw [e]; simp; rfl, hq⟩
    have hn1 : NoQuote (w ++ (u ++ rest)) := by
      intro c x e
      cases w with
      | nil => exact absurd rfl hne
      | cons y w => cases e; have := hw c (by simp); omega
    rw [List.append_assoc, List.append_assoc, lits, lit_repr hs1 hn1]
    dsimp only
    have sk : skip true (u ++ rest) = u ++ rest := by rw [e, skip, if_neg (by simp; omega)]
    rw [skip_ws hw, sk]
    have := ih hs2 n (by have := lits_len (.one s); simp only [List.length_append] at hn; omega)
    rw [e] at this ⊢
    dsimp only
    rw [if_pos hq, this]

/-! ### Items -/

/-- The first character of an expression. -/
def Begins (t : T) : Prop := ∃ c r, t = c :: r ∧ c ≠ 32 ∧ c ≠ 10 ∧ ¬Mark c
theorem Begins.skip {t : T} (h : Begins t) (u : T) (b : Bool) : skip b (t ++ u) = t ++ u := by
  obtain ⟨c, r, rfl, h1, h2, _⟩ := h; rw [List.cons_append, Ev.skip, if_neg (by simp [h1, h2])]
theorem items_read {α : Type} {P : α → T → Prop} {R : α → α → Prop} {ev : T → Option (α × T)} {z : Nat} (hz : z = 41 ∨ z = 93 ∨ z = 125) {rest : T} {l : List α} {u : T} (h : Items' P l u) :
    (∀ x ∈ l, ∀ t r, P x t → Stop true r → Begins t ∧ ∃ y, R x y ∧ ev (t ++ r) = some (y, r)) → ∀ n, u.length < n → ∃ l', All2 R l l' ∧ evItems ev z n (u ++ z :: rest) = some (l', rest) := by
  have mz : Mark z := by unfold Mark; omega
  induction h with
  | nil hw =>
    intro _ n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact ⟨[], .nil, by rw [evItems, skip_ws hw, skip_mark mz]; simp⟩
  | @last x w t w' hw hp hw' =>
    intro H n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨hb, y, hy, e⟩ := H x (by simp) t (w' ++ z :: rest) hp (stop_mark hw' mz rest)
    refine ⟨[y], .cons hy .nil, ?_⟩
    rw [List.append_assoc, List.append_assoc, evItems, skip_ws hw, hb.skip]
    obtain ⟨c, r, rfl, _, _, hc⟩ := hb
    rw [List.cons_append] at e ⊢
    dsimp only
    rw [if_neg (by rintro rfl; exact hc mz), e]
    dsimp only
    rw [skip_ws hw', skip_mark mz]
    dsimp only
    rw [if_neg (by omega), if_pos rfl]
  | @cons x r0 w t w' u hw hp hw' _ ih =>
    intro H n hn
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have mc : Mark 44 := .inl rfl
    obtain ⟨hb, y, hy, e⟩ := H x (by simp) t (w' ++ 44 :: (u ++ z :: rest)) hp (stop_mark hw' mc _)
    obtain ⟨l', hl, e'⟩ := ih (fun x hx => H x (by simp [hx])) n (by simp only [List.length_append, List.length_singleton] at hn; omega)
    refine ⟨y :: l', .cons hy hl, ?_⟩
    have ea : w ++ t ++ w' ++ [44] ++ u ++ z :: rest = w ++ (t ++ (w' ++ 44 :: (u ++ z :: rest))) := by simp
    rw [ea, evItems, skip_ws hw, hb.skip]
    obtain ⟨c, r, rfl, _, _, hc⟩ := hb
    rw [List.cons_append] at e ⊢
    dsimp only
    rw [if_neg (by rintro rfl; exact hc mz), e]
    dsimp only
    rw [skip_ws hw', skip_mark mc]
    dsimp only
    rw [if_pos rfl, e']

/-! ### Expressions -/

theorem word_char {c : Nat} (h : isWord c = true) (h' : isDigit c = false) : c ≠ 32 ∧ c ≠ 10 ∧ c ≠ 39 ∧ c ≠ 34 ∧ c ≠ 45 ∧ c ≠ 91 ∧ c ≠ 40 ∧ c ≠ 123 ∧ ¬Mark c := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rintro rfl; revert h; decide)
    | (rintro (rfl | rfl | rfl | rfl | rfl) <;> (revert h; decide))
theorem reads_begin {b : Bool} {t : T} {v : Val} (h : Reads unicodeRepr b t v) (hv : Plain v) : Begins t := by
  have hs : ∀ (s : T) (r : T), Plain (.str s) → Begins (unicodeRepr s ++ r) := fun s r hs => by
    cases hs with
    | str hs => obtain ⟨q, u, e, hq⟩ := repr_head s hs; exact ⟨q, u ++ r, by rw [e]; rfl, by omega, by omega, by unfold Mark; omega⟩
  cases h with
  | @atom _ a =>
    cases a with
    | none => exact ⟨_, _, rfl, by decide, by decide, by unfold Mark; decide⟩
    | true => exact ⟨_, _, rfl, by decide, by decide, by unfold Mark; decide⟩
    | false => exact ⟨_, _, rfl, by decide, by decide, by unfold Mark; decide⟩
    | int z =>
      unfold atomText
      dsimp only
      split
      · exact ⟨_, _, rfl, by decide, by decide, by unfold Mark; decide⟩
      · obtain ⟨c, r, e⟩ := List.exists_cons_of_ne_nil (digits_ne z.natAbs)
        have := digits_all z.natAbs c (by rw [e]; simp)
        simp only [isDigit, decide_eq_true_eq] at this
        exact ⟨c, r, e, by omega, by omega, by unfold Mark; omega⟩
  | @lit _ s => have := hs s [] hv; simpa using this
  | @lits _ s0 h =>
    cases h with
    | one => have := hs s0 [] hv; simpa using this
    | @cons s w u s' =>
      have : Plain (.str s) := by cases hv with | str hv => exact .str fun c hc => hv c (by simp [hc])
      rw [List.append_assoc]; exact hs s _ this
  | paren => exact ⟨_, _, rfl, by decide, by decide, by unfold Mark; decide⟩
  | list => exact ⟨_, _, rfl, by decide, by decide, by unfold Mark; decide⟩
  | tup => exact ⟨_, _, rfl, by decide, by decide, by unfold Mark; decide⟩
  | one => exact ⟨_, _, rfl, by decide, by decide, by unfold Mark; decide⟩
  | dict => exact ⟨_, _, rfl, by decide, by decide, by unfold Mark; decide⟩

theorem items2_of {m r : List (Val × Val)} (h : All2 (fun p q => p.1 = q.1 ∧ Same p.2 q.2) m r) : Items2 Same m r := by
  induction h with
  | nil => exact .nil
  | @cons x y _ _ h _ ih => obtain ⟨a, b⟩ := x; obtain ⟨c, d⟩ := y; obtain ⟨h1, h2⟩ := h; cases h1; exact .cons h2 ih
/-- Two keys that are the same are equal. -/
theorem same_key : ∀ (a b : Val), Same a b → hashable a = true → a = b
  | .atom _, _, h, _ => by cases h; rfl
  | .str _, _, h, _ => by cases h; rfl
  | .list _, _, _, h => by simp [hashable] at h
  | .dict _, _, _, h => by simp [hashable] at h
  | .tup l, _, h, hh => by
    cases h with
    | @tup _ r h =>
      rw [hashable] at hh
      have : ∀ (l r : List Val), All2 Same l r → hashables l = true → (∀ x ∈ l, ∀ y, Same x y → hashable x = true → x = y) → l = r := fun l r h => by
        induction h with
        | nil => intros; rfl
        | cons h1 _ ih =>
          intro hh H
          simp only [hashables, Bool.and_eq_true] at hh
          rw [H _ (by simp) _ h1 hh.1, ih hh.2 fun x hx => H x (by simp [hx])]
      exact congrArg _ (this l r h hh fun x hx y hxy hx' => same_key x y hxy hx')
termination_by a => sizeOf a
decreasing_by have := List.sizeOf_lt_of_mem hx; simp; omega
theorem put_new {p : Val × Val} : ∀ {l : List (Val × Val)}, (∀ q ∈ l, keyEq q.1 p.1 = false) → put1 l p = l ++ [p]
  | [], _ => rfl
  | (k, v) :: r, h => by
    have := h (k, v) (by simp)
    rw [put1, if_neg (by simpa using this), put_new fun q hq => h q (by simp [hq])]; rfl
theorem put_all : ∀ (l a : List (Val × Val)), (a ++ l).Pairwise (fun p q => keyEq p.1 q.1 = false) → l.foldl put1 a = a ++ l
  | [], a, _ => by simp
  | p :: r, a, h => by
    have h1 : put1 a p = a ++ [p] := put_new fun q hq => (List.pairwise_append.1 h).2.2 q hq p (by simp)
    rw [List.foldl_cons, h1, put_all r _ (by simpa using h)]; simp
theorem mkDict_read {l m r : List (Val × Val)} (hm : m.Perm l) (hh : ∀ p ∈ l, hashable p.1 = true)
    (hd : l.Pairwise fun p q => keyEq p.1 q.1 = false ∧ keyEq q.1 p.1 = false) (h : Items2 Same m r) : mkDict r = some (.dict r) := by
  have keys : r.map (·.1) = m.map (·.1) := by
    clear hm; induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  have h1 : (m.map (·.1)).Pairwise fun a b => keyEq a b = false := by
    rw [List.pairwise_map]
    exact ((hm.pairwise_iff fun h => ⟨h.2, h.1⟩).2 hd).imp fun h => h.1
  rw [← keys, List.pairwise_map] at h1
  have h2 : ∀ k ∈ r.map (·.1), hashable k = true := by
    rw [keys]; intro k hk; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk; exact hh p (hm.mem_iff.1 hp)
  unfold mkDict
  rw [if_pos (by rw [List.all_eq_true]; exact fun p hp => h2 _ (List.mem_map_of_mem hp)), put_all r [] (by simpa using h1)]; rfl

theorem skip_id {b : Bool} {c : Nat} (r : T) (h : c ≠ 32 ∧ c ≠ 10) : skip b (c :: r) = c :: r := by rw [skip, if_neg (by simp [h.1, h.2])]
theorem lit_one {b : Bool} {s rest : T} (hs : ∀ c ∈ s, c ≤ 0x10FFFF) (hr : Stop b rest) (n : Nat) : lits b (n + 1) (unicodeRepr s ++ rest) = some (s, rest) := by
  rw [lits, lit_repr hs hr.quote]
  dsimp only
  split
  · rename_i c r e; have := hr.2 c r e; rw [if_neg (by omega)]
  · rfl
/-- A text that begins with a quote is read by `lits`. -/
theorem expr_str {b : Bool} {u s rest : T} (h : ∃ q r, u = q :: r ∧ (q = 39 ∨ q = 34)) (n : Nat) (e : ∀ k, u.length < k → lits b k (u ++ rest) = some (s, rest)) :
    evExpr n b (u ++ rest) = some (.str s, rest) := by
  obtain ⟨q, r, rfl, hq⟩ := h
  have := e ((r ++ rest).length + 2) (by simp only [List.length_append, List.length_cons]; omega)
  rw [List.cons_append] at this ⊢
  cases n <;> rw [evExpr, if_pos hq, this]
theorem lits_head {u s : T} (h : Lits unicodeRepr u s) (hs : ∀ c ∈ s, c ≤ 0x10FFFF) : ∃ q r, u = q :: r ∧ (q = 39 ∨ q = 34) := by
  cases h with
  | one => exact repr_head s hs
  | @cons t _ _ _ => obtain ⟨q, r, e, hq⟩ := repr_head t fun c hc => hs c (by simp [hc]); exact ⟨q, _, by rw [e]; simp; rfl, hq⟩
/-- `(x, ...)` -/
theorem paren_read {ev : T → Option (Val × T)} {P : Val → T → Prop} {rest : T} {y : Val} {l : List Val} {w t w' u : T} (hw : WS w) (hb : Begins t) (hw' : WS w')
    (e : ev (t ++ (w' ++ 44 :: (u ++ 41 :: rest))) = some (y, w' ++ 44 :: (u ++ 41 :: rest))) (hu : Items' P l u)
    (H : ∀ x ∈ l, ∀ t r, P x t → Stop true r → Begins t ∧ ∃ y, Same x y ∧ ev (t ++ r) = some (y, r)) :
    ∃ l', All2 Same l l' ∧ evParen ev (w ++ (t ++ (w' ++ 44 :: (u ++ 41 :: rest)))) = some (.tup (y :: l'), rest) := by
  have mc : Mark 44 := .inl rfl
  obtain ⟨l', hl, e'⟩ := items_read (R := Same) (.inl rfl) (rest := rest) hu H ((u ++ 41 :: rest).length + 1) (by simp only [List.length_append]; omega)
  refine ⟨l', hl, ?_⟩
  rw [evParen, skip_ws hw, hb.skip]
  obtain ⟨c, r, rfl, _, _, hc⟩ := hb
  rw [List.cons_append] at e ⊢
  dsimp only
  rw [if_neg (by rintro rfl; exact hc (.inr (.inr (.inl rfl)))), e]
  dsimp only
  rw [skip_ws hw', skip_mark mc]
  dsimp only
  rw [if_neg (by decide), if_pos rfl, e']

/-- An expression in which `n` brackets are in each other, or a str in parentheses in `n` brackets. -/
theorem expr_step (n : Nat) (ih : ∀ m, m + 1 = n → ∀ (t : T) (v : Val), Reads unicodeRepr true t v → Plain v → Nested m v → ∀ rest, Stop true rest →
      ∃ v', Same v v' ∧ evExpr (m + 1) true (t ++ rest) = some (v', rest))
    (b : Bool) (t : T) (v : Val) (h : Reads unicodeRepr b t v) (hv : Plain v) (hn : Nested n v) (rest : T) (hr : Stop b rest) :
    ∃ v', Same v v' ∧ evExpr (n + 1) b (t ++ rest) = some (v', rest) := by
  cases h with
  | @atom _ a =>
    refine ⟨_, .atom a, ?_⟩
    have name : (a = .none ∨ a = .true ∨ a = .false) → evExpr (n + 1) b (atomText a ++ rest) = some (.atom a, rest) := fun ha => by
      have e := evName_word ha hr.word
      rcases ha with rfl | rfl | rfl <;>
      · simp only [atomText, List.cons_append] at e ⊢
        rw [evExpr, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]; exact e
    cases a with
    | none => exact name (.inl rfl)
    | true => exact name (.inr (.inl rfl))
    | false => exact name (.inr (.inr rfl))
    | int z =>
      have hz : z.natAbs < 10 ^ 4300 := by cases hv with | int h => exact h
      have e := evInt_digits hz hr.word
      obtain ⟨c, r, ed⟩ := List.exists_cons_of_ne_nil (digits_ne z.natAbs)
      have hc := digits_all z.natAbs c (by rw [ed]; simp)
      have hc' := hc
      simp only [isDigit, decide_eq_true_eq] at hc'
      rw [ed, List.cons_append] at e
      unfold atomText
      dsimp only
      split
      · rw [ed, List.cons_append, List.cons_append, evExpr, if_neg (by decide), if_pos rfl, skip_id _ (by omega), e]
        dsimp only; congr 4; omega
      · rw [ed, List.cons_append, evExpr, if_neg (by omega), if_neg (by omega), if_pos hc, e]
        dsimp only; congr 4; omega
  | @lit _ s =>
    cases hv with
    | str hs => exact ⟨_, .str s, expr_str (repr_head s hs) _ fun k hk => by obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
                                                                             exact lit_one hs hr k⟩
  | @lits u s h =>
    cases hv with
    | str hs => exact ⟨_, .str s, expr_str (lits_head h hs) _ fun k hk => lits_read hr h hs k hk⟩
  | @paren _ u s w w' hw h hw' =>
    cases hv with
    | str hs =>
      refine ⟨_, .str s, ?_⟩
      have m1 : Mark 41 := .inr (.inr (.inl rfl))
      have st := stop_mark hw' m1 rest
      have e := expr_str (lits_head h hs) n fun k hk => lits_read st h hs k hk
      obtain ⟨q, r, eu, hq⟩ := lits_head h hs
      have ea : [40] ++ w ++ u ++ w' ++ [41] ++ rest = 40 :: (w ++ (u ++ (w' ++ 41 :: rest))) := by simp
      rw [ea, evExpr, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
      try dsimp only
      rw [if_neg (by decide), if_pos rfl, evParen, skip_ws hw]
      rw [eu, List.cons_append] at e ⊢
      rw [skip_id _ (by omega)]
      dsimp only
      rw [if_neg (by omega), e]
      dsimp only
      rw [skip_ws hw', skip_mark m1]
      dsimp only
      rw [if_pos rfl]
  | @list _ l u h =>
    cases hv with
    | list hl =>
      cases n with
      | zero => exact hn.elim
      | succ m =>
        obtain ⟨l', h1, e⟩ := items_read (R := Same) (ev := evExpr (m + 1) true) (.inr (.inl rfl)) (rest := rest) h
          (fun x hx t r ht hr => ⟨reads_begin ht (hl x hx), ih m rfl t x ht (hl x hx) (hn x hx) r hr⟩) ((u ++ 93 :: rest).length + 1) (by simp only [List.length_append]; omega)
        refine ⟨_, .list h1, ?_⟩
        have ea : [91] ++ u ++ [93] ++ rest = 91 :: (u ++ 93 :: rest) := by simp
        rw [ea, evExpr, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        try dsimp only
        rw [if_pos rfl, e]
  | @tup _ l u h1 h =>
    cases hv with
    | tup hl =>
      cases n with
      | zero => exact hn.elim
      | succ m =>
        have H : ∀ x ∈ l, ∀ t r, Reads unicodeRepr true t x → Stop true r → Begins t ∧ ∃ y, Same x y ∧ evExpr (m + 1) true (t ++ r) = some (y, r) :=
          fun x hx t r ht hr => ⟨reads_begin ht (hl x hx), ih m rfl t x ht (hl x hx) (hn x hx) r hr⟩
        have ea : [40] ++ u ++ [41] ++ rest = 40 :: (u ++ 41 :: rest) := by simp
        have ep : evExpr (m + 1 + 1) b (40 :: (u ++ 41 :: rest)) = evParen (evExpr (m + 1) true) (u ++ 41 :: rest) := by
          rw [evExpr, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
          try dsimp only
          rw [if_neg (by decide), if_pos rfl]
        rw [ea, ep]
        cases h with
        | nil hw => exact ⟨_, .tup .nil, by rw [evParen, skip_ws hw, skip_mark (.inr (.inr (.inl rfl)))]; simp⟩
        | last => exact absurd rfl h1
        | @cons x r w t w' u' hw hp hw' hu =>
          obtain ⟨hb, -⟩ := H x (by simp) t (44 :: []) hp (stop_mark ws_nil (.inl rfl) [])
          have := ih m rfl t x hp (hl x (by simp)) (hn x (by simp)) (w' ++ 44 :: (u' ++ 41 :: rest)) (stop_mark hw' (.inl rfl) _)
          obtain ⟨y, hy, ey⟩ := this
          obtain ⟨l', h2, e⟩ := paren_read hw hb hw' ey hu fun x hx => H x (by simp [hx])
          refine ⟨_, .tup (.cons hy h2), ?_⟩
          rw [← e]; congr 1; simp
  | @one _ x w t w' w'' hw hp hw' hw'' =>
    cases hv with
    | tup hl =>
      cases n with
      | zero => exact hn.elim
      | succ m =>
        obtain ⟨y, hy, ey⟩ := ih m rfl t x hp (hl x (by simp)) (hn x (by simp)) (w' ++ 44 :: (w'' ++ 41 :: rest)) (stop_mark hw' (.inl rfl) _)
        obtain ⟨l', h2, e⟩ := paren_read (P := fun x t => Reads unicodeRepr true t x) (l := []) hw (reads_begin hp (hl x (by simp))) hw' ey (.nil hw'') nofun
        refine ⟨_, .tup (.cons hy h2), ?_⟩
        have ea : [40] ++ w ++ t ++ w' ++ [44] ++ w'' ++ [41] ++ rest = 40 :: (w ++ (t ++ (w' ++ 44 :: (w'' ++ 41 :: rest)))) := by simp
        rw [ea, evExpr, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        try dsimp only
        rw [if_neg (by decide), if_pos rfl, e]
  | @dict _ l l1 u hp h =>
    cases hv with
    | dict hk hx hh hd =>
      cases n with
      | zero => exact hn.elim
      | succ m =>
        have mc : Mark 58 := .inr (.inl rfl)
        obtain ⟨l', h1, e⟩ := items_read (R := fun p q => p.1 = q.1 ∧ Same p.2 q.2) (ev := evPair (evExpr (m + 1) true)) (.inr (.inr rfl)) (rest := rest) h
          (fun x hx' t r ht hr => by
            have hm := hp.mem_iff.1 hx'
            cases ht with
            | @mk k v a w c ha hw hc =>
              have bk := reads_begin ha (hk _ hm)
              have bv := reads_begin hc (hx _ hm)
              obtain ⟨k', sk, ek⟩ := ih m rfl a k ha (hk _ hm) (hn _ hm).1 (58 :: (w ++ (c ++ r))) (stop_mark ws_nil mc _)
              obtain ⟨v', sv, evv⟩ := ih m rfl c v hc (hx _ hm) (hn _ hm).2 r hr
              have := same_key k k' sk (hh _ hm)
              subst this
              refine ⟨?_, (k, v'), ⟨rfl, sv⟩, ?_⟩
              · obtain ⟨d, q, rfl, h⟩ := bk; exact ⟨d, _, rfl, h⟩
              · have ea : a ++ [58] ++ w ++ c ++ r = a ++ 58 :: (w ++ (c ++ r)) := by simp
                rw [ea, evPair, ek]
                dsimp only
                rw [skip_mark mc]
                dsimp only
                rw [if_pos rfl, skip_ws hw, bv.skip, evv])
          ((u ++ 125 :: rest).length + 1) (by simp only [List.length_append]; omega)
        have h2 := items2_of h1
        refine ⟨_, .dict hp h2, ?_⟩
        have ea : [123] ++ u ++ [125] ++ rest = 123 :: (u ++ 125 :: rest) := by simp
        rw [ea, evExpr, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]
        try dsimp only
        rw [if_neg (by decide), if_neg (by decide), e]
        dsimp only
        rw [mkDict_read hp hh hd h2]
theorem expr_read : ∀ (n : Nat) (b : Bool) (t : T) (v : Val), Reads unicodeRepr b t v → Plain v → Nested n v → ∀ rest, Stop b rest →
    ∃ v', Same v v' ∧ evExpr (n + 1) b (t ++ rest) = some (v', rest)
  | 0 => expr_step 0 nofun
  | n + 1 => expr_step (n + 1) fun m hm => by obtain rfl : m = n := by omega
                                              exact expr_read m true
/-- For every value and every PrettyPrinter without a `depth`, whatever its `indent`, `width`, `compact`, `expand` and `sort_dicts`: pformat ends, and
`eval` of what it gives is the value, but for the order of the items of dicts. -/
def PformatLaw : Prop := ∀ (srt : List (Val × Val) → List (Val × Val)), (∀ l, (srt l).Perm l) → ∀ (v : Val) (s : PS Heap Obj), Plain v → Nested 199 v → Good s → s.u.out = [] →
  ∃ N, ∀ n, N ≤ n → ∃ u s' v', hPformat unicodeRepr srt n v s = (.ok (.text u), s') ∧ evalText u = some v' ∧ Same v v'
theorem pformatLaw_proven : PformatLaw := by
  intro srt hp v s hv hn hg h0
  obtain ⟨N, hN⟩ := evalLaw_proven unicodeRepr srt hp v s hg h0
  refine ⟨N, fun n h => ?_⟩
  obtain ⟨u, s', e, hu⟩ := hN n h
  obtain ⟨v', h1, h2⟩ := expr_read 199 false u v hu hv hn [] ⟨nofun, nofun⟩
  rw [List.append_nil] at h2
  exact ⟨u, s', v', e, by rw [evalText, h2], h1⟩
end PyLean.TextLibs.Pp
