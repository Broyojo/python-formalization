import PyLean.CoreLibs.NetrcMod.Rows

/-! Laws of Lib/netrc.py for a file that gives a text: the tokens as a function of the text, which values can stand in a file without quotes, and what
`__repr__` writes read back. -/

namespace PyLean.CoreLibs.NetrcMod

open PyLean PyLean.CoreLibs.Cli

/-- `readline` of a text: the line with its newline, and the rest. -/
def line : PStr → PStr × PStr
  | [] => ([], [])
  | c :: l => if c = 10 then ([10], l) else (c :: (line l).1, (line l).2)
/-- A file that gives the text of the state and does nothing else. -/
structure Reads {V F : Type} (W : World PStr V F) (fp : F) : Prop where
  read1 : ∀ s, W.read1 fp s = (.ok s.ext.head?, { s with ext := s.ext.tail })
  readline : ∀ s, W.readline fp s = (.ok (line s.ext).1, { s with ext := (line s.ext).2 })

/-- What is left of a token: up to a character of `ends`, a backslash standing for the character after it. The rest of the text. -/
def readRest (ends : List Nat) : PStr → PStr × PStr
  | [] => ([], [])
  | c :: l =>
    if c ∈ ends then ([], l)
    else if c = 92 then match l with
      | [] => ([], [])
      | d :: l => (d :: (readRest ends l).1, (readRest ends l).2)
    else (c :: (readRest ends l).1, (readRest ends l).2)
/-- The first token of a text, and the rest. -/
def readToken : PStr → Option PStr × PStr
  | [] => (none, [])
  | c :: l =>
    if c ∈ [10, 9, 13, 32] then readToken l
    else if c = 34 then (some (readRest [34] l).1, (readRest [34] l).2)
    else (some (readRest [10, 9, 13, 32] (c :: l)).1, (readRest [10, 9, 13, 32] (c :: l)).2)

section
variable {V F : Type} (W : World PStr V F) {fp : F} (hr : Reads W fp)
include hr

theorem readChar_text (lx : Lex) (h : List (PStr × Entry)) (m : List (Option PStr × List PStr)) (x : PStr) :
    readChar W fp lx ⟨h, m, x⟩ = (.ok (x.head?, ⟨lx.lineno + (x.count 10 - x.tail.count 10), lx.pushback⟩), ⟨h, m, x.tail⟩) := by
  unfold readChar
  rw [bind_run, hr.read1]
  dsimp only [pure]
  cases x with
  | nil => simp
  | cons c x =>
    by_cases g : c = 10
    · subst g; simp
    · simp [g, List.count_cons]
theorem quoted_text (h : List (PStr × Entry)) (m : List (Option PStr × List PStr)) : ∀ (n : Nat) (x token : PStr) (lx : Lex), x.length < n →
    ∃ l, l + (readRest [34] x).2.count 10 = lx.lineno + x.count 10 ∧
      quoted W fp n token lx ⟨h, m, x⟩ = (.ok (some (token ++ (readRest [34] x).1), ⟨l, lx.pushback⟩), ⟨h, m, (readRest [34] x).2⟩)
  | 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, [], token, lx, _ => by
    refine ⟨lx.lineno, by simp [readRest], ?_⟩
    unfold quoted; rw [bind_run, readChar_text W hr]; simp [readRest, pure]
  | n + 1, c :: x, token, lx, hn => by
    unfold quoted; rw [bind_run, readChar_text W hr]
    dsimp only [List.head?_cons, List.tail_cons]
    by_cases g : c = 34
    · subst g
      have e : (34 :: x).count 10 = x.count 10 := by simp [List.count_cons]
      refine ⟨lx.lineno, ?_, ?_⟩
      · unfold readRest; rw [if_pos (by simp), e]
      · unfold readRest; rw [if_pos rfl, if_pos (by simp), e, Nat.sub_self, List.append_nil]; rfl
    · by_cases g2 : c = 92
      · subst g2
        cases x with
        | nil =>
          refine ⟨lx.lineno, by simp [readRest], ?_⟩
          cases n with
          | zero => simp at hn
          | succ n =>
            simp only [g, ite_false, ite_true, bind_run, readChar_text W hr]
            unfold quoted
            simp [bind_run, readChar_text W hr, readRest, pure]
        | cons d x =>
          obtain ⟨l, h1, h2⟩ := quoted_text h m n x (token ++ [d]) ⟨lx.lineno + ((d :: x).count 10 - x.count 10), lx.pushback⟩ (by simp at hn; omega)
          refine ⟨l, ?_, ?_⟩
          · simp only [readRest, List.mem_singleton, g, ite_false, ite_true, h1]
            have : x.count 10 ≤ (d :: x).count 10 := List.count_le_count_cons
            have e : (92 :: d :: x).count 10 = (d :: x).count 10 := by simp [List.count_cons]
            omega
          · simp only [g, ite_false, ite_true, bind_run, readChar_text W hr, readRest, List.mem_singleton]
            have e : (92 :: d :: x).count 10 - (d :: x).count 10 = 0 := by simp [List.count_cons]
            simp only [e, Nat.add_zero, List.head?_cons, List.tail_cons, Option.toList_some, h2, List.append_assoc, List.singleton_append]
      · obtain ⟨l, h1, h2⟩ := quoted_text h m n x (token ++ [c]) ⟨lx.lineno + ((c :: x).count 10 - x.count 10), lx.pushback⟩ (by simp at hn; omega)
        refine ⟨l, ?_, ?_⟩
        · unfold readRest; simp only [List.mem_singleton, g, g2, ite_false, h1]
          have : x.count 10 ≤ (c :: x).count 10 := List.count_le_count_cons
          omega
        · unfold readRest; simp only [g, g2, ite_false, List.mem_singleton, h2, List.append_assoc, List.singleton_append]
theorem bare_text (h : List (PStr × Entry)) (m : List (Option PStr × List PStr)) : ∀ (n : Nat) (x token : PStr) (lx : Lex), x.length < n →
    ∃ l, l + (readRest [10, 9, 13, 32] x).2.count 10 = lx.lineno + x.count 10 ∧
      bare W fp n token lx ⟨h, m, x⟩ = (.ok (some (token ++ (readRest [10, 9, 13, 32] x).1), ⟨l, lx.pushback⟩), ⟨h, m, (readRest [10, 9, 13, 32] x).2⟩)
  | 0, _, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, [], token, lx, _ => by
    refine ⟨lx.lineno, by simp [readRest], ?_⟩
    unfold bare; rw [bind_run, readChar_text W hr]; simp [readRest, pure]
  | n + 1, c :: x, token, lx, hn => by
    unfold bare whitespace; rw [bind_run, readChar_text W hr]
    dsimp only [List.head?_cons, List.tail_cons]
    have le : x.count 10 ≤ (c :: x).count 10 := List.count_le_count_cons
    by_cases g : c ∈ [10, 9, 13, 32]
    · refine ⟨lx.lineno + ((c :: x).count 10 - x.count 10), ?_, ?_⟩
      · unfold readRest; rw [if_pos g]; dsimp only; omega
      · unfold readRest; simp only [if_pos g, List.append_nil]; rfl
    · by_cases g2 : c = 92
      · subst g2
        cases x with
        | nil =>
          refine ⟨lx.lineno, by simp [readRest], ?_⟩
          cases n with
          | zero => simp at hn
          | succ n =>
            simp only [g, ite_false, ite_true, bind_run, readChar_text W hr]
            unfold bare
            simp [bind_run, readChar_text W hr, readRest, pure]
        | cons d x =>
          obtain ⟨l, h1, h2⟩ := bare_text h m n x (token ++ [d]) ⟨lx.lineno + ((d :: x).count 10 - x.count 10), lx.pushback⟩ (by simp at hn; omega)
          refine ⟨l, ?_, ?_⟩
          · unfold readRest
            simp only [g, ite_false, ite_true, h1]
            have : x.count 10 ≤ (d :: x).count 10 := List.count_le_count_cons
            have e : (92 :: d :: x).count 10 = (d :: x).count 10 := by simp [List.count_cons]
            omega
          · unfold readRest
            simp only [g, ite_false, ite_true, bind_run, readChar_text W hr]
            have e : (92 :: d :: x).count 10 - (d :: x).count 10 = 0 := by simp [List.count_cons]
            simp only [e, Nat.add_zero, List.head?_cons, List.tail_cons, Option.toList_some, h2, List.append_assoc, List.singleton_append]
      · obtain ⟨l, h1, h2⟩ := bare_text h m n x (token ++ [c]) ⟨lx.lineno + ((c :: x).count 10 - x.count 10), lx.pushback⟩ (by simp at hn; omega)
        refine ⟨l, ?_, ?_⟩
        · unfold readRest
          simp only [g, g2, ite_false, h1]; omega
        · unfold readRest
          simp only [g, g2, ite_false, h2, List.append_assoc, List.singleton_append]
theorem scan_text (h : List (PStr × Entry)) (m : List (Option PStr × List PStr)) (n : Nat) : ∀ (k : Nat) (x : PStr) (lx : Lex), x.length < k → x.length < n →
    ∃ l, l + (readToken x).2.count 10 = lx.lineno + x.count 10 ∧
      scan W fp n k lx ⟨h, m, x⟩ = (.ok ((readToken x).1, ⟨l, lx.pushback⟩), ⟨h, m, (readToken x).2⟩)
  | 0, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | k + 1, [], lx, _, _ => by
    refine ⟨lx.lineno, by simp [readToken], ?_⟩
    unfold scan; rw [bind_run, readChar_text W hr]; simp [readToken, pure]
  | k + 1, c :: x, lx, hk, hn => by
    unfold scan whitespace; rw [bind_run, readChar_text W hr]
    dsimp only [List.head?_cons, List.tail_cons]
    have le : x.count 10 ≤ (c :: x).count 10 := List.count_le_count_cons
    simp only [List.length_cons] at hk hn
    by_cases g : c ∈ [10, 9, 13, 32]
    · obtain ⟨l, h1, h2⟩ := scan_text h m n k x ⟨lx.lineno + ((c :: x).count 10 - x.count 10), lx.pushback⟩ (by omega) (by omega)
      refine ⟨l, ?_, ?_⟩
      · unfold readToken; rw [if_pos g, h1]; dsimp only; omega
      · unfold readToken; simp only [if_pos g]; exact h2
    · by_cases g3 : c = 34
      · subst g3
        obtain ⟨l, h1, h2⟩ := quoted_text W hr h m n x [] ⟨lx.lineno + ((34 :: x).count 10 - x.count 10), lx.pushback⟩ (by omega)
        refine ⟨l, ?_, ?_⟩
        · unfold readToken; simp only [g, ite_false, ite_true, h1]; omega
        · unfold readToken; simp only [g, ite_false, ite_true, h2, List.nil_append]
      · by_cases g2 : c = 92
        · subst g2
          simp only [g, g3, ite_false, ite_true, bind_run, readChar_text W hr]
          cases x with
          | nil =>
            obtain ⟨l, h1, h2⟩ := bare_text W hr h m n [] [] ⟨lx.lineno, lx.pushback⟩ (by simp; omega)
            refine ⟨l, by simpa [readToken, readRest] using h1, ?_⟩
            simpa [readToken, readRest] using h2
          | cons d x =>
            obtain ⟨l, h1, h2⟩ := bare_text W hr h m n x [d] ⟨lx.lineno + ((d :: x).count 10 - x.count 10), lx.pushback⟩ (by simp at hn; omega)
            have e : (92 :: d :: x).count 10 = (d :: x).count 10 := by simp [List.count_cons]
            have : x.count 10 ≤ (d :: x).count 10 := List.count_le_count_cons
            refine ⟨l, ?_, ?_⟩
            · unfold readToken readRest; simp only [g, g3, ite_false, ite_true, h1, e]; omega
            · unfold readToken readRest
              simp only [g, g3, ite_false, ite_true, e, Nat.sub_self, Nat.add_zero, List.head?_cons, List.tail_cons, Option.toList_some, h2, List.singleton_append]
        · obtain ⟨l, h1, h2⟩ := bare_text W hr h m n x [c] ⟨lx.lineno + ((c :: x).count 10 - x.count 10), lx.pushback⟩ (by omega)
          refine ⟨l, ?_, ?_⟩
          · unfold readToken readRest; simp only [g, g3, g2, ite_false, h1]; omega
          · unfold readToken readRest; simp only [g, g3, g2, ite_false, h2, List.singleton_append]
/-- The lines counted by a token. -/
theorem token_text (h : List (PStr × Entry)) (m : List (Option PStr × List PStr)) (n : Nat) (x : PStr) (l : Nat) (hn : x.length < n) :
    ∃ l', l' + (readToken x).2.count 10 = l + x.count 10 ∧ getToken W fp n ⟨l, []⟩ ⟨h, m, x⟩ = (.ok ((readToken x).1, ⟨l', []⟩), ⟨h, m, (readToken x).2⟩) :=
  scan_text W hr h m n n x ⟨l, []⟩ hn hn
end

/-- The lexer over any text gives the tokens of `readToken`, and its line number grows by the newlines it has read. -/
def LexLaw : Prop := ∀ {V F : Type} (W : World PStr V F) (fp : F), Reads W fp → ∀ (n l : Nat) (h : List (PStr × Entry)) (m : List (Option PStr × List PStr)) (x : PStr),
  x.length < n → ∃ l', l' + (readToken x).2.count 10 = l + x.count 10 ∧
    getToken W fp n ⟨l, []⟩ ⟨h, m, x⟩ = (.ok ((readToken x).1, ⟨l', []⟩), ⟨h, m, (readToken x).2⟩)
theorem lexLaw_proven : LexLaw := fun W _ hr n l h m x hn => token_text W hr h m n x l hn

/-! ### Which values can stand without quotes -/

/-- Not empty, without white space and backslashes, and not beginning with a quote. -/
def Plain (v : PStr) : Prop := v ≠ [] ∧ (∀ c ∈ v, c ∉ [10, 9, 13, 32] ∧ c ≠ 92) ∧ v.head? ≠ some 34
instance (v : PStr) : Decidable (Plain v) := by unfold Plain; infer_instance

theorem rest_plain (c : Nat) (hc : c ∈ [10, 9, 13, 32]) (x : PStr) : ∀ v : PStr, (∀ c ∈ v, c ∉ [10, 9, 13, 32] ∧ c ≠ 92) →
    readRest [10, 9, 13, 32] (v ++ c :: x) = (v, x)
  | [], _ => by simp only [List.nil_append]; unfold readRest; rw [if_pos hc]
  | a :: v, h => by
    have ha := h a (by simp)
    simp only [List.cons_append]; unfold readRest
    rw [if_neg ha.1, if_neg ha.2, rest_plain c hc x v fun c hc => h c (by simp [hc])]
theorem token_space (c : Nat) (hc : c ∈ [10, 9, 13, 32]) (x : PStr) : readToken (c :: x) = readToken x := by
  rw [readToken, if_pos hc]
theorem token_plain (v : PStr) (hv : Plain v) (c : Nat) (hc : c ∈ [10, 9, 13, 32]) (x : PStr) : readToken (v ++ c :: x) = (some v, x) := by
  obtain ⟨h1, h2, h3⟩ := hv
  cases v with
  | nil => exact absurd rfl h1
  | cons a v =>
    have ha := h2 a (by simp)
    have : a ≠ 34 := fun e => h3 (by simp [e])
    have e := rest_plain c hc x (a :: v) h2
    simp only [List.cons_append] at e ⊢
    rw [readToken, if_neg ha.1, if_neg this, e]
theorem rest_len (ends : List Nat) : ∀ (n : Nat) (x : PStr), x.length ≤ n →
    (readRest ends x).1.length + (readRest ends x).2.length ≤ x.length ∧ (x ≠ [] → (readRest ends x).2.length < x.length) ∧
    ((readRest ends x).1.length + (readRest ends x).2.length = x.length → (∀ c ∈ x, c ∉ ends ∧ c ≠ 92) ∧ (readRest ends x).1 = x) ∧
    (∀ c ∈ ends, c ∈ x → (readRest ends x).1.length + (readRest ends x).2.length < x.length)
  | _, [], _ => by simp [readRest]
  | 0, _ :: _, h => by simp at h
  | n + 1, c :: x, h => by
    simp only [List.length_cons] at h
    unfold readRest
    by_cases g : c ∈ ends
    · rw [if_pos g]; simp only [List.length_nil, List.length_cons]
      exact ⟨by omega, fun _ => by omega, fun h => by omega, fun _ _ _ => by omega⟩
    · rw [if_neg g]
      by_cases g2 : c = 92
      · rw [if_pos g2]
        cases x with
        | nil => simp
        | cons d x =>
          simp only [List.length_cons] at h ⊢
          obtain ⟨h1, h2, h3, h4⟩ := rest_len ends n x (by omega)
          exact ⟨by omega, fun _ => by omega, fun h => by omega, fun _ _ _ => by omega⟩
      · rw [if_neg g2]
        obtain ⟨h1, h2, h3, h4⟩ := rest_len ends n x (by omega)
        simp only [List.length_cons]
        refine ⟨by omega, fun _ => by omega, fun h => ?_, fun d hd hx => ?_⟩
        · obtain ⟨a, b⟩ := h3 (by omega)
          refine ⟨fun y hy => ?_, by rw [b]⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact ⟨g, g2⟩
          · exact a y hy
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact absurd hd g
          · have := h4 d hd hx; omega
theorem token_len : ∀ (x t r : PStr), readToken x = (some t, r) → (10 ∈ x → t.length + r.length < x.length) ∧ r.length < x.length
  | [], _, _, h => by simp [readToken] at h
  | c :: x, t, r, h => by
    rw [readToken] at h
    split at h
    · obtain ⟨h1, h2⟩ := token_len x t r h
      have h3 : t.length + r.length ≤ x.length := by
        by_cases g : 10 ∈ x
        · exact Nat.le_of_lt (h1 g)
        · clear h1 h2
          induction x with
          | nil => simp [readToken] at h
          | cons d x ih =>
            rw [readToken] at h
            split at h
            · have := ih h (by simp at g; exact g.2); simp; omega
            · split at h
              · cases h; have := (rest_len [34] _ x (Nat.le_refl _)).1; simp; omega
              · cases h; exact (rest_len _ _ (d :: x) (Nat.le_refl _)).1
      exact ⟨fun _ => by simp; omega, by simp; omega⟩
    · split at h
      · cases h
        have := (rest_len [34] _ x (Nat.le_refl _)).1
        exact ⟨fun _ => by simp; omega, by simp; omega⟩
      · cases h
        obtain ⟨_, h2, _, h4⟩ := rest_len [10, 9, 13, 32] _ (c :: x) (Nat.le_refl _)
        exact ⟨h4 10 (by simp), h2 (by simp)⟩
theorem bare_back (x : PStr) : ∀ v, readRest [10, 9, 13, 32] (v ++ 10 :: x) = (v, x) → ∀ c ∈ v, c ∉ [10, 9, 13, 32] ∧ c ≠ 92
  | [], _ => by simp
  | a :: v, h => by
    simp only [List.cons_append] at h
    rw [readRest.eq_def] at h
    dsimp only at h
    by_cases g : a ∈ [10, 9, 13, 32]
    · rw [if_pos g] at h; simp at h
    · rw [if_neg g] at h
      by_cases g2 : a = 92
      · exfalso
        subst g2
        rw [if_pos rfl] at h
        cases v with
        | nil => simp at h
        | cons d v =>
          simp only [List.cons_append, Prod.mk.injEq, List.cons.injEq] at h
          have := (rest_len [10, 9, 13, 32] _ (v ++ 10 :: x) (Nat.le_refl _)).2.2.2 10 (by simp) (by simp)
          rw [h.1.2, h.2] at this
          simp at this; omega
      · rw [if_neg g2] at h
        simp only [Prod.mk.injEq, List.cons.injEq, true_and] at h
        intro c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · exact ⟨g, g2⟩
        · exact bare_back x v (Prod.ext h.1 h.2) c hc
/-- A value that is written after a space and before a newline is the next token, with nothing else read, exactly if it is `Plain`. -/
def ValueLaw : Prop := ∀ v rest : PStr, readToken (32 :: v ++ 10 :: rest) = (some v, rest) ↔ Plain v
theorem valueLaw_proven : ValueLaw := by
  intro v rest
  rw [List.cons_append, token_space 32 (by simp)]
  refine ⟨fun h => ?_, fun h => token_plain v h 10 (by simp) rest⟩
  cases v with
  | nil =>
    rw [List.nil_append, token_space 10 (by simp)] at h
    exact absurd (token_len _ _ _ h).2 (Nat.lt_irrefl _)
  | cons a v =>
    rw [List.cons_append, readToken] at h
    split at h
    · have := (token_len _ _ _ h).1 (by simp)
      simp at this; omega
    · rename_i g
      split at h
      · rename_i g2
        subst g2
        exfalso
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        have e := (rest_len [34] _ (v ++ 10 :: rest) (Nat.le_refl _)).2.2.1 (by rw [h.1, h.2]; simp; omega)
        rw [h.1] at e
        cases v with
        | nil => simp at e
        | cons b v =>
          have h1 := e.2; simp only [List.cons_append, List.cons.injEq] at h1
          exact (e.1 b (by simp)).1 (by rw [← h1.1]; simp)
      · rename_i g2
        simp only [Prod.mk.injEq, Option.some.injEq] at h
        exact ⟨by simp, bare_back rest (a :: v) (Prod.ext h.1 h.2), by simpa using g2⟩
end PyLean.CoreLibs.NetrcMod
