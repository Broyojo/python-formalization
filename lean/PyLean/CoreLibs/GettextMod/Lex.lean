import PyLean.CoreLibs.GettextMod.Gram

/-! The tokens of a plural expression, stated without the pattern: `Lex word s t`. -/

namespace PyLean.CoreLibs.GettextMod

open PyLean

/-- `\w` for ASCII characters: letters, digits and the underscore. -/
def Word (word : Nat → Bool) : Prop :=
  ∀ c, c < 128 → word c = (isDigit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95)
/-- No word character comes next. -/
def Ends (word : Nat → Bool) (s : Str) : Prop := ∀ c, s.head? = some c → word c = false

/-- Spaces and tabs are skipped. A number is a whole word of ASCII digits, `n` a whole word. An operator or bracket is taken with its `=` if there
is one. All else is invalid and the end: a whole word, or one character. -/
inductive Lex (word : Nat → Bool) : Str → List Tok → Prop
  | done : Lex word [] [.eof]
  | space {c s t} : c = 32 ∨ c = 9 → Lex word s t → Lex word (c :: s) t
  | num {d s t} : d ≠ [] → (∀ c ∈ d, isDigit c = true) → Ends word s → Lex word s t → Lex word (d ++ s) (.num d :: t)
  | n {s t} : Ends word s → Lex word s t → Lex word (110 :: s) (.n :: t)
  | symbol {y s t k} : (y, k) ∈ symbols → (y = cs "<" ∨ y = cs ">" ∨ y = cs "!" → s.head? ≠ some 61) → Lex word s t → Lex word (y ++ s) (k :: t)
  | word {v s} : v ≠ [] → (∀ c ∈ v, word c = true) → Ends word s → (∃ c ∈ v, isDigit c = false) → v ≠ [110] → Lex word (v ++ s) [.bad v]
  | char {c s} : word c = false → c ≠ 32 → c ≠ 9 → (∀ y k, (y, k) ∈ symbols → ¬ y <+: c :: s) → Lex word (c :: s) [.bad [c]]

def sp (c : Nat) : Bool := c = 32 || c = 9

theorem run_append {f : Nat → Bool} {d s : Str} (h : ∀ c ∈ d, f c = true) (hs : ∀ c, s.head? = some c → f c = false) :
    (d ++ s).takeWhile f = d ∧ (d ++ s).dropWhile f = s := by
  induction d with
  | nil => cases s with
    | nil => exact ⟨rfl, rfl⟩
    | cons c s => simp [hs c rfl]
  | cons c d ih =>
    have := ih fun c h' => h c (by simp [h'])
    simp [h c (by simp), this]
theorem run_split (f : Nat → Bool) (s : Str) : s = s.takeWhile f ++ s.dropWhile f ∧ (∀ c ∈ s.takeWhile f, f c = true) ∧
    ∀ c, (s.dropWhile f).head? = some c → f c = false := by
  refine ⟨List.takeWhile_append_dropWhile.symm, ?_, ?_⟩
  · induction s with
    | nil => simp
    | cons c s ih =>
      intro x hx
      by_cases h : f c = true
      · simp only [List.takeWhile_cons, h, if_true, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h
        · exact ih x hx
      · simp [h] at hx
  · induction s with
    | nil => simp
    | cons c s ih =>
      intro x hx
      by_cases h : f c = true
      · simp only [List.dropWhile_cons, h, if_true] at hx; exact ih x hx
      · simp [h] at hx; subst hx; simpa using h

section
variable {word : Nat → Bool}

def endsB (word : Nat → Bool) (l : Str) : Bool := match l with | [] => true | c :: _ => !word c
theorem endsB_iff (l : Str) : endsB word l = true ↔ Ends word l := by
  cases l <;> simp [endsB, Ends]

theorem step_eq (s : Str) : step word s =
    if s.takeWhile sp ≠ [] then (s.dropWhile sp, none)
    else if s.takeWhile isDigit ≠ [] ∧ endsB word (s.dropWhile isDigit) then (s.dropWhile isDigit, some (.num (s.takeWhile isDigit)))
    else if s.head? = some 110 ∧ endsB word s.tail then (s.tail, some .n)
    else match symbol s symbols with
      | some (t, k) => (s.drop t.length, some k)
      | none => if s.takeWhile word ≠ [] then (s.dropWhile word, some (.bad (s.takeWhile word))) else (s.tail, some (.bad (s.take 1))) := rfl

theorem symbol_some {s : Str} : ∀ {l : List (Str × Tok)} {y k}, symbol s l = some (y, k) → (y, k) ∈ l ∧ ∃ u, s = y ++ u
  | [], _, _, h => by cases h
  | (t, k') :: l, y, k, h => by
    unfold symbol at h
    by_cases c : s.take t.length = t
    · rw [ite_eq_left c] at h; cases h
      exact ⟨.head _, s.drop t.length, by conv => lhs; rw [← List.take_append_drop t.length s, c]⟩
    · rw [ite_eq_right c] at h
      have := symbol_some h
      exact ⟨.tail _ this.1, this.2⟩
theorem symbol_none {s : Str} : ∀ {l : List (Str × Tok)}, symbol s l = none ↔ ∀ y k, (y, k) ∈ l → ¬ y <+: s
  | [] => by simp [symbol]
  | (t, k') :: l => by
    unfold symbol
    by_cases c : s.take t.length = t
    · rw [ite_eq_left c]
      simp only [reduceCtorEq, false_iff]
      exact fun h => h t k' (.head _) (List.prefix_iff_eq_take.2 c.symm)
    · rw [ite_eq_right c, symbol_none]
      constructor
      · rintro h y k (_ | _) hp
        · exact c (List.prefix_iff_eq_take.1 hp).symm
        · exact h y k (by assumption) hp
      · exact fun h y k hm => h y k (.tail _ hm)

/-- The first characters of the operators and brackets. -/
def symbolChars : List Nat := [40, 41, 45, 42, 47, 37, 43, 63, 58, 62, 60, 33, 61, 38, 124]
theorem symbols_heads : ∀ p ∈ symbols, ∃ c u, p.1 = c :: u ∧ c ∈ symbolChars := by
  have : symbols.all (fun p => match p.1 with | c :: _ => symbolChars.contains c | [] => false) = true := by decide +kernel
  intro p hp
  have := List.all_eq_true.1 this p hp
  rcases h : p.1 with _ | ⟨c, u⟩
  · rw [h] at this; cases this
  · rw [h] at this; exact ⟨c, u, rfl, by simpa using this⟩
theorem symbolChars_word (hw : Word word) : ∀ c ∈ symbolChars, word c = false ∧ sp c = false ∧ isDigit c = false ∧ c ≠ 110 := by
  have : symbolChars.all (fun c => c < 128 && !(isDigit c || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) || c == 95) && !sp c && !isDigit c && c != 110) = true := by
    decide +kernel
  intro c hc
  have := List.all_eq_true.1 this c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_iff_ne] at this
  exact ⟨by rw [hw c this.1.1.1.1]; exact this.1.1.1.2, this.1.1.2, this.1.2, this.2⟩

theorem digit_word (hw : Word word) {c : Nat} (h : isDigit c = true) : word c = true := by
  have : c < 128 := by simp [isDigit] at h; omega
  rw [hw c this, h]; rfl
theorem sp_word (hw : Word word) {c : Nat} (h : sp c = true) : word c = false := by
  simp [sp] at h; rcases h with rfl | rfl <;> (rw [hw _ (by decide)]; decide)

/-- The symbol that the pattern finds is the one of `Lex`. -/
theorem symbol_found {y s : Str} {k : Tok} (h : (y, k) ∈ symbols) (h1 : y = cs "<" ∨ y = cs ">" ∨ y = cs "!" → s.head? ≠ some 61) :
    symbol (y ++ s) symbols = some (y, k) := by
  have e : symbols = [([40], .lp), ([41], .rp), ([45], .op .sub), ([42], .op .mul), ([47], .op .div), ([37], .op .mod),
    ([43], .op .add), ([63], .quest), ([58], .colon), ([62, 61], .op .ge), ([62], .op .gt), ([60, 61], .op .le), ([60], .op .lt),
    ([33, 61], .op .ne), ([33], .bang), ([61, 61], .op .eq), ([38, 38], .op .and), ([124, 124], .op .or)] := by decide +kernel
  have e2 : cs "<" = [60] ∧ cs ">" = [62] ∧ cs "!" = [33] := by decide +kernel
  rw [e2.1, e2.2.1, e2.2.2] at h1
  rw [e] at h ⊢
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
    first
    | (simp [symbol]; done)
    | (have h1 := h1 (by simp)
       cases s <;> simp_all [symbol])

theorem tokens_nil (n : Nat) : tokens word n [] = [.eof] := by cases n <;> rfl
theorem tokens_step {n : Nat} {c : Nat} {s : Str} : tokens word (n + 1) (c :: s) = match step word (c :: s) with
    | (l, none) => tokens word n l
    | (_, some (.bad v)) => [.bad v]
    | (l, some t) => t :: tokens word n l := rfl

theorem not_sp {c : Nat} {s : Str} (h : sp c = false) : (c :: s).takeWhile sp = [] := by simp [h]

theorem step_sp {c : Nat} {s : Str} (h : sp c = true) : step word (c :: s) = (s.dropWhile sp, none) := by
  rw [step_eq, ite_eq_left (by simp [h])]; simp [h]
theorem step_num (hw : Word word) {d s : Str} (h0 : d ≠ []) (h1 : ∀ c ∈ d, isDigit c = true) (h2 : Ends word s) : step word (d ++ s) = (s, some (.num d)) := by
  have hs : ∀ c, s.head? = some c → isDigit c = false := fun c h => by
    cases h' : isDigit c with | false => rfl | true => rw [← h2 c h, digit_word hw h']
  obtain ⟨r1, r2⟩ := run_append h1 hs
  obtain ⟨c, d', rfl⟩ := List.exists_cons_of_ne_nil h0
  have : sp c = false := by cases h : sp c with | false => rfl | true => have := sp_word hw h; rw [digit_word hw (h1 c (by simp))] at this; cases this
  rw [step_eq, r1, r2, ite_eq_right (by rw [List.cons_append, not_sp this]; exact fun h => h rfl), ite_eq_left ⟨h0, (endsB_iff s).2 h2⟩]
theorem step_n {s : Str} (h : Ends word s) : step word (110 :: s) = (s, some .n) := by
  rw [step_eq, ite_eq_right (by simp [sp]), ite_eq_right (by simp [isDigit]), ite_eq_left ⟨rfl, (endsB_iff _).2 h⟩]; rfl
theorem step_symbol (hw : Word word) {y s : Str} {k : Tok} (h : (y, k) ∈ symbols) (h1 : y = cs "<" ∨ y = cs ">" ∨ y = cs "!" → s.head? ≠ some 61) :
    step word (y ++ s) = (s, some k) := by
  obtain ⟨c, u, e, hc⟩ := symbols_heads _ h
  obtain ⟨_, h3, h4, h5⟩ := symbolChars_word hw c hc
  have found := symbol_found h h1
  simp only at e
  subst e
  rw [step_eq, ite_eq_right (by simp [h3]), ite_eq_right (by simp [h4]), ite_eq_right (by simp [h5]), found]
  simp
theorem step_char {c : Nat} {s : Str} (h1 : word c = false) (hd : isDigit c = false) (hn : c ≠ 110) (h2 : sp c = false)
    (h3 : ∀ y k, (y, k) ∈ symbols → ¬ y <+: c :: s) : step word (c :: s) = (s, some (.bad [c])) := by
  rw [step_eq, ite_eq_right (by simp [h2]), ite_eq_right (by simp [hd]), ite_eq_right (by simp [hn]), symbol_none.2 h3]
  simp [h1]
theorem step_word (hw : Word word) {v s : Str} (h0 : v ≠ []) (h1 : ∀ c ∈ v, word c = true) (h2 : Ends word s) (h3 : ∃ c ∈ v, isDigit c = false)
    (h4 : v ≠ [110]) : step word (v ++ s) = (s, some (.bad v)) := by
  obtain ⟨r1, r2⟩ := run_append h1 h2
  obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil h0
  have wc := h1 c (by simp)
  have hs : sp c = false := by cases h : sp c with | false => rfl | true => have := sp_word hw h; rw [wc] at this; cases this
  have hn : symbol (c :: u ++ s) symbols = none := symbol_none.2 fun y k hm hp => by
    obtain ⟨c', u', e, hc⟩ := symbols_heads _ hm
    simp only at e
    subst e
    have := (List.cons_prefix_cons.1 hp).1
    subst this
    have := (symbolChars_word hw _ hc).1
    rw [wc] at this; cases this
  have nd : endsB word ((c :: u ++ s).dropWhile isDigit) = false := by
    obtain ⟨x, hx, dx⟩ := h3
    have : ∀ l : Str, x ∈ l → (∀ c ∈ l, word c = true) → endsB word ((l ++ s).dropWhile isDigit) = false := by
      intro l
      induction l with
      | nil => intro h; cases h
      | cons a l ih =>
        intro hx hl
        by_cases da : isDigit a = true
        · rcases List.mem_cons.1 hx with rfl | hx
          · rw [dx] at da; cases da
          · simp only [List.cons_append, List.dropWhile_cons, da, if_true]
            exact ih hx fun c h => hl c (by simp [h])
        · simp only [List.cons_append, List.dropWhile_cons, da]
          simp [endsB, hl a (by simp)]
    exact this _ hx h1
  rw [step_eq, ite_eq_right (by simp [hs]), ite_eq_right (by rw [nd]; simp), ite_eq_right, hn]
  · dsimp only; rw [r1, r2, ite_eq_left h0]
  · rintro ⟨h, h'⟩
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h
    subst h
    cases u with
    | nil => exact h4 rfl
    | cons a u => simp [endsB, h1 a (by simp)] at h'

theorem lex_tokens (hw : Word word) : ∀ (n : Nat) (s : Str), s.length ≤ n → Lex word s (tokens word n s)
  | n, [], _ => by rw [tokens_nil]; exact .done
  | 0, _ :: _, h => absurd h (by simp)
  | n + 1, c :: s, h => by
    have h : s.length ≤ n := by simpa using h
    rw [tokens_step]
    by_cases a1 : sp c = true
    · rw [step_sp a1]
      have hr := run_split sp s
      have := lex_tokens hw n (s.dropWhile sp) (by have := (List.dropWhile_suffix (l := s) sp).length_le; omega)
      refine .space (by simpa [sp] using a1) ?_
      conv => lhs; rw [hr.1]
      have hr := hr.2.1
      generalize s.takeWhile sp = l at hr
      induction l with
      | nil => exact this
      | cons a l ih => exact .space (by simpa [sp] using hr a (by simp)) (ih fun c h => hr c (by simp [h]))
    have a1 : sp c = false := by simpa using a1
    by_cases a2 : word c = true
    · -- a word
      obtain ⟨e, r1, r2⟩ := run_split word (c :: s)
      have nz : (c :: s).takeWhile word ≠ [] := by simp [a2]
      generalize (c :: s).takeWhile word = v at e r1 nz
      generalize (c :: s).dropWhile word = u at e r2
      have len : u.length ≤ n := by
        have := congrArg List.length e
        have : 0 < v.length := List.length_pos_iff.2 nz
        simp at *; omega
      rw [e]
      by_cases a3 : ∀ x ∈ v, isDigit x = true
      · rw [step_num hw nz a3 r2]; exact .num nz a3 r2 (lex_tokens hw n u len)
      by_cases a4 : v = [110]
      · subst a4
        rw [List.singleton_append, step_n r2]; exact .n r2 (lex_tokens hw n u len)
      have a3 : ∃ x ∈ v, isDigit x = false := by simpa using a3
      rw [step_word hw nz r1 r2 a3 a4]; exact .word nz r1 r2 a3 a4
    · have a2 : word c = false := by simpa using a2
      cases a3 : symbol (c :: s) symbols with
      | none =>
        have hd : isDigit c = false := by cases h : isDigit c with | false => rfl | true => rw [digit_word hw h] at a2; cases a2
        have hn : c ≠ 110 := by rintro rfl; rw [hw 110 (by decide)] at a2; revert a2; decide
        rw [step_char a2 hd hn a1 (symbol_none.1 a3)]
        exact .char a2 (by rintro rfl; cases a1) (by rintro rfl; cases a1) (symbol_none.1 a3)
      | some p =>
        obtain ⟨y, k⟩ := p
        obtain ⟨hm, u, e⟩ := symbol_some a3
        rw [e] at a3 ⊢
        have cond : y = cs "<" ∨ y = cs ">" ∨ y = cs "!" → u.head? ≠ some 61 := by
          intro hy hu
          cases u with
          | nil => cases hu
          | cons a u =>
            simp only [List.head?_cons, Option.some.injEq] at hu
            subst hu
            have x1 : cs "<" ++ 61 :: u = cs "<=" ++ u := rfl
            have x2 : cs ">" ++ 61 :: u = cs ">=" ++ u := rfl
            have x3 : cs "!" ++ 61 :: u = cs "!=" ++ u := rfl
            rcases hy with rfl | rfl | rfl
            · rw [x1, symbol_found (k := .op .le) (by decide +kernel) (fun h => absurd h (by decide +kernel))] at a3; exact absurd (Prod.mk.inj (Option.some.inj a3)).1 (by decide +kernel)
            · rw [x2, symbol_found (k := .op .ge) (by decide +kernel) (fun h => absurd h (by decide +kernel))] at a3; exact absurd (Prod.mk.inj (Option.some.inj a3)).1 (by decide +kernel)
            · rw [x3, symbol_found (k := .op .ne) (by decide +kernel) (fun h => absurd h (by decide +kernel))] at a3; exact absurd (Prod.mk.inj (Option.some.inj a3)).1 (by decide +kernel)
        rw [step_symbol hw hm cond]
        have len : u.length ≤ n := by
          obtain ⟨c', u', e', _⟩ := symbols_heads _ hm
          simp only at e'
          have := congrArg List.length e
          rw [e'] at this; simp at this; omega
        have := Lex.symbol hm cond (lex_tokens hw n u len)
        have nb : ∀ p ∈ symbols, ∀ v, p.2 ≠ .bad v := by
          have : symbols.all (fun p => match p.2 with | .bad _ => false | _ => true) = true := by decide +kernel
          intro p hp v e
          have := List.all_eq_true.1 this p hp
          rw [e] at this; cases this
        have nb := nb _ hm
        cases k <;> first | exact this | exact absurd rfl (nb _)
termination_by n => n

theorem tokens_lex (hw : Word word) {s : Str} {t : List Tok} (h : Lex word s t) : ∀ n, s.length ≤ n → tokens word n s = t := by
  induction h with
  | done => exact fun n _ => tokens_nil n
  | @space c s t hc h ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hn : s.length ≤ n := by simpa using hn
    have hc : sp c = true := by simpa [sp] using hc
    rw [tokens_step, step_sp hc]
    show tokens word n (s.dropWhile sp) = t
    cases s with
    | nil => exact ih n hn
    | cons a s =>
      by_cases ha : sp a = true
      · have := ih (n + 1) (by omega)
        rw [tokens_step, step_sp ha] at this
        simpa [ha] using this
      · simp only [List.dropWhile_cons, ha]; exact ih n hn
  | @num d s t h0 h1 h2 h ih =>
    intro n hn
    obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil h0
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have st := step_num hw h0 h1 h2
    rw [List.cons_append] at st ⊢
    rw [tokens_step, st]
    show _ :: tokens word n s = _
    rw [ih n (by simp at hn; omega)]
  | @n s t h1 h ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [tokens_step, step_n h1]
    show _ :: tokens word n s = _
    rw [ih n (by simp at hn; omega)]
  | @symbol y s t k hm h1 h ih =>
    intro n hn
    obtain ⟨c, u, e, _⟩ := symbols_heads _ hm
    simp only at e
    subst e
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have st := step_symbol hw hm h1
    rw [List.cons_append] at st ⊢
    rw [tokens_step, st]
    have := ih n (by simp at hn; omega)
    rw [← this]
    have e : symbols.all (fun p => match p.2 with | .bad _ => false | _ => true) = true := by decide +kernel
    have := List.all_eq_true.1 e _ hm
    cases k <;> first | rfl | cases this
  | @word v s h0 h1 h2 h3 h4 =>
    intro n hn
    obtain ⟨c, u, rfl⟩ := List.exists_cons_of_ne_nil h0
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have st := step_word hw h0 h1 h2 h3 h4
    rw [List.cons_append] at st ⊢
    rw [tokens_step, st]
  | @char c s h1 h2 h3 h4 =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have hd : isDigit c = false := by cases h : isDigit c with | false => rfl | true => rw [digit_word hw h] at h1; cases h1
    have hn : c ≠ 110 := by rintro rfl; rw [hw 110 (by decide)] at h1; revert h1; decide
    rw [tokens_step, step_char h1 hd hn (by simp [sp, h2, h3]) h4]

/-- `_tokenize` gives these tokens and no others. -/
theorem lex_iff (hw : Word word) (s : Str) (t : List Tok) : Lex word s t ↔ t = tokenize word s :=
  ⟨fun h => (tokens_lex hw h _ (Nat.le_refl _)).symm, fun h => h ▸ lex_tokens hw _ _ (Nat.le_refl _)⟩

end
end PyLean.CoreLibs.GettextMod
