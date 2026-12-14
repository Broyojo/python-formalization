import PyLean.PyGrammar.Lexer.TokPyProps

/-!
`cookie_re` and `blank_re`, `Lib/tokenize.py:40-41`, as declarative matches: what `re` matches
for `^[ \t\f]*#.*?coding[:=][ \t]*([-\w.]+)` and `^[ \t\f]*(?:[#\r\n]|$)` on bytes with
`re.ASCII` (`.` is any byte but `\n`, `\w` is `[a-zA-Z0-9_]`, `.*?` takes the earliest place
where the rest matches, `+` and `*` are greedy), and the theorems that `cookieGroup` and
`pyBlank` compute them.
-/

namespace PyLean.PyGrammar.Lexer.TokPy

open PyLean PyLean.PyGrammar

/-- `[ \t\f]` -/
def isWs3 (c : Nat) : Bool := c == 32 || c == 9 || c == 12
/-- `[ \t]` -/
def isSpTab (c : Nat) : Bool := c == 32 || c == 9

/-- `coding[:=][ \t]*([-\w.]+)` matches at the start of `t`, and the group is `g`: the whole run
of name characters, since `+` is greedy and nothing follows it in the pattern. -/
def CodingAt (t g : List Nat) : Prop :=
  ∃ c sp rest, t = lit "coding" ++ c :: (sp ++ g ++ rest) ∧ (c = 58 ∨ c = 61) ∧
    (∀ x ∈ sp, isSpTab x = true) ∧ g ≠ [] ∧ (∀ x ∈ g, isEncChar x = true) ∧
    (∀ x ∈ rest.head?, isEncChar x = false)

/-- `cookie_re.match(line)` succeeds with `group(1) == g`: leading `[ \t\f]*`, `#`, then the
shortest run `pre` without `\n` after which `CodingAt` holds. -/
def CookieRe (line g : List Nat) : Prop :=
  ∃ ws pre t, line = ws ++ 35 :: (pre ++ t) ∧ (∀ x ∈ ws, isWs3 x = true) ∧ 10 ∉ pre ∧
    CodingAt t g ∧ ∀ p₁ p₂, pre = p₁ ++ p₂ → p₂ ≠ [] → ∀ g', ¬ CodingAt (p₂ ++ t) g'

/-- `blank_re.match(line)` succeeds: `[ \t\f]*`, then `#`, `\r`, `\n` or the end (`$` also
matches before a final `\n`, which the `\n` case covers). -/
def BlankRe (line : List Nat) : Prop :=
  ∃ ws r, line = ws ++ r ∧ (∀ x ∈ ws, isWs3 x = true) ∧
    (r = [] ∨ ∃ c rr, r = c :: rr ∧ (c = 35 ∨ c = 13 ∨ c = 10))

/-! ### List lemmas -/

theorem dropWhile_append_all (p : Nat → Bool) : ∀ (ws r : List Nat), (∀ x ∈ ws, p x = true) →
    (ws ++ r).dropWhile p = r.dropWhile p := by
  intro ws
  induction ws with
  | nil => intro r _; rfl
  | cons a t ih =>
    intro r h
    simp only [List.cons_append, List.dropWhile_cons, h a List.mem_cons_self, if_true]
    exact ih r (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem dropWhile_head (p : Nat → Bool) : ∀ (l : List Nat) (x : Nat) (r : List Nat),
    l.dropWhile p = x :: r → p x = false := by
  intro l
  induction l with
  | nil => intro x r h; simp at h
  | cons a t ih =>
    intro x r h
    simp only [List.dropWhile_cons] at h
    by_cases ha : p a = true
    · rw [if_pos ha] at h; exact ih x r h
    · rw [if_neg ha] at h
      simp only [List.cons.injEq] at h
      rw [← h.1]; simpa using ha

theorem dropWhile_cons_not (p : Nat → Bool) (x : Nat) (r : List Nat) (h : p x = false) :
    (x :: r).dropWhile p = x :: r := by
  simp [List.dropWhile_cons, h]

theorem takeWhile_append_not (p : Nat → Bool) : ∀ (g r : List Nat), (∀ x ∈ g, p x = true) →
    (∀ x ∈ r.head?, p x = false) → (g ++ r).takeWhile p = g := by
  intro g
  induction g with
  | nil =>
    intro r _ hr
    cases r with
    | nil => rfl
    | cons x t => simp [List.takeWhile_cons, hr x rfl]
  | cons a t ih =>
    intro r hg hr
    simp only [List.cons_append, List.takeWhile_cons, hg a List.mem_cons_self, if_true]
    rw [ih r (fun x hx => hg x (List.mem_cons_of_mem _ hx)) hr]

/-- Cutting at `\n` commutes with `drop` up to the cut. -/
theorem tw_drop : ∀ (r : List Nat) (k : Nat), k ≤ (r.takeWhile (· != 10)).length →
    (r.takeWhile (· != 10)).drop k = (r.drop k).takeWhile (· != 10) := by
  intro r
  induction r with
  | nil => intro k _; simp
  | cons a t ih =>
    intro k hk
    by_cases ha : a = 10
    · subst ha
      simp only [List.takeWhile_cons, bne_self_eq_false, Bool.false_eq_true, if_false,
        List.length_nil, Nat.le_zero] at hk ⊢
      subst hk; simp
    · have hb : (a != 10) = true := by simpa using ha
      simp only [List.takeWhile_cons, hb, if_true, List.length_cons] at hk ⊢
      cases k with
      | zero => simp [List.takeWhile_cons, hb]
      | succ k => simp only [List.drop_succ_cons]; exact ih k (by omega)

theorem mem_takeWhile_p (p : Nat → Bool) {x : Nat} : ∀ {l : List Nat}, x ∈ l.takeWhile p → p x = true := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons a t ih =>
    intro h
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, if_true, List.mem_cons] at h
      rcases h with h | h
      · rw [h]; exact ha
      · exact ih h
    · simp [List.takeWhile_cons, ha] at h

theorem enc_not_sp (x : Nat) (h : isEncChar x = true) : (x == 32 || x == 9) = false := by
  cases h1 : x == 32
  · cases h2 : x == 9
    · rfl
    · simp at h2; subst h2; exact absurd h (by decide)
  · simp at h1; subst h1; exact absurd h (by decide)

theorem take_takeWhile (p : Nat → Bool) : ∀ (r : List Nat) (k : Nat), k ≤ (r.takeWhile p).length →
    (r.takeWhile p).take k = r.take k := by
  intro r
  induction r with
  | nil => intro k _; simp
  | cons a t ih =>
    intro k hk
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, if_true, List.length_cons] at hk ⊢
      cases k with
      | zero => rfl
      | succ k => simp only [List.take_succ_cons]; rw [ih k (by omega)]
    · simp only [List.takeWhile_cons, ha, Bool.false_eq_true, if_false, List.length_nil,
        Nat.le_zero] at hk ⊢
      subst hk; rfl

/-! ### `findCoding` -/

/-- One position of `findCoding`. -/
def codingAt (l : List Nat) : Option (List Nat) :=
  if (lit "coding").isPrefixOf l then
    match l.drop 6 with
    | c :: t => if c == 58 || c == 61 then (if (encodingAt t).isEmpty then none else some (encodingAt t))
      else none
    | [] => none
  else none

theorem findCoding_cons (x : Nat) (r : List Nat) :
    findCoding (x :: r) = match codingAt (x :: r) with
      | some g => some g
      | none => findCoding r := by
  rw [findCoding]
  unfold codingAt
  by_cases hp : (lit "coding").isPrefixOf (x :: r) = true
  · simp only [hp, if_true]
    cases List.drop 6 (x :: r) with
    | nil => rfl
    | cons c t =>
      by_cases hc : (c == 58 || c == 61) = true
      · simp only [hc, if_true]
        by_cases hn : (encodingAt t).isEmpty = true
        · simp [hn]
        · simp [hn]
      · simp [hc]
  · simp [hp]

theorem codingAt_nil : codingAt [] = none := rfl

theorem findCoding_iff (g : List Nat) : ∀ l : List Nat, findCoding l = some g ↔
    ∃ k, k < l.length ∧ codingAt (l.drop k) = some g ∧ ∀ j < k, codingAt (l.drop j) = none := by
  intro l
  induction l with
  | nil => simp [findCoding]
  | cons x r ih =>
    rw [findCoding_cons]
    cases hc : codingAt (x :: r) with
    | some g0 =>
      simp only [Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨0, by simp, by simpa using hc, fun j hj => absurd hj (by omega)⟩
      · rintro ⟨k, _, hk, hmin⟩
        cases k with
        | zero => simp only [List.drop_zero, hc, Option.some.injEq] at hk; exact hk
        | succ k =>
          have := hmin 0 (by omega)
          simp only [List.drop_zero, hc] at this
          exact absurd this (by simp)
    | none =>
      dsimp only
      rw [ih]
      constructor
      · rintro ⟨k, hk, hg, hmin⟩
        refine ⟨k + 1, by simp; omega, by simpa using hg, fun j hj => ?_⟩
        cases j with
        | zero => simpa using hc
        | succ j => simpa using hmin j (by omega)
      · rintro ⟨k, hk, hg, hmin⟩
        cases k with
        | zero => simp only [List.drop_zero, hc] at hg; exact absurd hg (by simp)
        | succ k =>
          refine ⟨k, by simp at hk; omega, by simpa using hg, fun j hj => ?_⟩
          simpa using hmin (j + 1) (by omega)

/-! ### Cutting at `\n` does not change one position -/

theorem tw_append_lit (l v : List Nat) (hl : 10 ∉ l) :
    (l ++ v).takeWhile (· != 10) = l ++ v.takeWhile (· != 10) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have ha' : a ≠ 10 := fun h => hl (by rw [h]; exact List.mem_cons_self)
    have ha : (a != 10) = true := by simp [ha']
    simp only [List.cons_append, List.takeWhile_cons, ha, if_true]
    rw [ih (fun h => hl (List.mem_cons_of_mem _ h))]

theorem isSpTab_ne (x : Nat) (h : (x == 32 || x == 9) = true) : (x != 10) = true := by
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> subst h <;> rfl

theorem isEncChar_ne (x : Nat) (h : isEncChar x = true) : (x != 10) = true := by
  cases hx : x == 10 with
  | false => simp [bne, hx]
  | true =>
    simp only [beq_iff_eq] at hx
    subst hx
    exact absurd h (by decide)

theorem dropWhile_tw (p : Nat → Bool) (hp : ∀ x, p x = true → (x != 10) = true) :
    ∀ t : List Nat, (t.takeWhile (· != 10)).dropWhile p = (t.dropWhile p).takeWhile (· != 10) := by
  intro t
  induction t with
  | nil => rfl
  | cons a r ih =>
    by_cases ha : p a = true
    · have hb := hp a ha
      simp only [List.takeWhile_cons, hb, if_true, List.dropWhile_cons, ha]
      exact ih
    · have hpa : p a = false := by simpa using ha
      by_cases hb : (a != 10) = true
      · simp only [List.takeWhile_cons, hb, if_true, List.dropWhile_cons, hpa, Bool.false_eq_true,
          if_false]
      · have hbf : (a != 10) = false := by simpa using hb
        simp only [List.takeWhile_cons, hbf, Bool.false_eq_true, if_false, List.dropWhile_nil,
          List.dropWhile_cons, hpa]

theorem takeWhile_tw (p : Nat → Bool) (hp : ∀ x, p x = true → (x != 10) = true) :
    ∀ t : List Nat, (t.takeWhile (· != 10)).takeWhile p = t.takeWhile p := by
  intro t
  induction t with
  | nil => rfl
  | cons a r ih =>
    by_cases ha : p a = true
    · have hb := hp a ha
      simp only [List.takeWhile_cons, hb, if_true, ha, ih]
    · have hpa : p a = false := by simpa using ha
      by_cases hb : (a != 10) = true
      · simp only [List.takeWhile_cons, hb, if_true, hpa, Bool.false_eq_true, if_false]
      · have hbf : (a != 10) = false := by simpa using hb
        simp only [List.takeWhile_cons, hbf, Bool.false_eq_true, if_false, List.takeWhile_nil, hpa]

theorem encodingAt_tw (t : List Nat) : encodingAt (t.takeWhile (· != 10)) = encodingAt t := by
  unfold encodingAt
  rw [dropWhile_tw _ (fun x h => isSpTab_ne x h), takeWhile_tw _ (fun x h => isEncChar_ne x h)]

theorem coding_no_nl : 10 ∉ lit "coding" := by decide

theorem isPrefixOf_tw (u : List Nat) :
    (lit "coding").isPrefixOf (u.takeWhile (· != 10)) = (lit "coding").isPrefixOf u := by
  cases h : (lit "coding").isPrefixOf u with
  | true =>
    obtain ⟨v, hv⟩ := (isPrefixOf_iff _ _).1 h
    subst hv
    rw [tw_append_lit _ _ coding_no_nl]
    exact (isPrefixOf_iff _ _).2 ⟨_, rfl⟩
  | false =>
    cases h2 : (lit "coding").isPrefixOf (u.takeWhile (· != 10)) with
    | false => rfl
    | true =>
      obtain ⟨v, hv⟩ := (isPrefixOf_iff _ _).1 h2
      have : (lit "coding").isPrefixOf u = true := by
        rw [← List.takeWhile_append_dropWhile (p := (· != 10)) (l := u), hv]
        exact (isPrefixOf_iff _ _).2 ⟨v ++ u.dropWhile (· != 10), by simp [List.append_assoc]⟩
      rw [h] at this; exact absurd this (by simp)

theorem codingAt_tw (u : List Nat) : codingAt (u.takeWhile (· != 10)) = codingAt u := by
  unfold codingAt
  rw [isPrefixOf_tw]
  cases h : (lit "coding").isPrefixOf u with
  | false => rfl
  | true =>
    simp only [if_true]
    obtain ⟨v, hv⟩ := (isPrefixOf_iff _ _).1 h
    subst hv
    rw [tw_append_lit _ _ coding_no_nl]
    have e1 : (lit "coding" ++ v.takeWhile (· != 10)).drop 6 = v.takeWhile (· != 10) := by
      simp [lit]
    have e2 : (lit "coding" ++ v).drop 6 = v := by simp [lit]
    rw [e1, e2]
    cases v with
    | nil => rfl
    | cons c t =>
      by_cases hc : (c != 10) = true
      · simp only [List.takeWhile_cons, hc, if_true]
        rw [encodingAt_tw]
      · have hc10 : c = 10 := by simpa using hc
        subst hc10
        simp [List.takeWhile_cons]

/-! ### `cookieGroup` computes `CookieRe` -/

theorem encodingAt_iff (t g : List Nat) :
    (encodingAt t = g ∧ g ≠ []) ↔
      ∃ sp rest, t = sp ++ g ++ rest ∧ (∀ x ∈ sp, isSpTab x = true) ∧ g ≠ [] ∧
        (∀ x ∈ g, isEncChar x = true) ∧ (∀ x ∈ rest.head?, isEncChar x = false) := by
  unfold encodingAt
  constructor
  · rintro ⟨h, hg⟩
    let p : Nat → Bool := fun c => c == 32 || c == 9
    refine ⟨t.takeWhile p, (t.dropWhile p).dropWhile isEncChar, ?_, ?_, hg, ?_, ?_⟩
    · rw [← h, List.append_assoc, List.takeWhile_append_dropWhile, List.takeWhile_append_dropWhile]
    · intro x hx
      have := mem_takeWhile_p _ hx
      simpa [isSpTab, p] using this
    · intro x hx
      rw [← h] at hx
      exact mem_takeWhile_p _ hx
    · intro x hx
      cases hd : (t.dropWhile p).dropWhile isEncChar with
      | nil => simp [hd] at hx
      | cons y r =>
        simp only [hd, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact dropWhile_head _ _ _ _ hd
  · rintro ⟨sp, rest, ht, hsp, hg, he, hr⟩
    refine ⟨?_, hg⟩
    subst ht
    rw [List.append_assoc, dropWhile_append_all _ sp _ (fun x hx => by simpa [isSpTab] using hsp x hx)]
    obtain ⟨a, g', rfl⟩ : ∃ a g', g = a :: g' := by
      cases g with
      | nil => exact absurd rfl hg
      | cons a g' => exact ⟨a, g', rfl⟩
    have hna : (a == 32 || a == 9) = false := enc_not_sp a (he a List.mem_cons_self)
    rw [List.cons_append, dropWhile_cons_not _ _ _ hna, ← List.cons_append]
    exact takeWhile_append_not _ _ _ he hr

theorem codingAt_iff (t g : List Nat) : codingAt t = some g ↔ CodingAt t g := by
  unfold codingAt CodingAt
  constructor
  · intro h
    cases hp : (lit "coding").isPrefixOf t with
    | false => rw [hp] at h; simp at h
    | true =>
      rw [if_pos hp] at h
      obtain ⟨v, rfl⟩ := (isPrefixOf_iff _ _).1 hp
      have e2 : (lit "coding" ++ v).drop 6 = v := by simp [lit]
      rw [e2] at h
      cases v with
      | nil => simp at h
      | cons c t' =>
        dsimp only at h
        by_cases hc : (c == 58 || c == 61) = true
        · rw [if_pos hc] at h
          by_cases hn : (encodingAt t').isEmpty = true
          · rw [if_pos hn] at h; simp at h
          · rw [if_neg hn] at h
            simp only [Option.some.injEq] at h
            have hg : g ≠ [] := by rw [← h]; simpa using hn
            obtain ⟨sp, rest, h1, h2, _, h4, h5⟩ := (encodingAt_iff t' g).1 ⟨h, hg⟩
            refine ⟨c, sp, rest, by rw [h1], ?_, h2, hg, h4, h5⟩
            simpa using hc
        · rw [if_neg hc] at h; simp at h
  · rintro ⟨c, sp, rest, ht, hc, hsp, hg, he, hr⟩
    subst ht
    have hp : (lit "coding").isPrefixOf (lit "coding" ++ c :: (sp ++ g ++ rest)) = true :=
      (isPrefixOf_iff _ _).2 ⟨_, rfl⟩
    rw [if_pos hp]
    have e2 : (lit "coding" ++ c :: (sp ++ g ++ rest)).drop 6 = c :: (sp ++ g ++ rest) := by simp [lit]
    rw [e2]
    dsimp only
    have hcb : (c == 58 || c == 61) = true := by rcases hc with h | h <;> simp [h]
    rw [if_pos hcb]
    have := (encodingAt_iff (sp ++ g ++ rest) g).2 ⟨sp, rest, rfl, hsp, hg, he, hr⟩
    rw [this.1]
    have : g.isEmpty = false := by simpa using hg
    simp [this]

theorem isWs3_hash : isWs3 35 = false := rfl

theorem cookieGroup_iff (line g : List Nat) : cookieGroup line = some g ↔ CookieRe line g := by
  unfold cookieGroup CookieRe
  let p : Nat → Bool := fun c => c == 32 || c == 9 || c == 12
  have hpw : ∀ x, p x = isWs3 x := fun _ => rfl
  constructor
  · intro h
    split at h
    · next r hr =>
      obtain ⟨k, hk, hg, hmin⟩ := (findCoding_iff g _).1 h
      have hd := tw_drop r k (by omega)
      rw [hd, codingAt_tw] at hg
      refine ⟨line.takeWhile p, r.take k, r.drop k, ?_, ?_, ?_, (codingAt_iff _ _).1 hg, ?_⟩
      · rw [List.take_append_drop]
        rw [← hr]
        exact (List.takeWhile_append_dropWhile).symm
      · intro x hx
        rw [← hpw]
        exact mem_takeWhile_p _ hx
      · intro h10
        have hpre : r.take k = (r.takeWhile (· != 10)).take k :=
          (take_takeWhile _ r k (by omega)).symm
        rw [hpre] at h10
        have := mem_takeWhile_p _ (List.mem_of_mem_take h10)
        simp at this
      · intro p₁ p₂ hpre hp₂ g' hc
        have hj : p₁.length < k := by
          have := congrArg List.length hpre
          simp only [List.length_append, List.length_take] at this
          have : p₂.length ≠ 0 := by simpa using hp₂
          omega
        have := hmin p₁.length hj
        rw [tw_drop r p₁.length (by omega), codingAt_tw] at this
        have hdrop : r.drop p₁.length = p₂ ++ r.drop k := by
          have : r = p₁ ++ p₂ ++ r.drop k := by rw [← hpre, List.take_append_drop]
          conv => lhs; rw [this]
          simp
        rw [hdrop, (codingAt_iff _ g').2 hc] at this
        exact absurd this (by simp)
    · simp at h
  · rintro ⟨ws, pre, t, hl, hws, h10, hc, hmin⟩
    have hd : line.dropWhile p = 35 :: (pre ++ t) := by
      rw [hl, dropWhile_append_all _ _ _ (fun x hx => by rw [hpw]; exact hws x hx)]
      exact dropWhile_cons_not _ _ _ rfl
    simp only [p] at hd
    rw [hd]
    show findCoding ((pre ++ t).takeWhile (· != 10)) = some g
    rw [findCoding_iff]
    obtain ⟨c, sp, rest, ht, _, _, _, _, _⟩ := hc
    have hlen : pre.length < ((pre ++ t).takeWhile (· != 10)).length := by
      rw [tw_append_lit _ _ h10, ht]
      simp [lit, List.takeWhile_cons]
    refine ⟨pre.length, hlen, ?_, ?_⟩
    · rw [tw_drop _ _ (by omega), codingAt_tw]
      simp only [List.drop_left]
      exact (codingAt_iff _ _).2 ⟨c, sp, rest, ht, by assumption, by assumption, by assumption,
        by assumption, by assumption⟩
    · intro j hj
      rw [tw_drop _ _ (by omega), codingAt_tw]
      cases hcj : codingAt ((pre ++ t).drop j) with
      | none => rfl
      | some g' =>
        exfalso
        have hdrop : (pre ++ t).drop j = pre.drop j ++ t := List.drop_append_of_le_length (by omega)
        rw [hdrop] at hcj
        refine hmin (pre.take j) (pre.drop j) (List.take_append_drop _ _).symm ?_ g'
          ((codingAt_iff _ _).1 hcj)
        simp; omega

/-! ### `pyBlank` computes `BlankRe` -/

theorem pyBlank_iff (line : List Nat) : pyBlank line = true ↔ BlankRe line := by
  unfold pyBlank BlankRe
  let p : Nat → Bool := fun c => c == 32 || c == 9 || c == 12
  constructor
  · intro h
    refine ⟨line.takeWhile p, line.dropWhile p, List.takeWhile_append_dropWhile.symm,
      fun x hx => mem_takeWhile_p _ hx, ?_⟩
    simp only [p] at h ⊢
    split at h
    · next hd => exact Or.inl hd
    · next c r hd =>
      refine Or.inr ⟨c, r, hd, ?_⟩
      simpa [Bool.or_eq_true, beq_iff_eq, or_assoc] using h
  · rintro ⟨ws, r, rfl, hws, hr⟩
    rw [dropWhile_append_all (fun c => c == 32 || c == 9 || c == 12) ws r hws]
    rcases hr with rfl | ⟨c, rr, rfl, hc⟩
    · rfl
    · have hcp : p c = false := by
        rcases hc with h | h | h <;> subst h <;> rfl
      simp only [p] at hcp
      rw [dropWhile_cons_not _ _ _ hcp]
      dsimp only
      rcases hc with h | h | h <;> subst h <;> rfl

end PyLean.PyGrammar.Lexer.TokPy
