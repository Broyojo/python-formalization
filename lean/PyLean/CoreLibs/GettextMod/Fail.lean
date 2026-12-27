import PyLean.CoreLibs.GettextMod.Complete

/-! The exact outcome of `_parse`: each token list is an expression and what follows, or stuck at one place, and never both. -/

namespace PyLean.CoreLibs.GettextMod

open PyLean

/-- What the parser does with the tokens `t` and then `x`, if that is stuck. -/
def Refuses (l : Nat) (t : List Tok) (x : Tok) (e : PyExc) : Prop :=
  (∀ p : Int, Prio p → p.toNat ≤ l → ∀ rest, Ended (x :: rest) → ∃ D0, ∀ D, D0 ≤ D → parse (D + 1) p (t ++ x :: rest) = .error e) ∧
  (l = 7 → ∀ rest, Ended (x :: rest) → ∃ D0, ∀ D, D0 ≤ D → ∀ k, operand (parse D (-1)) (List.replicate k .bang ++ (t ++ x :: rest)) = .error e)

theorem refuses_seven {t : List Tok} {x : Tok} {e : PyExc}
    (h : ∀ rest, Ended (x :: rest) → ∃ D0, ∀ D, D0 ≤ D → ∀ k, operand (parse D (-1)) (List.replicate k .bang ++ (t ++ x :: rest)) = .error e) :
    Refuses 7 t x e := by
  refine ⟨fun p _ _ rest he => ?_, fun _ => h⟩
  obtain ⟨D0, h⟩ := h rest he
  exact ⟨D0, fun D hD => by rw [parse_eq]; rw [show operand (parse D (-1)) (t ++ x :: rest) = .error e from h D hD 0]⟩

theorem refuses_up {l : Nat} {t : List Tok} {x : Tok} {e : PyExc} (hl : l < 7) (h : Refuses (l + 1) t x e) : Refuses l t x e :=
  ⟨fun p hp hpl => h.1 p hp (by omega), fun h => by omega⟩

theorem refuses_right {o : Op} {t u : List Tok} {a : Ex} {x : Tok} {e : PyExc} (ha : Takes o.level t a) (h : Refuses (o.level + 1) u x e) :
    Refuses o.level (t ++ .op o :: u) x e := by
  have lv := o.level_pos
  refine ⟨fun p hp hpl rest he => ?_, fun h => by omega⟩
  obtain ⟨_, _, D1, a4⟩ := ha.1 lv.1 p hp (by omega) (.op o) (u ++ x :: rest) (ended_append (ts := .op o :: u) he) nofun
    (fun _ h => by cases h; exact Nat.le_refl _)
  have hp' : Prio ((o.level + 1 : Nat) : Int) := by unfold Prio; omega
  obtain ⟨D2, b4⟩ := h.1 _ hp' (by omega) rest he
  refine ⟨max D1 (D2 + 1), fun D hD => ?_⟩
  rw [List.append_assoc, List.cons_append, a4 D (by omega)]
  have q : parse D (o.level + 1) (u ++ x :: rest) = .error e := by
    obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    exact b4 D (by omega)
  unfold after
  rw [loop_op _ (by omega), q]

/-- After `c ?`. -/
theorem quest_step {t : List Tok} {c : Ex} (h : Takes 1 t c) {p : Int} (hp : Prio p) (hp0 : p.toNat ≤ 0) {l : List Tok} (he : Ended l) :
    ∃ D0, ∀ D, D0 ≤ D → parse (D + 1) p (t ++ .quest :: l) = finish (parse D) p c.text c.lev .quest l := by
  have e1 : Ended (.quest :: l) := ended_append (ts := [.quest]) he
  obtain ⟨_, _, D1, a4⟩ := h.1 (by omega) p hp (by omega) .quest _ e1 nofun nofun
  refine ⟨D1, fun D hD => ?_⟩
  rw [a4 D hD]
  unfold after
  rw [loop_stop (t := .quest) _ nofun]

theorem refuses_yes {t u : List Tok} {c : Ex} {x : Tok} {e : PyExc} (hc : Takes 1 t c) (h : Refuses 0 u x e) : Refuses 0 (t ++ .quest :: u) x e := by
  refine ⟨fun p hp hpl rest he => ?_, fun h => by omega⟩
  obtain ⟨D1, a⟩ := quest_step hc hp hpl (l := u ++ x :: rest) (ended_append he)
  obtain ⟨D2, b⟩ := h.1 0 (.inr (.inl rfl)) (by decide) rest he
  refine ⟨max D1 (D2 + 1), fun D hD => ?_⟩
  rw [List.append_assoc, List.cons_append, a D (by omega), finish_quest _ (by omega)]
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  rw [b D (by omega)]

theorem refuses_no {t u v : List Tok} {c a : Ex} {x : Tok} {e : PyExc} (hc : Takes 1 t c) (ha : Takes 0 u a) (h : Refuses 0 v x e) :
    Refuses 0 (t ++ .quest :: u ++ .colon :: v) x e := by
  refine ⟨fun p hp hpl rest he => ?_, fun h => by omega⟩
  have e2 : Ended (.colon :: (v ++ x :: rest)) := ended_append (ts := .colon :: v) he
  obtain ⟨D1, a1⟩ := quest_step hc hp hpl (l := u ++ .colon :: (v ++ x :: rest)) (ended_append e2)
  obtain ⟨D2, b⟩ := ha.2.1 rfl 0 (.inr rfl) .colon _ e2 nofun id
  obtain ⟨D3, d⟩ := h.1 (-1) (.inl rfl) (by decide) rest he
  refine ⟨max D1 (max D2 (D3 + 1)), fun D hD => ?_⟩
  rw [show t ++ .quest :: u ++ .colon :: v ++ x :: rest = t ++ .quest :: (u ++ .colon :: (v ++ x :: rest)) by simp, a1 D (by omega),
    finish_quest _ (by omega), b D (by omega)]
  dsimp only
  obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
  rw [ite_eq_right (fun h => h rfl), d D (by omega)]

theorem replicate_bang (k m : Nat) (l : List Tok) : List.replicate k Tok.bang ++ (List.replicate m .bang ++ l) = List.replicate (k + m) .bang ++ l := by
  rw [← List.append_assoc, List.replicate_append_replicate]

theorem refuses_bad {l : Nat} {t : List Tok} {e : Ex} (h : Gram l t e) (v : Str) : Refuses l t (.bad v) (refused (.bad v)) := by
  by_cases seven : l = 7
  · subst seven
    obtain ⟨m, t0, e0, rfl, rfl, _, _, y, t1, rfl, h1, h2, h3⟩ := (takes_all h).2.2 rfl
    refine refuses_seven fun rest he => ?_
    obtain ⟨D0, h⟩ := h3 (.bad v :: rest) he
    refine ⟨D0, fun D hD k => ?_⟩
    have hb := bangs_replicate h1 h2 (t1 ++ .bad v :: rest) (k + m) 0
    rw [List.append_assoc, List.cons_append, replicate_bang, operand_eq _ hb, h D hD]
    rfl
  · induction h with
    | n | num | paren | not => exact absurd rfl seven
    | @up l t e hl hg ih =>
      by_cases c : l + 1 = 7
      · -- `* / %` above an operand
        have g : Gram 7 t e := c ▸ hg
        refine refuses_up hl (c ▸ ?_)
        obtain ⟨m, t0, e0, rfl, rfl, _, _, y, t1, rfl, h1, h2, h3⟩ := (takes_all g).2.2 rfl
        refine refuses_seven fun rest he => ?_
        obtain ⟨D0, h⟩ := h3 (.bad v :: rest) he
        refine ⟨D0, fun D hD k => ?_⟩
        have hb := bangs_replicate h1 h2 (t1 ++ .bad v :: rest) (k + m) 0
        rw [List.append_assoc, List.cons_append, replicate_bang, operand_eq _ hb, h D hD]
        rfl
      · exact refuses_up hl (ih c)
    | @bin o t u a b ga gb _ ihb =>
      refine refuses_right (takes_all ga) ?_
      by_cases c : o.level + 1 = 7
      · have g : Gram 7 u b := c ▸ gb
        rw [c]
        obtain ⟨m, t0, e0, rfl, rfl, _, _, y, t1, rfl, h1, h2, h3⟩ := (takes_all g).2.2 rfl
        refine refuses_seven fun rest he => ?_
        obtain ⟨D0, h⟩ := h3 (.bad v :: rest) he
        refine ⟨D0, fun D hD k => ?_⟩
        have hb := bangs_replicate h1 h2 (t1 ++ .bad v :: rest) (k + m) 0
        rw [List.append_assoc, List.cons_append, replicate_bang, operand_eq _ hb, h D hD]
        rfl
      · exact ihb c
    | cond gc ga gb _ _ ihb => exact refuses_no (takes_all gc) (takes_all ga) (ihb (by decide))

theorem refuses_all {l : Nat} {t : List Tok} {x : Tok} {e : PyExc} (h : Stuck l t x e) : Refuses l t x e := by
  induction h with
  | @operand x hx =>
    refine refuses_seven fun rest he => ⟨0, fun D _ k => ?_⟩
    by_cases c : ∃ v, x = .bad v
    · obtain ⟨v, rfl⟩ := c
      obtain ⟨m, l0, h1, h2, h3⟩ := bangs_split (List.replicate k .bang ++ .bad v :: rest) 0
      have : l0 = .bad v :: rest := by
        clear h3 he hx
        induction k generalizing m with
        | zero =>
          cases m with
          | zero => simpa using h1.symm
          | succ m => cases h1
        | succ k ih =>
          cases m with
          | zero => simp only [List.replicate_zero, List.nil_append] at h1; subst h1; exact absurd rfl h2
          | succ m => exact ih m (List.cons.inj h1).2
      subst this
      show (bangs [] _ >>= _ : Py Out) = _
      rw [show ([] : Str) = notText 0 [] from rfl, List.nil_append, h3]
      rfl
    · have c : ∀ v, x ≠ .bad v := fun v e => c ⟨v, e⟩
      have hb := bangs_replicate (y := x) (fun e => hx (e ▸ trivial)) c rest k 0
      rw [List.nil_append, operand_eq _ hb]
      have : primary (parse D (-1)) (notText (0 + k) []) x rest = .error (tokenError x.text) := by
        cases x <;> first | rfl | exact absurd trivial hx
      rw [this, tokenError_eq c]
  | invalid h => exact refuses_bad h _
  | @not t x e _ ih =>
    refine refuses_seven fun rest he => ?_
    obtain ⟨D0, h⟩ := ih.2 rfl rest he
    refine ⟨D0, fun D hD k => ?_⟩
    have := h D hD (k + 1)
    rw [← replicate_bang k 1] at this
    exact this
  | @paren t x e _ ih =>
    refine refuses_seven fun rest he => ?_
    obtain ⟨D0, h⟩ := ih.1 (-1) (.inl rfl) (by decide) rest he
    refine ⟨D0 + 1, fun D hD k => ?_⟩
    have hb := bangs_replicate (y := .lp) nofun nofun (t ++ x :: rest) k 0
    rw [List.cons_append, operand_eq _ hb]
    unfold primary
    obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    dsimp only
    rw [h D (by omega)]
  | @close t a x hg hc h1 h2 =>
    refine refuses_seven fun rest he => ?_
    obtain ⟨D0, h⟩ := (takes_all hg).2.1 rfl (-1) (.inl rfl) x rest he h2 hc
    refine ⟨D0, fun D hD k => ?_⟩
    have hb := bangs_replicate (y := .lp) nofun nofun (t ++ x :: rest) k 0
    rw [List.cons_append, operand_eq _ hb]
    unfold primary
    dsimp only
    rw [h D hD]
    dsimp only
    rw [ite_eq_right h1]
    rfl
  | up hl _ ih => exact refuses_up hl ih
  | right hg _ ih => exact refuses_right (takes_all hg) ih
  | yes hg _ ih => exact refuses_yes (takes_all hg) ih
  | @colon t u c a x hg ha hc h1 =>
    by_cases b : ∃ v, x = .bad v
    · obtain ⟨v, rfl⟩ := b
      exact refuses_yes (takes_all hg) (refuses_bad ha v)
    have b : ∀ v, x ≠ .bad v := fun v e => b ⟨v, e⟩
    refine ⟨fun p hp hpl rest he => ?_, fun h => by omega⟩
    obtain ⟨D1, a1⟩ := quest_step (takes_all hg) hp hpl (l := u ++ x :: rest) (ended_append he)
    obtain ⟨D2, h⟩ := (takes_all ha).2.1 rfl 0 (.inr rfl) x rest he b hc
    refine ⟨max D1 D2, fun D hD => ?_⟩
    rw [List.append_assoc, List.cons_append, a1 D (by omega), finish_quest _ (by omega), h D (by omega)]
    dsimp only
    rw [ite_eq_left h1, tokenError_eq b]
  | no hg ha _ ih => exact refuses_no (takes_all hg) (takes_all ha) ih

/-! ### The budget -/

theorem tokenError_ne (s : Str) : tokenError s ≠ recursionErr := by unfold tokenError; split <;> exact nofun

theorem parse_budget : ∀ (n : Nat) (p : Int) (l : List Tok), Prio p → Ended l → l.length < n → parse n p l ≠ .error recursionErr
  | 0, _, _, _, _, h => absurd h (by omega)
  | n + 1, p, l, hp, hl, hn => by
    have ih : ∀ (q : Int) (l' : List Tok), Prio q → Ended l' → l'.length < l.length → parse n q l' ≠ .error recursionErr :=
      fun q l' hq h' h => parse_budget n q l' hq h' (by omega)
    have hs := parse_sound n
    rw [parse_eq]
    have o := operand_sound (sub := parse n (-1)) (fun l h => hs (-1) l (.inl rfl) h) l hl
    have o' : operand (parse n (-1)) l ≠ .error recursionErr := by
      obtain ⟨m, l0, rfl, h2, h3⟩ := bangs_split l 0
      have hl0 : Ended l0 := by
        clear h3 o hn ih
        induction m with
        | zero => exact hl
        | succ m ih => exact ih (ended_tail (t := .bang) hl nofun nofun)
      rw [show notText 0 [] = [] from rfl, Nat.zero_add] at h3
      rcases next_ended hl0 with ⟨v, l', rfl, h⟩ | ⟨t, l', rfl, h, hf⟩ <;> rw [h] at h3
      · show (bangs [] _ >>= _ : Py Out) ≠ _
        rw [h3]; exact nofun
      · rw [operand_eq _ h3]
        have : primary (parse n (-1)) (notText m []) t l' ≠ .error recursionErr := by
          cases t with
          | lp =>
            have := ih (-1) l' (.inl rfl) (hf.2 nofun) (by simp; omega)
            unfold primary
            dsimp only
            rcases q : parse n (-1) l' with x | ⟨s, t, l1⟩ <;> rw [q] at this
            · exact fun h => this (by dsimp only at h; exact congrArg Except.error (Except.error.inj h))
            · dsimp only; split <;> exact nofun
          | n | num => exact nofun
          | bad v => exact absurd rfl (hf.1 v)
          | _ => exact fun h => tokenError_ne _ (Except.error.inj h)
        have p7 := primary_sound (sub := parse n (-1)) (fun l h => hs (-1) l (.inl rfl) h) (notText m []) hf (by simpa using h2)
        rcases q : primary (parse n (-1)) (notText m []) t l' with x | ⟨r, l1⟩ <;> rw [q] at this p7
        · exact fun h => this (by dsimp only at h; exact congrArg Except.error (Except.error.inj h))
        · obtain ⟨_, _, _, _, _, _, _, h7⟩ := p7
          dsimp only
          rcases next_ended h7 with ⟨v, l2, rfl, h⟩ | ⟨y, l2, rfl, h, _⟩ <;> rw [h] <;> exact nofun
    rcases q : operand (parse n (-1)) l with x | ⟨r, t, l1⟩ <;> rw [q] at o o'
    · exact fun h => o' h
    obtain ⟨ts, e, rfl, g1, r1, r1', f1⟩ := o
    have ih1 : ∀ (q : Int) (l' : List Tok), Prio q → Ended l' → l'.length ≤ l1.length → parse n q l' ≠ .error recursionErr :=
      fun q l' hq h' h => ih q l' hq h' (by simp; omega)
    have lo : ∀ (m : Nat) (r : Str) (j : Nat) (t : Tok) (l : List Tok), l.length < m → l.length ≤ l1.length → Fine t l →
        loop (parse n) p m r j t l ≠ .error recursionErr := by
      intro m
      induction m with
      | zero => intro _ _ _ _ h; omega
      | succ m ihm =>
        intro r j t l h h' hf
        by_cases c : ∀ o, t = .op o → (o.level : Int) < p
        · rw [loop_stop _ c]; exact nofun
        cases t with
        | op o =>
          have c : ¬ (o.level : Int) < p := fun h => c fun _ e => by cases e; exact h
          rw [loop_op _ c]
          have lv := o.level_pos
          have hq : Prio (o.level + 1) := by unfold Prio; omega
          have a := hs (o.level + 1) l hq (fine_op hf)
          have b := ih1 (o.level + 1) l hq (fine_op hf) h'
          rcases q : parse n (o.level + 1) l with x | ⟨u, t2, l2⟩ <;> rw [q] at a b
          · exact fun h => b (by dsimp only at h; exact congrArg Except.error (Except.error.inj h))
          · obtain ⟨_, _, h1, _, _, h3, _⟩ := a
            have := split_length h1
            exact ihm _ _ _ _ (by omega) (by omega) h3
        | _ => exact absurd (fun _ h => by cases h) c
    have lo := lo (l1.length + 1) r 100 t l1 (by omega) (Nat.le_refl _) f1
    have h2 := loop_sound hs hp (l1.length + 1) r 100 t l1 ts e (by omega) (.inl rfl) g1 r1 r1'.symm f1 (fun o _ => by have := o.level_pos; unfold cLevel; simp; omega)
      (by unfold Prio at hp; unfold cLevel; simp; omega)
    dsimp only
    rcases q : loop (parse n) p (l1.length + 1) r 100 t l1 with x | ⟨r, j, t2, l2⟩ <;> rw [q] at h2 lo
    · exact fun h => lo (by dsimp only at h; exact congrArg Except.error (Except.error.inj h))
    obtain ⟨us, e2, h, _, _, _, _, f2, _⟩ := h2
    have len : l2.length ≤ l1.length := by have := split_length h; simp at this; omega
    dsimp only
    by_cases c : t2 = .quest ∧ p ≤ 0
    · obtain ⟨rfl, c⟩ := c
      rw [finish_quest _ c]
      have a := hs 0 l2 (.inr (.inl rfl)) (f2.2 nofun)
      have b := ih1 0 l2 (.inr (.inl rfl)) (f2.2 nofun) len
      rcases q : parse n 0 l2 with x | ⟨u, t3, l3⟩ <;> rw [q] at a b
      · exact fun h => b (by dsimp only at h; exact congrArg Except.error (Except.error.inj h))
      obtain ⟨_, _, h1, _, _, h3, _⟩ := a
      have := split_length h1
      dsimp only
      by_cases c : t3 = .colon
      · subst c
        rw [ite_eq_right (fun h => h rfl)]
        have b := ih1 (-1) l3 (.inl rfl) (h3.2 nofun) (by omega)
        rcases q : parse n (-1) l3 with x | ⟨u, t3, l3⟩ <;> rw [q] at b
        · exact fun h => b (by dsimp only at h; exact congrArg Except.error (Except.error.inj h))
        · exact nofun
      · rw [ite_eq_left c]; exact fun h => tokenError_ne _ (Except.error.inj h)
    · rw [finish_stop _ c]; exact nofun

/-! ### The outcome -/

/-- A token that ends an expression of the priority `p`. -/
def Follows (p : Int) (x : Tok) : Prop := (∀ v, x ≠ .bad v) ∧ (∀ o, x = .op o → (o.level : Int) < p) ∧ (x = .quest → 0 < p)

/-- The outcome of `_parse(tokens, p)`: an expression of the level `p` (of the level 0 for -1), the token after it, which cannot go on with it,
and the rest; or the exception for the place where the tokens stop being the beginning of one. -/
def ParseIs (p : Int) (l : List Tok) (r : Py Out) : Prop :=
  (∃ ts e x rest, l = ts ++ x :: rest ∧ Gram p.toNat ts e ∧ Follows p x ∧ r = .ok (e.textAt p, x, rest)) ∨
  (∃ ts x rest e, l = ts ++ x :: rest ∧ Stuck p.toNat ts x e ∧ r = .error e)

def Inner (y : Tok) : Prop := y ≠ .eof ∧ ∀ v, y ≠ .bad v
theorem ended_drop {l : List Tok} : ∀ {ts : List Tok}, Ended (ts ++ l) → (∀ y ∈ ts, Inner y) → Ended l
  | [], h, _ => h
  | _ :: _, h, hy => ended_drop (ended_tail h (hy _ (.head _)).2 (hy _ (.head _)).1) fun y h => hy y (.tail _ h)
theorem gram_tokens {l : Nat} {t : List Tok} {e : Ex} (h : Gram l t e) : ∀ y ∈ t, Inner y := by
  induction h with
  | up _ _ ih => exact ih
  | n | num => intro y hy; cases List.mem_singleton.1 hy; exact ⟨nofun, nofun⟩
  | paren _ ih => intro y hy; simp at hy; rcases hy with rfl | hy | rfl <;> first | exact ih y hy | exact ⟨nofun, nofun⟩
  | not _ ih => intro y hy; simp at hy; rcases hy with rfl | hy <;> first | exact ih y hy | exact ⟨nofun, nofun⟩
  | bin _ _ ih1 ih2 => intro y hy; simp at hy; rcases hy with hy | rfl | hy <;> first | exact ih1 y hy | exact ih2 y hy | exact ⟨nofun, nofun⟩
  | cond _ _ _ ih1 ih2 ih3 =>
    intro y hy; simp at hy; rcases hy with hy | rfl | hy | rfl | hy <;> first | exact ih1 y hy | exact ih2 y hy | exact ih3 y hy | exact ⟨nofun, nofun⟩
theorem stuck_tokens {l : Nat} {t : List Tok} {x : Tok} {e : PyExc} (h : Stuck l t x e) : ∀ y ∈ t, Inner y := by
  induction h with
  | up _ _ ih => exact ih
  | operand => nofun
  | invalid h => exact gram_tokens h
  | not _ ih | paren _ ih => intro y hy; simp at hy; rcases hy with rfl | hy <;> first | exact ih y hy | exact ⟨nofun, nofun⟩
  | close h => intro y hy; simp at hy; rcases hy with rfl | hy <;> first | exact gram_tokens h y hy | exact ⟨nofun, nofun⟩
  | right h _ ih | yes h _ ih => intro y hy; simp at hy; rcases hy with hy | rfl | hy <;> first | exact gram_tokens h y hy | exact ih y hy | exact ⟨nofun, nofun⟩
  | colon h h' => intro y hy; simp at hy; rcases hy with hy | rfl | hy <;> first | exact gram_tokens h y hy | exact gram_tokens h' y hy | exact ⟨nofun, nofun⟩
  | no h h' _ ih =>
    intro y hy; simp at hy
    rcases hy with hy | rfl | hy | rfl | hy <;> first | exact gram_tokens h y hy | exact gram_tokens h' y hy | exact ih y hy | exact ⟨nofun, nofun⟩

theorem parse_large {p : Int} {l : List Tok} {r : Py Out} (hp : Prio p) (hl : Ended l) (h : ParseIs p l r) : ∃ D0, ∀ D, D0 ≤ D → parse D p l = r := by
  have pn : p.toNat = 0 ∧ (p = -1 ∨ p = 0) ∨ (1 ≤ p.toNat ∧ (p.toNat : Int) = p) := by unfold Prio at hp; omega
  rcases h with ⟨ts, e, x, rest, rfl, hg, ⟨h1, h2, h3⟩, rfl⟩ | ⟨ts, x, rest, e, rfl, hs, rfl⟩
  · have he := ended_drop hl (gram_tokens hg)
    have T := takes_all hg
    rcases pn with ⟨p0, hp'⟩ | ⟨p1, p2⟩
    · rw [p0] at T
      refine T.2.1 rfl p hp' x rest he h1 fun c => ?_
      cases x <;> try exact c
      · rename_i o; have := h2 o rfl; have := o.level_pos; omega
      · have := h3 rfl; omega
    · obtain ⟨a1, _, D0, a3⟩ := T.1 p1 p hp (by omega) x rest he h1 (fun o h => by have := h2 o h; omega)
      refine ⟨D0 + 1, fun D hD => ?_⟩
      obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      rw [a3 D (by omega), after_stop _ a1 h2 (fun h => by have := h3 h.1; omega)]
  · obtain ⟨D0, h⟩ := (refuses_all hs).1 p hp (Nat.le_refl _) rest (ended_drop hl (stuck_tokens hs))
    refine ⟨D0 + 1, fun D hD => ?_⟩
    obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    exact h D (by omega)

theorem parse_outcome (D : Nat) {p : Int} {l : List Tok} (hp : Prio p) (hl : Ended l) : parse D p l = .error recursionErr ∨ ParseIs p l (parse D p l) := by
  have := parse_sound D p l hp hl
  rcases q : parse D p l with e | ⟨r, x, rest⟩ <;> rw [q] at this
  · rcases this with h | ⟨ts, x, rest, h1, h2⟩
    · exact .inl (by rw [h])
    · exact .inr (.inr ⟨ts, x, rest, e, h1, h2, rfl⟩)
  · obtain ⟨ts, e, h1, h2, h3, h4, h5, h6⟩ := this
    exact .inr (.inl ⟨ts, e, x, rest, h1, h2, ⟨h4.1, h5, h6⟩, by rw [h3]⟩)

/-- With more calls allowed than there are tokens, this is the outcome and there is no other. -/
theorem parse_iff {D : Nat} {p : Int} {l : List Tok} (hp : Prio p) (hl : Ended l) (hD : l.length < D) (r : Py Out) : ParseIs p l r ↔ r = parse D p l := by
  have own : ParseIs p l (parse D p l) := (parse_outcome D hp hl).resolve_left (parse_budget D p l hp hl hD)
  constructor
  · intro h
    obtain ⟨D1, h1⟩ := parse_large hp hl h
    obtain ⟨D2, h2⟩ := parse_large hp hl own
    exact (h1 (max D1 D2) (by omega)).symm.trans (h2 _ (by omega))
  · rintro rfl; exact own

/-! ### The text -/

/-- The level of the Python text of an expression. -/
def Ex.pyLev (e : Ex) : Nat := if e.lev = 100 then 7 else if e.lev = 3 then 4 else e.lev

theorem gram_lev {l : Nat} {t : List Tok} {e : Ex} (h : Gram l t e) : l ≤ cLevel e.lev ∧ (e.lev = 100 ∨ e.lev ≤ 6) := by
  induction h with
  | up h _ ih => exact ⟨by omega, ih.2⟩
  | @bin o _ _ _ _ _ _ _ _ =>
    have := o.level_pos
    exact ⟨by show o.level ≤ cLevel o.level; unfold cLevel; split <;> omega, .inr this.2⟩
  | cond => exact ⟨Nat.zero_le _, .inr (Nat.zero_le 6)⟩
  | _ => exact ⟨Nat.le_refl 7, .inl rfl⟩
theorem pyLev_le {e : Ex} (h : e.lev = 100 ∨ e.lev ≤ 6) : e.pyLev ≤ 7 := by unfold Ex.pyLev; split <;> (try split) <;> omega

/-- What `_parse` writes reads as the expression that it has read, by the grammar of Python. -/
theorem reads_text {l : Nat} {t : List Tok} {e : Ex} (h : Gram l t e) : Reads e.pyLev e.text e ∧ (l = 7 → Reads 3 e.inner e) := by
  induction h with
  | n => exact ⟨.n, fun _ => Reads.n.le (by omega) (by omega)⟩
  | num d => exact ⟨.num _, fun _ => (Reads.num _).le (by omega) (by omega)⟩
  | @paren t e _ ih =>
    have := Reads.group (Reads.paren (ih.1.le (Nat.zero_le _) (pyLev_le (gram_lev (by assumption)).2)))
    exact ⟨this, fun _ => this.le (by omega) (by omega)⟩
  | @not t e _ ih =>
    have := Reads.not (ih.2 rfl)
    exact ⟨.paren (this.le (Nat.zero_le _) (by omega)), fun _ => this⟩
  | up h _ ih => exact ⟨ih.1, fun h' => by omega⟩
  | @bin o t u a b ga gb iha ihb =>
    refine ⟨?_, fun h => by have := o.level_pos; omega⟩
    have la := gram_lev ga
    have lb := gram_lev gb
    have pa : ∀ m, m ≤ a.pyLev → Reads m a.text a := fun m h => iha.1.le h (pyLev_le la.2)
    have pb : ∀ m, m ≤ b.pyLev → Reads m b.text b := fun m h => ihb.1.le h (pyLev_le lb.2)
    have wrap : (o.level = 3 ∨ o.level = 4) → Reads 5 (if (o.level = 3 ∨ o.level = 4) ∧ (a.lev = 3 ∨ a.lev = 4) then paren a.text else a.text) a := by
      intro ho
      by_cases c : a.lev = 3 ∨ a.lev = 4
      · rw [ite_eq_left ⟨ho, c⟩]; exact (Reads.paren (pa 0 (by omega))).le (by omega) (by omega)
      · rw [ite_eq_right (fun h => c h.2)]
        exact pa 5 (by have := la.1; unfold cLevel at this; unfold Ex.pyLev; split at this <;> split <;> (try split) <;> omega)
    have keep : ¬ (o.level = 3 ∨ o.level = 4) → Reads o.level (if (o.level = 3 ∨ o.level = 4) ∧ (a.lev = 3 ∨ a.lev = 4) then paren a.text else a.text) a := by
      intro ho
      rw [ite_eq_right (fun h => ho h.1)]
      exact pa _ (by have := la.1; unfold cLevel at this; unfold Ex.pyLev; split at this <;> split <;> (try split) <;> omega)
    have right : Reads (if o.level = 3 then 5 else o.level + 1) (wrapAt (o.level + 1) b.lev b.text) b := by
      have := o.level_pos
      by_cases c : o.level = 3 ∧ b.lev = 4
      · rw [show wrapAt (o.level + 1) b.lev b.text = paren b.text from ite_eq_left (.inl (by omega)), ite_eq_left c.1]; exact (Reads.paren (pb 0 (by omega))).le (by omega) (by omega)
      · rw [show wrapAt (o.level + 1) b.lev b.text = b.text from ite_eq_right (by omega)]
        exact pb _ (by have := lb.1; unfold cLevel at this; unfold Ex.pyLev; split at this <;> split <;> (try split) <;> (try split) <;> omega)
    show Reads (Ex.bin o a b).pyLev ((if (o.level = 3 ∨ o.level = 4) ∧ (a.lev = 3 ∨ a.lev = 4) then paren a.text else a.text) ++ cs " " ++ o.py ++ cs " " ++
      wrapAt (o.level + 1) b.lev b.text) _
    rw [show ∀ s u : Str, s ++ cs " " ++ o.py ++ cs " " ++ u = s ++ (cs " " ++ o.py ++ cs " ") ++ u by simp]
    cases o with
    | or => exact .or (keep (by decide)) right
    | and => exact .and (keep (by decide)) right
    | eq => exact .cmp (o := .eq) (.inl rfl) (wrap (by decide)) right
    | ne => exact .cmp (o := .ne) (.inl rfl) (wrap (by decide)) right
    | lt => exact .cmp (o := .lt) (.inr rfl) (wrap (by decide)) right
    | gt => exact .cmp (o := .gt) (.inr rfl) (wrap (by decide)) right
    | le => exact .cmp (o := .le) (.inr rfl) (wrap (by decide)) right
    | ge => exact .cmp (o := .ge) (.inr rfl) (wrap (by decide)) right
    | add => exact .sum (o := .add) rfl (keep (by decide)) right
    | sub => exact .sum (o := .sub) rfl (keep (by decide)) right
    | mul => exact .mul (keep (by decide)) right
    | div => exact .div (keep (by decide)) right
    | mod => exact .mod (keep (by decide)) right
  | @cond t u v c a b gc ga gb ihc iha ihb =>
    refine ⟨?_, nofun⟩
    have lc := gram_lev gc
    have la := gram_lev ga
    have lb := gram_lev gb
    refine .cond (c := c) ?_ (ihc.1.le (by have := lc.1; unfold cLevel at this; unfold Ex.pyLev; split at this <;> split <;> (try split) <;> omega) (pyLev_le lc.2))
      (ihb.1.le (Nat.zero_le _) (pyLev_le lb.2))
    unfold wrapAt
    by_cases c : a.lev = 0
    · rw [ite_eq_left (.inr ⟨rfl, c⟩)]
      exact (Reads.paren (iha.1.le (Nat.zero_le _) (pyLev_le la.2))).le (by omega) (by omega)
    · rw [ite_eq_right (by omega)]
      exact iha.1.le (by unfold Ex.pyLev; split <;> (try split) <;> omega) (pyLev_le la.2)

end PyLean.CoreLibs.GettextMod
