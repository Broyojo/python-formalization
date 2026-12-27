import PyLean.CoreLibs.GettextMod.Sound

/-! Every expression of the grammar is accepted, if enough nested calls are allowed. -/

namespace PyLean.CoreLibs.GettextMod

open PyLean

theorem split_length {l ts l' : List Tok} {t : Tok} (h : l = ts ++ t :: l') : l'.length < l.length := by rw [h]; simp; omega

/-- More fuel than there are tokens changes nothing. -/
theorem loop_fuel {rec : Int → List Tok → Py Out} (hs : Sound rec) {p : Int} : ∀ (n m : Nat) (r : Str) (j : Nat) (t : Tok) (l : List Tok),
    l.length < n → l.length < m → Fine t l → loop rec p n r j t l = loop rec p m r j t l
  | 0, _, _, _, _, _, h, _, _ => absurd h (by omega)
  | _, 0, _, _, _, _, _, h, _ => absurd h (by omega)
  | n + 1, m + 1, r, j, t, l, hn, hm, hf => by
    by_cases c : ∀ o, t = .op o → (o.level : Int) < p
    · rw [loop_stop rec c, loop_stop rec c]
    cases t with
    | op o =>
      have c : ¬ (o.level : Int) < p := fun h => c fun _ e => by cases e; exact h
      rw [loop_op rec c, loop_op rec c]
      have lv := o.level_pos
      have := hs (o.level + 1) l (by unfold Prio; omega) (fine_op hf)
      rcases q : rec (o.level + 1) l with x | ⟨u, t2, l2⟩ <;> rw [q] at this
      obtain ⟨us, b, h, _, _, h3, _⟩ := this
      have := split_length h
      exact loop_fuel hs n m _ _ _ _ (by omega) (by omega) h3
    | _ => exact absurd (fun _ h => by cases h) c

/-- What `_parse` does after its operand. -/
def after (rec : Int → List Tok → Py Out) (p : Int) (r : Str) (j : Nat) (t : Tok) (l : List Tok) : Py Out :=
  match loop rec p (l.length + 1) r j t l with
  | .error x => .error x
  | .ok (r, j, t, l) => finish rec p r j t l

/-- The first token of an operand and the rest of it, which `primary` takes. -/
def Prim (t : List Tok) (e : Ex) : Prop := Atom e ∧ Plain e.inner ∧ ∃ y t1, t = y :: t1 ∧ y ≠ .bang ∧ (∀ v, y ≠ .bad v) ∧ ∀ rest, Ended rest →
  ∃ D0, ∀ D, D0 ≤ D → ∀ r0, primary (parse D (-1)) r0 y (t1 ++ rest) = .ok (r0 ++ e.inner, rest)

/-- What the parser does with an expression of the level `l` that ends where the parser would end it. -/
def Takes (l : Nat) (t : List Tok) (e : Ex) : Prop :=
  (1 ≤ l → ∀ p : Int, Prio p → p ≤ l → ∀ x rest, Ended (x :: rest) → (∀ v, x ≠ .bad v) → (∀ o, x = .op o → o.level ≤ l) →
    (e.lev = 100 ∨ (1 ≤ e.lev ∧ e.lev ≤ 6)) ∧ l ≤ cLevel e.lev ∧
      ∃ D0, ∀ D, D0 ≤ D → parse (D + 1) p (t ++ x :: rest) = after (parse D) p e.text e.lev x rest) ∧
  (l = 0 → ∀ p : Int, p = -1 ∨ p = 0 → ∀ x rest, Ended (x :: rest) → (∀ v, x ≠ .bad v) → ¬ continues x →
    ∃ D0, ∀ D, D0 ≤ D → parse D p (t ++ x :: rest) = .ok (e.textAt p, x, rest)) ∧
  (l = 7 → ∃ k t0 e0, t = List.replicate k .bang ++ t0 ∧ e = nots k e0 ∧ Prim t0 e0)

theorem bangs_replicate {y : Tok} (hy : y ≠ .bang) (hb : ∀ v, y ≠ .bad v) (l : List Tok) : ∀ (m k : Nat),
    bangs (notText k []) (List.replicate m .bang ++ y :: l) = .ok (notText (k + m) [], y, l)
  | 0, k => by
    show bangs _ (y :: l) = _
    cases y <;> first | rfl | exact absurd rfl hy | exact absurd rfl (hb _)
  | m + 1, k => by
    show bangs _ (.bang :: (List.replicate m .bang ++ y :: l)) = _
    rw [bangs, notText_not, bangs_replicate hy hb l m (k + 1), show k + 1 + m = k + (m + 1) by omega]

theorem next_fine {t : Tok} {l : List Tok} (h : Fine t l) : next (t :: l) = .ok (t, l) := next_cons l h.1
/-- An operand, with its `!`s. -/
theorem takes_unary {k : Nat} {t0 : List Tok} {e0 : Ex} (h : Prim t0 e0) (p : Int) (x : Tok) (rest : List Tok) (hf : Fine x rest) (he : Ended (x :: rest)) :
    ∃ D0, ∀ D, D0 ≤ D → parse (D + 1) p (List.replicate k .bang ++ t0 ++ x :: rest) = after (parse D) p (nots k e0).text 100 x rest := by
  obtain ⟨ha, hp, y, t1, rfl, h1, h2, h3⟩ := h
  obtain ⟨D0, h⟩ := h3 (x :: rest) he
  refine ⟨D0, fun D hD => ?_⟩
  have hb := bangs_replicate h1 h2 (t1 ++ x :: rest) k 0
  rw [parse_eq, List.append_assoc, List.cons_append, operand_eq _ hb, h D hD]
  dsimp only
  rw [next_fine hf, Nat.zero_add, notText_append, List.nil_append]
  dsimp only
  rw [wrap_nots ha hp k]
  rfl

theorem takes_seven {t : List Tok} {e : Ex} (h : ∃ k t0 e0, t = List.replicate k .bang ++ t0 ∧ e = nots k e0 ∧ Prim t0 e0) : Takes 7 t e := by
  refine ⟨fun _ p hp hl x rest he hb _ => ?_, nofun, fun _ => h⟩
  obtain ⟨k, t0, e0, rfl, rfl, h⟩ := h
  rw [lev_nots h.1.1 k]
  exact ⟨.inl rfl, by decide, takes_unary (k := k) h p x rest ⟨hb, ended_tail he hb⟩ he⟩

/-- Where nothing goes on, `after` gives the text. -/
theorem after_stop (rec : Int → List Tok → Py Out) {p : Int} {t : Tok} {e : Ex} (hj : e.lev = 100 ∨ (1 ≤ e.lev ∧ e.lev ≤ 6))
    (ho : ∀ o, t = .op o → (o.level : Int) < p) (hq : ¬ (t = .quest ∧ p ≤ 0)) (l : List Tok) :
    after rec p e.text e.lev t l = .ok (e.textAt p, t, l) := by
  unfold after; rw [loop_stop rec ho, ← close_text rfl rfl hj]; exact finish_stop rec hq _ _ l

theorem takes_all {l : Nat} {t : List Tok} {e : Ex} (h : Gram l t e) : Takes l t e := by
  induction h with
  | n => exact takes_seven ⟨0, _, _, rfl, rfl, ⟨rfl, fun _ => rfl⟩, ⟨110, [], rfl, fun _ => rfl⟩, .n, [], rfl, nofun, nofun, fun rest _ => ⟨0, fun _ _ _ => rfl⟩⟩
  | num d =>
    obtain ⟨c, s, h1, h2, _⟩ := dec_head (value d)
    exact takes_seven ⟨0, _, _, rfl, rfl, ⟨rfl, fun _ => rfl⟩, ⟨c, s, h1, fun h => absurd h h2⟩, .num d, [], rfl, nofun, nofun, fun rest _ =>
      ⟨0, fun _ _ _ => rfl⟩⟩
  | @paren t e _ ih =>
    refine takes_seven ⟨0, _, _, rfl, rfl, ⟨rfl, fun _ => rfl⟩, ⟨40, e.text ++ cs ")", rfl, nofun⟩, .lp, t ++ [.rp], rfl, nofun, nofun, fun rest hr => ?_⟩
    obtain ⟨D0, h2⟩ := ih.2.1 rfl (-1) (.inl rfl) .rp rest (ended_append (ts := [.rp]) hr) nofun id
    refine ⟨D0, fun D hD r0 => ?_⟩
    unfold primary
    rw [List.append_assoc]
    show (match parse D (-1) (t ++ .rp :: rest) with | .error x => _ | .ok (s, t, l) => _) = _
    rw [h2 D hD]
    rfl
  | not _ ih =>
    obtain ⟨k, t0, e0, rfl, rfl, h⟩ := ih.2.2 rfl
    exact takes_seven ⟨k + 1, t0, e0, rfl, rfl, h⟩
  | @up l t e hl hg ih =>
    refine ⟨fun h1 p hp hpl x rest he hb ho => ?_, fun h0 p hp x rest he hb hc => ?_, fun h => by omega⟩
    · obtain ⟨h2, h3, h4⟩ := ih.1 (by omega) p hp (by omega) x rest he hb (fun o h => by have := ho o h; omega)
      exact ⟨h2, by omega, h4⟩
    · subst h0
      have hp' : Prio p := by unfold Prio; omega
      have no : ∀ o, x ≠ .op o := fun o h => hc (h ▸ trivial)
      obtain ⟨h2, h3, D0, h5⟩ := ih.1 (by omega) p hp' (by omega) x rest he hb (fun o h => absurd h (no o))
      refine ⟨D0 + 1, fun D hD => ?_⟩
      obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      rw [h5 D (by omega), after_stop _ h2 (fun o h => absurd h (no o)) (fun h => hc (h.1 ▸ trivial))]
  | @bin o t u a b _ _ iha ihb =>
    have lv := o.level_pos
    refine ⟨fun _ p hp hpl x rest he hb ho => ?_, fun h => by omega, fun h => by omega⟩
    obtain ⟨a1, a2, D1, a4⟩ := iha.1 lv.1 p hp hpl (.op o) (u ++ x :: rest) (ended_append (ts := .op o :: u) he) nofun
      (fun _ h => by cases h; exact Nat.le_refl _)
    have hp' : Prio ((o.level + 1 : Nat) : Int) := by unfold Prio; omega
    obtain ⟨b1, b2, D2, b4⟩ := ihb.1 (by omega) _ hp' (Int.le_refl _) x rest he hb (fun o h => by have := ho o h; omega)
    have cl : cLevel o.level = o.level := by unfold cLevel; split <;> omega
    refine ⟨.inr lv, Nat.le_of_eq cl.symm, max D1 (D2 + 1), fun D hD => ?_⟩
    rw [List.append_assoc, List.cons_append, a4 D (by omega)]
    have q : parse D (o.level + 1) (u ++ x :: rest) = .ok (b.textAt (o.level + 1), x, rest) := by
      obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
      exact (b4 D (by omega)).trans (after_stop _ b1 (fun q h => by have := ho q h; omega) (fun h => by omega) rest)
    unfold after
    rw [loop_op _ (by omega), q]
    dsimp only
    rw [loop_fuel (parse_sound D) _ (rest.length + 1) _ _ x rest (by simp; omega) (by omega) ⟨hb, ended_tail he hb⟩]
    rfl
  | @cond t u v c a b _ _ _ ihc iha ihb =>
    refine ⟨fun h => by omega, fun _ p hp x rest he hb hc => ?_, fun h => by omega⟩
    have hp' : Prio p := by unfold Prio; omega
    have e2 : Ended (.colon :: (v ++ x :: rest)) := ended_append (ts := .colon :: v) he
    have e1 : Ended (.quest :: (u ++ .colon :: (v ++ x :: rest))) := ended_append (ts := .quest :: u) e2
    obtain ⟨a1, a2, D1, a4⟩ := ihc.1 (by omega) p hp' (by omega) .quest _ e1 nofun nofun
    obtain ⟨D2, b2⟩ := iha.2.1 rfl 0 (.inr rfl) .colon _ e2 nofun id
    obtain ⟨D3, c2⟩ := ihb.2.1 rfl (-1) (.inl rfl) x rest he hb hc
    refine ⟨max D1 (max D2 D3) + 1, fun D hD => ?_⟩
    obtain ⟨D, rfl⟩ : ∃ D', D = D' + 1 := ⟨D - 1, by omega⟩
    rw [show t ++ .quest :: u ++ .colon :: v ++ x :: rest = t ++ .quest :: (u ++ .colon :: (v ++ x :: rest)) by simp, a4 D (by omega)]
    unfold after
    rw [loop_stop (t := .quest) _ nofun]
    dsimp only
    rw [finish_quest _ (by omega), b2 D (by omega)]
    dsimp only
    rw [ite_eq_right (fun h => h rfl), c2 D (by omega)]
    rcases hp with rfl | rfl <;> rfl

end PyLean.CoreLibs.GettextMod
