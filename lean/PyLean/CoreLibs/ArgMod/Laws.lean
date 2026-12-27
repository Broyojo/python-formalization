import PyLean.CoreLibs.ArgMod.OptRows
import PyLean.CoreLibs.ArgMod.PlanRows
import PyLean.CoreLibs.ArgMod.ExecRows

/-! Laws of the whole parse: exclusive groups, words that spell a namespace, and the two ways to parse. -/

namespace PyLean.CoreLibs.ArgMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {ω U α β γ : Type} [DecidableEq U] (W : World ω U) (P : Parser U)

theorem bind_ok (m : M ω U α) (f : α → M ω U β) (s s' : St ω U) (b : β) (h : (m >>= f) s = (.ok b, s')) : ∃ a s1, m s = (.ok a, s1) ∧ f a s1 = (.ok b, s') := by
  rw [bind_run] at h
  rcases hm : m s with ⟨e | a, s1⟩
  · rw [hm] at h; cases h
  · rw [hm] at h; exact ⟨a, s1, rfl, h⟩

/-! ### Groups -/

/-- Two different actions of one exclusive group. -/
def Rivals (a b : Act U) : Prop := a.id ≠ b.id ∧ ∃ g ∈ P.mutex, (∃ x ∈ g.acts, x.id = a.id) ∧ ∃ x ∈ g.acts, x.id = b.id
theorem conflicts_iff (a : Act U) (i : Nat) : (∃ c ∈ conflicts P a, c.id = i) ↔ i ≠ a.id ∧ ∃ g ∈ P.mutex, (∃ x ∈ g.acts, x.id = i) ∧ ∃ x ∈ g.acts, x.id = a.id := by
  unfold conflicts
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨g, hg, h⟩ := List.mem_flatMap.1 hc
    split at h
    · next e =>
      obtain ⟨h1, h2⟩ := List.mem_filter.1 h
      obtain ⟨x, hx, e⟩ := List.any_eq_true.1 e
      exact ⟨by simpa using h2, g, hg, ⟨c, h1, rfl⟩, x, hx, by simpa using e⟩
    · cases h
  · rintro ⟨h, g, hg, ⟨x, hx, rfl⟩, y, hy, e⟩
    refine ⟨x, List.mem_flatMap.2 ⟨g, hg, ?_⟩, rfl⟩
    have : (g.acts.any fun z => decide (z.id = a.id)) = true := List.any_eq_true.2 ⟨y, hy, by simpa using e⟩
    rw [if_pos this]; exact List.mem_filter.2 ⟨hx, by simpa using h⟩
/-- The ids of the uses that count, the last one first. -/
def counted (ts : List (Take U)) : List Nat := ((ts.filter fun t => decide t.counts).map (·.act.id)).reverse
/-- `P` without its exclusive groups. -/
def Parser.free (P : Parser U) : Parser U := { P with mutex := [] }
theorem take_seen (sub : Sub ω U) (t : Take U) (r r' : Seen) (s s' : St ω U) (h : takeAction W P sub t r s = (.ok r', s')) :
    r' = r.with t ∧ (t.counts → ∀ i ∈ r.nonDefault, ¬ ∃ c ∈ conflicts P t.act, c.id = i) := by
  have g := (take_iff W P sub t r s (takeAction W P sub t r s) (fun a s' => takeAction W P sub t r s = (.ok a, s'))).2 ((then_last _ _).2 rfl)
  rw [h] at g
  unfold TakeIs at g
  rw [values_iff] at g
  rcases hv : getValues W P t.act t.args s with ⟨e | v, s1⟩
  · rw [hv, then_error] at g; cases g
  · rw [hv, then_ok] at g
    have last : (if isStr v = some SUPPRESS then ((.ok r', s') : Out (Exc U) (St ω U) Seen) = (.ok (r.with t), s1) else Then (callAction W P sub t.act v t.os s1) (.ok r', s') fun _ s => ((.ok r', s') : Out (Exc U) (St ω U) Seen) = (.ok (r.with t), s)) → r' = r.with t := by
      intro H
      split at H
      · cases H; rfl
      · rcases hc : callAction W P sub t.act v t.os s1 with ⟨e | u, s2⟩
        · rw [hc, then_error] at H; cases H
        · rw [hc, then_ok] at H; cases H; rfl
    dsimp only at g
    by_cases hc : t.counts
    · rw [if_pos hc] at g
      cases hf : (conflicts P t.act).find? fun c => decide (c.id = t.act.id ∨ c.id ∈ r.nonDefault) with
      | some c =>
        rw [hf] at g; dsimp only at g
        rw [name_iff] at g
        rcases hn : actionName W c s1 with ⟨e | n, s2⟩
        · rw [hn, then_error] at g; cases g
        · rw [hn, then_ok] at g
          unfold ErrorIs at g; rw [name_iff] at g
          rcases hn : actionName W t.act s2 with ⟨e | n, s3⟩
          · rw [hn, then_error] at g; cases g
          · rw [hn, then_ok] at g; cases g
      | none =>
        rw [hf] at g
        refine ⟨last g, fun _ i hi ⟨c, hc, e⟩ => ?_⟩
        have := List.find?_eq_none.1 hf c hc
        simp only [decide_eq_true_eq, not_or] at this
        exact this.2 (e ▸ hi)
    · rw [if_neg hc] at g; exact ⟨last g, fun h => absurd h hc⟩
theorem one_seen (sub : Sub ω U) (t : Take U) (r r' : Seen) (s s' : St ω U) (h : takeOne W P sub r t s = (.ok r', s')) :
    r'.all = t.act.id :: r.all ∧ r'.nonDefault = (if t.counts then t.act.id :: r.nonDefault else r.nonDefault) ∧ (t.counts → ∀ i ∈ r.nonDefault, ¬ ∃ c ∈ conflicts P t.act, c.id = i) := by
  unfold takeOne at h
  try dsimp only at h
  split at h
  · obtain ⟨_, s1, _, h⟩ := bind_ok _ _ _ _ _ h
    obtain ⟨rfl, h2⟩ := take_seen W P sub t _ r' s1 s' h
    exact ⟨rfl, rfl, h2⟩
  · obtain ⟨rfl, h2⟩ := take_seen W P sub t _ r' s s' h
    exact ⟨rfl, rfl, h2⟩
theorem fold_seen (sub : Sub ω U) : ∀ (ts : List (Take U)) (r r' : Seen) (s s' : St ω U), foldX (takeOne W P sub) r ts s = (.ok r', s') →
    r'.all = (ts.map (·.act.id)).reverse ++ r.all ∧ r'.nonDefault = counted ts ++ r.nonDefault ∧ (∀ t ∈ ts, t.counts → ∀ i ∈ r.nonDefault, ¬ ∃ c ∈ conflicts P t.act, c.id = i) ∧
    ts.Pairwise fun a b => a.counts → b.counts → ¬ Rivals P a.act b.act
  | [], r, r', s, s', h => by unfold foldX at h; cases h; simp [counted]
  | t :: ts, r, r', s, s', h => by
    unfold foldX at h
    obtain ⟨r1, s1, h1, h2⟩ := bind_ok _ _ _ _ _ h
    obtain ⟨a1, a2, a3⟩ := one_seen W P sub t r r1 s s1 h1
    obtain ⟨b1, b2, b3, b4⟩ := fold_seen sub ts r1 r' s1 s' h2
    refine ⟨by rw [b1, a1]; simp, ?_, ?_, List.pairwise_cons.2 ⟨fun u hu ht hc hr => ?_, b4⟩⟩
    · rw [b2, a2]; unfold counted; by_cases hc : t.counts <;> simp [hc]
    · intro u hu hc i hi
      rcases List.mem_cons.1 hu with rfl | hu
      · exact a3 hc i hi
      · exact b3 u hu hc i (by rw [a2]; split <;> simp [hi])
    · refine b3 u hu hc t.act.id (by rw [a2, if_pos ht]; simp) ((conflicts_iff P u.act t.act.id).2 ?_)
      exact hr
theorem free_values (a : Act U) (l : List PStr) : getValues W P.free a l = getValues W P a l := rfl
theorem free_call (sub : Sub ω U) (a : Act U) (v : Val U) (os : Option PStr) : callAction W P.free sub a v os = callAction W P sub a v os := rfl
theorem free_take (sub : Sub ω U) (t : Take U) (r : Seen) (h : t.counts → ∀ i ∈ r.nonDefault, ¬ ∃ c ∈ conflicts P t.act, c.id = i) : takeAction W P.free sub t r = takeAction W P sub t r := by
  have e : ∀ s R (k : Seen → St ω U → Prop), TakeIs (β := Seen) W P.free sub t r s R k ↔ TakeIs W P sub t r s R k := by
    intro s R k
    unfold TakeIs
    rw [values_iff, values_iff, free_values]
    refine then_congr fun v s => ?_
    dsimp only
    rw [free_call]
    by_cases hc : t.counts
    · rw [if_pos hc, if_pos hc]
      have h1 : (conflicts P t.act).find? (fun c => decide (c.id = t.act.id ∨ c.id ∈ r.nonDefault)) = none := by
        rw [List.find?_eq_none]; intro c hcm
        simp only [decide_eq_true_eq, not_or]
        exact ⟨((conflicts_iff P t.act c.id).1 ⟨c, hcm, rfl⟩).1, fun hi => h hc _ hi ⟨c, hcm, rfl⟩⟩
      have h2 : conflicts P.free t.act = [] := rfl
      rw [h1, h2]; rfl
    · rw [if_neg hc, if_neg hc]
  funext s
  have := (e s (takeAction W P.free sub t r s) fun a s' => takeAction W P.free sub t r s = (.ok a, s')).1 ((take_iff ..).2 ((then_last _ _).2 rfl))
  exact (then_last _ _).1 ((take_iff ..).1 this)
theorem free_fold (sub : Sub ω U) : ∀ (ts : List (Take U)) (r : Seen) (s : St ω U), (∀ t ∈ ts, t.counts → ∀ i ∈ r.nonDefault, ¬ ∃ c ∈ conflicts P t.act, c.id = i) →
    (ts.Pairwise fun a b => a.counts → b.counts → ¬ Rivals P a.act b.act) → foldX (takeOne W P.free sub) r ts s = foldX (takeOne W P sub) r ts s
  | [], _, _, _, _ => rfl
  | t :: ts, r, s, h, hp => by
    unfold foldX
    have h1 : takeOne W P.free sub r t = takeOne W P sub r t := by
      unfold takeOne
      dsimp only
      rw [free_take W P sub t r (h t (by simp)), free_take W P sub t { r with warned := t.os.getD t.act.dest :: r.warned } (h t (by simp))]
      rfl
    rw [h1, bind_run, bind_run]
    rcases e : takeOne W P sub r t s with ⟨e | r1, s1⟩
    · rfl
    · dsimp only
      obtain ⟨_, a2, _⟩ := one_seen W P sub t r r1 s s1 e
      obtain ⟨p1, p2⟩ := List.pairwise_cons.1 hp
      refine free_fold sub ts r1 s1 (fun u hu hc i hi => ?_) p2
      rw [a2] at hi
      split at hi
      · next ht =>
        rcases List.mem_cons.1 hi with rfl | hi
        · intro H; exact p1 u hu ht hc ((conflicts_iff P u.act t.act.id).1 H)
        · exact h u (by simp [hu]) hc i hi
      · exact h u (by simp [hu]) hc i hi
/-- Which uses of actions the exclusive groups accept. If no two different actions of one group count, the actions are taken exactly as in a parser without groups. If two do, there is no success: an exception comes, at the
second one at the latest. And at the end the required groups are satisfied exactly if an action of each counted; nothing changes then. -/
def GroupLaw : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (P : Parser U) (sub : Sub ω U) (p : Plan U) (s : St ω U),
  let ts := takesOf p.1
  let Good := ts.Pairwise fun a b => a.counts → b.counts → ¬ Rivals P a.act b.act
  (Good → execute W P sub p s = execute W P.free sub p s) ∧
  (¬ Good → ∃ e s', execute W P sub p s = (.error e, s')) ∧
  ∀ r s', execute W P sub p s = (.ok r, s') → ∀ s1,
    ((∀ g ∈ P.mutex, g.required = true → ∃ a ∈ g.acts, ∃ t ∈ ts, t.counts ∧ t.act.id = a.id) → requireGroups W r P.mutex s1 = (.ok (), s1)) ∧
    ((∃ g ∈ P.mutex, g.required = true ∧ ∀ a ∈ g.acts, ∀ t ∈ ts, t.counts → t.act.id ≠ a.id) → ∃ e s2, requireGroups W r P.mutex s1 = (.error e, s2))
theorem groupLaw : GroupLaw := by
  intro ω U _ W P sub p s
  dsimp only
  refine ⟨fun h => ?_, fun h => ?_, fun r s' h s1 => ?_⟩
  · unfold execute
    rw [bind_run, bind_run, free_fold W P sub _ {} s (by intro _ _ _ i hi; cases hi) h]
    try rfl
  · rcases e : execute W P sub p s with ⟨x | r, s'⟩
    · exact ⟨x, s', rfl⟩
    · unfold execute at e
      obtain ⟨r1, s1, h1, _⟩ := bind_ok _ _ _ _ _ e
      exact absurd (fold_seen W P sub _ _ _ _ _ h1).2.2.2 h
  · unfold execute at h
    obtain ⟨r1, s2, h1, h2⟩ := bind_ok _ _ _ _ _ h
    have hr : r1 = r := by
      cases hp : p.2 with
      | none => rw [hp] at h2; cases h2; rfl
      | some e =>
        rw [hp] at h2
        cases e with
        | act a m =>
          have g := (error_iff (β := Seen) (γ := Seen) W a m s2 (.ok r, s') (fun x s'' => ((.ok r, s') : Out (Exc U) (St ω U) Seen) = (.ok x, s''))).2 ((then_last _ _).2 h2.symm)
          unfold ErrorIs at g; rw [name_iff] at g
          rcases hn : actionName W a s2 with ⟨e | n, s3⟩
          · rw [hn, then_error] at g; cases g
          · rw [hn, then_ok] at g; cases g
        | none m => cases h2
        | exc e => cases h2
    subst hr
    have hn : r1.nonDefault = counted (takesOf p.1) := by simpa using (fold_seen W P sub _ _ _ _ _ h1).2.1
    have hm : ∀ i, i ∈ r1.nonDefault ↔ ∃ t ∈ takesOf p.1, t.counts ∧ t.act.id = i := by
      intro i; rw [hn]; unfold counted; simp [and_assoc]
    have g := (groups_iff W r1 P.mutex s1 (requireGroups W r1 P.mutex s1) fun s' => requireGroups W r1 P.mutex s1 = (.ok (), s')).2 ((then_last _ _).2 rfl)
    unfold GroupsAre at g
    refine ⟨fun H => ?_, fun ⟨x, hx, h1, h2⟩ => ?_⟩
    · have : (P.mutex.find? fun g => decide (g.required ∧ ∀ a ∈ g.acts, a.id ∉ r1.nonDefault)) = none := by
        rw [List.find?_eq_none]; intro x hx
        simp only [decide_eq_true_eq, not_and]
        intro h1 h2
        obtain ⟨a, ha, t, ht, hc, e⟩ := H x hx h1
        exact h2 a ha ((hm _).2 ⟨t, ht, hc, e⟩)
      rw [this] at g; exact g
    · cases hf : P.mutex.find? fun g => decide (g.required ∧ ∀ a ∈ g.acts, a.id ∉ r1.nonDefault) with
      | none =>
        have := List.find?_eq_none.1 hf x hx
        simp only [decide_eq_true_eq, not_and] at this
        exact absurd (fun a ha hi => by obtain ⟨t, ht, hc, e⟩ := (hm _).1 hi; exact h2 a ha t ht hc e) (this h1)
      | some y =>
        rw [hf] at g; dsimp only at g
        rcases hq : requireGroups W r1 P.mutex s1 with ⟨e | u, s2⟩
        · exact ⟨e, s2, rfl⟩
        · rw [hq] at g
          rw [each_iff (m := actionName W) (fun a s R k => name_iff W a s R k)] at g
          rcases hn : mapX (actionName W) (y.acts.filter fun a => decide (a.help ≠ some SUPPRESS)) s1 with ⟨e | n, s3⟩
          · rw [hn, then_error] at g; cases g
          · rw [hn, then_ok] at g
            rcases hj : (joinNames (cs " ") n : M ω U PStr) s3 with ⟨e | t, s4⟩
            · rw [hj, then_error] at g; cases g
            · rw [hj, then_ok] at g; cases g

/-! ### Words that spell a namespace -/

/-- `o=v`. -/
def spell (f : List (PStr × Act U × PStr)) : List PStr := f.map fun q => q.1 ++ 61 :: q.2.2
/-- An option that stores one text as it is. -/
def Stores (P : Parser U) (o : PStr) (a : Act U) : Prop := P.optMap.lookup o = some a ∧ (∃ c ∈ P.chars, o.head? = some c) ∧ 61 ∉ o ∧ a.opts ≠ [] ∧ a.kind = .store ∧ a.nargs = .one ∧ typeFn P a.type = .ident ∧
  a.choices = .none ∧ a.deprecated = false
theorem classify_spell (h2 : ∀ q ∈ P.optMap, 61 ∉ q.1) : ∀ f : List (PStr × Act U × PStr), (∀ q ∈ f, Stores P q.1 q.2.1) →
    classify W P (spell f) = .ok (f.map fun q => ⟨q.1 ++ 61 :: q.2.2, .O, [readAs q.2.1 q.1 (some q.2.2)]⟩)
  | [], _ => rfl
  | q :: f, h => by
    have ih := classify_spell h2 f fun x hx => h x (by simp [hx])
    unfold spell at ih ⊢
    obtain ⟨a1, a2, a3, _⟩ := h q (by simp)
    have hr := read_exact W P q.1 q.2.1 (some q.2.2) a1 a2 a3 h2
    unfold written at hr
    rw [List.map_cons]; unfold classify
    have hne : q.1 ++ 61 :: q.2.2 ≠ [45, 45] := fun e => by
      have : 61 ∈ ([45, 45] : PStr) := e ▸ (by simp : 61 ∈ q.1 ++ 61 :: q.2.2)
      simp at this
    rw [if_neg hne, ih, hr]; rfl
theorem loop_spell : ∀ (f : List (PStr × Act U × PStr)) (fuel : Nat), f.length < fuel → (∀ q ∈ f, Stores P q.1 q.2.1) →
    loop P false fuel [] (f.map fun q => ⟨q.1 ++ 61 :: q.2.2, .O, [readAs q.2.1 q.1 (some q.2.2)]⟩) =
      (f.map (fun q => .opt (q.1 ++ 61 :: q.2.2) [] [⟨q.2.1, [q.2.2], some q.1⟩] none) ++ [.loose []], none)
  | [], fuel + 1, _, _ => rfl
  | q :: f, fuel + 1, h, hf => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hf q (by simp)
    have ih := loop_spell f fuel (by simp at h; omega) fun x hx => hf x (by simp [hx])
    have hm : matchArgument q.2.1 [.A] = some 1 := by
      have := optionCount U q.2.1 [.A] a4; dsimp only at this; rw [this, a6]; rfl
    have hc : ∀ l, chain P l [] q.2.1 q.1 (decide (Option.map (fun _ => [61]) (some q.2.2) = some [61])) q.2.2 = .ok ⟨[⟨q.2.1, [q.2.2], some q.1⟩], none, 0⟩ := by
      intro l; unfold chain; rw [hm]; rfl
    unfold loop
    rw [List.map_cons]
    simp only [List.dropWhile_cons, List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, false_and, and_false, planOptional, readAs]
    rw [hc]
    simp only [List.drop_zero, List.take_zero]
    unfold readAs at ih
    rw [ih]
    simp [before]
theorem values_text (a : Act U) (v : PStr) (s : St ω U) (h1 : a.nargs = .one) (h2 : typeFn P a.type = .ident) (h3 : a.choices = .none) : getValues W P a [v] s = (.ok (.str v), s) := by
  refine (((exact_of (P := fun s R k => ValuesAre W P a [v] s R k) fun s R k => values_iff W P a [v] s R k) s (.ok (.str v), s)).1 ?_).symm
  unfold ValuesAre
  simp only [h1, reduceCtorEq, and_false, ite_false, false_and]
  unfold ValueIs; rw [h2]; dsimp only
  unfold CheckIs; rw [h3]
  have : inChoices W (.str v) .none s = (.ok true, s) := rfl
  rw [this, then_ok]; rfl
theorem take_store (sub : Sub ω U) (o : PStr) (a : Act U) (v : PStr) (r : Seen) (s : St ω U) (h : Stores P o a) (hm : P.mutex = []) (hv : v ≠ SUPPRESS) :
    takeOne W P sub r ⟨a, [v], some o⟩ s = (.ok (r.with ⟨a, [v], some o⟩), { s with ns := put a.dest (.str v) s.ns }) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  refine (((exact_of (P := fun s R k => OneIs W P sub r ⟨a, [v], some o⟩ s R k) fun s R k => one_iff W P sub r _ s R k) s _).1 ?_).symm
  unfold OneIs; dsimp only
  rw [if_neg (by simp [a9])]
  unfold TakeIs; dsimp only
  rw [values_iff, values_text W P a v s a6 a7 a8, then_ok]
  have hc : conflicts P a = [] := by unfold conflicts; rw [hm]; rfl
  have h1 : ¬ isStr (.str v : Val U) = some SUPPRESS := by simpa [isStr] using hv
  have h2 : callAction W P sub a (.str v) (some o) s = (.ok (), { s with ns := put a.dest (.str v) s.ns }) := by unfold callAction; rw [a5]; rfl
  rw [hc, if_neg h1, h2, then_ok]
  simp
theorem fold_store (sub : Sub ω U) (hm : P.mutex = []) : ∀ (f : List (PStr × Act U × PStr)) (r : Seen) (s : St ω U), (∀ q ∈ f, Stores P q.1 q.2.1 ∧ q.2.2 ≠ SUPPRESS) →
    foldX (takeOne W P sub) r (f.map fun q => ⟨q.2.1, [q.2.2], some q.1⟩) s = (.ok (f.foldl (fun r q => r.with ⟨q.2.1, [q.2.2], some q.1⟩) r), { s with ns := f.foldl (fun ns q => put q.2.1.dest (.str q.2.2) ns) s.ns })
  | [], _, _, _ => rfl
  | q :: f, r, s, h => by
    rw [List.map_cons]; unfold foldX
    rw [bind_run, take_store W P sub q.1 q.2.1 q.2.2 r s (h q (by simp)).1 hm (h q (by simp)).2]
    exact fold_store sub hm f _ _ fun x hx => h x (by simp [hx])
theorem takes_spell (f : List (PStr × Act U × PStr)) (g : List (Piece U)) : takesOf (f.map (fun q => .opt (q.1 ++ 61 :: q.2.2) [] [⟨q.2.1, [q.2.2], some q.1⟩] none) ++ g) = f.map (fun q => ⟨q.2.1, [q.2.2], some q.1⟩) ++ takesOf g := by
  induction f with
  | nil => rfl
  | cons q f ih => simp only [List.map_cons, List.cons_append, takesOf, ih]; rfl
theorem extras_spell (f : List (PStr × Act U × PStr)) (g : List (Piece U)) : extras (f.map (fun q => .opt (q.1 ++ 61 :: q.2.2) [] [⟨q.2.1, [q.2.2], some q.1⟩] none) ++ g) = extras g := by
  induction f with
  | nil => rfl
  | cons q f ih => simp only [List.map_cons, List.cons_append, extras, ih]; rfl
theorem defaults_quiet (r : Seen) : ∀ (l : List (Act U)) (s : St ω U), (∀ a ∈ l, a.id ∈ r.all ∨ a.required = false ∧ isStr a.dflt = none) → defaults W P r l s = (.ok [], s)
  | [], _, _ => rfl
  | a :: l, s, h => by
    have ih := defaults_quiet r l s fun b hb => h b (by simp [hb])
    unfold defaults
    rcases h a (by simp) with h | ⟨h1, h2⟩
    · rw [if_pos h]; exact ih
    · by_cases g : a.id ∈ r.all
      · rw [if_pos g]; exact ih
      · rw [if_neg g, h1, if_neg (by simp)]
        cases hd : a.dflt with
        | str d => rw [hd] at h2; cases h2
        | _ => exact ih
theorem lookup_put (k k' : PStr) (v : Val U) : ∀ l : NS U, (put k v l).lookup k' = if k' = k then some v else l.lookup k'
  | [] => by
    unfold put
    by_cases h : k' = k
    · subst h; simp
    · have : (k' == k) = false := by simpa using h
      simp [List.lookup_cons, this, h]
  | (a, b) :: l => by
    unfold put
    by_cases h : a = k
    · subst h; rw [if_pos rfl]; by_cases g : k' = a
      · subst g; simp
      · have : (k' == a) = false := by simpa using g
        simp [List.lookup_cons, this, g]
    · rw [if_neg h, List.lookup_cons, List.lookup_cons, lookup_put k k' v l]
      by_cases g : k' = a
      · subst g; simp [h]
      · have : (k' == a) = false := by simpa using g
        simp [this]
/-- Parsing the words that spell a namespace gives this namespace. `f` says which option gets which text, in the words `option=text`. Each of these options stores one text as it is; no option string has a `=` in it; the parser has no
positionals, exclusive groups or files; and every other action is not required and has no text as its default. Then there are no extras and no error, nothing outside is called, and the attributes are set in the order of the words. So if each attribute is set once, it has its text at the
end, whatever the text is: empty, with spaces, with a `-` in front, `--` or with a `=` in it; and every other attribute is what it was. -/
def SpellLaw : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (P : Parser U) (sub : Sub ω U) (depth : Nat) (f : List (PStr × Act U × PStr)) (s : St ω U),
  P.fromfile = none → P.mutex = [] → (∀ a ∈ P.acts, a.opts ≠ []) → (∀ q ∈ P.optMap, 61 ∉ q.1) → (∀ q ∈ f, Stores P q.1 q.2.1 ∧ q.2.2 ≠ SUPPRESS) →
  (∀ a ∈ P.acts, (∃ q ∈ f, q.2.1.id = a.id) ∨ a.required = false ∧ isStr a.dflt = none) →
  let ns := f.foldl (fun ns q => put q.2.1.dest (.str q.2.2) ns) s.ns
  parseInner W P sub depth false (spell f) s = (.ok [], { s with ns := ns }) ∧
  ((f.map fun q => q.2.1.dest).Nodup → ∀ q ∈ f, ns.lookup q.2.1.dest = some (.str q.2.2)) ∧ ∀ d, (∀ q ∈ f, q.2.1.dest ≠ d) → ns.lookup d = s.ns.lookup d
theorem spellLaw : SpellLaw := by
  intro ω U _ W P sub depth f s h1 h2 h3 h4 h5 h6
  dsimp only
  have other : ∀ (f : List (PStr × Act U × PStr)) (ns : NS U) d, (∀ q ∈ f, q.2.1.dest ≠ d) → (f.foldl (fun ns q => put q.2.1.dest (.str q.2.2) ns) ns).lookup d = ns.lookup d := by
    intro f
    induction f with
    | nil => intros; rfl
    | cons q f ih =>
      intro ns d h
      rw [List.foldl_cons, ih _ d fun x hx => h x (by simp [hx]), lookup_put, if_neg fun e => h q (by simp) e.symm]
  refine ⟨?_, ?_, fun d => other f s.ns d⟩
  · have hpos : positionals P = [] := by
      unfold positionals; rw [List.filter_eq_nil_iff]; intro a ha; simpa using h3 a ha
    have hp : plan P false (f.map fun q => ⟨q.1 ++ 61 :: q.2.2, .O, [readAs q.2.1 q.1 (some q.2.2)]⟩) =
        ((f.map (fun q => .opt (q.1 ++ 61 :: q.2.2) [] [⟨q.2.1, [q.2.2], some q.1⟩] none) ++ [.loose []], none), []) := by
      unfold plan
      rw [hpos, loop_spell P f _ (by simp) fun q hq => (h5 q hq).1]
      simp only [Bool.false_eq_true, false_and, ite_false]
      rw [extras_spell]; rfl
    unfold parseInner
    rw [h1]
    dsimp only
    rw [bind_run, pure_run]; dsimp only
    rw [classify_spell W P h4 f fun q hq => (h5 q hq).1]
    dsimp only
    rw [hp]
    dsimp only
    unfold execute
    rw [takes_spell]
    simp only [takesOf, List.append_nil]
    rw [bind_run, bind_run, fold_store W P sub h2 f {} s h5]
    dsimp only
    rw [pure_run]; dsimp only
    have hall : ∀ (f : List (PStr × Act U × PStr)) (r : Seen) i, (i ∈ r.all ∨ ∃ q ∈ f, q.2.1.id = i) → i ∈ (f.foldl (fun r q => r.with ⟨q.2.1, [q.2.2], some q.1⟩) r).all := by
      intro f
      induction f with
      | nil => intro r i h; exact h.elim id fun ⟨_, h, _⟩ => by cases h
      | cons q f ih =>
        intro r i h
        refine ih _ i ?_
        rcases h with h | ⟨x, hx, e⟩
        · exact .inl (by simp [Seen.with, h])
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact .inl (by simp [Seen.with, e])
          · exact .inr ⟨x, hx, e⟩
    rw [bind_run]
    unfold requireAll
    rw [bind_run, defaults_quiet W P _ P.acts _ fun a ha => (h6 a ha).imp (fun h => hall f {} a.id (.inr h)) id]
    dsimp only
    rw [if_pos rfl, pure_run]; dsimp only
    rw [h2]; rfl
  · intro hn q hq
    have : ∀ (f : List (PStr × Act U × PStr)) (ns : NS U), (f.map fun q => q.2.1.dest).Nodup → q ∈ f → (f.foldl (fun ns q => put q.2.1.dest (.str q.2.2) ns) ns).lookup q.2.1.dest = some (.str q.2.2) := by
      intro f
      induction f with
      | nil => intro _ _ h; cases h
      | cons x f ih =>
        intro ns hn hq
        rw [List.map_cons, List.nodup_cons] at hn
        rw [List.foldl_cons]
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [other f _ _ fun y hy e => hn.1 (List.mem_map.2 ⟨y, hy, e⟩), lookup_put, if_pos rfl]
        · exact ih _ hn.2 hq
    exact this f s.ns hn hq

/-! ### `parse_args` and `parse_known_args` -/

/-- `parse_args` is `parse_known_args` where that gives no extras: the same exception, or the same namespace and state. Where it gives extras, `parse_args` is an error of `error` or an ArgumentError, unless `error` comes back. The same holds of the intermixed pair. -/
def KnownLaw : Prop := ∀ (ω U : Type) [DecidableEq U] (W : World ω U) (P : Parser U) (sub : Sub ω U) (depth : Nat) (args : Option (List PStr)) (s : St ω U),
  let same (known : Out (Exc U) (St ω U) (List PStr)) (all : Out (Exc U) (St ω U) Unit) : Prop :=
    (∀ e s', known = (.error e, s') → all = (.error e, s')) ∧ (∀ s', known = (.ok [], s') → all = (.ok (), s')) ∧
    ∀ x l s', known = (.ok (x :: l), s') → all = if P.exitOnError then run (W.error P.id (cs "unrecognized arguments: " ++ join [32] (x :: l))) s' else (.error (.arg none (cs "unrecognized arguments: " ++ join [32] (x :: l))), s')
  same (parseKnown W P sub depth args s) (parseArgs W P sub depth args s) ∧ same (parseKnownIntermixed W P sub depth args s) (parseIntermixed W P sub depth args s)
theorem knownLaw : KnownLaw := by
  intro ω U _ W P sub depth args s
  dsimp only
  unfold parseArgs parseIntermixed
  simp only [bind_run]
  have key : ∀ x l (s' : St ω U), noExtras W P (x :: l) s' = if P.exitOnError then run (W.error P.id (cs "unrecognized arguments: " ++ join [32] (x :: l))) s' else (.error (.arg none (cs "unrecognized arguments: " ++ join [32] (x :: l))), s') := by
    intro x l s'; unfold noExtras; simp only [reduceCtorEq, ite_false]; split <;> rfl
  constructor
  all_goals
    refine ⟨fun e s' h => by rw [h], fun s' h => by rw [h]; rfl, fun x l s' h => by rw [h]; exact key x l s'⟩
end
end PyLean.CoreLibs.ArgMod
