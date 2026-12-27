import PyLean.CoreLibs.TypingMod.Rows23

/-! The law of substitution for Lib/typing.py: trees of types, defined on their own, and their substitution; what the subscript of an alias gives for them. -/

namespace PyLean.CoreLibs.TypingMod.Law

open PyLean.CoreLibs.Cli (PStr cs)

variable (E : Env)

/-! ### Trees -/

/-- A type as it is written: a class; a TypeVar; `*Ts`; a ParamSpec; the list of types that is the value of a ParamSpec; `X[...]` for a class X of typing or a generic class by its number, with the name and `_inst`; `Callable[...]` with the types of the parameters and that of the result in one list. -/
inductive Tr where
  | cls (n : Nat) | var (n : Nat) | star (n : Nat) | pvar (n : Nat) | plist (l : List Tr)
  | al (o : Option Nat) (nm : Option String) (inst : Bool) (l : List Tr)
/-- What the type parameters get: a tree, a list of trees for `*Ts`, and a list or a ParamSpec for a ParamSpec. -/
structure Sub where
  tv : Nat → Tr
  ts : Nat → List Tr
  ps : Nat → Tr
variable (σ : Sub)
mutual
/-- All type parameters are replaced at the same time. The list for `*Ts` takes its place among the arguments; so does that of a ParamSpec in a Callable (`c`), and anywhere else it stays a list. -/
def subst (c : Bool) : Tr → List Tr
  | .cls n => [.cls n]
  | .var n => [σ.tv n]
  | .star n => σ.ts n
  | .pvar n => match c, σ.ps n with | true, .plist l => l | _, p => [p]
  | .plist l => [.plist (substs false l)]
  | .al o nm i l => [.al o nm i (substs o.isNone l)]
def substs (c : Bool) : List Tr → List Tr
  | [] => []
  | a :: l => subst c a ++ substs c l
end
mutual
/-- The type parameters from left to right, each time that they are there. -/
def vars : Tr → List Ob
  | .cls _ => []
  | .var n => [.tv n]
  | .star n => [.tvt n]
  | .pvar n => [.ps n]
  | .plist l | .al _ _ _ l => varss l
def varss : List Tr → List Ob
  | [] => []
  | a :: l => vars a ++ varss l
end
mutual
/-- The object of typing. -/
def emb : Tr → Ob
  | .cls n => .cls n
  | .var n => .tv n
  | .star n => .gen .unpack (.form "Unpack") [.tvt n] none true
  | .pvar n => .ps n
  | .plist l => .tup (embs l)
  | .al o nm i l => match o with
    | none => .gen .callable abcCallable (embs l) nm i
    | some k => .gen .plain (.cls k) (embs l) nm i
def embs : List Tr → List Ob
  | [] => []
  | a :: l => emb a :: embs l
end
mutual
/-- The tree is a type (0); or that or `*Ts` (1); or that or a ParamSpec (2); or that or a list of types (3). Generic, Protocol and `_TypingEllipsis` are no types, and an alias of Callable is written as such. -/
def ok : Nat → Tr → Bool
  | _, .cls n => n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 6
  | _, .var _ => true
  | k, .star _ => 1 ≤ k
  | k, .pvar _ => 2 ≤ k
  | k, .plist l => k = 3 && oks 1 l
  | _, .al o _ _ l => match o with | none => oks 2 l | some n => (decide (n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4)) && oks 3 l
def oks : Nat → List Tr → Bool
  | _, [] => true
  | k, a :: l => ok k a && oks k l
end
theorem embs_map : ∀ l, embs l = l.map emb
  | [] => rfl
  | a :: l => by rw [embs, embs_map l]; rfl
theorem embs_append (l m : List Tr) : embs (l ++ m) = embs l ++ embs m := by simp [embs_map]
theorem oks_iff (k : Nat) : ∀ l, oks k l = true ↔ ∀ a ∈ l, ok k a = true
  | [] => by simp [oks]
  | a :: l => by rw [oks, Bool.and_eq_true, oks_iff k l]; simp
theorem ok_mono {k k' : Nat} (t : Tr) (h : ok k t = true) (hk : k ≤ k') (h3 : k' ≤ 3) : ok k' t = true := by
  cases t with
  | cls n => rw [ok] at *; exact h
  | var n => rfl
  | star n => simp only [ok, decide_eq_true_eq] at *; omega
  | pvar n => simp only [ok, decide_eq_true_eq] at *; omega
  | plist l => simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at *; exact ⟨by omega, h.2⟩
  | al o nm i l => cases o <;> exact h
theorem oks_mono {k k' : Nat} (l : List Tr) (h : oks k l = true) (hk : k ≤ k') (h3 : k' ≤ 3) : oks k' l = true :=
  (oks_iff _ _).2 fun a ha => ok_mono a ((oks_iff _ _).1 h a ha) hk h3
theorem oks_append (k : Nat) (l m : List Tr) : oks k (l ++ m) = true ↔ oks k l = true ∧ oks k m = true := by
  simp only [oks_iff, List.mem_append]; exact ⟨fun h => ⟨fun a ha => h a (.inl ha), fun a ha => h a (.inr ha)⟩, fun h a ha => ha.elim (h.1 a) (h.2 a)⟩

/-! ### `__parameters__` -/

abbrev first := firstItems obEq
theorem snocInd {α : Type} {P : List α → Prop} (h0 : P []) (h1 : ∀ l x, P l → P (l ++ [x])) (l : List α) : P l := by
  rw [← l.reverse_reverse]; induction l.reverse with
  | nil => exact h0
  | cons a m ih => rw [List.reverse_cons]; exact h1 _ _ ih
theorem first_first (m l : List Ob) : first (m ++ first l) = first (m ++ l) := by
  have h : ∀ (l m : List Ob), first (m ++ first l) = first (m ++ l) := by
    intro l; induction l using snocInd with
    | h0 => intro m; rfl
    | h1 l x ih =>
      intro m; show firstItems obEq (m ++ firstItems obEq (l ++ [x])) = _
      rw [first_snoc]; split
      · rename_i hx; show first (m ++ first l) = _; rw [ih, ← List.append_assoc, first, first_snoc, if_pos]; exact (mem_first _ _).2 (List.mem_append_right _ ((mem_first _ _).1 hx))
      · rw [← List.append_assoc, ← List.append_assoc, first, first_snoc, first_snoc]; have := ih m; unfold first at this; rw [this]
  exact h l m
theorem nodup_first (l : List Ob) : (first l).Nodup := by
  induction l using snocInd with
  | h0 => exact List.nodup_nil
  | h1 l x ih =>
    unfold first at *; rw [first_snoc]; split
    · exact ih
    · rename_i h; exact List.nodup_append.2 ⟨ih, by simp, fun a ha b hb e => h (by rw [← List.mem_singleton.1 hb, ← e]; exact ha)⟩
/-- The step of the loop for a tree: its type parameters are added. -/
def Adds (v : View) (l : List Ob) : Prop := ∀ (e : Bool) (s : St) (m : List Ob), (e = false ∨ s = {}) → s.frozen = false → s.ps = first m → ∃ s', step E e false s v = .ok s' ∧ s'.frozen = false ∧ s'.ps = first (m ++ l)
theorem many_fold : ∀ (ls : List (List Ob)) (s : St) (m : List Ob), s.frozen = false → s.ps = first m →
    ∃ s', (ls.map fun l => (.ok (first l) : R (List Ob))).foldlM (fun s r => do s.adds (← r)) s = .ok s' ∧ s'.frozen = false ∧ s'.ps = first (m ++ ls.flatten)
  | [], s, m, hf, hs => ⟨s, rfl, hf, by simpa using hs⟩
  | l :: ls, s, m, hf, hs => by
    obtain ⟨s', h2, h3, h4⟩ := many_fold ls { s with ps := first (m ++ first l) } (m ++ l) hf (first_first m l)
    refine ⟨s', ?_, h3, by rw [h4, List.flatten_cons, List.append_assoc]⟩
    rw [List.map_cons, List.foldlM_cons]
    show (s.adds (first l) >>= _) = _
    rw [adds_open _ m s hf hs]; exact h2
theorem adds_many (rs : List (R (List Ob))) (ls : List (List Ob)) (h : rs = ls.map fun l => .ok (first l)) : Adds E (.many rs) ls.flatten := fun _ s m _ hf hs => by
  subst h; exact many_fold ls s m hf hs
theorem adds_sub (u : Bool) (l : List Ob) : Adds E (.sub u (first l)) l := fun e s m _ hf hs =>
  ⟨_, adds_open (first l) m { s with tvt := s.tvt || u } hf hs, hf, first_first m l⟩
theorem adds_param (t : Ob) : Adds E (.param t) [t] := by
  intro e s m he hf hs
  have hadd : ∀ s : St, s.frozen = false → s.ps = first m → s.add t = .ok { s with ps := first (m ++ [t]) } := fun s hf hs => by
    have := adds_open [t] m s hf hs; unfold St.adds at this; rw [List.foldlM_cons] at this
    cases h : s.add t with
    | error e => rw [h] at this; cases this
    | ok x => rw [h] at this; exact this
  unfold step; dsimp only
  by_cases ht : t ∈ s.ps
  · rw [if_pos ht]; exact ⟨s, rfl, hf, by unfold first at *; rw [first_snoc, ← hs, if_pos ht]⟩
  rw [if_neg ht]; rcases he with rfl | rfl
  · exact ⟨_, hadd s hf hs, hf, rfl⟩
  · cases e with
    | false => exact ⟨_, hadd {} hf hs, hf, rfl⟩
    | true =>
      rw [if_pos rfl]; rw [if_neg (by simp), if_neg (by simp)]
      exact ⟨_, hadd { dflt := _ } rfl hs, rfl, rfl⟩
theorem fold_adds (f : Tr → View) (g : Tr → List Ob) : ∀ (l : List Tr), (∀ a ∈ l, Adds E (f a) (g a)) → ∀ (s : St) (m : List Ob), s.frozen = false → s.ps = first m →
    ∃ s', (l.map f).foldlM (step E false false) s = .ok s' ∧ s'.ps = first (m ++ (l.map g).flatten)
  | [], _, s, m, _, hs => ⟨s, rfl, by simpa using hs⟩
  | a :: l, h, s, m, hf, hs => by
    obtain ⟨s1, h1, h2, h3⟩ := h a (.head _) false s m (.inl rfl) hf hs
    obtain ⟨s2, h4, h5⟩ := fold_adds f g l (fun b hb => h b (.tail _ hb)) s1 _ h2 h3
    exact ⟨s2, by rw [List.map_cons, List.foldlM_cons, h1]; exact h4, by rw [h5, List.map_cons, List.flatten_cons, List.append_assoc]⟩
theorem collect_adds (f : Tr → View) (g : Tr → List Ob) (l : List Tr) (h : ∀ a ∈ l, Adds E (f a) (g a)) : collectV E false false (l.map f) = .ok (first (l.map g).flatten) := by
  obtain ⟨s, h1, h2⟩ := fold_adds E f g l h {} [] rfl rfl
  unfold collectV; rw [h1]; show Except.ok s.ps = _; rw [h2]; rfl
theorem varss_flat : ∀ l, varss l = (l.map vars).flatten
  | [] => rfl
  | a :: l => by rw [varss, varss_flat l]; rfl
theorem isGP_ne {n : Nat} (h : n ≠ 1 ∧ n ≠ 2) : isGP (.cls n) = false := by simp [isGP, generic, protocol, h.1, h.2]
mutual
theorem adds_tree : ∀ (t : Tr) (k : Nat), ok k t = true → Adds E (view E (emb t)).1 (vars t)
  | .cls n, _, _ => fun e s m _ hf hs => ⟨s, rfl, hf, by simpa [vars] using hs⟩
  | .var n, _, _ => adds_param E (.tv n)
  | .pvar n, _, _ => adds_param E (.ps n)
  | .star n, _, _ => adds_sub E true [.tvt n]
  | .plist l, k, h => by
    rw [ok, Bool.and_eq_true] at h
    rw [emb, (viewsAre E).2.1, vars, varss_flat]
    refine adds_many E _ _ ?_
    have := adds_trees l 1 h.2
    rw [embs_map, List.map_map]; rw [List.map_map]
    refine List.map_congr_left fun a ha => ?_
    show collect E true false [emb a] = _
    unfold collect collectV; rw [views_map]
    obtain ⟨s, h1, _, h3⟩ := this a ha true {} [] (.inr rfl) rfl rfl
    show ((List.foldlM (step E true false) {} [(view E (emb a)).1]) >>= fun s => pure s.ps) = _
    rw [List.foldlM_cons, h1]; show Except.ok s.ps = _; rw [h3]; rfl
  | .al o nm i l, k, h => by
    have hl : ∃ k', oks k' l = true := by cases o with
      | none => exact ⟨2, h⟩
      | some n => rw [ok, Bool.and_eq_true] at h; exact ⟨3, h.2⟩
    obtain ⟨k', hl⟩ := hl
    have hc : collect E false false (embs l) = .ok (first (varss l)) := by
      unfold collect; rw [views_map, varss_flat, List.map_map, embs_map, List.map_map]
      exact collect_adds E _ _ l (adds_trees l k' hl)
    cases o with
    | none => rw [emb, (viewsAre E).2.2.2.1 .callable abcCallable _ nm i _ hc (.inl (by decide))]; exact adds_sub E false _
    | some n =>
      have hn : isGP (.cls n) = false := by rw [ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact isGP_ne ⟨h.1.1, h.1.2.1⟩
      rw [emb, (viewsAre E).2.2.2.1 .plain (.cls n) _ nm i _ (by rw [hn]; exact hc) (.inl (by decide)), hn]; exact adds_sub E false _
theorem adds_trees : ∀ (l : List Tr) (k : Nat), oks k l = true → ∀ a ∈ l, Adds E (view E (emb a)).1 (vars a)
  | [], _, _, _, h => by cases h
  | b :: l, k, h, a, ha => by
    rw [oks, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ha with ha | ha
    · rw [ha]; exact adds_tree b k h.1
    · exact adds_trees l k h.2 a ha
end
theorem collect_trees (l : List Tr) (k : Nat) (h : oks k l = true) : collect E false false (embs l) = .ok (first (varss l)) := by
  unfold collect; rw [views_map, varss_flat, List.map_map, embs_map, List.map_map]
  exact collect_adds E _ _ l (adds_trees E l k h)
/-- The arguments of an alias may be such trees. -/
def lvl (o : Option Nat) : Nat := if o.isNone then 2 else 3
theorem ok_al {k : Nat} {o : Option Nat} {nm i l} (h : ok k (.al o nm i l) = true) : oks (lvl o) l = true ∧ ∀ n, o = some n → n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 4 := by
  cases o with
  | none => exact ⟨h, fun _ h => by cases h⟩
  | some n => rw [ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.2, fun m e => by cases e; exact h.1⟩
def kindOf (o : Option Nat) : Kind := if o.isNone then .callable else .plain
def orgOf : Option Nat → Ob
  | none => abcCallable
  | some n => .cls n
theorem emb_al (o : Option Nat) (nm i l) : emb (.al o nm i l) = .gen (kindOf o) (orgOf o) (embs l) nm i := by cases o <;> rfl
theorem org_gp {k : Nat} {o : Option Nat} {nm i l} (h : ok k (.al o nm i l) = true) : isGP (orgOf o) = false := by
  cases o with
  | none => rfl
  | some n => exact isGP_ne ⟨((ok_al h).2 n rfl).1, ((ok_al h).2 n rfl).2.1⟩
/-- The parameters of the alias are those of the tree, each once, in the order of their first appearance. -/
theorem params_al {k : Nat} {o : Option Nat} {nm i l} (h : ok k (.al o nm i l) = true) : params E (emb (.al o nm i l)) = first (varss l) := by
  have hc := collect_trees E l _ (ok_al h).1
  have hg := org_gp h; unfold collect at hc
  cases o <;> (rw [emb_al]; show (match collectV E (isGP (orgOf _)) false _ with | .ok l => l | .error _ => []) = _; rw [hg, hc])
end PyLean.CoreLibs.TypingMod.Law
