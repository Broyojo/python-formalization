import PyLean.CoreLibs.ConfigMod.OptLaws

/-! What `_CommentSpec.strip` leaves of a line, and what the expressions for `%(name)s`, `${name}` and `get...` match, said without an expression. -/

namespace PyLean.CoreLibs.ConfigMod

open PyLean PyLean.CoreLibs.Cli
set_option linter.unusedSimpArgs false

theorem any_and (b : Bool) (f : PStr → Bool) : ∀ l : List PStr, (l.any fun p => b && f p) = (b && l.any f)
  | [] => by simp
  | p :: l => by rw [List.any_cons, any_and b f l, List.any_cons]; cases b <;> simp
theorem any_or (f g : PStr → Bool) : ∀ l : List PStr, (l.any fun p => f p || g p) = (l.any f || l.any g)
  | [] => rfl
  | p :: l => by rw [List.any_cons, any_or f g l, List.any_cons, List.any_cons]; cases f p <;> cases g p <;> simp
def begins (ps : List PStr) (s : PStr) : Bool := ps.any (·.isPrefixOf s)
/-- The text before the first of the prefixes that is at the beginning or after white space. -/
def cutInline (ps : List PStr) : Bool → PStr → PStr
  | afterWhite, [] => []
  | afterWhite, c :: s => if afterWhite && begins ps (c :: s) then [] else c :: cutInline ps (isS c) s

theorem m_some {A : Type} (P : A → Prop) : ∀ (r : Rx) (s : Pos) (k : Pos → Option A), (∀ s' a, s'.rest <:+ s.rest → k s' = some a → P a) → ∀ a, r.m s k = some a → P a
  | .eps, s, k, h => fun a e => h s a (List.suffix_refl _) e
  | .sat p, s, k, h => by
    obtain ⟨pos, rest, caps⟩ := s
    cases rest with
    | nil => intro a e; cases e
    | cons c t =>
      intro a e; simp only [Rx.m] at e; split at e
      · exact h _ a (List.suffix_cons c t) e
      · cases e
  | .seq a b, s, k, h => m_some P a s _ fun s' x hs e => m_some P b s' k (fun s'' y hs' => h s'' y (hs'.trans hs)) x e
  | .alt a b, s, k, h => by
    intro x e; rw [alt_m, Option.or_eq_some_iff] at e
    rcases e with e | ⟨_, e⟩
    · exact m_some P a s k h x e
    · exact m_some P b s k h x e
  | .grp n r, s, k, h => m_some P r s _ fun s' x hs => h _ x hs
  | .bol, s, k, h => by intro x e; rw [bol_m] at e; split at e; exact h s x (List.suffix_refl _) e; cases e
  | .eol, s, k, h => by intro x e; rw [eol_m] at e; split at e; exact h s x (List.suffix_refl _) e; cases e
  | .nla r, s, k, h => by intro x e; simp only [Rx.m] at e; split at e; cases e; exact h s x (List.suffix_refl _) e
  | .star r, s, k, h => by
    rw [Rx.m]
    have : ∀ n s, (∀ (s' : Pos) a, s'.rest <:+ s.rest → k s' = some a → P a) → ∀ a, starM r.m n s k = some a → P a := by
      intro n
      induction n with
      | zero => intro s h a; exact h s a (List.suffix_refl _)
      | succ n ih =>
        intro s h a e
        unfold starM at e
        rw [Option.or_eq_some_iff] at e
        rcases e with e | ⟨_, e⟩
        · refine m_some P r s _ (fun s' x hs e => ?_) a e
          split at e
          · cases e
          · exact ih s' (fun s'' y hs' => h s'' y (hs'.trans hs)) x e
        · exact h s a (List.suffix_refl _) e
    exact this _ s h
theorem subGo_nil (r : Rx) : ∀ n adv (s : Pos), s.rest = [] → r.subGo n adv s = []
  | 0, _, s, h => h
  | n + 1, a, ⟨pos, [], caps⟩, h => by
    generalize hs : (⟨pos, [], caps⟩ : Pos) = s at *
    unfold Rx.subGo Rx.search
    cases e : r.m s fun e => if a ∧ e.pos = s.pos then none else some e with
    | some x =>
      have : x.rest = [] := by
        have := m_some (fun x : Pos => x.rest <:+ s.rest) r s _ (fun s' y hs e => by split at e; cases e; cases e; exact hs) x e
        rw [h] at this; exact List.suffix_nil.1 this
      exact subGo_nil r n _ _ this
    | none => subst hs; rfl
theorem suffix_noNl {a b : PStr} (h : a <:+ b) (n : 10 ∉ b) : 10 ∉ a := fun m => n (h.subset m)
theorem dots_top {A : Type} (s : Pos) (k : Pos → Option A) (r : A) (h : 10 ∉ s.rest) (hk : k (adv s s.rest.length) = some r) : (Rx.star dot).m s k = some r := by
  unfold dot; rw [star_sat, noNl_all _ h]; exact downFrom_top _ _ _ hk
/-- The end of the text, with some groups. -/
def AtEnd (s e : Pos) : Prop := e.pos = s.pos + s.rest.length ∧ e.rest = []
theorem lit_dots (p : PStr) (s : Pos) (f : Pos → Pos) (hf : ∀ e, (f e).pos = e.pos ∧ (f e).rest = e.rest) (h : 10 ∉ s.rest) :
    if p.isPrefixOf s.rest then ∃ e, AtEnd s e ∧ (lit p).m s (fun s => (Rx.star dot).m s fun e => some (f e)) = some e
    else (lit p).m s (fun s => (Rx.star dot).m s fun e => some (f e)) = none := by
  rw [lit_m]
  split
  · next g =>
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 g
    refine ⟨_, ?_, dots_top _ _ _ (suffix_noNl (List.drop_suffix _ _) h) rfl⟩
    have := congrArg List.length ht
    rw [List.length_append] at this
    simp only [AtEnd, hf, adv, List.length_drop, List.drop_length, and_true]
    exact ⟨by omega, by rw [← List.length_drop, List.drop_length]⟩
  · rfl
def hitFull (p : PStr) (s : Pos) : Bool := decide (s.pos = 0) && p.isPrefixOf s.rest
def hitInline (p : PStr) (s : Pos) : Bool := (decide (s.pos = 0) && p.isPrefixOf s.rest) || (match s.rest with | c :: t => isS c && p.isPrefixOf t | [] => false)
theorem full_m (p : PStr) (s : Pos) (h : 10 ∉ s.rest) : if hitFull p s then ∃ e, AtEnd s e ∧ (fullRx p).m s some = some e else (fullRx p).m s some = none := by
  unfold fullRx hitFull
  rw [seq_m, bol_m]
  by_cases z : s.pos = 0
  · simp only [z, decide_true, Bool.true_and, ite_true, seq_m, grp_m]
    have := lit_dots p s (fun e => e) (fun _ => ⟨rfl, rfl⟩) h
    rw [lit_m] at this ⊢
    split
    · next g =>
      obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.1 g
      refine ⟨_, ?_, dots_top _ _ _ (suffix_noNl (List.drop_suffix _ _) h) rfl⟩
      have := congrArg List.length ht
      rw [List.length_append] at this
      simp only [AtEnd, adv, List.length_drop, List.drop_length, and_true]
      exact ⟨by omega, by rw [← List.length_drop, List.drop_length]⟩
    · rfl
  · simp [z]
theorem inline_m (p : PStr) (s : Pos) (h : 10 ∉ s.rest) : if hitInline p s then ∃ e, AtEnd s e ∧ (inlineRx p).m s some = some e else (inlineRx p).m s some = none := by
  unfold inlineRx hitInline
  have key : ∀ s : Pos, 10 ∉ s.rest → if p.isPrefixOf s.rest then ∃ e, AtEnd s e ∧ (Rx.grp "2" (.seq (lit p) (.star dot))).m s some = some e
      else (Rx.grp "2" (.seq (lit p) (.star dot))).m s some = none := by
    intro s h; rw [grp_m, seq_m]; exact lit_dots p s _ (fun _ => ⟨rfl, rfl⟩) h
  rw [seq_m, grp_m, alt_m, bol_m]
  generalize (Rx.grp "2" (.seq (lit p) (.star dot))) = G at *
  have hb := key { s with caps := ("1", s.rest.take (s.pos - s.pos)) :: s.caps } h
  dsimp only at hb
  obtain ⟨pos, rest, caps⟩ := s
  dsimp only at *
  have white : if (match rest with | c :: t => isS c && p.isPrefixOf t | [] => false) then ∃ e, AtEnd ⟨pos, rest, caps⟩ e ∧
        space.m ⟨pos, rest, caps⟩ (fun s' => G.m { s' with caps := ("1", rest.take (s'.pos - pos)) :: s'.caps } some) = some e
      else space.m ⟨pos, rest, caps⟩ (fun s' => G.m { s' with caps := ("1", rest.take (s'.pos - pos)) :: s'.caps } some) = none := by
    cases rest with
    | nil => simp [space, Rx.m]
    | cons c t =>
      simp only [space, Rx.m]
      by_cases g : isS c = true
      · have := key ⟨pos + 1, t, ("1", (c :: t).take (pos + 1 - pos)) :: caps⟩ (fun m => h (by simp [m]))
        simp only [g, Bool.true_and, ite_true]
        simp only [AtEnd, List.length_cons] at this ⊢
        simpa [Nat.add_assoc, Nat.add_comm 1] using this
      · simp [g]
  by_cases z : pos = 0
  · simp only [z, decide_true, Bool.true_and, ite_true] at *
    by_cases g : p.isPrefixOf rest = true
    · simp only [g, ite_true, Bool.true_or] at hb ⊢
      obtain ⟨e, h1, h2⟩ := hb
      exact ⟨e, h1, by rw [h2]; rfl⟩
    · simp only [g, ite_false, Bool.false_eq_true, Bool.false_or] at hb ⊢
      rw [hb, Option.none_or]; exact white
  · simp only [z, decide_false, Bool.false_and, Bool.false_or, ite_false, Option.none_or]; exact white
/-- A comment begins here. -/
def hit (full inline : List PStr) (s : Pos) : Bool := full.any (hitFull · s) || inline.any (hitInline · s)
theorem comment_m (full inline : List PStr) (s : Pos) (h : 10 ∉ s.rest) (ne : full ++ inline ≠ []) :
    if hit full inline s then ∃ e, AtEnd s e ∧ (commentRx full inline).m s some = some e else (commentRx full inline).m s some = none := by
  have hl : ∀ (l : List Rx) (f : Rx → Bool), (∀ r ∈ l, if f r then ∃ e, AtEnd s e ∧ r.m s some = some e else r.m s some = none) →
      if l.any f then ∃ e, AtEnd s e ∧ (l.findSome? fun r => r.m s some) = some e else (l.findSome? fun r => r.m s some) = none := by
    intro l f
    induction l with
    | nil => simp
    | cons r l ih =>
      intro H
      have h1 := H r (by simp)
      have h2 := ih fun r hr => H r (by simp [hr])
      by_cases g : f r = true
      · simp only [g, ite_true, List.any_cons, Bool.true_or] at h1 ⊢
        obtain ⟨e, e1, e2⟩ := h1
        exact ⟨e, e1, by rw [List.findSome?_cons, e2]⟩
      · simp only [g, ite_false, List.any_cons, Bool.false_or, Bool.false_eq_true] at h1 ⊢
        rw [List.findSome?_cons, h1]; exact h2
  unfold commentRx
  rw [oneOf_m _ _ _ (by simpa using ne), List.findSome?_append]
  have a1 : if full.any (hitFull · s) then ∃ e, AtEnd s e ∧ ((full.map fullRx).findSome? fun r => r.m s some) = some e else ((full.map fullRx).findSome? fun r => r.m s some) = none := by
    clear ne
    induction full with
    | nil => simp
    | cons p l ih =>
      have h1 := full_m p s h
      by_cases g : hitFull p s = true
      · simp only [g, ite_true, List.any_cons, Bool.true_or] at h1 ⊢
        obtain ⟨e, e1, e2⟩ := h1
        exact ⟨e, e1, by rw [List.map_cons, List.findSome?_cons, e2]⟩
      · simp only [g, ite_false, List.any_cons, Bool.false_or, Bool.false_eq_true] at h1 ⊢
        rw [List.map_cons, List.findSome?_cons, h1]; exact ih
  have a2 : if inline.any (hitInline · s) then ∃ e, AtEnd s e ∧ ((inline.map inlineRx).findSome? fun r => r.m s some) = some e else ((inline.map inlineRx).findSome? fun r => r.m s some) = none := by
    clear ne a1
    induction inline with
    | nil => simp
    | cons p l ih =>
      have h1 := inline_m p s h
      by_cases g : hitInline p s = true
      · simp only [g, ite_true, List.any_cons, Bool.true_or] at h1 ⊢
        obtain ⟨e, e1, e2⟩ := h1
        exact ⟨e, e1, by rw [List.map_cons, List.findSome?_cons, e2]⟩
      · simp only [g, ite_false, List.any_cons, Bool.false_or, Bool.false_eq_true] at h1 ⊢
        rw [List.map_cons, List.findSome?_cons, h1]; exact ih
  unfold hit
  by_cases g : full.any (hitFull · s) = true
  · simp only [g, ite_true, Bool.true_or] at a1 ⊢
    obtain ⟨e, e1, e2⟩ := a1
    exact ⟨e, e1, by rw [e2]; rfl⟩
  · simp only [g, ite_false, Bool.false_or, Bool.false_eq_true] at a1 ⊢
    rw [a1, Option.none_or]; exact a2
/-- What is before the first comment. -/
def beforeHit (full inline : List PStr) : PStr → Nat → PStr
  | [], _ => []
  | c :: t, i => if hit full inline ⟨i, c :: t, []⟩ then [] else c :: beforeHit full inline t (i + 1)
theorem hit_caps (full inline : List PStr) (i : Nat) (t : PStr) (c c' : List (String × PStr)) : hit full inline ⟨i, t, c⟩ = hit full inline ⟨i, t, c'⟩ := rfl
theorem search_hit (full inline : List PStr) (ne : full ++ inline ≠ []) : ∀ (rest : PStr) (i : Nat) (caps : List (String × PStr)), 10 ∉ rest →
    (∃ e, (commentRx full inline).search false ⟨i, rest, caps⟩ = some (beforeHit full inline rest i, e) ∧ e.rest = []) ∨
    ((commentRx full inline).search false ⟨i, rest, caps⟩ = none ∧ beforeHit full inline rest i = rest)
  | rest, i, caps, h => by
    have m := comment_m full inline ⟨i, rest, caps⟩ h ne
    have k : (fun e : Pos => if (false = true) ∧ e.pos = i then none else some e) = some := by funext e; simp
    unfold Rx.search
    dsimp only
    rw [k]
    by_cases g : hit full inline ⟨i, rest, caps⟩ = true
    · simp only [g, ite_true] at m
      obtain ⟨e, e1, e2⟩ := m
      left
      refine ⟨e, ?_, e1.2⟩
      rw [e2]
      cases rest with
      | nil => rfl
      | cons c t => rw [hit_caps _ _ _ _ caps []] at g; simp [beforeHit, g]
    · simp only [g, ite_false, Bool.false_eq_true] at m
      rw [m]
      cases rest with
      | nil => right; exact ⟨rfl, rfl⟩
      | cons c t =>
        rw [hit_caps _ _ _ _ caps []] at g
        have ih := search_hit full inline ne t (i + 1) caps fun m => h (by simp [m])
        simp only [beforeHit, g, ite_false, Bool.false_eq_true]
        rcases ih with ⟨e, h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨e, by simp [h1], h2⟩
        · right; simp [h1, h2]
theorem sub_hit (full inline : List PStr) (ne : full ++ inline ≠ []) (s : PStr) (h : 10 ∉ s) : (commentRx full inline).sub s = beforeHit full inline s 0 := by
  unfold Rx.sub Rx.subGo
  rcases search_hit full inline ne s 0 [] h with ⟨e, h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; dsimp only; rw [subGo_nil _ _ _ { e with caps := [] } h2, List.append_nil]
  · rw [h1, h2]
theorem sub_eps : ∀ (n i : Nat) (s : PStr), 2 * s.length < n → Rx.eps.subGo n false ⟨i, s, []⟩ = s ∧ Rx.eps.subGo n true ⟨i, s, []⟩ = s
  | 0, _, _, h => by omega
  | 1, i, s, h => by
    have : s = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; exact ⟨subGo_nil _ _ _ _ rfl, subGo_nil _ _ _ _ rfl⟩
  | n + 2, i, [], h => ⟨subGo_nil _ _ _ _ rfl, subGo_nil _ _ _ _ rfl⟩
  | n + 2, i, c :: s, h => by
    have ih := sub_eps n (i + 1) s (by simp at h; omega)
    have a2 : Rx.eps.subGo (n + 1) true ⟨i, c :: s, []⟩ = c :: Rx.eps.subGo n true ⟨i + 1, s, []⟩ := by
      rw [Rx.subGo, Rx.search]; simp [eps_m]; rw [Rx.search]; simp [eps_m]
    have a1 : ∀ m, Rx.eps.subGo (m + 1) false ⟨i, c :: s, []⟩ = Rx.eps.subGo m true ⟨i, c :: s, []⟩ := by
      intro m; rw [Rx.subGo, Rx.search]; simp [eps_m]
    have a3 : Rx.eps.subGo (n + 2) true ⟨i, c :: s, []⟩ = c :: Rx.eps.subGo (n + 1) true ⟨i + 1, s, []⟩ := by
      rw [Rx.subGo, Rx.search]; simp [eps_m]; rw [Rx.search]; simp [eps_m]
    exact ⟨by rw [a1, a2, ih.2], by rw [a3, (sub_eps (n + 1) (i + 1) s (by simp at h; omega)).2]⟩
theorem rstrip_white (a : PStr) (c : Nat) (h : isS c = true) : rstrip (a ++ [c]) = rstrip a := by simp [rstrip, h]
theorem before_cut (full inline : List PStr) : ∀ (s a : PStr) (i : Nat), i ≠ 0 → rstrip (a ++ beforeHit full inline s i) = rstrip (a ++ cutInline inline false s)
  | [], a, i, _ => rfl
  | c :: s, a, i, z => by
    unfold beforeHit cutInline
    have e : hit full inline ⟨i, c :: s, []⟩ = (isS c && begins inline s) := by
      unfold hit hitFull hitInline begins
      simp only [z, decide_false, Bool.false_and, Bool.false_or, any_and]
      simp
    rw [e]
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    by_cases w : isS c = true
    · by_cases b : begins inline s = true
      · simp only [w, b, Bool.and_self, ite_true, List.append_nil]
        have : cutInline inline true s = [] := by cases s <;> simp [cutInline, b]
        rw [this, rstrip_white _ _ w]
      · simp only [w, b, Bool.and_false, Bool.false_eq_true, ite_false, Bool.true_and]
        have := before_cut full inline s (a ++ [c]) (i + 1) (by omega)
        have q : cutInline inline true s = cutInline inline false s := by cases s <;> simp [cutInline, b]
        rw [q]; simpa using this
    · simp only [w, Bool.false_and, Bool.false_eq_true, ite_false]
      have := before_cut full inline s (a ++ [c]) (i + 1) (by omega)
      simpa [w] using this
/-- A line is empty if one of the prefixes for whole lines is at its beginning; else it is the text before the first inline prefix that is at the beginning or
after white space, without the white space at its end. -/
theorem comment_law (full inline : List PStr) (s : PStr) (h : 10 ∉ s) : commentStrip full inline s = if begins full s then [] else rstrip (cutInline inline true s) := by
  unfold commentStrip
  by_cases ne : full ++ inline = []
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 ne
    have : ∀ b s, cutInline [] b s = s := by
      intro b s; induction s generalizing b with
      | nil => rfl
      | cons c s ih => simp [cutInline, begins, ih]
    simp only [begins, List.any_nil, Bool.false_eq_true, ite_false, this]
    show rstrip (Rx.eps.sub s) = _
    rw [Rx.sub, (sub_eps _ 0 s (by omega)).1]
  · rw [sub_hit full inline ne s h]
    have hf : full.any (hitFull · ⟨0, s, []⟩) = begins full s := by simp [hitFull, begins]
    cases s with
    | nil => simp [beforeHit, cutInline]; intro; rfl
    | cons c s =>
      unfold beforeHit hit
      rw [hf]
      by_cases g : begins full (c :: s) = true
      · simp [g]; rfl
      · have e : inline.any (hitInline · ⟨0, c :: s, []⟩) = (begins inline (c :: s) || (isS c && begins inline s)) := by
          unfold hitInline begins
          simp only [decide_true, Bool.true_and]
          rw [any_or, any_and]
        rw [e]
        simp only [g, Bool.false_or, Bool.false_eq_true, ite_false]
        unfold cutInline
        simp only [Bool.true_and]
        by_cases b : begins inline (c :: s) = true
        · simp [b]
        · simp only [b, Bool.false_or, Bool.false_eq_true, ite_false]
          by_cases w : isS c = true
          · by_cases b2 : begins inline s = true
            · simp only [w, b2, Bool.and_self, ite_true]
              have : cutInline inline true s = [] := by cases s <;> simp [cutInline, b2]
              rw [this]; exact (rstrip_white [] c w).symm
            · simp only [w, b2, Bool.and_false, Bool.false_eq_true, ite_false]
              have q : cutInline inline true s = cutInline inline false s := by cases s <;> simp [cutInline, b2]
              rw [q]; simpa using before_cut full inline s [c] 1 (by omega)
          · simp only [w, Bool.false_and, Bool.false_eq_true, ite_false]
            simpa using before_cut full inline s [c] 1 (by omega)
end PyLean.CoreLibs.ConfigMod
