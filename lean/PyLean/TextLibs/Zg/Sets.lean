import PyLean.TextLibs.Zg.Law

/-! `Translator('/').translate(pattern)` for patterns with sets `[...]` -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PyLean.TextLibs.Zg

open PyLean PyLean.JsonMod PyLean.JsonMod.Any PyLean.TextLibs.Gp

/-- A character, or a set with the text between its brackets -/
inductive Tok | ch (c : Nat) | set (b : PStr)
deriving DecidableEq, Repr
/-- The text up to the first closing bracket, and what is behind it -/
def cut : PStr → Option (PStr × PStr)
  | [] => none
  | c :: u => if c = 93 then some ([], u) else (cut u).map fun p => (c :: p.1, p.2)
theorem cut_len : ∀ {u p}, cut u = some p → p.2.length < u.length
  | [], p, h => by cases h
  | c :: u, p, h => by
    rw [cut] at h; split at h
    · cases h; simp
    · cases e : cut u with
      | none => rw [e] at h; cases h
      | some q => rw [e] at h; cases h; have := cut_len e; simp; omega
/-- The pattern as characters and sets. A `[` with no `]` behind it is a character. -/
def toks : PStr → List Tok
  | [] => []
  | c :: u => if c = 91 then match h : cut u with
      | some p => .set p.1 :: toks p.2
      | none => .ch 91 :: toks u
    else .ch c :: toks u
termination_by t => t.length
decreasing_by all_goals (first | (have := cut_len h; simp; omega) | simp)
theorem toks_nil : toks [] = [] := by rw [toks]
theorem toks_ch {c u} (h : c ≠ 91) : toks (c :: u) = .ch c :: toks u := by rw [toks, if_neg h]
theorem toks_set {u p} (h : cut u = some p) : toks (91 :: u) = .set p.1 :: toks p.2 := by
  rw [toks, if_pos rfl]; split
  · next q e => rw [h] at e; cases e; rfl
  · next e => rw [h] at e; cases e
theorem toks_open {u} (h : cut u = none) : toks (91 :: u) = .ch 91 :: toks u := by
  rw [toks, if_pos rfl]; split
  · next q e => rw [h] at e; cases e
  · rfl
/-- A set that is read as it looks: no slash (the pattern is cut there first), no line feed, no backslash, and not `[]` or `[^]`, where the closing bracket would be taken for a member -/
def SetOk (b : PStr) : Prop := b ≠ [] ∧ b ≠ [94] ∧ 47 ∉ b ∧ 10 ∉ b ∧ 92 ∉ b
instance (b) : Decidable (SetOk b) := inferInstanceAs (Decidable (_ ∧ _))
def SetsOk (t : PStr) : Prop := ∀ b, .set b ∈ toks t → SetOk b

/-- The text for one token: a set is copied as it is. -/
def tokText : Tok → PStr
  | .ch c => charText c
  | .set b => 91 :: (b ++ [93])
def segTextS (s : PStr) : PStr := if s = cs "*" then cs "[^/][^/]*" else if s = cs "**" then cs ".*" else (toks s).flatMap tokText

/-! ### The runs between the sets -/
def twoK : List Tok → PStr
  | .ch 42 :: .ch 42 :: t => cs ".*" ++ twoK t
  | c :: t => tokText c ++ twoK t
  | [] => []
theorem twoK_cons (c : Tok) (t) (h : ¬∃ u, c = .ch 42 ∧ t = .ch 42 :: u) : twoK (c :: t) = tokText c ++ twoK t := by
  rw [twoK]; intro u h1 h2; exact h ⟨u, h1, h2⟩
theorem twoK_app (K : List Tok) (hK : ∀ u, K ≠ .ch 42 :: u) : ∀ (n : Nat) (r : PStr), r.length ≤ n → twoK (r.map .ch ++ K) = twoT charText r ++ twoK K
  | _, [], _ => rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, c :: r, h => by
    have h' : r.length ≤ n := by simpa using h
    by_cases hc : ∃ u, c = 42 ∧ r = 42 :: u
    · obtain ⟨u, rfl, rfl⟩ := hc
      show cs ".*" ++ twoK (u.map .ch ++ K) = (cs ".*" ++ twoT charText u) ++ _
      rw [twoK_app K hK n u (by simp at h'; omega), List.append_assoc]
    · rw [two_cons _ _ _ hc, List.map_cons, List.cons_append, twoK_cons, twoK_app K hK n r h', List.append_assoc]; rfl
      rintro ⟨u, h1, h2⟩
      cases r with
      | nil => exact hK u h2
      | cons d r => cases h1; cases h2; exact hc ⟨r, rfl, rfl⟩
theorem cut_none : ∀ {u}, cut u = none ↔ 93 ∉ u
  | [] => by simp [cut]
  | c :: u => by
    rw [cut]; have := @cut_none u
    by_cases h : c = 93
    · simp [h]
    · rw [if_neg h, Option.map_eq_none_iff, this]; simp [Ne.symm h]
theorem setEnd_cut : ∀ {u p}, cut u = some p → 10 ∉ p.1 → setEnd u = some p
  | [], p, h, _ => by cases h
  | c :: u, p, h, hn => by
    rw [cut] at h; split at h
    · next e => subst e; cases h; rfl
    · next e =>
      cases e2 : cut u with
      | none => rw [e2] at h; cases h
      | some q =>
        rw [e2] at h; cases h
        simp only [List.mem_cons, not_or] at hn
        rw [setEnd]
        · rw [if_neg (Ne.symm hn.1), setEnd_cut e2 hn.2]; rfl
        · exact e
theorem setEnd_none : ∀ {u}, 93 ∉ u → setEnd u = none
  | [], _ => rfl
  | c :: u, h => by
    simp only [List.mem_cons, not_or] at h
    rw [setEnd]
    · rw [setEnd_none h.2]; split <;> rfl
    · exact Ne.symm h.1
theorem toks_plain : ∀ u : PStr, 93 ∉ u → toks u = u.map .ch
  | [], _ => toks_nil
  | c :: u, h => by
    simp only [List.mem_cons, not_or] at h
    by_cases e : c = 91
    · subst e; rw [toks_open (cut_none.2 h.2), toks_plain u h.2]; rfl
    · rw [toks_ch e, toks_plain u h.2]; rfl
theorem toks_run : ∀ (r t : PStr), 91 ∉ r → toks (r ++ t) = r.map .ch ++ toks t
  | [], _, _ => rfl
  | c :: r, t, h => by
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, toks_ch (Ne.symm h.1), toks_run r t h.2]; rfl
theorem find_sets : ∀ (n : Nat) (t : PStr), t.length ≤ n → SetsOk t → (findT n t).flatMap pieceT = twoK (toks t)
  | 0, [], _, _ => by rw [toks_nil]; rfl
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, [], _, _ => by rw [toks_nil]; rfl
  | n + 1, c :: u, h, ok => by
    have hu : u.length ≤ n := by simpa using h
    by_cases hc : c = 91
    · subst hc
      cases e : cut u with
      | some p =>
        have e1 := toks_set e
        have o := ok p.1 (by rw [e1]; simp)
        have : findT (n + 1) (91 :: u) = (some (91 :: (p.1 ++ [93])), 91 :: (p.1 ++ [93])) :: findT n p.2 := by
          simp only [findT, if_true, setEnd_cut e o.2.2.2.1]
        rw [this, List.flatMap_cons, find_sets n p.2 (by have := cut_len e; omega) (fun b hb => ok b (by rw [e1]; simp [hb])), e1, twoK_cons _ _ (by rintro ⟨_, h, _⟩; cases h)]; rfl
      | none =>
        have h93 := cut_none.1 e
        have : findT (n + 1) (91 :: u) = [(none, 91 :: u)] := by
          simp only [findT, if_true, setEnd_none h93]; rw [if_neg (by simpa using h93)]
        rw [this, List.flatMap_singleton, piece_eq, toks_plain _ (by simpa using h93)]
        have := twoK_app [] (by simp) _ (91 :: u) (Nat.le_refl _)
        simpa [twoK] using this.symm
    · have a := (List.takeWhile_append_dropWhile (p := (· != 91)) (l := c :: u))
      have b : 91 ∉ (c :: u).takeWhile (· != 91) := fun h => by
        have := List.all_eq_true.1 (List.all_takeWhile (p := (· != 91)) (l := c :: u)) _ h; simp at this
      have d : findT (n + 1) (c :: u) = (none, (c :: u).takeWhile (· != 91)) :: findT n ((c :: u).dropWhile (· != 91)) := by
        show (if c = 91 then _ else _) = _; rw [if_neg hc]
      have e := toks_run _ ((c :: u).dropWhile (· != 91)) b
      rw [a] at e
      have l : ((c :: u).dropWhile (· != 91)).length ≤ n := by
        rw [List.dropWhile_cons, if_pos (by simpa using hc)]; exact Nat.le_trans (List.dropWhile_suffix _).length_le hu
      rw [d, List.flatMap_cons, piece_eq, find_sets n _ l (fun b hb => ok b (by rw [e]; simp [hb])), e, twoK_app _ _ _ _ (Nat.le_refl _)]
      intro v hv
      cases g : (c :: u).dropWhile (· != 91) with
      | nil => rw [g, toks_nil] at hv; cases hv
      | cons x y =>
        have := List.head_dropWhile_not (· != 91) (l := c :: u) (by rw [g]; simp)
        simp only [g, List.head_cons, bne_eq_false_iff_eq] at this; subst this
        rw [g] at hv
        cases q : cut y with
        | some p => rw [toks_set q] at hv; cases hv
        | none => rw [toks_open q] at hv; cases hv

/-! ### Segments -/
/-- An open bracket is left in `s`. -/
def Open (s : PStr) : Prop := .ch 91 ∈ toks s
theorem cut_app_some : ∀ {u p} (r : PStr), cut u = some p → cut (u ++ r) = some (p.1, p.2 ++ r)
  | [], _, _, h => by cases h
  | c :: u, p, r, h => by
    rw [cut] at h; rw [List.cons_append, cut]; split at h
    · next e => cases h; rw [if_pos e]
    · next e =>
      cases g : cut u with
      | none => rw [g] at h; cases h
      | some q => rw [g] at h; cases h; rw [if_neg e, cut_app_some r g]; rfl
theorem toks_app (r : PStr) : ∀ (n : Nat) (s : PStr), s.length ≤ n → (Open s → 93 ∉ r) → toks (s ++ r) = toks s ++ toks r
  | _, [], _, _ => by rw [toks_nil]; rfl
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, c :: s, h0, o => by
    have h : s.length ≤ n := by simpa using h0
    by_cases e : c = 91
    · subst e
      cases g : cut s with
      | some p =>
        have e1 := toks_set g
        rw [List.cons_append, toks_set (cut_app_some r g), e1, List.cons_append, toks_app r n p.2 (by have := cut_len g; omega) fun q => o (by unfold Open; rw [e1]; exact List.mem_cons_of_mem _ q)]
      | none =>
        have e1 := toks_open g
        have hr : 93 ∉ r := o (by unfold Open; rw [e1]; simp)
        rw [List.cons_append, toks_open (cut_none.2 (by rw [List.mem_append, not_or]; exact ⟨cut_none.1 g, hr⟩)), e1, List.cons_append, toks_app r n s h fun _ => hr]
    · rw [List.cons_append, toks_ch e, toks_ch e, List.cons_append, toks_app r n s h fun q => o (by unfold Open; rw [toks_ch e]; exact List.mem_cons_of_mem _ q)]
theorem cut_text : ∀ {u p}, cut u = some p → u = p.1 ++ 93 :: p.2
  | [], _, h => by cases h
  | c :: u, p, h => by
    rw [cut] at h; split at h
    · next e => cases h; rw [e]; rfl
    · cases g : cut u with
      | none => rw [g] at h; cases h
      | some q => rw [g] at h; cases h; rw [cut_text g]; rfl
/-- No set goes over a slash. -/
theorem open_shut (r : PStr) : ∀ (n : Nat) (s : PStr), s.length ≤ n → SetsOk (s ++ 47 :: r) → Open s → 93 ∉ r
  | _, [], _, _, o => by unfold Open at o; rw [toks_nil] at o; cases o
  | 0, _ :: _, h, _, _ => by simp at h
  | n + 1, c :: s, h0, ok, o => by
    have h : s.length ≤ n := by simpa using h0
    unfold Open at o
    by_cases e : c = 91
    · subst e
      cases g : cut s with
      | some p =>
        rw [toks_set g] at o
        refine open_shut r n p.2 (by have := cut_len g; omega) (fun b hb => ok b ?_) (by simpa [Open] using o)
        rw [List.cons_append, toks_set (cut_app_some _ g)]; exact List.mem_cons_of_mem _ hb
      | none =>
        intro hr
        have h1 := cut_none.1 g
        cases q : cut (s ++ 47 :: r) with
        | none => exact cut_none.1 q (by simp [hr])
        | some p =>
          have o := ok p.1 (by rw [List.cons_append, toks_set q]; simp)
          have t := cut_text q
          rcases List.append_eq_append_iff.1 t with ⟨a, x, y⟩ | ⟨a, x, y⟩
          · cases a with
            | nil => simp at y
            | cons d a => cases y; exact o.2.2.1 (by rw [x]; simp)
          · cases a with
            | nil => simp at y
            | cons d a => rw [List.cons_append] at y; injection y with y1 y2; subst y1; exact h1 (by rw [x]; simp)
    · refine open_shut r n s h (fun b hb => ok b ?_) (by simpa [Open, toks_ch e, Ne.symm e] using o)
      rw [List.cons_append, toks_ch e]; exact List.mem_cons_of_mem _ hb
theorem twoK_plain : ∀ (n : Nat) (s : PStr), s.length ≤ n → hasStars s = false → twoK (toks s) = (toks s).flatMap tokText
  | _, [], _, _ => by rw [toks_nil]; rfl
  | 0, _ :: _, h, _ => by simp at h
  | n + 1, c :: s, h0, k => by
    have h : s.length ≤ n := by simpa using h0
    have hc : ¬∃ u, c = 42 ∧ s = 42 :: u := by rintro ⟨u, rfl, rfl⟩; cases k
    have k2 : hasStars s = false := by rw [hasStars] at k; exact k; intro u a b; exact hc ⟨u, a, b⟩
    have tail : ∀ (a b : PStr), hasStars (a ++ b) = false → hasStars b = false := by
      intro a; induction a with
      | nil => intro b h; exact h
      | cons d a ih =>
        intro b h; refine ih b ?_
        rw [List.cons_append] at h
        by_cases q : ∃ u, d = 42 ∧ a ++ b = 42 :: u
        · obtain ⟨u, rfl, q⟩ := q; rw [q] at h; cases h
        · rw [hasStars] at h; exact h; intro u x y; exact q ⟨u, x, y⟩
    by_cases e : c = 91
    · subst e
      cases g : cut s with
      | some p =>
        rw [toks_set g, twoK_cons _ _ (by rintro ⟨_, h, _⟩; cases h), twoK_plain n p.2 (by have := cut_len g; omega) ?_]; rfl
        have t := cut_text g
        rw [t] at k2; exact tail [93] _ (tail p.1 _ k2)
      | none => rw [toks_open g, twoK_cons _ _ (by rintro ⟨_, h, _⟩; cases h), twoK_plain n s h k2]; rfl
    · rw [toks_ch e, twoK_cons, twoK_plain n s h k2]; rfl
      rintro ⟨u, a, b⟩
      cases a
      cases s with
      | nil => rw [toks_nil] at b; cases b
      | cons d s =>
        refine hc ⟨s, rfl, ?_⟩
        by_cases f : d = 91
        · subst f; cases g : cut s with
          | some p => rw [toks_set g] at b; cases b
          | none => rw [toks_open g] at b; cases b
        · rw [toks_ch f] at b; cases b; rfl
theorem seg_twoS (s : PStr) (h : badSeg s = false) : twoK (toks (handleT s)) = segTextS s := by
  unfold segTextS handleT
  have e1 : cs "*" = [42] := rfl
  have e2 : cs "**" = [42, 42] := rfl
  rw [e1, e2]
  by_cases h1 : s = [42]
  · subst h1; simp only [if_true]; rw [toks_plain _ (by decide)]; decide
  · by_cases h2 : s = [42, 42]
    · subst h2; simp only [if_true]; rw [if_neg (by decide), if_neg (by decide), toks_plain _ (by decide)]; decide
    · rw [if_neg h1, if_neg h1, if_neg h2, twoK_plain _ s (Nat.le_refl _) (by simpa [badSeg, h2] using h)]
theorem handle_toks (s : PStr) : (Open (handleT s) ↔ Open s) ∧ (93 ∈ handleT s ↔ 93 ∈ s) ∧ ∀ b, .set b ∈ toks (handleT s) ↔ .set b ∈ toks s := by
  unfold handleT Open; split
  · next e => subst e; rw [toks_plain _ (by decide), toks_plain _ (by decide)]; simp
  · simp
theorem mem_join93 (f : PStr → PStr) (hf : ∀ s, 93 ∈ f s ↔ 93 ∈ s) : ∀ l : List PStr, 93 ∈ joinSl (l.map f) ↔ 93 ∈ joinSl l
  | [] => Iff.rfl
  | [s] => hf s
  | s :: a :: l => by
    have := mem_join93 f hf (a :: l)
    show 93 ∈ f s ++ 47 :: joinSl ((a :: l).map f) ↔ 93 ∈ s ++ 47 :: joinSl (a :: l)
    simp only [List.mem_append, List.mem_cons, hf, this]
theorem twoK_sl (K : List Tok) : ∀ (n : Nat) (a : List Tok), a.length ≤ n → twoK (a ++ .ch 47 :: K) = twoK a ++ 47 :: twoK K
  | _, [], _ => by rw [List.nil_append, twoK_cons _ _ (by rintro ⟨u, h, _⟩; cases h)]; rfl
  | 0, _ :: _, h => by simp at h
  | n + 1, c :: a, h => by
    have h' : a.length ≤ n := by simpa using h
    by_cases hc : ∃ u, c = .ch 42 ∧ a = .ch 42 :: u
    · obtain ⟨u, rfl, rfl⟩ := hc
      show cs ".*" ++ twoK (u ++ .ch 47 :: K) = (cs ".*" ++ twoK u) ++ _
      rw [twoK_sl K n u (by simp at h'; omega), List.append_assoc]
    · have hc' : ¬∃ u, c = .ch 42 ∧ a ++ .ch 47 :: K = .ch 42 :: u := by
        rintro ⟨u, h1, h2⟩
        cases a with
        | nil => cases h2
        | cons d a => cases h2; exact hc ⟨a, h1, rfl⟩
      rw [List.cons_append, twoK_cons _ _ hc', twoK_cons _ _ hc, twoK_sl K n a h', List.append_assoc]
theorem join_sets : ∀ l : List PStr, SetsOk (joinSl l) → l.any badSeg = false → SetsOk (joinSl (l.map handleT)) ∧ twoK (toks (joinSl (l.map handleT))) = joinSl (l.map segTextS) ∧ ∀ s ∈ l, SetsOk s
  | [], ok, _ => ⟨ok, by show twoK (toks []) = _; rw [toks_nil]; rfl, by simp⟩
  | [s], ok, h => ⟨fun b hb => ok b (((handle_toks s).2.2 b).1 hb), seg_twoS s (by simpa using h), fun x hx => by cases List.mem_singleton.1 hx; exact ok⟩
  | s :: a :: l, ok, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    have o := open_shut (joinSl (a :: l)) _ s (Nat.le_refl _) ok
    have e1 : toks (joinSl (s :: a :: l)) = toks s ++ .ch 47 :: toks (joinSl (a :: l)) := by
      show toks (s ++ 47 :: joinSl (a :: l)) = _
      rw [toks_app _ _ s (Nat.le_refl _) (fun q => by simpa using o q), toks_ch (by decide)]
    have e2 : toks (joinSl ((s :: a :: l).map handleT)) = toks (handleT s) ++ .ch 47 :: toks (joinSl ((a :: l).map handleT)) := by
      show toks (handleT s ++ 47 :: joinSl ((a :: l).map handleT)) = _
      rw [toks_app _ _ (handleT s) (Nat.le_refl _) (fun q => by have := o ((handle_toks s).1.1 q); rw [← mem_join93 handleT (fun s => (handle_toks s).2.1)] at this; simpa using this), toks_ch (by decide)]
    obtain ⟨i1, i2, i3⟩ := join_sets (a :: l) (fun b hb => ok b (by rw [e1]; simp [hb])) (by simp [h.2])
    have os : SetsOk s := fun b hb => ok b (by rw [e1]; simp [hb])
    refine ⟨fun b hb => ?_, ?_, ?_⟩
    · rw [e2] at hb; rcases List.mem_append.1 hb with hb | hb
      · exact os b (((handle_toks s).2.2 b).1 hb)
      · exact i1 b (by simpa using hb)
    · rw [e2, twoK_sl _ _ _ (Nat.le_refl _), seg_twoS s h.1, i2]; rfl
    · intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exact os; exact i3 x hx
theorem join_segs : ∀ t : PStr, joinSl (segs t) = t
  | [] => rfl
  | c :: t => by
    have ih := join_segs t
    obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil (segs_ne t)
    rw [e] at ih
    unfold segs; split
    · next h => rw [e]; show 47 :: joinSl (a :: l) = _; rw [ih, h]
    · rw [e]; cases l with
      | nil => show c :: a = _; rw [show a = t from ih]
      | cons b l => show c :: (a ++ 47 :: joinSl (b :: l)) = _; rw [show a ++ 47 :: joinSl (b :: l) = t from ih]
/-- The text, segment by segment, sets included -/
theorem glob_sets (t : PStr) (h : SetsOk t) : globT t = if (segs t).any badSeg then none
    else some (cs "(?s:" ++ joinSl ((segs t).map segTextS) ++ cs "[/]?)\\z") := by
  unfold globT
  rw [any_runs badSeg rfl _ t (Nat.lt_succ_self _)]
  split
  · rfl
  · rename_i hb
    obtain ⟨a, b, _⟩ := join_sets (segs t) (by rw [join_segs]; exact h) (by simpa using hb)
    simp only []
    rw [star_segs _ t (Nat.le_refl _), find_sets _ _ (Nat.le_refl _) a, b]
theorem segs_ok (t : PStr) (h : SetsOk t) (hb : (segs t).any badSeg = false) : ∀ s ∈ segs t, SetsOk s := (join_sets (segs t) (by rw [join_segs]; exact h) hb).2.2

/-- As GlobText, with sets: each `[` with a `]` behind it is a set up to the first `]`, and is copied as it stands, the `!` of `[!a]` too. -/
def GlobTextS : Prop :=
  ∀ (t : PStr) (n : Nat) (s : St), SetsOk t → t.length + 2 < n → ∃ s', s'.log = s.log ∧ translateP (w2 n) (tr, .str t) s =
    (if ∃ x ∈ segs t, hasStars x = true ∧ x ≠ cs "**" then .error (.py (.valueError "** must appear alone in a path segment"))
      else .ok (.str (cs "(?s:" ++ joinSl ((segs t).map segTextS) ++ cs "[/]?)\\z")), s')
theorem bad_iff (t : PStr) : ((segs t).any badSeg = true) ↔ ∃ x ∈ segs t, hasStars x = true ∧ x ≠ cs "**" := by
  rw [List.any_eq_true]
  simp only [badSeg, Bool.and_eq_true, bne_iff_ne]; rfl
theorem globTextS_proven : GlobTextS := by
  intro t n s h hn
  obtain ⟨s', h1, h2⟩ := translate_run t n hn s
  refine ⟨s', h2, ?_⟩
  rw [h1, glob_sets t h]
  by_cases hb : (segs t).any badSeg = true
  · rw [if_pos hb, if_pos ((bad_iff t).1 hb)]
  · rw [if_neg hb, if_neg (fun h => hb ((bad_iff t).2 h))]
end PyLean.TextLibs.Zg
