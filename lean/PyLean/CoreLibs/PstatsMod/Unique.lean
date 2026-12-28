import PyLean.CoreLibs.PstatsMod.Report

/-! Lib/pstats.py: the laws of the reports have one solution: for given arguments they fix the outcome, the object and every write. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PyLean.CoreLibs.PstatsMod
open PyLean.Binary64 PyLean.Binary64.F64
variable {σ : Type}

theorem sent_fun {W : Stream σ} {l u x v y w} (h : Sent W l u x v) (h' : Sent W l u y w) : x = y ∧ v = w := by
  induction h with
  | done => cases h'; exact ⟨rfl, rfl⟩
  | fails t l u e v h => cases h' with
    | fails _ _ _ _ _ g => rw [h] at g; cases g; exact ⟨rfl, rfl⟩
    | next _ _ _ _ _ _ g => rw [h] at g; cases g
  | next t l u v x w h _ ih => cases h' with
    | fails _ _ _ _ _ g => rw [h] at g; cases g
    | next _ _ _ _ _ _ g g' => rw [h] at g; cases g; exact ih g'
theorem does_fun {α : Type} {W : Stream σ} {m m' : P σ α} {o l r} (h : Does W m o l r) (h' : Does W m' o l r) (u : σ) : m (o, u) = m' (o, u) := by
  obtain ⟨x, v, h1, h2⟩ := h u
  obtain ⟨y, w, h3, h4⟩ := h' u
  obtain ⟨rfl, rfl⟩ := sent_fun h1 h3
  rw [h2, h4]
theorem rows_fun {α : Type} {g : α → List Txt → R Unit → Prop} {l t r t' r'} (hg : ∀ a ∈ l, ∀ t r t' r', g a t r → g a t' r' → t = t' ∧ r = r') (h : Rows g l t r) (h' : Rows g l t' r') : t = t' ∧ r = r' := by
  induction h generalizing t' r' with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | stop a l t e h => cases h' with
    | stop _ _ _ _ g' => exact hg a (by simp) _ _ _ _ h g'
    | next _ _ _ _ _ g' => have := (hg a (by simp) _ _ _ _ h g').2; cases this
  | next a l t s r h _ ih => cases h' with
    | stop _ _ _ _ g' => have := (hg a (by simp) _ _ _ _ h g').2; cases this
    | next _ _ _ _ _ g' g'' =>
      obtain ⟨rfl, rfl⟩ := ih (fun b hb => hg b (by simp [hb])) g''
      rw [(hg a (by simp) _ _ _ _ h g').1]; exact ⟨rfl, rfl⟩
theorem line_fun {o g t r t' r'} (h : Line o g t r) (h' : Line o g t' r') : t = t' ∧ r = r' := by
  rcases h with ⟨e, h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;> rcases h' with ⟨e', h', rfl, rfl⟩ | ⟨h', rfl, rfl⟩
  · rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
  · exact absurd (get_some_mem h) h'
  · exact absurd (get_some_mem h') h
  · exact ⟨rfl, rfl⟩
theorem kept_fun {W l s k k'} (h : Kept W l s k) (h' : Kept W l s k') : k = k' := by
  cases h with
  | found t rex h => cases h' with | found _ _ g => rw [h] at g; cases g; rfl
  | part x p y k h1 h2 h3 h4 h5 h6 => cases h' with
    | all _ g => exact absurd ⟨h1, h2⟩ g
    | part _ p' y' k' _ _ g3 g4 g5 g6 =>
      have e1 : p.toRat = p'.toRat := by rw [h3.2.2, g3.2.2]
      have e2 : y.toRat = y'.toRat := by rw [h4.2.2, g4.2.2, e1]
      rw [← e2] at g5 g6
      have a1 : (k : Rat) < ((k' + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; have := h5; have := g6; grind
      have a2 : (k' : Rat) < ((k + 1 : Nat) : Rat) := by rw [Rat.natCast_add]; have := g5; have := h6; grind
      rw [Rat.natCast_lt_natCast] at a1 a2
      have : k = k' := by omega
      rw [this]
  | all x h => cases h' with
    | all => rfl
    | part _ _ _ _ g1 g2 => exact absurd ⟨g1, g2⟩ h
  | first b n k h1 h2 => cases h' with
    | first _ _ k' g1 g2 => have : k = k' := by omega
                            rw [this]
    | allInt _ _ g => omega
  | allInt b n h => cases h' with
    | first _ _ k' g1 g2 => omega
    | allInt => rfl
  | other => cases h'; rfl
theorem reduce_fun {W s l k a k' a'} (h : Reduce W s l k a) (h' : Reduce W s l k' a') : k = k' ∧ a = a' := by
  rcases h with ⟨t, h1, h2, rfl, rfl⟩ | ⟨h1, h2, rfl⟩ <;> rcases h' with ⟨t', g1, g2, rfl, rfl⟩ | ⟨g1, g2, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h2 (g1 t h1)
  · exact absurd g2 (h1 t' g1)
  · rw [kept_fun h2 g2]; exact ⟨rfl, rfl⟩
theorem selects_fun {X sel l r a r' a'} (h : Selects X sel l r a) (h' : Selects X sel l r' a') : r = r' ∧ a = a' := by
  induction h generalizing r' a' with
  | nil => cases h'; exact ⟨rfl, rfl⟩
  | cons s ss l k r a b h _ ih => cases h' with
    | cons _ _ _ _ _ _ _ g g' =>
      obtain ⟨rfl, rfl⟩ := reduce_fun h g
      obtain ⟨rfl, rfl⟩ := ih g'
      exact ⟨rfl, rfl⟩
theorem chosen_fun {X o sel r m r' m'} (h : Chosen X o sel r m) (h' : Chosen X o sel r' m') : r = r' ∧ m = m' := by
  obtain ⟨l, t, h1, h2, rfl⟩ := h
  obtain ⟨l', t', g1, g2, rfl⟩ := h'
  obtain rfl := inOrder_fun h1 g1
  obtain ⟨rfl, rfl⟩ := selects_fun h2 g2
  exact ⟨rfl, rfl⟩
theorem longest_fun {n l w w'} (h : Longest n l w) (h' : Longest n l w') : w = w' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := h'
  have : w ≤ w' := by rcases h3 with rfl | ⟨f, hf, rfl⟩; exact g1; exact g2 f hf
  have : w' ≤ w := by rcases g3 with rfl | ⟨f, hf, rfl⟩; exact h1; exact h2 f hf
  omega
theorem width_fun {o r w w'} (h : Width o r w) (h' : Width o r w') : w = w' := by
  by_cases c : r.length < o.stats.length
  · exact longest_fun (h.1 c) (h'.1 c)
  · rw [h.2 (by omega), h'.2 (by omega)]
theorem heading_fun {o n s t t'} (h : Heading o n s t) (h' : Heading o n s t') : t = t' := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rcases h' with ⟨g, rfl⟩ | ⟨g, rfl⟩ <;> first | rfl | exact absurd h g | exact absurd g h
theorem before_total {a b : Func} (h : ¬Before a b) (h' : ¬Before b a) : a = b := by
  unfold Before at h h'
  simp only [not_or, not_and, Bool.not_eq_true] at h h'
  have h1 := ltTxt_total _ _ h.1 h'.1
  have h2 : a.line = b.line := by have := (h.2 h1).1; have := (h'.2 h1.symm).1; omega
  have h3 := ltTxt_total _ _ ((h.2 h1).2 h2) ((h'.2 h1.symm).2 h2.symm)
  cases a; cases b; simp_all
theorem inKeyOrder_fun {d l m : Callers} (hd : d.keys.Nodup) (h : InKeyOrder d l) (h' : InKeyOrder d m) : l = m := by
  refine List.Perm.eq_of_pairwise (le := fun p q => ¬Before q.1 p.1) ?_ h.2 h'.2 (h.1.trans h'.1.symm)
  intro p q hp hq h1 h2
  have e := before_total h2 h1
  have a := (get_mem hd).2 (h.1.subset hp)
  have b := (get_mem hd).2 (h'.1.subset hq)
  rw [e, b] at a; cases p; cases q; simp_all
theorem callRow_fun {o n a t r t' r'} (h : CallRow o n a t r) (h' : CallRow o n a t' r') : t = t' ∧ r = r' := by
  obtain ⟨first, f, c⟩ := a
  cases c with
  | prof => obtain ⟨rfl, rfl⟩ := h; obtain ⟨rfl, rfl⟩ := h'; exact ⟨rfl, rfl⟩
  | calls c =>
    rcases h with ⟨e, h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩ <;> rcases h' with ⟨e', h', rfl, rfl⟩ | ⟨h', rfl, rfl⟩
    · rw [h] at h'; cases h'; exact ⟨rfl, rfl⟩
    · exact absurd (get_some_mem h) h'
    · exact absurd (get_some_mem h') h
    · exact ⟨rfl, rfl⟩
theorem callLine_fun {o n f d a t r t' r'} (hd : Dict.keys d |>.Nodup) (h : CallLine o n f d a t r) (h' : CallLine o n f d a t' r') : t = t' ∧ r = r' := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, l, s, h1, h2, rfl⟩ <;> rcases h' with ⟨g, rfl, rfl⟩ | ⟨g, l', s', g1, g2, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h g
  · exact absurd g h
  · obtain rfl := inKeyOrder_fun hd h1 g1
    obtain ⟨rfl, rfl⟩ := rows_fun (g := CallRow o n) (fun _ _ _ _ _ _ => callRow_fun) h2 g2
    exact ⟨rfl, rfl⟩

/-! ### One solution -/

def Small (o : Obj) : Prop := ∀ l, InOrder o l → l.length < 2 ^ 53
theorem title_one {f : ∀ {σ : Type}, Stream σ → P σ Unit} (h : TitleLaw @f) (W : Stream σ) (o u) : f W (o, u) = printTitle W (o, u) := does_fun (h _ W o) (title_law _ W o) u
theorem sub_one {f : ∀ {σ : Type}, Stream σ → Nat → P σ Unit} (h : SubLaw @f) (W : Stream σ) (o n u) : f W n (o, u) = printCallSubheading W n (o, u) := does_fun (h _ W o n) (sub_law _ W o n) u
theorem line_one {f : ∀ {σ : Type}, Stream σ → Func → P σ Unit} (h : LineLaw @f) (W : Stream σ) (o g u) : f W g (o, u) = printLine W g (o, u) := by
  obtain ⟨t, r, h1, h2⟩ := h _ W o g
  obtain ⟨t', r', h3, h4⟩ := line_law _ W o g
  obtain ⟨rfl, rfl⟩ := line_fun h1 h3
  exact does_fun h2 h4 u
theorem heading_one {f : ∀ {σ : Type}, Stream σ → Nat → Txt → P σ Unit} (h : HeadingLaw @f) (W : Stream σ) (o n s u) : f W n s (o, u) = printCallHeading W n s (o, u) := by
  by_cases c : NewStyle o
  · exact does_fun ((h _ W o n s).1 c) ((heading_law _ W o n s).1 c) u
  · exact does_fun ((h _ W o n s).2 c) ((heading_law _ W o n s).2 c) u
theorem callLine_one {f : ∀ {σ : Type}, Stream σ → Nat → Func → Callers → Txt → P σ Unit} (h : CallLineLaw @f) (W : Stream σ) (o n g d a u) (hd : Dict.keys d |>.Nodup) :
    f W n g d a (o, u) = printCallLine W n g d a (o, u) := by
  obtain ⟨t, r, h1, h2⟩ := h _ W o n g d a hd
  obtain ⟨t', r', h3, h4⟩ := callLine_law _ W o n g d a hd
  obtain ⟨rfl, rfl⟩ := callLine_fun hd h1 h3
  exact does_fun h2 h4 u
theorem printList_one {f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ (Nat × List Func)} (h : PrintListLaw @f) (W : Stream σ) (X sel o u) (hs : Small o) :
    f W X sel (o, u) = getPrintList W X sel (o, u) := by
  obtain ⟨r, m, h1, h2, h3⟩ := h _ W X sel o hs
  obtain ⟨r', m', g1, g2, g3⟩ := printList_law _ W X sel o hs
  obtain ⟨rfl, rfl⟩ := chosen_fun h1 g1
  by_cases c : r = []
  · exact does_fun (h2 c) (g2 c) u
  · obtain ⟨w, h4, h5⟩ := h3 c
    obtain ⟨w', g4, g5⟩ := g3 c
    obtain rfl := width_fun h4 g4
    exact does_fun h5 g5 u
theorem printStats_one {f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit} (h : PrintStatsLaw @f) (W : Stream σ) (X sel o u) (hs : Small o) :
    f W X sel (o, u) = printStats W X sel (o, u) := by
  obtain ⟨r, m, h1, h2, h3⟩ := h _ W X sel o hs
  obtain ⟨r', m', g1, g2, g3⟩ := printStats_law _ W X sel o hs
  obtain ⟨rfl, rfl⟩ := chosen_fun h1 g1
  by_cases c : r = []
  · exact does_fun (h2 c) (g2 c) u
  · obtain ⟨t, x, h4, h5⟩ := h3 c
    obtain ⟨t', x', g4, g5⟩ := g3 c
    obtain ⟨rfl, rfl⟩ := rows_fun (g := Line o) (fun _ _ _ _ _ _ => line_fun) h4 g4
    exact does_fun h5 g5 u
theorem callersOf_fun {o : Obj} (hn : ∀ p ∈ o.stats, p.2.callers.keys.Nodup) {n f t r t' r'} (h : CallersOf o n f t r) (h' : CallersOf o n f t' r') : t = t' ∧ r = r' := by
  rcases h with ⟨e, h, h1⟩ | ⟨h, rfl, rfl⟩ <;> rcases h' with ⟨e', h', g1⟩ | ⟨h', rfl, rfl⟩
  · rw [h] at h'; cases h'; exact callLine_fun (hn _ (get_in h)) h1 g1
  · exact absurd (get_some_mem h) h'
  · exact absurd (get_some_mem h') h
  · exact ⟨rfl, rfl⟩
theorem printCallers_one {f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit} (h : PrintCallersLaw @f) (W : Stream σ) (X sel o u) (hs : Small o) (hn : ∀ p ∈ o.stats, p.2.callers.keys.Nodup) :
    f W X sel (o, u) = printCallers W X sel (o, u) := by
  obtain ⟨r, m, h1, h2, h3⟩ := h _ W X sel o hs hn
  obtain ⟨r', m', g1, g2, g3⟩ := printCallers_law _ W X sel o hs hn
  obtain ⟨rfl, rfl⟩ := chosen_fun h1 g1
  by_cases c : r = []
  · exact does_fun (h2 c) (g2 c) u
  · obtain ⟨w, a, t, x, h4, h5, h6, h7⟩ := h3 c
    obtain ⟨w', a', t', x', g4, g5, g6, g7⟩ := g3 c
    obtain rfl := width_fun h4 g4
    obtain rfl := heading_fun h5 g5
    obtain ⟨rfl, rfl⟩ := rows_fun (g := CallersOf o (w + 2)) (fun _ _ _ _ _ _ => callersOf_fun hn) h6 g6
    exact does_fun h7 g7 u
theorem printCallees_one {f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit} (h : PrintCalleesLaw @f) (W : Stream σ) (X sel o u) (hs : Small o)
    (hn : ∀ p ∈ (calcCallees o).allCallees.getD [], p.2.keys.Nodup) : f W X sel (o, u) = printCallees W X sel (o, u) := by
  obtain ⟨r, m, h1, h2, h3⟩ := h _ W X sel o hs hn
  obtain ⟨r', m', g1, g2, g3⟩ := printCallees_law _ W X sel o hs hn
  obtain ⟨rfl, rfl⟩ := chosen_fun h1 g1
  by_cases c : r = []
  · exact does_fun (h2 c) (g2 c) u
  · obtain ⟨w, a, t, x, h4, h5, h6, h7⟩ := h3 c
    obtain ⟨w', a', t', x', g4, g5, g6, g7⟩ := g3 c
    obtain rfl := width_fun h4 g4
    obtain rfl := heading_fun h5 g5
    obtain ⟨rfl, rfl⟩ := rows_fun (g := CalleesOf (calcCallees o) (w + 2)) (fun b _ _ _ _ _ p q => callLine_fun (by
      rcases hg : Dict.get ((calcCallees o).allCallees.getD []) b with _ | d
      · rw [Option.getD_none]; exact List.nodup_nil
      · rw [Option.getD_some]; exact hn _ (get_in hg)) p q) h6 g6
    obtain ⟨y, v, a1, a2, a3⟩ := h7 u
    obtain ⟨y', v', b1, b2, b3⟩ := g7 u
    obtain ⟨rfl, rfl⟩ := sent_fun a1 b1
    cases y with
    | some e => rw [a2 e rfl, b2 e rfl]
    | none =>
      obtain ⟨z, v1, a4, a5⟩ := a3 rfl
      obtain ⟨z', v2, b4, b5⟩ := b3 rfl
      obtain ⟨rfl, rfl⟩ := sent_fun a4 b4
      rw [a5, b5]
end PyLean.CoreLibs.PstatsMod
