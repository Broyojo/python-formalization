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
  rcases h with ⟨e, h, h1⟩ | ⟨h, rfl, rfl⟩ <;> rcases h' with ⟨e', h', h2⟩ | ⟨h', rfl, rfl⟩
  · rw [h] at h'; cases h'; exact Prod.mk.inj (h1.trans h2.symm)
  · exact absurd (get_some_mem h) h'
  · exact absurd (get_some_mem h') h
  · exact ⟨rfl, rfl⟩
theorem kept_fun {W l s k k'} (h : Kept W l s k) (h' : Kept W l s k') : k = k' := by
  cases h with
  | found t rex h _ => cases h' with | found _ _ g _ => rw [h] at g; cases g; rfl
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
theorem kept_text {W l t k} (h : Kept W l (.text t) k) : (∃ rex, W.search t = .ok (some rex)) ∧ ∀ f ∈ l, ¬Long f.line := by cases h with | found _ rex h h1 => exact ⟨⟨rex, h⟩, h1⟩
theorem reduce_fun {W s l q q'} (h : Reduce W s l q) (h' : Reduce W s l q') : q = q' := by
  cases h with
  | refused t h1 h2 => cases h' with
    | refused => rfl
    | raised t' e g1 g2 => rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
    | long t' r g1 g2 => rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
    | kept k g => rw [h1] at g; obtain ⟨⟨r, g⟩, _⟩ := kept_text g; rw [h2] at g; cases g
  | raised t e h1 h2 => cases h' with
    | refused t' g1 g2 => rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
    | raised t' e g1 g2 => rw [h1] at g1; cases g1; rw [h2] at g2; cases g2; rfl
    | long t' r g1 g2 => rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
    | kept k g => rw [h1] at g; obtain ⟨⟨r, g⟩, _⟩ := kept_text g; rw [h2] at g; cases g
  | long t r h1 h2 h3 => cases h' with
    | refused t' g1 g2 => rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
    | raised t' e g1 g2 => rw [h1] at g1; cases g1; rw [h2] at g2; cases g2
    | long => rfl
    | kept k g => rw [h1] at g; obtain ⟨f, hf, h⟩ := h3; exact absurd h ((kept_text g).2 f hf)
  | kept k h => cases h' with
    | refused t' g1 g2 => rw [g1] at h; obtain ⟨⟨r, h⟩, _⟩ := kept_text h; rw [h] at g2; cases g2
    | raised t' e g1 g2 => rw [g1] at h; obtain ⟨⟨r, h⟩, _⟩ := kept_text h; rw [h] at g2; cases g2
    | long t' r g1 g2 g3 => rw [g1] at h; obtain ⟨f, hf, g⟩ := g3; exact absurd g ((kept_text h).2 f hf)
    | kept k' g => rw [kept_fun h g]
theorem selects_fun {X sel l q q'} (h : Selects X sel l q) (h' : Selects X sel l q') : q = q' := by
  induction h generalizing q' with
  | nil => cases h'; rfl
  | cons s ss l k a q h _ ih => cases h' with
    | cons _ _ _ _ _ _ g g' => cases reduce_fun h g; rw [ih g']
    | stop _ _ _ _ g => cases reduce_fun h g
  | stop s ss l e h => cases h' with
    | cons _ _ _ _ _ _ g g' => cases reduce_fun h g
    | stop _ _ _ _ g => exact reduce_fun h g ▸ rfl
theorem chosen_fun {X o sel q q'} (h : Chosen X o sel q) (h' : Chosen X o sel q') : q = q' := by
  obtain ⟨l, p, h1, h2, rfl⟩ := h
  obtain ⟨l', p', g1, g2, rfl⟩ := h'
  obtain rfl := inOrder_fun h1 g1
  rw [selects_fun h2 g2]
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
  | prof => exact Prod.mk.inj (Eq.trans h (Eq.symm h'))
  | calls c =>
    rcases h with ⟨h, rfl, rfl⟩ | ⟨h, h1, rfl, rfl⟩ | ⟨h, e, h1, h2⟩ <;> rcases h' with ⟨g, rfl, rfl⟩ | ⟨g, g1, rfl, rfl⟩ | ⟨g, e', g1, g2⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd h g
    · exact absurd h g
    · exact absurd g h
    · exact ⟨rfl, rfl⟩
    · exact absurd (get_some_mem g1) h1
    · exact absurd g h
    · exact absurd (get_some_mem h1) g1
    · rw [h1] at g1; cases g1; exact Prod.mk.inj (h2.trans g2.symm)
theorem callLine_fun {o n f d a t r t' r'} (hd : Dict.keys d |>.Nodup) (h : CallLine o n f d a t r) (h' : CallLine o n f d a t' r') : t = t' ∧ r = r' := by
  rcases h with ⟨h, rfl, rfl⟩ | ⟨h, h1, rfl, rfl⟩ | ⟨h, h0, l, s, h1, h2, rfl⟩ <;> rcases h' with ⟨g, rfl, rfl⟩ | ⟨g, g1, rfl, rfl⟩ | ⟨g, g0, l', s', g1, g2, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd h g
  · exact absurd h g
  · exact absurd g h
  · exact ⟨rfl, rfl⟩
  · exact absurd h1 g0
  · exact absurd g h
  · exact absurd g1 h0
  · obtain rfl := inKeyOrder_fun hd h1 g1
    obtain ⟨rfl, rfl⟩ := rows_fun (g := CallRow o n) (fun _ _ _ _ _ _ => callRow_fun) h2 g2
    exact ⟨rfl, rfl⟩
theorem listing_fun {X o sel t r t' r'} (h : Listing X o sel t r) (h' : Listing X o sel t' r') : t = t' ∧ r = r' := by
  cases h with
  | refused e h => cases h' with
    | refused _ g => cases chosen_fun h g; exact ⟨rfl, rfl⟩
    | nothing _ g => cases chosen_fun h g
    | long _ _ g => cases chosen_fun h g
    | list _ _ _ g => cases chosen_fun h g
  | nothing m h => cases h' with
    | refused _ g => cases chosen_fun h g
    | nothing _ g => exact ⟨rfl, rfl⟩
    | long _ _ g g1 => cases chosen_fun h g; exact absurd rfl g1
    | list _ _ _ g g1 => cases chosen_fun h g; exact absurd rfl g1
  | long r m h h1 h2 h3 => cases h' with
    | refused _ g => cases chosen_fun h g
    | nothing _ g => cases chosen_fun h g; exact absurd rfl h1
    | long _ _ g g1 => cases chosen_fun h g; exact ⟨rfl, rfl⟩
    | list _ _ _ g g1 g2 => cases chosen_fun h g; obtain ⟨f, hf, h3⟩ := h3; exact absurd h3 (g2 h2 f hf)
  | list r m w h h1 h2 h3 => cases h' with
    | refused _ g => cases chosen_fun h g
    | nothing _ g => cases chosen_fun h g; exact absurd rfl h1
    | long _ _ g g1 g2 g3 => cases chosen_fun h g; obtain ⟨f, hf, g3⟩ := g3; exact absurd g3 (h2 g2 f hf)
    | list _ _ _ g g1 g2 g3 => cases chosen_fun h g; rw [width_fun h3 g3]; exact ⟨rfl, rfl⟩
theorem stats_fun {X o sel t r t' r'} (h : StatsWay X o sel t r) (h' : StatsWay X o sel t' r') : t = t' ∧ r = r' := by
  cases h with
  | head t e h => cases h' with
    | head _ _ g => rw [h] at g; cases g; exact ⟨rfl, rfl⟩
    | list _ _ _ g => rw [h] at g; cases g
    | nothing _ _ _ g => rw [h] at g; cases g
    | lines _ _ _ _ _ _ g => rw [h] at g; cases g
  | list _ t e h h1 => cases h' with
    | head _ _ g => rw [h] at g; cases g
    | list _ _ _ g g1 => rw [h] at g; cases g; obtain ⟨rfl, g⟩ := listing_fun h1 g1; exact ⟨rfl, by cases g; rfl⟩
    | nothing _ _ _ g g1 => cases (listing_fun h1 g1).2
    | lines _ _ _ _ _ _ g g1 => cases (listing_fun h1 g1).2
  | nothing _ t w h h1 => cases h' with
    | head _ _ g => rw [h] at g; cases g
    | list _ _ _ g g1 => cases (listing_fun h1 g1).2
    | nothing _ _ _ g g1 => rw [h] at g; cases g; rw [(listing_fun h1 g1).1]; exact ⟨rfl, rfl⟩
    | lines _ _ _ _ _ _ g g1 g2 => cases (listing_fun h1 g1).2; exact absurd rfl g2
  | lines _ t w r s x h h1 h2 h3 => cases h' with
    | head _ _ g => rw [h] at g; cases g
    | list _ _ _ g g1 => cases (listing_fun h1 g1).2
    | nothing _ _ _ g g1 => cases (listing_fun h1 g1).2; exact absurd rfl h2
    | lines _ _ _ _ _ _ g g1 g2 g3 =>
      rw [h] at g; cases g; obtain ⟨rfl, g⟩ := listing_fun h1 g1; cases g
      obtain ⟨rfl, rfl⟩ := rows_fun (g := Line o) (fun _ _ _ _ _ _ => line_fun) h3 g3; exact ⟨rfl, rfl⟩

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
  obtain ⟨t, r, h1, h2⟩ := h _ W X sel o hs
  obtain ⟨t', r', g1, g2⟩ := printList_law _ W X sel o hs
  obtain ⟨rfl, rfl⟩ := listing_fun h1 g1
  exact does_fun h2 g2 u
theorem printStats_one {f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit} (h : PrintStatsLaw @f) (W : Stream σ) (X sel o u) (hs : Small o) :
    f W X sel (o, u) = printStats W X sel (o, u) := by
  obtain ⟨t, r, h1, h2⟩ := h _ W X sel o hs
  obtain ⟨t', r', g1, g2⟩ := printStats_law _ W X sel o hs
  obtain ⟨rfl, rfl⟩ := stats_fun h1 g1
  exact does_fun h2 g2 u
theorem callersOf_fun {o : Obj} (hn : ∀ p ∈ o.stats, p.2.callers.keys.Nodup) {n f t r t' r'} (h : CallersOf o n f t r) (h' : CallersOf o n f t' r') : t = t' ∧ r = r' := by
  rcases h with ⟨e, h, h1⟩ | ⟨h, rfl, rfl⟩ <;> rcases h' with ⟨e', h', g1⟩ | ⟨h', rfl, rfl⟩
  · rw [h] at h'; cases h'; exact callLine_fun (hn _ (get_in h)) h1 g1
  · exact absurd (get_some_mem h) h'
  · exact absurd (get_some_mem h') h
  · exact ⟨rfl, rfl⟩
theorem callers_fun {X o sel t r t' r'} (hn : ∀ p ∈ o.stats, p.2.callers.keys.Nodup) (h : CallersWay X o sel t r) (h' : CallersWay X o sel t' r') : t = t' ∧ r = r' := by
  cases h with
  | list t e h => cases h' with
    | list _ _ g => obtain ⟨e1, e2⟩ := listing_fun h g; cases e2; exact ⟨e1, rfl⟩
    | nothing _ _ g => cases (listing_fun h g).2
    | lines _ _ _ _ _ _ g => cases (listing_fun h g).2
  | nothing t w h => cases h' with
    | list _ _ g => cases (listing_fun h g).2
    | nothing _ _ g => exact ⟨(listing_fun h g).1, rfl⟩
    | lines _ _ _ _ _ _ g g1 => cases (listing_fun h g).2; exact absurd rfl g1
  | lines t w r a s x h h1 h2 h3 => cases h' with
    | list _ _ g => cases (listing_fun h g).2
    | nothing _ _ g => cases (listing_fun h g).2; exact absurd rfl h1
    | lines _ _ _ _ _ _ g g1 g2 g3 =>
      obtain ⟨e1, e2⟩ := listing_fun h g; cases e2; subst e1
      obtain rfl := heading_fun h2 g2
      obtain ⟨rfl, rfl⟩ := rows_fun (g := CallersOf o w) (fun _ _ _ _ _ _ => callersOf_fun hn) h3 g3; exact ⟨rfl, rfl⟩
theorem printCallers_one {f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit} (h : PrintCallersLaw @f) (W : Stream σ) (X sel o u) (hs : Small o) (hn : ∀ p ∈ o.stats, p.2.callers.keys.Nodup) :
    f W X sel (o, u) = printCallers W X sel (o, u) := by
  obtain ⟨t, r, h1, h2⟩ := h _ W X sel o hs hn
  obtain ⟨t', r', g1, g2⟩ := printCallers_law _ W X sel o hs hn
  obtain ⟨rfl, rfl⟩ := callers_fun hn h1 g1
  exact does_fun h2 g2 u
theorem two_fun {W : Stream σ} {m m' : P σ Unit} {o c t s x} (h : Two W m o c t s x) (h' : Two W m' o c t s x) (u : σ) : m (o, u) = m' (o, u) := by
  obtain ⟨y, v, a1, a2, a3⟩ := h u
  obtain ⟨y', v', b1, b2, b3⟩ := h' u
  obtain ⟨rfl, rfl⟩ := sent_fun a1 b1
  cases y with
  | some e => rw [a2 e rfl, b2 e rfl]
  | none =>
    obtain ⟨z, v1, a4, a5⟩ := a3 rfl
    obtain ⟨z', v2, b4, b5⟩ := b3 rfl
    obtain ⟨rfl, rfl⟩ := sent_fun a4 b4
    rw [a5, b5]
theorem printCallees_one {f : ∀ {σ : Type}, Stream σ → Outside → List Sel → P σ Unit} (h : PrintCalleesLaw @f) (W : Stream σ) (X sel o u) (hs : Small o)
    (hn : ∀ p ∈ (calcCallees o).allCallees.getD [], p.2.keys.Nodup) : f W X sel (o, u) = printCallees W X sel (o, u) := by
  obtain ⟨t, q, h1, h2, h3, h4⟩ := h _ W X sel o hs hn
  obtain ⟨t', q', g1, g2, g3, g4⟩ := printCallees_law _ W X sel o hs hn
  obtain ⟨rfl, rfl⟩ := listing_fun h1 g1
  rcases q with e | ⟨w, r⟩
  · exact does_fun (h2 e rfl) (g2 e rfl) u
  · by_cases c : r = []
    · subst c; exact does_fun (h3 w rfl) (g3 w rfl) u
    · obtain ⟨a, s, x, h5, h6, h7⟩ := h4 w r rfl c
      obtain ⟨a', s', x', g5, g6, g7⟩ := g4 w r rfl c
      obtain rfl := heading_fun h5 g5
      obtain ⟨rfl, rfl⟩ := rows_fun (g := CalleesOf (calcCallees o) w) (fun b _ _ _ _ _ p q => callLine_fun (by
        rcases hg : Dict.get ((calcCallees o).allCallees.getD []) b with _ | d
        · rw [Option.getD_none]; exact List.nodup_nil
        · rw [Option.getD_some]; exact hn _ (get_in hg)) p q) h6 g6
      exact two_fun h7 g7 u
end PyLean.CoreLibs.PstatsMod
