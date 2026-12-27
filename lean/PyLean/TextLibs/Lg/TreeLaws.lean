import PyLean.TextLibs.Lg.Tree

/-! After any calls of `getLogger` with good names, in any order, the parent of each logger is the nearest logger above it; and what `isEnabledFor` has in its cache is what it would compute. -/

namespace PyLean.TextLibs.Lg

open PyLean
open PyLean.TextLibs.Sh (T)
open PyLean.CoreLibs.Cli (cs)

/-- A name without two dots side by side that is not the beginning of `root`: `r`, `ro`, `roo`, `root` and the empty name are not good. -/
def Good (t : T) : Prop := Plain t ∧ ¬t <+: cs "root"
/-- `t` is on the way from a logger to its parent -/
structure Inv (c : C) : Prop where
  par : ∀ t, c.D t = .log → Good t ∧ c.par t = some (near c.D t)
  held : ∀ t, c.D t = .log → ∀ u ∈ ups t, (∀ v ∈ ups t, c.D v = .log → v.length < u.length) → ∃ l, c.D u = .ph l ∧ t ∈ l
  kids : ∀ u l, c.D u = .ph l → ∀ k ∈ l, c.D k = .log ∧ u ∈ ups k
  keys : ∀ u, c.D u ≠ .no → u ∈ c.keys
theorem inv_new : Inv {} := ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => absurd rfl h⟩

theorem kids_par {t : T} {f : T → Option Ref} : ∀ (l : List T) (g : T → Option Ref), t ∉ l → (∀ k ∈ l, ∃ p, f k = some p) →
    (∀ k, k ≠ t → g k = f k ∨ g k = some (some t) ∧ ∃ p, f k = some p ∧ (nameOf p).take t.length ≠ t) →
    ∀ k, k ≠ t → (l.foldl (kid t) g) k = if k ∈ l ∧ (∃ p, f k = some p ∧ (nameOf p).take t.length ≠ t) then some (some t) else g k := by
  intro l; induction l with
  | nil => intro g _ _ _ k _; simp
  | cons a l ih =>
    intro g hl hf hg k hk
    have hat : a ≠ t := fun e => hl (e ▸ List.mem_cons_self)
    have hl' : t ∉ l := fun e => hl (List.mem_cons_of_mem _ e)
    obtain ⟨p, hp⟩ := hf a List.mem_cons_self
    have key : ∀ x, x ≠ t → kid t g a x = if x = a ∧ (nameOf p).take t.length ≠ t then some (some t) else g x := fun x hx => by
      unfold kid; rcases hg a hat with e | ⟨e, q, hq, hn⟩
      · rw [e, hp]; dsimp only
        by_cases c : (nameOf p).take t.length = t
        · rw [ite_eq_left c, ite_eq_right fun e => e.2 c]
        · rw [ite_eq_right c]; by_cases d : x = a
          · rw [d, upd_same, ite_eq_left ⟨rfl, c⟩]
          · rw [upd_ne d, upd_ne hx, ite_eq_right fun e => d e.1]
      · rw [hp] at hq; cases hq
        rw [e]; have tk : (nameOf (some t)).take t.length = t := List.take_length
        simp only [tk, ite_true]
        by_cases d : x = a
        · rw [d, ite_eq_left ⟨rfl, hn⟩, e]
        · rw [ite_eq_right fun e => d e.1]
    rw [List.foldl_cons, ih _ hl' (fun k hk => hf k (List.mem_cons_of_mem _ hk)) (fun x hx => by
      rw [key x hx]; split
      · rename_i e; obtain ⟨rfl, e⟩ := e; exact .inr ⟨rfl, p, hp, e⟩
      · exact hg x hx) k hk, key k hk]
    by_cases c : ∃ p, f k = some p ∧ (nameOf p).take t.length ≠ t
    · by_cases d : k ∈ l
      · rw [ite_eq_left ⟨d, c⟩, ite_eq_left ⟨List.mem_cons_of_mem _ d, c⟩]
      · rw [ite_eq_right fun e => d e.1]
        by_cases e : k = a
        · subst e; obtain ⟨q, hq, hn⟩ := c; rw [hp] at hq; cases hq; rw [ite_eq_left ⟨rfl, hn⟩, ite_eq_left ⟨List.mem_cons_self, p, hp, hn⟩]
        · rw [ite_eq_right fun x => e x.1, ite_eq_right fun x => (List.mem_cons.1 x.1).elim e d]
    · simp only [c, and_false, ite_false]
      by_cases e : k = a
      · subst e; rw [ite_eq_right fun x => c ⟨p, hp, x.2⟩]
      · rw [ite_eq_right fun x => e x.1]
/-- A name that is good does not begin the name of the root, and begins that of a logger above the same name only if that one is below it. -/
theorem begins {t k : T} {p : Ref} (hg : ¬t <+: cs "root") (ht : t ∈ ups k) (hp : ∀ v, p = some v → v ∈ ups k ∧ v ≠ t) : (nameOf p).take t.length ≠ t ↔ ∀ v, p = some v → v.length < t.length := by
  cases p with
  | none => exact ⟨fun _ v e => (nomatch e), fun _ e => hg (List.prefix_iff_eq_take.2 e.symm)⟩
  | some v =>
    obtain ⟨hv, hne⟩ := hp v rfl
    constructor
    · intro h w e; cases e
      rcases Nat.lt_trichotomy v.length t.length with a | a | a
      · exact a
      · exact absurd (ups_eq hv ht a) hne
      · exact absurd (ups_pre (ups_ups ht hv a)).symm h
    · intro h e; have := congrArg List.length e; dsimp only [nameOf] at this; rw [List.length_take] at this; have := h v rfl; omega

section
variable {c : C} {t : T}
/-- The parts of `getP` for a name that is no logger yet -/
def oldKids (c : C) (t : T) : List T := match c.D t with | .ph l => l | _ => []
theorem getP_eq (h : c.D t ≠ .log) : getP c t = parents { fresh c t with par := (oldKids c t).foldl (kid t) (fresh c t).par } t := by
  unfold getP oldKids; split
  · rename_i e; exact absurd e h
  · rename_i e; rw [e]; rfl
  · rename_i l e; rw [e]
theorem getP_log (h : c.D t = .log) : getP c t = c := by unfold getP; rw [h]
theorem getP_D (hi : Inv c) (hg : Good t) (h : c.D t ≠ .log) : ∃ r, Walked t t.length (upd c.D t .log, if t ∈ c.keys then c.keys else c.keys ++ [t]) r ∧ (getP c t).D = r.1.1 ∧ (getP c t).keys = r.1.2 ∧ r.2 = near c.D t ∧
    (getP c t).par = upd ((oldKids c t).foldl (kid t) (upd c.par t none)) t (some r.2) := by
  rw [getP_eq h]
  refine ⟨_, walk_spec hg.1 t.length t.length _ (Nat.le_refl _) (Nat.le_refl _), rfl, rfl, ?_, rfl⟩
  have w := walk_spec hg.1 t.length t.length (upd c.D t .log, if t ∈ c.keys then c.keys else c.keys ++ [t]) (Nat.le_refl _) (Nat.le_refl _)
  revert w; generalize walk t (t.length + 1) (rf t t.length) (upd c.D t .log, if t ∈ c.keys then c.keys else c.keys ++ [t]) = r; intro w
  refine Option.ext fun v => ?_
  rw [w.found, near_some]
  have : ∀ w ∈ ups t, upd c.D t .log w = c.D w := fun w hw => upd_ne fun e => by have := ups_lt hw; rw [e] at this; omega
  constructor
  · rintro ⟨a, b, d⟩; exact ⟨a, (this v a) ▸ b, fun w hw e => d w hw ((this w hw).trans e)⟩
  · rintro ⟨a, b, d⟩; exact ⟨a, (this v a).trans b, fun w hw e => d w hw ((this w hw) ▸ e)⟩
/-- Which names are loggers after `getLogger(t)`: those that were, and `t` -/
theorem getP_log_iff (hi : Inv c) (hg : Good t) (u : T) : (getP c t).D u = .log ↔ u = t ∨ c.D u = .log := by
  by_cases h : c.D t = .log
  · rw [getP_log h]; exact ⟨.inr, fun e => e.elim (fun e => e ▸ h) id⟩
  · obtain ⟨r, w, e, _⟩ := getP_D hi hg h
    rw [e, w.log]; dsimp only; by_cases d : u = t
    · rw [d, upd_same]; simp
    · rw [upd_ne d]; simp [d]
/-- `getLogger` with a good name keeps the tree in order. -/
theorem getP_inv (hi : Inv c) (hg : Good t) : Inv (getP c t) := by
  by_cases h : c.D t = .log
  · rw [getP_log h]; exact hi
  have hlog := getP_log_iff hi hg
  obtain ⟨r, w, eD, eK, en, eP⟩ := getP_D hi hg h
  have hk : ∀ k ∈ oldKids c t, c.D k = .log ∧ t ∈ ups k := by
    unfold oldKids; split
    · rename_i l e; exact hi.kids t l e
    · simp
  have ht : t ∉ oldKids c t := fun e => h (hk t e).1
  have irr : ∀ {u : T}, u ∉ ups u := fun hu => Nat.lt_irrefl _ (ups_lt hu)
  have hne : ∀ k, c.D k = .log → k ≠ t := fun k e d => h (d ▸ e)
  -- the parent of an old logger
  have hpar : ∀ k, c.D k = .log → (getP c t).par k = some (near (getP c t).D k) := fun k e => by
    have kt := hne k e
    have pk := (hi.par k e).2
    have np : ∀ v, near c.D k = some v → v ∈ ups k ∧ v ≠ t := fun v hv => by have := near_some.1 hv; exact ⟨this.1, hne v this.2.1⟩
    rw [eP, upd_ne kt]
    by_cases hu : t ∈ ups k
    · by_cases hc : ∀ v, near c.D k = some v → v.length < t.length
      · -- the new logger is between
        have hm : k ∈ oldKids c t := by
          obtain ⟨l, el, hl⟩ := hi.held k e t hu fun v hv ev => by
            cases hn : near c.D k with
            | none => exact absurd ev (near_none.1 hn v hv)
            | some x => exact Nat.lt_of_le_of_lt ((near_some.1 hn).2.2 v hv ev) (hc x hn)
          unfold oldKids; rw [el]; exact hl
        have : near (getP c t).D k = some t := near_some.2 ⟨hu, (hlog t).2 (.inl rfl), fun v hv ev => by
          rcases (hlog v).1 ev with rfl | ev
          · exact Nat.le_refl _
          · cases hn : near c.D k with
            | none => exact absurd ev (near_none.1 hn v hv)
            | some x => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ((near_some.1 hn).2.2 v hv ev) (hc x hn))⟩
        rw [this]
        have key : ∃ p, c.par k = some p ∧ (nameOf p).take t.length ≠ t := ⟨_, pk, (begins hg.2 hu np).2 hc⟩
        -- the fold over all loggers of the placeholder
        exact (foldKids hi hk ht k kt).trans (ite_eq_left ⟨hm, key⟩)
      · have : near (getP c t).D k = near c.D k := by
          cases hn : near c.D k with
          | none => exact absurd (fun v e => by rw [hn] at e; cases e) hc
          | some x =>
            have hx := near_some.1 hn
            have : ¬x.length < t.length := fun a => hc fun v e => by rw [hn] at e; cases e; exact a
            exact near_some.2 ⟨hx.1, (hlog x).2 (.inr hx.2.1), fun v hv ev => by
              rcases (hlog v).1 ev with rfl | ev
              · omega
              · exact hx.2.2 v hv ev⟩
        rw [this]
        refine (foldKids hi hk ht k kt).trans ((ite_eq_right fun x => ?_).trans pk)
        obtain ⟨_, p, hp, hq⟩ := x; rw [pk] at hp; cases hp; exact hc ((begins hg.2 hu np).1 hq)
    · rw [near_congr (D := c.D) fun v hv => (hlog v).trans ⟨fun e => e.elim (fun e => absurd (e ▸ hv) hu) id, .inr⟩]
      exact (foldKids hi hk ht k kt).trans ((ite_eq_right fun x => hu (hk k x.1).2).trans pk)
  refine ⟨fun k e => ?_, fun k e u hu hv => ?_, fun u l e k hm => ?_, fun u hu => ?_⟩
  · rcases (hlog k).1 e with rfl | e'
    · refine ⟨hg, ?_⟩
      rw [eP, upd_same, en, near_congr (D := c.D) fun v hv => (hlog v).trans ⟨fun e => e.elim (fun e => absurd (e ▸ hv) irr) id, .inr⟩]
    · exact ⟨(hi.par k e').1, hpar k e'⟩
  · rcases (hlog k).1 e with rfl | e'
    · rw [eD]; exact w.held u hu fun v ev => hv v ((w.found v).1 ev).1 (by rw [eD]; exact (w.log v).2 ((w.found v).1 ev).2.1)
    · obtain ⟨l, a, b⟩ := hi.held k e' u hu fun v hv' ev => hv v hv' ((hlog v).2 (.inr ev))
      have : u ≠ t := fun d => by have := hv t (d ▸ hu) ((hlog t).2 (.inl rfl)); rw [d] at this; omega
      obtain ⟨m, a', b'⟩ := w.less u l (by dsimp only; rw [upd_ne this]; exact a)
      exact ⟨m, by rw [eD]; exact a', b' k b⟩
  · rw [eD] at e
    rcases w.more u l e k hm with ⟨m, a, b⟩ | ⟨rfl, b⟩
    · dsimp only at a; by_cases d : u = t
      · rw [d, upd_same] at a; cases a
      · rw [upd_ne d] at a; have := hi.kids u m a k b; exact ⟨(hlog k).2 (.inr this.1), this.2⟩
    · exact ⟨(hlog k).2 (.inl rfl), b⟩
  · rw [eK]; rw [eD] at hu
    refine w.keys (fun v hv => ?_) u hu
    dsimp only at hv ⊢; by_cases d : v = t
    · subst d; split
      · assumption
      · simp
    · rw [upd_ne d] at hv; split
      · exact hi.keys v hv
      · exact List.mem_append_left _ (hi.keys v hv)
where
  foldKids {c : C} {t : T} (hi : Inv c) (hk : ∀ k ∈ oldKids c t, c.D k = .log ∧ t ∈ ups k) (ht : t ∉ oldKids c t) (k : T) (kt : k ≠ t) :
      ((oldKids c t).foldl (kid t) (upd c.par t none)) k = if k ∈ oldKids c t ∧ (∃ p, c.par k = some p ∧ (nameOf p).take t.length ≠ t) then some (some t) else c.par k := by
    have := kids_par (f := c.par) (oldKids c t) (upd c.par t none) ht (fun k h => ⟨_, (hi.par k (hk k h).1).2⟩) (fun k h => .inl (upd_ne h)) k kt
    rw [this, upd_ne kt]
end
end PyLean.TextLibs.Lg
