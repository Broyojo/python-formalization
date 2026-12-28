import PyLean.CoreLibs.ThreadMod.SemProof

/-! The law of `Event` for all schedules, over the same condition as that of `Semaphore` -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run tryX finallyX Tries tries_congr cs)

/-- `limit`: None, or the timeout -/
inductive ECall where
  | set | clear | wait (limit : Option Int)
  deriving DecidableEq
def limitV : Option Int → V | none => noneV | some n => .int n
/-- The state is that of `Semaphore`, with `_flag` in `value`. -/
def eexec (t : Nat) (r : Req) (s : SS) : List (Option Ans × SS) := match r with
  | .attr n _ => [(some (.ok (if n = "_flag" then s.value else condV)), s)]
  | .call n a => if n = "_.notify_all()" then [(some (.ok noneV), { s with q := [], w := s.w ++ s.q })] else sexec t r s
  | _ => sexec t r s
abbrev EvB := World Rec V → V → M Rec V V
abbrev EvW := World Rec V → V × Option V → M Rec V V
def ebody (st : EvB) (wt : EvW) (t : Nat) : ECall → M Rec V V
  | .set => st (RW [] t) selfV
  | .clear => eventClear (RW [] t) selfV
  | .wait n => wt (RW [] t) (selfV, some (limitV n))
def esys (st : EvB) (wt : EvW) : Sys SS ECall := ⟨fun _ => ebody st wt, eexec⟩
def EvOk : ECall → Ans → Prop
  | .wait none, o => o = .ok (boolV true)
  | .wait (some _), o => o = .ok (boolV true) ∨ o = .ok (boolV false)
  | _, o => o = .ok noneV
def EventLawOf (st : EvB) (wt : EvW) : Prop := ∀ (times : Nat → Int) (g : G SS ECall), Reach (esys st wt) { value := boolV false, init := noneV, times := times } g →
  (∀ x ∈ g.log, EvOk x.2.1 x.2.2) ∧
  (g.s.lock = none → g.s.value = boolV true → ¬ Asleep g.s) ∧
  ((∀ x ∈ g.log, x.2.1 ≠ .set) → (∀ t h, g.run t ≠ some (.set, h)) → ∀ x ∈ g.log, ∀ n, x.2.1 = .wait n → x.2.2 = .ok (boolV false))
def EventLaw : Prop := EventLawOf (fun W => eventSet W) fun W => eventWait W

inductive EPc where
  | e0 (b : Bool) | e1 (b : Bool) (k : V) | e2 (b : Bool) (k : V) | e3 (k : V) | e4 (k k2 : V)
  | w0 (n : V) | w1 (n k : V) | w2 (n k : V) | w3 (n k : V) | w4 (n k k2 : V)
  | x (k r : V) | done (o : Ans)
def einit (_ : Nat) : ECall → EPc | .set => .e0 true | .clear => .e0 false | .wait n => .w0 (limitV n)
def eview : EPc → Req ⊕ Ans
  | .e0 _ => .inl (.attr "_cond" selfV)
  | .e1 _ k => .inl (.call "_.__enter__()" [k])
  | .e2 b _ => .inl (.set "_flag" selfV (boolV b))
  | .e3 _ => .inl (.attr "_cond" selfV)
  | .e4 _ k2 => .inl (.call "_.notify_all()" [k2])
  | .w0 _ => .inl (.attr "_cond" selfV)
  | .w1 _ k => .inl (.call "_.__enter__()" [k])
  | .w2 _ _ => .inl (.attr "_flag" selfV)
  | .w3 _ _ => .inl (.attr "_cond" selfV)
  | .w4 n _ k2 => .inl (.call "_.wait(_)" [k2, n])
  | .x k _ => .inl (.call "_.__exit__(_)" [k, noneV])
  | .done o => .inr o
def enext (_ : Nat) : EPc → V → EPc
  | .e0 b, k => .e1 b k
  | .e1 b k, _ => .e2 b k
  | .e2 b k, _ => if b = true then .e3 k else .x k noneV
  | .e3 k, k2 => .e4 k k2
  | .e4 k _, _ => .x k noneV
  | .w0 n, k => .w1 n k
  | .w1 n k, _ => .w2 n k
  | .w2 n k, v => if truthV v = false then .w3 n k else .x k v
  | .w3 n k, k2 => .w4 n k k2
  | .w4 _ k _, r => .x k r
  | .x _ r, _ => .done (.ok r)
  | .done o, _ => .done o
def emach : Mach ECall EPc := ⟨einit, eview, enext⟩
theorem edone (t : Nat) (o : Ans) (h : List V) : h.foldl (enext t) (.done o) = .done o := by
  induction h with | nil => rfl | cons _ _ ih => exact ih
theorem elink : emach.Is (esys (fun W => eventSet W) fun W => eventWait W) := by
  intro t c h; revert h
  cases c <;> simp only [replay_iff, esys, ebody, eventSet, eventClear, eventWait, Mach.at, emach, einit]
  all_goals same_m [enext.eq_1, enext.eq_2, enext.eq_3, enext.eq_4, enext.eq_5, enext.eq_6, enext.eq_7, enext.eq_8, enext.eq_9, enext.eq_10, enext.eq_11, enext.eq_12, eview.eq_1, eview.eq_2, eview.eq_3, eview.eq_4, eview.eq_5, eview.eq_6, eview.eq_7, eview.eq_8, eview.eq_9, eview.eq_10, eview.eq_11, eview.eq_12, edone, noneV]

/-! ### The invariant -/

def Got (s : SS) (t : Nat) (b : Bool) : Prop := s.lock = some t ∧ ¬ Mem t s ∧ s.value = boolV b
/-- `S`: some `set` has begun -/
def LocE (S : Prop) (s : SS) (t : Nat) : Option (ECall × EPc) → Prop
  | none => Free s t
  | some (c, p) => match p with
    | .e0 b | .e1 b _ => Free s t ∧ ((c = .set ∧ b = true ∧ S) ∨ (c = .clear ∧ b = false))
    | .e2 b _ => s.lock = some t ∧ ¬ Mem t s ∧ (s.value = boolV true → ¬ Asleep s) ∧ ((c = .set ∧ b = true ∧ S) ∨ (c = .clear ∧ b = false))
    | .e3 _ | .e4 _ _ => c = .set ∧ S ∧ Got s t true
    | .w0 n | .w1 n _ => Free s t ∧ ∃ m, c = .wait m ∧ n = limitV m
    | .w2 n _ => s.lock = some t ∧ ¬ Mem t s ∧ (s.value = boolV true → ¬ Asleep s) ∧ ∃ m, c = .wait m ∧ n = limitV m
    | .w3 n _ => Got s t false ∧ ∃ m, c = .wait m ∧ n = limitV m
    | .w4 n _ _ => (Got s t false ∨ s.lock ≠ some t ∧ Mem t s ∧ ((t, false) ∈ s.w → S)) ∧ (n = noneV → (t, true) ∉ s.q ∧ (t, true) ∉ s.w) ∧ ∃ m, c = .wait m ∧ n = limitV m
    | .x _ r => s.lock = some t ∧ ¬ Mem t s ∧ (s.value = boolV true → ¬ Asleep s) ∧ EvOk c (.ok r) ∧ (∀ m, c = .wait m → r = boolV true → S)
    | .done o => Free s t ∧ EvOk c o ∧ (∀ m, c = .wait m → o = .ok (boolV true) → S)
def Begun (f : Nat → Option (ECall × EPc)) (l : List (Nat × ECall × Ans)) : Prop := (∃ x ∈ l, x.2.1 = .set) ∨ ∃ t p, f t = some (.set, p)
def GlE (S : Prop) (s : SS) : Prop := ((s.q ++ s.w).map (·.1)).Nodup ∧ (∃ b, s.value = boolV b ∧ (b = true → S)) ∧ (s.lock = none → s.value = boolV true → ¬ Asleep s)
def EInv (s : SS) (f : Nat → Option (ECall × EPc)) (l : List (Nat × ECall × Ans)) : Prop :=
  ∃ S : Prop, (S → Begun f l) ∧ GlE S s ∧ (∀ t, LocE S s t (f t)) ∧ ∀ x ∈ l, EvOk x.2.1 x.2.2 ∧ (∀ m, x.2.1 = .wait m → x.2.2 = .ok (boolV true) → S)

/-- What a step of `Condition.wait` can be -/
def Marked (t : Nat) (s : SS) : SS := { s with q := s.q.map fun x => if x.1 = t then (t, true) else x }
theorem marked_keys (t : Nat) (s : SS) : ((Marked t s).q.map (·.1)) = s.q.map (·.1) := by
  simp only [Marked, List.map_map]; refine List.map_congr_left fun x _ => ?_; simp only [Function.comp]; split <;> simp_all
theorem marked_mem {t u : Nat} {g : Bool} {s : SS} (h : u ≠ t) : (u, g) ∈ (Marked t s).q ↔ (u, g) ∈ s.q := by
  simp only [Marked, List.mem_map]; constructor
  · rintro ⟨⟨a, b⟩, m, e⟩; split at e
    · cases e; exact absurd rfl h
    · cases e; exact m
  · intro m; exact ⟨(u, g), m, by simp [h]⟩
theorem marked_self {t : Nat} {s : SS} : (t, false) ∉ (Marked t s).q := by
  simp only [Marked, List.mem_map]; rintro ⟨⟨a, b⟩, m, e⟩; split at e
  · cases e
  · rename_i h; cases e; exact h rfl
theorem wait_cases {t : Nat} {lim : Option V} {s s' : SS} {o : Option Ans} (hx : (o, s') ∈ waitE t lim s) :
    (o = none ∧ (t, false) ∈ s.q ∧ lim ≠ some noneV ∧ s' = Marked t s) ∨
    (∃ g, o = some (.ok (boolV (!g))) ∧ s.lock = none ∧ (((t, g) ∈ s.q ∧ g = true ∧ s' = { s with lock := some t, q := out t s.q }) ∨ ((t, g) ∈ s.w ∧ s' = { s with lock := some t, w := out t s.w }))) ∨
    (¬ Mem t s ∧ o = none ∧ s' = { s with lock := none, q := s.q ++ [(t, false)] }) := by
  unfold waitE at hx
  cases hq : isIn t s.q with
  | some g =>
    have mq := isIn_some hq
    rw [hq] at hx; simp only [List.mem_append] at hx
    rcases hx with hx | hx <;> split at hx <;> simp only [List.mem_singleton, Prod.mk.injEq, List.not_mem_nil] at hx <;> obtain ⟨rfl, rfl⟩ := hx <;> rename_i h
    · obtain ⟨rfl, h⟩ := h; exact .inl ⟨rfl, mq, h, rfl⟩
    · obtain ⟨rfl, h⟩ := h; exact .inr (.inl ⟨true, rfl, h, .inl ⟨mq, rfl, rfl⟩⟩)
  | none =>
    rw [hq] at hx
    cases hw : isIn t s.w with
    | some g =>
      rw [hw] at hx; simp only at hx; split at hx
      · rename_i h; simp only [List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
        exact .inr (.inl ⟨g, rfl, h, .inr ⟨isIn_some hw, rfl⟩⟩)
      · simp at hx
    | none =>
      rw [hw] at hx; simp only [List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
      exact .inr (.inr ⟨by rintro (⟨g, h⟩ | ⟨g, h⟩); exact isIn_none hq g h; exact isIn_none hw g h, rfl, rfl⟩)
theorem not_both {t : Nat} {q w : List (Nat × Bool)} (n : ((q ++ w).map (·.1)).Nodup) {g g' : Bool} (a : (t, g) ∈ q) (b : (t, g') ∈ w) : False := by
  rw [List.map_append, List.nodup_append] at n
  exact n.2.2 _ (List.mem_map_of_mem a) _ (List.mem_map_of_mem b) rfl

/-- What a step of another thread leaves as it is for thread `u` -/
def FrameE (S : Prop) (s s' : SS) (u : Nat) : Prop := (s'.lock = some u ↔ s.lock = some u) ∧ (Mem u s' ↔ Mem u s) ∧ (s.lock = some u → s'.value = s.value ∧ (Asleep s' → Asleep s)) ∧
  ((u, false) ∈ s'.w → (u, false) ∈ s.w ∨ S) ∧ (((u, true) ∈ s'.q ∨ (u, true) ∈ s'.w) → (u, true) ∈ s.q ∨ (u, true) ∈ s.w)
theorem locE_frame {S : Prop} {s s' : SS} {u : Nat} {p : Option (ECall × EPc)} (h : FrameE S s s' u) (x : LocE S s u p) : LocE S s' u p := by
  obtain ⟨a, b, c, d, e⟩ := h
  rcases p with _ | ⟨c', p⟩
  · exact ⟨fun m => x.1 (a.1 m), fun m => x.2 (b.1 m)⟩
  · cases p <;> simp only [LocE, Free, Got] at x ⊢
    case w4 n k k2 =>
      obtain ⟨x, y, z⟩ := x; refine ⟨?_, fun h => ?_, z⟩
      · rcases x with ⟨x, m, v⟩ | ⟨x, m, w⟩
        · exact .inl ⟨a.2 x, fun h => m (b.1 h), (c x).1.trans v⟩
        · exact .inr ⟨fun h => x (a.1 h), b.2 m, fun h => (d h).elim w id⟩
      · have y := y h; have := fun h => (e h).elim y.1 y.2
        exact ⟨fun h => this (.inl h), fun h => this (.inr h)⟩
    all_goals grind
theorem locE_mono {S S' : Prop} {s : SS} {u : Nat} {p : Option (ECall × EPc)} (h : S → S') (x : LocE S s u p) : LocE S' s u p := by
  rcases p with _ | ⟨c', p⟩
  · exact x
  · cases p <;> simp only [LocE] at x ⊢ <;> grind
theorem begun_upd {f : Nat → Option (ECall × EPc)} {l : List (Nat × ECall × Ans)} {t : Nat} {c : ECall} {p p' : EPc} (h : Begun f l) (e : f t = some (c, p)) : Begun (upd f t (some (c, p'))) l := by
  rcases h with h | ⟨u, q, h⟩
  · exact .inl h
  · by_cases hu : u = t
    · subst hu; rw [e] at h; cases h; exact .inr ⟨u, p', by rw [upd_same]⟩
    · exact .inr ⟨u, q, by rw [upd_other _ hu]; exact h⟩
/-- One step of the call of thread `t` -/
def StepE (S : Prop) (s s' : SS) (t : Nat) (c : ECall) (p : EPc) (o : Option Ans) : Prop :=
  ∃ p', (o = none ∧ p' = p ∨ ∃ v, o = some (.ok v) ∧ p' = enext t p v) ∧ GlE S s' ∧ LocE S s' t (some (c, p')) ∧ ∀ u, u ≠ t → FrameE S s s' u
section
variable {S : Prop} {s : SS} {t : Nat} {c : ECall} {p : EPc}
theorem frameE_lock {s' : SS} {u : Nat} (h : u ≠ t) (a : s.lock = none ∨ s.lock = some t) (a' : s'.lock = none ∨ s'.lock = some t) (m : ∀ g, (u, g) ∈ s'.q ∨ (u, g) ∈ s'.w ↔ (u, g) ∈ s.q ∨ (u, g) ∈ s.w) (w : (u, false) ∈ s'.w → (u, false) ∈ s.w ∨ S) : FrameE S s s' u := by
  have n : s.lock ≠ some u := by rcases a with a | a <;> rw [a] <;> simp [Ne.symm h]
  have n' : s'.lock ≠ some u := by rcases a' with a | a <;> rw [a] <;> simp [Ne.symm h]
  refine ⟨by simp [n, n'], ?_, fun x => absurd x n, w, (m true).1⟩
  unfold Mem; rw [← exists_or, ← exists_or]; exact exists_congr m
theorem frameE_refl {u : Nat} : FrameE S s s u := ⟨Iff.rfl, Iff.rfl, fun _ => ⟨rfl, id⟩, .inl, id⟩
theorem stepE_wait {n k k2 : V} {o : Option Ans} {s' : SS} (G : GlE S s) (L : LocE S s t (some (c, .w4 n k k2))) (hx : (o, s') ∈ waitE t (some n) s) : StepE S s s' t c (.w4 n k k2) o := by
  obtain ⟨nd, ⟨b, bv, bS⟩, z⟩ := G; obtain ⟨L, un, m0, rfl, rfl⟩ := L
  rcases wait_cases hx with ⟨rfl, mq, ln, rfl⟩ | ⟨g, rfl, l, H⟩ | ⟨nm, rfl, rfl⟩
  · have L' : s.lock ≠ some t := by rcases L with ⟨_, m, _⟩ | ⟨m, _⟩; exact absurd (.inl ⟨_, mq⟩) m; exact m
    have ke : ∀ u, Mem u (Marked t s) ↔ Mem u s := by
      intro u; have e : ∀ l : List (Nat × Bool), (∃ g, (u, g) ∈ l) ↔ u ∈ l.map (·.1) := by intro l; simp
      unfold Mem; rw [e, e, e, e, marked_keys]; rfl
    have sl : Asleep (Marked t s) → Asleep s := by
      rintro ⟨u, hu⟩; by_cases h : u = t
      · subst h; exact absurd hu marked_self
      · exact ⟨u, (marked_mem h).1 hu⟩
    refine ⟨_, .inl ⟨rfl, rfl⟩, ⟨?_, ⟨b, bv, bS⟩, fun l v h => z l v (sl h)⟩, ⟨.inr ⟨L', (ke t).2 (.inl ⟨_, mq⟩), fun h => (not_both nd mq h).elim⟩, fun h => absurd h (by simpa using ln), m0, rfl, rfl⟩, fun u hu => ⟨Iff.rfl, ke u, fun _ => ⟨rfl, sl⟩, .inl, ?_⟩⟩
    · rw [List.map_append, marked_keys, ← List.map_append]; exact nd
    · rintro (h | h)
      · exact .inl ((marked_mem hu).1 h)
      · exact .inr h
  · have L' : (t, false) ∈ s.w → S := by rcases L with ⟨h, _⟩ | ⟨_, _, h⟩; rw [l] at h; cases h; exact h
    have ok : EvOk (.wait m0) (.ok (boolV !g)) := by
      cases m0 with
      | none => have := un rfl; rcases H with ⟨m, rfl, _⟩ | ⟨m, _⟩; exact absurd m this.1; cases g; rfl; exact absurd m this.2
      | some _ => cases g; exact .inl rfl; exact .inr rfl
    have sS : boolV (!g) = boolV true → S := by
      rcases H with ⟨_, rfl, _⟩ | ⟨m, _⟩
      · intro h; cases h
      · cases g
        · exact fun _ => L' m
        · intro h; cases h
    rcases H with ⟨m, rfl, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨_, .inr ⟨_, rfl, rfl⟩, ⟨(nodup_out nd).1, ⟨b, bv, bS⟩, by simp⟩, ⟨rfl, ?_, ?_, ok, fun _ _ => sS⟩, fun u hu => frameE_lock hu (.inl l) (.inr rfl) (fun g => by simp [mem_out, hu]) .inl⟩
      · rintro (⟨g, h⟩ | ⟨g, h⟩)
        · exact (mem_out.1 h).2 rfl
        · exact not_both nd m h
      · rintro v ⟨u, h⟩; exact z l v ⟨u, (mem_out.1 h).1⟩
    · refine ⟨_, .inr ⟨_, rfl, rfl⟩, ⟨(nodup_out nd).2, ⟨b, bv, bS⟩, by simp⟩, ⟨rfl, ?_, ?_, ok, fun _ _ => sS⟩, fun u hu => frameE_lock hu (.inl l) (.inr rfl) (fun g => by simp [mem_out, hu]) fun h => .inl (mem_out.1 h).1⟩
      · rintro (⟨g, h⟩ | ⟨g, h⟩)
        · exact not_both nd h m
        · exact (mem_out.1 h).2 rfl
      · exact fun v => z l v
  · rcases L with ⟨l, _, v⟩ | ⟨_, m, _⟩
    · have nq : ∀ g, (t, g) ∉ s.q := fun g h => nm (.inl ⟨g, h⟩)
      have nw : ∀ g, (t, g) ∉ s.w := fun g h => nm (.inr ⟨g, h⟩)
      refine ⟨_, .inl ⟨rfl, rfl⟩, ⟨?_, ⟨b, bv, bS⟩, fun _ h => by rw [v] at h; cases h⟩, ⟨.inr ⟨by simp, .inl ⟨false, by simp⟩, fun h => absurd h (nw _)⟩, fun _ => ⟨by simp [nq], nw _⟩, m0, rfl, rfl⟩, fun u hu => frameE_lock hu (.inr l) (.inl rfl) (fun g => by simp [hu]) .inl⟩
      have hp : ((s.q ++ [(t, false)] ++ s.w).map (·.1)).Perm (t :: (s.q ++ s.w).map (·.1)) := by
        simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]; exact List.perm_middle
      rw [hp.nodup_iff, List.nodup_cons]; refine ⟨fun h => nm ?_, nd⟩
      obtain ⟨⟨_, g⟩, hm, rfl⟩ := List.mem_map.1 h
      rcases List.mem_append.1 hm with hm | hm
      · exact .inl ⟨g, hm⟩
      · exact .inr ⟨g, hm⟩
    · exact absurd m nm
theorem stepE_read {v : V} (G : GlE S s) (h : LocE S s t (some (c, enext t p v))) : StepE S s s t c p (some (.ok v)) := ⟨_, .inr ⟨v, rfl, rfl⟩, G, h, fun _ _ => frameE_refl⟩
theorem stepE_enter {v : V} (G : GlE S s) (l : s.lock = none) (h : (s.value = boolV true → ¬ Asleep s) → LocE S { s with lock := some t } t (some (c, enext t p v))) : StepE S s { s with lock := some t } t c p (some (.ok v)) :=
  ⟨_, .inr ⟨v, rfl, rfl⟩, ⟨G.1, G.2.1, by simp⟩, h (G.2.2 l), fun u hu => frameE_lock hu (.inl l) (.inr rfl) (fun _ => Iff.rfl) .inl⟩
theorem stepE_all {q : Req} {o : Option Ans} {s' : SS} (G : GlE S s) (L : LocE S s t (some (c, p))) (hq : eview p = .inl q) (hx : (o, s') ∈ eexec t q s) : StepE S s s' t c p o := by
  have G' := G; obtain ⟨nd, ⟨b0, bv, bS⟩, z⟩ := G'
  cases p <;> simp only [eview, Sum.inl.injEq, reduceCtorEq] at hq
  all_goals subst hq
  case e0 b => obtain ⟨rfl, rfl⟩ := one hx; exact stepE_read G L
  case e1 b k =>
    obtain ⟨⟨_, L1⟩, L2⟩ := L
    simp only [eexec, sexec, String.reduceEq, ite_true, ite_false] at hx; split at hx
    · obtain ⟨rfl, rfl⟩ := one hx; rename_i l; exact stepE_enter G l fun h => ⟨rfl, L1, h, L2⟩
    · simp at hx
  case e2 b k =>
    obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨l, m, a, H⟩ := L
    rcases H with ⟨rfl, rfl, hS⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, .inr ⟨_, rfl, rfl⟩, ⟨nd, ⟨true, rfl, fun _ => hS⟩, by simp [l]⟩, ⟨rfl, hS, l, m, rfl⟩, fun u hu => frameE_lock hu (.inr l) (.inr l) (fun _ => Iff.rfl) .inl⟩
    · exact ⟨_, .inr ⟨_, rfl, rfl⟩, ⟨nd, ⟨false, rfl, by simp⟩, by simp [l]⟩, ⟨l, m, fun h => (by cases h), rfl, by simp⟩, fun u hu => frameE_lock hu (.inr l) (.inr l) (fun _ => Iff.rfl) .inl⟩
  case e3 k => obtain ⟨rfl, rfl⟩ := one hx; exact stepE_read G L
  case e4 k k2 =>
    obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨rfl, hS, l, m, v⟩ := L
    refine ⟨_, .inr ⟨_, rfl, rfl⟩, ⟨?_, ⟨b0, bv, bS⟩, by simp [l]⟩, ⟨l, ?_, fun _ ⟨u, h⟩ => (by simp at h), rfl, by simp⟩, fun u hu => frameE_lock hu (.inr l) (.inr l) (fun _ => by simp [or_comm]) fun _ => .inr hS⟩
    · have hp : ((([] : List (Nat × Bool)) ++ (s.w ++ s.q)).map (·.1)).Perm ((s.q ++ s.w).map (·.1)) := by rw [List.nil_append]; exact List.Perm.map _ List.perm_append_comm
      exact hp.nodup_iff.2 nd
    · rintro (⟨g, h⟩ | ⟨g, h⟩)
      · simp at h
      · rcases List.mem_append.1 h with h | h
        · exact m (.inr ⟨g, h⟩)
        · exact m (.inl ⟨g, h⟩)
  case w0 n => obtain ⟨rfl, rfl⟩ := one hx; exact stepE_read G L
  case w1 n k =>
    obtain ⟨⟨_, L1⟩, L2⟩ := L
    simp only [eexec, sexec, String.reduceEq, ite_true, ite_false] at hx; split at hx
    · obtain ⟨rfl, rfl⟩ := one hx; rename_i l; exact stepE_enter G l fun h => ⟨rfl, L1, h, L2⟩
    · simp at hx
  case w2 n k =>
    obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨l, m, a, m0, rfl, rfl⟩ := L
    simp only [ite_true, bv]; refine stepE_read G ?_
    cases b0
    · exact ⟨⟨l, m, bv⟩, m0, rfl, rfl⟩
    · exact ⟨l, m, a, by cases m0; rfl; exact .inl rfl, fun _ _ _ => bS rfl⟩
  case w3 n k => 
    obtain ⟨rfl, rfl⟩ := one hx; obtain ⟨h, m0, rfl, rfl⟩ := L
    exact stepE_read G ⟨.inl h, fun _ => ⟨fun h' => h.2.1 (.inl ⟨_, h'⟩), fun h' => h.2.1 (.inr ⟨_, h'⟩)⟩, m0, rfl, rfl⟩
  case w4 n k k2 => exact stepE_wait G L (by simpa [eexec, sexec] using hx)
  case x k r =>
    obtain ⟨rfl, rfl⟩ := one (by simpa [eexec, sexec] using hx); obtain ⟨l, m, a, ok, hS⟩ := L
    exact ⟨_, .inr ⟨_, rfl, rfl⟩, ⟨nd, ⟨b0, bv, bS⟩, fun _ => a⟩, ⟨⟨by simp, m⟩, ok, fun m h e => hS m h (by cases e; rfl)⟩, fun u hu => frameE_lock hu (.inr l) (.inl rfl) (fun _ => Iff.rfl) .inl⟩
end
theorem einv' {times : Nat → Int} {g : G SS ECall} (hr : Reach (esys (fun W => eventSet W) fun W => eventWait W) { value := boolV false, init := noneV, times := times } g) :
    ∃ f, EInv g.s f g.log ∧ Runs emach g f := by
  refine reach_inv' elink EInv ?_ ?_ ?_ ?_ hr
  · exact ⟨False, False.elim, ⟨by simp, ⟨false, rfl, by simp⟩, by simp [Asleep]⟩, fun t => by simp [LocE, Free, Mem], by simp⟩
  · rintro s f l t c ⟨S, B, G, L, O⟩ ft
    have me := L t; rw [ft] at me
    have key : ∀ S' : Prop, (S → S') → (S' → Begun (upd f t (some (c, einit t c))) l) → LocE S' s t (some (c, einit t c)) → EInv s (upd f t (some (c, einit t c))) l := by
      intro S' h b x
      obtain ⟨nd, ⟨b0, bv, bS⟩, z⟩ := G
      refine ⟨S', b, ⟨nd, ⟨b0, bv, fun e => h (bS e)⟩, z⟩, fun u => ?_, fun x hx => ⟨(O x hx).1, fun m a b => h ((O x hx).2 m a b)⟩⟩
      by_cases hu : u = t
      · subst hu; rw [upd_same]; exact x
      · rw [upd_other _ hu]; exact locE_mono h (L u)
    have old : S → Begun (upd f t (some (c, einit t c))) l := by
      intro h; rcases B h with h | ⟨u, q, h⟩
      · exact .inl h
      · refine .inr ⟨u, q, ?_⟩; rw [upd_other _ (by rintro rfl; rw [ft] at h; cases h)]; exact h
    cases c with
    | set => exact key True (fun _ => trivial) (fun _ => .inr ⟨t, _, by rw [upd_same]⟩) ⟨me, .inl ⟨rfl, rfl, trivial⟩⟩
    | clear => exact key S id old ⟨me, .inr ⟨rfl, rfl⟩⟩
    | wait m => exact key S id old ⟨me, m, rfl, rfl⟩
  · rintro s f l t c p q o s' ⟨S, B, G, L, O⟩ ft hq hx
    have me := L t; rw [ft] at me
    obtain ⟨p', hp, G', L', F⟩ := stepE_all G me hq hx
    have all : EInv s' (upd f t (some (c, p'))) l := by
      refine ⟨S, fun h => begun_upd (B h) ft, G', fun u => ?_, O⟩
      by_cases hu : u = t
      · subst hu; rw [upd_same]; exact L'
      · rw [upd_other _ hu]; exact locE_frame (F u hu) (L u)
    rcases hp with ⟨rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · have : upd f t (some (c, p')) = f := by
        funext u; by_cases hu : u = t
        · subst hu; rw [upd_same, ft]
        · rw [upd_other _ hu]
      rw [this] at all; exact all
    · exact all
  · rintro s f l t c p o ⟨S, B, G, L, O⟩ ft hq
    have me := L t; rw [ft] at me
    have hp : p = .done o := by simp only [emach] at hq; cases p <;> simp [eview] at hq; rw [hq]
    subst hp
    refine ⟨S, fun h => ?_, G, fun u => ?_, fun x hx => ?_⟩
    · rcases B h with ⟨x, hx, h⟩ | ⟨u, q, h⟩
      · exact .inl ⟨x, List.mem_cons_of_mem _ hx, h⟩
      · by_cases hu : u = t
        · subst hu; rw [ft] at h; cases h; exact .inl ⟨_, List.mem_cons_self, rfl⟩
        · exact .inr ⟨u, q, by rw [upd_other _ hu]; exact h⟩
    · by_cases hu : u = t
      · subst hu; rw [upd_same]; exact me.1
      · rw [upd_other _ hu]; exact L u
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact me.2
      · exact O x hx
theorem einv {times : Nat → Int} {g : G SS ECall} (hr : Reach (esys (fun W => eventSet W) fun W => eventWait W) { value := boolV false, init := noneV, times := times } g) :
    ∃ f, EInv g.s f g.log ∧ ∀ t, (f t).map (·.1) = (g.run t).map (·.1) := by
  obtain ⟨f, i, r⟩ := einv' hr
  exact ⟨f, i, r.weak⟩
theorem eventLaw_proven : EventLaw := by
  intro times g hr
  obtain ⟨f, ⟨S, B, G, L, O⟩, fg⟩ := einv hr
  refine ⟨fun x hx => (O x hx).1, G.2.2, fun a b x hx n e => ?_⟩
  have nS : ¬ S := fun h => by
    rcases B h with ⟨x, hx, h⟩ | ⟨u, q, h⟩
    · exact a x hx h
    · have := fg u; rw [h] at this
      cases hg : g.run u with
      | none => rw [hg] at this; cases this
      | some y => rw [hg] at this; obtain ⟨c, y⟩ := y; cases this; exact b u y hg
  have o := O x hx; rw [e] at o
  cases n with
  | none => exact absurd (o.2 none rfl o.1) nS
  | some n => rcases o.1 with h | h; exact absurd (o.2 _ rfl h) nS; exact h

/-! ### Wrong bodies -/

/-- `notify()` for `notify_all()`: the flag is True, and the second of two threads sleeps on. -/
theorem event_w1_refuted : ¬ EventLawOf (fun W => eventSet_w1 W) fun W => eventWait W := fun law => by
  obtain ⟨g, ⟨_, h, _⟩, v⟩ := law_at (law fun _ => 0) ([(0, .start (.wait none))] ++ goes 0 5 ++ [(1, .start (.wait none))] ++ goes 1 5 ++ [(2, .start .set)] ++ goes 2 6)
    (fun g => decide (g.s.value = boolV true ∧ g.s.lock = none ∧ g.s.q = [(1, false)])) (a := true) (by decide +kernel)
  replace v := of_decide_eq_true v
  exact h v.2.1 v.1 ⟨1, by simp [v]⟩
/-- `wait` that looks at the flag again: `set` and `clear` come before the thread has the lock again, and `wait()` gives False. -/
theorem event_w2_refuted : ¬ EventLawOf (fun W => eventSet W) fun W => eventWait_w2 W := fun law => by
  obtain ⟨g, ⟨h, _⟩, v⟩ := law_at (law fun _ => 0) ([(0, .start (.wait none))] ++ goes 0 5 ++ [(1, .start .set)] ++ goes 1 7 ++ [(1, .start .clear)] ++ goes 1 5 ++ goes 0 4)
    (fun g => decide ((0, .wait none, .ok (boolV false)) ∈ g.log)) (a := true) (by decide +kernel)
  have := h _ (of_decide_eq_true v); simp [EvOk] at this; exact absurd this (by decide)
end PyLean.CoreLibs.ThreadMod
