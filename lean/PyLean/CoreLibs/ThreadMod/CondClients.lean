import PyLean.CoreLibs.ThreadMod.CondLaw

/-! `Semaphore`, `BoundedSemaphore` and `Event` run on the bodies of `Condition`: their laws -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh

/-- `_value` (or `_flag`) and `_initial_value`; `times` is what the clock will answer, `k` how often it was asked. -/
structure SD where
  value : V
  init : V
  times : Nat → Int
  k : Nat := 0
def mkS (d : SD) (a : AC) : SS := { value := d.value, init := d.init, lock := a.lock, q := a.q, w := a.w, times := d.times, k := d.k }
def dexec (_ : Nat) (r : Req) (d : SD) : List (Option Ans × SD) := match r with
  | .attr n _ => [(some (.ok (if n = "_value" then d.value else if n = "_initial_value" then d.init else condV)), d)]
  | .set _ _ v => [(some (.ok noneV), { d with value := v })]
  | .call n _ => if n = "_time()" then [(some (.ok (.int (d.times d.k))), { d with k := d.k + 1 })] else []
def edexec (t : Nat) (r : Req) (d : SD) : List (Option Ans × SD) := match r with
  | .attr n _ => [(some (.ok (if n = "_flag" then d.value else condV)), d)]
  | r => dexec t r d
def sclient (acq : AcqB) (rel : RelB) : Client SD SCall := ⟨sbody acq rel, dexec⟩
def eclient (st : EvB) (wt : EvW) : Client SD ECall := ⟨fun _ => ebody st wt, edexec⟩

theorem isIn_of {t : Nat} {g : Bool} : ∀ {l : List (Nat × Bool)}, (l.map (·.1)).Nodup → (t, g) ∈ l → isIn t l = some g
  | (u, e) :: l, n, h => by
    simp only [List.map_cons, List.nodup_cons] at n
    rcases List.mem_cons.1 h with h | h
    · cases h; simp [isIn]
    · have ne : u ≠ t := by rintro rfl; exact n.1 (List.mem_map_of_mem (f := (·.1)) h)
      have := isIn_of n.2 h; simpa [isIn, ne] using this
theorem isIn_not {t : Nat} {l : List (Nat × Bool)} (h : ∀ g, (t, g) ∉ l) : isIn t l = none := by
  cases e : isIn t l with
  | none => rfl
  | some g => exact absurd (isIn_some e) (h g)
section
variable {t : Nat} {l : V} {d : SD} {a : AC}
theorem wait_join (nm : ¬ AMem t a) : (none, mkS d { a with lock := none, q := a.q ++ [(t, false)] }) ∈ waitE t (some l) (mkS d a) := by
  unfold waitE mkS; rw [isIn_not fun g h => nm ⟨g, .inl h⟩, isIn_not fun g h => nm ⟨g, .inr h⟩]; simp
theorem wait_late' (nd : ((a.q ++ a.w).map (·.1)).Nodup) (h : (t, false) ∈ a.q) (nl : l ≠ noneV) : (none, mkS d { a with q := mark t a.q }) ∈ waitE t (some l) (mkS d a) := by
  have nq : (a.q.map (·.1)).Nodup := by rw [List.map_append] at nd; exact (List.nodup_append.1 nd).1
  unfold waitE mkS; rw [isIn_of nq h]; simp [nl, mark]
theorem wait_wake {g : Bool} (nd : ((a.q ++ a.w).map (·.1)).Nodup) (l0 : a.lock = none) (h : (t, g) ∈ a.w ∨ g = true ∧ (t, g) ∈ a.q) : (some (.ok (boolV !g)), mkS d { lock := some t, q := out t a.q, w := out t a.w }) ∈ waitE t (some l) (mkS d a) := by
  have nq : (a.q.map (·.1)).Nodup := by rw [List.map_append] at nd; exact (List.nodup_append.1 nd).1
  have nw : (a.w.map (·.1)).Nodup := by rw [List.map_append] at nd; exact (List.nodup_append.1 nd).2.1
  rcases h with h | ⟨rfl, h⟩
  · have n : ∀ g', (t, g') ∉ a.q := fun g' h' => not_both nd h' h
    have e : out t a.q = a.q := out_none fun x hx e => n x.2 (by rw [← e]; exact hx)
    unfold waitE mkS; rw [isIn_not n, isIn_of nw h, e]; simp [l0]
  · have n : ∀ g', (t, g') ∉ a.w := fun g' h' => not_both nd h h'
    have e : out t a.w = a.w := out_none fun x hx e => n x.2 (by rw [← e]; exact hx)
    unfold waitE mkS; rw [isIn_of nq h, e]; simp [l0]
end
theorem not_meth {n : String} {l : List V} (h : ¬ IsMeth (.call n l)) : n ≠ "_.__enter__()" ∧ n ≠ "_.__exit__(_)" ∧ n ≠ "_.wait(_)" ∧ n ≠ "_.notify()" ∧ n ≠ "_.notify(_)" ∧ n ≠ "_.notify_all()" := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> exact h rfl
theorem dexec_own {t : Nat} {q : Req} {d d' : SD} {a : AC} {o : Option Ans} (h : ¬ IsMeth q) (hx : (o, d') ∈ dexec t q d) : (o, mkS d' a) ∈ sexec t q (mkS d a) := by
  cases q with
  | attr n o => simp only [dexec, List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp [sexec, mkS]
  | set n o v => simp only [dexec, List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp [sexec, mkS]
  | call n l =>
    simp only [dexec] at hx; split at hx
    · rename_i e; subst e; simp only [List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp [sexec, mkS]
    · cases hx
theorem covers_sem (acq : AcqB) (rel : RelB) : Covers (sclient acq rel) (ssys acq rel) mkS (fun n => n ≠ "_.notify_all()") where
  body := rfl
  own := fun t q d a o d' h hx => dexec_own h hx
  enter := fun t o d a l => by simp [ssys, sexec, mkS, l]
  exit := fun t o d a => by simp [ssys, sexec, mkS]
  join := fun t o l d a nm => by simpa [ssys, sexec] using wait_join nm
  late := fun t o l d a nd h nl => .inr (by simpa [ssys, sexec] using wait_late' nd h nl)
  wake := fun t o l d a g nd l0 h _ => by simpa [ssys, sexec] using wait_wake (l := l) nd l0 h
  one := fun _ t o d a => by simp [ssys, sexec, mkS]
  many := fun _ t o n d a => by simp [ssys, sexec, mkS]
  all := fun h => absurd rfl h
theorem covers_event (st : EvB) (wt : EvW) : Covers (eclient st wt) (esys st wt) mkS (fun _ => True) where
  body := rfl
  own := fun t q d a o d' h hx => by
    cases q with
    | attr n o => simp only [eclient, edexec, List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp [esys, eexec, mkS]
    | set n o v => exact dexec_own (t := t) h hx
    | call n l => simp only [esys, eexec, (not_meth h).2.2.2.2.2, ite_false]; exact dexec_own (t := t) h hx
  enter := fun t o d a l => by simp [esys, eexec, sexec, mkS, l]
  exit := fun t o d a => by simp [esys, eexec, sexec, mkS]
  join := fun t o l d a nm => by simpa [esys, eexec, sexec] using wait_join nm
  late := fun t o l d a nd h nl => .inr (by simpa [esys, eexec, sexec] using wait_late' nd h nl)
  wake := fun t o l d a g nd l0 h _ => by simpa [esys, eexec, sexec] using wait_wake (l := l) nd l0 h
  one := fun _ t o d a => by simp [esys, eexec, sexec, mkS]
  many := fun _ t o n d a => by simp [esys, eexec, sexec, mkS]
  all := fun _ t o d a => by simp [esys, eexec, mkS]
theorem mem_mk {t : Nat} {d : SD} {a : AC} (h : Mem t (mkS d a)) : AMem t a := by
  rcases h with ⟨g, h⟩ | ⟨g, h⟩; exact ⟨g, .inl h⟩; exact ⟨g, .inr h⟩
/-- What the machine asks for is what the body asks for. -/
theorem runs_view {S C P : Type} {X : Mach C P} {Y : Sys S C} (L : X.Is Y) {g : G S C} {f : Nat → Option (C × P)} (R : Runs X g f) {t : Nat} {c : C} {h : List Ans} {q : Req} (hr : g.run t = some (c, h)) (hq : replay (Y.body (h.length + 1) t c) h = .inl q) : ∃ p, f t = some (c, p) ∧ X.view p = .inl q := by
  have := R t; rw [hr] at this; obtain ⟨h', rfl, e⟩ := this
  refine ⟨_, e, ?_⟩; rw [← L t c h', ← hq, List.length_map]
theorem lim_ok {w : Wait} {st : V × V} (h : Lim w st) : IsLim st.1 := by
  cases w <;> simp only [Lim] at h; exact .inl h; exact .inl h; exact .inr h.1
theorem disc_sem (bd : Bool) {v : Int} (h0 : 0 ≤ v) (times : Nat → Int) : Discipline (ssys (fun k W => semaphoreAcquire W k) (srel bd)) mkS (fun n => n ≠ "_.notify_all()") (mkS { value := .int v, init := .int v, times := times } {}) := by
  intro g hr d a es t c h q hc hq
  obtain ⟨f, ⟨i, _, L, _⟩, R⟩ := sinv' h0 hr
  obtain ⟨p, hp, hv⟩ := runs_view (slink bd) R hc hq
  have L := L t; rw [hp, es] at L
  have lk : (mkS d a).lock = a.lock := rfl
  rcases c with w | n <;> cases p <;> simp only [LocS] at L <;> try exact L.elim
  all_goals simp only [smach, sview, Sum.inl.injEq, reduceCtorEq] at hv
  all_goals subst hv
  all_goals simp only [Proper, String.reduceEq, or_self, or_false, false_or, false_implies, true_implies, and_true, true_and, ne_eq, not_false_eq_true, or_true, true_or]
  case w b k k2 st =>
    refine ⟨?_, _, _, rfl, lim_ok L.2.2.1⟩
    rcases L.2.2.2 with ⟨h, _⟩ | ⟨_, h⟩; exact .inl h.1; exact .inr (mem_mk h)
  case acquire.x => exact L.1.1
  case release.x => exact L.2.2.1
  case release.xe => exact L.2.2.2.1
  case r5 m k k2 => exact ⟨L.2.2.1, by obtain ⟨rfl, _⟩ := L; exact ⟨_, _, rfl⟩⟩
theorem disc_event (times : Nat → Int) : Discipline (esys (fun W => eventSet W) fun W => eventWait W) mkS (fun _ => True) (mkS { value := boolV false, init := noneV, times := times } {}) := by
  intro g hr d a es t c h q hc hq
  obtain ⟨f, ⟨S, _, _, L, _⟩, R⟩ := einv' (times := times) hr
  obtain ⟨p, hp, hv⟩ := runs_view elink R hc hq
  have L := L t; rw [hp, es] at L
  cases p <;> simp only [LocE] at L
  all_goals simp only [emach, eview, Sum.inl.injEq, reduceCtorEq] at hv
  all_goals subst hv
  all_goals simp only [Proper, String.reduceEq, or_self, or_false, false_or, false_implies, true_implies, and_true, true_and, implies_true, or_true, true_or]
  case e4 k k2 => exact L.2.2.1
  case w4 n k k2 =>
    obtain ⟨L, _, m, _, rfl⟩ := L
    refine ⟨?_, _, _, rfl, by cases m; exact .inl rfl; exact .inr ⟨_, rfl⟩⟩
    rcases L with h | h; exact .inl h.1; exact .inr (mem_mk h.2.1)
  case x k r => exact L.1

/-! ### The laws -/

/-- What `Semaphore` does on the bodies `B` of `Condition`: the values and the answers as in `SemLawOf`; and if each call under way is one that sleeps, and there is one, no permit is left. -/
def SemBodiesOf (bd : Bool) (B : CBodies) (acq : AcqB) (rel : RelB) : Prop := ∀ (v : Int) (times : Nat → Int) (g : GC SD SCall), 0 ≤ v → ReachC (sclient acq rel) B { value := .int v, init := .int v, times := times } g →
  ∃ i : Int, g.d.value = .int i ∧ 0 ≤ i ∧ (bd = true → i ≤ v) ∧
    ((∀ t n h, g.run t ≠ some (.release n, h)) → 0 ≤ v + balance g.log) ∧
    ((∀ t, g.run t = none) → i = v + balance g.log ∧ g.c.lock = none ∧ g.c.dq = []) ∧
    (g.c.lock = none → (∀ t, g.run t = none ∨ Sleeps (sclient acq rel) B g t) → (∃ t, Sleeps (sclient acq rel) B g t) → i = 0) ∧
    ∀ x ∈ g.log, Gives bd x.2.1 x.2.2
def SemaphoreBodies : Prop := SemBodiesOf false {} (fun k W => semaphoreAcquire W k) fun W => semaphoreRelease W
def BoundedSemaphoreBodies : Prop := SemBodiesOf true {} (fun k W => semaphoreAcquire W k) fun W => boundedSemaphoreRelease W
theorem idle_none {D C S : Type} {X : Client D C} {mk : D → AC → S} {g : GC D C} {ga : G S C} {a : AC} {ph : Nat → Ph} {q1 q2 : List (Nat × Bool)} (I : Same X mk g ga a ph q1 q2) {t : Nat} (h : g.run t = none) : ga.run t = none ∧ ¬ AMem t a := by
  refine ⟨by rw [I.2.2.1 t, h]; rfl, ?_⟩
  have := I.2.2.2.2 t; rw [h] at this; have L := I.2.2.2.1.lo t; rw [show ph t = .idle from this] at L; exact L
theorem semBodies (bd : Bool) : SemBodiesOf bd {} (fun k W => semaphoreAcquire W k) (srel bd) := by
  intro v times g h0 hr
  obtain ⟨ga, a, ph, q1, q2, ra, I⟩ := cond_sim (covers_sem _ _) (disc_sem bd h0 times) hr
  obtain ⟨i, e1, e2, e3, e4, e5, e6, e7⟩ := semLaw bd v times ga h0 ra
  have I' := I
  obtain ⟨es, el, er, Sm, H⟩ := I
  rw [el] at e4 e5 e7; rw [es] at e1 e5 e6
  refine ⟨i, e1, e2, e3, fun h => e4 fun t n l hl => ?_, fun h => ?_, fun lk h ⟨t, ht⟩ => ?_, e7⟩
  · rw [er t] at hl
    cases hg : g.run t with
    | none => rw [hg] at hl; cases hl
    | some x => rw [hg] at hl; obtain ⟨c, l'⟩ := x; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl; exact h t n l' (by rw [hg, hl.1])
  · obtain ⟨a1, a2, a3, a4⟩ := e5 fun t => (idle_none I' (h t)).1
    have cl : g.c.lock = none := by
      have := Sm.lock; cases hl : g.c.lock with
      | none => rfl
      | some u =>
        have hu := H u; rw [h u] at hu; rw [hl, show a.lock = none from a2] at this; simp [show ph u = .idle from hu, isClean] at this
    obtain ⟨_, rfl, dq⟩ := S_free Sm cl
    have : a.q = q2 := Sm.spl
    exact ⟨a1, cl, by rw [dq, ← this, show a.q = [] from a3]; rfl⟩
  · have b := e6 (S_free Sm lk).1 ⟨t, sleeps_model I' lk ht⟩
    have w0 : a.w = [] := by
      rcases hw : a.w with _ | ⟨⟨u, g'⟩, r⟩
      · rfl
      · exfalso; have m : (u, g') ∈ a.w := by rw [hw]; exact List.mem_cons_self
        rcases h u with h | h
        · exact (idle_none I' h).2 ⟨g', .inr m⟩
        · exact not_both Sm.nd (sleeps_model I' lk h) m
    have : i ≤ (a.w.length : Int) := b
    rw [w0] at this; simp at this; omega
theorem semaphoreBodies_proven : SemaphoreBodies := semBodies false
theorem boundedSemaphoreBodies_proven : BoundedSemaphoreBodies := semBodies true
def EventBodiesOf (B : CBodies) (st : EvB) (wt : EvW) : Prop := ∀ (times : Nat → Int) (g : GC SD ECall), ReachC (eclient st wt) B { value := boolV false, init := noneV, times := times } g →
  (∀ x ∈ g.log, EvOk x.2.1 x.2.2) ∧
  (g.c.lock = none → g.d.value = boolV true → ∀ t, ¬ Sleeps (eclient st wt) B g t) ∧
  ((∀ x ∈ g.log, x.2.1 ≠ .set) → (∀ t h, g.run t ≠ some (.set, h)) → ∀ x ∈ g.log, ∀ n, x.2.1 = .wait n → x.2.2 = .ok (boolV false))
def EventBodies : Prop := EventBodiesOf {} (fun W => eventSet W) fun W => eventWait W
theorem eventBodies_proven : EventBodies := by
  intro times g hr
  obtain ⟨ga, a, ph, q1, q2, ra, I⟩ := cond_sim (covers_event _ _) (disc_event times) hr
  obtain ⟨e1, e2, e3⟩ := eventLaw_proven times ga ra
  have I' := I
  obtain ⟨es, el, er, Sm, H⟩ := I
  rw [el] at e1 e3; rw [es] at e2
  refine ⟨e1, fun lk v t ht => e2 (S_free Sm lk).1 v ⟨t, sleeps_model I' lk ht⟩, fun h1 h2 => e3 h1 fun t l hl => ?_⟩
  rw [er t] at hl
  cases hg : g.run t with
  | none => rw [hg] at hl; cases hl
  | some x => rw [hg] at hl; obtain ⟨c, l'⟩ := x; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hl; exact h2 t l' (by rw [hg, hl.1])

end PyLean.CoreLibs.ThreadMod
