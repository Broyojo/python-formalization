import PyLean.CoreLibs.ThreadMod.CondWrong
import PyLean.CoreLibs.FutMod.FutThm

/-! `Future` run on the bodies of `Condition`: its law -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.FutMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.ThreadMod

structure FD where
  st : V := sP
  res : V := noneV
  exc : V := noneV
  deriving DecidableEq
def mkF (d : FD) (a : AC) : FS := { st := d.st, res := d.res, exc := d.exc, lock := a.lock, q := a.q.map (·.1), w := a.w.map (·.1) }
def fdexec (_ : Nat) (r : Req) (d : FD) : List (Option Ans × FD) := match r with
  | .attr n _ => [(some (.ok (if n = "_state" then d.st else if n = "_result" then d.res else if n = "_exception" then d.exc else if n = "_waiters" then lstV [] else condV)), d)]
  | .set n _ v => [(some (.ok noneV), if n = "_state" then { d with st := v } else if n = "_result" then { d with res := v } else { d with exc := v })]
  | .call _ _ => [(some (.ok noneV), d)]
def fclient (B : Bodies) : Client FD FCall := ⟨fbody B, fdexec⟩
theorem out_map (t : Nat) (l : List (Nat × Bool)) : (ThreadMod.out t l).map (·.1) = (l.map (·.1)).filter (· ≠ t) := by
  unfold ThreadMod.out; rw [List.filter_map]; rfl
theorem covers_fut (B : Bodies) : Covers (fclient B) (fsys B) mkF (fun n => n ≠ "_.notify(_)") where
  body := rfl
  own := fun t q d a o d' h hx => by
    cases q with
    | attr n o => simp only [fclient, fdexec, List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp [fsys, fexec, mkF]
    | set n o v => simp only [fclient, fdexec, List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp only [fsys, fexec, mkF, List.mem_singleton, Prod.mk.injEq, true_and]; repeat' split
                   all_goals rfl
    | call n l =>
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := not_meth h
      simp only [fclient, fdexec, List.mem_singleton, Prod.mk.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx; simp [fsys, fexec, h1, h2, h3, h4, h6]
  enter := fun t o d a l => by simp [fsys, fexec, mkF, l]
  exit := fun t o d a => by simp [fsys, fexec, mkF]
  join := fun t o l d a nm => by
    have n1 : t ∉ a.q.map (·.1) := fun h => by obtain ⟨⟨_, g⟩, m, rfl⟩ := List.mem_map.1 h; exact nm ⟨g, .inl m⟩
    have n2 : t ∉ a.w.map (·.1) := fun h => by obtain ⟨⟨_, g⟩, m, rfl⟩ := List.mem_map.1 h; exact nm ⟨g, .inr m⟩
    simp only [fsys, fexec, String.reduceEq, ite_false, ite_true, fwait, mkF, n1, n2]; simp
  late := fun t o l d a nd h nl => .inl (by simp only [mkF, mark_keys])
  wake := fun t o l d a g nd l0 h gl => by
    rcases h with h | ⟨rfl, h⟩
    · have n : ∀ g', (t, g') ∉ a.q := fun g' h' => not_both nd h' h
      have e : ThreadMod.out t a.q = a.q := out_none fun x hx e => n x.2 (by rw [← e]; exact hx)
      have m : t ∈ a.w.map (·.1) := List.mem_map_of_mem (f := (·.1)) h
      simp only [fsys, fexec, String.reduceEq, ite_false, ite_true, fwait, mkF, m, l0, e, out_map, List.getElem?_cons_succ, List.getElem?_cons_zero]
      cases g
      · simp
      · have := gl rfl; simp [this]
    · have n : ∀ g', (t, g') ∉ a.w := fun g' h' => not_both nd h h'
      have e : ThreadMod.out t a.w = a.w := out_none fun x hx e => n x.2 (by rw [← e]; exact hx)
      have m : t ∈ a.q.map (·.1) := List.mem_map_of_mem (f := (·.1)) h
      have m' : t ∉ a.w.map (·.1) := fun h => by obtain ⟨⟨_, g⟩, m2, rfl⟩ := List.mem_map.1 h; exact n g m2
      have := gl rfl
      simp only [fsys, fexec, String.reduceEq, ite_false, ite_true, fwait, mkF, m, m', l0, e, out_map, List.getElem?_cons_succ, List.getElem?_cons_zero]
      simp [this]
  one := fun _ t o d a => by simp [fsys, fexec, mkF, List.map_drop, List.map_take]
  many := fun h => absurd rfl h
  all := fun _ t o d a => by simp [fsys, fexec, mkF]
theorem disc_fut : Discipline (fsys {}) mkF (fun n => n ≠ "_.notify(_)") (mkF {} {}) := by
  intro g hr d a es t c h q hc hq
  obtain ⟨f, ⟨_, L, _⟩, R⟩ := finv' hr
  obtain ⟨p, hp, hv⟩ := runs_view flink R hc hq
  have L := L t; rw [hp, es] at L
  cases p <;> simp only [LocF, Own] at L
  all_goals simp only [fmach, fview, Sum.inl.injEq, reduceCtorEq] at hv
  all_goals subst hv
  all_goals simp only [Proper, String.reduceEq, or_self, or_false, false_or, false_implies, true_implies, and_true, true_and, implies_true, or_true, true_or, ne_eq, not_false_eq_true]
  case s8 => obtain ⟨_, _, _, L, _⟩ := L; exact L.1
  case c6 => exact L.2.1.1
  case x => exact L.1.1
  case xe => exact L.1.1
  case xi => exact L.1.1
  case g8 l k k2 =>
    obtain ⟨n, _, rfl, L⟩ := L
    refine ⟨?_, _, _, rfl, by cases n; exact .inl rfl; exact .inr ⟨_, rfl⟩⟩
    rcases L with h | ⟨_, h | h⟩
    · exact .inl h.1.1
    · obtain ⟨⟨_, g⟩, m, rfl⟩ := List.mem_map.1 h; exact .inr ⟨g, .inl m⟩
    · obtain ⟨⟨_, g⟩, m, rfl⟩ := List.mem_map.1 h; exact .inr ⟨g, .inr m⟩
/-- The outcome that the fields show -/
def finD (d : FD) : Option Fin := finOf (mkF d {})
def FutureBodiesOf (C : CBodies) (B : Bodies) : Prop := ∀ g : GC FD FCall, ReachC (fclient B) C {} g →
  (∀ x ∈ g.log, Fits (finD g.d) x.2.1 x.2.2) ∧ (wins g.log).length ≤ 1 ∧ (g.c.lock = none → finD g.d ≠ none → ∀ t, ¬ Sleeps (fclient B) C g t)
def FutureBodies : Prop := FutureBodiesOf {} {}
theorem futureBodies_proven : FutureBodies := by
  intro g hr
  obtain ⟨ga, a, ph, q1, q2, ra, I⟩ := cond_sim (covers_fut _) disc_fut hr
  obtain ⟨e1, e2, e3⟩ := futureLaw_proven ga ra
  have I' := I
  obtain ⟨es, el, er, Sm, H⟩ := I
  rw [el] at e1 e2; rw [es] at e1 e3
  refine ⟨e1, e2, fun lk v t ht => ?_⟩
  have := e3 (S_free Sm lk).1 v
  have m := List.mem_map_of_mem (f := (·.1)) (sleeps_model I' lk ht)
  rw [show a.q.map (·.1) = [] from this] at m; cases m
end PyLean.CoreLibs.FutMod
