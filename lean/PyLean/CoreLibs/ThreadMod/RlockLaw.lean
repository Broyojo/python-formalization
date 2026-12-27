import PyLean.CoreLibs.ThreadMod.Sched
import PyLean.CoreLibs.ThreadMod.LocksWrongDefs

/-! The law of `_RLock`: for all schedules, one thread holds it. -/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.ThreadMod

open PyLean
open PyLean.TextLibs.Sh
open PyLean.CoreLibs.Cli (raise bind_run pure_run raise_run tryX finallyX cs)

/-- The fields of the `_RLock`; `held` is the state of the `_thread.lock` in `_block`. -/
structure RS where
  held : Bool := false
  owner : V := .at 0 []
  count : V := .int 0
  deriving DecidableEq
/-- The arguments that a lock takes: `(True, -1)`, `(False, -1)` and `(True, n)`; it refuses the others with a ValueError. -/
inductive Wait where
  | forever | try_ | within (n : Nat)
  deriving DecidableEq
def Wait.blocking : Wait → V | .try_ => boolV false | _ => boolV true
def Wait.timeout : Wait → V | .within n => .int n | _ => .int (-1)
inductive RCall where
  | acquire (w : Wait)
  | release
  deriving DecidableEq
def selfV : V := .at 4 (cs "self")
def blockV : V := .at 4 (cs "block")
/-- What the fields and the `_thread.lock` answer. An `acquire` of a lock that is held gives False at once without `blocking`, and at any time with a timeout that is not -1; else the thread waits. -/
def rexec (_ : Nat) (q : Req) (s : RS) : List (Option Ans × RS) := match q with
  | .attr n _ => if n = "_owner" then [(some (.ok s.owner), s)] else if n = "_count" then [(some (.ok s.count), s)] else [(some (.ok blockV), s)]
  | .set n _ v => [(some (.ok (.at 0 [])), if n = "_owner" then { s with owner := v } else { s with count := v })]
  | .call n a => if n = "_.release()" then (if s.held = true then [(some (.ok (.at 0 [])), { s with held := false })] else [(some (.error (excV "RuntimeError" [tx "release unlocked lock"])), s)])
    else if s.held = false then [(some (.ok (boolV true)), { s with held := true })]
    else if a[1]? = some (boolV false) ∨ a[2]? ≠ some (.int (-1)) then [(some (.ok (boolV false)), s)] else []
def rbody (rel : World Rec V → V → M Rec V V) (t : Nat) : RCall → M Rec V V
  | .acquire w => rlockAcquire (RW [] t) (selfV, some w.blocking, some w.timeout)
  | .release => rel (RW [] t) selfV
def rsys (rel : World Rec V → V → M Rec V V) : Sys RS RCall := ⟨fun _ => rbody rel, rexec⟩
/-- How often thread `t` has the lock: the `acquire` calls that gave something true less the `release` calls that raised nothing -/
def depth (t : Nat) : List (Nat × RCall × Ans) → Int
  | [] => 0
  | (u, c, o) :: l => depth t l + if u = t then (match c, o with | .acquire _, .ok v => if truthV v = true then 1 else 0 | .release, .ok _ => -1 | _, _ => 0) else 0
def cannotRelease : V := excV "RuntimeError" [tx "cannot release un-acquired lock"]
/-- Each `release` that has ended: a RuntimeError if its thread did not have the lock, else None. -/
def RelOk : List (Nat × RCall × Ans) → Prop
  | [] => True
  | (t, c, o) :: l => (c = .release → o = if depth t l = 0 then .error cannotRelease else .ok (.at 0 [])) ∧ RelOk l
/-- Thread `t` has the lock: `acquire` has given it more often than `release` has taken it back, where a `release` that is under way counts as if it had. -/
def Has (t : Nat) (g : G RS RCall) : Prop := (match g.run t with | some (.release, _) => 1 | _ => 0) < depth t g.log
def RlockLawOf (rel : World Rec V → V → M Rec V V) : Prop := ∀ g, Reach (rsys rel) {} g →
  (∀ t, 0 ≤ depth t g.log) ∧ (∀ t u, Has t g → Has u g → t = u) ∧ (∀ t, Has t g → g.s.held = true) ∧ RelOk g.log ∧
  ((∀ t, g.run t = none) → (∀ t, depth t g.log = 0) → g.s = {})
def RlockLaw : Prop := RlockLawOf fun W => rlockRelease W

/-! ### The program counters -/

inductive RPc where
  | a0 (me : Int) (b i : V) | a1 | a2 (c : V) | b1 (me : Int) (b i : V) | b2 (me : Int) (k b i : V) | b3 (me : Int) (r : V) | b4 (r : V)
  | r0 (me : Int) | r1 | r2 (c : V) | r3 | r4 | r5 (k : V)
  | done (o : Ans)
def rinit (t : Nat) : RCall → RPc | .acquire w => .a0 t w.blocking w.timeout | .release => .r0 t
def rview : RPc → Req ⊕ Ans
  | .a0 _ _ _ | .r0 _ => .inl (.attr "_owner" selfV)
  | .a1 | .r1 => .inl (.attr "_count" selfV)
  | .a2 c | .r2 c => .inl (.set "_count" selfV c)
  | .b1 _ _ _ | .r4 => .inl (.attr "_block" selfV)
  | .b2 _ k b i => .inl (.call "_.acquire(_, _)" [k, b, i])
  | .b3 me _ => .inl (.set "_owner" selfV (.int me))
  | .b4 _ => .inl (.set "_count" selfV (.int 1))
  | .r3 => .inl (.set "_owner" selfV (.at 0 []))
  | .r5 k => .inl (.call "_.release()" [k])
  | .done o => .inr o
def rnext (_ : Nat) : RPc → V → RPc
  | .done o, _ => .done o
  | .a0 me b i, v => if v = .int me then .a1 else .b1 me b i
  | .a1, v => match addV v (.int 1) with | .ok c => .a2 c | .error e => .done (.error e)
  | .a2 _, _ => .done (.ok (.int 1))
  | .b1 me b i, k => .b2 me k b i
  | .b2 me _ _ _, r => if truthV r = true then .b3 me r else .done (.ok r)
  | .b3 _ r, _ => .b4 r
  | .b4 r, _ => .done (.ok r)
  | .r0 me, v => if v ≠ .int me then .done (.error cannotRelease) else .r1
  | .r1, v => match subV v (.int 1) with | .ok c => .r2 c | .error e => .done (.error e)
  | .r2 c, _ => if truthV c = false then .r3 else .done (.ok (.at 0 []))
  | .r3, _ => .r4
  | .r4, k => .r5 k
  | .r5 _, _ => .done (.ok (.at 0 []))
def rmach : Mach RCall RPc := ⟨rinit, rview, rnext⟩
theorem rdone (t : Nat) (o : Ans) (h : List V) : h.foldl (rnext t) (.done o) = .done o := by
  induction h with | nil => rfl | cons a h ih => simpa [rnext] using ih
theorem rlink : rmach.Is (rsys fun W => rlockRelease W) := by
  intro t c h; revert h
  cases c with
  | acquire w =>
    simp only [replay_iff, rsys, rbody, rlockAcquire, Mach.at, rmach, rinit]
    same_m [rnext.eq_1, rnext.eq_2, rnext.eq_3, rnext.eq_4, rnext.eq_5, rnext.eq_6, rnext.eq_7, rnext.eq_8, rnext.eq_9, rnext.eq_10, rnext.eq_11, rnext.eq_12, rnext.eq_13, rnext.eq_14, rdone, rview.eq_1, rview.eq_2, rview.eq_3, rview.eq_4, rview.eq_5, rview.eq_6, rview.eq_7, rview.eq_8, rview.eq_9, rview.eq_10, rview.eq_11, rview.eq_12, rview.eq_13, rview.eq_14, decide_eq_true_eq, cannotRelease, tx]
  | release =>
    simp only [replay_iff, rsys, rbody, rlockRelease, Mach.at, rmach, rinit]
    same_m [rnext.eq_1, rnext.eq_2, rnext.eq_3, rnext.eq_4, rnext.eq_5, rnext.eq_6, rnext.eq_7, rnext.eq_8, rnext.eq_9, rnext.eq_10, rnext.eq_11, rnext.eq_12, rnext.eq_13, rnext.eq_14, rdone, rview.eq_1, rview.eq_2, rview.eq_3, rview.eq_4, rview.eq_5, rview.eq_6, rview.eq_7, rview.eq_8, rview.eq_9, rview.eq_10, rview.eq_11, rview.eq_12, rview.eq_13, rview.eq_14, decide_eq_true_eq, cannotRelease, tx]

/-! ### The invariant. `H` is the thread that has the lock in `_block`. -/

/-- Thread `t` has the lock, `d` times. -/
def Mine (s : RS) (H : Option Nat) (t : Nat) (d : Int) : Prop := H = some t ∧ s.owner = .int t ∧ s.count = .int d ∧ 0 < d
/-- No call of `t` is under way. -/
def Idle (s : RS) (H : Option Nat) (t : Nat) (d : Int) : Prop := Mine s H t d ∨ (H ≠ some t ∧ d = 0)
def Loc (s : RS) (H : Option Nat) (t : Nat) (d : Int) : Option (RCall × RPc) → Prop
  | none => Idle s H t d
  | some (.acquire _, p) => match p with
    | .a0 me _ _ => me = t ∧ Idle s H t d
    | .a1 => Mine s H t d
    | .a2 c => Mine s H t d ∧ c = .int (d + 1)
    | .b1 me _ _ | .b2 me _ _ _ => me = t ∧ H ≠ some t ∧ d = 0
    | .b3 me r => me = t ∧ H = some t ∧ d = 0 ∧ truthV r = true
    | .b4 r => H = some t ∧ d = 0 ∧ s.owner = .int t ∧ truthV r = true
    | .done (.ok v) => if truthV v = true then Mine s H t (d + 1) ∧ 0 ≤ d else Idle s H t d
    | _ => False
  | some (.release, p) => match p with
    | .r0 me => me = t ∧ Idle s H t d
    | .r1 => Mine s H t d
    | .r2 c => Mine s H t d ∧ c = .int (d - 1)
    | .r3 => H = some t ∧ d = 1 ∧ s.count = .int 0
    | .r4 | .r5 _ => H = some t ∧ d = 1 ∧ s.count = .int 0 ∧ s.owner = .at 0 []
    | .done o => if d = 0 then o = .error cannotRelease ∧ H ≠ some t else o = .ok (.at 0 []) ∧ 0 < d ∧ Idle s H t (d - 1)
    | _ => False
def Glob (s : RS) (H : Option Nat) : Prop := (s.held = true ↔ H ≠ none) ∧ (∀ t : Nat, s.owner = .int t → H = some t) ∧ (H = none → s = {})
def RInv (s : RS) (f : Nat → Option (RCall × RPc)) (l : List (Nat × RCall × Ans)) : Prop := ∃ H, Glob s H ∧ (∀ t, Loc s H t (depth t l) (f t)) ∧ RelOk l
/-- What another thread does while it has the lock, or when it takes or frees it, is nothing to this one. -/
theorem loc_other {s s' : RS} {H H' : Option Nat} {t : Nat} {d : Int} {p : Option (RCall × RPc)} (h : Loc s H t d p) (n : H ≠ some t) (n' : H' ≠ some t) : Loc s' H' t d p := by
  rcases p with _ | ⟨_ | _, p⟩
  · simp_all [Loc, Idle, Mine]
  · cases p <;> simp_all [Loc, Idle, Mine]
  · cases p <;> simp_all [Loc, Idle, Mine]
theorem rinv {g : G RS RCall} (hr : Reach (rsys fun W => rlockRelease W) {} g) : ∃ f, RInv g.s f g.log ∧ ∀ t, (f t).map (·.1) = (g.run t).map (·.1) := by
  refine reach_inv rlink RInv ?_ ?_ ?_ ?_ hr
  · exact ⟨none, by simp [Glob], fun t => by simp [Loc, Idle, depth], trivial⟩
  · rintro s f l t c ⟨H, gl, lo, ok⟩ ft
    refine ⟨H, gl, fun u => ?_, ok⟩
    by_cases hu : u = t
    · subst hu; have := lo u; rw [ft] at this
      cases c <;> simpa [rmach, rinit, Loc] using this
    · rw [upd_other _ hu]; exact lo u
  · rintro s f l t c p q o s' ⟨H, gl, lo, ok⟩ ft hq hx
    have me := lo t; rw [ft] at me
    -- the new state and the new place of this thread, and the others
    suffices ∃ v H', o = some (.ok v) ∧ Glob s' H' ∧ Loc s' H' t (depth t l) (some (c, rnext t p v)) ∧ ((s' = s ∧ H' = H) ∨ ∀ u, u ≠ t → H ≠ some u ∧ H' ≠ some u) by
      obtain ⟨v, H', rfl, g', m', ot⟩ := this
      refine ⟨H', g', fun u => ?_, ok⟩
      by_cases hu : u = t
      · subst hu; rw [upd_same]; exact m'
      · rw [upd_other _ hu]
        rcases ot with ⟨rfl, rfl⟩ | ot
        · exact lo u
        · exact loc_other (lo u) (ot u hu).1 (ot u hu).2
    obtain ⟨g1, g2, g3⟩ := gl
    simp only [rmach] at hq
    cases c <;> cases p <;> simp only [Loc] at me <;> simp only [rview, Sum.inl.injEq, reduceCtorEq] at hq <;> subst hq <;> simp [rsys, rexec] at hx
    · -- a0
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, me⟩ := me
      refine ⟨_, H, rfl, ⟨g1, g2, g3⟩, ?_, .inl ⟨rfl, rfl⟩⟩
      simp only [rnext.eq_2]; split
      · rename_i ow; rcases me with me | ⟨me, _⟩
        · exact me
        · exact absurd (g2 _ ow) me
      · rename_i ow; rcases me with me | me
        · exact absurd me.2.1 ow
        · exact ⟨rfl, me⟩
    · -- a1
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨_, H, rfl, ⟨g1, g2, g3⟩, ?_, .inl ⟨rfl, rfl⟩⟩
      simp only [rnext, me.2.2.1, add_int]; exact ⟨me, rfl⟩
    · -- a2
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨⟨rfl, o, c, d⟩, rfl⟩ := me
      refine ⟨_, _, rfl, ⟨g1, g2, by simp⟩, ?_, .inr fun u hu => ?_⟩
      · simp [rnext, Loc, Mine, o, truthV]; omega
      · simp; exact fun h => hu h.symm
    · -- b1
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨_, H, rfl, ⟨g1, g2, g3⟩, me, .inl ⟨rfl, rfl⟩⟩
    · -- b2
      split at hx
      · rename_i hd
        have hn : H = none := by cases H <;> simp_all
        simp at hx; obtain ⟨rfl, rfl⟩ := hx; subst hn
        obtain ⟨rfl, _, d⟩ := me
        refine ⟨_, some t, rfl, ⟨by simp, ?_, by simp⟩, ?_, .inr fun u hu => ?_⟩
        · intro u hu; exact absurd (g2 u hu) (by simp)
        · simp [rnext, Loc, d]
        · simp; exact fun h => hu h.symm
      · split at hx
        · simp at hx; obtain ⟨rfl, rfl⟩ := hx
          exact ⟨_, H, rfl, ⟨g1, g2, g3⟩, by simp [rnext, Loc, Idle, me], .inl ⟨rfl, rfl⟩⟩
        · simp at hx
    · -- b3
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, rfl, d, r⟩ := me
      refine ⟨_, _, rfl, ⟨g1, ?_, by simp⟩, ?_, .inr fun u hu => ?_⟩
      · intro u hu; simp at hu; simp; omega
      · exact ⟨rfl, d, rfl, r⟩
      · simp; exact fun h => hu h.symm
    · -- b4
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, d, ow, r⟩ := me
      refine ⟨_, _, rfl, ⟨g1, g2, by simp⟩, ?_, .inr fun u hu => ?_⟩
      · simp [rnext, Loc, Mine, r, d, ow]
      · simp; exact fun h => hu h.symm
    · -- r0
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, me⟩ := me
      refine ⟨_, H, rfl, ⟨g1, g2, g3⟩, ?_, .inl ⟨rfl, rfl⟩⟩
      simp only [rnext.eq_9]; split
      · rename_i ow; rcases me with me | me
        · exact absurd me.2.1 ow
        · simp [Loc, me]
      · rename_i ow; rcases me with me | ⟨me, _⟩
        · exact me
        · exact absurd (g2 _ (by simpa using ow)) me
    · -- r1
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨_, H, rfl, ⟨g1, g2, g3⟩, ?_, .inl ⟨rfl, rfl⟩⟩
      simp only [rnext, me.2.2.1, sub_int]; exact ⟨me, rfl⟩
    · -- r2
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨⟨rfl, ow, c, d⟩, rfl⟩ := me
      refine ⟨_, _, rfl, ⟨g1, g2, by simp⟩, ?_, .inr fun u hu => ?_⟩
      · simp only [rnext.eq_11]; split
        · rename_i z; simp at z; simp [Loc]; omega
        · rename_i z; simp at z
          have : depth t l ≠ 0 := by omega
          simp only [Loc, this, if_false]
          exact ⟨trivial, d, .inl ⟨rfl, ow, rfl, by omega⟩⟩
      · simp; exact fun h => hu h.symm
    · -- r3
      obtain ⟨rfl, rfl⟩ := hx; obtain ⟨rfl, d, c⟩ := me
      refine ⟨_, _, rfl, ⟨g1, by simp, by simp⟩, ?_, .inr fun u hu => ?_⟩
      · exact ⟨rfl, d, c, rfl⟩
      · simp; exact fun h => hu h.symm
    · -- r4
      obtain ⟨rfl, rfl⟩ := hx
      exact ⟨_, H, rfl, ⟨g1, g2, g3⟩, me, .inl ⟨rfl, rfl⟩⟩
    · -- r5
      obtain ⟨rfl, d, c, ow⟩ := me
      have hh : s.held = true := by simpa using g1
      simp [hh] at hx; obtain ⟨rfl, rfl⟩ := hx
      refine ⟨_, none, rfl, ⟨by simp, by simp [ow], fun _ => by simp [ow, c]⟩, ?_, .inr fun u hu => ?_⟩
      · simp [rnext, Loc, d, Idle]
      · simp; exact fun h => hu h.symm
  · rintro s f l t c p o ⟨H, gl, lo, ok⟩ ft hq
    have me := lo t; rw [ft] at me
    have ot : ∀ u, u ≠ t → depth u ((t, c, o) :: l) = depth u l := by intro u hu; simp [depth, Ne.symm hu]
    suffices Idle s H t (depth t ((t, c, o) :: l)) ∧ (c = .release → o = if depth t l = 0 then .error cannotRelease else .ok (.at 0 [])) by
      refine ⟨H, gl, fun u => ?_, this.2, ok⟩
      by_cases hu : u = t
      · subst hu; rw [upd_same]; exact this.1
      · rw [upd_other _ hu, ot u hu]; exact lo u
    simp only [rmach] at hq
    cases c <;> cases p <;> simp only [rview, Sum.inr.injEq, reduceCtorEq] at hq <;> subst hq <;> simp only [Loc] at me
    · rename_i o; rcases o with e | v
      · exact me.elim
      · simp only at me; refine ⟨?_, by simp⟩
        split at me
        · rename_i r; simp only [depth, r, if_true]; exact .inl me.1
        · rename_i r; simp only [depth, r]; simpa using me
    · split at me
      · rename_i d; obtain ⟨rfl, n⟩ := me; exact ⟨.inr ⟨n, by simp [depth, d]⟩, by simp [d]⟩
      · rename_i d; obtain ⟨rfl, _, i⟩ := me; exact ⟨by simpa [depth, Int.sub_eq_add_neg] using i, by simp [d]⟩
theorem rlockLaw_proven : RlockLaw := by
  intro g hr
  obtain ⟨f, ⟨H, ⟨g1, g2, g3⟩, lo, ok⟩, fg⟩ := rinv hr
  -- a thread that has it is `H`
  have key : ∀ t, 0 ≤ depth t g.log ∧ (Has t g → H = some t) := by
    intro t; have := lo t; have fr := fg t; unfold Has
    generalize f t = x at this fr; generalize g.run t = y at fr ⊢
    rcases x with _ | ⟨c, p⟩ <;> rcases y with _ | ⟨c', h⟩ <;> simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq] at fr
    · simp only [Loc, Idle, Mine] at this; grind
    · subst fr; cases c
      · cases p <;> simp only [Loc, Idle, Mine] at this <;> grind
      · cases p <;> simp only [Loc, Idle, Mine] at this <;> grind
  refine ⟨fun t => (key t).1, fun t u a b => ?_, fun t a => ?_, ok, fun idle z => ?_⟩
  · have := ((key t).2 a).symm.trans ((key u).2 b); simpa using this
  · exact g1.2 (by simp [(key t).2 a])
  · refine g3 ?_
    cases h : H with
    | none => rfl
    | some t =>
      have ft : f t = none := by have := fg t; rw [idle t] at this; simpa using this
      have := lo t; rw [ft] at this
      simp [Loc, Idle, Mine, z t, h] at this

/-! ### Wrong bodies of `release` -/

theorem rlock_w1_refuted : ¬ RlockLawOf fun W => rlockRelease_w1 W := fun law => by
  obtain ⟨g, h, v⟩ := law_at law ([(0, .start (.acquire .forever))] ++ goes 0 6 ++ [(0, .start (.acquire .forever))] ++ goes 0 4 ++ [(0, .start .release)] ++ goes 0 7 ++ [(1, .start (.acquire .forever))] ++ goes 1 6)
    (fun g => ((g.run 0).isSome, (g.run 1).isSome, depth 0 g.log, depth 1 g.log)) (a := (false, false, 1, 1)) (by decide +kernel)
  simp only [Prod.mk.injEq, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at v
  exact absurd (h.2.1 0 1 (by simp [Has, v]) (by simp [Has, v])) (by decide)
/-- `if not self._count` in the place of `if self._owner != get_ident()`: thread 1 frees the lock of thread 0. -/
theorem rlock_w3_refuted : ¬ RlockLawOf fun W => rlockRelease_w3 W := fun law => by
  obtain ⟨g, h, v⟩ := law_at law ([(0, .start (.acquire .forever))] ++ goes 0 6 ++ [(1, .start .release)] ++ goes 1 7) (fun g => depth 1 g.log) (a := -1) (by decide +kernel)
  have := h.1 1; omega
end PyLean.CoreLibs.ThreadMod
