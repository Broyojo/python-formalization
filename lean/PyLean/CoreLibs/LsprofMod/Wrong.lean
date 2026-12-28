import PyLean.CoreLibs.LsprofMod.Calls

/-! Wrong functions that the laws refuse. -/

set_option linter.unusedVariables false
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 200000

namespace PyLean.CoreLibs.LsprofMod
open PyLean.Binary64 PyLean.CoreLibs.PstatsMod
open PyLean.CoreLibs.TraceMod (Steps steps_fun)

/-! ### A world that writes down what happens -/

/-- The log, and the times to come: a number is what the clock and the timer say. -/
structure Lg where
  log : List (Int × Txt) := []
  times : List Int := []
  deriving DecidableEq, Repr
def Lg.say (n : Int) (t : Txt) (w : Lg) : Lg := { w with log := w.log ++ [(n, t)] }
def Lg.next (w : Lg) : Int × Lg := match w.times with | n :: l => (n, { w with times := l }) | [] => (0, w)
/-- Timer 1 counts; 2 raises; 3 switches subcalls off; 4 gives a float; 5 gives the number of running timers, which the hook writes down too. sys.monitoring does what it is told; with `bad` it raises at the call of that number. -/
def WL (bad : Option Nat := none) : World Lg where
  clock w := (w.next.1, w.next.2.say 0 (tx "clock"))
  timer id p w := let fl := p.flags; let r := w.next; let v := r.2.say id (tx "timer")
    if id = 2 then (.raised (.ext 5), fl, v) else if id = 3 then (.int r.1, { fl with subcalls := false }, v) else if id = 4 then (.float (F64.ofInt r.1), fl, v) else if id = 5 then (.int p.active, fl, v) else (.int r.1, fl, v)
  unraisable id _ p w := (p.flags, w.say (id + 10 * p.active) (tx "unraisable"))
  monitoring w := if bad = some w.log.length then (some (.ext 9), w) else (none, w.say 0 (tx "monitoring"))
  mon m w := if bad = some w.log.length then (some (.ext 9), w) else (none, match m with | .use t n => w.say t n | .attr n => w.say 1 n | .register t e c => w.say (t + 100 * e) (c.getD []) | .set t e => w.say (t + 100 * e) (tx "set") | .free t => w.say t (tx "free"))
  missing w := (.ok 77, w.say 0 (tx "MISSING"))
/-- Two functions, 1 calls 2 -/
def pr (l1 l2 : Int) : Prof := { entries := [(1, { user := .code 1, level := l1, calls := [(2, { level := l2 })] }), (2, { user := .code 2, level := l2 })], stack := [⟨30, 5, 2⟩, ⟨10, 0, 1⟩], flags := { subcalls := true }, timer := some 1, unit := F64.ofInt 1 }
def rate : F64 := F64.ofInt 1

/-! ### The timer -/

theorem timer_no {f : TimerFn} (h : TimerLaw @f) (p : Prof) (w : Lg) : f (WL) p w = callTimer (WL) p w := by
  obtain ⟨o, c⟩ : ∃ o, p.timer = o := ⟨_, rfl⟩
  rcases o with _ | id
  · rw [(h Lg (WL) p w).1 c _ _ rfl, (timer_law Lg (WL) p w).1 c _ _ rfl]
  · obtain ⟨r, hr⟩ := readsAll p.unit ((WL).timer id { p with active := p.active + 1 } w).1
    have a := (h Lg (WL) p w).2 id c _ _ _ rfl r hr
    have b := (timer_law Lg (WL) p w).2 id c _ _ _ rfl r hr
    rcases r with e | n
    · rw [a.2 e rfl _ _ rfl, b.2 e rfl _ _ rfl]
    · rw [a.1 n rfl, b.1 n rfl]
/-- An exception without a report -/
def wTi1 : TimerFn := fun W p w => callTimer { W with unraisable := fun _ _ p w => (p.flags, w) } p w
/-- The clock in place of the timer -/
def wTi2 : TimerFn := fun W p w => callTimer W { p with timer := none } w
/-- Seconds in spite of a unit -/
def wTi3 : TimerFn := fun W p w => let r := callTimer W { p with unit := F64.zero false } w; (r.1, { r.2.1 with unit := p.unit }, r.2.2)
/-- The timer counts as active for good. -/
def wTi4 : TimerFn := fun W p w => let r := callTimer W p w; (r.1, { r.2.1 with active := p.active + 1 }, r.2.2)
/-- An exception gives the clock's time. -/
def wTi5 : TimerFn := fun W p w => callTimer { W with timer := fun id p w => match W.timer id p w with | (.raised _, fl, w) => (.int (W.clock w).1, fl, (W.clock w).2) | r => r } p w
/-- The guard `activeTimers` left out: timer and hook find the number as it was. -/
def wTi6 : TimerFn := fun W p w => callTimer { W with timer := fun id p => W.timer id { p with active := p.active - 1 }, unraisable := fun id e p => W.unraisable id e { p with active := p.active - 1 } } p w
/-- The guard taken away before the hook runs -/
def wTi7 : TimerFn := fun W p w => callTimer { W with unraisable := fun id e p => W.unraisable id e { p with active := p.active - 1 } } p w
def tw : Lg := { times := [7, 9] }
theorem wTi1_no : ¬TimerLaw @wTi1 := fun h => absurd (timer_no h { pr 1 1 with timer := some 2 } tw) (by decide +kernel)
theorem wTi2_no : ¬TimerLaw @wTi2 := fun h => absurd (timer_no h (pr 1 1) tw) (by decide +kernel)
theorem wTi3_no : ¬TimerLaw @wTi3 := fun h => absurd (timer_no h (pr 1 1) tw) (by decide +kernel)
theorem wTi4_no : ¬TimerLaw @wTi4 := fun h => absurd (timer_no h (pr 1 1) tw) (by decide +kernel)
theorem wTi5_no : ¬TimerLaw @wTi5 := fun h => absurd (timer_no h { pr 1 1 with timer := some 2 } tw) (by decide +kernel)
theorem wTi6_no : ¬TimerLaw @wTi6 := fun h => absurd (timer_no h { pr 1 1 with timer := some 5 } tw) (by decide +kernel)
theorem wTi7_no : ¬TimerLaw @wTi7 := fun h => absurd (timer_no h { pr 1 1 with timer := some 2 } tw) (by decide +kernel)

/-! ### Entering -/

/-- What can be seen: the stack, the flags, the outside, and of the entries 1, 2, 3 all fields and the sub-entries 1, 2, 3 -/
def seenE (e : Entry) : User × List Int × List (Option Sub) := (e.user, [e.tt, e.it, e.count, e.recs, e.level], [1, 2, 3].map e.calls.get)
def view (r : Prof × Lg) : (List Ctx × Flags × Nat × Option Nat) × Lg × List (Option (User × List Int × List (Option Sub))) := ((r.1.stack, r.1.flags, r.1.active, r.1.timer), r.2, [1, 2, 3].map fun j => (r.1.entries.get j).map seenE)
theorem entered_view {p q q' : Prof} {k u} (a : Entered p q k u) (b : Entered p q' k u) (w : Lg) : view (q, w) = view (q', w) ∧ q.flags = q'.flags ∧ q.active = q'.active ∧ q.timer = q'.timer ∧ q.unit = q'.unit := by
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩ := a
  obtain ⟨⟨b1, b2, b3, b4, b5, b6⟩, b7, b8⟩ := b
  have key (j : Nat) : (q.entries.get j).map seenE = (q'.entries.get j).map seenE := by
    obtain ⟨c1, c2⟩ := a8 j
    obtain ⟨d1, d2⟩ := b8 j
    generalize (if j = k then some ((p.entries.get k).getD ⟨u, 0, 0, 0, 0, 0, []⟩) else p.entries.get j) = old at c1 c2 d1 d2
    rcases old with _ | e
    · rw [c1 rfl, d1 rfl]
    · obtain ⟨x, x1, x2⟩ := c2 e rfl
      obtain ⟨y, y1, y2⟩ := d2 e rfl
      rw [x1, y1]
      have : ∀ i, x.get i = y.get i := by
        intro i; split at x2
        · rename_i m; rw [if_pos m] at y2; rw [x2 i, y2 i]
        · rename_i m; rw [if_neg m] at y2; rw [x2, y2]
      simp only [Option.map_some, seenE, funext this]
  refine ⟨?_, a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm⟩
  unfold view; simp only [a7, b7, a1, b1, a2, b2, a3, b3, funext key]
/-- For the timer 1 the time does not depend on the entries. -/
theorem timer1 (p : Prof) (h : p.timer = some 1) (hu : p.unit = rate) (n : Int) (hn : InRange n) (l : List (Int × Txt)) (m : List Int) : callTimer (WL) p ⟨l, n :: m⟩ = (n, p, ⟨l ++ [(1, tx "timer")], m⟩) := by
  have := ((timer_law Lg (WL) p ⟨l, n :: m⟩).2 1 h (.int n) p.flags _ rfl (.ok n) (by unfold Reads; dsimp only; rw [hu, if_pos (by decide +kernel)]; exact .ok _ _ (.int n) hn)).1 n rfl
  exact this
theorem enter_no {f : EnterFn} (h : EnterLaw @f) (p : Prof) (k u) (ha : p.active = 0) (ht : p.timer = some 1) (hu : p.unit = rate) : view (f (WL) p k u ⟨[], [50]⟩) = view (enter (WL) p k u ⟨[], [50]⟩) := by
  obtain ⟨q, a, b⟩ := (h Lg (WL) p k u ⟨[], [50]⟩).2 ha
  obtain ⟨q', a', b'⟩ := (enter_law Lg (WL) p k u ⟨[], [50]⟩).2 ha
  have hr : InRange 50 := by unfold InRange; omega
  have s := a.1; have s' := a'.1
  rw [b _ _ _ (timer1 q (s.2.2.1.trans ht) (s.2.2.2.1.trans hu) 50 hr [] []), b' _ _ _ (timer1 q' (s'.2.2.1.trans ht) (s'.2.2.2.1.trans hu) 50 hr [] [])]
  have v := (entered_view a a' ⟨[(1, tx "timer")], []⟩).1
  unfold view at v ⊢
  have v1 := congrArg Prod.fst v
  have v2 := congrArg (fun x => x.2.2) v
  simp only [Prod.mk.injEq] at v1 ⊢
  exact ⟨⟨trivial, v1.2.1, v1.2.2.1, v1.2.2.2⟩, trivial, v2⟩
/-- No sub-entry -/
def wEn1 : EnterFn := fun W p k u w => let r := enter W { p with flags := { p.flags with subcalls := false } } k u w; ({ r.1 with flags := p.flags }, r.2)
/-- The level only of a new function -/
def wEn2 : EnterFn := fun W p k u w => match p.entries.get k with | some e => (match enter W p k u w with | (q, w) => (q.entry k fun x => { x with level := e.level }, w)) | none => enter W p k u w
/-- The last description wins. -/
def wEn3 : EnterFn := fun W p k u w => let r := enter W p k u w; (r.1.entry k fun e => { e with user := u }, r.2)
/-- Recorded while the timer runs -/
def wEn4 : EnterFn := fun W p k u w => let r := enter W { p with active := 0 } k u w; ({ r.1 with active := p.active }, r.2)
/-- The time of before the entry: the timer read, but not kept -/
def wEn5 : EnterFn := fun W p k u w => let r := enter W p k u w; ({ r.1 with stack := match r.1.stack with | c :: l => { c with t0 := 0 } :: l | [] => [] }, r.2)
theorem wEn1_no : ¬EnterLaw @wEn1 := fun h => absurd (enter_no h (pr 1 1) 3 (.code 3) rfl rfl rfl) (by decide +kernel)
theorem wEn2_no : ¬EnterLaw @wEn2 := fun h => absurd (enter_no h (pr 1 1) 2 (.code 2) rfl rfl rfl) (by decide +kernel)
theorem wEn3_no : ¬EnterLaw @wEn3 := fun h => absurd (enter_no h (pr 1 1) 2 (.text []) rfl rfl rfl) (by decide +kernel)
theorem wEn4_no : ¬EnterLaw @wEn4 := fun h => absurd (congrArg view ((h Lg (WL) { pr 1 1 with active := 1 } 3 (.code 3) tw).1 (by decide))) (by decide +kernel)
theorem wEn5_no : ¬EnterLaw @wEn5 := fun h => absurd (enter_no h (pr 1 1) 3 (.code 3) rfl rfl rfl) (by decide +kernel)

/-! ### Leaving -/

theorem wraps_one {n m m' : Int} (h : Wraps n m) (h' : Wraps n m') : m = m' := by obtain ⟨a, c, b⟩ := h; obtain ⟨a', c', b'⟩ := h'; unfold InRange at a a'; omega
/-- The stack and the numbers of the entry `j` and of its sub-entry `i` after a call of 2 that started at 30 and ends at 50 -/
def nums (q : Prof) (j i : Nat) := (q.stack, (q.entries.get j).map fun e => ([e.tt, e.it, e.count, e.recs, e.level], (e.calls.get i).map fun s => [s.tt, s.it, s.count, s.recs, s.level]))
theorem stopped_one {p q q' : Prof} {c b : Ctx} {k t} (h : Stopped p q c [b] k t) (h' : Stopped p q' c [b] k t) (j : Nat) : nums q j k = nums q' j k := by
  obtain ⟨tt, it, a1, a2, -, -, a3, a4⟩ := h
  obtain ⟨tt', it', b1, b2, -, -, b3, b4⟩ := h'
  cases wraps_one a1 b1; cases wraps_one a2 b2
  obtain ⟨s, s1, s2⟩ := a3 b [] rfl
  obtain ⟨s', s1', s2'⟩ := b3 b [] rfl
  cases wraps_one s1 s1'
  obtain ⟨c1, c2⟩ := a4 j
  obtain ⟨d1, d2⟩ := b4 j
  unfold nums; rw [s2, s2']
  rcases he : p.entries.get j with _ | e
  · rw [c1 he, d1 he]
  obtain ⟨e1, e2, x1, x2, x3, x4, x5⟩ := c2 e he
  obtain ⟨f1, f2, y1, y2, y3, y4, y5⟩ := d2 e he
  have ends {u v v' : Entry} (x : Ended tt it u v) (y : Ended tt it u v') : v = v' := by
    obtain ⟨x1, x2, x3, x4, x5, x6, x7⟩ := x
    obtain ⟨y1, y2, y3, y4, y5, y6, y7⟩ := y
    have i1 := wraps_one x5 y5
    have i2 : v.tt = v'.tt ∧ v.recs = v'.recs := by
      by_cases l : u.level = 1
      · exact ⟨wraps_one (x6 l).1 (y6 l).1, (x6 l).2.trans (y6 l).2.symm⟩
      · exact ⟨(x7 l).1.trans (y7 l).1.symm, (x7 l).2.trans (y7 l).2.symm⟩
    cases v; cases v'; simp_all
  have endsS {u v v' : Sub} (x : EndedSub tt it u v) (y : EndedSub tt it u v') : v = v' := by
    obtain ⟨x3, x4, x5, x6, x7⟩ := x
    obtain ⟨y3, y4, y5, y6, y7⟩ := y
    have i1 := wraps_one x5 y5
    have i2 : v.tt = v'.tt ∧ v.recs = v'.recs := by
      by_cases l : u.level = 1
      · exact ⟨wraps_one (x6 l).1 (y6 l).1, (x6 l).2.trans (y6 l).2.symm⟩
      · exact ⟨(x7 l).1.trans (y7 l).1.symm, (x7 l).2.trans (y7 l).2.symm⟩
    cases v; cases v'; simp_all
  have first : e1 = f1 := by
    by_cases l : j = k
    · exact ends (x2 l) (y2 l)
    · rw [x3 l, y3 l]
  subst first
  rw [x1, y1]
  by_cases m : p.flags.subcalls = true ∧ [b].head?.map Ctx.entry = some j
  · rcases hs : e.calls.get k with _ | s
    · rw [x4 (.inr hs), y4 (.inr hs)]
    · obtain ⟨d, s1, z1, z2, z3⟩ := x5 m s hs
      obtain ⟨d', s1', w1, w2, w3⟩ := y5 m s hs
      rw [z1, w1, endsS z2 w2] at *
      simp only [Option.map_some, z3 k, w3 k, if_true]
  · rw [x4 (.inl m), y4 (.inl m)]
theorem leave_no {f : LeaveFn} (h : LeaveLaw @f) (l1 l2 : Int) (j : Nat) : nums (f (WL) (pr l1 l2) 2 ⟨[], [50]⟩).1 j 2 = nums (leave (WL) (pr l1 l2) 2 ⟨[], [50]⟩).1 j 2 := by
  have hr : InRange 50 := by unfold InRange; omega
  have t := timer1 (pr l1 l2) rfl rfl 50 hr [] []
  have en : (pr l1 l2).entries.get 2 ≠ none := by simp [pr, Dict.get]
  obtain ⟨q, a, b⟩ := (((h Lg (WL) (pr l1 l2) 2 ⟨[], [50]⟩).2 rfl) ⟨30, 5, 2⟩ [⟨10, 0, 1⟩] rfl).2 en _ _ _ t
  obtain ⟨q', a', b'⟩ := (((leave_law Lg (WL) (pr l1 l2) 2 ⟨[], [50]⟩).2 rfl) ⟨30, 5, 2⟩ [⟨10, 0, 1⟩] rfl).2 en _ _ _ t
  rw [b, b']; exact stopped_one a a' j
/-- The time of an inner call counts too. -/
def wLe1 : LeaveFn := fun W p k w => leave W (p.entry k fun e => { e with level := 1 }) k w
/-- Without the time of the calls taken off -/
def wLe2 : LeaveFn := fun W p k w => leave W { p with stack := match p.stack with | c :: l => { c with subt := 0 } :: l | [] => [] } k w
/-- The caller does not learn the time. -/
def wLe3 : LeaveFn := fun W p k w => let r := leave W p k w; ({ r.1 with stack := p.stack.tail }, r.2)
/-- The sub-entry is left out. -/
def wLe4 : LeaveFn := fun W p k w => let r := leave W { p with flags := { p.flags with subcalls := false } } k w; ({ r.1 with flags := p.flags }, r.2)
/-- A context is taken away while the timer runs. -/
def wLe5 : LeaveFn := fun W p k w => if p.active ≠ 0 then ({ p with stack := p.stack.tail }, w) else leave W p k w
/-- A function that is not known leaves the stack as it is. -/
def wLe6 : LeaveFn := fun W p k w => match p.entries.get k with | none => (p, w) | some _ => leave W p k w
theorem wLe1_no : ¬LeaveLaw @wLe1 := fun h => absurd (leave_no h 1 2 2) (by decide +kernel)
theorem wLe2_no : ¬LeaveLaw @wLe2 := fun h => absurd (leave_no h 1 1 2) (by decide +kernel)
theorem wLe3_no : ¬LeaveLaw @wLe3 := fun h => absurd (leave_no h 1 1 2) (by decide +kernel)
theorem wLe4_no : ¬LeaveLaw @wLe4 := fun h => absurd (leave_no h 1 1 1) (by decide +kernel)
theorem wLe5_no : ¬LeaveLaw @wLe5 := fun h => absurd (congrArg view ((h Lg (WL) { pr 1 1 with active := 1 } 2 tw).1 (.inl (by decide)))) (by decide +kernel)
theorem wLe6_no : ¬LeaveLaw @wLe6 := fun h => absurd (congrArg view ((((h Lg (WL) (pr 1 1) 3 tw).2 rfl) _ _ rfl).1 (by decide))) (by decide +kernel)
/-- `Stop` for the entry of the context in place of the function that ends -/
def wSp1 : StopFn := fun W p c rest k w => stop W p c rest c.entry w
/-- The stack left as it is -/
def wSp2 : StopFn := fun W p c rest k w => let r := stop W p c rest k w; ({ r.1 with stack := c :: rest }, r.2)
/-- The timer not read -/
def wSp3 : StopFn := fun W p c rest k w => ((stop W p c rest k w).1, w)
theorem stop_no {f : StopFn} (h : StopLaw @f) (k j : Nat) : nums (f (WL) (pr 1 1) ⟨30, 5, 2⟩ [⟨10, 0, 1⟩] k ⟨[], [50]⟩).1 j k = nums (stop (WL) (pr 1 1) ⟨30, 5, 2⟩ [⟨10, 0, 1⟩] k ⟨[], [50]⟩).1 j k ∧ (f (WL) (pr 1 1) ⟨30, 5, 2⟩ [⟨10, 0, 1⟩] k ⟨[], [50]⟩).2 = ⟨[(1, tx "timer")], []⟩ := by
  have t := timer1 (pr 1 1) rfl rfl 50 (by unfold InRange; omega) [] []
  obtain ⟨q, a, b⟩ := h Lg (WL) (pr 1 1) ⟨30, 5, 2⟩ [⟨10, 0, 1⟩] k ⟨[], [50]⟩ _ _ _ t
  obtain ⟨q', a', b'⟩ := stop_law Lg (WL) (pr 1 1) ⟨30, 5, 2⟩ [⟨10, 0, 1⟩] k ⟨[], [50]⟩ _ _ _ t
  rw [b, b']; exact ⟨stopped_one a a' j, rfl⟩
theorem wSp1_no : ¬StopLaw @wSp1 := fun h => absurd (stop_no h 1 1).1 (by decide +kernel)
theorem wSp2_no : ¬StopLaw @wSp2 := fun h => absurd (stop_no h 2 2).1 (by decide +kernel)
theorem wSp3_no : ¬StopLaw @wSp3 := fun h => absurd (stop_no h 2 2).2 (by decide +kernel)
/-- The contexts dropped without their time -/
def wFl1 : FlushFn := fun W n p w => ({ p with stack := [] }, w)
/-- The last context left -/
def wFl2 : FlushFn := fun W n p w => flush W (n - 1) p w
theorem wFl1_no : ¬FlushLaw @wFl1 := fun h => by
  obtain ⟨q, v, a, b, -⟩ := h Lg (WL) (pr 1 1) ⟨[], [50, 60]⟩
  have hv : v = ⟨[], [50, 60]⟩ := (congrArg Prod.snd a).symm
  have t := timer1 (pr 1 1) rfl rfl 50 (by unfold InRange; omega) [] [60]
  -- every context reads the timer, so the log grows
  have grow : ∀ {p w q v}, Flushed (WL) p w q v → w.log.length ≤ v.log.length := by
    intro p w q v h
    induction h with
    | done => exact Nat.le_refl _
    | next p w c rest t r v q p' v' _ ht _ _ ih =>
      have : w.log.length ≤ v.log.length := by
        have e : v = (callTimer (WL) p w).2.2 := by rw [ht]
        rw [e]; unfold callTimer
        have next (w : Lg) : w.next.2.log = w.log := by unfold Lg.next; split <;> rfl
        split
        · rename_i id _
          have tl (fl : Prof) (w : Lg) : ((WL).timer id fl w).2.2.log = w.log ++ [((id : Int), tx "timer")] := by
            simp only [WL]; (repeat' split) <;> simp only [Lg.say, next]
          have sl (e : Exc) (fl : Prof) (w : Lg) : ((WL).unraisable id e fl w).2.log = w.log ++ [((id : Int) + 10 * fl.active, tx "unraisable")] := rfl
          dsimp only
          generalize ({ p with active := p.active + 1 } : Prof) = p1
          have h := tl p1 w
          rcases a : (WL).timer id p1 w with ⟨x, fl, u⟩
          rw [a] at h
          have h : u.log = _ := h
          have h1 : w.log.length ≤ u.log.length := by rw [h, List.length_append]; omega
          have h2 (e fl) : w.log.length ≤ ((WL).unraisable id e fl u).2.log.length := by rw [sl, List.length_append]; omega
          unfold callExternal; rw [a]
          cases x with
          | raised e => exact h2 e { p1 with flags := fl }
          | _ => dsimp only; split <;> first | exact h1 | exact h2 (by assumption) { p1 with flags := fl }
        · show _ ≤ (Lg.say 0 (tx "clock") w.next.2).log.length
          simp only [Lg.say, next, List.length_append]; omega
      omega
  cases b with
  | done _ _ s => cases s
  | next _ _ c rest t' r v1 q1 _ _ hs ht _ hf =>
    rw [t] at ht; cases ht
    have := grow hf
    rw [hv] at this; simp at this
theorem wFl2_no : ¬FlushLaw @wFl2 := fun h => by
  obtain ⟨q, v, a, -, b⟩ := h Lg (WL) (pr 1 1) ⟨[], [50, 60]⟩
  have : (wFl2 (WL) 2 (pr 1 1) ⟨[], [50, 60]⟩).1.stack = [] := by rw [show wFl2 (WL) 2 (pr 1 1) ⟨[], [50, 60]⟩ = (q, v) from a]; exact b
  revert this; decide +kernel
/-- Only the context on top -/
def wFl3 : FlushFn := fun W _ p w => flush W 1 p w
theorem wFl3_no : ¬FlushLaw @wFl3 := fun h => by
  obtain ⟨q, v, a, -, b⟩ := h Lg (WL) (pr 1 1) ⟨[], [50, 60]⟩
  have : (wFl3 (WL) 2 (pr 1 1) ⟨[], [50, 60]⟩).1.stack = [] := by rw [show wFl3 (WL) 2 (pr 1 1) ⟨[], [50, 60]⟩ = (q, v) from a]; exact b
  revert this; decide +kernel
end PyLean.CoreLibs.LsprofMod
