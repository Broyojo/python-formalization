import PyLean.CoreLibs.Tmc.Laws
import PyLean.CoreLibs.Ptm.Proofs

/-! The clocks and sleep() follow their laws. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PyLean.CoreLibs.Tmc
open PyLean.Binary64 (F64)
variable {S : Type}

theorem secs_eq (t : Int) : Ptm.asSecondsDouble_ t = secs t := Ptm.asSecondsDouble_law t
theorem float_eq (W : World S) (t : Int) (s : S) : floatOf W t s = gives W (.float (secs t)) s := by
  unfold floatOf; rw [secs_eq]; rfl
theorem clock_eq (W : World S) (c : Call) (ns : Bool) (s : S) :
    (let (a, s) := W.ask c s; if a.r < 0 then ((0 : Obj), s) else (if ns then W.obj (.int64 a.a) s else floatOf W a.a s)) = Clock W c ns s := by
  unfold Clock shown
  simp only [float_eq]
  by_cases h : (W.ask c s).1.r < 0
  · simp [h, show ¬ 0 ≤ (W.ask c s).1.r by omega]
  · simp only [h, show 0 ≤ (W.ask c s).1.r by omega, if_false, if_true]; cases ns <;> rfl
theorem shown_eq (W : World S) (ns : Bool) (o : Out × S) :
    (if o.1.code < 0 then ((0 : Obj), o.2) else (if ns then W.obj (.int64 (o.1.tp.getD 0)) o.2 else floatOf W (o.1.tp.getD 0) o.2)) = Shown W ns o := by
  unfold Shown shown
  simp only [float_eq]
  by_cases h : o.1.code < 0
  · simp [h, show ¬ 0 ≤ o.1.code by omega]
  · simp only [h, show 0 ≤ o.1.code by omega, if_false, if_true]; cases ns <;> rfl
theorem ticks_eq (W : World S) (i : Option Info) (s : S) : pyClock W i s = Ticks W i s := by
  unfold pyClock Ticks
  cases i <;> simp [does, World.act]
theorem times_eq (W : World S) (i : Option Info) (s : S) : processTimes W i s = Times W i s := by
  unfold processTimes Times
  cases i <;> simp
theorem got_eq (W : World S) (clk : Int) (n : String) (ts : Ans) (i : Option Info) (s : S) : gotTime W clk n ts i s = Got W clk n ts i s := by
  unfold gotTime Got seconds
  cases i with
  | none =>
    by_cases h : (W.ask (.fromTimespec ts.a ts.b) s).1.r < 0
    · simp [h, show ¬ 0 ≤ (W.ask (.fromTimespec ts.a ts.b) s).1.r by omega]
    · simp [h, show 0 ≤ (W.ask (.fromTimespec ts.a ts.b) s).1.r by omega]
  | some i =>
    try dsimp only
    by_cases g : (W.ask (.getres clk) s).1.r = 0
    · simp only [g, ne_eq, not_true_eq_false, if_false, if_true, Bool.false_eq_true]
      by_cases h : (W.ask (.fromTimespec ts.a ts.b) (W.ask (.getres clk) s).2).1.r < 0
      · simp [h, show ¬ 0 ≤ (W.ask (.fromTimespec ts.a ts.b) (W.ask (.getres clk) s).2).1.r by omega]
      · simp [h, show 0 ≤ (W.ask (.fromTimespec ts.a ts.b) (W.ask (.getres clk) s).2).1.r by omega]
    · simp [g, does, World.act]
theorem times_code (W : World S) (i : Option Info) (s : S) : (Times W i s).1.code = 1 ∨ ((Times W i s).1.code = 0 ∧ (Times W i s).1.info = i) := by
  unfold Times; dsimp only; split <;> simp
theorem process_eq (W : World S) (i : Option Info) (s : S) : processClock W i s = Process W i s := by
  have tc := times_code W i
  unfold processClock Process processRest Usage
  simp only [got_eq, times_eq, ticks_eq]
  rw [show CLOCK_PROCESS_CPUTIME_ID = 2 from rfl]
  generalize hg : W.ask (.gettime 2) s = g
  simp only [show W.1 (.gettime 2) s = g from hg]
  split
  · rfl
  · split
    · rfl
    · rcases tc (W.ask .getrusage g.2).2 with h | ⟨h, k⟩
      · rw [h]; simp
      · rw [h, k]; simp
theorem thread_eq (W : World S) (i : Option Info) (s : S) : threadClock W i s = Thread W i s := by
  unfold threadClock Thread
  simp only [got_eq]
  rw [show CLOCK_THREAD_CPUTIME_ID = 3 from rfl]
  by_cases h : (W.ask (.gettime 3) s).1.r = 0 <;> simp [h, does, World.act]
theorem clockId_eq (W : World S) (o : Obj) (s : S) : clockId W o s =
    (let c := W.ask (.asInt o) s
     let e := W.ask .occurred c.2
     let n := W.ask (.typeName o) e.2
     if c.1.r ≠ -1 then ((1, some c.1.r), c.2)
     else if e.1.r = 0 then ((1, some (-1)), e.2)
     else ((0, none), does W [.raise "TypeError" s!"clk_id should be integer, not {n.1.t}"] n.2)) := by
  unfold clockId
  have t : ∀ x : String, ("clk_id should be integer, not " ++ x : String) = s!"clk_id should be integer, not {x}" := by intro x; rfl
  by_cases h : (W.ask (.asInt o) s).1.r = -1
  · by_cases g : (W.ask .occurred (W.ask (.asInt o) s).2).1.r = 0
    · simp [h, g]
    · simp [h, g, does, World.act, t]
  · simp [h]
theorem set_eq (W : World S) (c : Obj → Call) (s : S) :
    (let (p, s) := W.ask (.parse "iO:clock_settime") s
     if p.r = 0 then ((0 : Obj), s)
     else
       let (t, s) := W.ask (c p.b.toNat) s
       if t.r < 0 then (0, s) else setClock W p.a t.a s) = SetSays W "iO:clock_settime" c s := by
  obtain ⟨ask⟩ := W
  unfold setClock SetSays
  try dsimp only
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rename_i h; rw [if_pos (Decidable.not_not.1 h)]; rfl

theorem loop_step (W : World S) (sec nsec : Int) (n : Nat) (s : S) : sleepLoop W sec nsec (n + 1) s =
    let t := W.ask (.nanosleep 1 1 sec nsec) (does W [.detach] s)
    let e := W.ask .checkSignals (does W [.attach] t.2)
    if t.1.r = 0 then some (0, does W [.attach] t.2)
    else if t.1.r ≠ 4 then some (-1, does W [.attach, .fromErrno (some t.1.r)] t.2)
    else if e.1.r ≠ 0 then some (-1, e.2) else sleepLoop W sec nsec n e.2 := rfl
theorem loop_eq (W : World S) (sec nsec : Int) (s : S) (r : Int × S) : (∃ n, sleepLoop W sec nsec n s = some r) ↔ Slept W sec nsec s r := by
  constructor
  · rintro ⟨n, h⟩
    induction n generalizing s with
    | zero => simp [sleepLoop] at h
    | succ n ih =>
      rw [loop_step] at h
      rcases e : W.ask (.nanosleep 1 1 sec nsec) (does W [.detach] s) with ⟨a, t⟩
      rw [e] at h; dsimp only at h
      by_cases h0 : a.r = 0
      · rw [if_pos h0, Option.some.injEq] at h; exact h ▸ .over e h0
      · rw [if_neg h0] at h
        by_cases h4 : a.r = 4
        · rw [if_neg (by simp [h4])] at h
          by_cases g : (W.ask .checkSignals (does W [.attach] t)).1.r = 0
          · rw [if_neg (by simp [g])] at h; exact .again e h4 g (ih _ h)
          · rw [if_pos g, Option.some.injEq] at h; exact h ▸ .raised e h4 g
        · rw [if_pos h4, Option.some.injEq] at h; exact h ▸ .error e h0 h4
  · intro h
    induction h with
    | over e h0 => exact ⟨1, by rw [loop_step, e]; dsimp only; rw [if_pos h0]⟩
    | error e h0 h4 => exact ⟨1, by rw [loop_step, e]; dsimp only; rw [if_neg h0, if_pos h4]⟩
    | raised e h4 g => exact ⟨1, by rw [loop_step, e]; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_pos g]⟩
    | again e h4 g _ ih => obtain ⟨n, h⟩ := ih; exact ⟨n + 1, by rw [loop_step, e]; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact h⟩
theorem pause_eq (W : World S) (t : Int) (s : S) (r : Int × S) : (∃ n, pysleep W n t s = some r) ↔ PauseSays W t s r := by
  unfold pysleep PauseSays
  try dsimp only
  split
  · simp [eq_comm]
  · split
    · simp [eq_comm]
    · exact loop_eq W _ _ _ r
theorem sleep_eq (W : World S) (o : Obj) (s : S) (r : Obj × S) : (∃ n, sleep W n o s = some r) ↔ SleepSays W o s r := by
  unfold sleep SleepSays
  try dsimp only
  split
  · simp [eq_comm]
  · rw [show ROUND_TIMEOUT = 3 from rfl]
    split
    · simp [eq_comm]
    · split
      · simp [eq_comm, World.fail, does, World.act]
      · simp only [← pause_eq]
        constructor
        · rintro ⟨n, h⟩
          cases e : pysleep W n (W.ask (.fromSeconds o 3) (W.ask (.audit "time.sleep" "O" o) s).2).1.a (W.ask (.fromSeconds o 3) (W.ask (.audit "time.sleep" "O" o) s).2).2 with
          | none => rw [e] at h; simp at h
          | some q =>
            rw [e] at h; dsimp only at h
            refine ⟨q, ⟨n, e⟩, ?_⟩
            by_cases z : q.1 = 0
            · simp [z, NONE] at h ⊢; exact h.symm
            · simp [z] at h ⊢; exact h.symm
        · rintro ⟨q, ⟨n, e⟩, h⟩
          refine ⟨n, ?_⟩
          rw [e]; dsimp only
          by_cases z : q.1 = 0
          · simp [z, NONE, h]
          · simp [z, h]

theorem put_bad (W : World S) (d : Obj) (k : String) (v : Call) (s : S) : putItem W d k v (false, s) = (false, s) := by unfold putItem; simp
theorem fill_cons (W : World S) (d : Obj) (k : String) (v : Call) (l : List (String × Call)) (s : S) :
    fillDict W d ((k, v) :: l) s = if (putItem W d k v (true, s)).1 = true then fillDict W d l (putItem W d k v (true, s)).2 else putItem W d k v (true, s) := by
  unfold putItem gives
  conv => lhs; unfold fillDict
  simp only [World.obj, does, World.act, List.foldl, Bool.true_eq_false, if_false]
  by_cases h : (W.ask v s).1.r.toNat = 0
  · simp only [h, if_true, Bool.false_eq_true, if_false]
  · simp only [h, if_false]
    by_cases g : (W.ask (.dictSet d k (W.ask v s).1.r.toNat) (W.ask v s).2).1.r = -1 <;> simp only [g, if_true, if_false, Bool.false_eq_true]
theorem info_eq (W : World S) (m : Obj) (n : String) (s : S) : clockInfo W m n s = InfoFor W m n s := by
  have other : ∀ c s, (if (W.ask c s).1.r < 0 then ((none : Option Info), (W.ask c s).2) else (some (⟨(W.ask c s).1.t, (W.ask c s).1.b, (W.ask c s).1.c, (W.ask c s).1.x⟩ : Info), (W.ask c s).2)) =
      (if 0 ≤ (W.ask c s).1.r then some ⟨(W.ask c s).1.t, (W.ask c s).1.b, (W.ask c s).1.c, (W.ask c s).1.x⟩ else none, (W.ask c s).2) := by
    intro c s
    by_cases h : (W.ask c s).1.r < 0
    · simp [h, show ¬ 0 ≤ (W.ask c s).1.r by omega]
    · simp [h, show 0 ≤ (W.ask c s).1.r by omega]
  have mine : ∀ o : Out × S, (if o.1.code < 0 then ((none : Option Info), o.2) else (o.1.info, o.2)) = (if 0 ≤ o.1.code then o.1.info else none, o.2) := by
    intro o
    by_cases h : o.1.code < 0
    · simp [h, show ¬ 0 ≤ o.1.code by omega]
    · simp [h, show 0 ≤ o.1.code by omega]
  unfold clockInfo InfoFor
  simp only [process_eq, thread_eq, other, mine]
  split
  · rename_i h; subst h; rfl
  · split
    · rename_i h; subst h; rfl
    · split
      · rename_i h; subst h; rfl
      · split
        · rename_i h; subst h; rfl
        · split
          · rename_i h; subst h; rfl
          · split <;> first | contradiction | rfl
theorem infoSays_eq (W : World S) (m : Obj) (s : S) : getClockInfo W m s = InfoSays W m s := by
  unfold getClockInfo InfoSays
  simp only [info_eq]
  split
  · rfl
  · rcases InfoFor W m (W.ask (.parse "s:get_clock_info") s).1.t (W.ask (.parse "s:get_clock_info") s).2 with ⟨_ | i, s⟩
    · rfl
    · dsimp only
      rw [show W.obj .newDict s = gives W .newDict s from rfl]
      generalize gives W .newDict s = d
      split
      · rfl
      · simp only [fill_cons]
        rcases putItem W d.1 "implementation" (.str i.implementation) (true, d.2) with ⟨_ | _, s⟩
        · simp [put_bad]
        · simp only [if_true]
          rcases putItem W d.1 "monotonic" (.bool i.monotonic) (true, s) with ⟨_ | _, s⟩
          · simp [put_bad]
          · simp only [if_true]
            rcases putItem W d.1 "adjustable" (.bool i.adjustable) (true, s) with ⟨_ | _, s⟩
            · simp [put_bad]
            · simp only [if_true]
              rcases putItem W d.1 "resolution" (.float i.resolution) (true, s) with ⟨_ | _, s⟩
              · simp
              · simp [fillDict, does, World.act, World.obj, gives]

theorem law : Law (fns : Fns S) where
  state _ _ _ := rfl
  float := float_eq
  time W s := clock_eq W .time false s
  timeNs W s := clock_eq W .time true s
  mono W s := clock_eq W .monotonic false s
  monoNs W s := clock_eq W .monotonic true s
  perf W s := clock_eq W .perfCounter false s
  perfNs W s := clock_eq W .perfCounter true s
  ticks := ticks_eq
  times := times_eq
  process := process_eq
  thread := thread_eq
  processTime W m s := by rw [← process_eq]; exact shown_eq W false _
  processTimeNs W m s := by rw [← process_eq]; exact shown_eq W true _
  threadTime W s := by rw [← thread_eq]; exact shown_eq W false _
  threadTimeNs W s := by rw [← thread_eq]; exact shown_eq W true _
  clockId := clockId_eq
  gettime W c s := by
    show clockGettime W c s = _
    unfold clockGettime seconds
    by_cases h : (W.ask (.gettime c) s).1.r = 0
    · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]; rfl
    · simp only [h, ne_eq, not_false_eq_true, if_false, if_true]; rfl
  gettimeNs W c s := by
    show clockGettimeNs W c s = _
    unfold clockGettimeNs
    try dsimp only
    split
    · rfl
    · by_cases h : (W.ask (.fromTimespec (W.ask (.gettime c) s).1.a (W.ask (.gettime c) s).1.b) (W.ask (.gettime c) s).2).1.r < 0
      · rw [if_pos h, if_neg (by omega)]
      · rw [if_neg h, if_pos (by omega)]; rfl
  settime W s := set_eq W (.fromSeconds · 0) s
  settimeNs W s := set_eq W .asInt64 s
  getres W s := by
    show clockGetres W s = _
    unfold clockGetres seconds
    try dsimp only
    split
    · rfl
    · by_cases h : (W.ask (.getres (W.ask (.parse "i:clock_getres") s).1.a) (W.ask (.parse "i:clock_getres") s).2).1.r = 0
      · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]; rfl
      · simp only [h, ne_eq, not_false_eq_true, if_false, if_true]; rfl
  cpuClock W s := by
    show cpuClockId W s = _
    unfold cpuClockId
    try dsimp only
    split
    · rfl
    · by_cases h : (W.ask (.getCpuClock (W.ask (.parse "k:pthread_getcpuclockid") s).1.a) (W.ask (.parse "k:pthread_getcpuclockid") s).2).1.r = 0
      · simp only [h, ne_eq, not_true_eq_false, if_false, if_true]; rfl
      · simp only [h, ne_eq, not_false_eq_true, if_false, if_true]; rfl
  pause := pause_eq
  sleep := sleep_eq
  info := infoSays_eq

end PyLean.CoreLibs.Tmc
