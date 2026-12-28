import PyLean.AsyncioLocks.StepVal3

/-!
# Laws of `Queue` and `Semaphore` over every interleaving of steps

A run is a list of steps of any coroutines, in any order: starts of `put` and `get`, resumptions of
one of them with the result of its future or with any exception (a cancellation at any moment), calls
of `put_nowait` and `get_nowait`, and any other change of the world that leaves the items of the
queue alone (`task_done`, `join`, a cancellation of a future, `shutdown()` without `immediate`, other
objects). So a law holds for every schedule of the event loop, and for schedules it never makes.
-/

namespace PyLean.AsyncioLocks

/-! ## A queue neither loses nor doubles an item, and a `Queue` keeps the order -/

inductive StepAct where
  | putStart (x : Int)
  | putResume (f : Nat) (x : Int) (exc : Option Exc)
  | getStart
  | getResume (f : Nat) (exc : Option Exc)
  | putNw (x : Int)
  | getNw
  /-- Any other step, which keeps the items of the queue. -/
  | other (g : World → World)

/-- The result that a step gives its caller. -/
def StepAct.run (q : Nat) : StepAct → M Susp
  | .putStart x => opStart 0 (.qPut q x)
  | .putResume f x exc => resumeFrame (.qPut q f x) exc
  | .getStart => opStart 0 (.qGet q)
  | .getResume f exc => resumeFrame (.qGet q f) exc
  | .putNw x => opStart 0 (.qPutNw q x)
  | .getNw => opStart 0 (.qGetNw q)
  | .other g => fun w => (g w, .ok .bare)

/-- The item that a step put: that of a `put` or `put_nowait` that has returned. -/
def StepAct.put? : StepAct → Except Exc Susp → Option Int
  | .putStart x, .ok (.ret _) => some x
  | .putResume _ x _, .ok (.ret _) => some x
  | .putNw x, .ok (.ret _) => some x
  | _, _ => none

/-- The item that a step got: that which a `get` or `get_nowait` has returned. -/
def StepAct.got? : StepAct → Except Exc Susp → Option Int
  | .getStart, .ok (.ret (.int x)) => some x
  | .getResume _ _, .ok (.ret (.int x)) => some x
  | .getNw, .ok (.ret (.int x)) => some x
  | _, _ => none

/-- The world after a run, the items put and the items got, each in the order of the run. -/
def runSteps (q : Nat) : List StepAct → World → World × List Int × List Int
  | [], w => (w, [], [])
  | a :: as, w =>
    let r := a.run q w
    let (w', ps, gs) := runSteps q as r.1
    (w', (a.put? r.2).toList ++ ps, (a.got? r.2).toList ++ gs)

/-- What an `other` step has to keep. -/
def KeepsItems (q : Nat) (g : World → World) : Prop :=
  ∀ w, (g w).queues.length = w.queues.length ∧ ((g w).queue q).items = (w.queue q).items ∧
    ((g w).queue q).kind = (w.queue q).kind

def StepAct.fair (q : Nat) : StepAct → Prop
  | .other g => KeepsItems q g
  | _ => True

/-- For every run: the items that were there and those put, in their order, are those got, in their
order, and then those that are there now, for a `Queue`; for a `LifoQueue` and (from a heap) a
`PriorityQueue` they are the same items, each as often. So no item is lost and none is given
twice, also if tasks are cancelled at any moment, before or after they were woken. -/
def QueueConserves (run : Nat → List StepAct → World → World × List Int × List Int) : Prop :=
  ∀ (w : World) (q : Nat) (as : List StepAct), q < w.queues.length → (∀ a ∈ as, a.fair q) →
    let r := run q as w
    ((w.queue q).kind = .fifo → (w.queue q).items ++ r.2.1 = r.2.2 ++ (r.1.queue q).items) ∧
    ((w.queue q).kind = .lifo ∨ (w.queue q).kind = .prio ∧ Accel.IsHeap ltB (w.queue q).items →
      ((w.queue q).items ++ r.2.1).Perm (r.2.2 ++ (r.1.queue q).items))

/-- What one step does to the items. -/
theorem step_items (w : World) (q : Nat) (hl : q < w.queues.length) (a : StepAct) (ha : a.fair q) :
    let r := a.run q w
    r.1.queues.length = w.queues.length ∧ (r.1.queue q).kind = (w.queue q).kind ∧
    ((a.put? r.2 = none ∧ a.got? r.2 = none ∧ (r.1.queue q).items = (w.queue q).items) ∨
     (∃ x, a.put? r.2 = some x ∧ a.got? r.2 = none ∧
        Added (w.queue q).kind (w.queue q).items x (r.1.queue q).items) ∨
     (∃ x, a.put? r.2 = none ∧ a.got? r.2 = some x ∧
        Taken (w.queue q).kind (w.queue q).items x (r.1.queue q).items)) := by
  have hlen : ∀ (v : Val) (L : List Nat), q < (wake v w L).1.queues.length := fun v L => by
    rw [wake_queues]; exact hl
  have put : ∀ x r, PutRun w q x r → r.1.queues.length = w.queues.length ∧ (r.1.queue q).kind = (w.queue q).kind ∧
      ((r.1.queue q).items = (w.queue q).items ∧ (∀ v, r.2 ≠ .ok (.ret v)) ∨
       (Added (w.queue q).kind (w.queue q).items x (r.1.queue q).items ∧ r.2 = .ok (.ret .none))) := by
    intro x r ⟨h1, h2, h3⟩
    cases hs : (w.queue q).isShutdown with
    | true => rw [h1 hs]; exact ⟨rfl, rfl, .inl ⟨rfl, by simp⟩⟩
    | false =>
      by_cases hf : IsFull (w.queue q)
      · rw [h2 hs hf]
        have e := setQW_queue (withFut w (.qput q)) q hl
          { w.queue q with putters := (w.queue q).putters ++ [w.futs.length] }
        refine ⟨by rw [setQW_len]; rfl, ?_, .inl ⟨?_, by simp⟩⟩ <;> dsimp only <;> rw [e]
      · obtain ⟨w', ⟨ys, hy, rfl⟩, h⟩ := h3 hs hf
        rw [h]
        refine ⟨by rw [setQW_len, wake_queues], ?_, .inr ⟨?_, rfl⟩⟩ <;> dsimp only <;>
          rw [setQW_queue _ _ (hlen _ _)]
        exact hy
  have get : ∀ r, GetRun w q r → r.1.queues.length = w.queues.length ∧ (r.1.queue q).kind = (w.queue q).kind ∧
      ((r.1.queue q).items = (w.queue q).items ∧ (∀ v, r.2 ≠ .ok (.ret v)) ∨
       ∃ x, (Taken (w.queue q).kind (w.queue q).items x (r.1.queue q).items ∧ r.2 = .ok (.ret (.int x)))) := by
    intro r ⟨h1, h2, h3⟩
    by_cases hi : (w.queue q).items = []
    · cases hs : (w.queue q).isShutdown with
      | true => rw [h1 hi hs]; exact ⟨rfl, rfl, .inl ⟨rfl, by simp⟩⟩
      | false =>
        rw [h2 hi hs]
        have e := setQW_queue (withFut w (.qget q)) q hl
          { w.queue q with getters := (w.queue q).getters ++ [w.futs.length] }
        refine ⟨by rw [setQW_len]; rfl, ?_, .inl ⟨?_, by simp⟩⟩ <;> dsimp only <;> rw [e]
    · obtain ⟨x, w', ⟨ys, hy, rfl⟩, h⟩ := h3 hi
      rw [h]
      refine ⟨by rw [setQW_len, wake_queues], ?_, .inr ⟨x, ?_, rfl⟩⟩ <;> dsimp only <;>
        rw [setQW_queue _ _ (hlen _ _)]
      exact hy
  -- an exception at the `await` leaves the items
  have exc : ∀ (W : World) (X : QSt), W.queues = w.queues → X.kind = (w.queue q).kind → X.items = (w.queue q).items →
      (setQW W q X).queues.length = w.queues.length ∧ ((setQW W q X).queue q).kind = (w.queue q).kind ∧
      ((setQW W q X).queue q).items = (w.queue q).items := by
    intro W X h1 h2 h3
    refine ⟨by rw [setQW_len, h1], ?_, ?_⟩ <;> rw [setQW_queue _ _ (by rw [h1]; exact hl)] <;> assumption
  intro r
  cases a with
  | putStart x =>
    obtain ⟨h1, h2, h3⟩ := put x _ (put_spec w q x hl).1
    refine ⟨h1, h2, ?_⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · refine .inl ⟨?_, rfl, h3⟩
      show StepAct.put? _ (opStart 0 (.qPut q x) w).2 = none
      unfold StepAct.put?; split <;> simp_all
    · exact .inr (.inl ⟨x, by show StepAct.put? _ (opStart 0 (.qPut q x) w).2 = _; rw [h4]; rfl, rfl, h3⟩)
  | putNw x =>
    obtain ⟨h1, h2, h3⟩ := putNowait_spec w q x hl
    have hr : r = match qPutNowait q x w with
        | (w', .ok _) => (w', .ok (.ret .none))
        | (w', .error e) => (w', .error e) := by
      show opStart 0 (.qPutNw q x) w = _
      simp only [opStart, M.bind_run, M.pure_run]
      rcases qPutNowait q x w with ⟨w', _ | _⟩ <;> rfl
    cases hs : (w.queue q).isShutdown with
    | true => rw [h1 hs] at hr; rw [hr]; exact ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    | false =>
      by_cases hf : IsFull (w.queue q)
      · rw [h2 hs hf] at hr; rw [hr]; exact ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨w', ⟨ys, hy, rfl⟩, h⟩ := h3 hs hf
        rw [h] at hr; rw [hr]
        refine ⟨by rw [setQW_len, wake_queues], ?_, .inr (.inl ⟨x, rfl, rfl, ?_⟩)⟩ <;> dsimp only <;>
          rw [setQW_queue _ _ (hlen _ _)]
        exact hy
  | getNw =>
    obtain ⟨h1, h2, h3⟩ := getNowait_spec w q hl
    have hr : r = match qGetNowait q w with
        | (w', .ok x) => (w', .ok (.ret (.int x)))
        | (w', .error e) => (w', .error e) := by
      show opStart 0 (.qGetNw q) w = _
      simp only [opStart, M.bind_run, M.pure_run]
      rcases qGetNowait q w with ⟨w', _ | _⟩ <;> rfl
    by_cases hi : (w.queue q).items = []
    · cases hs : (w.queue q).isShutdown with
      | true => rw [h1 hi hs] at hr; rw [hr]; exact ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
      | false => rw [h2 hi hs] at hr; rw [hr]; exact ⟨rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
    · obtain ⟨x, w', ⟨ys, hy, rfl⟩, h⟩ := h3 hi
      rw [h] at hr; rw [hr]
      refine ⟨by rw [setQW_len, wake_queues], ?_, .inr (.inr ⟨x, rfl, rfl, ?_⟩)⟩ <;> dsimp only <;>
        rw [setQW_queue _ _ (hlen _ _)]
      exact hy
  | getStart =>
    obtain ⟨h1, h2, h3⟩ := get _ (get_spec w q hl).1
    refine ⟨h1, h2, ?_⟩
    rcases h3 with ⟨h3, h4⟩ | ⟨x, h3, h4⟩
    · refine .inl ⟨rfl, ?_, h3⟩
      show StepAct.got? _ (opStart 0 (.qGet q) w).2 = none
      unfold StepAct.got?; split <;> simp_all
    · exact .inr (.inr ⟨x, rfl, by show StepAct.got? _ (opStart 0 (.qGet q) w).2 = _; rw [h4]; rfl, h3⟩)
  | putResume f x ex =>
    have hs := (put_spec w q x hl).2 f ex
    cases hv : awaited w f ex with
    | ok v =>
      obtain ⟨h1, h2, h3⟩ := put x _ (hs.1 v hv)
      refine ⟨h1, h2, ?_⟩
      rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · refine .inl ⟨?_, rfl, h3⟩
        show StepAct.put? _ (resumeFrame (.qPut q f x) ex w).2 = none
        unfold StepAct.put?; split <;> simp_all
      · exact .inr (.inl ⟨x, by show StepAct.put? _ (resumeFrame (.qPut q f x) ex w).2 = _; rw [h4]; rfl, rfl, h3⟩)
    | error e =>
      obtain ⟨W, X, h1, h2, h3, h⟩ : ∃ W X, W.queues = w.queues ∧ X.kind = (w.queue q).kind ∧
          X.items = (w.queue q).items ∧ resumeFrame (.qPut q f x) ex w = (setQW W q X, .error e) := by
        obtain ⟨c1, c2, c3⟩ := hs.2 e hv
        cases hst : (w.fut f).st with
        | pending =>
          by_cases hfl : f < w.futs.length
          · exact ⟨_, _, by rfl, by rfl, by rfl, c1 hst hfl⟩
          · exact putOob_run w q x f ex e hl hv hst hfl
        | cancelled => exact ⟨_, _, by rfl, by rfl, by rfl, c2 hst⟩
        | result v =>
          by_cases hf : IsFull (w.queue q)
          · exact ⟨_, _, by rfl, by rfl, by rfl, (c3 v hst).1 hf⟩
          · exact ⟨_, _, wake_queues _ _ _, by rfl, by rfl, (c3 v hst).2 hf⟩
      have hr : r = (setQW W q X, .error e) := h
      obtain ⟨a, b, c⟩ := exc W X h1 h2 h3
      rw [hr]; exact ⟨a, b, .inl ⟨rfl, rfl, c⟩⟩
  | getResume f ex =>
    have hs := (get_spec w q hl).2 f ex
    cases hv : awaited w f ex with
    | ok v =>
      obtain ⟨h1, h2, h3⟩ := get _ (hs.1 v hv)
      refine ⟨h1, h2, ?_⟩
      rcases h3 with ⟨h3, h4⟩ | ⟨x, h3, h4⟩
      · refine .inl ⟨rfl, ?_, h3⟩
        show StepAct.got? _ (resumeFrame (.qGet q f) ex w).2 = none
        unfold StepAct.got?; split <;> simp_all
      · exact .inr (.inr ⟨x, rfl, by show StepAct.got? _ (resumeFrame (.qGet q f) ex w).2 = _; rw [h4]; rfl, h3⟩)
    | error e =>
      obtain ⟨W, X, h1, h2, h3, h⟩ : ∃ W X, W.queues = w.queues ∧ X.kind = (w.queue q).kind ∧
          X.items = (w.queue q).items ∧ resumeFrame (.qGet q f) ex w = (setQW W q X, .error e) := by
        obtain ⟨c1, c2, c3⟩ := hs.2 e hv
        cases hst : (w.fut f).st with
        | pending =>
          by_cases hfl : f < w.futs.length
          · exact ⟨_, _, by rfl, by rfl, by rfl, c1 hst hfl⟩
          · exact getOob_run w q f ex e hl hv hst hfl
        | cancelled => exact ⟨_, _, by rfl, by rfl, by rfl, c2 hst⟩
        | result v =>
          by_cases hf : (w.queue q).items = []
          · exact ⟨_, _, by rfl, by rfl, by rfl, (c3 v hst).1 hf⟩
          · exact ⟨_, _, wake_queues _ _ _, by rfl, by rfl, (c3 v hst).2 hf⟩
      have hr : r = (setQW W q X, .error e) := h
      obtain ⟨a, b, c⟩ := exc W X h1 h2 h3
      rw [hr]; exact ⟨a, b, .inl ⟨rfl, rfl, c⟩⟩
  | other g =>
    obtain ⟨h1, h2, h3⟩ := ha w
    exact ⟨h1, h3, .inl ⟨rfl, rfl, h2⟩⟩

theorem queueConserves : QueueConserves runSteps := by
  intro w q as
  induction as generalizing w with
  | nil =>
    intro _ _
    exact ⟨fun _ => by simp [runSteps], fun _ => by simp [runSteps]⟩
  | cons a as ih =>
    intro hl hfair
    obtain ⟨h1, h2, h3⟩ := step_items w q hl a (hfair a List.mem_cons_self)
    obtain ⟨i1, i2⟩ := ih (a.run q w).1 (by rw [h1]; exact hl) fun b hb => hfair b (List.mem_cons_of_mem _ hb)
    simp only [runSteps]
    generalize hr : a.run q w = r at *
    generalize runSteps q as r.1 = R at *
    rw [h2] at i1 i2
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · have i := i1 hk
      rcases h3 with ⟨p, g, h⟩ | ⟨x, p, g, h⟩ | ⟨x, p, g, h⟩ <;> rw [p, g]
      · rw [h] at i; simpa using i
      · rw [hk] at h
        rw [show (r.1.queue q).items = (w.queue q).items ++ [x] from h] at i
        simpa using i
      · rw [hk] at h
        rw [show (w.queue q).items = x :: (r.1.queue q).items from h]
        simpa using i
    · rcases hk with hk | ⟨hk, hh⟩
      · have i := i2 (.inl hk)
        rcases h3 with ⟨p, g, h⟩ | ⟨x, p, g, h⟩ | ⟨x, p, g, h⟩ <;> rw [p, g]
        · rw [h] at i; simpa using i
        · rw [hk] at h
          rw [show (r.1.queue q).items = (w.queue q).items ++ [x] from h] at i
          simpa using i
        · rw [hk] at h
          rw [show (w.queue q).items = (r.1.queue q).items ++ [x] from h]
          refine List.Perm.trans ?_ (List.Perm.cons x i)
          simp only [Option.toList, List.nil_append, List.append_assoc, List.singleton_append]
          exact List.perm_middle
      · rcases h3 with ⟨p, g, h⟩ | ⟨x, p, g, h⟩ | ⟨x, p, g, h⟩ <;> rw [p, g]
        · have i := i2 (.inr ⟨hk, by rw [h]; exact hh⟩)
          rw [h] at i; simpa using i
        · rw [hk] at h
          obtain ⟨h4, h5⟩ := h hh
          have i := i2 (.inr ⟨hk, h5⟩)
          have h6 := (h4.append_right R.2.1).symm.trans i
          simp only [Option.toList, List.nil_append]
          exact List.perm_middle.trans h6
        · rw [hk] at h
          obtain ⟨h4, h5⟩ := h hh
          have i := i2 (.inr ⟨hk, h5.1⟩)
          exact (h4.append_right _).trans (List.Perm.cons x i)

end PyLean.AsyncioLocks
