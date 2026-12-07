import PyLean.AsyncioLocks.QueueCount

/-!
# `Queue.full` and `Queue.shutdown(immediate=False)`

`QueueCount` pins `shutdown(immediate=True)` (the queue is emptied) and uses `full()` only as a
hypothesis. Here `full()` is pinned on both sides of `maxsize`, and the default
`shutdown()` (`immediate=False`) is pinned: it sets `_is_shutdown`, keeps the items and the
count, empties `_getters` and `_putters`, and releases every future that was in them while
leaving every other future's state alone (`queues.py:252-280`).
-/

namespace PyLean.AsyncioLocks

theorem futSetResult_other (f g : Nat) (v : Val) (W : World) (hg : g ≠ f) :
    (futSetResult f v W).1.fut g = W.fut g := by
  by_cases hp : (W.fut f).st = .pending
  · simp only [futSetResult, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
      ite_false, setFut, modify_run, scheduleCallbacks, fut_upd, getD_set]
    show (List.set (List.set W.futs f _) f _).getD g default = _
    rw [getD_set, getD_set, if_neg (fun h => hg h.1.symm), if_neg (fun h => hg h.1.symm)]; rfl
  · rw [futSetResult_done f v W hp]

theorem futSetResult_len (f : Nat) (v : Val) (W : World) :
    (futSetResult f v W).1.futs.length = W.futs.length := by
  by_cases hp : (W.fut f).st = .pending
  · simp only [futSetResult, getFut_run, M.bind_run, hp, bne_self_eq_false, Bool.false_eq_true,
      ite_false, setFut, modify_run, scheduleCallbacks, fut_upd, getD_set]
    simp
  · rw [futSetResult_done f v W hp]

/-- `while waiters: w = waiters.popleft(); if not w.done(): w.set_result(None)` (`queues.py:273-280`):
it never raises, leaves the queues alone, makes every listed future in range done, and changes
no other future's state. -/
theorem qReleaseAll_spec : ∀ (L : List Nat) (W : World),
    (qReleaseAll L W).2 = .ok () ∧ (qReleaseAll L W).1.queues = W.queues ∧
    (qReleaseAll L W).1.futs.length = W.futs.length ∧
    (∀ f ∈ L, f < W.futs.length → ((qReleaseAll L W).1.fut f).st ≠ .pending) ∧
    (∀ g, g ∉ L → ((qReleaseAll L W).1.fut g).st = (W.fut g).st)
  | [], W => ⟨rfl, rfl, rfl, fun _ h => absurd h (List.not_mem_nil), fun _ _ => rfl⟩
  | f :: fs, W => by
    unfold qReleaseAll
    rw [M.bind_run, getFut_run]; dsimp only
    by_cases hp : (W.fut f).st = .pending
    · have hnd : (!(W.fut f).done) = true := by simp [hp]
      rw [if_pos hnd, M.bind_run]
      obtain ⟨hok, hres⟩ := futSetResult_pending f .none W hp
      rcases e : futSetResult f .none W with ⟨W1, r⟩
      rw [e] at hok; simp only at hok; subst hok
      dsimp only
      have hq1 : W1.queues = W.queues := by rw [← futSetResult_queues f .none W, e]
      have hl1 : W1.futs.length = W.futs.length := by rw [← futSetResult_len f .none W, e]
      have ho1 : ∀ g, g ≠ f → W1.fut g = W.fut g := fun g hg => by
        rw [← futSetResult_other f g .none W hg, e]
      obtain ⟨i1, i2, i3, i4, i5⟩ := qReleaseAll_spec fs W1
      refine ⟨i1, i2.trans hq1, i3.trans hl1, fun g hg hgl => ?_, fun g hg => ?_⟩
      · by_cases hgf : g ∈ fs
        · exact i4 g hgf (hl1 ▸ hgl)
        · have : g = f := by simpa [hgf] using hg
          subst this
          rw [i5 g hgf]
          have h1 := hres hgl
          rw [e] at h1; simp only at h1; subst h1
          rw [resolveW_self W g _ hgl]; simp
      · have hgf : g ≠ f := fun h => hg (h ▸ List.mem_cons_self)
        have hgs : g ∉ fs := fun h => hg (List.mem_cons_of_mem _ h)
        rw [i5 g hgs, ho1 g hgf]
    · have hnd : ¬ (!(W.fut f).done) = true := by simp [hp]
      rw [if_neg hnd]
      obtain ⟨i1, i2, i3, i4, i5⟩ := qReleaseAll_spec fs W
      refine ⟨i1, i2, i3, fun g hg hgl => ?_, fun g hg => i5 g (fun h => hg (List.mem_cons_of_mem _ h))⟩
      by_cases hgf : g ∈ fs
      · exact i4 g hgf hgl
      · have : g = f := by simpa [hgf] using hg
        subst this
        rw [i5 g hgf]; exact hp

/-- **`Queue.full()` and the default `Queue.shutdown()`** (`queues.py:114-123, :252-280`). For every
program on queues and every schedule (as `QueueCount`), in every reachable world, for every queue:
* `full()` is `False` when `maxsize <= 0` ("If the Queue was initialized with maxsize=0 (the
  default), then full() never returns True", `:117-118`), and with `maxsize > 0` it is `True`
  exactly when the queue holds `maxsize` items (`qsize() >= maxsize` with the size bound);
* `shutdown()` (`immediate=False`) returns `None`; afterwards the queue is the same queue with
  `_is_shutdown` set and `_getters` and `_putters` empty (items, count and `_finished` kept,
  `:264, :273-280`), other queues are unchanged, every future that was a getter or putter is done
  (blocked `get()` and `put()` callers are released, `:254-262`), and every other future keeps
  its state. Hypothesis on the futures: index in range (every future of `_getters`/`_putters`
  was made by `loop.create_future()`, a type invariant). -/
def QueueFullShutdown : Prop :=
  ∀ (progs : List (List Op)) (qs : List (QKind × Int)) (w : World),
    (∀ p ∈ progs, ∀ op ∈ p, QueueOp qs.length op) →
    Reach (initWorld progs 0 0 [] [] qs) w → ∀ q < qs.length,
      ((w.queue q).maxsize ≤ 0 → (w.queue q).full = false) ∧
      (0 < (w.queue q).maxsize →
        ((w.queue q).full = true ↔ ((w.queue q).items.length : Int) = (w.queue q).maxsize)) ∧
      (qShutdown q false w).2 = .ok () ∧
      (qShutdown q false w).1.queue q = { w.queue q with isShutdown := true, getters := [], putters := [] } ∧
      (∀ q', q' ≠ q → (qShutdown q false w).1.queue q' = w.queue q') ∧
      (∀ f ∈ (w.queue q).getters ++ (w.queue q).putters, f < w.futs.length →
        ((qShutdown q false w).1.fut f).st ≠ .pending) ∧
      (∀ g, g ∉ (w.queue q).getters ++ (w.queue q).putters →
        ((qShutdown q false w).1.fut g).st = (w.fut g).st)

theorem queueFullShutdown_proven : QueueFullShutdown := by
  intro progs qs w hp hr q hq
  have hi := queueCount_inv hp hr
  have hok := hi.2 q hq
  have hl : q < w.queues.length := hi.1 ▸ hq
  refine ⟨fun hm => ?_, fun hm => ?_, ?_⟩
  · unfold QSt.full; simp [hm]
  · unfold QSt.full
    have hb := hok.1 hm
    have hm' : ¬ (w.queue q).maxsize ≤ 0 := by omega
    simp only [hm', ite_false, decide_eq_true_eq]
    omega
  · -- `shutdown(immediate=False)`: set `_is_shutdown`, then the tail
    generalize hX : w.queue q = X at *
    have hW1 : (setQW w q { X with isShutdown := true }).queue q = { X with isShutdown := true } :=
      queue_set_self w q hl _
    have hoth1 : ∀ q', q' ≠ q → (setQW w q { X with isShutdown := true }).queue q' = w.queue q' :=
      fun q' hq' => by unfold setQW; rw [queue_set, if_neg (fun c => hq' c.1.symm)]
    unfold qShutdown
    rw [M.bind_run, getQ_run, hX]; dsimp only
    rw [M.bind_run, setQ_run']; dsimp only
    simp only [Bool.false_eq_true, ite_false, M.bind_run, M.pure_run]
    generalize hW1d : setQW w q { X with isShutdown := true } = W1 at hW1 hoth1
    have hl1 : q < W1.queues.length := by rw [← hW1d]; simp [setQW, hl]
    have hf1 : W1.futs = w.futs := by rw [← hW1d]; rfl
    rw [getQ_run]; dsimp only
    rw [getQ_run]; dsimp only
    rw [setQ_run']; dsimp only
    -- release the getters
    generalize hW2d : setQW W1 q { W1.queue q with getters := [] } = W2
    have hW2 : W2.queue q = { X with isShutdown := true, getters := [] } := by
      rw [← hW2d]; exact (queue_set_self W1 q hl1 _).trans (by rw [hW1])
    have hoth2 : ∀ q', q' ≠ q → W2.queue q' = w.queue q' := fun q' hq' => by
      rw [← hW2d]; unfold setQW; rw [queue_set, if_neg (fun c => hq' c.1.symm), hoth1 q' hq']
    have hl2 : q < W2.queues.length := by rw [← hW2d]; simp [setQW, hl1]
    have hf2 : W2.futs = w.futs := by rw [← hW2d, ← hf1]; rfl
    rw [hW1]; dsimp only
    obtain ⟨a1, a2, a3, a4, a5⟩ := qReleaseAll_spec X.getters W2
    rcases e2 : qReleaseAll X.getters W2 with ⟨W3, r3⟩
    rw [e2] at a1 a2 a3 a4 a5; simp only at a1 a2 a3 a4 a5; subst a1
    dsimp only
    have hW3 : W3.queue q = { X with isShutdown := true, getters := [] } := by
      rw [← hW2]; simp [World.queue, a2]
    have hoth3 : ∀ q', q' ≠ q → W3.queue q' = w.queue q' := fun q' hq' => by
      rw [← hoth2 q' hq']; simp [World.queue, a2]
    have hl3 : q < W3.queues.length := by rw [a2]; exact hl2
    simp only [getQ_run, setQ_run', hW3]
    -- release the putters
    generalize hW4d : setQW W3 q { X with isShutdown := true, getters := [], putters := [] } = W4
    have hW4 : W4.queue q = { X with isShutdown := true, getters := [], putters := [] } := by
      rw [← hW4d]; exact queue_set_self W3 q hl3 _
    have hoth4 : ∀ q', q' ≠ q → W4.queue q' = w.queue q' := fun q' hq' => by
      rw [← hW4d]; unfold setQW; rw [queue_set, if_neg (fun c => hq' c.1.symm), hoth3 q' hq']
    have hf4 : W4.futs = W3.futs := by rw [← hW4d]; rfl
    have hfut4 : ∀ g, W4.fut g = W3.fut g := fun g => by simp [World.fut, hf4]
    obtain ⟨b1, b2, b3, b4, b5⟩ := qReleaseAll_spec X.putters W4
    refine ⟨b1, ?_, fun q' hq' => ?_, fun f hf hfl => ?_, fun g hg => ?_⟩
    · rw [← hW4]; simp [World.queue, b2]
    · rw [← hoth4 q' hq']; simp [World.queue, b2]
    · have hwf : w.fut = W2.fut := by funext g; simp [World.fut, hf2]
      rcases List.mem_append.1 hf with hf | hf
      · by_cases hfp : f ∈ X.putters
        · exact b4 f hfp (by rw [hf4, a3, hf2]; exact hfl)
        · rw [b5 f hfp, hfut4]; exact a4 f hf (by rw [hf2]; exact hfl)
      · exact b4 f hf (by rw [hf4, a3, hf2]; exact hfl)
    · have hg1 : g ∉ X.getters := fun h => hg (List.mem_append_left _ h)
      have hg2 : g ∉ X.putters := fun h => hg (List.mem_append_right _ h)
      rw [b5 g hg2, hfut4, a5 g hg1]
      simp [World.fut, hf2]

end PyLean.AsyncioLocks
