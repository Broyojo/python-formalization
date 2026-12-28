import PyLean.CoreLibs.Misc.Queue.Props

/-!
`Queue.qsize` and `_qsize` of `Queue`, `PriorityQueue` and `LifoQueue` (Lib/queue.py:107-110,
:266-267, :289-290, :305-306).
-/

namespace PyLean.CoreLibs.Misc.Queue

open PyLean PyLean.Accel PyLean.CoreLibs.Misc

/-- The items of `xs` put into a new queue of this class with room for them: `qsize()` is their
number, and one more is refused with `Full` when that number is `maxsize`. -/
def Counts {α : Type} (size : Impl α (List α) → Q (List α) → Nat) (I : Impl α (List α)) (m : Int)
    (xs : List α) : Prop :=
  ∃ q, putsOk I (init I m) xs = some q ∧ size I q = xs.length ∧
    (0 < m → (xs.length : Int) = m → ∀ x, putNowait I q x = (q, .error full))

/-- `qsize()` is what `_qsize` of the class gives, for every class and state; `_qsize` is the number
of items held, for each of the three classes and every list of items; and `qsize()` counts what was
put. For `PriorityQueue` the last needs a `<` that is a strict weak order and raises nothing, as
`heappush` compares. -/
def QueueSizesOf (size : ∀ {α ρ : Type}, Impl α ρ → Q ρ → Nat)
    (F L : ∀ α : Type, Impl α (List α)) (P : ∀ (α : Type) [Inhabited α], LtP α → Impl α (List α)) : Prop :=
  (∀ (α ρ : Type) (I : Impl α ρ) (q : Q ρ), size I q = I.qsize q.queue) ∧
  (∀ (α : Type) (l : List α), (F α).qsize l = l.length) ∧
  (∀ (α : Type) (l : List α), (L α).qsize l = l.length) ∧
  (∀ (α : Type) [Inhabited α] (lt : LtP α) (l : List α), (P α lt).qsize l = l.length) ∧
  (∀ (α : Type) (m : Int) (xs : List α), (m ≤ 0 ∨ (xs.length : Int) ≤ m) →
    Counts size (F α) m xs ∧ Counts size (L α) m xs ∧
    ∀ [Inhabited α] (lt : α → α → Bool), StrictWeak lt → Counts size (P α fun a b => .ok (lt a b)) m xs)

def QueueSizes : Prop := QueueSizesOf (@qsize) (@fifo) (@lifo) (@prio)

theorem counts_of {α : Type} (I : Impl α (List α)) (hq : ∀ l, I.qsize l = l.length) (m : Int)
    (xs : List α) (q : Q (List α)) (h : putsOk I (init I m) xs = some q)
    (hl : q.queue.length = xs.length) (hs : q.isShutdown = false) (hm : q.maxsize = m) :
    Counts qsize I m xs := by
  refine ⟨q, h, by rw [qsize, hq, hl], fun h0 he x => ?_⟩
  refine (nowaitBoundary_proven α (List α) I q x).2.1 hs (by omega) ?_
  rw [hq, hl]
  omega

theorem puts_maxsize {α ρ : Type} (I : Impl α ρ) (xs : List α) : ∀ q q' : Q ρ,
    putsOk I q xs = some q' → q'.maxsize = q.maxsize := by
  induction xs with
  | nil => intro q q' h; simp only [putsOk, Option.some.injEq] at h; rw [h]
  | cons x rest ih =>
    intro q q' h
    simp only [putsOk] at h
    split at h
    · next q1 h1 =>
      rw [ih _ _ h]
      have hb := nowaitBoundary_proven α ρ I q x
      cases hs : q.isShutdown with
      | true => rw [hb.1 hs] at h1; simp at h1
      | false =>
        by_cases hr : q.maxsize ≤ 0 ∨ (I.qsize q.queue : Int) < q.maxsize
        · rw [hb.2.2.1 hs hr] at h1
          unfold putTail at h1
          split at h1 <;> simp only [Prod.mk.injEq, reduceCtorEq, and_false, and_true] at h1
          rw [← h1]
        · rw [hb.2.1 hs (by omega) (by omega)] at h1; simp at h1
    · simp at h

theorem queueSizes_proven : QueueSizes := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun α m xs h => ⟨?_, ?_, ?_⟩⟩
  · exact counts_of _ (fun _ => rfl) m xs _ (fifo_puts xs (init fifo m) rfl (by simpa [init, fifo] using h))
      (by simp [init, fifo]) rfl rfl
  · exact counts_of _ (fun _ => rfl) m xs _ (lifo_puts xs (init lifo m) rfl (by simpa [init, lifo] using h))
      (by simp [init, lifo]) rfl rfl
  · intro _ lt hlt
    obtain ⟨q, e1, _, e3, _, hs⟩ := prio_puts hlt xs (init (prio fun a b => .ok (lt a b)) m) rfl
      (isHeap_nil lt) (by simpa [init, prio] using h)
    have hlen : q.queue.length = xs.length := by simpa [init, prio] using e3.length_eq
    exact counts_of _ (fun _ => rfl) m xs q e1 hlen hs (puts_maxsize _ xs _ _ e1)

/-- `2 * len` from `qsize`, `empty` and `full` staying as they are (the review's). -/
theorem twice_wrong : ¬ QueueSizesOf (fun I q => 2 * I.qsize q.queue) (@fifo) (@lifo) (@prio) :=
  fun h => absurd (h.1 Nat (List Nat) fifo ⟨0, [1], 0, false⟩) (by decide)
/-- `min(len, 1)` in `Queue._qsize` (the review's). -/
theorem fifoOne_wrong : ¬ QueueSizesOf (@qsize) (fun α => { @fifo α with qsize := fun l => min l.length 1 })
    (@lifo) (@prio) :=
  fun h => absurd (h.2.1 Nat [1, 2]) (by decide)
/-- The same in `LifoQueue._qsize`. -/
theorem lifoOne_wrong : ¬ QueueSizesOf (@qsize) (@fifo) (fun α => { @lifo α with qsize := fun l => min l.length 1 })
    (@prio) :=
  fun h => absurd (h.2.2.1 Nat [1, 2]) (by decide)
/-- The same in `PriorityQueue._qsize`. -/
theorem prioOne_wrong : ¬ QueueSizesOf (@qsize) (@fifo) (@lifo)
    (fun _ _ lt => { prio lt with qsize := fun l => min l.length 1 }) :=
  fun h => absurd (h.2.2.2.1 Nat (fun a b => .ok (a < b)) [1, 2]) (by decide)
/-- `qsize()` that gives `unfinished_tasks`. -/
theorem unfinished_wrong : ¬ QueueSizesOf (fun _ q => q.unfinished.toNat) (@fifo) (@lifo) (@prio) :=
  fun h => absurd (h.1 Nat (List Nat) fifo ⟨0, [1], 2, false⟩) (by decide)

end PyLean.CoreLibs.Misc.Queue
