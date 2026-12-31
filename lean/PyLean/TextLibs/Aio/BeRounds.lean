import PyLean.Accel.HeapProps

/-! Lib/asyncio/base_events.py, CPython 3.15.2: rounds of an event loop with a queue, a heap of timers and callbacks that act on the loop themselves, and the order in which the callbacks run -/

namespace PyLean.TextLibs.Aio.Rounds

open PyLean.Accel

/-- A timer: its time, and the number of its handle. The handles are numbered in the order of the calls that made them. -/
abbrev Tm := Int × Nat
/-- `TimerHandle.__lt__` (Lib/asyncio/events.py:162-165): only the times are compared. -/
def early (a b : Tm) : Bool := decide (a.1 < b.1)
/-- What a callback does with the loop: call_soon(k), call_at(t, k), cancel() of the handle h (nothing when there is none with this number yet), stop(), and an exception that is neither SystemExit nor KeyboardInterrupt, which ends the callback and is told by Handle._run() (events.py:92-110) -/
inductive Act where
  | soon (k : Nat)
  | at_ (t : Int) (k : Nat)
  | cancel (h : Nat)
  | stop
  | fail
deriving DecidableEq, Repr
/-- _ready and _scheduled, the callback of each handle, the handles that were cancelled, _timer_cancelled_count, _stopping, and the handles whose callbacks have run, in this order -/
structure Loop where
  ready : List Nat := []
  heap : List Tm := []
  code : List Nat := []
  gone : List Nat := []
  count : Int := 0
  stopping : Bool := false
  ran : List Nat := []
deriving DecidableEq, Repr
/-- One act; cancel() counts a timer that is in the heap, once (events.py:190-193, base_events.py:1985-1988). -/
def act (l : Loop) : Act → Loop
  | .soon k => { l with ready := l.ready ++ [l.code.length], code := l.code ++ [k] }
  | .at_ t k => { l with heap := pyHeappush early l.heap (t, l.code.length), code := l.code ++ [k] }
  | .cancel h => if h ∈ l.gone ∨ l.code.length ≤ h then l else { l with gone := l.gone ++ [h], count := if h ∈ l.heap.map (·.2) then l.count + 1 else l.count }
  | .stop => { l with stopping := true }
  | .fail => l
/-- The acts of a callback up to its exception -/
def acts (l : Loop) : List Act → Loop
  | [] => l
  | .fail :: _ => l
  | a :: r => acts (act l a) r

/-! ### _run_once() (:1990-2074) -/
/-- The cancelled timers at the head of the heap are taken off (:2015-2018). -/
def heads (gone : List Nat) : Nat → List Tm → Int → List Tm × Int
  | 0, h, c => (h, c)
  | n + 1, h, c => match h with
    | [] => (h, c)
    | x :: _ => if x.2 ∈ gone then (match pyHeappop early h with | .ok (_, h') => heads gone n h' (c - 1) | .error _ => (h, c)) else (h, c)
/-- The clean-up at the start of a round (:1998-2018) -/
def clean (l : Loop) : Loop :=
  if 100 < l.heap.length ∧ (l.heap.length : Int) < 2 * l.count then { l with heap := pyHeapify early (l.heap.filter fun x => x.2 ∉ l.gone), count := 0 }
  else let r := heads l.gone l.heap.length l.heap l.count; { l with heap := r.1, count := r.2 }
/-- The timers with a time before e, in the order in which the heap gives them, and what is left of it (:2043-2049) -/
def due (e : Int) : Nat → List Tm → List Tm × List Tm
  | 0, h => ([], h)
  | n + 1, h => match h with
    | [] => ([], h)
    | x :: _ => if e ≤ x.1 then ([], h) else (match pyHeappop early h with | .ok (y, h') => let r := due e n h'; (y :: r.1, r.2) | .error _ => ([], h))
/-- n turns of the for (:2057-2073): prog has the acts of each callback. -/
def turns (prog : Nat → List Act) : Nat → Loop → Loop
  | 0, l => l
  | n + 1, l => match l.ready with
    | [] => l
    | h :: q => if h ∈ l.gone then turns prog n { l with ready := q } else turns prog n (acts { l with ready := q, ran := l.ran ++ [h] } (prog (l.code.getD h 0)))
/-- One round, for a clock that tells now and has the resolution res; the second part has the timers that were over. -/
def round (prog : Nat → List Act) (now res : Int) (l : Loop) : Loop × List Tm :=
  let c := clean l; let d := due (now + res) c.heap.length c.heap; let q := c.ready ++ d.1.map (·.2)
  (turns prog q.length { c with ready := q, heap := d.2 }, d.1)

/-! ### What the round has to do -/
/-- What a round has to do with the loop l: l' and d are the loop behind it and the timers that were over. -/
def RoundAt (now res : Int) (l : Loop) (o : Loop × List Tm) : Prop :=
  -- only callbacks that stood in the queue at the start, and behind them timers that are over, run, in this order, each at most once for its place
  o.1.ran.take l.ran.length = l.ran ∧ (o.1.ran.drop l.ran.length).Sublist (l.ready ++ o.2.map (·.2)) ∧
  -- one that was cancelled before the round does not run, and one that did not run is cancelled now
  (∀ h ∈ o.1.ran.drop l.ran.length, h ∉ l.gone) ∧ (∀ h ∈ l.ready ++ o.2.map (·.2), h ∉ o.1.ran.drop l.ran.length → h ∈ o.1.gone) ∧
  -- the timers of the round come from the heap, none before its time less the resolution, in the order of their times
  (∀ x ∈ o.2, x ∈ l.heap ∧ x.1 < now + res) ∧ o.2.Pairwise (fun a b => a.1 ≤ b.1) ∧
  -- a timer that is not cancelled runs in this round when it is over, and else stays in the heap
  (∀ x ∈ l.heap, x.2 ∉ l.gone → (x.1 < now + res → x ∈ o.2) ∧ (now + res ≤ x.1 → x ∈ o.1.heap)) ∧
  -- what the callbacks have added waits for the next round, in the order of the calls
  (∀ h ∈ o.1.ready, l.code.length ≤ h) ∧ o.1.ready.Pairwise (· < ·)
instance {now res l o} : Decidable (RoundAt now res l o) := by unfold RoundAt; repeat' (first | infer_instance | refine @instDecidableAnd _ _ ?_ ?_)
def RoundsKeepOrder (step : (Nat → List Act) → Int → Int → Loop → Loop × List Tm) : Prop := ∀ prog now res l, IsHeap early l.heap → IsHeap early (step prog now res l).1.heap ∧ RoundAt now res l (step prog now res l)

/-! ### The proof -/
theorem early_weak : StrictWeak early := ⟨fun a => by simp [early], fun a b c => by simp only [early, decide_eq_true_eq]; omega, fun a b c => by simp only [early, decide_eq_true_eq]; omega⟩
theorem pop_head {x : Tm} {h : List Tm} (hh : IsHeap early (x :: h)) : ∃ h', pyHeappop early (x :: h) = .ok (x, h') ∧ IsHeap early h' ∧ (x :: h').Perm (x :: h) ∧ ∀ e ∈ x :: h, x.1 ≤ e.1 := by
  obtain ⟨v, h', e, k, p, m⟩ := pyHeappop_correct early_weak (x :: h) hh (by simp)
  have : v = x := by
    unfold pyHeappop at e; cases h with
    | nil => simp at e; exact e.1.symm
    | cons y t => simp [List.getLast?_cons_cons, List.dropLast] at e; revert e; split <;> intro e <;> simp_all [at!]
  subst this
  exact ⟨h', e, k, p, fun z m' => by have := m z m'; simp only [early, decide_eq_false_iff_not] at this; omega⟩
theorem heads_spec {gone} : ∀ {n h c}, IsHeap early h → IsHeap early (heads gone n h c).1 ∧ (∀ x ∈ (heads gone n h c).1, x ∈ h) ∧ ∀ x ∈ h, x.2 ∉ gone → x ∈ (heads gone n h c).1
  | 0, h, c, k => ⟨k, fun _ m => m, fun _ m _ => m⟩
  | n + 1, [], c, k => ⟨k, fun _ m => m, fun _ m _ => m⟩
  | n + 1, x :: t, c, k => by
    unfold heads; dsimp only; split
    · next g =>
      obtain ⟨h', e, k', p, _⟩ := pop_head k; rw [e]; dsimp only
      obtain ⟨a, b, d⟩ := heads_spec (gone := gone) (n := n) (c := c - 1) k'
      refine ⟨a, fun z m => p.mem_iff.1 (List.mem_cons_of_mem _ (b z m)), fun z m q => d z ?_ q⟩
      rcases List.mem_cons.1 (p.mem_iff.2 m) with rfl | m'
      · exact absurd g q
      · exact m'
    · exact ⟨k, fun _ m => m, fun _ m _ => m⟩
theorem clean_spec {l : Loop} (k : IsHeap early l.heap) : IsHeap early (clean l).heap ∧ (∀ x ∈ (clean l).heap, x ∈ l.heap) ∧ (∀ x ∈ l.heap, x.2 ∉ l.gone → x ∈ (clean l).heap) ∧ (clean l).ready = l.ready ∧ (clean l).gone = l.gone ∧ (clean l).ran = l.ran ∧ (clean l).code = l.code := by
  unfold clean; split
  · obtain ⟨a, p⟩ := pyHeapify_correct early_weak (l.heap.filter fun x => x.2 ∉ l.gone)
    exact ⟨a, fun x m => (List.mem_filter.1 (p.mem_iff.1 m)).1, fun x m q => p.mem_iff.2 (List.mem_filter.2 ⟨m, by simpa using q⟩), rfl, rfl, rfl, rfl⟩
  · obtain ⟨a, b, d⟩ := heads_spec (gone := l.gone) (n := l.heap.length) (c := l.count) k
    exact ⟨a, b, d, rfl, rfl, rfl, rfl⟩
theorem due_spec {e} : ∀ {n h}, h.length ≤ n → IsHeap early h → IsHeap early (due e n h).2 ∧ ((due e n h).1 ++ (due e n h).2).Perm h ∧ (due e n h).1.Pairwise (fun a b => a.1 ≤ b.1) ∧ (∀ x ∈ (due e n h).1, x.1 < e) ∧ ∀ x ∈ (due e n h).2, e ≤ x.1
  | 0, h, l, k => by
    have : h = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; exact ⟨k, .refl _, .nil, by simp [due], by simp [due]⟩
  | n + 1, [], l, k => ⟨k, .refl _, .nil, by simp [due], by simp [due]⟩
  | n + 1, x :: t, l, k => by
    obtain ⟨h', q, k', p, mn⟩ := pop_head k
    unfold due; dsimp only; split
    · next g => exact ⟨k, .refl _, .nil, fun _ m => (by cases m), fun z m => by have := mn z m; omega⟩
    · next g =>
      rw [q]; dsimp only
      have len : h'.length ≤ n := by have := p.length_eq; simp only [List.length_cons] at this l; omega
      obtain ⟨a, b, c, d, f⟩ := due_spec (e := e) len k'
      refine ⟨a, (b.cons x).trans p, List.pairwise_cons.2 ⟨fun z m => mn z (p.mem_iff.1 (List.mem_cons_of_mem _ (b.mem_iff.1 (List.mem_append_left _ m)))), c⟩, fun z m => ?_, f⟩
      rcases List.mem_cons.1 m with rfl | m
      · omega
      · exact d z m
/-- What acts of callbacks leave as it is -/
structure Grows (l l' : Loop) : Prop where
  heap : IsHeap early l.heap → IsHeap early l'.heap
  keep : IsHeap early l.heap → ∀ x ∈ l.heap, x ∈ l'.heap
  gone : ∀ h ∈ l.gone, h ∈ l'.gone
  ran : l'.ran = l.ran
  code : l.code.length ≤ l'.code.length
  ready : ∃ new, l'.ready = l.ready ++ new ∧ (∀ h ∈ new, l.code.length ≤ h ∧ h < l'.code.length) ∧ new.Pairwise (· < ·)
theorem Grows.refl (l) : Grows l l := ⟨id, fun _ _ m => m, fun _ m => m, rfl, Nat.le_refl _, [], by simp, by simp, .nil⟩
theorem Grows.trans {a b c} (h : Grows a b) (g : Grows b c) : Grows a c := by
  obtain ⟨n, e, i, p⟩ := h.ready; obtain ⟨m, f, j, q⟩ := g.ready
  refine ⟨g.heap ∘ h.heap, fun k x m => g.keep (h.heap k) x (h.keep k x m), fun x m => g.gone x (h.gone x m), g.ran.trans h.ran, Nat.le_trans h.code g.code, n ++ m, by rw [f, e, List.append_assoc], fun x hx => ?_, List.pairwise_append.2 ⟨p, q, fun x hx z hz => ?_⟩⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact ⟨(i x hx).1, Nat.lt_of_lt_of_le (i x hx).2 g.code⟩
    · exact ⟨Nat.le_trans h.code (j x hx).1, (j x hx).2⟩
  · exact Nat.lt_of_lt_of_le (i x hx).2 (j z hz).1
theorem act_grows (l a) : Grows l (act l a) := by
  cases a with
  | soon k => exact ⟨id, fun _ _ m => m, fun _ m => m, rfl, by simp [act], [l.code.length], rfl, by simp [act], by simp⟩
  | at_ t k =>
    refine ⟨fun h => (pyHeappush_correct early_weak _ _ h).1, fun h x m => (pyHeappush_correct early_weak _ _ h).2.mem_iff.2 (List.mem_cons_of_mem _ m), fun _ m => m, rfl, by simp [act], [], by simp [act], by simp, .nil⟩
  | cancel h =>
    show Grows l (if h ∈ l.gone ∨ l.code.length ≤ h then l else _); split
    · exact .refl l
    · exact ⟨id, fun _ _ m => m, fun _ m => List.mem_append_left _ m, rfl, Nat.le_refl _, [], by simp, by simp, .nil⟩
  | stop => exact ⟨id, fun _ _ m => m, fun _ m => m, rfl, Nat.le_refl _, [], by simp [act], by simp, .nil⟩
  | fail => exact .refl l
theorem acts_grows : ∀ r l, Grows l (acts l r)
  | [], l => .refl l
  | .fail :: _, l => .refl l
  | .soon k :: r, l => (act_grows l _).trans (acts_grows r _)
  | .at_ t k :: r, l => (act_grows l _).trans (acts_grows r _)
  | .cancel h :: r, l => (act_grows l _).trans (acts_grows r _)
  | .stop :: r, l => (act_grows l _).trans (acts_grows r _)
theorem turns_spec {prog} : ∀ {todo rest l}, l.ready = todo ++ rest → ∃ r new, (turns prog todo.length l).ran = l.ran ++ r ∧ r.Sublist todo ∧ (∀ h ∈ r, h ∉ l.gone) ∧ (∀ h ∈ todo, h ∉ r → h ∈ (turns prog todo.length l).gone) ∧
    (turns prog todo.length l).ready = rest ++ new ∧ (∀ h ∈ new, l.code.length ≤ h ∧ h < (turns prog todo.length l).code.length) ∧ new.Pairwise (· < ·) ∧ (∀ h ∈ l.gone, h ∈ (turns prog todo.length l).gone) ∧ (IsHeap early l.heap → ∀ x ∈ l.heap, x ∈ (turns prog todo.length l).heap) ∧
    (IsHeap early l.heap → IsHeap early (turns prog todo.length l).heap) ∧ l.code.length ≤ (turns prog todo.length l).code.length
  | [], rest, l, e => ⟨[], [], by simp [turns], .refl _, by simp, by simp, by simpa [turns] using e, by simp, .nil, fun _ m => m, fun _ _ m => m, id, Nat.le_refl _⟩
  | h :: todo, rest, l, e => by
    have e : l.ready = h :: (todo ++ rest) := e
    show ∃ r new, (turns prog (todo.length + 1) l).ran = _ ∧ _
    simp only [List.length_cons]; unfold turns; rw [e]; dsimp only
    by_cases g : h ∈ l.gone
    · rw [if_pos g]
      obtain ⟨r, new, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := turns_spec (prog := prog) (l := { l with ready := todo ++ rest }) (todo := todo) (rest := rest) rfl
      refine ⟨r, new, a1, a2.trans (List.sublist_cons_self _ _), a3, fun z m q => ?_, a5, a6, a7, a8, a9, a10, a11⟩
      rcases List.mem_cons.1 m with rfl | m
      · exact a8 _ g
      · exact a4 z m q
    · rw [if_neg g]
      generalize hb : prog (l.code.getD h 0) = body
      have gr := acts_grows body { l with ready := todo ++ rest, ran := l.ran ++ [h] }
      obtain ⟨n1, f, i1, p1⟩ := gr.ready
      obtain ⟨r, new, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := turns_spec (prog := prog) (l := acts { l with ready := todo ++ rest, ran := l.ran ++ [h] } body) (todo := todo) (rest := rest ++ n1) (by rw [f]; simp)
      refine ⟨h :: r, n1 ++ new, by rw [a1, gr.ran]; simp, a2.cons_cons h, fun z m => ?_, fun z m q => ?_, by rw [a5]; simp, fun z m => ?_, List.pairwise_append.2 ⟨p1, a7, fun x hx z hz => Nat.lt_of_lt_of_le (i1 x hx).2 (a6 z hz).1⟩, fun z m => a8 z (gr.gone z m), fun k z m => a9 (gr.heap k) z (gr.keep k z m), a10 ∘ gr.heap, Nat.le_trans gr.code a11⟩
      · rcases List.mem_cons.1 m with rfl | m
        · exact g
        · exact fun q => a3 z m (gr.gone z q)
      · rcases List.mem_cons.1 m with rfl | m
        · exact absurd (List.mem_cons_self) q
        · exact a4 z m fun c => q (List.mem_cons_of_mem _ c)
      · rcases List.mem_append.1 m with m | m
        · exact ⟨(i1 z m).1, Nat.lt_of_lt_of_le (i1 z m).2 a11⟩
        · exact ⟨Nat.le_trans gr.code (a6 z m).1, (a6 z m).2⟩
theorem round_end {now res : Int} {l T : Loop} {D rest : List Tm} {r new : List Nat} (a1 : T.ran = l.ran ++ r) (a2 : r.Sublist (l.ready ++ D.map (·.2))) (a3 : ∀ h ∈ r, h ∉ l.gone)
    (a4 : ∀ h ∈ l.ready ++ D.map (·.2), h ∉ r → h ∈ T.gone) (a5 : T.ready = new) (a6 : ∀ h ∈ new, l.code.length ≤ h) (a7 : new.Pairwise (· < ·)) (a9 : ∀ x ∈ rest, x ∈ T.heap)
    (d3 : D.Pairwise fun a b => a.1 ≤ b.1) (d4 : ∀ x ∈ D, x ∈ l.heap ∧ x.1 < now + res) (d5 : ∀ x ∈ rest, now + res ≤ x.1) (d6 : ∀ x ∈ l.heap, x.2 ∉ l.gone → x ∈ D ++ rest) : RoundAt now res l (T, D) := by
  unfold RoundAt; dsimp only
  have dr : T.ran.drop l.ran.length = r := by rw [a1]; simp
  rw [dr]
  refine ⟨by rw [a1]; simp, a2, a3, a4, d4, d3, fun x m q => ?_, fun h m => a6 h (a5 ▸ m), a5 ▸ a7⟩
  rcases List.mem_append.1 (d6 x m q) with m' | m'
  · exact ⟨fun _ => m', fun g => absurd (d4 x m').2 (by omega)⟩
  · exact ⟨fun g => absurd (d5 x m') (by omega), fun _ => a9 x m'⟩
theorem roundsKeepOrder : RoundsKeepOrder round := by
  intro prog now res l k
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := clean_spec k
  obtain ⟨d1, d2, d3, d4, d5⟩ := due_spec (e := now + res) (Nat.le_refl (clean l).heap.length) c1
  obtain ⟨r, new, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := turns_spec (prog := prog) (l := { clean l with ready := (clean l).ready ++ (due (now + res) (clean l).heap.length (clean l).heap).1.map (·.2), heap := (due (now + res) (clean l).heap.length (clean l).heap).2 })
    (todo := (clean l).ready ++ (due (now + res) (clean l).heap.length (clean l).heap).1.map (·.2)) (rest := []) (by simp)
  exact ⟨a10 d1, round_end (a1.trans (congrArg (· ++ r) c6)) (by rw [← c4]; exact a2) (by rw [← c5]; exact a3) (by rw [← c4]; exact a4) (a5.trans (List.nil_append _)) (by rw [← c7]; exact fun h m => (a6 h m).1) a7 (a9 d1) d3
    (fun x m => ⟨c2 x (d2.mem_iff.1 (List.mem_append_left _ m)), d4 x m⟩) d5 fun x m q => d2.mem_iff.2 (c3 x m q)⟩

/-! ### Equal times, and wrong rounds -/
/-- Four timers with the same time run in the order 0, 2, 1, 3 of the calls: the documentation leaves the order of equal times open, and it is not that of the calls. -/
def EqualTimesNoOrder : Prop := (round (fun _ => []) 5 1 (acts {} [.at_ 5 0, .at_ 5 0, .at_ 5 0, .at_ 5 0])).1.ran = [0, 2, 1, 3]
theorem equalTimesNoOrder : EqualTimesNoOrder := by unfold EqualTimesNoOrder; decide +kernel
theorem refuse {step} (prog now res) (l : Loop) (k : IsHeap early l.heap) (d : ¬RoundAt now res l (step prog now res l)) : ¬RoundsKeepOrder step := fun h => d (h prog now res l k).2
theorem heap_nil : IsHeap early ([] : List Tm) := fun c hc => by simp at hc
theorem heap_acts (a) : IsHeap early (acts {} a).heap := (acts_grows a {}).heap heap_nil
/-- 0 adds 1, and 1 does nothing. -/
def adds : Nat → List Act | 0 => [.soon 1] | _ => []
/-- The newest callback runs first. -/
theorem round_wrong1 : ¬RoundsKeepOrder (fun prog now res l => round prog now res { l with ready := l.ready.reverse }) := refuse adds 5 1 (acts {} [.soon 1, .soon 1]) (heap_acts _) (by decide +kernel)
/-- What a callback adds runs in the same round. -/
theorem round_wrong2 : ¬RoundsKeepOrder (fun prog now res l => let r := round prog now res l; ((round prog now res r.1).1, r.2)) := refuse adds 5 1 (acts {} [.soon 0]) (heap_acts _) (by decide +kernel)
/-- The resolution of the clock is left out: a timer that is over at now itself has to wait. -/
theorem round_wrong3 : ¬RoundsKeepOrder (fun prog now _ l => round prog now 0 l) := refuse adds 5 1 (acts {} [.at_ 5 1]) (heap_acts _) (by decide +kernel)
/-- A handle that was cancelled runs. -/
theorem round_wrong4 : ¬RoundsKeepOrder (fun prog now res l => round prog now res { l with gone := [] }) := refuse adds 5 1 (acts {} [.soon 1, .cancel 0]) (heap_acts _) (by decide +kernel)
/-- The timers that are over come in the order of the list, not of their times. -/
theorem round_wrong5 : ¬RoundsKeepOrder (fun prog now res l => let d := l.heap.filter fun x => x.1 < now + res; (turns prog (l.ready ++ d.map (·.2)).length { l with ready := l.ready ++ d.map (·.2), heap := [] }, d)) := refuse adds 9 1 (acts {} [.at_ 1 1, .at_ 3 1, .at_ 2 1, .at_ 4 1, .at_ 5 1, .at_ 2 1]) (heap_acts _) (by decide +kernel)
/-- Only the first timer that is over runs. -/
theorem round_wrong6 : ¬RoundsKeepOrder (fun prog now res l => let d := due (now + res) 1 l.heap; (turns prog (l.ready ++ d.1.map (·.2)).length { l with ready := l.ready ++ d.1.map (·.2), heap := d.2 }, d.1)) := refuse adds 9 1 (acts {} [.at_ 1 1, .at_ 3 1]) (heap_acts _) (by decide +kernel)
end PyLean.TextLibs.Aio.Rounds
