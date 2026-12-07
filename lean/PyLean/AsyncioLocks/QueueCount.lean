import PyLean.AsyncioLocks.SemConserve

/-!
# `QueueCount`: the queue size bound and `task_done`/`join` counting

The invariant `QInv` (per queue: `qsize() <= maxsize` when `maxsize > 0`,
`_unfinished_tasks >= 0`, and `_finished` set exactly when `_unfinished_tasks == 0`) depends on
four numbers per queue (`P`). Waking getters and putters, and `Event.wait` on `_finished`, keep
them (`PR`); `put_nowait`, `get_nowait`, `task_done` and `shutdown` change them and are checked
by hand. The drain loop of `shutdown(immediate=True)` is given fuel `qsize() + 1`, shown enough
because `_get` removes exactly one item for every queue kind (`heappop` included).
-/

namespace PyLean.AsyncioLocks

open PyLean.CoreLibs.Misc

/-! ### Heap lengths -/

section heap
variable {α : Type} [Inhabited α]

theorem siftdownLoopP_length (lt : LtP α) (x : α) (s : Nat) : ∀ fuel (arr : List α) pos,
    (siftdownLoopP lt x s fuel arr pos).1.length = arr.length
  | 0, _, _ => rfl
  | fuel + 1, arr, pos => by
    unfold siftdownLoopP
    dsimp only
    split
    · split
      · rfl
      · rw [siftdownLoopP_length]; simp
      · rfl
    · rfl

theorem siftdownP_length (lt : LtP α) (h : List α) (s pos : Nat) :
    (siftdownP lt h s pos).1.length = h.length := siftdownLoopP_length ..

theorem siftupLoopP_length (lt : LtP α) (e l : Nat) : ∀ fuel (arr : List α) pos,
    (siftupLoopP lt e l fuel arr pos).1.length = arr.length
  | 0, _, _ => rfl
  | fuel + 1, arr, pos => by
    unfold siftupLoopP
    dsimp only
    split
    · split
      · split
        · rfl
        · rw [siftupLoopP_length]; simp
        · rw [siftupLoopP_length]; simp
      · rw [siftupLoopP_length]; simp
    · rfl

theorem siftupP_length (lt : LtP α) (h : List α) (pos : Nat) :
    (siftupP lt h pos).1.length = h.length := by
  unfold siftupP
  dsimp only
  have := siftupLoopP_length lt h.length (h.length >>> 1) h.length h pos
  split
  · rename_i heq; rw [heq] at this; exact this
  · rename_i heq; rw [siftdownP_length]; rw [heq] at this; exact this

theorem heappushP_length (lt : LtP α) (h : List α) (x : α) :
    (heappushP lt h x).1.length = h.length + 1 := by
  unfold heappushP; dsimp only; rw [siftdownP_length]; simp

theorem heappopP_length (lt : LtP α) (h : List α) (hn : h ≠ []) :
    (heappopP lt h).1.length = h.length - 1 := by
  unfold heappopP
  have h0 : h.length ≠ 0 := by simpa using hn
  simp only [h0, ite_false]
  split
  · simp
  · split
    · rename_i heq; have := congrArg (fun p => p.1.length) heq
      simp only [siftupP_length] at this; simpa using this.symm
    · rename_i heq; have := congrArg (fun p => p.1.length) heq
      simp only [siftupP_length] at this; simpa using this.symm

end heap

/-! ### `_put` and `_get` -/

theorem qPutRaw_fields (x : QSt) (i : Int) :
    (qPutRaw x i).items.length = x.items.length + 1 ∧ (qPutRaw x i).maxsize = x.maxsize ∧
    (qPutRaw x i).unfinished = x.unfinished ∧ (qPutRaw x i).finished = x.finished ∧
    (qPutRaw x i).isShutdown = x.isShutdown := by
  unfold qPutRaw
  split
  · exact ⟨heappushP_length .., rfl, rfl, rfl, rfl⟩
  · exact ⟨by simp, rfl, rfl, rfl, rfl⟩

theorem qGetRaw_fields (x : QSt) (hn : x.items ≠ []) :
    (qGetRaw x).1.items.length = x.items.length - 1 ∧ (qGetRaw x).1.maxsize = x.maxsize ∧
    (qGetRaw x).1.unfinished = x.unfinished ∧ (qGetRaw x).1.finished = x.finished := by
  unfold qGetRaw
  split
  · exact ⟨by simp, rfl, rfl, rfl⟩
  · exact ⟨by simp, rfl, rfl, rfl⟩
  · exact ⟨heappopP_length _ _ hn, rfl, rfl, rfl⟩

/-! ### The invariant -/

/-- One queue's numbers: `qsize() <= maxsize` when bounded, `_unfinished_tasks >= 0`, and
`_finished` set exactly when `_unfinished_tasks == 0`. -/
def QOK (x : QSt) : Prop :=
  (x.maxsize > 0 → (x.items.length : Int) ≤ x.maxsize) ∧ 0 ≤ x.unfinished ∧
    (x.finished.value = true ↔ x.unfinished = 0)

def QInv (nQ : Nat) (w : World) : Prop := w.queues.length = nQ ∧ ∀ q < nQ, QOK (w.queue q)

/-- What `QOK` reads of a queue. -/
def QP (x : QSt) : Int × Nat × Int × Bool := (x.maxsize, x.items.length, x.unfinished, x.finished.value)

theorem QOK.ofP {x y : QSt} (h : QP y = QP x) (hx : QOK x) : QOK y := by
  simp only [QP, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold QOK; rw [h1, h2, h3, h4]; exact hx

/-- Every queue keeps its numbers. -/
def PR (w w' : World) : Prop := w'.queues.length = w.queues.length ∧ ∀ q, QP (w'.queue q) = QP (w.queue q)

theorem PR.pre : Pre PR :=
  ⟨fun _ => ⟨rfl, fun _ => rfl⟩, fun h1 h2 => ⟨h2.1.trans h1.1, fun q => (h2.2 q).trans (h1.2 q)⟩⟩

theorem QInv.ofPR {nQ : Nat} {w w' : World} (h : PR w w') (hi : QInv nQ w) : QInv nQ w' :=
  ⟨h.1.trans hi.1, fun q hq => (hi.2 q hq).ofP (h.2 q)⟩

theorem queue_set (w : World) (q q' : Nat) (x : QSt) :
    ({ w with queues := w.queues.set q x } : World).queue q' =
      if q = q' ∧ q < w.queues.length then x else w.queue q' := by
  show (w.queues.set q x).getD q' default = _
  rw [getD_set]; rfl

theorem pr_set (w : World) (q : Nat) (x : QSt) (h : QP x = QP (w.queue q)) :
    PR w { w with queues := w.queues.set q x } := by
  refine ⟨by simp, fun q' => ?_⟩
  rw [queue_set]
  split
  · rename_i hc; rw [← hc.1]; exact h
  · rfl

theorem pr_same (w w' : World) (h : w'.queues = w.queues) : PR w w' :=
  ⟨by rw [h], fun q => by simp [World.queue, h]⟩

theorem futSetResult_queues (f : Nat) (v : Val) (w : World) :
    (futSetResult f v w).1.queues = w.queues := by
  simp only [futSetResult, getFut_run, M.bind_run]
  split
  · rfl
  · rfl

theorem futCancel_queues (f : Nat) (w : World) : (futCancel f w).1.queues = w.queues := by
  rw [futCancel_run]; split
  · split <;> rfl
  · rfl

theorem pr_newFut (o : Owner) : Guar PR (newFut o) := ⟨fun w => pr_same w _ rfl⟩
theorem pr_futSetResult (f : Nat) (v : Val) : Guar PR (futSetResult f v) :=
  ⟨fun w => pr_same w _ (futSetResult_queues f v w)⟩
theorem pr_futCancel (f : Nat) : Guar PR (futCancel f) := ⟨fun w => pr_same w _ (futCancel_queues f w)⟩
theorem pr_awaitResume (f : Nat) (exc : Option Exc) : Guar PR (awaitResume f exc) :=
  ⟨fun w => by rw [awaitResume_state]; exact PR.pre.refl w⟩

/-- A read of queue `q` followed by code that, from the world it read, keeps `PR`. -/
theorem pr_getQ {β} {q : Nat} {k : QSt → M β} (h : ∀ w, PR w (k (w.queue q) w).1) :
    Guar PR (getQ q >>= k) := ⟨fun w => h w⟩

theorem pr_getFut (f : Nat) : Guar PR (getFut f) := Guar.read PR.pre _
theorem pr_getQ' (q : Nat) : Guar PR (getQ q) := Guar.read PR.pre _

macro "pr_tac" : tactic => `(tactic| repeat' (first
  | with_reducible apply_assumption
  | guar_step PR.pre
  | with_reducible exact Guar.read PR.pre _
  | with_reducible exact pr_newFut _ | with_reducible exact pr_getFut _
  | with_reducible exact pr_getQ' _
  | with_reducible exact pr_futSetResult _ _ | with_reducible exact pr_futCancel _
  | with_reducible exact pr_awaitResume _ _))

theorem pr_qWakeupLoop : ∀ L, Guar PR (qWakeupLoop L)
  | [] => by unfold qWakeupLoop; pr_tac
  | f :: fs => by have := pr_qWakeupLoop fs; unfold qWakeupLoop; pr_tac

theorem pr_qWakeupGetters (q : Nat) : Guar PR (qWakeupGetters q) := by
  unfold qWakeupGetters
  exact Guar.bind PR.pre (Guar.read PR.pre _) fun _ => Guar.bind PR.pre (pr_qWakeupLoop _) fun _ =>
    pr_getQ fun w => pr_set w q _ rfl

theorem pr_qWakeupPutters (q : Nat) : Guar PR (qWakeupPutters q) := by
  unfold qWakeupPutters
  exact Guar.bind PR.pre (Guar.read PR.pre _) fun _ => Guar.bind PR.pre (pr_qWakeupLoop _) fun _ =>
    pr_getQ fun w => pr_set w q _ rfl

theorem pr_qReleaseAll : ∀ L, Guar PR (qReleaseAll L)
  | [] => by unfold qReleaseAll; pr_tac
  | f :: fs => by have := pr_qReleaseAll fs; unfold qReleaseAll; pr_tac

theorem pr_qPutExcept (q f : Nat) (e : Exc) : Guar PR (qPutExcept q f e) := by
  have h3 := pr_qWakeupPutters q
  unfold qPutExcept
  refine Guar.bind PR.pre (Guar.discard (pr_futCancel f)) fun _ => pr_getQ fun w => ?_
  dsimp +zeta only
  cases dequeRemove (w.queue q).putters f with
  | ok ws => exact bind_at PR.pre w (pr_set w q _ rfl) fun _ => by pr_tac
  | error a => exact (show Guar PR _ by pr_tac).run w

theorem pr_qGetExcept (q f : Nat) (e : Exc) : Guar PR (qGetExcept q f e) := by
  have h3 := pr_qWakeupGetters q
  unfold qGetExcept
  refine Guar.bind PR.pre (Guar.discard (pr_futCancel f)) fun _ => pr_getQ fun w => ?_
  dsimp +zeta only
  cases dequeRemove (w.queue q).getters f with
  | ok ws => exact bind_at PR.pre w (pr_set w q _ rfl) fun _ => by pr_tac
  | error a => exact (show Guar PR _ by pr_tac).run w

/-! ### Changing one queue -/

theorem getQ_run (q : Nat) (w : World) : getQ q w = (w, .ok (w.queue q)) := rfl
theorem setQ_run (q : Nat) (x : QSt) (w : World) :
    setQ q x w = ({ w with queues := w.queues.set q x }, .ok ()) := rfl

def QOKP : Int × Nat × Int × Bool → Prop
  | (m, n, u, b) => (m > 0 → (n : Int) ≤ m) ∧ 0 ≤ u ∧ (b = true ↔ u = 0)

theorem QOK_iff (x : QSt) : QOK x ↔ QOKP (QP x) := Iff.rfl

theorem qinv_set {nQ : Nat} {w : World} (hi : QInv nQ w) {q : Nat} (hq : q < nQ) (x : QSt)
    (hx : QOK x) : QInv nQ { w with queues := w.queues.set q x } := by
  have hl : q < w.queues.length := hi.1 ▸ hq
  refine ⟨by simp [hi.1], fun q' hq' => ?_⟩
  rw [queue_set]
  split
  · exact hx
  · exact hi.2 q' hq'

theorem queue_set_self (w : World) (q : Nat) (hl : q < w.queues.length) (x : QSt) :
    ({ w with queues := w.queues.set q x } : World).queue q = x := by
  rw [queue_set, if_pos ⟨rfl, hl⟩]

def finT (x : QSt) : QSt := { x with finished := { x.finished with value := true } }

/-- `self._finished.set()` on queue `q` (`queues.py:237-238, :270-271`). -/
theorem evSetQ (q : Nat) (W : World) (hl : q < W.queues.length) :
    (evSet (.qfin q) W).2 = .ok () ∧ (evSet (.qfin q) W).1.queues.length = W.queues.length ∧
    ∀ q', QP ((evSet (.qfin q) W).1.queue q') =
      if q = q' then ((W.queue q).maxsize, (W.queue q).items.length, (W.queue q).unfinished, true)
      else QP (W.queue q') := by
  obtain ⟨h0, h1, h2⟩ := evSet_spec (.qfin q) W
  refine ⟨h0, ?_⟩
  cases hv : (W.queue q).finished.value
  · obtain ⟨_, sp, _⟩ := h2 hv
    have e : (evSet (.qfin q) W).1.queues = W.queues.set q (finT (W.queue q)) := sp.2.2.2.2
    refine ⟨by rw [e]; simp, fun q' => ?_⟩
    have : (evSet (.qfin q) W).1.queue q' =
        ({ W with queues := W.queues.set q (finT (W.queue q)) } : World).queue q' := by
      simp only [World.queue, e]
    rw [this, queue_set]
    by_cases h : q = q'
    · subst h; rw [if_pos ⟨rfl, hl⟩, if_pos rfl]; rfl
    · rw [if_neg (fun c => h c.1), if_neg h]
  · rw [h1 hv]
    refine ⟨rfl, fun q' => ?_⟩
    by_cases h : q = q'
    · subst h; rw [if_pos rfl]; simp only [QP, hv]
    · rw [if_neg h]

/-! ### `put_nowait`, `get_nowait`, `task_done` -/

theorem setEvQ_state (q : Nat) (x : EvSt) (W : World) :
    (setEv (.qfin q) x W).1 = { W with queues := W.queues.set q { W.queue q with finished := x } } := rfl

theorem not_full {x : QSt} (h : ¬x.full = true) (hm : x.maxsize > 0) : (x.items.length : Int) < x.maxsize := by
  unfold QSt.full at h
  rw [if_neg (by omega)] at h
  simpa using h

def setQW (w : World) (q : Nat) (x : QSt) : World := { w with queues := w.queues.set q x }

/-- Two writes of queue `q` in a row. -/
theorem qinv_set2 {nQ : Nat} {w : World} (hi : QInv nQ w) {q : Nat} (hq : q < nQ) (X : QSt)
    (g : QSt → QSt) (hY : QOK (g X)) :
    QInv nQ (setQW (setQW w q X) q (g ((setQW w q X).queue q))) := by
  have hl : q < w.queues.length := hi.1 ▸ hq
  have e : (setQW w q X).queue q = X := queue_set_self w q hl X
  rw [e]
  show QInv nQ { w with queues := (w.queues.set q X).set q (g X) }
  rw [List.set_set]
  exact qinv_set hi hq _ hY

theorem qPutNowait_inv {nQ q : Nat} (i : Int) {w : World} (hi : QInv nQ w) (hq : q < nQ) :
    QInv nQ (qPutNowait q i w).1 := by
  have hl : q < w.queues.length := hi.1 ▸ hq
  have hok := hi.2 q hq
  unfold qPutNowait
  simp only [M.bind_run, getQ_run]
  by_cases hs : (w.queue q).isShutdown = true
  · simp only [hs, ite_true, M.throw_run, M.bind_run]; exact hi
  by_cases hf : (w.queue q).full = true
  · simp only [hs, hf, ite_true, Bool.false_eq_true, ite_false, M.throw_run, M.bind_run, M.pure_run]
    exact hi
  simp only [hs, hf, Bool.false_eq_true, ite_false, M.pure_run, setQ_run]
  rw [M.bind_run, setQ_run]; dsimp only
  rw [M.bind_run, evClear_run]; dsimp only
  refine QInv.ofPR ((pr_qWakeupGetters q).run _) ?_
  rw [setEvQ_state]
  obtain ⟨f1, f2, f3, _, _⟩ := qPutRaw_fields (w.queue q) i
  refine qinv_set2 hi hq _ (fun Y => { Y with finished := { Y.finished with value := false } }) ⟨?_, ?_, ?_⟩
  · simp only [f1, f2]; intro hm; have := not_full hf hm; push_cast; omega
  · simp only [f3]; have := hok.2.1; omega
  · simp only [f3]; have := hok.2.1; constructor <;> intro h <;> first | cases h | omega

theorem qinv_guar {nQ : Nat} {α} {m : M α} (g : Guar PR m) {W : World} (h : QInv nQ W) :
    QInv nQ (m W).1 := QInv.ofPR (g.run W) h

theorem qGetNowait_inv {nQ q : Nat} {w : World} (hi : QInv nQ w) (hq : q < nQ) :
    QInv nQ (qGetNowait q w).1 := by
  have hok := hi.2 q hq
  unfold qGetNowait
  simp only [M.bind_run, getQ_run]
  by_cases he : (w.queue q).items.isEmpty = true
  · by_cases hs : (w.queue q).isShutdown = true
    · simp only [he, hs, ite_true, M.throw_run, M.bind_run]; exact hi
    · simp only [he, hs, ite_true, Bool.false_eq_true, ite_false, M.throw_run, M.bind_run, M.pure_run]
      exact hi
  · have hn : (w.queue q).items ≠ [] := by simpa using he
    simp only [he, Bool.false_eq_true, ite_false, M.pure_run]
    rw [M.bind_run, setQ_run]; dsimp only
    obtain ⟨f1, f2, f3, f4⟩ := qGetRaw_fields (w.queue q) hn
    refine qinv_guar (Guar.bind PR.pre (pr_qWakeupPutters q) fun _ => Guar.pure PR.pre _)
      (qinv_set hi hq _ ⟨?_, ?_, ?_⟩)
    · rw [f1, f2]; intro hm; have := hok.1 hm; omega
    · rw [f3]; exact hok.2.1
    · rw [f3, f4]; exact hok.2.2

theorem qTaskDone_inv {nQ q : Nat} {w : World} (hi : QInv nQ w) (hq : q < nQ) :
    QInv nQ (qTaskDone q w).1 := by
  have hok := hi.2 q hq
  have hl : q < w.queues.length := hi.1 ▸ hq
  unfold qTaskDone
  simp only [M.bind_run, getQ_run]
  by_cases hu : (w.queue q).unfinished ≤ 0
  · simp only [hu, decide_true, ite_true, M.throw_run, M.bind_run]; exact hi
  simp only [hu, decide_false, Bool.false_eq_true, ite_false, M.pure_run]
  rw [M.bind_run, setQ_run]; dsimp only
  have hfv : (w.queue q).finished.value = false := by
    cases e : (w.queue q).finished.value
    · rfl
    · have := hok.2.2.1 e; omega
  by_cases h0 : (w.queue q).unfinished - 1 = 0
  · rw [if_pos (by simpa using h0)]
    let W1 := setQW w q { w.queue q with unfinished := (w.queue q).unfinished - 1 }
    have hl1 : q < W1.queues.length := by simp [W1, setQW, hl]
    have hW1 : W1.queue q = { w.queue q with unfinished := (w.queue q).unfinished - 1 } :=
      queue_set_self w q hl _
    obtain ⟨_, e1, e2⟩ := evSetQ q W1 hl1
    show QInv nQ (evSet (.qfin q) W1).1
    refine ⟨by rw [e1]; simp [W1, setQW, hi.1], fun q' hq' => ?_⟩
    rw [QOK_iff, e2 q']
    split
    · rename_i hqq; subst hqq
      rw [hW1]; simp only [QOKP]
      exact ⟨hok.1, by omega, by simp [h0]⟩
    · have : W1.queue q' = w.queue q' := by
        show (setQW w q _).queue q' = _
        unfold setQW; rw [queue_set, if_neg (fun c => by simp_all)]
      rw [this]; exact hi.2 q' hq'
  · rw [if_neg (by simpa using h0), M.pure_run]
    refine qinv_set hi hq _ ⟨hok.1, by simp only; omega, ?_⟩
    simp only [hfv]
    constructor <;> intro h
    · cases h
    · exact absurd h h0

/-! ### `shutdown` -/

/-- A read of queue `q` and a write of it that keeps its numbers. -/
theorem pr_getQ_setQ_bind {β} {q : Nat} {k : QSt → QSt} {rest : Unit → M β}
    (hk : ∀ x, QP (k x) = QP x) (hr : ∀ u, Guar PR (rest u)) :
    Guar PR (getQ q >>= fun x => setQ q (k x) >>= rest) :=
  ⟨fun w => by
    show PR w ((setQ q (k (w.queue q)) >>= rest) w).1
    exact bind_at PR.pre w (pr_set w q _ (hk _)) hr⟩

macro "pr_tac2" : tactic => `(tactic| repeat' (first
  | with_reducible apply_assumption
  | (apply pr_getQ_setQ_bind; intro; rfl)
  | guar_step PR.pre
  | with_reducible exact Guar.read PR.pre _
  | with_reducible exact pr_newFut _ | with_reducible exact pr_getFut _
  | with_reducible exact pr_getQ' _
  | with_reducible exact pr_futSetResult _ _ | with_reducible exact pr_futCancel _
  | with_reducible exact pr_awaitResume _ _))

/-- During the drain: `_finished` set still implies no unfinished task. -/
def QOK' (x : QSt) : Prop :=
  (x.maxsize > 0 → (x.items.length : Int) ≤ x.maxsize) ∧ 0 ≤ x.unfinished ∧
    (x.finished.value = true → x.unfinished = 0)

theorem qDrain_spec (q : Nat) : ∀ n (w : World), q < w.queues.length →
    (w.queue q).items.length < n → QOK' (w.queue q) →
    (qDrain q n w).2 = .ok () ∧ (qDrain q n w).1.queues.length = w.queues.length ∧
    (∀ q', q' ≠ q → (qDrain q n w).1.queue q' = w.queue q') ∧ QOK' ((qDrain q n w).1.queue q) ∧
    ((qDrain q n w).1.queue q).items = []
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, w, hl, hn, hok => by
    unfold qDrain
    simp only [M.bind_run, getQ_run]
    by_cases he : (w.queue q).items.isEmpty = true
    · simp only [he, Bool.not_true, Bool.false_eq_true, ite_false, M.pure_run]
      refine ⟨?_, ?_, ?_, hok, by simpa using he⟩ <;> simp
    · have hne : (w.queue q).items ≠ [] := by simpa using he
      simp only [he, Bool.not_false, ite_true]
      rw [M.bind_run, setQ_run]; dsimp only
      obtain ⟨f1, f2, f3, f4⟩ := qGetRaw_fields (w.queue q) hne
      let y := (qGetRaw (w.queue q)).1
      let z : QSt := if y.unfinished > 0 then { y with unfinished := y.unfinished - 1 } else y
      have hz : QOK' z ∧ z.items.length = (w.queue q).items.length - 1 := by
        by_cases hu : y.unfinished > 0
        · have ez : z = { y with unfinished := y.unfinished - 1 } := if_pos hu
          rw [ez]
          refine ⟨⟨?_, ?_, ?_⟩, f1⟩
          · simp only; rw [f1, f2]; intro hm; have := hok.1 hm; omega
          · simp only; omega
          · simp only; rw [f4, f3]; intro hv; have := hok.2.2 hv; rw [f3] at hu; omega
        · have ez : z = y := if_neg hu
          rw [ez]
          refine ⟨⟨?_, ?_, ?_⟩, f1⟩
          · rw [f1, f2]; intro hm; have := hok.1 hm; omega
          · rw [f3]; exact hok.2.1
          · rw [f4, f3]; exact hok.2.2
      have hl1 : q < (setQW w q z).queues.length := by simp [setQW, hl]
      have hq1 : (setQW w q z).queue q = z := queue_set_self w q hl z
      have hpos : 0 < (w.queue q).items.length := List.length_pos_iff.2 hne
      obtain ⟨r1, r2, r3, r4, r5⟩ := qDrain_spec q n (setQW w q z) hl1 (by rw [hq1, hz.2]; omega)
        (by rw [hq1]; exact hz.1)
      have hlen : (setQW w q z).queues.length = w.queues.length := by simp [setQW]
      have hoth : ∀ q', q' ≠ q → (setQW w q z).queue q' = w.queue q' := fun q' hq' => by
        unfold setQW; rw [queue_set, if_neg (fun c => hq' c.1.symm)]
      exact ⟨r1, r2.trans hlen, fun q' hq' => (r3 q' hq').trans (hoth q' hq'), r4, r5⟩

/-- The end of `Queue.shutdown` (`queues.py:273-280`), as written there. -/
def qShutTail (q : Nat) : M Unit := do
  let gs := (← getQ q).getters
  let x ← getQ q
  setQ q { x with getters := [] }
  qReleaseAll gs
  let ps := (← getQ q).putters
  let x ← getQ q
  setQ q { x with putters := [] }
  qReleaseAll ps

theorem pr_qShutTail (q : Nat) : Guar PR (qShutTail q) := by
  have hRA := pr_qReleaseAll
  unfold qShutTail; pr_tac2

theorem setQ_run' (q : Nat) (x : QSt) (w : World) : setQ q x w = (setQW w q x, .ok ()) := rfl

theorem qShutdown_inv {nQ q : Nat} (imm : Bool) {w : World} (hi : QInv nQ w) (hq : q < nQ) :
    QInv nQ (qShutdown q imm w).1 := by
  have hok := hi.2 q hq
  have hl : q < w.queues.length := hi.1 ▸ hq
  have hRA := pr_qReleaseAll
  have hW1 : QInv nQ (setQW w q { w.queue q with isShutdown := true }) := qinv_set hi hq _ hok
  unfold qShutdown
  rw [M.bind_run, getQ_run]; dsimp only
  rw [M.bind_run, setQ_run']; dsimp only
  have hl1 : q < (setQW w q { w.queue q with isShutdown := true }).queues.length := by simp [setQW, hl]
  have hX : (setQW w q { w.queue q with isShutdown := true }).queue q = { w.queue q with isShutdown := true } :=
    queue_set_self w q hl _
  generalize setQW w q { w.queue q with isShutdown := true } = W1 at hW1 hl1 hX
  cases imm
  · simp only [Bool.false_eq_true, ite_false]
    exact qinv_guar (m := qShutTail q) (pr_qShutTail q) hW1
  · simp only [ite_true]
    have hok1 := hW1.2 q hq
    obtain ⟨d1, d2, d3, d4, _⟩ := qDrain_spec q ((w.queue q).items.length + 1) W1 hl1
      (by rw [hX]; exact Nat.lt_succ_self _) ⟨hok1.1, hok1.2.1, fun h => hok1.2.2.1 h⟩
    rw [M.bind_run]
    rcases e : qDrain q ((w.queue q).items.length + 1) W1 with ⟨W2, r⟩
    rw [e] at d1 d2 d3 d4
    simp only at d1 d2 d3 d4
    subst d1
    dsimp only
    rw [M.bind_run, getQ_run]; dsimp only
    have hl2 : q < W2.queues.length := by rw [d2]; exact hl1
    have hoth : ∀ q' < nQ, q' ≠ q → QOK (W2.queue q') := fun q' hq' hne => by
      rw [d3 q' hne]; exact hW1.2 q' hq'
    by_cases h0 : (W2.queue q).unfinished = 0
    · rw [if_pos (by simpa using h0), M.bind_run]
      obtain ⟨s0, s1, s2⟩ := evSetQ q W2 hl2
      rcases e2 : evSet (.qfin q) W2 with ⟨W3, r3⟩
      rw [e2] at s0 s1 s2
      simp only at s0 s1 s2
      subst s0
      dsimp only
      refine qinv_guar (m := qShutTail q) (pr_qShutTail q) ⟨by rw [s1, d2]; exact hW1.1, fun q' hq' => ?_⟩
      rw [QOK_iff, s2 q']
      split
      · rename_i hqq; subst hqq
        simp only [QOKP]
        exact ⟨d4.1, d4.2.1, by simp [h0]⟩
      · exact hoth q' hq' (Ne.symm ‹_›)
    · rw [if_neg (by simpa using h0)]
      refine qinv_guar (m := qShutTail q) (pr_qShutTail q) ⟨by rw [d2]; exact hW1.1, fun q' hq' => ?_⟩
      by_cases hqq : q' = q
      · subst hqq
        refine ⟨d4.1, d4.2.1, ?_⟩
        constructor
        · intro h; exact absurd (d4.2.2 h) h0
        · intro h; exact absurd h h0
      · exact hoth q' hq' hqq

/-! ### `join`, `put`, `get` -/

theorem pr_of_queues {w W : World} {q : Nat} {X : QSt} (h : W.queues = w.queues.set q X)
    (hX : QP X = QP (w.queue q)) : PR w W := by
  show PR w { w with queues := W.queues }
  rw [h]; exact pr_set w q X hX

theorem pr_evWait0 (q : Nat) : Guar PR (evWait0 (.qfin q)) := ⟨fun w => by
  rw [evWait0_run]
  split
  · exact PR.pre.refl w
  · exact pr_of_queues (q := q) rfl rfl⟩

theorem pr_evWaitResume (q f : Nat) (exc : Option Exc) : Guar PR (evWaitResume (.qfin q) f exc) :=
  ⟨fun w => by
    rw [evWaitResume_state]
    split
    · exact pr_of_queues (q := q) rfl rfl
    · exact PR.pre.refl w⟩

theorem bind_pure_fst {α β} (m : M α) (b : α → β) (w : World) :
    ((m >>= fun a => pure (b a)) w).1 = (m w).1 := by
  rw [M.bind_run]; rcases m w with ⟨w', r⟩; cases r <;> rfl

theorem qPutLoop_inv {nQ q : Nat} (i : Int) {w : World} (hi : QInv nQ w) (hq : q < nQ) :
    QInv nQ (qPutLoop q i w).1 := by
  unfold qPutLoop
  rw [M.bind_run, getQ_run]; dsimp only
  by_cases hf : (w.queue q).full = true
  · rw [if_pos hf]; exact qinv_guar (by pr_tac2) hi
  · rw [if_neg hf, bind_pure_fst]; exact qPutNowait_inv i hi hq

theorem qGetLoop_inv {nQ q : Nat} {w : World} (hi : QInv nQ w) (hq : q < nQ) :
    QInv nQ (qGetLoop q w).1 := by
  unfold qGetLoop
  rw [M.bind_run, getQ_run]; dsimp only
  by_cases hf : (w.queue q).items.isEmpty = true
  · rw [if_pos hf]; exact qinv_guar (by pr_tac2) hi
  · rw [if_neg hf, bind_pure_fst]; exact qGetNowait_inv hi hq

/-- The future `put`/`get` waits on is fresh: pending, with no callbacks. -/
theorem fresh_fut (w : World) (o : Owner) (X : List QSt) :
    ({ w with futs := w.futs ++ [{ owner := o }], queues := X } : World).fut w.futs.length = { owner := o } := by
  show (w.futs ++ _).getD _ default = _
  rw [fut_append, if_neg (Nat.lt_irrefl _), if_pos rfl]

theorem qPutLoop_wait (q : Nat) (i : Int) (w : World) (f : Nat)
    (h : (qPutLoop q i w).2 = .ok (some f)) :
    ((qPutLoop q i w).1.fut f).st = .pending ∧ ((qPutLoop q i w).1.fut f).cbs = [] := by
  unfold qPutLoop at h ⊢
  rw [M.bind_run, getQ_run] at h ⊢; dsimp only at h ⊢
  by_cases hf : (w.queue q).full = true
  · rw [if_pos hf] at h ⊢
    by_cases hs : (w.queue q).isShutdown = true
    · simp [hs] at h
    · simp only [hs, Bool.false_eq_true, ite_false, M.bind_run, M.pure_run] at h ⊢
      simp only [newFut_run, getQ_run, setQ_run] at h ⊢
      cases h
      show ((w.futs ++ [({ owner := .qput q } : Fut)]).getD w.futs.length default).st = _ ∧
        ((w.futs ++ [({ owner := .qput q } : Fut)]).getD w.futs.length default).cbs = _
      rw [fut_append, if_neg (Nat.lt_irrefl _), if_pos rfl]; exact ⟨rfl, rfl⟩
  · rw [if_neg hf] at h
    rw [M.bind_run] at h
    rcases e : qPutNowait q i w with ⟨w', r⟩
    rw [e] at h
    cases r <;> simp at h

theorem qGetLoop_wait (q : Nat) (w : World) (f : Nat)
    (h : (qGetLoop q w).2 = .ok (.inl f)) :
    ((qGetLoop q w).1.fut f).st = .pending ∧ ((qGetLoop q w).1.fut f).cbs = [] := by
  unfold qGetLoop at h ⊢
  rw [M.bind_run, getQ_run] at h ⊢; dsimp only at h ⊢
  by_cases hf : (w.queue q).items.isEmpty = true
  · rw [if_pos hf] at h ⊢
    by_cases hs : (w.queue q).isShutdown = true
    · simp [hs, hf] at h
    · simp only [hs, hf, Bool.and_true, Bool.false_eq_true, ite_false, M.bind_run, M.pure_run] at h ⊢
      simp only [newFut_run, getQ_run, setQ_run] at h ⊢
      cases h
      show ((w.futs ++ [({ owner := .qget q } : Fut)]).getD w.futs.length default).st = _ ∧
        ((w.futs ++ [({ owner := .qget q } : Fut)]).getD w.futs.length default).cbs = _
      rw [fut_append, if_neg (Nat.lt_irrefl _), if_pos rfl]; exact ⟨rfl, rfl⟩
  · rw [if_neg hf] at h
    rw [M.bind_run] at h
    rcases e : qGetNowait q w with ⟨w', r⟩
    rw [e] at h
    cases r <;> simp at h

/-! ### The loop's bookkeeping -/

section runR
variable (T : Nat)

theorem runR_qWakeupLoop : ∀ L, Guar (RunR T) (qWakeupLoop L)
  | [] => by unfold qWakeupLoop; runR_tac T
  | f :: fs => by have := runR_qWakeupLoop fs; unfold qWakeupLoop; runR_tac T
theorem runR_qWakeupGetters (q : Nat) : Guar (RunR T) (qWakeupGetters q) := by
  have := runR_qWakeupLoop T; unfold qWakeupGetters; runR_tac T
theorem runR_qWakeupPutters (q : Nat) : Guar (RunR T) (qWakeupPutters q) := by
  have := runR_qWakeupLoop T; unfold qWakeupPutters; runR_tac T
theorem runR_qReleaseAll : ∀ L, Guar (RunR T) (qReleaseAll L)
  | [] => by unfold qReleaseAll; runR_tac T
  | f :: fs => by have := runR_qReleaseAll fs; unfold qReleaseAll; runR_tac T
theorem runR_qPutNowait (q : Nat) (i : Int) : Guar (RunR T) (qPutNowait q i) := by
  have := runR_qWakeupGetters T q; have := runR_evClear T (.qfin q)
  unfold qPutNowait; runR_tac T
theorem runR_qGetNowait (q : Nat) : Guar (RunR T) (qGetNowait q) := by
  have := runR_qWakeupPutters T q; unfold qGetNowait; runR_tac T
theorem runR_qPutLoop (q : Nat) (i : Int) : Guar (RunR T) (qPutLoop q i) := by
  have := runR_qPutNowait T q i; unfold qPutLoop; runR_tac T
theorem runR_qGetLoop (q : Nat) : Guar (RunR T) (qGetLoop q) := by
  have := runR_qGetNowait T q; unfold qGetLoop; runR_tac T
theorem runR_qPutExcept (q f : Nat) (e : Exc) : Guar (RunR T) (qPutExcept q f e) := by
  have := runR_qWakeupPutters T q; unfold qPutExcept; runR_tac T
theorem runR_qGetExcept (q f : Nat) (e : Exc) : Guar (RunR T) (qGetExcept q f e) := by
  have := runR_qWakeupGetters T q; unfold qGetExcept; runR_tac T
theorem runR_qTaskDone (q : Nat) : Guar (RunR T) (qTaskDone q) := by
  have := runR_evSet T (.qfin q); unfold qTaskDone; runR_tac T
theorem runR_qDrain (q : Nat) : ∀ n, Guar (RunR T) (qDrain q n)
  | 0 => by unfold qDrain; runR_tac T
  | n + 1 => by
    have ih := runR_qDrain q n
    unfold qDrain
    refine Guar.bind (RunR.pre T) (runR_getQ T q) fun x => ?_
    dsimp only
    split
    · split <;> exact Guar.bind (RunR.pre T) (runR_setQ T q _) fun _ => ih
    · exact Guar.pure (RunR.pre T) _
theorem runR_qShutdown (q : Nat) (imm : Bool) : Guar (RunR T) (qShutdown q imm) := by
  have := runR_qDrain T q; have := runR_evSet T (.qfin q); have := runR_qReleaseAll T
  unfold qShutdown; runR_tac T
theorem runR_qJoinStart (q : Nat) : Guar (RunR T) (qJoinStart q) := by
  have := runR_evWait0 T (.qfin q); unfold qJoinStart; runR_tac T

end runR

/-! ### The step lemma's hypotheses -/

def QFrame (nQ : Nat) : Frame → Prop
  | .start | .sleep0 | .finished => True
  | .evWait (.qfin q) _ => q < nQ
  | .qPut q _ _ | .qGet q _ => q < nQ
  | _ => False

theorem Robust.qInv (nQ : Nat) : Robust (QInv nQ) :=
  fun w w' h _ hp => QInv.ofPR (pr_same w w' hp.2.2.2.2) h

section good
variable {nQ T : Nat}

theorem good_bare {α} (m : M α) (w : World)
    (h : Run T (m w).1 ∧ Shape (QueueOp nQ) (QFrame nQ) (m w).1 ∧ QInv nQ (m w).1) :
    Good (QInv nQ) (QueueOp nQ) (QFrame nQ) T ((m >>= fun _ => pure Susp.bare) w) := by
  simp only [M.bind_run]; rcases e : m w with ⟨w', r⟩; rw [e] at h; cases r <;> exact ⟨h.1, h.2.1, h.2.2, trivial⟩

theorem qPut_good (q : Nat) (x : Int) (w : World) (hq : q < nQ) (h : Run T w)
    (hs : Shape (QueueOp nQ) (QFrame nQ) w) (hi : QInv nQ w) :
    Good (QInv nQ) (QueueOp nQ) (QFrame nQ) T ((qPutLoop q x >>= fun r => match r with
      | none => pure (Susp.ret .none)
      | some f => pure (Susp.wait f (.qPut q f x))) w) := by
  have hR := (runR_qPutLoop T q x).run w
  have hI := qPutLoop_inv x hi hq
  have hW := qPutLoop_wait q x w
  rw [M.bind_run]
  rcases e : qPutLoop q x w with ⟨w', r⟩
  rw [e] at hR hI hW
  cases r with
  | error => exact ⟨hR.1 h, hs.same hR.2, hI, trivial⟩
  | ok a =>
    cases a with
    | none => exact ⟨hR.1 h, hs.same hR.2, hI, trivial⟩
    | some f =>
      obtain ⟨h1, h2⟩ := hW f rfl
      exact ⟨hR.1 h, hs.same hR.2, hI, hq, rfl, h1, h2⟩

theorem qGet_good (q : Nat) (w : World) (hq : q < nQ) (h : Run T w)
    (hs : Shape (QueueOp nQ) (QFrame nQ) w) (hi : QInv nQ w) :
    Good (QInv nQ) (QueueOp nQ) (QFrame nQ) T ((qGetLoop q >>= fun r => match r with
      | .inr v => pure (Susp.ret (.int v))
      | .inl f => pure (Susp.wait f (.qGet q f))) w) := by
  have hR := (runR_qGetLoop T q).run w
  have hI := qGetLoop_inv hi hq
  have hW := qGetLoop_wait q w
  rw [M.bind_run]
  rcases e : qGetLoop q w with ⟨w', r⟩
  rw [e] at hR hI hW
  cases r with
  | error => exact ⟨hR.1 h, hs.same hR.2, hI, trivial⟩
  | ok a =>
    cases a with
    | inr v => exact ⟨hR.1 h, hs.same hR.2, hI, trivial⟩
    | inl f =>
      obtain ⟨h1, h2⟩ := hW f rfl
      exact ⟨hR.1 h, hs.same hR.2, hI, hq, rfl, h1, h2⟩

theorem qJoin_good (q : Nat) (w : World) (hq : q < nQ) (h : Run T w)
    (hs : Shape (QueueOp nQ) (QFrame nQ) w) (hi : QInv nQ w) :
    Good (QInv nQ) (QueueOp nQ) (QFrame nQ) T (qJoinStart q w) := by
  have hR := (runR_qJoinStart T q).run w
  have hI : QInv nQ (qJoinStart q w).1 := by
    have := pr_evWait0 q
    exact qinv_guar (by unfold qJoinStart; pr_tac2) hi
  refine ⟨hR.1 h, hs.same hR.2, hI, ?_⟩
  unfold qJoinStart
  rw [M.bind_run, getQ_run]; dsimp only
  split
  · rw [M.bind_run, evWait0_run]
    by_cases hv : (w.evr (.qfin q)).value = true
    · rw [if_pos hv]; trivial
    · rw [if_neg hv]
      dsimp only
      have hf : ∀ X : EvSt, ((setEv (.qfin q) X { w with futs := w.futs ++ [{ owner := .ev (.qfin q) }] }).1).fut
          w.futs.length = { owner := .ev (.qfin q) } := by
        intro X
        show (w.futs ++ _).getD _ default = _
        rw [fut_append, if_neg (Nat.lt_irrefl _), if_pos rfl]
      exact ⟨hq, rfl, congrArg Fut.st (hf _), congrArg Fut.cbs (hf _)⟩
  · trivial

end good

theorem qOpOK (nQ : Nat) : OpOK (QInv nQ) (QueueOp nQ) (QFrame nQ) := by
  intro T op w hA h hs hi
  cases op with
  | qPut q x => exact qPut_good q x w hA h hs hi
  | qGet q => exact qGet_good q w hA h hs hi
  | qPutNw q x =>
    exact op_ret_good (qPutNowait q x) (fun _ => .none) w ((runR_qPutNowait T q x).run w) h hs
      (qPutNowait_inv x hi hA)
  | qGetNw q =>
    exact op_ret_good (qGetNowait q) (fun v => .int v) w ((runR_qGetNowait T q).run w) h hs
      (qGetNowait_inv hi hA)
  | qDone q =>
    exact op_ret_good (qTaskDone q) (fun _ => .none) w ((runR_qTaskDone T q).run w) h hs
      (qTaskDone_inv hi hA)
  | qJoin q => exact qJoin_good q w hA h hs hi
  | qShutdown q imm =>
    exact op_ret_good (qShutdown q imm) (fun _ => .none) w ((runR_qShutdown T q imm).run w) h hs
      (qShutdown_inv imm hi hA)
  | qSize q =>
    exact op_ret_good (getQ q) (fun x => .int x.items.length) w ((runR_getQ T q).run w) h hs hi
  | qFull q =>
    exact op_ret_good (getQ q) (fun x => .bool x.full) w ((runR_getQ T q).run w) h hs hi
  | qEmpty q =>
    exact op_ret_good (getQ q) (fun x => .bool x.items.isEmpty) w ((runR_getQ T q).run w) h hs hi
  | sleep0 => exact ⟨h, hs, hi, trivial⟩
  | cancel j =>
    exact bind_ret_good (taskCancel j) (fun b => .bool b) w
      (taskCancel_good (Robust.qInv nQ) j h hs hi)
  | _ => exact absurd hA id

theorem qFrameOK (nQ : Nat) : FrameOK (QInv nQ) (QueueOp nQ) (QFrame nQ) := by
  intro T fr exc w hF hne hexc hd h hs hi
  match fr, hF with
  | .start, _ => exact absurd rfl hne
  | .sleep0, _ =>
    cases exc
    · exact ⟨h, hs, hi, trivial⟩
    · exact ⟨h, hs, hi, trivial⟩
  | .finished, _ => exact ⟨h, hs, hi, trivial⟩
  | .evWait (.qfin q) f, hq =>
    exact op_ret_good (evWaitResume (.qfin q) f exc) (fun _ => .none) w
      ((runR_evWaitResume T _ f exc).run w) h hs (qinv_guar (pr_evWaitResume q f exc) hi)
  | .qPut q f x, hq =>
    show Good _ _ _ T ((capture (awaitResume f exc) >>= fun r => match r with
      | .error e => qPutExcept q f e >>= fun _ => pure Susp.bare
      | .ok _ => qPutLoop q x >>= fun r => match r with
        | none => pure (Susp.ret .none)
        | some g => pure (Susp.wait g (.qPut q g x))) w)
    rw [M.bind_run, capture_run, awaitResume_state]
    cases (awaitResume f exc w).2 with
    | error e =>
      exact good_bare _ w ⟨((runR_qPutExcept T q f e).run w).1 h, hs.same ((runR_qPutExcept T q f e).run w).2,
        qinv_guar (pr_qPutExcept q f e) hi⟩
    | ok _ => exact qPut_good q x w hq h hs hi
  | .qGet q f, hq =>
    show Good _ _ _ T ((capture (awaitResume f exc) >>= fun r => match r with
      | .error e => qGetExcept q f e >>= fun _ => pure Susp.bare
      | .ok _ => qGetLoop q >>= fun r => match r with
        | .inr v => pure (Susp.ret (.int v))
        | .inl g => pure (Susp.wait g (.qGet q g))) w)
    rw [M.bind_run, capture_run, awaitResume_state]
    cases (awaitResume f exc w).2 with
    | error e =>
      exact good_bare _ w ⟨((runR_qGetExcept T q f e).run w).1 h, hs.same ((runR_qGetExcept T q f e).run w).2,
        qinv_guar (pr_qGetExcept q f e) hi⟩
    | ok _ => exact qGet_good q w hq h hs hi

theorem init_qInv (progs : List (List Op)) (qs : List (QKind × Int)) :
    QInv qs.length (initWorld progs 0 0 [] [] qs) := by
  refine ⟨by simp [initWorld], fun q hq => ?_⟩
  have : (initWorld progs 0 0 [] [] qs).queue q = { kind := qs[q].1, maxsize := qs[q].2 } := by
    show (qs.map fun (k, m) => ({ kind := k, maxsize := m } : QSt)).getD q default = _
    simp [List.getD_eq_getElem?_getD, hq]
  rw [this]
  refine ⟨fun hm => by simp at hm ⊢; omega, Int.le_refl _, by simp⟩

theorem queueCount_inv {progs : List (List Op)} {qs : List (QKind × Int)} {w : World}
    (hp : ∀ p ∈ progs, ∀ op ∈ p, QueueOp qs.length op) (hr : Reach (initWorld progs 0 0 [] [] qs) w) :
    QInv qs.length w :=
  (reach_pres (Robust.qInv qs.length) (qOpOK qs.length) (qFrameOK qs.length) trivial trivial trivial
    hp (init_qInv progs qs) hr).2.2

/-! ### Results of the queue methods -/

theorem bind_snd_ok {α β} {m : M α} {k : α → M β} {w : World} {a : α} (h : (m w).2 = .ok a) :
    (m >>= k) w = k a (m w).1 := by
  rw [M.bind_run]; rcases e : m w with ⟨w', r⟩; rw [e] at h; cases r with
  | ok b => cases h; rfl
  | error => cases h

theorem qWakeupLoop_ok : ∀ L (w : World), ∃ r, (qWakeupLoop L w).2 = .ok r
  | [], _ => ⟨[], rfl⟩
  | f :: fs, w => by
    unfold qWakeupLoop
    rw [M.bind_run, getFut_run]; dsimp only
    by_cases hp : (w.fut f).st = .pending
    · have hd : (!(w.fut f).done) = true := by simp [hp]
      rw [if_pos hd, bind_snd_ok (futSetResult_pending f .none w hp).1]
      exact ⟨fs, rfl⟩
    · have hd : (!(w.fut f).done) = false := by simp [hp]
      rw [if_neg (by rw [hd]; decide)]
      exact qWakeupLoop_ok fs w

theorem qReleaseAll_ok : ∀ L (w : World), (qReleaseAll L w).2 = .ok ()
  | [], _ => rfl
  | f :: fs, w => by
    unfold qReleaseAll
    rw [M.bind_run, getFut_run]; dsimp only
    by_cases hp : (w.fut f).st = .pending
    · have hd : (!(w.fut f).done) = true := by simp [hp]
      rw [if_pos hd, bind_snd_ok (futSetResult_pending f .none w hp).1]
      exact qReleaseAll_ok fs _
    · have hd : (!(w.fut f).done) = false := by simp [hp]
      rw [if_neg (by rw [hd]; decide)]
      exact qReleaseAll_ok fs w

theorem qWakeupGetters_ok (q : Nat) (w : World) : (qWakeupGetters q w).2 = .ok () := by
  unfold qWakeupGetters
  rw [M.bind_run, getQ_run]; dsimp only
  obtain ⟨r, hr⟩ := qWakeupLoop_ok (w.queue q).getters w
  rw [bind_snd_ok hr]; rfl

theorem qWakeupPutters_ok (q : Nat) (w : World) : (qWakeupPutters q w).2 = .ok () := by
  unfold qWakeupPutters
  rw [M.bind_run, getQ_run]; dsimp only
  obtain ⟨r, hr⟩ := qWakeupLoop_ok (w.queue q).putters w
  rw [bind_snd_ok hr]; rfl

theorem qShutTail_ok (q : Nat) (w : World) : (qShutTail q w).2 = .ok () := by
  unfold qShutTail
  simp only [M.bind_run, getQ_run, setQ_run]
  split
  · exact qReleaseAll_ok _ _
  · rename_i heq; have := congrArg Prod.snd heq; rw [qReleaseAll_ok] at this; cases this

theorem qPutNowait_shut (q : Nat) (i : Int) (w : World) (hs : (w.queue q).isShutdown = true) :
    qPutNowait q i w = (w, .error .queueShutDown) := by
  unfold qPutNowait; simp only [M.bind_run, getQ_run, hs, ite_true, M.throw_run]

theorem qPutNowait_full (q : Nat) (i : Int) (w : World) (hs : (w.queue q).isShutdown = false)
    (hf : (w.queue q).full = true) : qPutNowait q i w = (w, .error .queueFull) := by
  unfold qPutNowait
  simp only [M.bind_run, getQ_run, hs, hf, Bool.false_eq_true, ite_true, ite_false, M.throw_run, M.pure_run]

theorem qPutNowait_spec (q : Nat) (i : Int) (w : World) (hl : q < w.queues.length)
    (hs : (w.queue q).isShutdown = false) (hf : (w.queue q).full = false) :
    (qPutNowait q i w).2 = .ok () ∧ QP ((qPutNowait q i w).1.queue q) =
      ((w.queue q).maxsize, (w.queue q).items.length + 1, (w.queue q).unfinished + 1, false) := by
  unfold qPutNowait
  simp only [M.bind_run, getQ_run, hs, hf, Bool.false_eq_true, ite_false, M.pure_run]
  rw [setQ_run]; dsimp only
  rw [evClear_run]; dsimp only
  refine ⟨qWakeupGetters_ok q _, ?_⟩
  rw [((pr_qWakeupGetters q).run _).2 q, setEvQ_state]
  obtain ⟨f1, f2, f3, _, _⟩ := qPutRaw_fields (w.queue q) i
  simp only [World.queue] at f1 f2 f3 hl ⊢
  simp only [getD_set, List.length_set, hl, and_self, ite_true, QP, f1, f2, f3]

theorem qGetNowait_empty (q : Nat) (w : World) (he : (w.queue q).items = []) :
    qGetNowait q w = (w, .error (if (w.queue q).isShutdown then .queueShutDown else .queueEmpty)) := by
  unfold qGetNowait
  cases hs : (w.queue q).isShutdown <;>
    simp only [M.bind_run, getQ_run, he, hs, List.isEmpty_nil, ite_true, Bool.false_eq_true, ite_false,
      M.throw_run, M.pure_run]

theorem qGetNowait_cons (q : Nat) (w : World) (hl : q < w.queues.length) (a : Int) (t : List Int)
    (he : (w.queue q).items = a :: t) :
    ((qGetNowait q w).1.queue q).items.length = t.length ∧
    ((w.queue q).kind = .fifo → (qGetNowait q w).2 = .ok a) := by
  have hn : (w.queue q).items ≠ [] := by rw [he]; simp
  obtain ⟨f1, _, _, _⟩ := qGetRaw_fields (w.queue q) hn
  unfold qGetNowait
  simp only [M.bind_run, getQ_run, he, List.isEmpty_cons, Bool.false_eq_true, ite_false, M.pure_run]
  rw [setQ_run']; dsimp only
  have hP := ((pr_qWakeupPutters q).run (setQW w q (qGetRaw (w.queue q)).1)).2 q
  have hok := qWakeupPutters_ok q (setQW w q (qGetRaw (w.queue q)).1)
  rcases e : qWakeupPutters q (setQW w q (qGetRaw (w.queue q)).1) with ⟨W2, r⟩
  rw [e] at hP hok
  simp only at hok
  subst hok
  dsimp only
  refine ⟨?_, fun hk => ?_⟩
  · have := congrArg (fun p : Int × Nat × Int × Bool => p.2.1) hP
    simp only [QP] at this
    have hq1 : (setQW w q (qGetRaw (w.queue q)).1).queue q = (qGetRaw (w.queue q)).1 := queue_set_self w q hl _
    rw [this, hq1, f1, he]; simp
  · show Except.ok (qGetRaw (w.queue q)).2 = _
    unfold qGetRaw; rw [hk]; simp [he]

theorem qTaskDone_zero (q : Nat) (w : World) (hu : (w.queue q).unfinished = 0) :
    qTaskDone q w = (w, .error (.valueError "task_done() called too many times")) := by
  unfold qTaskDone; simp only [M.bind_run, getQ_run, hu, Int.le_refl, decide_true, ite_true, M.throw_run]

theorem qTaskDone_pos (q : Nat) (w : World) (hl : q < w.queues.length) (hu : 0 < (w.queue q).unfinished) :
    (qTaskDone q w).2 = .ok () ∧
    ((qTaskDone q w).1.queue q).unfinished = (w.queue q).unfinished - 1 := by
  unfold qTaskDone
  simp only [M.bind_run, getQ_run]
  rw [if_neg (by simp; omega)]
  rw [M.bind_run, setQ_run]; dsimp only
  let W1 := setQW w q { w.queue q with unfinished := (w.queue q).unfinished - 1 }
  have hl1 : q < W1.queues.length := by simp [W1, setQW, hl]
  have hW1 : W1.queue q = { w.queue q with unfinished := (w.queue q).unfinished - 1 } :=
    queue_set_self w q hl _
  show ((if ((w.queue q).unfinished - 1 == 0) = true then evSet (.qfin q) else pure ()) W1).2 = _ ∧
    (((if ((w.queue q).unfinished - 1 == 0) = true then evSet (.qfin q) else pure ()) W1).1.queue q).unfinished = _
  split
  · obtain ⟨e0, _, e2⟩ := evSetQ q W1 hl1
    refine ⟨e0, ?_⟩
    have := congrArg (fun p : Int × Nat × Int × Bool => p.2.2.1) (e2 q)
    simp only [QP, ite_true] at this
    rw [this, hW1]
  · exact ⟨rfl, by rw [M.pure_run]; exact congrArg QSt.unfinished hW1⟩

theorem qJoin_spec (q : Nat) (w : World) (hok : QOK (w.queue q)) :
    (qJoinStart q w).2 = .ok (.ret .none) ↔ (w.queue q).unfinished = 0 := by
  unfold qJoinStart
  rw [M.bind_run, getQ_run]; dsimp only
  by_cases hu : (w.queue q).unfinished > 0
  · rw [if_pos hu, M.bind_run, evWait0_run]
    have hv : (w.evr (.qfin q)).value = false := by
      show (w.queue q).finished.value = false
      cases e : (w.queue q).finished.value
      · rfl
      · have := hok.2.2.1 e; omega
    rw [if_neg (by rw [hv]; decide)]
    simp only [M.pure_run]
    constructor
    · intro h; cases h
    · intro h; omega
  · rw [if_neg hu]
    simp only [M.pure_run, true_iff]
    have := hok.2.1; omega

theorem qShutTail_items (q : Nat) (W : World) (h : (W.queue q).items = []) :
    ((qShutTail q W).1.queue q).items = [] := by
  have := congrArg (fun p : Int × Nat × Int × Bool => p.2.1) (((pr_qShutTail q).run W).2 q)
  simp only [QP, h, List.length_nil] at this
  exact List.length_eq_zero_iff.1 this

theorem qShutdown_true {nQ q : Nat} {w : World} (hi : QInv nQ w) (hq : q < nQ) :
    (qShutdown q true w).2 = .ok () ∧ ((qShutdown q true w).1.queue q).items = [] := by
  have hok := hi.2 q hq
  have hl : q < w.queues.length := hi.1 ▸ hq
  unfold qShutdown
  rw [M.bind_run, getQ_run]; dsimp only
  rw [M.bind_run, setQ_run']; dsimp only
  have hl1 : q < (setQW w q { w.queue q with isShutdown := true }).queues.length := by simp [setQW, hl]
  have hX : (setQW w q { w.queue q with isShutdown := true }).queue q = { w.queue q with isShutdown := true } :=
    queue_set_self w q hl _
  generalize setQW w q { w.queue q with isShutdown := true } = W1 at hl1 hX
  simp only [ite_true]
  obtain ⟨d1, d2, _, _, d5⟩ := qDrain_spec q ((w.queue q).items.length + 1) W1 hl1
    (by rw [hX]; exact Nat.lt_succ_self _) (by rw [hX]; exact ⟨hok.1, hok.2.1, fun h => hok.2.2.1 h⟩)
  rw [M.bind_run]
  rcases e : qDrain q ((w.queue q).items.length + 1) W1 with ⟨W2, r⟩
  rw [e] at d1 d2 d5
  simp only at d1 d2 d5
  subst d1
  dsimp only
  rw [M.bind_run, getQ_run]; dsimp only
  have hl2 : q < W2.queues.length := by rw [d2]; exact hl1
  by_cases h0 : (W2.queue q).unfinished = 0
  · rw [if_pos (by simpa using h0), M.bind_run]
    obtain ⟨s0, _, s2⟩ := evSetQ q W2 hl2
    rcases e2 : evSet (.qfin q) W2 with ⟨W3, r3⟩
    rw [e2] at s0 s2
    simp only at s0 s2
    subst s0
    dsimp only
    have h3 : (W3.queue q).items = [] := by
      have := congrArg (fun p : Int × Nat × Int × Bool => p.2.1) (s2 q)
      simp only [QP, ite_true, d5, List.length_nil] at this
      exact List.length_eq_zero_iff.1 this
    exact ⟨qShutTail_ok q W3, qShutTail_items q W3 h3⟩
  · rw [if_neg (by simpa using h0)]
    exact ⟨qShutTail_ok q W2, qShutTail_items q W2 d5⟩

/-- One test of `while self.full():` in `put` (`queues.py:133-139, :154`). -/
theorem qPutLoop_spec (q : Nat) (i : Int) (w : World) (hl : q < w.queues.length) :
    ((w.queue q).full = false → qPutLoop q i w =
      ((qPutNowait q i w).1, match (qPutNowait q i w).2 with
        | .ok _ => .ok none | .error e => .error e)) ∧
    ((w.queue q).full = true → (w.queue q).isShutdown = true →
      qPutLoop q i w = (w, .error .queueShutDown)) ∧
    ((w.queue q).full = true → (w.queue q).isShutdown = false →
      (qPutLoop q i w).2 = .ok (some w.futs.length) ∧
      ((qPutLoop q i w).1.queue q).putters = (w.queue q).putters ++ [w.futs.length] ∧
      ((qPutLoop q i w).1.queue q).items = (w.queue q).items ∧
      ((qPutLoop q i w).1.queue q).unfinished = (w.queue q).unfinished) := by
  unfold qPutLoop
  rw [M.bind_run, getQ_run]; dsimp only
  refine ⟨fun hf => ?_, fun hf hs => ?_, fun hf hs => ?_⟩
  · rw [if_neg (by rw [hf]; decide), M.bind_run]
    rcases qPutNowait q i w with ⟨w', r⟩
    cases r <;> rfl
  · rw [if_pos hf]; simp only [hs, ite_true, M.throw_run, M.bind_run]
  · rw [if_pos hf]
    simp only [hs, Bool.false_eq_true, ite_false, M.bind_run, M.pure_run, newFut_run, getQ_run, setQ_run]
    refine ⟨trivial, ?_, ?_, ?_⟩ <;> simp only [World.queue, getD_set, hl, and_self, ite_true]

/-- One test of `while self.empty():` in `get` (`queues.py:180-186, :201`). -/
theorem qGetLoop_spec (q : Nat) (w : World) (hl : q < w.queues.length) :
    ((w.queue q).items ≠ [] → qGetLoop q w =
      ((qGetNowait q w).1, match (qGetNowait q w).2 with
        | .ok v => .ok (.inr v) | .error e => .error e)) ∧
    ((w.queue q).items = [] → (w.queue q).isShutdown = true →
      qGetLoop q w = (w, .error .queueShutDown)) ∧
    ((w.queue q).items = [] → (w.queue q).isShutdown = false →
      (qGetLoop q w).2 = .ok (.inl w.futs.length) ∧
      ((qGetLoop q w).1.queue q).getters = (w.queue q).getters ++ [w.futs.length]) := by
  unfold qGetLoop
  rw [M.bind_run, getQ_run]; dsimp only
  refine ⟨fun he => ?_, fun he hs => ?_, fun he hs => ?_⟩
  · rw [if_neg (by simpa using he), M.bind_run]
    rcases qGetNowait q w with ⟨w', r⟩
    cases r <;> rfl
  · rw [if_pos (by simp [he])]; simp only [hs, he, List.isEmpty_nil, Bool.and_self, ite_true, M.throw_run,
      M.bind_run]
  · rw [if_pos (by simp [he])]
    simp only [hs, he, List.isEmpty_nil, Bool.false_and, Bool.false_eq_true, ite_false, M.bind_run,
      M.pure_run, newFut_run, getQ_run, setQ_run]
    refine ⟨trivial, ?_⟩
    simp only [World.queue, getD_set, hl, and_self, ite_true]

theorem queueCount_proven : QueueCount := by
  intro progs qs w hp hr q hq
  have hi := queueCount_inv hp hr
  have hok := hi.2 q hq
  have hl : q < w.queues.length := hi.1 ▸ hq
  refine ⟨hok.1, hok.2.1, hok.2.2, fun i hs => qPutNowait_shut q i w hs,
    fun i hs hf => qPutNowait_full q i w hs hf, fun i hs hf => ?_, qGetNowait_empty q w,
    fun a t he => qGetNowait_cons q w hl a t he, qTaskDone_zero q w, qTaskDone_pos q w hl,
    qJoin_spec q w hok, (qShutdown_true hi hq).1, (qShutdown_true hi hq).2, fun i => qPutLoop_spec q i w hl,
    qGetLoop_spec q w hl⟩
  obtain ⟨h1, h2⟩ := qPutNowait_spec q i w hl hs hf
  simp only [QP, Prod.mk.injEq] at h2
  exact ⟨h1, h2.2.1, h2.2.2.1, h2.2.2.2⟩

end PyLean.AsyncioLocks
