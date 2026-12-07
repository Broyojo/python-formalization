import PyLean.AsyncioLocks.EventWake

/-!
# `asyncio.Semaphore`: the counter never goes below zero, and permits are conserved

`Lib/asyncio/locks.py:352-448`. A permit is either in `_value`, or held by a waiter whose
future `_wake_up_next` completed (`:442-447`: `self._value -= 1; fut.set_result(True)`), or
held by a task whose `acquire()` returned `True`. A cancelled waiter that had been handed a
permit gives it back (`:412-417`); one cancelled before that holds none. The `while` loop in
`acquire`'s `finally` (`:423-425`) runs while `_value > 0`, and each pass that continues completes
one more pending waiter, so it stops.
-/

namespace PyLean.AsyncioLocks

/-! ### Counting waiters -/

/-- A future that holds a result (`done() and not cancelled()`). -/
def isR (x : Fut) : Bool := x.st != .pending && x.st != .cancelled

def cnt (w : World) (L : List Nat) : Nat := (L.filter fun f => isR (w.fut f)).length

def npend (w : World) (L : List Nat) : Nat := (L.filter fun f => (w.fut f).st == .pending).length

theorem cnt_congr {w W : World} {L : List Nat} (h : ∀ f ∈ L, isR (W.fut f) = isR (w.fut f)) :
    cnt W L = cnt w L := by
  unfold cnt; rw [List.filter_congr h]

theorem npend_congr {w W : World} {L : List Nat}
    (h : ∀ f ∈ L, ((W.fut f).st == .pending) = ((w.fut f).st == .pending)) :
    npend W L = npend w L := by
  unfold npend; rw [List.filter_congr h]

theorem cnt_append (w : World) (L : List Nat) (g : Nat) :
    cnt w (L ++ [g]) = cnt w L + (if isR (w.fut g) then 1 else 0) := by
  unfold cnt; rw [List.filter_append, List.length_append]
  by_cases h : isR (w.fut g) <;> simp [h, List.filter_cons]

theorem cnt_erase (w : World) : ∀ (L : List Nat) (f : Nat), L.Nodup → f ∈ L →
    cnt w (L.erase f) + (if isR (w.fut f) then 1 else 0) = cnt w L
  | [], _, _, hf => by cases hf
  | a :: L, f, hn, hf => by
    by_cases e : a = f
    · subst e
      simp only [List.erase_cons_head]
      unfold cnt; by_cases h : isR (w.fut a) <;> simp [h, List.filter_cons]
    · have hf' : f ∈ L := by simpa [Ne.symm e] using hf
      have hne : (a == f) = false := by simpa using e
      rw [List.erase_cons, hne]
      have ih := cnt_erase w L f (List.nodup_cons.1 hn).2 hf'
      unfold cnt at ih ⊢
      by_cases h : isR (w.fut a) <;> simp [h, List.filter_cons] at ih ⊢ <;> omega

/-- Completing one pending listed future adds one to the count and removes one pending. -/
theorem cnt_resolve {w W : World} : ∀ {L : List Nat} {f : Nat}, L.Nodup → f ∈ L →
    (w.fut f).st = .pending → isR (W.fut f) = true →
    (∀ g ∈ L, g ≠ f → W.fut g = w.fut g) →
    cnt W L = cnt w L + 1 ∧ npend W L + 1 = npend w L
  | [], _, _, hf, _, _, _ => by cases hf
  | a :: L, f, hn, hf, hp, hr, ho => by
    have hnL := (List.nodup_cons.1 hn)
    by_cases e : a = f
    · subst e
      have hL : ∀ g ∈ L, W.fut g = w.fut g :=
        fun g hg => ho g (by simp [hg]) (fun e => hnL.1 (e ▸ hg))
      have h1 : cnt W L = cnt w L := cnt_congr (fun g hg => by rw [hL g hg])
      have h2 : npend W L = npend w L := npend_congr (fun g hg => by rw [hL g hg])
      have hw : isR (w.fut a) = false := by simp [isR, hp]
      have hW : ((W.fut a).st == .pending) = false := by
        simp only [isR, Bool.and_eq_true, bne_iff_ne, ne_eq] at hr; simpa using hr.1
      unfold cnt at h1; unfold npend at h2; unfold cnt npend
      simp [List.filter_cons, hw, hr, hW, hp, h1, h2]
    · have hf' : f ∈ L := by simpa [Ne.symm e] using hf
      obtain ⟨h1, h2⟩ := cnt_resolve hnL.2 hf' hp hr (fun g hg hne => ho g (by simp [hg]) hne)
      have ha : W.fut a = w.fut a := ho a (by simp) e
      unfold cnt at h1; unfold npend at h2; unfold cnt npend
      by_cases h : isR (w.fut a) <;> by_cases h' : ((w.fut a).st == .pending) = true <;>
        simp [List.filter_cons, ha, h, h', h1] at h2 ⊢ <;> omega

theorem npend_le (w : World) (L : List Nat) : npend w L ≤ L.length := List.length_filter_le _ _

/-! ### The invariant -/

/-- What semaphore `s` keeps between steps; `d` counts permits in transit inside one
`acquire()` (removed from `_waiters` with a result, not yet counted as acquired). -/
structure SemOK (ss : List SemSt) (w : World) (s : Nat) (d : Int) : Prop where
  plain : (w.sem s).bound = none
  nonneg : 0 ≤ (w.sem s).value
  count : (w.sem s).value + (cnt w (w.sem s).waiters : Int) + ((w.sem s).acqOk : Int) + d =
    (ss.getD s default).value + ((w.sem s).relOk : Int)
  nodup : (w.sem s).waiters.Nodup
  own : ∀ f ∈ (w.sem s).waiters, f < w.futs.length ∧ (w.fut f).owner = .sem s

def SemInvD (ss : List SemSt) (s0 : Nat) (d : Int) (w : World) : Prop :=
  w.sems.length = ss.length ∧ ∀ s < ss.length, SemOK ss w s (if s = s0 then d else 0)

def SemInv (ss : List SemSt) (w : World) : Prop :=
  w.sems.length = ss.length ∧ ∀ s < ss.length, SemOK ss w s 0

theorem SemInv.toD {ss : List SemSt} {w : World} (h : SemInv ss w) (s0 : Nat) : SemInvD ss s0 0 w :=
  ⟨h.1, fun s hs => by simpa using h.2 s hs⟩

theorem SemInvD.toInv {ss : List SemSt} {w : World} {s0 : Nat} (h : SemInvD ss s0 0 w) : SemInv ss w :=
  ⟨h.1, fun s hs => by simpa using h.2 s hs⟩

theorem SemOK.mono {ss : List SemSt} {w W : World} {s : Nat} {d : Int} (h : SemOK ss w s d)
    (hs : W.sem s = w.sem s) (hl : w.futs.length ≤ W.futs.length)
    (hf : ∀ f ∈ (w.sem s).waiters, (W.fut f).owner = (w.fut f).owner ∧ isR (W.fut f) = isR (w.fut f)) :
    SemOK ss W s d := by
  have hc : cnt W (w.sem s).waiters = cnt w (w.sem s).waiters := cnt_congr (fun f hf' => (hf f hf').2)
  refine ⟨hs ▸ h.plain, hs ▸ h.nonneg, ?_, hs ▸ h.nodup, fun f hf' => ?_⟩
  · rw [hs, hc]; exact h.count
  · rw [hs] at hf'
    exact ⟨Nat.lt_of_lt_of_le (h.own f hf').1 hl, (hf f hf').1.trans (h.own f hf').2⟩

/-- Futures change only by appending, or for futures semaphore `s` owns. -/
def FutsOther (s : Nat) (w W : World) : Prop :=
  w.futs.length ≤ W.futs.length ∧ ∀ f < w.futs.length, (w.fut f).owner ≠ .sem s → W.fut f = w.fut f

theorem sem_set (w : World) (s s' : Nat) (X : SemSt) (hl : s < w.sems.length) :
    (w.sems.set s X).getD s' default = if s = s' then X else w.sem s' := by
  rw [getD_set]
  by_cases h : s = s'
  · subst h; simp [hl]
  · simp [h, World.sem]

/-- Changing semaphore `s` (and futures it owns) keeps every other semaphore's `SemOK`. -/
theorem semInvD_upd {ss : List SemSt} {w W : World} {s : Nat} {d d' : Int} (hi : SemInvD ss s d w)
    (hs : s < ss.length) (X : SemSt) (hW : W.sems = w.sems.set s X) (hF : FutsOther s w W)
    (hX : SemOK ss W s d') : SemInvD ss s d' W := by
  have hl : s < w.sems.length := hi.1 ▸ hs
  refine ⟨by rw [hW, List.length_set]; exact hi.1, fun s' hs' => ?_⟩
  by_cases e : s' = s
  · subst e; simpa using hX
  · have h0 := hi.2 s' hs'
    rw [if_neg e] at h0 ⊢
    refine h0.mono ?_ hF.1 (fun f hf => ?_)
    · show W.sems.getD s' default = _; rw [hW, sem_set w s s' X hl, if_neg (Ne.symm e)]
    · have ho := h0.own f hf
      have : (w.fut f).owner ≠ .sem s := by rw [ho.2]; intro h; cases h; exact e rfl
      rw [hF.2 f ho.1 this]; exact ⟨rfl, rfl⟩

theorem futsMono_isR {w w' : World} (h : FutsMono w w') (f : Nat) :
    (w'.fut f).owner = (w.fut f).owner ∧ isR (w'.fut f) = isR (w.fut f) := by
  refine ⟨(h.2 f).1, ?_⟩
  rcases (h.2 f).2 with e | ⟨p, c⟩
  · simp only [isR, e]
  · simp [isR, p, c]

theorem Robust.semInv (ss : List SemSt) : Robust (SemInv ss) := by
  intro w w' h hm hp
  have hs : ∀ s, w'.sem s = w.sem s := fun s => by simp [World.sem, hp.2.2.2.1]
  exact ⟨hp.2.2.2.1 ▸ h.1, fun s hs' => (h.2 s hs').mono (hs s) (Nat.le_of_eq hm.1.symm)
    (fun f _ => futsMono_isR hm f)⟩

/-! ### Run equations -/

theorem setS_sem (w : World) (s : Nat) (X : SemSt) (hl : s < w.sems.length) :
    ({ w with sems := w.sems.set s X } : World).sem s = X := by
  show (w.sems.set s X).getD s default = X; rw [sem_set w s s X hl, if_pos rfl]

/-- `Semaphore.locked`, `locks.py:380-384`. -/
def lockedB (w : World) (s : Nat) : Bool :=
  (w.sem s).value == 0 || (w.sem s).waiters.any fun f => !(w.fut f).isCancelled

theorem semLocked_run (s : Nat) (w : World) : semLocked s w = (w, .ok (lockedB w s)) := rfl

def acqFastS (w : World) (s : Nat) : World :=
  let x : SemSt := { (w.sem s) with value := (w.sem s).value - 1, acqOk := (w.sem s).acqOk + 1 }
  { w with sems := w.sems.set s x }

def acqSlowS (w : World) (s : Nat) : World :=
  { w with futs := w.futs ++ [{ owner := .sem s }],
           sems := w.sems.set s { (w.sem s) with waiters := (w.sem s).waiters ++ [w.futs.length] } }

/-- `Semaphore.acquire` up to its `await` (`locks.py:395-403`). -/
theorem semAcquire0_run (s : Nat) (w : World) : semAcquire0 s w =
    if lockedB w s = false then (acqFastS w s, .ok none)
    else (acqSlowS w s, .ok (some w.futs.length)) := by
  unfold semAcquire0
  rw [M.bind_run, semLocked_run]
  dsimp only
  cases h : lockedB w s
  · simp only [Bool.not_false, ite_true, M.bind_run, getS_run, setS_run, M.pure_run]; rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, M.bind_run, newFut_run, getS_run,
      setS_run, M.pure_run, reduceCtorEq]
    rfl

def decW (w : World) (s : Nat) : World :=
  { w with sems := w.sems.set s { (w.sem s) with value := (w.sem s).value - 1 } }

/-- The `for` loop of `Semaphore._wake_up_next` (`locks.py:442-447`). -/
theorem semWakeScan_spec (s : Nat) : ∀ (L : List Nat) (w : World), (∀ f ∈ L, f < w.futs.length) →
    (semWakeScan s L w = (w, .ok false) ∧ ∀ f ∈ L, (w.fut f).st ≠ .pending) ∨
    (∃ f ∈ L, (w.fut f).st = .pending ∧
      semWakeScan s L w = (resolveW (decW w s) f (.result (.bool true)), .ok true))
  | [], w, _ => .inl ⟨rfl, by simp⟩
  | f :: fs, w, hl => by
    unfold semWakeScan
    rw [M.bind_run, getFut_run]
    dsimp only
    by_cases hp : (w.fut f).st = .pending
    · have hd : (!(w.fut f).done) = true := by simp [hp]
      refine .inr ⟨f, by simp, hp, ?_⟩
      simp only [hd, ite_true, M.bind_run, getS_run, setS_run]
      have e : futSetResult f (.bool true) (decW w s) =
          (resolveW (decW w s) f (.result (.bool true)), .ok ()) :=
        futSetResult_run f _ (decW w s) hp (hl f (by simp))
      split
      · rename_i w' a heq
        have := heq.symm.trans e
        cases this; rfl
      · rename_i w' x heq
        have := heq.symm.trans e
        cases this
    · have hd : (!(w.fut f).done) = false := by simp [hp]
      simp only [hd, Bool.false_eq_true, ite_false]
      rcases semWakeScan_spec s fs w (fun g hg => hl g (by simp [hg])) with ⟨e, h⟩ | ⟨g, hg, hgp, e⟩
      · exact .inl ⟨e, fun g hg' => by
          simp only [List.mem_cons] at hg'; rcases hg' with rfl | hg'
          · exact hp
          · exact h g hg'⟩
      · exact .inr ⟨g, by simp [hg], hgp, e⟩

/-- `_wake_up_next` wakes the *first* waiter that is not done. -/
theorem semWakeScan_first (s : Nat) (w : World) : ∀ (pre : List Nat) (f : Nat) (post : List Nat),
    (∀ g ∈ pre, (w.fut g).st ≠ .pending) → (w.fut f).st = .pending → f < w.futs.length →
    semWakeScan s (pre ++ f :: post) w = (resolveW (decW w s) f (.result (.bool true)), .ok true)
  | [], f, post, _, hp, hl => by
    rw [List.nil_append]
    unfold semWakeScan
    rw [M.bind_run, getFut_run]
    dsimp only
    have hd : (!(w.fut f).done) = true := by simp [hp]
    simp only [hd, ite_true, M.bind_run, getS_run, setS_run]
    have e : futSetResult f (.bool true) (decW w s) =
        (resolveW (decW w s) f (.result (.bool true)), .ok ()) :=
      futSetResult_run f _ (decW w s) hp hl
    split
    · rename_i w' a heq
      have := heq.symm.trans e
      cases this; rfl
    · rename_i w' x heq
      have := heq.symm.trans e
      cases this
  | g :: pre, f, post, hpre, hp, hl => by
    rw [List.cons_append]
    unfold semWakeScan
    rw [M.bind_run, getFut_run]
    dsimp only
    have hg : (w.fut g).st ≠ .pending := hpre g (by simp)
    have hd : (!(w.fut g).done) = false := by simp [hg]
    simp only [hd, Bool.false_eq_true, ite_false]
    exact semWakeScan_first s w pre f post (fun x hx => hpre x (by simp [hx])) hp hl

theorem semWakeUpNext_spec (s : Nat) (w : World) (hl : ∀ f ∈ (w.sem s).waiters, f < w.futs.length) :
    (semWakeUpNext s w = (w, .ok false) ∧ ∀ f ∈ (w.sem s).waiters, (w.fut f).st ≠ .pending) ∨
    (∃ f ∈ (w.sem s).waiters, (w.fut f).st = .pending ∧
      semWakeUpNext s w = (resolveW (decW w s) f (.result (.bool true)), .ok true)) := by
  unfold semWakeUpNext
  rw [M.bind_run, getS_run]
  dsimp only
  by_cases he : (w.sem s).waiters.isEmpty = true
  · refine .inl ⟨by simp only [he, ite_true, M.pure_run], fun f hf => ?_⟩
    simp only [List.isEmpty_iff] at he; rw [he] at hf; cases hf
  · simp only [he, Bool.false_eq_true, ite_false]
    exact semWakeScan_spec s _ w hl

/-! ### Preservation -/

theorem decW_sem (w : World) (s : Nat) (hl : s < w.sems.length) :
    (decW w s).sem s = { (w.sem s) with value := (w.sem s).value - 1 } := setS_sem w s _ hl

/-- One wakeup by `_wake_up_next` (`locks.py:445-447`) moves a permit from `_value` to the
woken waiter, so it keeps the count; it needs `_value > 0` to keep `_value >= 0`. -/
theorem wake_inv {ss : List SemSt} {w : World} {s : Nat} {d : Int} (hi : SemInvD ss s d w)
    (hs : s < ss.length) {f : Nat} (hf : f ∈ (w.sem s).waiters) (hp : (w.fut f).st = .pending)
    (hv : 0 < (w.sem s).value) :
    SemInvD ss s d (resolveW (decW w s) f (.result (.bool true))) ∧
    npend (resolveW (decW w s) f (.result (.bool true)))
      ((resolveW (decW w s) f (.result (.bool true))).sem s).waiters + 1 =
      npend w (w.sem s).waiters ∧
    ((resolveW (decW w s) f (.result (.bool true))).sem s).waiters = (w.sem s).waiters := by
  have hl : s < w.sems.length := hi.1 ▸ hs
  have hok : SemOK ss w s d := by simpa using hi.2 s hs
  have hfo := hok.own f hf
  let W := resolveW (decW w s) f (.result (.bool true))
  have hfl : f < (decW w s).futs.length := hfo.1
  have hWf : ∀ g, W.fut g = if f = g then { ((decW w s).fut f) with st := .result (.bool true), cbs := [] }
      else w.fut g := fun g => resolveW_fut (decW w s) f _ g hfl
  have hWs : W.sem s = { (w.sem s) with value := (w.sem s).value - 1 } := decW_sem w s hl
  have hres := cnt_resolve (w := w) (W := W) hok.nodup hf hp
    (by rw [hWf, if_pos rfl]; rfl) (fun g _ hne => by rw [hWf, if_neg (Ne.symm hne)])
  refine ⟨semInvD_upd hi hs _ rfl ⟨by simp [W, decW], fun g hg ho => ?_⟩ ?_, ?_, ?_⟩
  · rw [hWf, if_neg]; intro e; subst e; exact ho hfo.2
  · refine ⟨by rw [hWs]; exact hok.plain, by rw [hWs]; simp only; omega, ?_, by rw [hWs]; exact hok.nodup,
      fun g hg => ?_⟩
    · rw [hWs]; simp only
      rw [hres.1]; have := hok.count; push_cast; omega
    · rw [hWs] at hg
      have := hok.own g hg
      refine ⟨by simp [W, decW]; exact this.1, ?_⟩
      rw [hWf]; split
      · rename_i e; subst e; exact this.2
      · exact this.2
  · rw [hWs]; exact hres.2
  · rw [hWs]

/-- The `while self._value > 0` loop of `acquire`'s `finally` (`locks.py:423-425`) keeps the
invariant and stops within the fuel the model gives it (one pass per pending waiter, plus one). -/
theorem semWakeLoop_inv {ss : List SemSt} {s : Nat} {d : Int} (hs : s < ss.length) :
    ∀ (n : Nat) (w : World), SemInvD ss s d w → npend w (w.sem s).waiters < n →
      (semWakeLoop s n w).2 = .ok () ∧ SemInvD ss s d (semWakeLoop s n w).1
  | 0, _, _, hn => absurd hn (Nat.not_lt_zero _)
  | n + 1, w, hi, hn => by
    have hok : SemOK ss w s d := by simpa using hi.2 s hs
    rw [semWakeLoop, M.bind_run, getS_run]
    dsimp only
    by_cases hv : (w.sem s).value > 0
    · rw [if_pos hv, M.bind_run]
      rcases semWakeUpNext_spec s w (fun f hf => (hok.own f hf).1) with ⟨e, _⟩ | ⟨f, hf, hp, e⟩
      · rw [e]; exact ⟨rfl, hi⟩
      · rw [e]
        obtain ⟨h1, h2, _⟩ := wake_inv hi hs hf hp hv
        exact semWakeLoop_inv hs n _ h1 (by omega)
    · rw [if_neg hv]; exact ⟨rfl, hi⟩

theorem bind_ok {α β} {m : M α} {k : α → M β} {w w' : World} {a : α} (h : m w = (w', .ok a)) :
    (m >>= k) w = k a w' := by rw [M.bind_run, h]

/-- `Semaphore.release` on a plain semaphore (`locks.py:428-435`). -/
def relX (x : SemSt) : SemSt :=
  { value := x.value + 1, waiters := x.waiters, bound := none, acqOk := x.acqOk, relOk := x.relOk + 1 }

def relS (w : World) (s : Nat) : World := { w with sems := w.sems.set s (relX (w.sem s)) }

theorem semRelease_run (s : Nat) (w : World) (hb : (w.sem s).bound = none) :
    semRelease s w = (discard (semWakeUpNext s)) (relS w s) := by
  unfold semRelease
  rw [M.bind_run, getS_run]
  dsimp only
  rw [hb]
  rfl

theorem semRelease_inv {ss : List SemSt} {w : World} (hi : SemInv ss w) {s : Nat}
    (hs : s < ss.length) : SemInv ss (semRelease s w).1 := by
  have hl : s < w.sems.length := hi.1 ▸ hs
  have hok := hi.2 s hs
  rw [semRelease_run s w hok.plain, discard_run]
  have hW : (relS w s).sem s = relX (w.sem s) := setS_sem w s _ hl
  have h1 : SemInvD ss s 0 (relS w s) := by
    refine semInvD_upd (hi.toD s) hs _ rfl ⟨Nat.le_refl _, fun g _ _ => rfl⟩ ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hW]; rfl
    · rw [hW]; simp only [relX]; have := hok.nonneg; omega
    · rw [hW]; simp only [relX]
      have := hok.count
      have hc : cnt (relS w s) (w.sem s).waiters = cnt w (w.sem s).waiters := rfl
      rw [hc]; push_cast; omega
    · rw [hW]; exact hok.nodup
    · rw [hW]; exact hok.own
  have hok1 : SemOK ss (relS w s) s 0 := by simpa using h1.2 s hs
  rcases semWakeUpNext_spec s (relS w s) (fun f hf => (hok1.own f hf).1) with ⟨e, _⟩ | ⟨f, hf, hp, e⟩
  · rw [e]; exact h1.toInv
  · rw [e]
    have hv : 0 < ((relS w s).sem s).value := by rw [hW]; simp only [relX]; have := hok.nonneg; omega
    exact (wake_inv h1 hs hf hp hv).1.toInv

theorem semAcquire0_inv {ss : List SemSt} {w : World} (hi : SemInv ss w) {s : Nat}
    (hs : s < ss.length) : SemInv ss (semAcquire0 s w).1 := by
  have hl : s < w.sems.length := hi.1 ▸ hs
  have hok := hi.2 s hs
  rw [semAcquire0_run]
  split
  · rename_i hk
    have hv : (w.sem s).value ≠ 0 := by
      intro e; simp [lockedB, e] at hk
    have hW : (acqFastS w s).sem s =
        { (w.sem s) with value := (w.sem s).value - 1, acqOk := (w.sem s).acqOk + 1 } :=
      setS_sem w s _ hl
    show SemInv ss (acqFastS w s)
    refine (semInvD_upd (W := acqFastS w s) (hi.toD s) hs _ rfl ⟨Nat.le_refl _, fun g _ _ => rfl⟩
      ⟨?_, ?_, ?_, ?_, ?_⟩).toInv
    · rw [hW]; exact hok.plain
    · rw [hW]; simp only; have := hok.nonneg; omega
    · rw [hW]; simp only
      have := hok.count
      have hc : cnt (acqFastS w s) (w.sem s).waiters = cnt w (w.sem s).waiters := rfl
      rw [hc]; push_cast; omega
    · rw [hW]; exact hok.nodup
    · rw [hW]; exact hok.own
  · let n := w.futs.length
    have hW : (acqSlowS w s).sem s = { (w.sem s) with waiters := (w.sem s).waiters ++ [n] } :=
      setS_sem { w with futs := w.futs ++ [{ owner := .sem s }] } s _ hl
    have hF : ∀ g, (acqSlowS w s).fut g =
        if g < n then w.fut g else if g = n then { owner := .sem s } else default :=
      fun g => fut_append w _ g
    have hold : ∀ g ∈ (w.sem s).waiters, (acqSlowS w s).fut g = w.fut g :=
      fun g hg => by rw [hF, if_pos (hok.own g hg).1]
    show SemInv ss (acqSlowS w s)
    refine (semInvD_upd (W := acqSlowS w s) (hi.toD s) hs _ rfl
      ⟨by simp [acqSlowS], fun g hg _ => by rw [hF, if_pos hg]⟩
      ⟨?_, ?_, ?_, ?_, ?_⟩).toInv
    · rw [hW]; exact hok.plain
    · rw [hW]; exact hok.nonneg
    · rw [hW]; simp only
      rw [cnt_append, hF n, if_neg (Nat.lt_irrefl _), if_pos rfl]
      have hc : cnt (acqSlowS w s) (w.sem s).waiters = cnt w (w.sem s).waiters :=
        cnt_congr (fun g hg => by rw [hold g hg])
      have : isR ({ owner := .sem s } : Fut) = false := rfl
      rw [hc, this]; simpa using hok.count
    · rw [hW]
      exact List.nodup_append.2 ⟨hok.nodup, by simp, fun a ha b hb => by
        simp at hb; subst hb; exact Nat.ne_of_lt (hok.own a ha).1⟩
    · intro g hg
      rw [hW] at hg
      rcases List.mem_append.1 hg with hg | hg
      · rw [hold g hg]; exact ⟨by simp [acqSlowS]; have := (hok.own g hg).1; omega, (hok.own g hg).2⟩
      · simp at hg; subst hg
        rw [hF, if_neg (Nat.lt_irrefl _), if_pos rfl]; exact ⟨by simp [acqSlowS, n], rfl⟩

/-! ### `Semaphore.acquire` after `await fut` (`locks.py:405-426`) -/

/-- The inner `finally`: `self._waiters.remove(fut)` (`locks.py:408-409`). -/
def semFin (s f : Nat) : M Unit := do
  let x ← getS s
  let ws ← rethrow (dequeRemove x.waiters f)
  setS s { x with waiters := ws }

/-- The `except exceptions.CancelledError` clause (`locks.py:410-418`). -/
def semR2 (s f : Nat) (r : Except Exc Unit) : M Unit :=
  match r with
  | .error .cancelled => do
    let y ← getFut f
    if y.done && !y.isCancelled then
      let x ← getS s
      setS s { x with value := x.value + 1 }
    throw .cancelled
  | .error e => throw e
  | .ok () => pure ()

/-- The outer `finally` (`locks.py:419-425`), then `return True`. -/
def semTail (s : Nat) (r2 : Except Exc Unit) : M Unit := do
  semWakeLoop s ((← getS s).waiters.length + 1)
  rethrow r2
  let x ← getS s
  setS s { x with acqOk := x.acqOk + 1 }

theorem semAcquireResume_unfold (s f : Nat) (exc : Option Exc) : semAcquireResume s f exc =
    (capture (finallyM (discard (awaitResume f exc)) (semFin s f)) >>= fun r =>
      capture (semR2 s f r) >>= fun r2 => semTail s r2) := rfl

def eraseS (w : World) (s f : Nat) : World :=
  { w with sems := w.sems.set s { (w.sem s) with waiters := (w.sem s).waiters.erase f } }

theorem semFin_run (s f : Nat) (w : World) : semFin s f w =
    if f ∈ (w.sem s).waiters then (eraseS w s f, .ok ())
    else (w, .error (.valueError "deque.remove(x): x not in deque")) := by
  unfold semFin
  rw [M.bind_run, getS_run]
  dsimp only
  unfold dequeRemove
  by_cases hm : f ∈ (w.sem s).waiters
  · simp only [hm, ite_true, M.bind_run, rethrow_ok, setS_run]; rfl
  · simp only [hm, ite_false, M.bind_run, rethrow_error]

/-- The inner `try`/`finally` (`locks.py:405-409`) and what it hands the `except` clause. -/
theorem semPhase1 (s f : Nat) (exc : Option Exc) (w : World)
    (hexc : exc = none ∨ exc = some .cancelled) (hd : (w.fut f).st ≠ .pending) :
    (f ∉ (w.sem s).waiters ∧ capture (finallyM (discard (awaitResume f exc)) (semFin s f)) w =
        (w, .ok (.error (.valueError "deque.remove(x): x not in deque")))) ∨
    (f ∈ (w.sem s).waiters ∧ isR (w.fut f) = true ∧
      capture (finallyM (discard (awaitResume f exc)) (semFin s f)) w = (eraseS w s f, .ok (.ok ()))) ∨
    (f ∈ (w.sem s).waiters ∧
      capture (finallyM (discard (awaitResume f exc)) (semFin s f)) w =
        (eraseS w s f, .ok (.error .cancelled))) := by
  rw [capture_run, finallyM_run, discard_run]
  rcases awaitResume_cases f exc w hexc hd with ⟨_, v, hv, hr⟩ | ⟨_, hr⟩
  · rw [hr]; dsimp only; rw [semFin_run]
    by_cases hm : f ∈ (w.sem s).waiters
    · refine .inr (.inl ⟨hm, by simp [isR, hv], ?_⟩); rw [if_pos hm]
    · refine .inl ⟨hm, ?_⟩; rw [if_neg hm]
  · rw [hr]; dsimp only; rw [semFin_run]
    by_cases hm : f ∈ (w.sem s).waiters
    · refine .inr (.inr ⟨hm, ?_⟩); rw [if_pos hm]
    · refine .inl ⟨hm, ?_⟩; rw [if_neg hm]

def incS (w : World) (s : Nat) : World :=
  { w with sems := w.sems.set s { (w.sem s) with value := (w.sem s).value + 1 } }

theorem semR2_cancel (s f : Nat) (w : World) : semR2 s f (.error .cancelled) w =
    (if isR (w.fut f) = true then incS w s else w, .error .cancelled) := by
  unfold semR2
  simp only [M.bind_run, getFut_run]
  have : ((w.fut f).done && !(w.fut f).isCancelled) = isR (w.fut f) := by
    simp only [Fut.done_eq, Fut.isCancelled, isR]
    cases (w.fut f).st <;> rfl
  rw [this]
  by_cases h : isR (w.fut f) = true
  · simp only [h, ite_true, M.bind_run, getS_run, setS_run, M.throw_run]; rfl
  · simp only [h, Bool.false_eq_true, ite_false, M.bind_run, M.pure_run, M.throw_run]

theorem eraseS_sem (w : World) (s f : Nat) (hl : s < w.sems.length) :
    (eraseS w s f).sem s = { (w.sem s) with waiters := (w.sem s).waiters.erase f } := setS_sem w s _ hl

/-- Permits in transit after the `except` clause: one exactly when `acquire` will return `True`. -/
def transit : Except Exc Unit → Int
  | .ok _ => 1
  | .error _ => 0

/-- The outer `finally` and the bookkeeping after it keep the invariant: a permit in transit
(`d = 1`) is counted when `acquire` returns `True`. -/
theorem semTail_inv {ss : List SemSt} {s : Nat} (hs : s < ss.length) (r2 : Except Exc Unit)
    (W : World) (hi : SemInvD ss s (transit r2) W) : SemInv ss (semTail s r2 W).1 := by
  obtain ⟨h1, h2⟩ := semWakeLoop_inv hs ((W.sem s).waiters.length + 1) W hi
    (Nat.lt_succ_of_le (npend_le _ _))
  simp only [semTail, M.bind_run, getS_run]
  rcases e : semWakeLoop s ((W.sem s).waiters.length + 1) W with ⟨W3, r3⟩
  rw [e] at h1 h2
  simp only at h1 h2
  subst h1
  cases r2 with
  | error x =>
    simp only [rethrow_error]
    exact h2.toInv
  | ok u =>
    cases u
    simp only [rethrow_ok, M.bind_run, getS_run, setS_run]
    have hl : s < W3.sems.length := h2.1 ▸ hs
    have hok : SemOK ss W3 s 1 := by simpa [transit] using h2.2 s hs
    have hW : ({ W3 with sems := W3.sems.set s { (W3.sem s) with acqOk := (W3.sem s).acqOk + 1 } } : World).sem s =
        { (W3.sem s) with acqOk := (W3.sem s).acqOk + 1 } := setS_sem W3 s _ hl
    show SemInv ss ({ W3 with sems := W3.sems.set s { (W3.sem s) with acqOk := (W3.sem s).acqOk + 1 } } : World)
    refine (semInvD_upd (W := ({ W3 with sems := W3.sems.set s { (W3.sem s) with acqOk := (W3.sem s).acqOk + 1 } } : World)) h2 hs _ rfl ⟨Nat.le_refl _, fun g _ _ => rfl⟩ ⟨?_, ?_, ?_, ?_, ?_⟩).toInv
    · rw [hW]; exact hok.plain
    · rw [hW]; exact hok.nonneg
    · rw [hW]; simp only
      have := hok.count
      have hc : cnt ({ W3 with sems := W3.sems.set s { (W3.sem s) with acqOk := (W3.sem s).acqOk + 1 } } : World)
          (W3.sem s).waiters = cnt W3 (W3.sem s).waiters := rfl
      rw [hc]; push_cast; omega
    · rw [hW]; exact hok.nodup
    · rw [hW]; exact hok.own

theorem eraseS_inv {ss : List SemSt} {w : World} (hi : SemInv ss w) {s : Nat} (hs : s < ss.length)
    {f : Nat} (hm : f ∈ (w.sem s).waiters) :
    SemInvD ss s (if isR (w.fut f) = true then 1 else 0) (eraseS w s f) := by
  have hl : s < w.sems.length := hi.1 ▸ hs
  have hok := hi.2 s hs
  have hW := eraseS_sem w s f hl
  have hce := cnt_erase w _ f hok.nodup hm
  refine semInvD_upd (W := eraseS w s f) (hi.toD s) hs _ rfl ⟨Nat.le_refl _, fun g _ _ => rfl⟩
    ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hW]; exact hok.plain
  · rw [hW]; exact hok.nonneg
  · rw [hW]; simp only
    have := hok.count
    have hc : cnt (eraseS w s f) ((w.sem s).waiters.erase f) = cnt w ((w.sem s).waiters.erase f) := rfl
    rw [hc]
    by_cases h : isR (w.fut f) = true <;> simp only [h, ite_true, ite_false, Bool.false_eq_true] at hce ⊢ <;>
      push_cast <;> omega
  · rw [hW]; exact hok.nodup.sublist (List.erase_sublist ..)
  · rw [hW]; intro g hg; exact hok.own g (List.mem_of_mem_erase hg)

theorem incS_inv {ss : List SemSt} {W : World} {s : Nat} (hs : s < ss.length)
    (hi : SemInvD ss s 1 W) : SemInvD ss s 0 (incS W s) := by
  have hl : s < W.sems.length := hi.1 ▸ hs
  have hok : SemOK ss W s 1 := by simpa using hi.2 s hs
  have hW : (incS W s).sem s = { (W.sem s) with value := (W.sem s).value + 1 } := setS_sem W s _ hl
  refine semInvD_upd (W := incS W s) hi hs _ rfl ⟨Nat.le_refl _, fun g _ _ => rfl⟩
    ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hW]; exact hok.plain
  · rw [hW]; simp only; have := hok.nonneg; omega
  · rw [hW]; simp only
    have := hok.count
    have hc : cnt (incS W s) (W.sem s).waiters = cnt W (W.sem s).waiters := rfl
    rw [hc]; omega
  · rw [hW]; exact hok.nodup
  · rw [hW]; exact hok.own

/-- `Semaphore.acquire` after `await fut` keeps the invariant, whether the future has a result
or was cancelled, and whether a `CancelledError` is thrown in. -/
theorem semAcquireResume_inv {ss : List SemSt} {w : World} (hi : SemInv ss w) {s : Nat}
    (hs : s < ss.length) (f : Nat) (exc : Option Exc) (hexc : exc = none ∨ exc = some .cancelled)
    (hd : (w.fut f).st ≠ .pending) : SemInv ss (semAcquireResume s f exc w).1 := by
  rw [semAcquireResume_unfold]
  rcases semPhase1 s f exc w hexc hd with ⟨_, e⟩ | ⟨hm, hr, e⟩ | ⟨hm, e⟩
  · simp only [M.bind_run, e, capture_run, semR2, M.throw_run]
    exact semTail_inv hs _ w (by simpa [transit] using hi.toD s)
  · simp only [M.bind_run, e, capture_run, semR2, M.pure_run]
    exact semTail_inv hs _ _ (by simpa [transit, hr] using eraseS_inv hi hs hm)
  · simp only [M.bind_run, e, capture_run, semR2_cancel]
    refine semTail_inv hs _ _ ?_
    have h1 := eraseS_inv hi hs hm
    have hf : (eraseS w s f).fut f = w.fut f := rfl
    rw [hf]
    by_cases h : isR (w.fut f) = true
    · rw [if_pos h]; rw [if_pos h] at h1; exact incS_inv hs h1
    · rw [if_neg h]; rw [if_neg h] at h1; exact h1

/-! ### The step lemma's hypotheses -/

def SemFrame (nS : Nat) : Frame → Prop
  | .start | .sleep0 | .finished => True
  | .semAcq s _ => s < nS
  | _ => False

theorem runR_semWakeScan (T s : Nat) : ∀ L, Guar (RunR T) (semWakeScan s L)
  | [] => by unfold semWakeScan; runR_tac T
  | f :: fs => by have := runR_semWakeScan T s fs; unfold semWakeScan; runR_tac T
theorem runR_semWakeUpNext (T s : Nat) : Guar (RunR T) (semWakeUpNext s) := by
  have := runR_semWakeScan T s; unfold semWakeUpNext; runR_tac T
theorem runR_semWakeLoop (T s : Nat) : ∀ n, Guar (RunR T) (semWakeLoop s n)
  | 0 => by unfold semWakeLoop; runR_tac T
  | n + 1 => by
    have := runR_semWakeLoop T s n; have := runR_semWakeUpNext T s; unfold semWakeLoop; runR_tac T
theorem runR_semAcquire0 (T s : Nat) : Guar (RunR T) (semAcquire0 s) := by
  unfold semAcquire0 semLocked; runR_tac T
theorem runR_semRelease (T s : Nat) : Guar (RunR T) (semRelease s) := by
  have h3 := runR_semWakeUpNext T s
  unfold semRelease
  refine Guar.bind (RunR.pre T) (runR_getS T s) fun x => ?_
  have h2 : Guar (RunR T) (setS s { x with value := x.value + 1, relOk := x.relOk + 1 } >>= fun _ =>
      discard (semWakeUpNext s)) :=
    Guar.bind (RunR.pre T) (runR_setS T s _) fun _ => Guar.discard h3
  dsimp +zeta only
  split
  · split
    · exact Guar.bind (RunR.pre T) (Guar.throw (RunR.pre T) _) fun _ => h2
    · exact h2
  · exact h2
theorem runR_semFin (T s f : Nat) : Guar (RunR T) (semFin s f) := by unfold semFin; runR_tac T
theorem runR_semR2 (T s f : Nat) (r : Except Exc Unit) : Guar (RunR T) (semR2 s f r) := by
  unfold semR2
  split
  · refine Guar.bind (RunR.pre T) (runR_getFut T f) fun y => ?_
    have hj : ∀ u : Unit, Guar (RunR T) (throw .cancelled : M Unit) := fun _ => Guar.throw (RunR.pre T) _
    dsimp +zeta only
    split
    · exact Guar.bind (RunR.pre T) (runR_getS T s) fun _ =>
        Guar.bind (RunR.pre T) (runR_setS T s _) hj
    · exact hj ()
  · exact Guar.throw (RunR.pre T) _
  · exact Guar.pure (RunR.pre T) _
theorem runR_semTail (T s : Nat) (r : Except Exc Unit) : Guar (RunR T) (semTail s r) := by
  have := runR_semWakeLoop T s; unfold semTail; runR_tac T
theorem runR_semAcquireResume (T s f : Nat) (exc : Option Exc) :
    Guar (RunR T) (semAcquireResume s f exc) := by
  rw [semAcquireResume_unfold]
  exact Guar.bind (RunR.pre T) (Guar.capture (Guar.finallyM (RunR.pre T)
    (Guar.discard (runR_awaitResume T f exc)) (runR_semFin T s f))) fun r =>
    Guar.bind (RunR.pre T) (Guar.capture (runR_semR2 T s f r)) fun r2 => runR_semTail T s r2

theorem semOpOK (ss : List SemSt) : OpOK (SemInv ss) (SemOp ss.length) (SemFrame ss.length) := by
  intro T op w hA h hs hi
  cases op with
  | sRel s =>
    exact op_ret_good (semRelease s) (fun _ => .none) w ((runR_semRelease T s).run w) h hs
      (semRelease_inv hi hA)
  | sLocked s =>
    exact op_ret_good (semLocked s) (fun b => .bool b) w ((runR_semAcquire0 T s).run w |> fun _ =>
      (RunR.pre T).refl w) h hs (by rw [semLocked_run]; exact hi)
  | sAcq s =>
    have hR := (runR_semAcquire0 T s).run w
    have hI := semAcquire0_inv hi hA
    show Good _ _ _ T ((semAcquire0 s >>= fun r => match r with
      | none => pure (Susp.ret (.bool true))
      | some f => pure (Susp.wait f (.semAcq s f))) w)
    rw [M.bind_run]
    revert hR hI
    rw [semAcquire0_run]
    split
    · intro hR hI; exact ⟨hR.1 h, hs.same hR.2, hI, trivial⟩
    · intro hR hI
      have hf : (acqSlowS w s).fut w.futs.length = { owner := .sem s } := by
        show (w.futs ++ _).getD _ default = _
        rw [fut_append, if_neg (Nat.lt_irrefl _), if_pos rfl]
      exact ⟨hR.1 h, hs.same hR.2, hI, hA, rfl, congrArg Fut.st hf, congrArg Fut.cbs hf⟩
  | sleep0 => exact ⟨h, hs, hi, trivial⟩
  | cancel j =>
    exact bind_ret_good (taskCancel j) (fun b => .bool b) w
      (taskCancel_good (Robust.semInv ss) j h hs hi)
  | _ => exact absurd hA id

theorem semFrameOK (ss : List SemSt) : FrameOK (SemInv ss) (SemOp ss.length) (SemFrame ss.length) := by
  intro T fr exc w hF hne hexc hd h hs hi
  match fr, hF with
  | .start, _ => exact absurd rfl hne
  | .sleep0, _ =>
    cases exc
    · exact ⟨h, hs, hi, trivial⟩
    · exact ⟨h, hs, hi, trivial⟩
  | .finished, _ => exact ⟨h, hs, hi, trivial⟩
  | .semAcq s f, hsl =>
    exact op_ret_good (semAcquireResume s f exc) (fun _ => .bool true) w
      ((runR_semAcquireResume T s f exc).run w) h hs (semAcquireResume_inv hi hsl f exc hexc (hd f rfl))

theorem init_semInv (progs : List (List Op)) (ss : List SemSt)
    (hss : ∀ x ∈ ss, ∃ v, semNew v false = .ok x) : SemInv ss (initWorld progs 0 0 [] ss []) := by
  refine ⟨rfl, fun s hs => ?_⟩
  have hx : (initWorld progs 0 0 [] ss []).sem s = ss.getD s default := rfl
  have hm : ss.getD s default ∈ ss := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
    exact List.getElem_mem hs
  obtain ⟨v, hv⟩ := hss _ hm
  unfold semNew at hv
  have hv' : 0 ≤ v ∧ ss.getD s default = { value := v } := by
    split at hv
    · cases hv
    · injection hv with hv; exact ⟨by omega, hv.symm⟩
  have hw : (initWorld progs 0 0 [] ss []).sem s = { value := v } := hx.trans hv'.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hw]
  · rw [hw]; exact hv'.1
  · rw [hw, hv'.2]; simp [cnt]
  · rw [hw]; exact List.nodup_nil
  · rw [hw]; intro f hf; cases hf

theorem lockedB_false (w : World) (s : Nat) :
    lockedB w s = false ↔ ((w.sem s).value ≠ 0 ∧ ∀ f ∈ (w.sem s).waiters, (w.fut f).st = .cancelled) := by
  simp [lockedB, Fut.isCancelled]

theorem semWakeUpNext_ne (s : Nat) (w : World) (he : (w.sem s).waiters ≠ []) :
    semWakeUpNext s w = semWakeScan s (w.sem s).waiters w := by
  unfold semWakeUpNext
  rw [M.bind_run, getS_run]
  dsimp only
  have : (w.sem s).waiters.isEmpty = false := by
    cases h : (w.sem s).waiters with
    | nil => exact absurd h he
    | cons _ _ => rfl
  simp only [this, Bool.false_eq_true, ite_false]

theorem semConserve_proven : SemConserve := by
  intro progs ss w hp hss hr s hs
  obtain ⟨_, _, hi⟩ := reach_pres (Robust.semInv ss) (semOpOK ss) (semFrameOK ss) trivial trivial
    trivial hp (init_semInv progs ss hss) hr
  have hok := hi.2 s hs
  have hl : s < w.sems.length := hi.1 ▸ hs
  have hcnt : cnt w (w.sem s).waiters = ((w.sem s).waiters.filter fun f =>
      (w.fut f).st != .pending && (w.fut f).st != .cancelled).length := rfl
  have hRel := semRelease_run s w hok.plain
  have hW : (relS w s).sem s = relX (w.sem s) := setS_sem w s _ hl
  have hlR : s < (relS w s).sems.length := by simp [relS, hl]
  refine ⟨hok.nonneg, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcnt]; simpa using hok.count
  · intro h
    rw [semAcquire0_run, if_pos ((lockedB_false w s).2 h)]
    exact ⟨rfl, setS_sem w s _ hl ▸ rfl⟩
  · intro h
    have hb : lockedB w s = true := by
      cases e : lockedB w s
      · exact absurd ((lockedB_false w s).1 e) h
      · rfl
    rw [semAcquire0_run, if_neg (by rw [hb]; decide)]
    have hS : (acqSlowS w s).sem s = { (w.sem s) with waiters := (w.sem s).waiters ++ [w.futs.length] } :=
      setS_sem { w with futs := w.futs ++ [{ owner := .sem s }] } s _ hl
    refine ⟨rfl, by rw [hS], by rw [hS], ?_⟩
    show ((w.futs ++ [({ owner := .sem s } : Fut)]).getD w.futs.length default).st = _
    rw [fut_append, if_neg (Nat.lt_irrefl _), if_pos rfl]
  · rw [hRel, discard_run]
    rcases semWakeUpNext_spec s (relS w s) (fun f hf => (hok.own f (by rw [hW] at hf; exact hf)).1) with ⟨e, _⟩ | ⟨f, _, _, e⟩
    · rw [e]
    · rw [e]
  · intro hnp
    rw [hRel, discard_run]
    rcases semWakeUpNext_spec s (relS w s) (fun f hf => (hok.own f (by rw [hW] at hf; exact hf)).1) with ⟨e, _⟩ | ⟨f, hf, hfp, _⟩
    · rw [e]; dsimp only; rw [hW]; rfl
    · rw [hW] at hf; exact absurd hfp (hnp f hf)
  · intro pre f post hws hpre hfp
    have hf : f ∈ (w.sem s).waiters := by rw [hws]; simp
    have hfl : f < w.futs.length := (hok.own f hf).1
    have hne : ((relS w s).sem s).waiters ≠ [] := by rw [hW, relX, hws]; simp
    rw [hRel, discard_run, semWakeUpNext_ne s _ hne]
    have hws' : ((relS w s).sem s).waiters = pre ++ f :: post := by rw [hW, relX, hws]
    rw [hws', semWakeScan_first s (relS w s) pre f post hpre hfp hfl]
    dsimp only
    have hlD : s < (decW (relS w s) s).sems.length := by simp [decW, relS, hl]
    have hfD : f < (decW (relS w s) s).futs.length := hfl
    refine ⟨?_, ?_⟩
    · show ((decW (relS w s) s).sem s).value = _
      rw [decW_sem _ s hlR, hW]; simp [relX]
    · rw [resolveW_fut _ _ _ _ hfD, if_pos rfl]

end PyLean.AsyncioLocks
