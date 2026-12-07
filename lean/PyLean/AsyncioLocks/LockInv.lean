import PyLean.AsyncioLocks.LockRun

/-!
`LockOK` is kept by `acquire` (both halves), `release` and `_wake_up_first`.
-/

namespace PyLean.AsyncioLocks

def eraseW (w : World) (l f : Nat) : World :=
  { w with locks := w.locks.set l { (w.lock l) with waiters := (w.lock l).waiters.erase f } }

theorem lockAcquireResume_notmem (l f : Nat) (exc : Option Exc) (w : World) (r : Except Exc Val)
    (hr : awaitResume f exc w = (w, r)) (hm : f ∉ (w.lock l).waiters) :
    (lockAcquireResume l f exc w).1 = w := by
  unfold lockAcquireResume
  cases r <;> (simp only [M.bind_run, capture_run, finallyM_run, discard_run, hr, getL_run, dequeRemove,
    hm, ite_false, rethrow_error]; rfl)

theorem lockAcquireResume_ok (l f : Nat) (v : Val) (w : World) (hr : awaitResume f none w = (w, .ok v))
    (hm : f ∈ (w.lock l).waiters) :
    (lockAcquireResume l f none w).1 = acqFastW (eraseW w l f) l := by
  unfold lockAcquireResume
  simp only [M.bind_run, capture_run, finallyM_run, discard_run, hr, getL_run, dequeRemove, hm,
    ite_true, rethrow_ok, setL_run]
  rfl

theorem lockAcquireResume_cancel (l f : Nat) (exc : Option Exc) (w : World)
    (hr : awaitResume f exc w = (w, .error .cancelled)) (hm : f ∈ (w.lock l).waiters)
    (hl : ∀ g ∈ ((eraseW w l f).lock l).waiters, g < (eraseW w l f).futs.length) :
    (lockAcquireResume l f exc w).1 =
      if ((eraseW w l f).lock l).locked then eraseW w l f else wakeW (eraseW w l f) l := by
  unfold lockAcquireResume
  simp only [M.bind_run, capture_run, finallyM_run, discard_run, hr, getL_run, dequeRemove, hm,
    ite_true, rethrow_ok, setL_run, M.ite_run]
  by_cases hk : ((eraseW w l f).lock l).locked = true
  · rw [if_pos hk]
    simp only [eraseW] at hk ⊢
    simp only [hk, Bool.not_true, Bool.false_eq_true, ite_false]
    rfl
  · rw [if_neg hk]
    have hk' : ((eraseW w l f).lock l).locked = false := by simpa using hk
    have e := lockWakeUpFirst_run l _ hl
    simp only [eraseW] at hk' e ⊢
    simp only [hk', Bool.not_false, ite_true, e]
    rfl

/-! ### Preservation -/

/-- `LockOK` minus `head`: the state inside `release` before `_wake_up_first`. -/
structure LockPre (w : World) (l : Nat) : Prop where
  count : (w.lock l).acqOk = (w.lock l).relOk + (if (w.lock l).locked then 1 else 0)
  res : ∀ f ∈ (w.lock l).waiters, (∃ v, (w.fut f).st = .result v) →
    (w.lock l).locked = false ∧ (w.lock l).waiters.head? = some f
  nodup : (w.lock l).waiters.Nodup
  own : ∀ f ∈ (w.lock l).waiters, f < w.futs.length ∧ (w.fut f).owner = .lock l

theorem head_mem {l : List Nat} {f : Nat} (h : l.head? = some f) : f ∈ l := by
  cases l with
  | nil => cases h
  | cons a r => cases h; simp

theorem wakeW_locks (w : World) (l : Nat) : (wakeW w l).locks = w.locks := by
  unfold wakeW; split
  · rfl
  · split <;> rfl

theorem wakeW_tasks (w : World) (l : Nat) : (wakeW w l).tasks = w.tasks := by
  unfold wakeW; split
  · rfl
  · split <;> rfl

/-- `_wake_up_first` on an unlocked lock restores `head`. -/
theorem wakeW_self {w : World} {l : Nat} (h : LockPre w l) (hk : (w.lock l).locked = false) :
    LockOK (wakeW w l) l := by
  unfold wakeW
  cases hw : (w.lock l).waiters with
  | nil => exact ⟨h.count, by rw [hw]; simp, by rw [hw]; simp, by rw [hw]; simp, by rw [hw]; simp⟩
  | cons f r =>
    simp only []
    have hf : f ∈ (w.lock l).waiters := by rw [hw]; simp
    have hfl := (h.own f hf).1
    by_cases hp : (w.fut f).st = .pending
    · simp only [hp, ite_true]
      have hF := fun g => resolveW_fut w f (.result (.bool true)) g hfl
      refine ⟨h.count, ?_, ?_, h.nodup, ?_⟩
      · intro _ g hg; rw [resolveW_lock, hw] at hg; cases hg; rw [hF]; simp
      · intro g hg hr
        rw [resolveW_lock] at hg ⊢
        refine ⟨hk, ?_⟩
        rw [hw]
        by_cases e : f = g
        · rw [e]; rfl
        · rw [hF, if_neg e] at hr
          have := (h.res g hg hr).2; rw [hw] at this; exact this
      · intro g hg; rw [resolveW_lock] at hg
        rw [resolveW_len, hF]; split
        · rename_i e; subst e; exact h.own _ hg
        · exact h.own g hg
    · simp only [hp, ite_false]
      refine ⟨h.count, ?_, h.res, h.nodup, h.own⟩
      intro _ g hg; rw [hw] at hg; cases hg; exact hp

/-- Completing a future owned by lock `l` keeps every other lock's `LockOK`. -/
theorem resolve_other {w : World} {l l' : Nat} {f : Nat} (h : LockOK w l') (hne : l ≠ l')
    (hown : (w.fut f).owner = .lock l) (hfl : f < w.futs.length) (s : FSt) :
    LockOK (resolveW w f s) l' := by
  refine h.mono rfl (by simp) (fun g => ?_) (fun g hg => .inl ?_)
  · rw [resolveW_fut _ _ _ _ hfl]; split
    · rename_i e; subst e; rfl
    · rfl
  · rw [resolveW_fut _ _ _ _ hfl]; split
    · rename_i e; subst e
      have := (h.own f hg).2; rw [hown] at this; cases this; exact absurd rfl hne
    · rfl

theorem wakeW_other {w : World} {l l' : Nat} (h : LockOK w l') (hne : l ≠ l')
    (hown : ∀ f ∈ (w.lock l).waiters, f < w.futs.length ∧ (w.fut f).owner = .lock l) :
    LockOK (wakeW w l) l' := by
  unfold wakeW
  cases hw : (w.lock l).waiters with
  | nil => exact h
  | cons f r =>
    simp only []
    have := hown f (by rw [hw]; simp)
    split
    · exact resolve_other h hne this.2 this.1 _
    · exact h

theorem lockLen_set (w : World) (l : Nat) (s : LockSt) :
    ({ w with locks := w.locks.set l s } : World).locks.length = w.locks.length := by simp

theorem lock_upd (w : World) (l l' : Nat) (s : LockSt) (hL : l < w.locks.length) :
    ({ w with locks := w.locks.set l s } : World).lock l' = if l = l' then s else w.lock l' :=
  lock_set w l l' s hL

/-- A change to lock `l`'s record only keeps every other lock's `LockOK`. -/
theorem setL_other {w : World} {l l' : Nat} (h : LockOK w l') (hne : l ≠ l') (s : LockSt)
    (hL : l < w.locks.length) : LockOK { w with locks := w.locks.set l s } l' :=
  h.mono (by rw [lock_upd w l l' s hL, if_neg hne]) rfl (fun _ => rfl) (fun _ _ => .inl rfl)

theorem lockRelease_inv {nL : Nat} {w : World} (h : LockInv nL w) {l : Nat} (hl : l < nL) :
    LockInv nL (lockRelease l w).1 := by
  have hL : l < w.locks.length := h.1 ▸ hl
  have hok := h.2 l hl
  rw [lockRelease_run l w (fun f hf => (hok.own f hf).1) hL]
  split
  · rename_i hk
    have hrl : (relW w l).lock l =
        { (w.lock l) with locked := false, relOk := (w.lock l).relOk + 1 } := by
      unfold relW; rw [lock_upd w l l _ hL, if_pos rfl]
    have pre : LockPre (relW w l) l := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hrl]; have := hok.count; simp only [hk, ite_true] at this
        simp only [Bool.false_eq_true, ite_false]; omega
      · intro f hf hr; rw [hrl] at hf
        have := (hok.res f hf hr).1; rw [hk] at this; cases this
      · rw [hrl]; exact hok.nodup
      · intro f hf; rw [hrl] at hf; exact hok.own f hf
    refine ⟨by rw [wakeW_locks]; simp [relW, h.1], fun l' hl' => ?_⟩
    by_cases e : l = l'
    · subst e; exact wakeW_self pre (by rw [hrl])
    · exact wakeW_other (setL_other (h.2 l' hl') e _ hL) e pre.own
  · exact h

end PyLean.AsyncioLocks

namespace PyLean.AsyncioLocks

theorem LockOK.append {w : World} {l : Nat} (h : LockOK w l) (x : Fut) :
    LockOK { w with futs := w.futs ++ [x] } l := by
  have hF : ∀ g, g < w.futs.length → ({ w with futs := w.futs ++ [x] } : World).fut g = w.fut g :=
    fun g hg => by show (w.futs ++ [x]).getD g default = _; rw [fut_append, if_pos hg]
  refine ⟨h.count, fun hk f hf => ?_, fun f hf hr => ?_, h.nodup, fun f hf => ?_⟩
  · rw [hF f (h.own f (head_mem hf)).1]; exact h.head hk f hf
  · rw [hF f (h.own f hf).1] at hr; exact h.res f hf hr
  · have := h.own f hf
    rw [hF f this.1]; exact ⟨by simp; omega, this.2⟩

theorem acqFast_self {w : World} {l : Nat} (h : LockOK w l) (hL : l < w.locks.length)
    (hk : (w.lock l).locked = false) (hc : allCanc w (w.lock l).waiters = true) :
    LockOK (acqFastW w l) l := by
  have hl : (acqFastW w l).lock l = { (w.lock l) with locked := true, acqOk := (w.lock l).acqOk + 1 } := by
    unfold acqFastW; rw [lock_upd w l l _ hL, if_pos rfl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl]; have := h.count; simp only [hk, Bool.false_eq_true, ite_false] at this
    simp only [ite_true]; omega
  · rw [hl]; intro e; cases e
  · intro f hf hr; rw [hl] at hf
    have : (w.fut f).isCancelled = true := List.all_eq_true.1 hc f hf
    obtain ⟨v, hv⟩ := hr
    have hv' : (w.fut f).st = .result v := hv
    simp [Fut.isCancelled, hv'] at this
  · rw [hl]; exact h.nodup
  · intro f hf; rw [hl] at hf; exact h.own f hf

theorem acquire0_inv {nL : Nat} {w : World} (h : LockInv nL w) {l : Nat} (hl : l < nL) :
    LockInv nL (lockAcquire0 l w).1 := by
  have hL : l < w.locks.length := h.1 ▸ hl
  have hok := h.2 l hl
  rw [lockAcquire0_run]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
    refine ⟨by simp [acqFastW, h.1], fun l' hl' => ?_⟩
    by_cases e : l = l'
    · subst e; exact acqFast_self hok hL hc.1 hc.2
    · exact setL_other (h.2 l' hl') e _ hL
  · rename_i hc
    let n := w.futs.length
    have hlk : (acqSlowW w l).lock l = { (w.lock l) with waiters := (w.lock l).waiters ++ [n] } := by
      show (w.locks.set l _).getD l default = _
      rw [getD_set, if_pos ⟨rfl, hL⟩]
    have hF : ∀ g, (acqSlowW w l).fut g =
        if g < n then w.fut g else if g = n then { owner := .lock l } else default :=
      fun g => fut_append w _ g
    refine ⟨by simp [acqSlowW, h.1], fun l' hl' => ?_⟩
    by_cases e : l = l'
    · subst e
      refine ⟨by rw [hlk]; exact hok.count, ?_, ?_, ?_, ?_⟩
      · intro hk f hf
        rw [hlk] at hk hf
        dsimp only at hk hf
        have hne : (w.lock l).waiters ≠ [] := by
          intro e0; apply hc; simp [hk, e0, allCanc]
        obtain ⟨a, r, har⟩ := List.exists_cons_of_ne_nil hne
        rw [har] at hf; simp at hf; subst hf
        have ha : a ∈ (w.lock l).waiters := by rw [har]; simp
        rw [hF, if_pos (hok.own a ha).1]
        exact hok.head hk a (by rw [har]; rfl)
      · intro f hf hr
        rw [hlk] at hf ⊢
        dsimp only at hf ⊢
        rcases List.mem_append.1 hf with hf | hf
        · rw [hF, if_pos (hok.own f hf).1] at hr
          obtain ⟨hk, hh⟩ := hok.res f hf hr
          refine ⟨hk, ?_⟩
          obtain ⟨a, r, har⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hf)
          rw [har] at hh ⊢; exact hh
        · simp at hf; subst hf
          rw [hF, if_neg (Nat.lt_irrefl _), if_pos rfl] at hr
          obtain ⟨v, hv⟩ := hr; cases hv
      · rw [hlk]; dsimp only
        refine List.nodup_append.2 ⟨hok.nodup, by simp, fun a ha b hb => ?_⟩
        simp at hb; subst hb; exact Nat.ne_of_lt (hok.own a ha).1
      · intro f hf
        rw [hlk] at hf; dsimp only at hf
        rcases List.mem_append.1 hf with hf | hf
        · have := hok.own f hf
          rw [hF, if_pos this.1]; exact ⟨by simp [acqSlowW]; omega, this.2⟩
        · simp at hf; subst hf
          rw [hF, if_neg (Nat.lt_irrefl _), if_pos rfl]; exact ⟨by simp [acqSlowW, n], rfl⟩
    · exact setL_other ((h.2 l' hl').append _) e _ (by simpa using hL)

theorem head_erase {l : List Nat} {g f : Nat} (h : l.head? = some g) (hne : g ≠ f) :
    (l.erase f).head? = some g := by
  cases l with
  | nil => cases h
  | cons a r =>
    simp at h; subst h
    have : (a == f) = false := by simpa using hne
    simp [List.erase_cons, this]

theorem eraseW_lock (w : World) (l f : Nat) (hL : l < w.locks.length) :
    (eraseW w l f).lock l = { (w.lock l) with waiters := (w.lock l).waiters.erase f } := by
  unfold eraseW; rw [lock_upd w l l _ hL, if_pos rfl]

theorem acquireResume_inv {nL : Nat} {w : World} (h : LockInv nL w) {l f : Nat} (hl : l < nL)
    (exc : Option Exc) (hexc : exc = none ∨ exc = some .cancelled) (hd : (w.fut f).st ≠ .pending) :
    LockInv nL (lockAcquireResume l f exc w).1 := by
  have hL : l < w.locks.length := h.1 ▸ hl
  have hok := h.2 l hl
  by_cases hm : f ∉ (w.lock l).waiters
  · rcases awaitResume_cases f exc w hexc hd with ⟨_, _, _, hr⟩ | ⟨_, hr⟩
    · rw [lockAcquireResume_notmem l f exc w _ hr hm]; exact h
    · rw [lockAcquireResume_notmem l f exc w _ hr hm]; exact h
  replace hm : f ∈ (w.lock l).waiters := Classical.not_not.1 hm
  have he := eraseW_lock w l f hL
  have hEo : ∀ l', l ≠ l' → l' < nL → LockOK (eraseW w l f) l' :=
    fun l' e hl' => setL_other (h.2 l' hl') e _ hL
  have hElen : (eraseW w l f).locks.length = nL := by simp [eraseW, h.1]
  rcases awaitResume_cases f exc w hexc hd with ⟨rfl, v, hv, hr⟩ | ⟨_, hr⟩
  · rw [lockAcquireResume_ok l f v w hr hm]
    obtain ⟨hk, hh⟩ := hok.res f hm ⟨v, hv⟩
    have hL' : l < (eraseW w l f).locks.length := by rw [hElen]; exact hl
    have hl2 : (acqFastW (eraseW w l f) l).lock l =
        { (w.lock l) with waiters := (w.lock l).waiters.erase f, locked := true, acqOk := (w.lock l).acqOk + 1 } := by
      unfold acqFastW; rw [lock_upd _ l l _ hL', if_pos rfl, he]
    refine ⟨by simp [acqFastW, hElen], fun l' hl' => ?_⟩
    by_cases e : l = l'
    · subst e
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hl2]; have := hok.count; simp only [hk, Bool.false_eq_true, ite_false] at this
        simp only [ite_true]; omega
      · rw [hl2]; intro e; cases e
      · intro g hg hr'; rw [hl2] at hg
        have hgf : g ≠ f := fun e => by subst e; exact (List.Nodup.mem_erase_iff hok.nodup).1 hg |>.1 rfl
        have hgm : g ∈ (w.lock l).waiters := List.mem_of_mem_erase hg
        have := (hok.res g hgm hr').2; rw [hh] at this; cases this; exact absurd rfl hgf
      · rw [hl2]; exact hok.nodup.sublist (List.erase_sublist ..)
      · intro g hg; rw [hl2] at hg; exact hok.own g (List.mem_of_mem_erase hg)
    · exact setL_other (hEo l' e hl') e _ hL'
  · have hpre : LockPre (eraseW w l f) l := by
      refine ⟨by rw [he]; exact hok.count, fun g hg hr' => ?_, ?_, fun g hg => ?_⟩
      · rw [he] at hg ⊢
        have hgf : g ≠ f := fun e => by subst e; exact (List.Nodup.mem_erase_iff hok.nodup).1 hg |>.1 rfl
        obtain ⟨hk, hh⟩ := hok.res g (List.mem_of_mem_erase hg) hr'
        exact ⟨hk, head_erase hh hgf⟩
      · rw [he]; exact hok.nodup.sublist (List.erase_sublist ..)
      · rw [he] at hg; exact hok.own g (List.mem_of_mem_erase hg)
    rw [lockAcquireResume_cancel l f exc w hr hm (fun g hg => (hpre.own g hg).1)]
    split
    · rename_i hk
      refine ⟨hElen, fun l' hl' => ?_⟩
      by_cases e : l = l'
      · subst e
        refine ⟨hpre.count, ?_, hpre.res, hpre.nodup, hpre.own⟩
        intro hk'; rw [hk] at hk'; cases hk'
      · exact hEo l' e hl'
    · rename_i hk
      refine ⟨by rw [wakeW_locks]; exact hElen, fun l' hl' => ?_⟩
      by_cases e : l = l'
      · subst e; exact wakeW_self hpre (by simpa using hk)
      · exact wakeW_other (hEo l' e hl') e hpre.own

end PyLean.AsyncioLocks
