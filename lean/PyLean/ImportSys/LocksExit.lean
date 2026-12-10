import PyLean.ImportSys.LocksPins

/-!
The `_blocking_on` cleanup of `_ModuleLock.acquire`, `_ModuleLockManager` and
`_lock_unlock_module` (`Lib/importlib/_bootstrap.py`, CPython 3.15.2), over the model of
`ImportSys/Locks.lean`.
-/

namespace PyLean.ImportSys.Locks

open PyLean.ImportSys

theorem listAlive_erase (s : LS) (i L : Nat) :
    ({ s with lists := s.lists.modify i fun l => { l with items := l.items.erase L } } : LS).listAlive =
      s.listAlive := by
  funext j
  simp only [LS.listAlive, LS.list, List.getD_eq_getElem?_getD, List.getElem?_modify]
  cases s.lists[j]? <;> by_cases h : i = j <;> simp [h]

theorem listDies_view (lid k : Nat) (s : LS) (hk : s.blocking.data.lookup k = some lid)
    (hlt : lid < s.lists.length) :
    ∃ s', listDies lid s = (s', .ok ()) ∧ blockingView s' k = none ∧ s'.locks = s.locks ∧
      s'.me = s.me ∧ s'.idOf = s.idOf := by
  refine ⟨_, rfl, ?_, rfl, rfl, rfl⟩
  let s1 : LS := { s with lists := s.lists.modify lid fun l => { l with alive := false } }
  have hdead : s1.listAlive lid = false := by
    simp only [s1, LS.listAlive, LS.list]; rw [getD_modify_eq _ _ _ _ hlt]
  show liveLookup s1.listAlive (onDeath s1.listAlive lid s1.blocking).data k = none
  unfold liveLookup
  rcases onDeath_lookup s1.listAlive lid s1.blocking k with h | h
  · rw [h]
  · rw [h]
    have : s1.blocking.data.lookup k = some lid := hk
    rw [this]; simp [hdead]

/-- `with _BlockingOnManager(me, L): body`, for a body that returns or raises and changes neither
the lists nor this thread's `_blocking_on` entry: the outcome is the body's and the entry is
restored. -/
theorem withBlockingOn_restore {α : Type} (L : Nat) (body : LM α) (s : LS) (hwf : WF s)
    (sb : LS) (r : Out α) (hb : body (bomEnter s.me L s).1 = (sb, r)) (hr : r.done)
    (hls : sb.lists = (bomEnter s.me L s).1.lists) (hme : sb.me = s.me)
    (hvb : blockingView sb s.me = blockingView (bomEnter s.me L s).1 s.me) :
    ∃ s', withBlockingOn s.me L body s = (s', r) ∧ s'.locks = sb.locks ∧ s'.me = s.me ∧
      s'.idOf = sb.idOf ∧ Restored s s' L := by
  cases hv : blockingView s s.me with
  | some l =>
    obtain ⟨s1, he, hit1, -, hview1, -, -, hlen1, -⟩ :=
      (blockingOnManagerRules_proven s s.me L hwf).1 l hv
    obtain ⟨hl1, -⟩ := liveLookup_some hv
    have hlt : l < s.lists.length := hwf s.me l hl1
    rw [he] at hb hls hvb
    simp only at hb hls hvb
    have hlt' : l < sb.lists.length := by rw [hls, hlen1]; omega
    have hin : L ∈ (sb.list l).items := by
      simp only [LS.list, hls] at hit1 ⊢; rw [hit1]; simp
    refine ⟨{ sb with lists := sb.lists.modify l fun x => { x with items := x.items.erase L } },
      ?_, rfl, hme, rfl, ⟨fun l' hl' => ?_, fun hn => ?_⟩⟩
    · rw [withBlockingOn_unfold _ _ _ _ _ l false he]
      exact finallyL_done hb hr (finallyL_ok (bomExit_ok l L sb hin) rfl)
    · rw [hv] at hl'; cases hl'
      refine ⟨?_, ?_⟩
      · simp only [blockingView, listAlive_erase] at hvb ⊢
        rw [hvb]; exact hview1
      · simp only [LS.list]
        rw [getD_modify_eq _ _ _ _ hlt']
        simp only [LS.list, hls] at hit1 ⊢; rw [hit1]
    · rw [hv] at hn; cases hn
  | none =>
    obtain ⟨s1, he, hit1, hview1, -, -, hlen1, -⟩ :=
      (blockingOnManagerRules_proven s s.me L hwf).2.1 hv
    rw [he] at hb hls hvb
    simp only at hb hls hvb
    have hn : s.lists.length < sb.lists.length := by rw [hls, hlen1]; omega
    have hin : L ∈ (sb.list s.lists.length).items := by
      simp only [LS.list, hls] at hit1 ⊢; rw [hit1]; simp
    have hlk : sb.blocking.data.lookup s.me = some s.lists.length :=
      (liveLookup_some (hvb.trans hview1)).1
    let sx : LS :=
      { sb with lists := sb.lists.modify s.lists.length fun x => { x with items := x.items.erase L } }
    have hltx : s.lists.length < sx.lists.length := by simp [sx, hn]
    obtain ⟨s3, hd3, hv3, hl3, hm3, hi3⟩ := listDies_view s.lists.length s.me sx hlk hltx
    refine ⟨s3, ?_, hl3, hm3.trans hme, hi3, ⟨fun l' hl' => (by rw [hv] at hl'; cases hl'), fun _ => hv3⟩⟩
    rw [withBlockingOn_unfold _ _ _ _ _ _ true he]
    exact finallyL_done hb hr (finallyL_ok (bomExit_ok _ L sb hin) hd3)

theorem withBlockingOn_blocked {α : Type} (L : Nat) (body : LM α) (s : LS) (hwf : WF s)
    (sb : LS) (hb : body (bomEnter s.me L s).1 = (sb, .blocked))
    (hls : sb.lists = (bomEnter s.me L s).1.lists)
    (hvb : blockingView sb s.me = blockingView (bomEnter s.me L s).1 s.me) :
    withBlockingOn s.me L body s = (sb, .blocked) ∧
      ∃ lid, blockingView sb s.me = some lid ∧ L ∈ (sb.list lid).items := by
  obtain ⟨s1, lid, fr, he, -, -, -, hin, hv⟩ := bomEnter_spec s.me L s hwf
  rw [he] at hb hls hvb
  simp only at hb hls hvb
  refine ⟨?_, lid, hvb.trans hv, by simp only [LS.list, hls]; exact hin⟩
  rw [withBlockingOn_unfold _ _ _ _ _ _ _ he]
  exact finallyL_blocked hb

theorem hasDeadlock_frame {L : Nat} {s s1 : LS} {r : Out Bool} (h : hasDeadlock L s = (s1, r)) :
    s1.lists = s.lists ∧ s1.me = s.me ∧ ∀ k, blockingView s1 k = blockingView s k := by
  by_cases ho : (s.lock L).owner = some s.me
  · rw [(hasDeadlockRules_proven s L).1 ho] at h; cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
  · obtain ⟨b, seen, hr⟩ := hasDeadlock_some L s ho
    rw [hasDeadlock_ne L s ho, hr] at h; cases h
    exact ⟨rfl, rfl, fun k => liveLookup_commitIfPending _ _ _⟩

theorem acqBody_frame (L me : Nat) (s sb : LS) (r : Out Bool) (h : acqBody L me s = (sb, r)) :
    sb.lists = s.lists ∧ sb.me = s.me ∧ ∀ k, blockingView sb k = blockingView s k := by
  simp only [acqBody, bindL_apply, getS_apply] at h
  rw [iteL] at h
  split at h
  · simp only [updLock, bindL_apply, modifyS_apply, pureL] at h
    cases h; exact ⟨rfl, rfl, fun _ => rfl⟩
  · cases hd : hasDeadlock L s with
    | mk s1 r1 =>
      obtain ⟨hl1, hm1, hv1⟩ := hasDeadlock_frame hd
      rw [bindL_apply, hd] at h
      cases r1 with
      | ok b =>
        cases b
        · simp only [Bool.false_eq_true, iteL, ite_false, bindL_apply, getS_apply] at h
          split at h
          · simp only [updLock, bindL_apply, modifyS_apply, blockL_apply] at h
            cases h; exact ⟨hl1, hm1, hv1⟩
          · simp only [pureL, blockL_apply] at h
            cases h; exact ⟨hl1, hm1, hv1⟩
        · simp only [iteL, ite_true, bindL_apply, getS_apply, throwL_apply] at h
          cases h; exact ⟨hl1, hm1, hv1⟩
      | err e => cases h; exact ⟨hl1, hm1, hv1⟩
      | blocked => cases h; exact ⟨hl1, hm1, hv1⟩

theorem acquire_eq (L : Nat) (s : LS) :
    acquire L s = withBlockingOn s.me L (acqBody L s.me) s := rfl

/-- `_ModuleLock.acquire`, `Lib/importlib/_bootstrap.py:304-370`, its `with _BlockingOnManager`
exit, one thread, any state whose `_blocking_on` values are existing lists and any lock `L`:
* whenever `acquire()` returns or raises, this thread's `_blocking_on` entry is as before the call:
  a list it already had (an outer `acquire` of a re-entrant import) is live again with the lock's
  occurrence removed, and a list made for this call is freed so the thread has no live entry;
* while it blocks, the thread's live entry lists the lock (what other threads' deadlock searches
  read);
* a lock with an empty count, or one this thread owns, is taken and then `locked()` is `True`
  (`locked`, `:385-386`, is `bool(self.count)`: `ModuleLockRelease` pins it for every count). -/
def ModuleLockAcquireExit : Prop :=
  ∀ (s : LS) (L : Nat), L < s.locks.length → WF s →
    (∀ s' (r : Out Bool), acquire L s = (s', r) → r.done → Restored s s' L) ∧
    (∀ s', acquire L s = (s', .blocked) →
      ∃ lid, blockingView s' s.me = some lid ∧ L ∈ (s'.list lid).items) ∧
    ((s.lock L).count = 0 ∨ (s.lock L).owner = some s.me →
      ∃ s', acquire L s = (s', .ok true) ∧ lockLocked s' L = true ∧ Restored s s' L)

theorem moduleLockAcquireExit_proven : ModuleLockAcquireExit := by
  intro s L hL hwf
  have key : ∀ s' (r : Out Bool), acquire L s = (s', r) →
      (r.done → Restored s s' L) ∧
      (r = .blocked → ∃ lid, blockingView s' s.me = some lid ∧ L ∈ (s'.list lid).items) := by
    intro s' r hacq
    rw [acquire_eq] at hacq
    obtain ⟨sb, rb, hb⟩ : ∃ sb rb, acqBody L s.me (bomEnter s.me L s).1 = (sb, rb) :=
      ⟨_, _, rfl⟩
    obtain ⟨hls, hme, hvb⟩ := acqBody_frame L s.me _ sb rb hb
    have hme' : sb.me = s.me := by
      rw [hme]; obtain ⟨s1, lid, fr, he, -, hm1, -⟩ := bomEnter_spec s.me L s hwf
      rw [he]; exact hm1
    cases rb with
    | blocked =>
      obtain ⟨h1, h2⟩ := withBlockingOn_blocked L _ s hwf sb hb hls (hvb s.me)
      rw [h1] at hacq; cases hacq
      exact ⟨fun h => absurd h id, fun _ => h2⟩
    | ok a =>
      obtain ⟨s'', h1, -, -, -, hR⟩ :=
        withBlockingOn_restore L _ s hwf sb _ hb trivial hls hme' (hvb s.me)
      rw [h1] at hacq; cases hacq
      exact ⟨fun _ => hR, fun h => by cases h⟩
    | err e =>
      obtain ⟨s'', h1, -, -, -, hR⟩ :=
        withBlockingOn_restore L _ s hwf sb _ hb trivial hls hme' (hvb s.me)
      rw [h1] at hacq; cases hacq
      exact ⟨fun _ => hR, fun h => by cases h⟩
  refine ⟨fun s' r h hr => (key s' r h).1 hr, fun s' h => (key s' _ h).2 rfl, fun hf => ?_⟩
  obtain ⟨s', ha, hl, -⟩ := (moduleLockAcquire_proven s L hL hwf).1 hf
  refine ⟨s', ha, ?_, (key s' _ ha).1 trivial⟩
  simp only [lockLocked, LS.lock, hl]
  rw [getD_modify_eq _ _ _ _ hL]; simp

/-! ### `_ModuleLockManager`, `:413-424`, and `_lock_unlock_module`, `:466-480` -/

theorem getModuleLock_frame {nm : String} {s s1 : LS} {L : Nat}
    (h : getModuleLock nm s = (s1, .ok L)) :
    s1.blocking = s.blocking ∧ s1.lists = s.lists ∧ s1.me = s.me := by
  cases hl : liveLookup (fun i => (s.lock i).alive) s.modLocks nm with
  | some L' => rw [getModuleLock_live nm s L' hl] at h; cases h; exact ⟨rfl, rfl, rfl⟩
  | none => rw [getModuleLock_new nm s hl] at h; cases h; exact ⟨rfl, rfl, rfl⟩

/-- `with _ModuleLockManager(nm): body` (`Lib/importlib/_bootstrap.py:413-424`) and
`_lock_unlock_module(nm)` (`:466-480`), one thread, any state whose `_blocking_on` values are
existing lists, `L` being the lock `_get_module_lock(nm)` returns (`__init__` stores the name and
`__enter__` gets that lock):
* when the lock is free or this thread's, `__enter__` acquires it, so the body runs with the lock
  owned by this thread one level deeper; for every body that returns or raises, `__exit__` then
  releases it: the statement's outcome is the body's (an exception passes through, it is not
  swallowed) with the lock as `release()` leaves it, or `release()`'s own exception;
  `_lock_unlock_module` likewise acquires and releases (outcome and lock as `release()` gives);
* when another thread holds it, the deadlock search runs: on `True` the `with` statement raises
  `_DeadlockError('deadlock detected by ' + repr(lock))` without running the body or `__exit__`,
  the lock unchanged; on `False` the `with` statement and `_lock_unlock_module` both wait (block)
  for the owner, after taking `wakeup` and counting a waiter. -/
def ModuleLockManagerRules : Prop :=
  ∀ (s : LS) (nm : String) (s1 : LS) (L : Nat), WF s → getModuleLock nm s = (s1, .ok L) →
    L < s1.locks.length →
    ((s1.lock L).count = 0 ∨ (s1.lock L).owner = some s1.me →
      ∃ sIn, acquire L s1 = (sIn, .ok true) ∧ (sIn.lock L).owner = some s1.me ∧
        (sIn.lock L).count = (s1.lock L).count + 1 ∧
        (∀ (α : Type) (body : LM α) (sb : LS) (r : Out α), body sIn = (sb, r) → r.done →
          (∀ s2, release L sb = (s2, .ok ()) → ∃ s', withModuleLock nm body s = (s', r) ∧
            (s'.lock L).owner = (s2.lock L).owner ∧ (s'.lock L).count = (s2.lock L).count) ∧
          (∀ s2 e, release L sb = (s2, .err e) → ∃ s', withModuleLock nm body s = (s', .err e))) ∧
        (∀ s2, release L sIn = (s2, .ok ()) → ∃ s', lockUnlockModule nm s = (s', .ok ()) ∧
          (s'.lock L).owner = (s2.lock L).owner ∧ (s'.lock L).count = (s2.lock L).count) ∧
        (∀ s2 e, release L sIn = (s2, .err e) → ∃ s', lockUnlockModule nm s = (s', .err e))) ∧
    ((s1.lock L).count ≠ 0 → (s1.lock L).owner ≠ some s1.me →
      (∀ sc', hasDeadlock L (bomEnter s1.me L s1).1 = (sc', .ok true) →
        ∃ s', (∀ (α : Type) (body : LM α),
            withModuleLock nm body s = (s', .err (deadlockError s1 L))) ∧
          (s'.lock L).owner = (s1.lock L).owner ∧ (s'.lock L).count = (s1.lock L).count) ∧
      (∀ sc', hasDeadlock L (bomEnter s1.me L s1).1 = (sc', .ok false) →
        ∃ s', (∀ (α : Type) (body : LM α), withModuleLock nm body s = (s', .blocked)) ∧
          lockUnlockModule nm s = (s', .blocked) ∧
          s'.lock L = { s1.lock L with wakeup := true, waiters := (if (s1.lock L).wakeup then (s1.lock L).waiters else (s1.lock L).waiters + 1) }))

theorem moduleLockManagerRules_proven : ModuleLockManagerRules := by
  intro s nm s1 L hwf hg hL
  obtain ⟨hb1, hls1, -⟩ := getModuleLock_frame hg
  have hwf1 : WF s1 := fun k r hk => by rw [hls1]; exact hwf k r (hb1 ▸ hk)
  refine ⟨fun hf => ?_, fun hc ho => ?_⟩
  · obtain ⟨sIn, ha, hl2, -⟩ := (moduleLockAcquire_proven s1 L hL hwf1).1 hf
    have hlk : sIn.lock L =
        { s1.lock L with owner := some s1.me, count := (s1.lock L).count + 1 } := by
      simp only [LS.lock, hl2]; rw [getD_modify_eq _ _ _ _ hL]
    refine ⟨sIn, ha, by rw [hlk], by rw [hlk], fun α body sb r hb hr => ⟨fun s2 hrel => ?_,
      fun s2 e hrel => ?_⟩, fun s2 hrel => ?_, fun s2 e hrel => ?_⟩
    · obtain ⟨s4, hd, -, -, -, -, -, hf4⟩ := dropRef_spec L s2
      refine ⟨s4, ?_, (hf4 L).1, (hf4 L).2.1⟩
      simp only [withModuleLock, bindL_apply, hg]
      refine finallyL_done ?_ hr hd
      simp only [bindL_apply, ha, mgrExit]
      exact finallyL_done hb hr hrel
    · obtain ⟨s4, hd, -⟩ := dropRef_spec L s2
      refine ⟨s4, ?_⟩
      simp only [withModuleLock, bindL_apply, hg]
      refine finallyL_err ?_ hd
      simp only [bindL_apply, ha, mgrExit]
      exact finallyL_done_err hb hr hrel
    · obtain ⟨s4, hd, -, -, -, -, -, hf4⟩ := dropRef_spec L s2
      refine ⟨s4, ?_, (hf4 L).1, (hf4 L).2.1⟩
      simp only [lockUnlockModule, bindL_apply, hg]
      apply finallyL_ok _ hd
      simp only [bindL_apply, tryL, ha, hrel]
    · obtain ⟨s4, hd, -⟩ := dropRef_spec L s2
      refine ⟨s4, ?_⟩
      simp only [lockUnlockModule, bindL_apply, hg]
      apply finallyL_err _ hd
      simp only [bindL_apply, tryL, ha, hrel]
  · have hA := (moduleLockAcquire_proven s1 L hL hwf1).2.1 ⟨hc, ho⟩
    refine ⟨fun sc' hdl => ?_, fun sc' hdl => ?_⟩
    · obtain ⟨-, s2, ha, hl2⟩ := hA.2.1 sc' hdl
      obtain ⟨s4, hd, -, -, -, -, -, hf4⟩ := dropRef_spec L s2
      refine ⟨s4, fun α body => ?_, ?_, ?_⟩
      · simp only [withModuleLock, bindL_apply, hg]
        exact finallyL_err (bindL_err ha) hd
      · rw [(hf4 L).1]; simp only [LS.lock, hl2]
      · rw [(hf4 L).2.1]; simp only [LS.lock, hl2]
    · obtain ⟨s2, ha, hl2⟩ := hA.2.2 sc' hdl
      refine ⟨s2, fun α body => ?_, ?_, hl2⟩
      · simp only [withModuleLock, bindL_apply, hg]
        exact finallyL_blocked (bindL_blocked ha)
      · simp only [lockUnlockModule, bindL_apply, hg]
        apply finallyL_blocked
        simp only [bindL_apply, tryL, ha]

end PyLean.ImportSys.Locks
