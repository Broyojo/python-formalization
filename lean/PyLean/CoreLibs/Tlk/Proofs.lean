import PyLean.CoreLibs.Tlk.Laws

/-! The methods follow their laws. -/

namespace PyLean.CoreLibs.Tlk
open Thr (LockStatus)
variable {O P T S : Type}

theorem usUp_gt {t : Int} (h : 0 ≤ t) : Thr.usUp t > Thr.TIMEOUT_MAX ↔ 9223372036854775000 < t := by
  unfold Thr.usUp Thr.TIMEOUT_MAX
  rw [show Int.tdiv 9223372036854775807 1000 = 9223372036854775 from rfl, Int.tmod_eq_emod_of_nonneg h, Int.tdiv_eq_ediv_of_nonneg h]
  split <;> (try split) <;> omega
theorem check_eq (W : World O P T S) (b : Int) (r : Option Int × Mem S) : checkTimeout W b r =
    match r.1 with
    | none => (none, r.2)
    | some t =>
      if t = UNSET then (some (if b = 0 then 0 else UNSET), r.2)
      else if b = 0 then (none, W.raise "ValueError" "can't specify a timeout for a non-blocking call" r.2)
      else if t < 0 then (none, W.raise "ValueError" "timeout value must be a non-negative number" r.2)
      else if 9223372036854775000 < t then (none, W.raise "OverflowError" "timeout value is too large" r.2)
      else (some t, r.2) := by
  obtain ⟨_ | t, m⟩ := r
  · rfl
  · simp only [checkTimeout, UNSET]
    by_cases u : t = -1000000000
    · subst u; by_cases h : b = 0 <;> simp [h]
    · by_cases h : b = 0
      · simp [u, h]
      · by_cases l : t < 0
        · simp [u, h, l]
        · have := usUp_gt (t := t) (by omega)
          simp only [u, h, l, ne_eq, not_false_eq_true, and_true, false_and, if_false, if_true, this]
theorem time_eq (W : World O P T S) (o : Option O) (b : Int) (m : Mem S) : parseTimeout W o b m = timeOf W b o m := by
  unfold parseTimeout; rw [check_eq]
  cases o with
  | none => simp [timeOf, UNSET]
  | some o => rfl
theorem outcome_eq (W : World O P T S) (r : LockStatus × Mem S) : outcome W r = said W r := by
  obtain ⟨s, m⟩ := r
  cases s with
  | failure => unfold outcome said; cases h : W.failed m <;> simp [h]
  | acquired => rfl
  | intr => rfl
theorem acquire_eq (W : World O P T S) (b : Int) (o : Option O) (m : Mem S) : lockAcquire W b o m = taken W b o m := by
  unfold lockAcquire taken; rw [time_eq]; dsimp only
  rcases timeOf W b o m with ⟨_ | t, m⟩
  · rfl
  · exact outcome_eq W _
theorem release_eq (W : World O P T S) (m : Mem S) : lockRelease W m = freed W m := rfl
theorem size_eq (n : Nat) : size ((n : Int) + 1) = (n + 1) % 2 ^ 64 := by unfold size; omega
theorem racquire_eq (W : World O P T S) (b : Int) (o : Option O) (m : Mem S) : rlockAcquire W b o m = takenAgain W b o m := by
  unfold rlockAcquire takenAgain; rw [time_eq]; dsimp only
  rcases timeOf W b o m with ⟨_ | t, m⟩
  · rfl
  · dsimp only
    rw [outcome_eq]; unfold recLockTimed ownedBy
    by_cases h : m.thread = W.ident
    · simp [h, said, size_eq]
    · rw [if_neg (by simpa using h), if_neg h]
      show said W _ = _
      unfold flags
      rw [show (8 ||| 2 ||| 1 : Nat) = 11 from rfl]
      rcases W.lockTimed t 11 m with ⟨_ | _ | _, m⟩ <;> rfl
theorem rrelease_eq (W : World O P T S) (m : Mem S) : rlockRelease W m = freedOnce W m := by
  unfold rlockRelease freedOnce recTryUnlock ownedBy
  by_cases h : m.thread = W.ident
  · by_cases l : m.level = 0
    · simp [h, l]
    · have : m.level > 0 := by omega
      simp [h, l, this]
  · simp [h]
theorem locked_eq (m : Mem S) : isLocked m = decide (m.bits % 2 = 1) := by
  unfold isLocked; congr 1; exact propext (by omega)
theorem law : Law (fns : Fns O P T S) where
  time W o b m := time_eq W o b m
  acquire := acquire_eq
  acquireLock := acquire_eq
  release := release_eq
  releaseLock := release_eq
  enter W m := acquire_eq W 1 none m
  exit W _ _ _ m := release_eq W m
  locked := locked_eq
  lockedLock := locked_eq
  repr W p n m := by
    show lockRepr W p n m = _
    unfold lockRepr; rw [locked_eq]
    by_cases h : m.bits % 2 = 1 <;> simp [h, String.append_assoc, toString]
  atFork _ := rfl
  new W t s := by
    show lockNew W t s = _
    unfold lockNew; rcases W.alloc t s with ⟨_ | p, s⟩ <;> rfl
  dealloc _ _ _ := rfl
  rlocked' := locked_eq
  rdealloc _ _ _ := rfl
  racquire := racquire_eq
  renter W m := racquire_eq W 1 none m
  rrelease := rrelease_eq
  rexit W _ _ _ m := rrelease_eq W m
  rlocked := locked_eq
  restore W o m := by
    show acquireRestore W o m = _
    unfold acquireRestore
    rcases W.parse o m with ⟨_ | ⟨n, t⟩, m⟩
    · rfl
    · have e : size ((size n : Int) - 1) = ((n - 1) % 2 ^ 64).toNat := by unfold size; omega
      dsimp only; rw [e]; unfold recLock ownedBy
      by_cases h : m.thread = W.ident <;> simp [h]
  save W m := by
    show releaseSave W m = _
    unfold releaseSave ownedHere recTryUnlock ownedBy held
    by_cases h : m.thread = W.ident <;> simp [h, size_eq]
  count W m := by
    show recursionCount W m = _
    unfold recursionCount ownedHere ownedBy held
    by_cases h : m.thread = W.ident <;> simp [h, size_eq]
  owned _ _ := rfl
  rnew W t s := by
    show rlockNew W t s = _
    unfold rlockNew; rcases W.alloc t s with ⟨_ | p, s⟩ <;> rfl
  rrepr W p n m := by
    show rlockRepr W p n m = _
    unfold rlockRepr rlockLocked' held; rw [locked_eq]
    by_cases h : m.bits % 2 = 1
    · simp [h, String.append_assoc, toString, size_eq]
    · have e : ∀ x : String, " count=" ++ (Nat.repr 0 ++ (" at " ++ x)) = " count=0 at " ++ x := fun x => by
        rw [← String.append_assoc, ← String.append_assoc]; rfl
      simp [h, String.append_assoc, toString, e]
  ratFork _ := rfl

end PyLean.CoreLibs.Tlk
