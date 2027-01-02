import PyLean.CoreLibs.Thr.Laws

/-! The functions of Python/thread.c follow their laws. -/

namespace PyLean.CoreLibs.Thr
variable {P K O S : Type}

theorem up_eq (t : Int) : usCeiling t = up t := by
  unfold usCeiling up
  by_cases h : t ≥ 0
  · rw [if_pos h, Int.tmod_eq_emod_of_nonneg h, Int.tdiv_eq_ediv_of_nonneg h]; split <;> omega
  · have e : t = -(-t) := by omega
    rw [if_neg h, e, Int.neg_tdiv, Int.tdiv_eq_ediv_of_nonneg (by omega : 0 ≤ -t)]; simp
/-- In the range of a PyTime_t it is the function of Python/pytime.c. -/
theorem ceiling_eq (t : Int) (h : Ptm.I64 t) : Ptm.asMicroseconds_ t 1 = some (usCeiling t) := by
  unfold Ptm.asMicroseconds_ Ptm.divide_ Ptm.divideUp_ usCeiling
  rw [if_neg (by decide), if_pos rfl]
  by_cases c : t ≥ 0
  · rw [if_pos c, if_pos c, if_pos c]; dsimp only
    split
    · unfold Ptm.c64; rw [if_pos]
      have := Int.tdiv_eq_ediv_of_nonneg (b := 1000) c
      unfold Ptm.I64 Ptm.MIN Ptm.MAX at *; omega
    · rfl
  · rw [if_neg c, if_neg c]
theorem clamp_eq (us : Int) : nsClamp us = min MAX (us * 1000) := by
  unfold nsClamp MAX Ptm.MAX
  rw [show Int.tdiv (2 ^ 63 - 1) 1000 = 9223372036854775 from rfl]; split <;> omega
theorem timed_eq (W : World P K O S) (lock : P) (us intr : Int) (s : S) : acquireTimed W lock us intr s = W.lockTimed lock (if us < 0 then -1 else min MAX (us * 1000)) (if intr = 0 then 0 else 4) s := by
  unfold acquireTimed
  by_cases h : us < 0 <;> by_cases i : intr = 0 <;> simp [h, i, clamp_eq, Int.not_le.2, Int.not_lt.1] <;> omega
theorem try_eq (W : World P K O S) (lock : P) (s : S) : acquireTimed W lock 0 0 s = W.lockTimed lock 0 0 s := by
  rw [timed_eq]; rfl
theorem wait_eq (W : World P K O S) (lock : P) (t : Int) (s : S) (h : up t ≠ 0) : acquireTimed W lock (up t) 1 s = W.lockTimed lock (limit t) 4 s := by
  rw [timed_eq]; unfold limit
  by_cases c : t < 0
  · rw [if_pos c, if_pos (by unfold up at *; omega)]; rfl
  · rw [if_neg c, if_neg (by unfold up at *; omega)]; rfl

theorem attempt_free {W : World P K O S} {lock : P} {t : Int} {s s1 : S} (h : W.lockTimed lock 0 0 s = (.acquired, s1)) : attempt W lock t s = (.acquired, s1) := by
  simp [attempt, try_eq, h]
theorem attempt_busy {W : World P K O S} {lock : P} {t : Int} {s s1 : S} (h : W.lockTimed lock 0 0 s = (.failure, s1)) (u : up t = 0) : attempt W lock t s = (.failure, s1) := by
  simp [attempt, try_eq, h, up_eq, u]
theorem attempt_wait {W : World P K O S} {lock : P} {t : Int} {s s1 s2 : S} {r : LockStatus} (h : W.lockTimed lock 0 0 s = (.failure, s1)) (u : up t ≠ 0)
    (h2 : W.lockTimed lock (limit t) 4 (W.detach s1) = (r, s2)) : attempt W lock t s = (r, W.attach s2) := by
  simp [attempt, try_eq, h, up_eq, u, wait_eq _ _ _ _ u, h2]
theorem round_done {W : World P K O S} {lock : P} {d t : Int} {n : Nat} {s s1 : S} {r : LockStatus} (h : attempt W lock t s = (r, s1)) (i : r ≠ .intr) : rounds W lock d (n + 1) t s = some (r, s1) := by
  rw [rounds, h]; cases r <;> first | rfl | exact absurd rfl i
theorem round_intr {W : World P K O S} {lock : P} {d t : Int} {n : Nat} {s s1 : S} (h : attempt W lock t s = (.intr, s1)) :
    rounds W lock d (n + 1) t s = (match interrupted W d t s1 with | .inl x => some x | .inr (t, s) => rounds W lock d n t s) := by
  rw [rounds, h]; rfl
theorem intr_raised {W : World P K O S} {d t p : Int} {s s1 : S} (h : W.pending s = (p, s1)) (hp : p < 0) : interrupted W d t s = .inl (.intr, s1) := by
  simp [interrupted, h, hp]
theorem intr_late {W : World P K O S} {d t p now : Int} {s s1 s2 : S} (h : W.pending s = (p, s1)) (hp : 0 ≤ p) (ht : 0 < t) (c : W.clock s1 = (now, s2)) (l : d < now) : interrupted W d t s = .inl (.failure, s2) := by
  have a : ¬ p < 0 := by omega
  have b : d - now < 0 := by omega
  simp [interrupted, h, a, ht, c, b]
theorem intr_again {W : World P K O S} {d t p now : Int} {s s1 s2 : S} (h : W.pending s = (p, s1)) (hp : 0 ≤ p) (ht : 0 < t) (c : W.clock s1 = (now, s2)) (l : now ≤ d) : interrupted W d t s = .inr (d - now, s2) := by
  have a : ¬ p < 0 := by omega
  have b : ¬ d - now < 0 := by omega
  simp [interrupted, h, a, ht, c, b]
theorem intr_forever {W : World P K O S} {d t p : Int} {s s1 : S} (h : W.pending s = (p, s1)) (hp : 0 ≤ p) (ht : t ≤ 0) : interrupted W d t s = .inr (t, s1) := by
  have a : ¬ p < 0 := by omega
  have b : ¬ 0 < t := by omega
  simp [interrupted, h, a, b]

theorem rounds_waits {W : World P K O S} (hW : Real W) (lock : P) (d : Int) : ∀ n t s x, rounds W lock d n t s = some x → Waits W lock d t s x
  | 0, _, _, _, h => by cases h
  | n + 1, t, s, x, h => by
    have q := hW lock s
    cases h1 : W.lockTimed lock 0 0 s with
    | mk r s1 =>
      rw [h1] at q
      cases r with
      | intr => exact absurd rfl q
      | acquired => rw [round_done (attempt_free h1) (by decide)] at h; cases h; exact .free h1
      | failure =>
        by_cases u : up t = 0
        · rw [round_done (attempt_busy h1 u) (by decide)] at h; cases h; exact .busy h1 u
        · cases h2 : W.lockTimed lock (limit t) 4 (W.detach s1) with
          | mk r s2 =>
            by_cases i : r = .intr
            · subst i
              rw [round_intr (attempt_wait h1 u h2)] at h
              cases h3 : W.pending (W.attach s2) with
              | mk p s3 =>
                by_cases hp : p < 0
                · rw [intr_raised h3 hp] at h; cases h; exact .raised h1 u h2 h3 hp
                · have hp : 0 ≤ p := by omega
                  by_cases ht : 0 < t
                  · cases h4 : W.clock s3 with
                    | mk now s4 =>
                      by_cases l : d < now
                      · rw [intr_late h3 hp ht h4 l] at h; cases h; exact .late h1 u h2 h3 hp ht h4 l
                      · rw [intr_again h3 hp ht h4 (by omega)] at h; exact .again h1 u h2 h3 hp ht h4 (by omega) (rounds_waits hW lock d n _ _ _ h)
                  · rw [intr_forever h3 hp (by omega)] at h; exact .forever h1 u h2 h3 hp (by omega) (rounds_waits hW lock d n _ _ _ h)
            · rw [round_done (attempt_wait h1 u h2) i] at h; cases h; exact .slept h1 u h2 i
theorem waits_rounds {W : World P K O S} {lock : P} {d t : Int} {s : S} {x : LockStatus × S} (h : Waits W lock d t s x) : ∃ n, rounds W lock d n t s = some x := by
  induction h with
  | free h1 => exact ⟨1, round_done (attempt_free h1) (by decide)⟩
  | busy h1 u => exact ⟨1, round_done (attempt_busy h1 u) (by decide)⟩
  | slept h1 u h2 i => exact ⟨1, round_done (attempt_wait h1 u h2) i⟩
  | raised h1 u h2 h3 hp => exact ⟨1, by rw [round_intr (attempt_wait h1 u h2), intr_raised h3 hp]⟩
  | late h1 u h2 h3 hp ht h4 l => exact ⟨1, by rw [round_intr (attempt_wait h1 u h2), intr_late h3 hp ht h4 l]⟩
  | again h1 u h2 h3 hp ht h4 l _ ih =>
    obtain ⟨n, ih⟩ := ih
    exact ⟨n + 1, by rw [round_intr (attempt_wait h1 u h2), intr_again h3 hp ht h4 l]; exact ih⟩
  | forever h1 u h2 h3 hp ht _ ih =>
    obtain ⟨n, ih⟩ := ih
    exact ⟨n + 1, by rw [round_intr (attempt_wait h1 u h2), intr_forever h3 hp ht]; exact ih⟩
theorem rounds_more (W : World P K O S) (lock : P) (d : Int) (k : Nat) : ∀ n t s x, rounds W lock d n t s = some x → rounds W lock d (n + k) t s = some x
  | 0, _, _, _, h => by cases h
  | n + 1, t, s, x, h => by
    rw [show n + 1 + k = n + k + 1 by omega]
    cases a : attempt W lock t s with
    | mk r s1 =>
      by_cases i : r = .intr
      · subst i
        rw [round_intr a] at h ⊢
        revert h
        cases interrupted W d t s1 with
        | inl y => exact id
        | inr y => exact rounds_more W lock d k n _ _ _
      · rw [round_done a i] at h ⊢; exact h
theorem retries_eq (W : World P K O S) (n : Nat) (lock : P) (t : Int) (s : S) :
    retries W n lock t s = if 0 < t then rounds W lock (min MAX ((W.clock s).1 + t)) n t (W.clock s).2 else rounds W lock 0 n t s := by
  unfold retries deadlineInit
  by_cases h : 0 < t
  · rw [if_pos h, if_pos h]; dsimp only
    rw [show (if (W.clock s).1 > MAX - t then MAX else (W.clock s).1 + t) = min MAX ((W.clock s).1 + t) by split <;> omega]
  · rw [if_neg h, if_neg h]

theorem init_eq (W : World P K O S) (rt : Rt) (s : S) : initThread W rt s = if rt.initialized = 0 then started W rt s else (rt, s) := by
  unfold initThread initLibrary initCondattr started
  by_cases h : rt.initialized = 0
  · rw [if_neg (fun c => c h), if_pos h]; dsimp only
    by_cases l : rt.lib = 0 <;> by_cases c : (W.condattrSetclock 1 (W.condattrInit s).2).1 = 0 <;> simp [l, c]
  · rw [if_pos h, if_neg h]
theorem version_eq (W : World P K O S) (s : S) : version W s =
    let c := W.confstr 255 s
    if c.1.1 ≤ 1 ∨ 255 ≤ c.1.1 then (none, c.2)
    else match W.decode (c.1.2.take (c.1.1 - 1).toNat) c.2 with | (none, s) => (none, W.clearExc s) | (some v, s) => (some v, s) := by
  have e : version W s = (if 1 < (W.confstr 255 s).1.1 ∧ (W.confstr 255 s).1.1 < 255 then (match W.decode ((W.confstr 255 s).1.2.take ((W.confstr 255 s).1.1 - 1).toNat) (W.confstr 255 s).2 with | (none, s) => (none, W.clearExc s) | (some v, s) => (some v, s)) else (none, (W.confstr 255 s).2)) := rfl
  rw [e]; dsimp only
  by_cases h : (W.confstr 255 s).1.1 ≤ 1 ∨ 255 ≤ (W.confstr 255 s).1.1
  · rw [if_pos h, if_neg (by omega)]
  · rw [if_neg h, if_pos (by omega)]
theorem max_eq : max (32768 : Int) m = if m > 32768 then m else 32768 := by split <;> omega
theorem law : Law (fns : Fns P K O S) where
  init := init_eq
  alloc W rt s := by
    show allocateLock W rt s = _
    unfold allocateLock
    rw [init_eq]; by_cases h : rt.initialized = 0 <;> simp only [h, if_true, if_false] <;> rfl
  free _ _ _ := rfl
  timedLock := timed_eq
  release _ _ _ := rfl
  reinit _ _ _ := rfl
  lock W lock flag s := by
    show acquireLock W lock flag s = _
    unfold acquireLock; rw [timed_eq]
    by_cases h : flag = 0 <;> simp [h] <;> rfl
  getStack _ := rfl
  setStack W n rt s := by
    show setStacksize W n rt s = _
    unfold setStacksize setStacksize' sized
    by_cases h : n = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, max_eq]; dsimp only
      generalize (if W.stackMin > 32768 then W.stackMin else 32768) = m
      by_cases c : (n : Int) < m
      · rw [if_pos c, if_neg (by omega)]
      · rw [if_neg c, if_pos (by omega)]
        by_cases a : (W.attrInit s).1 = 0 <;> by_cases b : (W.attrSetstacksize n (W.attrInit s).2).1 = 0 <;> simp [a, b]
  parseNone W a b s h := by
    show parseTimeout W a b s = _
    rcases h with rfl | rfl <;> unfold parseTimeout <;> by_cases c : b = 0 <;> simp [c]
  parse W o b s := by
    show parseTimeout W (.obj o) b s = _
    unfold parseTimeout timed; dsimp only
    split
    · rfl
    · rcases W.fromSeconds o 3 s with ⟨_ | t, s⟩
      · rfl
      · dsimp only
        split
        · rfl
        · have h0 : 0 ≤ t := by omega
          have : usUp t > TIMEOUT_MAX ↔ 9223372036854775000 < t := by
            unfold usUp TIMEOUT_MAX
            rw [show Int.tdiv 9223372036854775807 1000 = 9223372036854775 from rfl, Int.tmod_eq_emod_of_nonneg h0, Int.tdiv_eq_ediv_of_nonneg h0]
            split <;> (try split) <;> omega
          simp only [this]
  retry W lock t s x hW := by
    show (∃ n, retries W n lock t s = some x) ↔ _
    unfold Waited; simp only [retries_eq]
    split
    · exact ⟨fun ⟨n, h⟩ => rounds_waits hW _ _ n _ _ _ h, waits_rounds⟩
    · exact ⟨fun ⟨n, h⟩ => rounds_waits hW _ _ n _ _ _ h, waits_rounds⟩
  more W n k lock t s x h := by
    change retries W n lock t s = some x at h
    show retries W (n + k) lock t s = some x
    rw [retries_eq] at h ⊢
    split at h
    · rename_i c; rw [if_pos c]; exact rounds_more _ _ _ _ _ _ _ _ h
    · rename_i c; rw [if_neg c]; exact rounds_more _ _ _ _ _ _ _ _ h
  tssAlloc W s := by
    show tssAlloc W s = _
    unfold tssAlloc; rcases W.malloc 8 s with ⟨_ | p, s⟩ <;> rfl
  tssFree W p k s := by
    show tssFree W (some (p, k)) s = _
    unfold tssFree tssDelete; dsimp only; split <;> rfl
  tssNull _ _ := rfl
  tssCreated _ := rfl
  info W s := by
    show InfoSays W s (getInfo W s)
    unfold InfoSays getInfo; dsimp only
    split
    · rfl
    · generalize W.newInfo "sys.thread_info" _ = o; obtain ⟨_ | x, s⟩ := o
      · rfl
      · dsimp only
        generalize W.str "pthread" _ = a; obtain ⟨_ | name, s⟩ := a
        · rfl
        · dsimp only
          generalize W.str "pymutex" _ = b; obtain ⟨_ | l, s⟩ := b
          · rfl
          · dsimp only
            rw [version_eq]; dsimp only
            generalize W.confstr 255 _ = c; obtain ⟨⟨n, buf⟩, s⟩ := c
            dsimp only
            by_cases h : n ≤ 1 ∨ 255 ≤ n
            · rw [if_pos h, if_pos h]
            · rw [if_neg h, if_neg h]
              generalize W.decode _ _ = d; obtain ⟨_ | v, s⟩ := d <;> rfl
  fini _ _ := rfl

end PyLean.CoreLibs.Thr
