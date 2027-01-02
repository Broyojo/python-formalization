import PyLean.CoreLibs.Lkc.Laws

/-! The locks of the model obey the laws. -/

namespace PyLean.CoreLibs.Lkc
open PyLean.CoreLibs.Loop
variable {S : Type} (W : World S)

@[simp] theorem does_nil (m : M S) : does W [] m = m := rfl
@[simp] theorem does_cons (c : Call) (l : List Call) (m : M S) : does W (c :: l) m = does W l (W.ask c m).2 := rfl
theorem runs_congr {σ ρ : Type} {a b : σ → σ ⊕ ρ} (h : ∀ s, a s = b s) (s : σ) (r : ρ) : (∃ n, turns a n s = some r) ↔ Runs b s r := by
  rw [show a = b from funext h]; exact turns_iff b s r

theorem next_eq (endtime t : Int) (m : M S) : lockNext W endtime t m = (let d := W.ask (.deadlineGet endtime) m; let l := does W [.load] (if 0 < t then d.2 else m); .inl (l.bits, if 0 < t then max 0 d.1.r else t, l)) := by
  have hm (x : Int) : (if x ≤ 0 then 0 else x) = max 0 x := by split <;> omega
  by_cases a : 0 < t <;> simp [a, lockNext, loadBits, World.act, hm]
theorem after_eq (flags : Flags) (endtime t : Int) (s : Ans × M S) : lockParked W flags endtime t s.1 s.2 = AfterPark W flags endtime t s := by
  unfold AfterPark lockParked
  simp only [next_eq, PARK_OK, PARK_INTR, PARK_TIMEOUT, ACQUIRED, INTR, FAILURE]
  by_cases a : s.1.r = 0
  · by_cases b : s.1.a = 0 <;> simp [a, b]
  · by_cases b : s.1.r = -2
    · simp [b]
    · simp [a, b]
theorem lock_turn (flags : Flags) (endtime fair : Int) (p : Bits × Int × M S) : lockTurn W flags endtime fair p = LockTurn W flags endtime fair p := by
  obtain ⟨⟨l, w⟩, t, m⟩ := p
  cases l
  · cases w <;> simp only [lockTurn, LockTurn, casBits, Bits.word, World.act, does_cons, does_nil, Bool.not_false, if_true, ACQUIRED] <;> simp <;> split <;> simp_all
  · have tail (a : M S) : (let (ok, v, newv, m) : Bool × Bits × Bits × M S := if !(⟨true, w⟩ : Bits).parked then (let newv : Bits := ⟨true, true⟩; let (got, v, m) := casBits W ⟨true, w⟩ newv a; (got, v, newv, m)) else (true, ⟨true, w⟩, ⟨true, w⟩, a)
        if !ok then .inl (v, t, m) else lockParked W flags endtime t (W.ask (.park newv.word t (some fair) flags.detach) m).1 (W.ask (.park newv.word t (some fair) flags.detach) m).2) =
        (if w then AfterPark W flags endtime t (W.ask (.park 3 t (some fair) flags.detach) a)
          else if (does W [.cas 1 3] a).bits = ⟨true, false⟩ then AfterPark W flags endtime t (W.ask (.park 3 t (some fair) flags.detach) { does W [.cas 1 3] a with bits := ⟨true, true⟩ })
          else .inl ((does W [.cas 1 3] a).bits, t, does W [.cas 1 3] a)) := by
      cases w
      · by_cases hc : (W.ask (.cas 1 3) a).2.bits = ⟨true, false⟩ <;> simp [casBits, World.act, Bits.word, hc, after_eq]
      · simp [Bits.word, after_eq]
    unfold lockTurn LockTurn
    by_cases ht : t = 0
    · simp [ht, FAILURE]
    · obtain ⟨d, s, f, y⟩ := flags
      cases y
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, ht, false_and]
        exact tail m
      · by_cases hf : (W.ask .finalizing m).1.r = 0
        · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, ht, hf, ne_eq, not_true_eq_false, and_false, decide_false]
          exact tail (W.ask .finalizing m).2
        · simp [ht, hf, FAILURE, World.act]
theorem add_eq (a t : Int) (h : 0 < t) : addTime a t = min (a + t) (2 ^ 63 - 1) := by
  unfold addTime; split
  · omega
  · split <;> omega
theorem lock_eq (t : Int) (fl : Flags) (m : M S) (r : Int × M S) : (∃ n, lockTimed W n t fl m = some r) ↔ LockSays W t fl m r := by
  suffices key : ∀ l : M S, (∃ n, lockSeen W n t fl l.bits l = some r) ↔ (let a := does W [if l.bits.parked then .cas 2 3 else .cas 0 1] l
      let q := if l.bits.locked then l else a
      let n := W.ask .clock q
      if l.bits.locked = false ∧ a.bits = l.bits then r = (1, { a with bits := ⟨true, l.bits.parked⟩ })
      else if t = 0 then r = (0, q)
      else Runs (LockTurn W fl (if 0 < t then min (n.1.r + t) (2 ^ 63 - 1) else 0) ((n.1.r + 1000000 + 2 ^ 63) % 2 ^ 64 - 2 ^ 63)) (q.bits, t, n.2) r) from key _
  intro l
  unfold lockSeen
  simp only [does_cons, does_nil, ACQUIRED, FAILURE]
  obtain ⟨⟨k, w⟩, l1, l2, l3, l4, l5, l6, l7, l8⟩ := l
  have tail (q : M S) : (∃ n, turns (lockTurn W fl (if t > 0 then addTime (W.ask .clock q).1.r t else 0) (wrap ((W.ask .clock q).1.r + 1000000))) n (q.bits, t, (W.ask .clock q).2) = some r) ↔ Runs (LockTurn W fl (if 0 < t then min ((W.ask .clock q).1.r + t) (2 ^ 63 - 1) else 0) (((W.ask .clock q).1.r + 1000000 + 2 ^ 63) % 2 ^ 64 - 2 ^ 63)) (q.bits, t, (W.ask .clock q).2) r := by
    have : (if t > 0 then addTime (W.ask .clock q).1.r t else 0) = (if 0 < t then min ((W.ask .clock q).1.r + t) (2 ^ 63 - 1) else 0) := by
      by_cases h : 0 < t
      · simp only [h, if_true, gt_iff_lt, add_eq _ _ h]
      · simp [h]
    rw [this]
    exact runs_congr (fun s => lock_turn W _ _ _ s) _ _
  cases k
  · have hw : Call.cas (Bits.word ⟨false, w⟩) (Bits.word ⟨true, w⟩) = if w then .cas 2 3 else .cas 0 1 := by cases w <;> rfl
    simp only [casBits, World.act, hw, Bool.not_false, if_true, Bool.false_eq_true, if_false]
    generalize (W.ask (if w = true then Call.cas 2 3 else Call.cas 0 1) _).2 = a
    by_cases h : a.bits = ⟨false, w⟩
    · simp [h, eq_comm]
    · by_cases ht : t = 0
      · simp [h, ht, eq_comm]
      · simp only [h, ht, if_false, and_false, Bool.false_eq_true]
        exact tail a
  · by_cases ht : t = 0
    · simp [ht, eq_comm]
    · simp only [ht, Bool.not_true, Bool.false_eq_true, if_false, if_true, false_and, reduceCtorEq]
      exact tail ⟨⟨true, w⟩, l1, l2, l3, l4, l5, l6, l7, l8⟩
theorem unpark_eq (e : Option Int) (more : Int) (m : M S) : mutexUnpark W e more m = Unparked W e more m := by
  unfold mutexUnpark Unparked
  cases e with
  | none => simp [World.act, Bits.word]
  | some fair =>
    by_cases a : fair < (W.ask .clock m).1.r <;> by_cases b : more = 0 <;> simp [a, b, World.act, Bits.word]
theorem unlock_turn (p : Bits × M S) : unlockTurn W p = UnlockTurn W p := by
  obtain ⟨⟨l, w⟩, m⟩ := p
  cases l
  · simp [unlockTurn, UnlockTurn]
  · cases w
    · simp only [unlockTurn, UnlockTurn, casBits, World.act, Bits.word, does_cons, does_nil]
      simp
      split <;> simp_all
    · simp only [unlockTurn, UnlockTurn, unparkOne, World.act, unpark_eq, does_cons, does_nil]
      by_cases a : (W.ask .unpark m).1.r = 0 <;> simp [a]
theorem try_eq (m : M S) (r : Int × M S) : (∃ n, tryUnlock W n m = some r) ↔ UnlockSays W m r := runs_congr (unlock_turn W) _ _
theorem map_exists {α β : Type} (f : Nat → Option α) (g : α → β) (P : α → Prop) (h : ∀ a, (∃ n, f n = some a) ↔ P a) (b : β) : (∃ n, (f n).map g = some b) ↔ ∃ q, P q ∧ b = g q := by
  constructor
  · rintro ⟨n, e⟩
    cases k : f n with
    | none => rw [k] at e; simp at e
    | some q => rw [k] at e; exact ⟨q, (h q).1 ⟨n, k⟩, by simpa using e.symm⟩
  · rintro ⟨q, p, rfl⟩
    obtain ⟨n, e⟩ := (h q).2 p
    exact ⟨n, by simp [e]⟩
theorem raw_lock_turn (me : Nat) (p : Raw × Bool × M S) : rawLockTurn W me p = RawLockTurn W me p := by
  obtain ⟨⟨l, h⟩, w, m⟩ := p
  cases w with
  | true => by_cases a : (W.ask (.semaWait (-1)) m).1.r = 0 <;> cases l <;> simp [rawLockTurn, RawLockTurn, PARK_OK, a]
  | false =>
    cases l
    · simp only [rawLockTurn, RawLockTurn, casRaw, World.act, Raw.word, does_cons, does_nil]
      simp; split <;> simp_all
    · simp only [rawLockTurn, RawLockTurn, casRaw, World.act, Raw.word, does_cons, does_nil]
      simp; split <;> simp_all
theorem raw_unlock_turn (p : Raw × M S) : rawUnlockTurn W p = RawUnlockTurn W p := by
  obtain ⟨⟨l, h⟩, m⟩ := p
  cases l
  · simp [rawUnlockTurn, RawUnlockTurn, die, World.act]
  · cases h with
    | zero => simp only [rawUnlockTurn, RawUnlockTurn, casRaw, World.act, Raw.word, does_cons, does_nil]; simp; split <;> simp_all
    | succ h => simp only [rawUnlockTurn, RawUnlockTurn, casRaw, World.act, Raw.word, does_cons, does_nil]; simp; split <;> simp_all
theorem event_turn (t : Int) (d : Bool) (m : M S) : eventTurn W t d m = EventTurn W t d m := by
  suffices key : ∀ l : M S, eventSeen W t d l.byte l = (let a := does W [.cas 0 2] l
      let last (m : M S) : M S ⊕ Int × M S := let e := does W [.park 2 t none d, .load] m; .inr (one (e.byte = 1), e)
      if l.byte = 0 then (if a.byte = 0 then last { a with byte := 2 } else .inl a) else if l.byte = 1 then .inr (1, l) else last l) from key _
  intro l
  unfold eventSeen
  simp only [loadByte, casByte, World.act, does_cons, does_nil, one]
  by_cases a : l.byte = 0
  · by_cases b : (W.ask (.cas 0 2) l).2.byte = 0
    · simp only [a, b, if_true, Nat.reduceEqDiff, if_false, Bool.not_true, Bool.false_eq_true]; rfl
    · simp [a, b]
  · by_cases b : l.byte = 1
    · simp [b]
    · simp only [a, b, if_false, Bool.not_true, Bool.false_eq_true]; rfl
theorem half (v : Nat) : v / 2 % 2 ≠ 0 ↔ ¬ v % 4 < 2 := by omega
theorem once_eq (res : Int) (m : M S) : unlockOnce W res m = Once W res m := by
  have key (r : Int) (o n : M S) : (if o.byte / 2 % 2 ≠ 0 then (W.ask .unparkAll n).2 else n) = (if o.byte % 4 < 2 then n else (W.ask .unparkAll n).2) := by
    by_cases h : o.byte % 4 < 2
    · rw [if_pos h, if_neg (by omega)]
    · rw [if_neg h, if_pos (by omega)]
  unfold unlockOnce Once
  by_cases a : res = 0
  · subst a; exact congrArg (Prod.mk _) (key 0 _ _)
  · by_cases b : res = -1
    · subst b; exact congrArg (Prod.mk _) (key 0 _ _)
    · simp [a, b, World.act]
theorem once_turn (arg : Int) (p : Nat × M S) : onceTurn W arg p = OnceTurn W arg p := by
  obtain ⟨v, m⟩ := p
  unfold onceTurn OnceTurn
  simp only [once_eq, casByte, loadByte, World.act, does_cons, does_nil]
  by_cases a : v = 0
  · subst a; by_cases b : (W.ask (.cas 0 1) m).2.byte = 0 <;> simp [b]
  · by_cases b : v = 4
    · simp [b]
    · by_cases c : v % 4 < 2
      · have : v / 2 % 2 = 0 := by omega
        by_cases d : (W.ask (.cas v (v + 2)) m).2.byte = v <;> simp [a, b, c, this, d]
      · have : v / 2 % 2 = 1 := by omega
        simp [a, b, c, this]
theorem try_rec (m : M S) : recTryUnlock W m = RecTryUnlock W m := by
  have key (i : Nat) (o : M S) : (if (if o.thread = i then (1 : Int) else 0) = 0 then ((-1 : Int), o) else if o.level > 0 then (0, { o with level := o.level - 1 }) else (0, W.act .mutexUnlock (storeThread W 0 o))) =
      (if o.thread ≠ i then (-1, o) else match o.level with
        | 0 => (0, does W [.mutexUnlock] (own W 0 o))
        | n + 1 => (0, { o with level := n })) := by
    by_cases a : o.thread = i
    · rcases h : o.level with _ | n
      · simp [a]; rfl
      · simp [a]
    · simp [a]
  exact key _ _
theorem parked_eq (b : RW) (m : M S) : setParkedAndWait W b m = Parked W b m := by
  obtain ⟨w, p, n⟩ := b
  unfold setParkedAndWait Parked
  cases p
  · have : Call.cas (RW.word ⟨w, false, n⟩) (RW.word ⟨w, true, n⟩) = .cas (RW.word ⟨w, false, n⟩) (RW.word ⟨w, false, n⟩ + 2) := by
      congr 1; cases w <;> simp [RW.word] <;> omega
    simp only [casRW, loadRW, World.act, does_cons, does_nil, this, parkedRW]
    by_cases a : (W.ask (.cas (RW.word ⟨w, false, n⟩) (RW.word ⟨w, false, n⟩ + 2)) m).2.rw = ⟨w, false, n⟩ <;> simp [a]
  · simp [parkedRW, loadRW, World.act]
theorem rlock_turn (p : RW × M S) : rlockTurn W p = RLockTurn W p := by
  obtain ⟨⟨w, k, n⟩, m⟩ := p
  cases w <;> cases k <;> simp only [rlockTurn, RLockTurn, parked_eq, casRW, World.act, RW.word, does_cons, does_nil] <;> simp
  split <;> simp_all
theorem wlock_turn (p : RW × M S) : wlockTurn W p = WLockTurn W p := by
  obtain ⟨⟨w, k, n⟩, m⟩ := p
  cases w
  · cases n with
    | zero => cases k <;> simp only [wlockTurn, WLockTurn, casRW, World.act, RW.word, does_cons, does_nil] <;> simp <;> split <;> simp_all
    | succ n => simp [wlockTurn, WLockTurn, parked_eq]
  · simp [wlockTurn, WLockTurn, parked_eq]
theorem seq_turn (p : Nat × M S) : seqTurn W p = SeqTurn W p := by
  obtain ⟨v, m⟩ := p
  unfold seqTurn SeqTurn
  simp only [Lkc.yield, loadSeq, casSeq, World.act, does_cons, does_nil]
  by_cases a : v % 2 = 1
  · simp [a]
  · by_cases b : (W.ask (.cas v ((v + 1) % 2 ^ 32)) m).2.seq = v
    · simp only [a, b, if_false, if_true]
    · simp only [a, b, if_false]; rfl

theorem law : Law (fns : Fns S) := by
  constructor
  case yield => intro W m; rfl
  case lockTimed => intro W t fl m r; exact lock_eq W t fl m r
  case unpark => intro W e more m; exact unpark_eq W e more m
  case tryUnlock => intro W m r; exact try_eq W m r
  case lock => intro W m r; exact map_exists _ _ _ (lock_eq W _ _ m) r
  case unlock => intro W m r; exact map_exists _ _ _ (try_eq W m) r
  case isLocked => intro m; rfl
  case rawLock => intro W me m r; exact map_exists _ _ _ (fun a => runs_congr (raw_lock_turn W me) _ a) r
  case rawUnlock => intro W m r; exact runs_congr (raw_unlock_turn W) _ r
  case isSet => intro W m; rfl
  case notify =>
    intro W m
    have key (a : M S) : (if a.byte = 0 then { a with byte := 1 } else if a.byte = 1 then { a with byte := 1 } else W.act .unparkAll { a with byte := 1 }) = (if a.byte < 2 then { a with byte := 1 } else does W [.unparkAll] { a with byte := 1 }) := by
      by_cases h : a.byte = 0
      · simp [h]
      · by_cases k : a.byte = 1
        · simp [k]
        · have : ¬ a.byte < 2 := by omega
          simp [h, k, this, World.act]
    exact key _
  case waitTimed => intro W t d m r; exact runs_congr (event_turn W t d) m r
  case wait => intro W m r; exact runs_congr (fun s => by rw [event_turn]; rfl) m r
  case unlockOnce => intro W res m; exact once_eq W res m
  case once => intro W arg m r; exact runs_congr (once_turn W arg) _ r
  case ownedBy => intro W t m; rfl
  case recIsLocked => intro W m; rfl
  case recLock =>
    intro W m
    have key (i : Nat) (o : M S) : (if (if o.thread = i then (1 : Int) else 0) ≠ 0 then { o with level := (o.level + 1) % 2 ^ 64 } else storeThread W i (W.act .mutexLock o)) = (if o.thread = i then { o with level := (o.level + 1) % 2 ^ 64 } else own W i (does W [.mutexLock] o)) := by
      by_cases a : o.thread = i
      · simp [a]
      · simp [a]; rfl
    exact key _ _
  case recLockTimed =>
    intro W t fl m r
    have key (i : Nat) (o : M S) : (∃ n, (if (if o.thread = i then (1 : Int) else 0) ≠ 0 then some (ACQUIRED, { o with level := (o.level + 1) % 2 ^ 64 }) else (Lkc.lockTimed W n t fl o).map fun (s, m) => (s, if s = ACQUIRED then storeThread W i m else m)) = some r) ↔
        (if o.thread = i then r = (1, { o with level := (o.level + 1) % 2 ^ 64 }) else ∃ q, LockSays W t fl o q ∧ r = (q.1, if q.1 = 1 then own W i q.2 else q.2)) := by
      by_cases a : o.thread = i
      · simp [a, eq_comm, ACQUIRED]
      · simp only [a, if_false, ne_eq, not_true_eq_false]
        exact map_exists _ _ _ (lock_eq W t fl _) r
    exact key _ _
  case recTryUnlock => intro W m; exact try_rec W m
  case recUnlock =>
    intro W m
    simp only [fns, Lkc.recUnlock, try_rec, die, World.act, does_cons, does_nil]
    have : (RecTryUnlock W m).1 = 0 ∨ (RecTryUnlock W m).1 = -1 := by
      unfold RecTryUnlock; dsimp only; split
      · exact .inr rfl
      · split <;> exact .inl rfl
    rcases this with h | h <;> simp [h]
  case recAtFork => intro W o m; by_cases h : o = 0 <;> simp [fns, Lkc.recAtFork, h, storeThread, own, World.act]
  case setParked => intro W b m; exact parked_eq W b m
  case readerCount =>
    rintro ⟨w, p, n⟩
    simp only [fns, Lkc.readerCount, RW.word, Nat.shiftRight_eq_div_pow]
    cases w <;> cases p <;> simp <;> omega
  case rlock => intro W m r; exact runs_congr (rlock_turn W) _ r
  case runlock =>
    intro W m n h
    have rc (b : RW) : Lkc.readerCount b.word = b.readers := by
      obtain ⟨w, p, n⟩ := b
      simp only [Lkc.readerCount, RW.word, Nat.shiftRight_eq_div_pow]
      cases w <;> cases p <;> simp <;> omega
    have key (a : M S) (h : a.rw.readers = n + 1) : (let bits : RW := { a.rw with readers := a.rw.readers - 1 }; let b := { a with rw := bits }; if Lkc.readerCount bits.word = 0 ∧ bits.parked then W.act .unparkAll b else b) =
        (let b := { a with rw := ⟨a.rw.writer, a.rw.parked, n⟩ }; if n = 0 ∧ a.rw.parked = true then does W [.unparkAll] b else b) := by
      simp only [rc, h, Nat.add_sub_cancel]; rfl
    exact key _ h
  case wlock => intro W m r; exact runs_congr (wlock_turn W) _ r
  case wunlock => intro W m; rfl
  case seqLock => intro W m r; exact runs_congr (seq_turn W) _ r
  case seqAbandon =>
    intro W m
    simp only [fns, Lkc.seqAbandon, loadSeq, storeSeq, seqStore, World.act, does_cons, does_nil]
    have (s : Nat) : (s + (2 ^ 32 - 1)) % 2 ^ 32 = if s % 2 ^ 32 = 0 then 2 ^ 32 - 1 else s % 2 ^ 32 - 1 := by split <;> omega
    simp only [this]; rfl
  case seqUnlock => intro W m; rfl
  case seqBegin =>
    intro W m r
    refine runs_congr (fun s => ?_) _ r
    unfold ReadTurn
    by_cases h : s.1 % 2 = 1
    · have : ¬ s.1 % 2 = 0 := by omega
      simp [h, loadSeq, Lkc.yield, World.act]
    · have : s.1 % 2 = 0 := by omega
      simp [this]
  case seqEnd => intro W p m; rfl
  case seqAfterFork =>
    intro m
    by_cases h : m.seq % 2 = 1
    · simp [fns, Lkc.seqAfterFork, h]
    · have : m.seq % 2 = 0 := by omega
      simp [fns, Lkc.seqAfterFork, this]

end PyLean.CoreLibs.Lkc
