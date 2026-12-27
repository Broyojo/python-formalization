import PyLean.TextLibs.Lh.SizeLaw
import PyLean.TextLibs.Lh.TimeLaw
import PyLean.TextLibs.Lh.RetryLaw
import PyLean.TextLibs.Lh.WrongDefs

/-! What the laws of the handlers exclude: each law is stated for any function in the place of the mirrored one, proved for that one and refuted for others. -/

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run)

/-! ### Rotation by size: a file is taken as a list of records, so the laws of the lists stand for the laws of the files -/

/-- The laws for any other way to put a record into the files -/
def RotationLawOf (g : Nat → Nat → List (List Rc) → Rc → List (List Rc)) : Prop := ∀ (m c : Nat) (rs : List Rc), 0 < c → (∀ r ∈ rs, 0 < r.bytes ∧ r.chars = r.bytes) → let l := rs.foldl (g m c) []
  l.length ≤ c + 1 ∧ (∃ gone, rs = gone ++ l.reverse.flatten) ∧ (l.length ≤ c → rs = l.reverse.flatten) ∧ (0 < m → ∀ x ∈ l, total x < m ∨ x.length = 1)
theorem rotationLawOf_right : RotationLawOf emitL := fun m c rs hc hb => by
  have G := good_files m c hc rs fun r hr => (hb r hr).1
  refine ⟨G.few, G.last, G.all, fun hm x mem => ?_⟩
  rcases G.size hm x mem with h1 | ⟨y, r, rfl, hy⟩
  · exact .inr h1
  · refine .inl ?_
    obtain ⟨g, e⟩ := G.last
    have : r ∈ rs := by rw [e]; simp only [List.mem_append, List.mem_flatten, List.mem_reverse]; exact .inr ⟨_, mem, by simp⟩
    have := (hb r this).2
    simp only [total, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hy ⊢; omega
private def r1 : Rc := ⟨1, 4, 4⟩
private def r2 : Rc := ⟨2, 4, 4⟩
private def r3 : Rc := ⟨3, 4, 4⟩
/-- One backup too many is kept. -/
theorem lhRotation_wrong1 : ¬RotationLawOf (fun m c l r => match l with | [] => [[r]] | x :: t => if 0 < m ∧ total x ≠ 0 ∧ m ≤ total x + r.chars then [r] :: (x :: t).take (c + 1) else (x ++ [r]) :: t) := fun h =>
  absurd (h 5 1 [r1, r2, r3] (by decide) (by decide)).1 (by decide)
/-- The size is looked at after the record, so a file can go over the limit. -/
theorem lhRotation_wrong2 : ¬RotationLawOf (fun m c l r => match l with | [] => [[r]] | x :: t => if 0 < m ∧ m ≤ total x then [r] :: (x :: t).take c else (x ++ [r]) :: t) := fun h =>
  absurd ((h 5 1 [r1, r2] (by decide) (by decide)).2.2.2 (by decide)) (by decide)
/-- The record that begins a new file is lost. -/
theorem lhRotation_wrong3 : ¬RotationLawOf (fun m c l r => match l with | [] => [[r]] | x :: t => if 0 < m ∧ total x ≠ 0 ∧ m ≤ total x + r.chars then [] :: (x :: t).take c else (x ++ [r]) :: t) := fun h =>
  absurd ((h 5 2 [r1, r2] (by decide) (by decide)).2.2.1 (by decide)) (by decide)

/-! ### computeRollover -/

/-- A function for the rollover: from the plan, the zone and now to a time -/
def MidnightLawOf (g : Sched → Zone → Int → Int) : Prop := ∀ (h : Sched) (z : Zone) (now k : Int), h.when_ = cs "MIDNIGHT" → h.utc = true → h.ok → h.interval = k * 86400 → ∃ r, g h z now = r + (k - 1) * 86400 ∧ now < r ∧ h.isEnd r ∧ ∀ q, now < q → h.isEnd q → r ≤ q
def WeekLawOf (g : Sched → Zone → Int → Int) : Prop := ∀ (h : Sched) (z : Zone) (now k : Int), h.weekly = true → h.utc = true → h.ok → h.interval = k * 604800 → ∃ r, g h z now = r + (k - 1) * 604800 ∧ now < r ∧ h.isEnd r ∧ h.dayOf r = h.day ∧
  ∀ q, now < q → h.isEnd q → h.dayOf q = h.day → r ≤ q
theorem roll_inj {h : Sched} {z : Zone} {now r : Int} (e : computeRollover (tmW h z) (.o 0, .int now) () = (.ok (.int r), ())) : h.roll z now = r := by rw [roll_run] at e; injection e with e; injection e with e; injection e
theorem midnightLawOf_right : MidnightLawOf Sched.roll := fun h z now k a b c d => by obtain ⟨r, e, x⟩ := midnightLaw_proven h z now k a b c d; exact ⟨r, roll_inj e, x⟩
theorem weekLawOf_right : WeekLawOf Sched.roll := fun h z now k a b c d => by obtain ⟨r, e, x⟩ := weekLaw_proven h z now k a b c d; exact ⟨r, roll_inj e, x⟩
/-- One interval after now; `midnight` at noon -/
theorem lhMidnight_wrong1 : ¬MidnightLawOf (fun h _ now => now + h.interval) := fun H => by
  obtain ⟨r, e, _, i, _⟩ := H ⟨cs "MIDNIGHT", 0, 86400, true, none⟩ dublin 43200 1 rfl rfl ⟨trivial, by decide, by decide⟩ rfl
  dsimp only at e; obtain rfl : r = 129600 := by omega
  revert i; unfold Sched.isEnd; decide +kernel
/-- Now itself, if it is the moment -/
theorem lhMidnight_wrong2 : ¬MidnightLawOf (fun h z now => if now % 86400 = h.secs % 86400 then now + h.interval - 86400 else h.roll z now) := fun H => by
  obtain ⟨r, e, l, _⟩ := H ⟨cs "MIDNIGHT", 0, 86400, true, none⟩ dublin 86400 1 rfl rfl ⟨trivial, by decide, by decide⟩ rfl
  have k : (if (86400 : Int) % 86400 = Sched.secs ⟨cs "MIDNIGHT", 0, 86400, true, none⟩ % 86400 then (86400 : Int) + 86400 - 86400 else Sched.roll ⟨cs "MIDNIGHT", 0, 86400, true, none⟩ dublin 86400) = 86400 := by decide +kernel
  dsimp only at e; rw [k] at e; omega
/-- The next midnight, whatever the day of the week -/
theorem lhWeek_wrong1 : ¬WeekLawOf (fun h _ now => now + (h.next now).1 + (h.interval - 604800)) := fun H => by
  obtain ⟨r, e, _, _, d, _⟩ := H ⟨cs "W0", 0, 604800, true, none⟩ dublin 0 1 rfl rfl ⟨trivial, by decide, by decide⟩ rfl
  have k : (0 : Int) + (Sched.next ⟨cs "W0", 0, 604800, true, none⟩ 0).1 + (604800 - 604800) = 86400 := by decide +kernel
  dsimp only at e; rw [k] at e; obtain rfl : r = 86400 := by omega
  revert d; unfold Sched.dayOf; decide +kernel
/-- The day of now and not that of the end of the file: with `atTime` in the past of today, it takes today for the day of the week and waits no week. -/
theorem lhWeek_wrong2 : ¬WeekLawOf (fun h _ now => h.days ((now / 86400 + 3) % 7) (now + (h.next now).1)) := fun H => by
  obtain ⟨r, e, _, _, d, _⟩ := H ⟨cs "W3", 3, 604800, true, some (1, 0, 0)⟩ dublin 7200 1 rfl rfl ⟨by decide, by decide, by decide⟩ rfl
  have k : Sched.days ⟨cs "W3", 3, 604800, true, some (1, 0, 0)⟩ ((7200 / 86400 + 3) % 7) (7200 + (Sched.next ⟨cs "W3", 3, 604800, true, some (1, 0, 0)⟩ 7200).1) = 90000 := by decide +kernel
  dsimp only at e; rw [k] at e; obtain rfl : r = 90000 := by omega
  revert d; unfold Sched.dayOf; decide +kernel

/-! ### createSocket, getFilesToDelete -/

def RetryLawOf (g : ∀ {U O : Type}, World U O → O → M U O Unit) : Prop := ∀ (P : RetryOpts) (l : List (Int × Bool)), 0 ≤ P.start → P.start ≤ P.max → 1 ≤ P.factor → ∃ s, l.foldl (fun (m : M Sock X Unit) c => do m; g (rtW P c.1 c.2) (.o 0)) (pure ()) {} = (.ok (), s) ∧ Fits P s (l.foldl (Rule.step P) {})
theorem calls_foldl (P : RetryOpts) : ∀ (l : List (Int × Bool)) (m : M Sock X Unit) (s0 s1 s2 : Sock), m s0 = (.ok (), s1) → calls P l s1 = (.ok (), s2) → l.foldl (fun (m : M Sock X Unit) c => do m; createSocket (rtW P c.1 c.2) (.o 0)) m s0 = (.ok (), s2)
  | [], m, s0, s1, s2, h, h' => by injection h' with _ e; rw [List.foldl_nil, h, ← e]
  | (t, up) :: l, m, s0, s1, s2, h, h' => by
    unfold calls at h'; rw [bind_run] at h'
    rcases x : createSocket (rtW P t up) (.o 0) s1 with ⟨e | u, s3⟩
    · rw [x] at h'; exact absurd (congrArg Prod.fst h') (by simp)
    · rw [x] at h'; exact calls_foldl P l _ s0 s3 s2 (by show (m >>= fun _ => createSocket (rtW P t up) (.o 0)) s0 = _; rw [bind_run, h]; exact x) h'
theorem retryLawOf_right : RetryLawOf createSocket := fun P l h0 h1 h2 => by obtain ⟨s, e, f⟩ := retryLaw_proven P l h0 h1 h2; exact ⟨s, calls_foldl P l _ _ _ s rfl e, f⟩
/-- An attempt at each call, though the wait is not over -/
def createNow {U O : Type} (W : World U O) : O → M U O Unit := fun self => do
  let now ← W.call "time.time()" []
  tryX (do W.setattr "sock" self (← W.call "_.makeSocket()" [self]); W.setattr "retryTime" self W.none) (on W "OSError" fun _ => backOff W self now)
theorem lhRetry_wrong1 : ¬RetryLawOf createNow := fun H => by
  obtain ⟨s, e, f⟩ := H ⟨1, 30, 2⟩ [(0, false), (0, false)] (by decide) (by decide) (by decide)
  have k : (([(0, false), (0, false)] : List (Int × Bool)).foldl (fun (m : M Sock X Unit) c => do m; createNow (rtW ⟨1, 30, 2⟩ c.1 c.2) (.o 0)) (pure ()) {}).2.tries = 2 := by decide +kernel
  rw [e] at k; have := f.tries; rw [k] at this; revert this; decide +kernel
/-- The wait has no maximum. -/
def createFar {U O : Type} (W : World U O) : O → M U O Unit := fun self => do
  let now ← W.call "time.time()" []
  let attempt ← if W.isNone (← W.attr "retryTime" self) = true then pure true else do W.test "_ >= _" [now, ← W.attr "retryTime" self]
  if attempt = true then
    tryX (do W.setattr "sock" self (← W.call "_.makeSocket()" [self]); W.setattr "retryTime" self W.none) (on W "OSError" fun _ => do
      if W.isNone (← W.attr "retryTime" self) = true then W.setattr "retryPeriod" self (← W.attr "retryStart" self)
      else W.setattr "retryPeriod" self (← W.call "_ * _" [← W.attr "retryPeriod" self, ← W.attr "retryFactor" self])
      W.setattr "retryTime" self (← W.call "_ + _" [now, ← W.attr "retryPeriod" self]))
theorem lhRetry_wrong2 : ¬RetryLawOf createFar := fun H => by
  obtain ⟨s, e, f⟩ := H ⟨2, 3, 2⟩ [(0, false), (9, false)] (by decide) (by decide) (by decide)
  have k : (([(0, false), (9, false)] : List (Int × Bool)).foldl (fun (m : M Sock X Unit) c => do m; createFar (rtW ⟨2, 3, 2⟩ c.1 c.2) (.o 0)) (pure ()) {}).2.period = 4 := by decide +kernel
  rw [e] at k; have := f.period (by decide +kernel); rw [k] at this; revert this; decide +kernel

def DeleteLawOf (g : ∀ {U O : Type}, World U O → Nat → O → M U O O) : Prop := ∀ (P : DelOpts) (n : Nat), (∀ a b c, P.le a b = true → P.le b c = true → P.le a c = true) → (∀ a b, (P.le a b || P.le b a) = true) → 0 ≤ P.count → P.names.length < n → ∃ (del keep : List T) (s : List T),
  g (delW P) n (.o 0) [] = (.ok (.lst (del.map .path)), s) ∧ (del ++ keep).Perm (P.names.filter P.own) ∧ (∀ a ∈ del, ∀ b ∈ keep, P.le a b = true) ∧ keep.length = min P.count.toNat (P.names.filter P.own).length
theorem deleteLawOf_right : DeleteLawOf filesToDelete := deleteLaw_proven
private def two : DelOpts := ⟨[cs "a.1", cs "a.2"], cs "a", 1, fun _ => true, fun a b => a.length < b.length || a.length == b.length && a.getLastD 0 ≤ b.getLastD 0⟩
private theorem two_trans : ∀ a b c, two.le a b = true → two.le b c = true → two.le a c = true := by intro a b c; simp only [two, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
private theorem two_total : ∀ a b, (two.le a b || two.le b a) = true := by intro a b; simp only [two, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
/-- The newest files and not the oldest -/
theorem lhDelete_wrong1 : ¬DeleteLawOf deleteNewest := fun H => by
  obtain ⟨del, keep, s, e, p, o, l⟩ := H two 5 two_trans two_total (by decide) (by decide)
  have k : deleteNewest (delW two) 5 (.o 0) [] = (.ok (.lst ((([X.path (cs "a.1"), X.path (cs "a.2")] : List X).mergeSort fun a b => two.le (pathOf a) (pathOf b)).drop 1)), []) := rfl
  rw [List.mergeSort_of_pairwise (by decide +kernel)] at k
  have hd : del = [cs "a.2"] := by
    have k := (e.symm.trans k : ((Except.ok (X.lst (del.map X.path)), s) : Res (List T) X X) = (Except.ok (X.lst [X.path (cs "a.2")]), []))
    injection k with k; injection k with k; injection k with k
    have : (del.map X.path).map pathOf = del := by rw [List.map_map]; exact List.map_id'' (fun _ => rfl) del
    rw [← this, k]; rfl
  subst hd
  have hf : two.names.filter two.own = [cs "a.1", cs "a.2"] := by decide +kernel
  rw [hf] at p
  have m : cs "a.1" ∈ keep := by have := p.mem_iff (a := cs "a.1"); simpa [cs] using this
  exact absurd (o (cs "a.2") (by simp) _ m) (by decide +kernel)
/-- No file, ever -/
theorem lhDelete_wrong2 : ¬DeleteLawOf (fun W _ _ => return W.lst []) := fun H => by
  obtain ⟨del, keep, s, e, p, o, l⟩ := H two 5 two_trans two_total (by decide) (by decide)
  have hd : del = [] := by
    have k : X.lst [] = X.lst (del.map .path) := by injection e with e; injection e
    injection k with k; exact (List.map_eq_nil_iff.1 k.symm)
  subst hd
  have := p.length_eq; rw [List.nil_append, l] at this; revert this; decide +kernel

/-! ### MemoryHandler and QueueListener -/

def MemoryLawOf (g : ∀ {U O : Type}, World U O → Nat → O → M U O Unit) : Prop := ∀ (P : MemOpts) (n : Nat) (rs : List Rc), (∀ r, P.bad r = false) → rs.length < n → ∃ s, g (memW P) n (.o 0) { buf := rs } = (.ok (), s) ∧ s.given = rs ∧ s.buf = []
theorem memoryLawOf_right : MemoryLawOf memFlush := fun P n rs hb hn => ⟨_, memFlush_run P hb n { buf := rs } hn, rfl, rfl⟩
/-- `flush` that leaves the records in the buffer -/
def flushKeeps {U O : Type} (W : World U O) (n : Nat) : O → M U O Unit := fun self => do
  withX W (← W.attr "lock" self) fun _ => do
    if (← W.truth (← W.attr "target" self)) = true then over W n (← W.attr "buffer" self) () fun _ record => do do_ W "_.handle(_)" [← W.attr "target" self, record]
theorem lhMemory_wrong1 : ¬MemoryLawOf flushKeeps := fun H => by
  obtain ⟨s, e, _, b⟩ := H ⟨2, 40, true, fun _ => 0, fun _ => false⟩ 5 [r1] (fun _ => rfl) (by decide)
  have k : (flushKeeps (memW ⟨2, 40, true, fun _ => 0, fun _ => false⟩) 5 (.o 0) { buf := [r1] }).2.buf = [r1] := by decide +kernel
  exact absurd ((congrArg (·.2.buf) e).symm.trans k) (by show s.buf ≠ _; rw [b]; decide)
/-- `flush` that only empties the buffer -/
theorem lhMemory_wrong2 : ¬MemoryLawOf (fun W _ self => bufFlush W self) := fun H => by
  obtain ⟨s, e, g, _⟩ := H ⟨2, 40, true, fun _ => 0, fun _ => false⟩ 5 [r1] (fun _ => rfl) (by decide)
  have k : (bufFlush (memW ⟨2, 40, true, fun _ => 0, fun _ => false⟩) (.o 0) { buf := [r1] }).2.given = [] := by decide +kernel
  exact absurd ((congrArg (·.2.given) e).symm.trans k) (by show s.given ≠ _; rw [g]; decide)

def StopLawOf (g : ∀ {U O : Type}, World U O → O → M U O Unit) : Prop := ∀ (P : QueOpts) (n : Nat) (rs : List Rc), (∀ k r, P.bad k r = false) → P.handlers < n → rs.length < n → ∃ s, g (queW3 P n) (.o 0) { q := rs.map some, open_ := rs.length } = (.ok (), s) ∧
  s.given = rs.flatMap (P.gives (List.range P.handlers)) ∧ s.q = [] ∧ s.thread = false
theorem stopLawOf_right : StopLawOf listenerStop := fun P n rs hb hh hn => by obtain ⟨s, e, g, q, t, _⟩ := stopLaw_proven P n rs [] hb hh hn; exact ⟨s, e, by simpa using g, q, t⟩
/-- `stop` that does not wait for the thread -/
def stopNow {U O : Type} (W : World U O) : O → M U O Unit := fun self => do
  if (← W.truth (← W.attr "_thread" self)) = true then
    do_ W "_.enqueue_sentinel()" [self]
    W.setattr "_thread" self W.none
theorem lhStop_wrong1 : ¬StopLawOf stopNow := fun H => by
  obtain ⟨s, e, g, _⟩ := H ⟨1, fun _ => 0, false, fun _ => 0, true, fun _ _ => false⟩ 5 [r1] (fun _ _ => rfl) (by decide) (by decide)
  have k : (stopNow (queW3 ⟨1, fun _ => 0, false, fun _ => 0, true, fun _ _ => false⟩ 5) (.o 0) { q := [some r1], open_ := 1 }).2.given = [] := by decide +kernel
  have e' : stopNow (queW3 ⟨1, fun _ => 0, false, fun _ => 0, true, fun _ _ => false⟩ 5) (.o 0) { q := [some r1], open_ := 1 } = (.ok (), s) := e
  rw [e'] at k; dsimp only at k; rw [g] at k; revert k; decide +kernel
/-- `stop` that keeps its thread, so that a second `start` is refused -/
def stopKeeps {U O : Type} (W : World U O) : O → M U O Unit := fun self => do
  if (← W.truth (← W.attr "_thread" self)) = true then
    do_ W "_.enqueue_sentinel()" [self]
    do_ W "_.join()" [← W.attr "_thread" self]
theorem lhStop_wrong2 : ¬StopLawOf stopKeeps := fun H => by
  obtain ⟨s, e, _, _, t⟩ := H ⟨1, fun _ => 0, false, fun _ => 0, true, fun _ _ => false⟩ 5 [] (fun _ _ => rfl) (by decide) (by decide)
  have k : (stopKeeps (queW3 ⟨1, fun _ => 0, false, fun _ => 0, true, fun _ _ => false⟩ 5) (.o 0) {}).2.thread = true := by decide +kernel
  have e' : stopKeeps (queW3 ⟨1, fun _ => 0, false, fun _ => 0, true, fun _ _ => false⟩ 5) (.o 0) {} = (.ok (), s) := e
  rw [e'] at k; dsimp only at k; rw [t] at k; revert k; decide
end PyLean.TextLibs.Lh
