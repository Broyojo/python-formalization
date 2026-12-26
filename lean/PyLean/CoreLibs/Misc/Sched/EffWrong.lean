import PyLean.CoreLibs.Misc.Sched.EffSpec
import PyLean.CoreLibs.Misc.Sched.EffTape

/-!
The statements of `EffSpec.lean` leave no choice: `x_unique` says that a function that satisfies one is the mirror, on every
input and in every world. So a wrong function is rejected by running it next to the mirror in the world of `EffTape.lean`;
here are at least three for each row, most of them ones that an earlier statement let through.
-/

namespace PyLean.CoreLibs.Misc.Sched.Eff

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops)

section
variable {σ τ α β : Type}

/-! ### Uniqueness -/

theorem climb_det {L : Loc τ} {lt : Event → Event → EM τ Bool} {size start : Nat} {r r' : Py Unit × τ} :
    ∀ (fuel : Nat) (item : Event) (pos : Nat) (s : τ), ClimbIs L lt size start r fuel item pos s →
      ClimbIs L lt size start r' fuel item pos s → r = r'
  | 0, _, _, _, h, h' => Eq.trans h (Eq.symm h')
  | fuel + 1, _, pos, _, h, h' => by
    by_cases hp : pos ≤ start
    · exact (h.1 hp).trans (h'.1 hp).symm
    · refine then_det (h.2 (by omega)) (h'.2 (by omega)) fun c s a b => ?_
      by_cases hl : (L.get s).length = size
      · cases c
        · exact ((a.2 hl).1 rfl).trans ((b.2 hl).1 rfl).symm
        · exact climb_det fuel _ _ _ ((a.2 hl).2 rfl) ((b.2 hl).2 rfl)
      · exact (a.1 hl).trans (b.1 hl).symm

theorem siftdown_det {L : Loc τ} {lt : Event → Event → EM τ Bool} {start pos : Nat} {s : τ} {r r' : Py Unit × τ}
    (h : SiftdownIs L lt start pos s r) (h' : SiftdownIs L lt start pos s r') : r = r' := by
  by_cases hp : (L.get s).length ≤ pos
  · exact (h.1 hp).trans (h'.1 hp).symm
  · exact climb_det _ _ _ _ (h.2 (by omega)) (h'.2 (by omega))

theorem sink_det {L : Loc τ} {lt : Event → Event → EM τ Bool} {size : Nat} {r r' : Py Nat × τ} :
    ∀ (fuel pos : Nat) (s : τ), SinkIs L lt size r fuel pos s → SinkIs L lt size r' fuel pos s → r = r'
  | 0, _, _, h, h' => Eq.trans h (Eq.symm h')
  | fuel + 1, pos, _, h, h' => by
    by_cases hp : size / 2 ≤ pos
    · exact (h.1 hp).trans (h'.1 hp).symm
    · by_cases h2 : 2 * pos + 2 = size
      · exact sink_det fuel _ _ (h.2.1 (by omega) h2) (h'.2.1 (by omega) h2)
      · refine then_det (h.2.2 (by omega) h2) (h'.2.2 (by omega) h2) fun c s a b => ?_
        by_cases hl : (L.get s).length = size
        · exact sink_det fuel _ _ (a.2 hl _ rfl) (b.2 hl _ rfl)
        · exact (a.1 hl).trans (b.1 hl).symm

theorem siftup_det {L : Loc τ} {lt : Event → Event → EM τ Bool} {pos : Nat} {s : τ} {r r' : Py Unit × τ}
    (h : SiftupIs L lt pos s r) (h' : SiftupIs L lt pos s r') : r = r' := by
  by_cases hp : (L.get s).length ≤ pos
  · exact (h.1 hp).trans (h'.1 hp).symm
  · obtain ⟨q, q1, q2⟩ := h.2 (by omega)
    obtain ⟨q', q1', q2'⟩ := h'.2 (by omega)
    obtain rfl := sink_det _ _ _ q1 q1'
    exact then_det q2 q2' fun _ _ a b => siftdown_det a b

theorem pop_det {L : Loc τ} {lt : Event → Event → EM τ Bool} {s : τ} {r r' : Py Event × τ} (h : PopIs L lt s r)
    (h' : PopIs L lt s r') : r = r' := by
  cases hl : L.get s with
  | nil => exact (h.1 hl).trans (h'.1 hl).symm
  | cons first l =>
    rcases List.eq_nil_or_concat l with rfl | ⟨rest, last, rfl⟩
    · exact (h.2.1 _ hl).trans (h'.2.1 _ hl).symm
    · have e : L.get s = first :: rest ++ [last] := by rw [hl, List.concat_eq_append]; rfl
      obtain ⟨q, q1, q2⟩ := h.2.2 _ _ _ e
      obtain ⟨q', q1', q2'⟩ := h'.2.2 _ _ _ e
      obtain rfl := siftup_det q1 q1'
      exact then_det q2 q2' fun _ _ a b => a.trans b.symm

theorem siftups_det {L : Loc τ} {lt : Event → Event → EM τ Bool} {r r' : Py Unit × τ} : ∀ (l : List Nat) (s : τ),
    SiftupsIs L lt r l s → SiftupsIs L lt r' l s → r = r'
  | [], _, h, h' => Eq.trans h (Eq.symm h')
  | _ :: l, _, ⟨_, q1, q2⟩, ⟨_, q1', q2'⟩ => by
    obtain rfl := siftup_det q1 q1'
    exact then_det q2 q2' fun _ s a b => siftups_det l s a b

theorem itemsEq_det {W : World σ} {r r' : Py Bool × St σ} : ∀ (xs ys : List Item) (s : St σ),
    ItemsEqIs W r xs ys s → ItemsEqIs W r' xs ys s → r = r'
  | [], _, _, h, h' => Eq.trans h (Eq.symm h')
  | _ :: _, [], _, h, h' => Eq.trans h (Eq.symm h')
  | _ :: xs, _ :: ys, _, h, h' => eq_det h h' fun e s a b => by
    cases e
    · exact (a.2 rfl).trans (b.2 rfl).symm
    · exact itemsEq_det xs ys s (a.1 rfl) (b.1 rfl)

theorem argEq_det {W : World σ} {a : Event} {x : Arg} {s : St σ} {r r' : Py Bool × St σ} (h : ArgEqIs W a x s r)
    (h' : ArgEqIs W a x s r') : r = r' := by
  cases x with
  | event e =>
    by_cases hs : a.self = e.self
    · exact (h.1 hs).trans (h'.1 hs).symm
    · exact itemsEq_det _ _ _ (h.2 hs) (h'.2 hs)
  | other o =>
    by_cases hs : a.self = o
    · exact (h.1 hs).trans (h'.1 hs).symm
    · exact (h.2 hs).trans (h'.2 hs).symm

theorem remove_det {W : World σ} {x : Arg} {r r' : Py Unit × St σ} : ∀ (fuel i : Nat) (s : St σ),
    RemoveIs W x r fuel i s → RemoveIs W x r' fuel i s → r = r'
  | 0, _, _, h, h' => Eq.trans h (Eq.symm h')
  | fuel + 1, i, s, h, h' => by
    cases ha : s.1.queue[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 ha
      exact (h.1 this).trans (h'.1 this).symm
    | some a =>
      obtain ⟨q, q1, q2⟩ := h.2 a ha
      obtain ⟨q', q1', q2'⟩ := h'.2 a ha
      obtain rfl := argEq_det q1 q1'
      refine then_det q2 q2' fun c s a b => ?_
      cases c
      · exact remove_det fuel _ _ (a.2 rfl) (b.2 rfl)
      · exact (a.1 rfl).trans (b.1 rfl).symm

theorem run_det {W : World σ} {lt : Event → Event → EM (St σ) Bool} {tf df bl : Ref} {R R' : Py Ref × St σ} :
    ∀ (fuel : Nat) (s : St σ), RunThen W lt tf df bl R fuel s → RunThen W lt tf df bl R' fuel s → R = R'
  | 0, _, h, h' => Eq.trans h (Eq.symm h')
  | fuel + 1, s, h, h' => by
    cases hq : s.1.queue with
    | nil => exact (h.1 hq).trans (h'.1 hq).symm
    | cons ev rest =>
      refine then_det (h.2 _ _ hq) (h'.2 _ _ hq) fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun c s a b => ?_
      cases c
      · obtain ⟨r, r1, r2⟩ := a.2 rfl
        obtain ⟨r', r1', r2'⟩ := b.2 rfl
        obtain rfl := pop_det r1 r1'
        exact then_det r2 r2' fun _ _ a b => then_det a b fun _ _ a b => then_det a b fun _ _ a b => run_det fuel _ a b
      · refine then_det (a.1 rfl) (b.1 rfl) fun c s a b => ?_
        cases c
        · exact (a.1 rfl).trans (b.1 rfl).symm
        · exact then_det (a.2 rfl) (b.2 rfl) fun _ _ a b => then_det a b fun _ _ a b => run_det fuel _ a b

theorem pops_det {W : World σ} {lt : Event → Event → EM (St σ) Bool} {R R' : Py (List Event) × St σ} :
    ∀ (n : Nat) (acc : List Event) (s : List Event × St σ), PopsThen W lt R n acc s → PopsThen W lt R' n acc s → R = R'
  | 0, _, _, h, h' => Eq.trans h (Eq.symm h')
  | n + 1, acc, s, ⟨r, r1, r2, r3, r4⟩, ⟨r', r1', r2', r3', r4'⟩ => by
    obtain rfl := pop_det r1 r1'
    rcases r with ⟨e | v, t⟩
    · cases hs : W.isStop e
      · exact (r3 e t rfl hs).trans (r3' e t rfl hs).symm
      · exact (r2 e t rfl hs).trans (r2' e t rfl hs).symm
    · exact pops_det n _ _ (r4 v t rfl) (r4' v t rfl)

theorem init_unique {f : {σ : Type} → World σ → Option Ref → Option Ref → EM (St σ) Unit} (h : InitIs f) (W : World σ)
    (tf df : Option Ref) (s : St σ) : f W tf df s = initE W tf df s := by
  obtain ⟨t, d, e, h1, h2, h3, h4⟩ := h σ W tf df s.1 s.2
  have ht : t = tf.getD W.monotonic := by cases tf with | none => exact h1 rfl | some g => exact h2 g rfl
  have hd : d = df.getD W.sleep := by cases df with | none => exact h3 rfl | some g => exact h4 g rfl
  subst ht hd
  exact e

theorem empty_unique {f : {σ : Type} → EM (St σ) Bool} (h : EmptyIs f) (s : St σ) : f s = emptyE s := by
  obtain ⟨b, e, hb⟩ := h σ s.1 s.2
  obtain ⟨b', e', hb'⟩ := emptyBody_proven σ s.1 s.2
  have : b = b' := Bool.eq_iff_iff.2 (hb.trans hb'.symm)
  subst this
  exact e.trans e'.symm

theorem enterabs_unique {f : {σ : Type} → World σ → Ref → Ref → Ref → Option Ref → Option Ref → EM (St σ) Event}
    (h : EnterabsIs f) (W : World σ) (time priority action : Ref) (argument kwargs : Option Ref) (s : St σ) :
    f W time priority action argument kwargs s = enterabsE W time priority action argument kwargs s := by
  have go : ∀ (kw : Ref) (s1 : σ), (∀ k, kwargs = some k → kw = k ∧ s1 = s.2) → (kwargs = none → (kw, s1) = W.newDict s.2) →
      f W time priority action argument kwargs s = enterabsE W time priority action argument kwargs s := fun kw s1 h1 h2 => by
    obtain ⟨r, r1, r2⟩ := h σ W time priority action argument kwargs s.1 s.2 _ (eventLt_compares W) kw s1 h1 h2 _ rfl
    obtain ⟨r', r1', r2'⟩ :=
      enterabsBody_proven σ W time priority action argument kwargs s.1 s.2 _ (eventLt_compares W) kw s1 h1 h2 _ rfl
    obtain rfl := siftdown_det r1 r1'
    exact then_det r2 r2' fun _ _ a b => a.trans b.symm
  cases hk : kwargs with
  | none => rw [← hk]; exact go _ _ (by simp [hk]) (fun _ => rfl)
  | some k => rw [← hk]; exact go k s.2 (by rintro k' hk'; rw [hk] at hk'; cases hk'; exact ⟨rfl, rfl⟩) (by simp [hk])

theorem cancel_unique {f : {σ : Type} → World σ → Nat → Arg → EM (St σ) Unit} (h : CancelIs f) (W : World σ) (fuel : Nat)
    (x : Arg) (s : St σ) : f W fuel x s = cancelE W fuel x s := by
  obtain ⟨r, r1, r2⟩ := h σ W fuel x s _ (eventLt_compares W)
  obtain ⟨r', r1', r2'⟩ := cancelBody_proven σ W fuel x s _ (eventLt_compares W)
  obtain rfl := remove_det _ _ _ r1 r1'
  exact then_det r2 r2' fun _ _ a b => siftups_det _ _ a b

theorem run_unique {f : {σ : Type} → World σ → Nat → Ref → EM (St σ) Ref} (h : RunIs f) (W : World σ) (fuel : Nat)
    (blocking : Ref) (s : St σ) : f W fuel blocking s = runE W fuel blocking s :=
  run_det _ _ (h σ W fuel blocking s _ (eventLt_compares W)) (runBody_proven σ W fuel blocking s _ (eventLt_compares W))

theorem queue_unique {f : {σ : Type} → World σ → EM (St σ) (List Event)} (h : QueueIs f) (W : World σ) (s : St σ) :
    f W s = queueE W s :=
  pops_det _ _ _ (h σ W s _ (eventLt_compares W)) (queueBody_proven σ W s _ (eventLt_compares W))

end

/-! ### Wrong functions -/

namespace Wrong
open Tape

variable {σ : Type}

/-- An event with number `n`; its identity is `1000 + n`. -/
def ev (t p n : Nat) : Event := ⟨1000 + n, t, p, n, 20, 1, 300⟩

/-- A scheduler with these events. -/
def st (q : List Event) (tape : List Out) : St TS := (⟨q, 7, 4, 5⟩, ⟨tape, [], 0, 7, 0, q⟩)

def raises : Out := ⟨[], .exc (.valueError "x")⟩
def stops : Out := ⟨[], .exc .stopIteration⟩

/-- What a wrong function gets wrong: the outcome, the attributes, or the number of calls. -/
def view {α : Type} (r : Py α × St TS) : Py α × Attrs × Nat := (r.1, r.2.1, r.2.2.log.length)

theorem no {α : Type} [DecidableEq α] {r r' : Py α × St TS} (h : r = r') (hv : view r ≠ view r') : False := hv (by rw [h])

/-! #### `__init__` -/

/-- The numbers go on from where they were. -/
def initShared (W : World σ) (tf df : Option Ref) : EM (St σ) Unit := fun s =>
  (.ok (), (⟨[], s.1.seq, tf.getD W.monotonic, df.getD W.sleep⟩, s.2))
def initSwapped (W : World σ) (tf df : Option Ref) : EM (St σ) Unit := initE W df tf
/-- The functions given are not used. -/
def initDefaults (W : World σ) (_ _ : Option Ref) : EM (St σ) Unit := initE W none none
def initKeepsQueue (W : World σ) (tf df : Option Ref) : EM (St σ) Unit := fun s =>
  (.ok (), (⟨s.1.queue, 0, tf.getD W.monotonic, df.getD W.sleep⟩, s.2))

theorem initShared_wrong : ¬InitIs initShared := fun h => no (init_unique h (world 0) none none (st [] [])) (by decide)
theorem initSwapped_wrong : ¬InitIs initSwapped := fun h =>
  no (init_unique h (world 0) (some 4) (some 5) (st [] [])) (by decide)
theorem initDefaults_wrong : ¬InitIs initDefaults := fun h =>
  no (init_unique h (world 0) (some 4) none (st [] [])) (by decide)
theorem initKeepsQueue_wrong : ¬InitIs initKeepsQueue := fun h =>
  no (init_unique h (world 0) none none (st [ev 11 11 0] [])) (by decide)

/-! #### `enterabs` -/

/-- A comparison that raises takes the event out again and gives its number back. -/
def enterRollback (W : World σ) (t p a : Ref) (arg kw : Option Ref) : EM (St σ) Event := fun s =>
  match enterabsE W t p a arg kw s with
  | (.error e, s') => (.error e, (s.1, s'.2))
  | r => r
/-- The event is only appended. -/
def enterAppend (W : World σ) (t p a : Ref) (arg kw : Option Ref) : EM (St σ) Event := fun s =>
  match enterabsE W t p a arg kw s with
  | (.ok e, s') => (.ok e, ({ s'.1 with queue := s.1.queue ++ [e] }, s'.2))
  | r => r
/-- One dict for all events entered without `kwargs`. -/
def enterSharedDict (W : World σ) (t p a : Ref) (arg kw : Option Ref) : EM (St σ) Event := enterabsE W t p a arg (some (kw.getD W.none))
/-- The number is not used up when a comparison raises. -/
def enterNumberLate (W : World σ) (t p a : Ref) (arg kw : Option Ref) : EM (St σ) Event := fun s =>
  match enterabsE W t p a arg kw s with
  | (.error e, s') => (.error e, ({ s'.1 with seq := s.1.seq }, s'.2))
  | r => r

theorem enterRollback_wrong : ¬EnterabsIs enterRollback := fun h =>
  no (enterabs_unique h (world 0) 11 11 20 none none (st [ev 12 11 0] [raises])) (by decide)
theorem enterAppend_wrong : ¬EnterabsIs enterAppend := fun h =>
  no (enterabs_unique h (world 0) 11 11 20 none none (st [ev 12 11 0] [])) (by decide)
theorem enterSharedDict_wrong : ¬EnterabsIs enterSharedDict := fun h =>
  no (enterabs_unique h (world 0) 11 11 20 none none (st [] [])) (by decide)
theorem enterNumberLate_wrong : ¬EnterabsIs enterNumberLate := fun h =>
  no (enterabs_unique h (world 0) 11 11 20 none none (st [ev 12 11 0] [raises])) (by decide)

/-! #### `cancel` -/

/-- The rest is not made a heap again. -/
def cancelNoHeapify (W : World σ) (fuel : Nat) (x : Arg) : EM (St σ) Unit := removeE W x fuel 0
/-- An event that is not there is no error. -/
def cancelQuiet (W : World σ) (fuel : Nat) (x : Arg) : EM (St σ) Unit := fun s =>
  match cancelE W fuel x s with
  | (.error (.valueError _), s) => (.ok (), s)
  | r => r
/-- A comparison that raises brings the event back. -/
def cancelRestore (W : World σ) (fuel : Nat) (x : Arg) : EM (St σ) Unit := fun s =>
  match cancelE W fuel x s with
  | (.error e, s') => (.error e, ({ s'.1 with queue := s.1.queue }, s'.2))
  | r => r
/-- `==` also for the same object, as the earlier model had it. -/
def cancelNoIdentity (W : World σ) (fuel : Nat) (x : Arg) : EM (St σ) Unit := do
  if let .event e := x then
    if let .obj t :: _ := e.items then
      let r ← W.cmp .eq t t
      if !(← W.truth r) then raise notInList
  cancelE W fuel x

theorem cancelNoHeapify_wrong : ¬CancelIs cancelNoHeapify := fun h =>
  no (cancel_unique h (world 0) 9 (.event (ev 11 11 0)) (st [ev 11 11 0, ev 14 11 1, ev 12 11 2, ev 15 11 3] [])) (by decide)
theorem cancelQuiet_wrong : ¬CancelIs cancelQuiet := fun h =>
  no (cancel_unique h (world 0) 9 (.event (ev 11 11 0)) (st [] [])) (by decide)
theorem cancelRestore_wrong : ¬CancelIs cancelRestore := fun h =>
  no (cancel_unique h (world 0) 9 (.event (ev 11 11 0)) (st [ev 11 11 0, ev 14 11 1, ev 12 11 2] [raises])) (by decide)
theorem cancelNoIdentity_wrong : ¬CancelIs cancelNoIdentity := fun h =>
  no (cancel_unique h (world 0) 9 (.event (ev 11 11 0)) (st [ev 11 11 0] [⟨[], .bool false⟩])) (by decide)

/-! #### `empty` -/

def emptyNot : EM (St σ) Bool := fun s => (.ok (decide (s.1.queue.length ≠ 0)), s)
/-- True when nothing was ever entered: right on every state without a run or a cancel. -/
def emptyNever : EM (St σ) Bool := fun s => (.ok (decide (s.1.seq = 0)), s)
/-- The right answer, but the queue is emptied. -/
def emptyClears : EM (St σ) Bool := fun s => (.ok (decide (s.1.queue = [])), ({ s.1 with queue := [] }, s.2))

theorem emptyNot_wrong : ¬EmptyIs emptyNot := fun h => no (empty_unique h (st [] [])) (by decide)
theorem emptyNever_wrong : ¬EmptyIs emptyNever := fun h => no (empty_unique h (st [] [])) (by decide)
theorem emptyClears_wrong : ¬EmptyIs emptyClears := fun h => no (empty_unique h (st [ev 11 11 0] [])) (by decide)

/-! #### `run` -/

/-- The loop with the parts that the wrong functions change. -/
def loop (W : World σ) (delay0 : Bool) (again : Bool) (reread popped : Bool) (tf df bl : Ref) : Nat → EM (St σ) Ref
  | 0 => raise .modelFuel
  | fuel + 1 => fun s =>
    match s.1.queue with
    | [] => (.ok W.none, s)
    | ev :: _ => (do
      let now ← W.call (if reread then s.1.timefunc else tf) []
      let c ← W.cmp .gt ev.time now
      if ← W.truth c then
        if !(← W.truth bl) then W.sub ev.time now
        else do
          let d ← W.sub ev.time now
          let _ ← W.call df [d]
          if again then loop W delay0 again reread popped tf df bl fuel else pure W.none
      else do
        let e ← heappopE qLoc (eventLt W)
        let e := if popped then e else ev
        let _ ← W.callEx e.action e.argument e.kwargs
        if delay0 then
          let _ ← W.call df [W.zero]
        loop W delay0 again reread popped tf df bl fuel : EM (St σ) Ref) s

/-- No `delayfunc(0)` after an action. -/
def runNoYield (W : World σ) (fuel : Nat) (bl : Ref) : EM (St σ) Ref := fun s =>
  loop W false true false false s.1.timefunc s.1.delayfunc bl fuel s
/-- Leaves after one delay. -/
def runOneDelay (W : World σ) (fuel : Nat) (bl : Ref) : EM (St σ) Ref := fun s =>
  loop W true false false false s.1.timefunc s.1.delayfunc bl fuel s
/-- Reads `self.timefunc` in every pass. -/
def runReread (W : World σ) (fuel : Nat) (bl : Ref) : EM (St σ) Ref := fun s =>
  loop W true true true false s.1.timefunc s.1.delayfunc bl fuel s
/-- Runs the action of the event that was popped, not of the one it looked at. -/
def runPopped (W : World σ) (fuel : Nat) (bl : Ref) : EM (St σ) Ref := fun s =>
  loop W true true false true s.1.timefunc s.1.delayfunc bl fuel s
/-- Never waits. -/
def runNoWait (W : World σ) (fuel : Nat) (_ : Ref) : EM (St σ) Ref := runE W fuel W.none

theorem runNoYield_wrong : ¬RunIs runNoYield := fun h => no (run_unique h (world 0) 9 8 (st [ev 10 11 0] [])) (by decide)
theorem runOneDelay_wrong : ¬RunIs runOneDelay := fun h => no (run_unique h (world 0) 9 8 (st [ev 11 11 0] [])) (by decide)
/-- The action of the first event replaces `timefunc`. -/
theorem runReread_wrong : ¬RunIs runReread := fun h =>
  no (run_unique h (world 1) 9 9 (st [ev 10 11 0, ev 11 11 1] [⟨[], .dflt⟩, ⟨[], .dflt⟩, ⟨[], .dflt⟩, ⟨[.setTime 5], .dflt⟩]))
    (by decide +kernel)
/-- The clock enters an earlier event, which is the one popped. -/
theorem runPopped_wrong : ¬RunIs runPopped := fun h =>
  absurd (congrArg (·.2.2.log) (run_unique h (world 1) 9 8 (st [ev 11 11 0] [⟨[.enter 10 11 21 none none], .res 9⟩])))
    (by decide +kernel)
theorem runNoWait_wrong : ¬RunIs runNoWait := fun h => no (run_unique h (world 0) 9 8 (st [ev 11 11 0] [])) (by decide)

/-! #### `queue` -/

/-- Pops from `_queue` itself. -/
def queueDrains (W : World σ) : EM (St σ) (List Event) := fun s =>
  match queueE W s with
  | (.ok l, s) => (.ok l, ({ s.1 with queue := [] }, s.2))
  | r => r
/-- The heap as it is. -/
def queueRaw (_ : World σ) : EM (St σ) (List Event) := fun s => (.ok s.1.queue, s)
/-- The first event that cannot be compared ends the list. -/
def queueSwallow (W : World σ) : EM (St σ) (List Event) := fun s =>
  match queueE W s with
  | (.error _, s) => (.ok [], s)
  | r => r
/-- A `StopIteration` of a comparison comes out. -/
def queueStop (W : World σ) : EM (St σ) (List Event) := fun s =>
  match queueE W s with
  | (.ok l, s') => (if l.length < s.1.queue.length then .error .stopIteration else .ok l, s')
  | r => r

theorem queueDrains_wrong : ¬QueueIs queueDrains := fun h => no (queue_unique h (world 0) (st [ev 11 11 0] [])) (by decide)
theorem queueRaw_wrong : ¬QueueIs queueRaw := fun h =>
  no (queue_unique h (world 0) (st [ev 11 11 0, ev 13 11 1, ev 12 11 2] [])) (by decide)
theorem queueSwallow_wrong : ¬QueueIs queueSwallow := fun h =>
  no (queue_unique h (world 0) (st [ev 11 11 0, ev 13 11 1, ev 12 11 2] [raises])) (by decide)
theorem queueStop_wrong : ¬QueueIs queueStop := fun h =>
  no (queue_unique h (world 0) (st [ev 11 11 0, ev 13 11 1, ev 12 11 2] [stops])) (by decide)

end Wrong

end PyLean.CoreLibs.Misc.Sched.Eff
