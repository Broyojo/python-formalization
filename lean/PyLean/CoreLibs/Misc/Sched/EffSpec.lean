import PyLean.CoreLibs.Misc.Sched.Eff

/-!
The exact outcomes of the functions of `Eff.lean`. `Then r R k` (CoreLibs/Functools/Eff.lean) says that an exception of the
operation `r` is the outcome `R`, in the state it leaves, and that `k` holds after a value. The relations `...Is ... r` say
that `r` is the outcome of a step. Each statement fixes the outcome on every input and in every world (`EffWrong.lean`);
`EffHeap.lean` says what follows for the order of the events.
-/

namespace PyLean.CoreLibs.Misc.Sched.Eff

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise Then Stops then_run bind_run pure_run raise_run ite_run)

section
variable {σ τ α β : Type}

theorem then_self {r : Py α × σ} {k : α → σ → Prop} (h : ∀ a s, r = (.ok a, s) → k a s) : Then r r k :=
  ⟨fun _ _ h => h, h⟩

theorem then_cases {r : Py α × τ} {R : Py β × τ} {g : α → τ → Py β × τ} {k : α → τ → Prop}
    (hR : R = match r with | (.error e, s) => (.error e, s) | (.ok a, s) => g a s) (h : ∀ a s, R = g a s → k a s) :
    Then r R k := by
  subst hR
  exact ⟨fun e s hr => by rw [hr], fun a s hr => h a s (by rw [hr])⟩

/-! ### Comparison of two events -/

/-- `R` starts with the test whether two items are equal: the same object is, else the truth of what `==` gives. -/
def EqThen (W : World σ) (x y : Item) (s : St σ) (R : Py β × St σ) (k : Bool → St σ → Prop) : Prop :=
  match x, y with
  | .obj a, .obj b => (a = b → k true s) ∧ (a ≠ b → Then (W.cmp .eq a b s) R fun r s => Then (W.truth r s) R k)
  | .seq m, .seq n => k (decide (m = n)) s
  | _, _ => k false s

/-- `r` is the outcome of `a < b` for two events with these items: the first items that are not equal decide, by the truth of
`<`, and no item after them is looked at. If all are equal it is `False`. -/
def LtIs (W : World σ) (r : Py Bool × St σ) : List Item → List Item → St σ → Prop
  | x :: xs, y :: ys, s => EqThen W x y s r fun e s =>
    (e = true → LtIs W r xs ys s) ∧
    (e = false → match x, y with
      | .obj a, .obj b => Then (W.cmp .lt a b s) r fun o s => r = W.truth o s
      | .seq m, .seq n => r = (.ok (decide (m < n)), s)
      | _, _ => r = (.ok false, s))
  | _, _, s => r = (.ok false, s)

/-- `lt` is `a < b` on events. -/
def Compares (W : World σ) (lt : Event → Event → EM (St σ) Bool) : Prop :=
  ∀ a b s, LtIs W (lt a b s) a.items b.items s

/-- `r` is the outcome of `a == b` for two events with these items. -/
def ItemsEqIs (W : World σ) (r : Py Bool × St σ) : List Item → List Item → St σ → Prop
  | x :: xs, y :: ys, s => EqThen W x y s r fun e s =>
    (e = true → ItemsEqIs W r xs ys s) ∧ (e = false → r = (.ok false, s))
  | _, _, s => r = (.ok true, s)

theorem eq_then {W : World σ} {x y : Item} {f : Bool → EM (St σ) β} {s : St σ} {R : Py β × St σ} {k : Bool → St σ → Prop}
    (hR : R = (itemEq W x y >>= f) s) (h : ∀ b s', R = f b s' → k b s') : EqThen W x y s R k := by
  cases x with
  | seq m =>
    cases y with
    | seq n => exact h _ _ hR
    | obj b => exact h _ _ hR
  | obj a =>
    cases y with
    | seq n => exact h _ _ hR
    | obj b =>
      refine ⟨fun hab => h _ _ (by simpa [itemEq, hab, bind_run, pure_run] using hR), fun hab => ?_⟩
      simp only [itemEq, if_neg hab] at hR
      refine ⟨fun e s' he => by simpa [bind_run, he] using hR, fun r s' hr => ⟨fun e s2 he => ?_, fun b s2 hb => h _ _ ?_⟩⟩
      · simpa [bind_run, hr, he] using hR
      · simpa [bind_run, hr, hb] using hR

theorem itemsLt_is (W : World σ) : ∀ (xs ys : List Item) (s : St σ), LtIs W (itemsLt W xs ys s) xs ys s
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, s => by
    refine eq_then (f := fun e => if e = true then itemsLt W xs ys else itemLt W x y) rfl fun e s' he => ⟨?_, ?_⟩
    · rintro rfl
      rw [he]; exact itemsLt_is W xs ys s'
    · rintro rfl
      rw [he]
      cases x <;> cases y
      · exact then_run (m := W.cmp .lt _ _) (f := W.truth) rfl fun _ _ _ h => h
      · rfl
      · rfl
      · rfl

theorem eventLt_compares (W : World σ) : Compares W (eventLt W) := fun a b s => itemsLt_is W a.items b.items s

theorem itemsEq_is (W : World σ) : ∀ (xs ys : List Item) (s : St σ), ItemsEqIs W (itemsEq W xs ys s) xs ys s
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: xs, y :: ys, s => by
    refine eq_then (f := fun e => if e = true then itemsEq W xs ys else pure false) rfl fun e s' he => ⟨?_, ?_⟩
    · rintro rfl
      rw [he]; exact itemsEq_is W xs ys s'
    · rintro rfl
      exact he

/-! ### The heap functions -/

/-- `r` is the outcome of moving `item`, which is at `pos`, up to its place: while `pos` is after `start` it is compared
with its parent, and changes places with it when it is smaller. The list is read again after the comparison, and one of
another length is a `RuntimeError`. -/
def ClimbIs (L : Loc τ) (lt : Event → Event → EM τ Bool) (size start : Nat) (r : Py Unit × τ) :
    Nat → Event → Nat → τ → Prop
  | 0, _, _, s => r = (.ok (), s)
  | fuel + 1, item, pos, s =>
    (pos ≤ start → r = (.ok (), s)) ∧
    (start < pos → Then (lt item (at' (L.get s) ((pos - 1) / 2)) s) r fun smaller s =>
      ((L.get s).length ≠ size → r = (.error sizeErr, s)) ∧
      ((L.get s).length = size →
        (smaller = false → r = (.ok (), s)) ∧
        (smaller = true → ClimbIs L lt size start r fuel (at' (L.get s) pos) ((pos - 1) / 2)
          (L.set (swap (L.get s) ((pos - 1) / 2) pos) s))))

def SiftdownIs (L : Loc τ) (lt : Event → Event → EM τ Bool) (start pos : Nat) (s : τ) (r : Py Unit × τ) : Prop :=
  ((L.get s).length ≤ pos → r = (.error indexErr, s)) ∧
  (pos < (L.get s).length → ClimbIs L lt (L.get s).length start r pos (at' (L.get s) pos) pos s)

/-- `r` is the outcome of moving the item at `pos` down to a leaf, each time changing places with the smaller child, the
right one unless the left one is less. It gives the position of the leaf. -/
def SinkIs (L : Loc τ) (lt : Event → Event → EM τ Bool) (size : Nat) (r : Py Nat × τ) : Nat → Nat → τ → Prop
  | 0, pos, s => r = (.ok pos, s)
  | fuel + 1, pos, s =>
    (size / 2 ≤ pos → r = (.ok pos, s)) ∧
    (pos < size / 2 → 2 * pos + 2 = size → SinkIs L lt size r fuel (2 * pos + 1) (L.set (swap (L.get s) (2 * pos + 1) pos) s)) ∧
    (pos < size / 2 → 2 * pos + 2 ≠ size →
      Then (lt (at' (L.get s) (2 * pos + 1)) (at' (L.get s) (2 * pos + 2)) s) r fun left s =>
        ((L.get s).length ≠ size → r = (.error sizeErr, s)) ∧
        ((L.get s).length = size → ∀ child, child = (if left then 2 * pos + 1 else 2 * pos + 2) →
          SinkIs L lt size r fuel child (L.set (swap (L.get s) child pos) s)))

def SiftupIs (L : Loc τ) (lt : Event → Event → EM τ Bool) (pos : Nat) (s : τ) (r : Py Unit × τ) : Prop :=
  ((L.get s).length ≤ pos → r = (.error indexErr, s)) ∧
  (pos < (L.get s).length → ∃ q, SinkIs L lt (L.get s).length q (L.get s).length pos s ∧
    Then q r fun leaf s => SiftdownIs L lt pos leaf s r)

/-- `r` is the outcome of `heapq.heappop`: the first item, whose place the last one takes and is sifted from there. -/
def PopIs (L : Loc τ) (lt : Event → Event → EM τ Bool) (s : τ) (r : Py Event × τ) : Prop :=
  (L.get s = [] → r = (.error indexErr, s)) ∧
  (∀ e, L.get s = [e] → r = (.ok e, L.set [] s)) ∧
  (∀ first rest last, L.get s = first :: rest ++ [last] →
    ∃ q, SiftupIs L lt 0 (L.set (last :: rest) s) q ∧ Then q r fun _ s => r = (.ok first, s))

/-- `r` is the outcome of `siftup` at these positions, one after the other. -/
def SiftupsIs (L : Loc τ) (lt : Event → Event → EM τ Bool) (r : Py Unit × τ) : List Nat → τ → Prop
  | [], s => r = (.ok (), s)
  | i :: l, s => ∃ q, SiftupIs L lt i s q ∧ Then q r fun _ s => SiftupsIs L lt r l s

theorem downLoop_is (L : Loc τ) (lt : Event → Event → EM τ Bool) (size start : Nat) :
    ∀ (fuel : Nat) (item : Event) (pos : Nat) (s : τ),
      ClimbIs L lt size start (downLoop L lt size start fuel item pos s) fuel item pos s
  | 0, _, _, _ => rfl
  | fuel + 1, item, pos, s => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [downLoop]; rw [if_neg (by omega)]
    · refine then_cases (g := fun c s =>
          if size ≠ (L.get s).length then (.error sizeErr, s)
          else if c = true then downLoop L lt size start fuel (at' (L.get s) pos) ((pos - 1) / 2)
            (L.set (swap (L.get s) ((pos - 1) / 2) pos) s)
          else (.ok (), s)) ?_ fun c s' hc => ⟨fun h1 => ?_, fun h1 => ⟨?_, ?_⟩⟩
      · simp only [downLoop, if_pos h]
        rcases lt item (at' (L.get s) ((pos - 1) / 2)) s with ⟨_ | _, _⟩ <;> rfl
      · rw [hc]; exact if_pos (Ne.symm h1)
      · rintro rfl
        rw [hc]; simp [h1]
      · rintro rfl
        have e := downLoop_is L lt size start fuel (at' (L.get s') pos) ((pos - 1) / 2)
          (L.set (swap (L.get s') ((pos - 1) / 2) pos) s')
        rw [hc]; simpa [h1] using e

theorem siftdown_is (L : Loc τ) (lt : Event → Event → EM τ Bool) (start pos : Nat) (s : τ) :
    SiftdownIs L lt start pos s (siftdownE L lt start pos s) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [siftdownE]; rw [if_pos h]
  · simp only [siftdownE]; rw [if_neg (by omega)]
    exact downLoop_is L lt _ start pos _ pos s

theorem upLoop_is (L : Loc τ) (lt : Event → Event → EM τ Bool) (size : Nat) : ∀ (fuel pos : Nat) (s : τ),
    SinkIs L lt size (upLoop L lt size fuel pos s) fuel pos s
  | 0, _, _ => rfl
  | fuel + 1, pos, s => by
    refine ⟨fun h => ?_, fun h h2 => ?_, fun h h2 => ?_⟩
    · simp only [upLoop]; rw [if_neg (by omega)]
    · simp only [upLoop]; rw [if_pos h, if_neg (by omega)]
      exact upLoop_is L lt size fuel _ _
    · refine then_cases (g := fun c s =>
          if size ≠ (L.get s).length then (.error sizeErr, s)
          else upLoop L lt size fuel (if c = true then 2 * pos + 1 else 2 * pos + 2)
            (L.set (swap (L.get s) (if c = true then 2 * pos + 1 else 2 * pos + 2) pos) s)) ?_
            fun c s' hc => ⟨fun h1 => ?_, fun h1 child hchild => ?_⟩
      · simp only [upLoop]
        rw [if_pos h, if_pos (by omega)]
        rcases lt (at' (L.get s) (2 * pos + 1)) (at' (L.get s) (2 * pos + 1 + 1)) s with ⟨_ | _, _⟩ <;> rfl
      · rw [hc]; exact if_pos (Ne.symm h1)
      · subst hchild
        have e := upLoop_is L lt size fuel (if c = true then 2 * pos + 1 else 2 * pos + 2)
          (L.set (swap (L.get s') (if c = true then 2 * pos + 1 else 2 * pos + 2) pos) s')
        have h2 : upLoop L lt size (fuel + 1) pos s = _ := hc.trans (if_neg (by simp [h1]))
        rw [h2]; exact e

theorem siftup_is (L : Loc τ) (lt : Event → Event → EM τ Bool) (pos : Nat) (s : τ) :
    SiftupIs L lt pos s (siftupE L lt pos s) := by
  refine ⟨fun h => ?_, fun h => ⟨_, upLoop_is L lt _ _ pos s, ?_⟩⟩
  · simp only [siftupE]; rw [if_pos h]
  · have hR : siftupE L lt pos s =
        (upLoop L lt (L.get s).length (L.get s).length pos >>= fun q => siftdownE L lt pos q) s := by
      simp only [siftupE, bind_run]
      rw [if_neg (by omega)]
      rcases upLoop L lt (L.get s).length (L.get s).length pos s with ⟨_ | _, _⟩ <;> rfl
    refine then_run hR fun q s' _ hq => ?_
    rw [hq]; exact siftdown_is L lt pos q s'

theorem pop_is (L : Loc τ) (lt : Event → Event → EM τ Bool) (s : τ) : PopIs L lt s (heappopE L lt s) := by
  refine ⟨fun h => ?_, fun e h => ?_, fun first rest last h => ⟨_, siftup_is L lt 0 _, ?_⟩⟩
  · simp [heappopE, h]
  · simp [heappopE, h, at']
  · have hR : heappopE L lt s = (siftupE L lt 0 >>= fun _ => pure first) (L.set (last :: rest) s) := by
      have e1 : at' (first :: rest ++ [last]) ((first :: rest ++ [last]).length - 1) = last := by simp [at']
      have e2 : (first :: rest ++ [last]).take ((first :: rest ++ [last]).length - 1) = first :: rest := by simp
      have e3 : (first :: rest ++ [last]).length ≠ 0 := by simp
      have e4 : (first :: rest ++ [last]).length - 1 ≠ 0 := by simp
      simp only [heappopE, h, e1, e2, if_neg e3, if_neg e4, bind_run]
      simp only [at', List.cons_append, List.set_cons_zero]
      rcases siftupE L lt 0 (L.set (last :: rest) s) with ⟨_ | _, _⟩ <;> rfl
    exact then_run hR fun _ s' _ h => h

theorem siftups_is (L : Loc τ) (lt : Event → Event → EM τ Bool) : ∀ (l : List Nat) (s : τ),
    SiftupsIs L lt (siftupsE L lt l s) l s
  | [], _ => rfl
  | i :: l, s => ⟨_, siftup_is L lt i s, then_run (f := fun _ => siftupsE L lt l) rfl fun _ s' _ h => by
      rw [h]; exact siftups_is L lt l s'⟩

/-! ### `__init__` and `empty` -/

/-- The attributes after `__init__`, whatever they were before: an empty queue, a counter that starts at 0, and the two
functions given, by default `time.monotonic` and `time.sleep`. Nothing is called. -/
def InitIs (f : {σ : Type} → World σ → Option Ref → Option Ref → EM (St σ) Unit) : Prop :=
  ∀ (σ : Type) (W : World σ) (tf df : Option Ref) (S : Attrs) (s : σ),
    ∃ t d, f W tf df (S, s) = (.ok (), (⟨[], 0, t, d⟩, s)) ∧
      (tf = none → t = W.monotonic) ∧ (∀ g, tf = some g → t = g) ∧
      (df = none → d = W.sleep) ∧ (∀ g, df = some g → d = g)

def InitBody : Prop := InitIs initE

theorem initBody_proven : InitBody := by
  intro σ W tf df S s
  exact ⟨tf.getD W.monotonic, df.getD W.sleep, rfl, by rintro rfl; rfl, by rintro g rfl; rfl,
    by rintro rfl; rfl, by rintro g rfl; rfl⟩

/-- `empty()` is `True` exactly when no event is in the queue, in any state, and changes nothing. -/
def EmptyIs (f : {σ : Type} → EM (St σ) Bool) : Prop :=
  ∀ (σ : Type) (S : Attrs) (s : σ), ∃ b, f (S, s) = (.ok b, (S, s)) ∧ (b = true ↔ ∀ e, e ∉ S.queue)

def EmptyBody : Prop := EmptyIs emptyE

theorem emptyBody_proven : EmptyBody := by
  intro σ S s
  refine ⟨_, rfl, ?_⟩
  cases S.queue with
  | nil => simp
  | cons e l => simp; exact ⟨e, fun h => absurd rfl h⟩

/-! ### `enterabs` -/

/-- The event that `enterabs` makes in the state `s`, and the state after that. -/
def EnterabsIs (f : {σ : Type} → World σ → Ref → Ref → Ref → Option Ref → Option Ref → EM (St σ) Event) : Prop :=
  ∀ (σ : Type) (W : World σ) (time priority action : Ref) (argument kwargs : Option Ref) (S : Attrs) (s : σ)
    (lt : Event → Event → EM (St σ) Bool), Compares W lt →
    ∀ (kw : Ref) (s1 : σ), (∀ k, kwargs = some k → kw = k ∧ s1 = s) → (kwargs = none → (kw, s1) = W.newDict s) →
    ∀ ev : Event, ev = ⟨(W.newEvent s1).1, time, priority, S.seq, action, argument.getD W.emptyTuple, kw⟩ →
      let R := f W time priority action argument kwargs (S, s)
      ∃ r, SiftdownIs qLoc lt 0 S.queue.length
          ({ S with queue := S.queue ++ [ev], seq := S.seq + 1 }, (W.newEvent s1).2) r ∧
        Then r R fun _ t => R = (.ok ev, t)

def EnterabsBody : Prop := EnterabsIs enterabsE

/-! ### `cancel` -/

/-- `r` is the outcome of `event == x` as `list.remove` runs it: the same object first. -/
def ArgEqIs (W : World σ) (a : Event) (x : Arg) (s : St σ) (r : Py Bool × St σ) : Prop :=
  match x with
  | .event e => (a.self = e.self → r = (.ok true, s)) ∧ (a.self ≠ e.self → ItemsEqIs W r a.items e.items s)
  | .other o => (a.self = o → r = (.ok true, s)) ∧ (a.self ≠ o → r = W.eqOther a o s)

/-- `r` is the outcome of `self._queue.remove(x)` from the position `i` on: the first item that is equal goes, the one at
that position when the comparison is over; then nothing after it is compared. -/
def RemoveIs (W : World σ) (x : Arg) (r : Py Unit × St σ) : Nat → Nat → St σ → Prop
  | 0, _, s => r = (.error .modelFuel, s)
  | fuel + 1, i, s =>
    (s.1.queue.length ≤ i → r = (.error notInList, s)) ∧
    (∀ a, s.1.queue[i]? = some a → ∃ q, ArgEqIs W a x s q ∧ Then q r fun same s =>
      (same = true → r = (.ok (), ({ s.1 with queue := s.1.queue.eraseIdx i }, s.2))) ∧
      (same = false → RemoveIs W x r fuel (i + 1) s))

def CancelIs (f : {σ : Type} → World σ → Nat → Arg → EM (St σ) Unit) : Prop :=
  ∀ (σ : Type) (W : World σ) (fuel : Nat) (x : Arg) (s : St σ) (lt : Event → Event → EM (St σ) Bool), Compares W lt →
    let R := f W fuel x s
    ∃ r, RemoveIs W x r fuel 0 s ∧ Then r R fun _ t => SiftupsIs qLoc lt R (heapifyOrder t.1.queue.length) t

def CancelBody : Prop := CancelIs cancelE

/-! ### `run` -/

/-- `R` is the outcome of `run` from here on, one pass of the loop for each `fuel`. -/
def RunThen (W : World σ) (lt : Event → Event → EM (St σ) Bool) (timefunc delayfunc blocking : Ref) (R : Py Ref × St σ) :
    Nat → St σ → Prop
  | 0, s => R = (.error .modelFuel, s)
  | fuel + 1, s =>
    (s.1.queue = [] → R = (.ok W.none, s)) ∧
    ∀ ev rest, s.1.queue = ev :: rest →
      Then (W.call timefunc [] s) R fun now s => Then (W.cmp .gt ev.time now s) R fun c s => Then (W.truth c s) R fun later s =>
        (later = true → Then (W.truth blocking s) R fun block s =>
          (block = false → R = W.sub ev.time now s) ∧
          (block = true → Then (W.sub ev.time now s) R fun d s => Then (W.call delayfunc [d] s) R fun _ s =>
            RunThen W lt timefunc delayfunc blocking R fuel s)) ∧
        (later = false → ∃ r, PopIs qLoc lt s r ∧ Then r R fun _ s =>
          Then (W.callEx ev.action ev.argument ev.kwargs s) R fun _ s => Then (W.call delayfunc [W.zero] s) R fun _ s =>
            RunThen W lt timefunc delayfunc blocking R fuel s)

def RunIs (f : {σ : Type} → World σ → Nat → Ref → EM (St σ) Ref) : Prop :=
  ∀ (σ : Type) (W : World σ) (fuel : Nat) (blocking : Ref) (s : St σ) (lt : Event → Event → EM (St σ) Bool), Compares W lt →
    RunThen W lt s.1.timefunc s.1.delayfunc blocking (f W fuel blocking s) fuel s

def RunBody : Prop := RunIs runE

/-! ### `queue` -/

/-- `R` is the outcome of `n` more pops from the copy, `acc` being the events so far: a `StopIteration` of a comparison ends
the list, any other exception is the outcome. The state next to the copy is the one of the scheduler. -/
def PopsThen (W : World σ) (lt : Event → Event → EM (St σ) Bool) (R : Py (List Event) × St σ) :
    Nat → List Event → List Event × St σ → Prop
  | 0, acc, s => R = (.ok acc, s.2)
  | n + 1, acc, s => ∃ r, PopIs evLoc (fun a b => onSt (lt a b)) s r ∧
      (∀ e t, r = (.error e, t) → W.isStop e = true → R = (.ok acc, t.2)) ∧
      (∀ e t, r = (.error e, t) → W.isStop e = false → R = (.error e, t.2)) ∧
      (∀ v t, r = (.ok v, t) → PopsThen W lt R n (acc ++ [v]) t)

def QueueIs (f : {σ : Type} → World σ → EM (St σ) (List Event)) : Prop :=
  ∀ (σ : Type) (W : World σ) (s : St σ) (lt : Event → Event → EM (St σ) Bool), Compares W lt →
    PopsThen W lt (f W s) s.1.queue.length [] (s.1.queue, s)

def QueueBody : Prop := QueueIs queueE

/-! ### Uniqueness of the steps, and the proofs -/

theorem then_det {r : Py α × τ} {R R' : Py β × τ} {k k' : α → τ → Prop} (h : Then r R k) (h' : Then r R' k')
    (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  rcases hr : r with ⟨e | a, s⟩
  · exact (h.1 e s hr).trans (h'.1 e s hr).symm
  · exact hk a s (h.2 a s hr) (h'.2 a s hr)

theorem eq_det {W : World σ} {x y : Item} {s : St σ} {R R' : Py β × St σ} {k k' : Bool → St σ → Prop}
    (h : EqThen W x y s R k) (h' : EqThen W x y s R' k') (hk : ∀ a s, k a s → k' a s → R = R') : R = R' := by
  cases x with
  | seq m => cases y <;> exact hk _ _ h h'
  | obj a =>
    cases y with
    | seq n => exact hk _ _ h h'
    | obj b =>
      by_cases hab : a = b
      · exact hk _ _ (h.1 hab) (h'.1 hab)
      · exact then_det (h.2 hab) (h'.2 hab) fun _ _ a b => then_det a b hk

theorem lt_det {W : World σ} {r r' : Py Bool × St σ} : ∀ (xs ys : List Item) (s : St σ),
    LtIs W r xs ys s → LtIs W r' xs ys s → r = r'
  | [], _, _, h, h' => Eq.trans h (Eq.symm h')
  | _ :: _, [], _, h, h' => Eq.trans h (Eq.symm h')
  | x :: xs, y :: ys, _, h, h' => eq_det h h' fun e s a b => by
    cases e
    · have a := a.2 rfl
      have b := b.2 rfl
      cases x <;> cases y
      · exact then_det a b fun _ _ a b => a.trans b.symm
      all_goals exact a.trans b.symm
    · exact lt_det xs ys s (a.1 rfl) (b.1 rfl)

theorem compares_eq {W : World σ} {lt : Event → Event → EM (St σ) Bool} (h : Compares W lt) : lt = eventLt W := by
  funext a b s
  exact lt_det _ _ s (h a b s) (eventLt_compares W a b s)

theorem enterabsBody_proven : EnterabsBody := by
  intro σ W time priority action argument kwargs S s lt hlt kw s1 h1 h2 ev hev
  obtain rfl := compares_eq hlt
  refine ⟨_, siftdown_is qLoc (eventLt W) 0 _ _, ?_⟩
  have hR : enterabsE W time priority action argument kwargs (S, s) =
      (siftdownE qLoc (eventLt W) 0 S.queue.length >>= fun _ => pure ev)
        ({ S with queue := S.queue ++ [ev], seq := S.seq + 1 }, (W.newEvent s1).2) := by
    cases kwargs with
    | none =>
      have h := h2 rfl
      have e1 : (W.newDict s).1 = kw := by rw [← h]
      have e2 : (W.newDict s).2 = s1 := by rw [← h]
      subst hev
      simp only [enterabsE, heappushE, qLoc, e1, e2, List.length_append, List.length_singleton, Nat.add_sub_cancel, bind_run]
      split <;> rename_i heq <;> simp only [heq] <;> rfl
    | some k =>
      obtain ⟨rfl, rfl⟩ := h1 k rfl
      subst hev
      simp only [enterabsE, heappushE, qLoc, List.length_append, List.length_singleton, Nat.add_sub_cancel, bind_run]
      split <;> rename_i heq <;> simp only [heq] <;> rfl
  exact then_run hR fun _ _ _ h => h

theorem argEq_is (W : World σ) (a : Event) (x : Arg) (s : St σ) : ArgEqIs W a x s (argEq W a x s) := by
  cases x with
  | event e =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [argEq, if_pos h]; rfl
    · simp only [argEq, if_neg h]; exact itemsEq_is W _ _ s
  | other o =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · simp only [argEq, if_pos h]; rfl
    · simp only [argEq, if_neg h]

theorem remove_is (W : World σ) (x : Arg) : ∀ (fuel i : Nat) (s : St σ), RemoveIs W x (removeE W x fuel i s) fuel i s
  | 0, _, _ => rfl
  | fuel + 1, i, s => by
    refine ⟨fun h => ?_, fun a ha => ⟨_, argEq_is W a x s, ?_⟩⟩
    · simp only [removeE]; rw [if_neg (by omega)]
    · have hi : i < s.1.queue.length := (List.getElem?_eq_some_iff.1 ha).1
      have hat : at' s.1.queue i = a := by simp [at', List.getD_eq_getElem?_getD, ha]
      refine then_cases (g := fun c s =>
          if c = true then (.ok (), ({ s.1 with queue := s.1.queue.eraseIdx i }, s.2)) else removeE W x fuel (i + 1) s) ?_
          fun c s' hc => ⟨?_, ?_⟩
      · simp only [removeE, if_pos hi, hat]
        rcases argEq W a x s with ⟨_ | _ | _, _⟩ <;> rfl
      · rintro rfl; exact hc
      · rintro rfl
        have h2 : removeE W x (fuel + 1) i s = removeE W x fuel (i + 1) s' := hc
        rw [h2]; exact remove_is W x fuel (i + 1) s'

theorem cancelBody_proven : CancelBody := by
  intro σ W fuel x s lt hlt
  obtain rfl := compares_eq hlt
  refine ⟨_, remove_is W x fuel 0 s, then_run (f := fun _ => heapifyE qLoc (eventLt W)) rfl fun _ s' _ h => ?_⟩
  show SiftupsIs _ _ (cancelE W fuel x s) _ _
  rw [show cancelE W fuel x s = _ from h]; exact siftups_is qLoc (eventLt W) _ s'

theorem runLoop_then (W : World σ) (tf df bl : Ref) : ∀ (fuel : Nat) (s : St σ),
    RunThen W (eventLt W) tf df bl (runLoop W tf df bl fuel s) fuel s
  | 0, _ => rfl
  | fuel + 1, s => by
    refine ⟨fun h => ?_, fun ev rest h => ?_⟩
    · simp only [runLoop, h]
    · refine then_run (m := W.call tf []) (f := fun now => do
          let late ← W.cmp .gt ev.time now
          if ← W.truth late then
            if !(← W.truth bl) then W.sub ev.time now
            else do
              let d ← W.sub ev.time now
              let _ ← W.call df [d]
              runLoop W tf df bl fuel
          else do
            let _ ← heappopE qLoc (eventLt W)
            let _ ← W.callEx ev.action ev.argument ev.kwargs
            let _ ← W.call df [W.zero]
            runLoop W tf df bl fuel) (by simp only [runLoop, h]) fun now s1 _ h1 => ?_
      refine then_run h1 fun c s2 _ h2 => then_run h2 fun late s3 _ h3 => ⟨?_, ?_⟩
      · rintro rfl
        refine then_run h3 fun block s4 _ h4 => ⟨?_, ?_⟩
        · rintro rfl; exact h4
        · rintro rfl
          exact then_run h4 fun d s5 _ h5 => then_run h5 fun _ s6 _ h6 => by
            rw [h6]; exact runLoop_then W tf df bl fuel s6
      · rintro rfl
        exact ⟨_, pop_is qLoc (eventLt W) s3, then_run h3 fun _ s4 _ h4 => then_run h4 fun _ s5 _ h5 =>
          then_run h5 fun _ s6 _ h6 => by rw [h6]; exact runLoop_then W tf df bl fuel s6⟩

theorem runBody_proven : RunBody := by
  intro σ W fuel bl s lt hlt
  obtain rfl := compares_eq hlt
  exact runLoop_then W _ _ bl fuel s

theorem pops_then (W : World σ) : ∀ (n : Nat) (acc : List Event) (s : List Event × St σ),
    PopsThen W (eventLt W) ((popsE W n acc s).1, (popsE W n acc s).2.2) n acc s
  | 0, _, _ => rfl
  | n + 1, acc, s => by
    refine ⟨_, pop_is evLoc _ s, fun e t h hs => ?_, fun e t h hs => ?_, fun v t h => ?_⟩
    · simp only [popsE, h, hs, if_true]
    · simp only [popsE, h, hs, Bool.false_eq_true, if_false]
    · simp only [popsE, h]; exact pops_then W n (acc ++ [v]) t

theorem queueBody_proven : QueueBody := by
  intro σ W s lt hlt
  obtain rfl := compares_eq hlt
  exact pops_then W _ [] (s.1.queue, s)

end

end PyLean.CoreLibs.Misc.Sched.Eff
