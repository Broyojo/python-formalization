import PyLean.CoreLibs.Lkc.Proofs

/-!
Any number of threads that lock and unlock one PyMutex.

A thread is at a place, Pc, of _PyMutex_LockTimed() or _PyMutex_TryUnlock(), which has the next atomic operation or call (`op`) and goes on with its answer and the word that is there (`resume`). `steps` runs the places of one thread in a world, and is shown to be the function of the model. Then the threads take their steps in any order, with the parking lot as its comments and its body have it: a queue of the threads that sleep, in the order in which they came.
-/

namespace PyLean.CoreLibs.Lkc

/-- The arguments of the call and the two times that it keeps -/
structure L where
  t : Int
  fl : Flags
  e : Int := 0
  f : Int := 0
  deriving DecidableEq

/-- The places. done is the end of a lock, with its result, and freed that of an unlock. w is the thread that is woken. -/
inductive Pc
  | load0 (l : L) | cas0 (v : Bits) (l : L) | clock (v : Bits) (l : L) | cas (v : Bits) (l : L) | fin (v : Bits) (l : L) | raise | mark (v : Bits) (l : L) | park (l : L) | pend (l : L) | dead (l : L) | load (l : L) | done (r : Int)
  | uload | ucas (v : Bits) | upark | uclock (fair : Int) (more : Bool) | ustore (v : Bits) (h : Option Bool) | uwake (h : Option Bool) | freed (r : Int)
  deriving DecidableEq

def Pc.op : Pc → Call
  | load0 _ | load _ | uload => .load
  | cas0 v _ | cas v _ => .cas v.word (Bits.word { v with locked := true })
  | clock _ _ | uclock _ _ => .clock
  | fin _ _ => .finalizing
  | raise => .raise "PythonFinalizationError" "cannot acquire lock at interpreter finalization"
  | mark v _ => .cas v.word (Bits.word { v with parked := true })
  | park l => .park 3 l.t (some l.f) l.fl.detach
  | pend _ => .pendingCalls
  | dead l => .deadlineGet l.e
  | ucas v => .cas v.word 0
  | upark => .unpark
  | ustore v _ => .store v.word
  | uwake h => .handed h
  | done _ | freed _ => .load
def toPark (v : Bits) (l : L) : Pc := if v.parked then .park l else .mark v l
/-- The start of a turn of the loop with the word v -/
def enter (v : Bits) (l : L) : Pc := if v.locked = false then .cas v l else if l.t = 0 then .done 0 else if l.fl.python then .fin v l else toPark v l
def enter0 (v : Bits) (l : L) : Pc := if l.t = 0 then .done 0 else .clock v l
def after (l : L) : Pc := if 0 < l.t then .dead l else .load l
def enterU (v : Bits) : Pc := if v.locked = false then .freed (-1) else if v.parked then .upark else .ucas v
/-- The next place and the word after the operation, from the answer and the word before it -/
def Pc.resume (p : Pc) (a : Ans) (b : Bits) : Pc × Bits :=
  match p with
  | load0 l => (if b.locked = false then .cas0 b l else enter0 b l, b)
  | cas0 v l => if b = v then (.done 1, { v with locked := true }) else (enter0 b l, b)
  | clock v l => (enter v { l with e := if l.t > 0 then addTime a.r l.t else 0, f := wrap (a.r + 1000000) }, b)
  | cas v l => if b = v then (.done 1, { v with locked := true }) else (enter b l, b)
  | fin v l => (if a.r ≠ 0 then .raise else toPark v l, b)
  | raise => (.done 0, b)
  | mark v l => if b = v then (.park l, { v with parked := true }) else (enter b l, b)
  | park l => (if a.r = 0 then (if a.a ≠ 0 then .done 1 else after l) else if a.r = -3 ∧ l.fl.signals then .pend l else if a.r = -3 ∧ l.fl.failIntr then .done 2 else if a.r = -2 then .done 0 else after l, b)
  | pend l => (if a.r < 0 then .done 2 else after l, b)
  | dead l => (.load { l with t := if a.r ≤ 0 then 0 else a.r }, b)
  | load l => (enter b l, b)
  | uload => (enterU b, b)
  | ucas v => if b = v then (.freed 0, ⟨false, false⟩) else (enterU b, b)
  | upark => (if a.r = 0 then .ustore ⟨false, false⟩ none else .uclock a.a (decide (a.b ≠ 0)), b)
  | uclock f more => (.ustore ⟨decide (a.r > f), more⟩ (some (decide (a.r > f))), b)
  | ustore v h => (.uwake h, v)
  | uwake _ => (.freed 0, b)
  | done r => (.done r, b)
  | freed r => (.freed r, b)

/-! One thread alone in a world -/
section one
variable {S : Type} (W : World S)
def Pc.ends : Pc → Option Int
  | done r | freed r => some r
  | _ => none
/-- n steps, or less when the end is there -/
def steps : Nat → Pc → M S → Pc × M S
  | 0, p, m => (p, m)
  | n + 1, p, m => if p.ends.isSome then (p, m) else
    let (a, m) := W.ask p.op m
    steps n (p.resume a m.bits).1 { m with bits := (p.resume a m.bits).2 }
/-- The place p comes, with the state m, to the place q. -/
def Goes (p : Pc) (m : M S) (q : Pc) (k : M S) : Prop := ∃ n, steps W n p m = (q, k)

theorem goes_refl (p : Pc) (m : M S) : Goes W p m p m := ⟨0, rfl⟩
theorem goes_step {p q : Pc} {m k : M S} (h : p.ends = none) (g : Goes W (p.resume (W.ask p.op m).1 (W.ask p.op m).2.bits).1 { (W.ask p.op m).2 with bits := (p.resume (W.ask p.op m).1 (W.ask p.op m).2.bits).2 } q k) : Goes W p m q k := by
  obtain ⟨n, g⟩ := g
  exact ⟨n + 1, by simp [steps, h]; exact g⟩
theorem steps_end (n : Nat) (p : Pc) (m : M S) (h : p.ends.isSome) : steps W n p m = (p, m) := by cases n <;> simp [steps, h]
theorem steps_add (a b : Nat) (p : Pc) (m : M S) : steps W (a + b) p m = steps W b (steps W a p m).1 (steps W a p m).2 := by
  induction a generalizing p m with
  | zero => simp [steps]
  | succ a ih =>
    by_cases h : p.ends.isSome
    · rw [steps_end W _ _ _ h, steps_end W _ _ _ h, steps_end W _ _ _ h]
    · rw [Nat.add_right_comm]; simp only [steps, h]; exact ih _ _
theorem goes_trans {p q r : Pc} {m k j : M S} (x : Goes W p m q k) (y : Goes W q k r j) : Goes W p m r j := by
  obtain ⟨a, x⟩ := x; obtain ⟨b, y⟩ := y
  exact ⟨a + b, by rw [steps_add, x]; exact y⟩
end one

/-! The threads -/
/-- A thread: at a place, asleep in the queue of the parking lot, or taken out of it and not yet awake -/
inductive T
  | at (p : Pc) | asleep (l : L) | called (l : L)
  deriving DecidableEq
/-- The word, the threads, the queue, and who has the lock of the queue and whom it took out -/
structure G where
  bits : Bits
  th : Nat → T
  queue : List Nat
  lot : Option (Nat × Option Nat)
def upd (f : Nat → T) (t : Nat) (x : T) : Nat → T := fun u => if u = t then x else f u
/-- Neither at an end nor at a call of the parking lot, which has steps of its own -/
def Pc.plain : Pc → Bool
  | park _ | upark | uwake _ | done _ | freed _ => false
  | _ => true
/-- In no call, and without the lock -/
def Idle (x : T) : Prop := (∃ r, r ≠ 1 ∧ x = .at (.done r)) ∨ ∃ r, x = .at (.freed r)
def started : G := ⟨⟨false, false⟩, fun _ => .at (.done 0), [], none⟩

inductive Step : G → G → Prop
  /-- A thread that does not own the lock calls _PyMutex_LockTimed(), with any time and flags. -/
  | lock (g : G) (t : Nat) (l : L) (h : Idle (g.th t)) : Step g { g with th := upd g.th t (.at (.load0 l)) }
  /-- The owner, in no call, leaves the lock to another thread that is in no call: PyMutex does not know who locked it, so that other one can unlock it, and the first one can lock it again, which waits. -/
  | pass (g : G) (t u : Nat) (h : g.th t = .at (.done 1)) (k : Idle (g.th u)) : Step g { g with th := upd (upd g.th t (.at (.freed 0))) u (.at (.done 1)) }
  /-- The owner calls _PyMutex_TryUnlock(). -/
  | unlock (g : G) (t : Nat) (h : g.th t = .at (.done 1)) : Step g { g with th := upd g.th t (.at .uload) }
  /-- An atomic operation or another call, with any answer -/
  | run (g : G) (t : Nat) (p : Pc) (a : Ans) (h : g.th t = .at p) (k : p.plain = true) : Step g { g with bits := (p.resume a g.bits).2, th := upd g.th t (.at (p.resume a g.bits).1) }
  /-- _PyParkingLot_Park() finds the word that it expects, and the thread goes to the end of the queue. -/
  | sleep (g : G) (t : Nat) (l : L) (h : g.th t = .at (.park l)) (free : g.lot = none) (same : g.bits = ⟨true, true⟩) : Step g { g with th := upd g.th t (.asleep l), queue := g.queue ++ [t] }
  /-- It finds another word: Py_PARK_AGAIN. -/
  | again (g : G) (t : Nat) (l : L) (h : g.th t = .at (.park l)) (free : g.lot = none) (other : g.bits ≠ ⟨true, true⟩) : Step g { g with th := upd g.th t (.at ((Pc.park l).resume ⟨-1, 0, 0⟩ g.bits).1) }
  /-- The time is over, Py_PARK_TIMEOUT, or a signal came, Py_PARK_INTR: the thread leaves the queue. -/
  | leave (g : G) (t : Nat) (l : L) (r : Int) (h : g.th t = .asleep l) (free : g.lot = none) (why : r = -2 ∧ 0 ≤ l.t ∨ r = -3) : Step g { g with th := upd g.th t (.at ((Pc.park l).resume ⟨r, 0, 0⟩ g.bits).1), queue := g.queue.erase t }
  /-- _PyParkingLot_Unpark() takes the first one out of the queue; has_more_waiters is 1 when there are others, and can be 1 when there are none, for other addresses have the same queue. -/
  | take (g : G) (t w : Nat) (q : List Nat) (l : L) (more : Int) (h : g.th t = .at .upark) (free : g.lot = none) (first : g.queue = w :: q) (hw : g.th w = .asleep l) (hm : q ≠ [] → more ≠ 0) :
      Step g { g with th := upd (upd g.th w (.called l)) t (.at (Pc.upark.resume ⟨1, l.f, more⟩ g.bits).1), queue := q, lot := some (t, some w) }
  | takeNone (g : G) (t : Nat) (h : g.th t = .at .upark) (free : g.lot = none) (empty : g.queue = []) : Step g { g with th := upd g.th t (.at (Pc.upark.resume ⟨0, 0, 0⟩ g.bits).1), lot := some (t, none) }
  /-- The lock of the queue is free again, and the thread wakes up with handed_off. -/
  | wake (g : G) (t w : Nat) (l : L) (b : Bool) (h : g.th t = .at (.uwake (some b))) (mine : g.lot = some (t, some w)) (hw : g.th w = .called l) :
      Step g { g with th := upd (upd g.th w (.at ((Pc.park l).resume ⟨0, if b then 1 else 0, 0⟩ g.bits).1)) t (.at (.freed 0)), lot := none }
  | wakeNone (g : G) (t : Nat) (h : g.th t = .at (.uwake none)) (mine : g.lot = some (t, none)) : Step g { g with th := upd g.th t (.at (.freed 0)), lot := none }
inductive Reach : G → Prop
  | start : Reach started
  | step {g k : G} : Reach g → Step g k → Reach k

/-- The thread has the lock: it got it, or is in the unlock before the word is changed. -/
def T.has : T → Bool
  | .at (.done r) => r = 1
  | .at .uload | .at (.ucas _) | .at .upark | .at (.uclock _ _) | .at (.ustore _ _) => true
  | _ => false
/-- The thread u hands the lock over to t, which will wake up as the owner. -/
def Given (g : G) (t : Nat) : Prop := ∃ u, g.th u = .at (.uwake (some true)) ∧ g.lot = some (u, some t)
def Holds (g : G) (t : Nat) : Prop := (g.th t).has = true ∨ Given g t
/-- The thread is awake and on its way to take the lock, or is about to wake up for that. -/
def Trying (g : G) (t : Nat) : Prop := (∃ l, g.th t = .at (.dead l) ∨ g.th t = .at (.load l) ∨ ∃ v, g.th t = .at (.cas v l)) ∨ ∃ u, g.th u = .at (.uwake (some false)) ∧ g.lot = some (u, some t)

/-- What is known at a place -/
def T.fine : T → Prop
  | .at (.cas0 v _) | .at (.cas v _) => v.locked = false
  | .at (.mark v _) => v = ⟨true, false⟩
  | .at (.ucas v) => v = ⟨true, false⟩
  | .at (.freed r) => r = 0
  | .at (.fin v _) => v.locked = true
  | _ => True
structure Inv (g : G) (h : Option Nat) : Prop where
  word : g.bits.locked = h.isSome
  only : ∀ t, (g.th t).has = true → h = some t
  given : ∀ t, Given g t → h = some t
  holder : ∀ t, h = some t → Holds g t
  fine : ∀ t, (g.th t).fine
  nodup : g.queue.Nodup
  queue : ∀ t, t ∈ g.queue ↔ ∃ l, g.th t = .asleep l
  parked : g.queue ≠ [] → g.bits.parked = true
  lot : ∀ t, ((∃ f b, g.th t = .at (.uclock f b)) ∨ (∃ v b, g.th t = .at (.ustore v b)) ∨ ∃ b, g.th t = .at (.uwake b)) → ∃ w, g.lot = some (t, w)
  more : ∀ t, (∀ f b, g.th t = .at (.uclock f b) → g.queue ≠ [] → b = true) ∧ (∀ v b, g.th t = .at (.ustore v b) → (g.queue ≠ [] → v.parked = true) ∧ v.locked = (b == some true) ∧ (b = none → g.queue = []))
  target : ∀ t w, g.lot = some (t, w) → (∀ f b, g.th t = .at (.uclock f b) → w ≠ none) ∧ (∀ v b, g.th t = .at (.ustore v b) → w.isSome = b.isSome) ∧ ∀ b, g.th t = .at (.uwake b) → w.isSome = b.isSome
  called : ∀ t w, g.lot = some (t, some w) → ∃ l, g.th w = .called l
  busy : ∀ t w, g.lot = some (t, w) → ∃ p, g.th t = .at p ∧ ((∃ f b, p = .uclock f b) ∨ (∃ v b, p = .ustore v b) ∨ ∃ b, p = .uwake b)
  back : ∀ w l, g.th w = .called l → ∃ t, g.lot = some (t, some w)
  trying : g.queue ≠ [] → g.bits.locked = false → ∃ t, Trying g t

end PyLean.CoreLibs.Lkc
