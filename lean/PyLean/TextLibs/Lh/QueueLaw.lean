import PyLean.TextLibs.Lh.Small

/-! `MemoryHandler` gives each record to its target once and in order; a `QueueListener` that is stopped has given every record of the queue to its handlers. -/

set_option linter.unusedSimpArgs false

namespace PyLean.TextLibs.Lh

open PyLean
open PyLean.TextLibs.Sh
open PyLean.TextLibs.Lg
open PyLean.TextLibs.Op (over)
open PyLean.CoreLibs.Cli (raise tryX finallyX cs bind_run pure_run raise_run)

theorem finallyX_ok {U O α : Type} {m : M U O α} {c : M U O Unit} {s s1 s2 : U} {r : Except O α} (h : m s = (r, s1)) (h' : c s1 = (.ok (), s2)) : finallyX m c s = (r, s2) := by unfold finallyX; rw [h]; dsimp only; rw [h']
theorem tryX_ok {U O α : Type} {m : M U O α} {g : O → Option (M U O α)} {s s' : U} {a : α} (h : m s = (.ok a, s')) : tryX m g s = (.ok a, s') := by unfold tryX; rw [h]
theorem do_run {U O : Type} {W : World U O} {n : String} {a : List O} {s s' : U} {x : O} (h : W.call n a s = (.ok x, s')) : do_ W n a s = (.ok (), s') := by unfold do_; rw [bind_run, h]; rfl

/-! ### MemoryHandler -/

/-- The buffer; the calls of `handle` of the target; what is left of a loop over the buffer; whether the handler has its target; how often the lock is held -/
structure Mem where
  buf : List Rc := []
  given : List Rc := []
  it : List Rc := []
  target : Bool := true
  lock : Int := 0
/-- What the handler was made with; `bad` are the records for which `handle` of the target raises ValueError. `level` of a record -/
structure MemOpts where
  capacity : Int
  flushLevel : Int
  onClose : Bool
  level : Rc → Int
  bad : Rc → Bool
def memW (P : MemOpts) : World Mem X := { empty Mem with
  attr := fun n o => match n, o with
    | "buffer", .o 0 => pure (.o 5)
    | "lock", .o 0 => pure (.o 6)
    | "target", .o 0 => fun s => (.ok (if s.target then .o 1 else .none), s)
    | "capacity", .o 0 => pure (.int P.capacity)
    | "flushLevel", .o 0 => pure (.int P.flushLevel)
    | "flushOnClose", .o 0 => pure (.bool P.onClose)
    | "levelno", .rc r => pure (.int (P.level r))
    | _, _ => odd
  setattr := fun n o v => match n, o, v with
    | "target", .o 0, .none => fun s => (.ok (), { s with target := false })
    | _, _, _ => odd
  num := fun n a => match n, a with
    | "len(_)", [.o 5] => fun s => (.ok s.buf.length, s)
    | _, _ => odd
  call := fun n a => match n, a with
    | "_ >= _", [.int a, .int b] => pure (.bool (decide (a ≥ b)))
    | "_.append(_)", [.o 5, .rc r] => fun s => (.ok .none, { s with buf := s.buf ++ [r] })
    | "_.clear()", [.o 5] => fun s => (.ok .none, { s with buf := [] })
    | "iter(_)", [.o 5] => fun s => (.ok (.o 7), { s with it := s.buf })
    | "_.handle(_)", [.o 1, .rc r] => fun s => (if P.bad r then .error (.exc "ValueError") else .ok .none, { s with given := s.given ++ [r] })
    | "_.__enter__()", [.o 6] => fun s => (.ok (.bool true), { s with lock := s.lock + 1 })
    | "_.__exit__()", [.o 6] => fun s => (.ok .none, { s with lock := s.lock - 1 })
    | "logging.Handler.close(_)", [.o 0] => pure .none
    | _, _ => odd
  next := fun o => match o with
    | .o 7 => fun s => match s.it with | [] => (.ok none, s) | r :: l => (.ok (some (.rc r)), { s with it := l })
    | _ => odd }
/-- With the methods of the handler. `BufferingHandler.close` calls `flush` of this class. -/
def memW1 (P : MemOpts) (n : Nat) : World Mem X := { memW P with call := fun k a => match k, a with
  | "_.shouldFlush(_)", [h, r] => memShould (memW P) (h, r)
  | "_.flush()", [h] => do memFlush (memW P) n h; return .none
  | k, a => (memW P).call k a }
def memW2 (P : MemOpts) (n : Nat) : World Mem X := { memW1 P n with call := fun k a => match k, a with
  | "BufferingHandler.close(_)", [h] => do bufClose (memW1 P n) h; return .none
  | k, a => (memW1 P n).call k a }

theorem memLoop_run (P : MemOpts) (hb : ∀ r, P.bad r = false) : ∀ (l : List Rc) (n : Nat) (s : Mem), l.length < n → s.it = l → s.target = true →
    forX (memW P) (fun (_ : Unit) r => do do_ (memW P) "_.handle(_)" [← (memW P).attr "target" (.o 0), r]) (.o 7) n () s = (.ok (), { s with given := s.given ++ l, it := [] })
  | [], n, s, h, e, _ => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    have nx : (memW P).next (.o 7) s = (.ok none, s) := by show (match s.it with | [] => _ | r :: l => _) = _; rw [e]
    unfold forX whileX; simp only [bind_run, nx, pure_run, List.append_nil]; cases s; simp only at e; subst e; rfl
  | r :: l, n, s, h, e, t => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    have nx : (memW P).next (.o 7) s = (.ok (some (.rc r)), { s with it := l }) := by show (match s.it with | [] => _ | r :: l => _) = _; rw [e]
    have ta : (memW P).attr "target" (.o 0) { s with it := l } = (.ok (.o 1), { s with it := l }) := by show (Except.ok (if s.target then X.o 1 else X.none), _) = _; rw [t]; rfl
    have ha : do_ (memW P) "_.handle(_)" [.o 1, .rc r] { s with it := l } = (.ok (), { s with it := l, given := s.given ++ [r] }) := by
      refine do_run (x := .none) ?_; show ((if P.bad r then Except.error (X.exc "ValueError") else Except.ok X.none), _) = _; rw [hb]; rfl
    unfold forX whileX; simp only [bind_run, nx, pure_run, ta, ha]
    have := memLoop_run P hb l n { s with it := l, given := s.given ++ [r] } (by simp at h; omega) rfl t
    unfold forX at this; rw [this]; simp
theorem memFlush_run (P : MemOpts) (hb : ∀ r, P.bad r = false) (n : Nat) (s : Mem) (h : s.buf.length < n) :
    memFlush (memW P) n (.o 0) s = (.ok (), if s.target then { s with buf := [], given := s.given ++ s.buf, it := [] } else s) := by
  have lo : (memW P).attr "lock" (.o 0) s = (.ok (.o 6), s) := rfl
  have en : (memW P).call "_.__enter__()" [.o 6] s = (.ok (.bool true), { s with lock := s.lock + 1 }) := rfl
  have ex (s : Mem) : do_ (memW P) "_.__exit__()" [.o 6] s = (.ok (), { s with lock := s.lock - 1 }) := rfl
  have bu (s : Mem) : (memW P).attr "buffer" (.o 0) s = (.ok (.o 5), s) := rfl
  have it (s : Mem) : (memW P).call "iter(_)" [.o 5] s = (.ok (.o 7), { s with it := s.buf }) := rfl
  have cl (s : Mem) : do_ (memW P) "_.clear()" [.o 5] s = (.ok (), { s with buf := [] }) := rfl
  have ta (s : Mem) : (memW P).attr "target" (.o 0) s = (.ok (if s.target then .o 1 else .none), s) := rfl
  have li (a : Int) : a + 1 - 1 = a := by omega
  unfold memFlush withX over
  simp only [bind_run, lo, en]
  cases t : s.target with
  | false =>
    have tr (s : Mem) : (memW P).truth .none s = (.ok false, s) := rfl
    refine (finallyX_ok (r := .ok ()) (s1 := { s with lock := s.lock + 1 }) ?_ (ex _)).trans ?_
    · simp only [bind_run, ta, t, Bool.false_eq_true, ite_false, tr, pure_run]
    · simp only [li, Bool.false_eq_true, ite_false]
  | true =>
    have tr (s : Mem) : (memW P).truth (.o 1) s = (.ok true, s) := rfl
    have L := memLoop_run P hb s.buf n { s with lock := s.lock + 1, it := s.buf } h rfl t
    simp only [bind_run, ta] at L
    refine (finallyX_ok (r := .ok ()) (s1 := { s with lock := s.lock + 1, buf := [], given := s.given ++ s.buf, it := [] }) ?_ (ex _)).trans ?_
    · simp only [bind_run, ta, t, ite_true, tr, bu, it] at L ⊢; simp only [L, bu, cl]
    · simp only [li, ite_true, ← t]
/-- After the record: the buffer goes to the target if it is full or the level is high enough. -/
def Mem.add (P : MemOpts) (s : Mem) (r : Rc) : Mem :=
  if (s.buf.length : Int) + 1 ≥ P.capacity ∨ P.level r ≥ P.flushLevel then { s with buf := [], given := s.given ++ (s.buf ++ [r]), it := [] } else { s with buf := s.buf ++ [r] }
theorem memEmit_run (P : MemOpts) (hb : ∀ r, P.bad r = false) (n : Nat) (s : Mem) (r : Rc) (h : s.buf.length + 1 < n) (t : s.target = true) : bufEmit (memW1 P n) (.o 0, .rc r) s = (.ok (), s.add P r) := by
  have bu (s : Mem) : (memW1 P n).attr "buffer" (.o 0) s = (.ok (.o 5), s) := rfl
  have ap : do_ (memW1 P n) "_.append(_)" [.o 5, .rc r] s = (.ok (), { s with buf := s.buf ++ [r] }) := rfl
  have fl (s : Mem) (h : s.buf.length < n) : do_ (memW1 P n) "_.flush()" [.o 0] s = (.ok (), if s.target then { s with buf := [], given := s.given ++ s.buf, it := [] } else s) := by
    show (do let _ ← (do memFlush (memW P) n (.o 0); return X.none : M Mem X X) : M Mem X Unit) s = _
    simp only [bind_run, memFlush_run P hb n s h, pure_run]
  have sh (s : Mem) : asks (memW1 P n) "_.shouldFlush(_)" [.o 0, .rc r] s = (.ok (decide ((s.buf.length : Int) ≥ P.capacity ∨ P.level r ≥ P.flushLevel)), s) := by
    show (do (memW P).truth (← memShould (memW P) (.o 0, .rc r)) : M Mem X Bool) s = _
    have b2 (s : Mem) : (memW P).attr "buffer" (.o 0) s = (.ok (.o 5), s) := rfl
    have nu (s : Mem) : (memW P).num "len(_)" [.o 5] s = (.ok s.buf.length, s) := rfl
    have ca (s : Mem) : (memW P).attr "capacity" (.o 0) s = (.ok (.int P.capacity), s) := rfl
    have fv (s : Mem) : (memW P).attr "flushLevel" (.o 0) s = (.ok (.int P.flushLevel), s) := rfl
    have le (s : Mem) : (memW P).attr "levelno" (.rc r) s = (.ok (.int (P.level r)), s) := rfl
    have ge (a b : Int) (s : Mem) : (memW P).call "_ >= _" [.int a, .int b] s = (.ok (.bool (decide (a ≥ b))), s) := rfl
    have ge' (a b : Int) (s : Mem) : (memW P).call "_ >= _" [(memW P).int a, .int b] s = (.ok (.bool (decide (a ≥ b))), s) := rfl
    have tr (b : Bool) (s : Mem) : (memW P).truth (.bool b) s = (.ok b, s) := rfl
    unfold memShould full orV
    simp only [bind_run, b2, nu, ca, fv, le, ge, ge', tr, ite_run, pure_run]
    by_cases a : (s.buf.length : Int) ≥ P.capacity <;> by_cases b : P.level r ≥ P.flushLevel <;> simp [a, b, tr]
  unfold bufEmit Mem.add
  simp only [bind_run, bu, ap, sh, ite_run, pure_run]
  rw [fl _ (by simpa using h)]
  simp only [t, ite_true, decide_eq_true_eq, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Int.natCast_add, Int.natCast_one]
  split <;> simp_all
def emits (W : World Mem X) : List Rc → M Mem X Unit
  | [] => pure ()
  | r :: l => do bufEmit W (.o 0, .rc r); emits W l
/-- What is always true: the given records and then the buffer are all records so far; the buffer is below the capacity, and has no record of the level for a flush. -/
structure MemGood (P : MemOpts) (s : Mem) (rs : List Rc) : Prop where
  all : rs = s.given ++ s.buf
  few : s.buf = [] ∨ (s.buf.length : Int) < P.capacity
  low : ∀ r ∈ s.buf, P.level r < P.flushLevel
  on : s.target = true
  free : s.lock = 0
theorem emits_run (P : MemOpts) (hb : ∀ r, P.bad r = false) (n : Nat) : ∀ (rs rs0 : List Rc) (s : Mem), rs0.length + rs.length < n → MemGood P s rs0 → ∃ s', emits (memW1 P n) rs s = (.ok (), s') ∧ MemGood P s' (rs0 ++ rs)
  | [], rs0, s, _, g => ⟨s, rfl, by simpa using g⟩
  | r :: rs, rs0, s, h, g => by
    have hl : s.buf.length ≤ rs0.length := by rw [g.all]; simp
    have e := memEmit_run P hb n s r (by simp at h; omega) g.on
    obtain ⟨s', e', g'⟩ := emits_run P hb n rs (rs0 ++ [r]) (s.add P r) (by simp at h ⊢; omega) (by
      unfold Mem.add; split
      · exact ⟨by rw [g.all]; simp, .inl rfl, by simp, g.on, g.free⟩
      · rename_i q; rw [not_or] at q
        refine ⟨by rw [g.all]; simp, .inr (by simp; omega), ?_, g.on, g.free⟩
        intro x hx; rcases List.mem_append.1 hx with hx | hx
        · exact g.low x hx
        · rw [List.mem_singleton.1 hx]; omega)
    exact ⟨s', by unfold emits; simp only [bind_run, e, e'], by simpa using g'⟩
/-- For any records, capacity and levels, with a target whose `handle` does not raise, and `flushOnClose` true: after all records, the target has got the first ones, each once and in order, and the buffer has the rest, fewer than `capacity` (or none) and all below `flushLevel`; after `close` the target has got all, and the lock is free. -/
def MemoryLaw : Prop := ∀ (P : MemOpts) (n : Nat) (rs : List Rc), (∀ r, P.bad r = false) → P.onClose = true → rs.length < n → ∃ s s', emits (memW1 P n) rs {} = (.ok (), s) ∧ MemGood P s rs ∧
  memClose (memW2 P n) (.o 0) s = (.ok (), s') ∧ s'.given = rs ∧ s'.buf = [] ∧ s'.target = false ∧ s'.lock = 0
theorem memoryLaw_proven : MemoryLaw := fun P n rs hb hc hn => by
  obtain ⟨s, e, g⟩ := emits_run P hb n rs [] {} (by simpa using hn) ⟨rfl, .inl rfl, by simp, rfl, rfl⟩
  rw [List.nil_append] at g
  refine ⟨s, { s with buf := [], given := s.given ++ s.buf, it := [], target := false }, e, g, ?_, ?_⟩
  · have fo : (memW2 P n).attr "flushOnClose" (.o 0) s = (.ok (.bool P.onClose), s) := rfl
    have tr (b : Bool) (s : Mem) : (memW2 P n).truth (.bool b) s = (.ok b, s) := rfl
    have fl (s : Mem) (h : s.buf.length < n) : do_ (memW1 P n) "_.flush()" [.o 0] s = (.ok (), if s.target then { s with buf := [], given := s.given ++ s.buf, it := [] } else s) := by
      show (do let _ ← (do memFlush (memW P) n (.o 0); return X.none : M Mem X X) : M Mem X Unit) s = _
      simp only [bind_run, memFlush_run P hb n s h, pure_run]
    have fl2 (s : Mem) : do_ (memW2 P n) "_.flush()" [.o 0] s = do_ (memW1 P n) "_.flush()" [.o 0] s := rfl
    have lo (s : Mem) : (memW2 P n).attr "lock" (.o 0) s = (.ok (.o 6), s) := rfl
    have en (s : Mem) : (memW2 P n).call "_.__enter__()" [.o 6] s = (.ok (.bool true), { s with lock := s.lock + 1 }) := rfl
    have ex (s : Mem) : do_ (memW2 P n) "_.__exit__()" [.o 6] s = (.ok (), { s with lock := s.lock - 1 }) := rfl
    have st (s : Mem) : (memW2 P n).setattr "target" (.o 0) (memW2 P n).none s = (.ok (), { s with target := false }) := rfl
    have hcl (s : Mem) : do_ (memW1 P n) "logging.Handler.close(_)" [.o 0] s = (.ok (), s) := rfl
    have bc (s : Mem) (h : s.target = false) (h' : s.buf.length < n) : do_ (memW2 P n) "BufferingHandler.close(_)" [.o 0] s = (.ok (), s) := by
      show (do let _ ← (do bufClose (memW1 P n) (.o 0); return X.none : M Mem X X) : M Mem X Unit) s = _
      have : bufClose (memW1 P n) (.o 0) s = (.ok (), s) := finallyX_ok (s1 := s) (by rw [fl s h', h]; rfl) (hcl s)
      simp only [bind_run, this, pure_run]
    have hl : s.buf.length < n := by have := congrArg List.length g.all; simp at this; omega
    unfold memClose withX
    refine finallyX_ok (s1 := { s with buf := [], given := s.given ++ s.buf, it := [] }) ?_ ?_
    · simp only [bind_run, fo, tr, hc, ite_true, fl2, fl s hl, g.on]
    · simp only [bind_run, lo, en]
      refine (finallyX_ok (r := .ok ()) (s1 := { s with buf := [], given := s.given ++ s.buf, it := [], target := false, lock := s.lock + 1 }) ?_ (ex _)).trans ?_
      · simp only [bind_run, st]; exact bc _ rfl (by show 0 < n; omega)
      · simp only [show s.lock + 1 - 1 = s.lock by omega]
  · exact ⟨g.all.symm, rfl, rfl, g.free⟩
/-- A program that goes on after an exception of `emit` -/
def emitsOn (W : World Mem X) : List Rc → M Mem X Unit
  | [] => pure ()
  | r :: l => do tryX (bufEmit W (.o 0, .rc r)) (onAll fun _ => pure ()); emitsOn W l
/-- The same for a target whose `handle` can raise: no record is given to it twice. -/
def MemoryLawAny : Prop := ∀ (P : MemOpts) (n : Nat) (rs : List Rc), rs.Nodup → rs.length < n → (emitsOn (memW1 P n) rs {}).2.given.Nodup
/-- With the capacity 2 and a second record for which `handle` raises, the first record is given again with the third, and that one never comes. -/
theorem memoryLawAny_refuted : ¬MemoryLawAny := fun H => absurd (H ⟨2, 40, true, fun _ => 20, fun r => r.id == 2⟩ 9 [⟨1, 1, 1⟩, ⟨2, 1, 1⟩, ⟨3, 1, 1⟩] (by decide) (by decide)) (by decide +kernel)

/-! ### QueueListener -/

/-- The queue (a record, or None for the sentinel); the calls of `handle` of the handlers, with the number of the handler; what is left of a loop over the handlers; the items for which `task_done` was not called yet; whether the listener has its thread; whether the thread ended by an exception -/
structure Que where
  q : List (Option Rc) := []
  given : List (Nat × Rc) := []
  it : List Nat := []
  open_ : Int := 0
  thread : Bool := true
  died : Bool := false
/-- The number of handlers, their levels, `respect_handler_level`, the levels of the records, whether the queue has `task_done`, and for which handler and record `handle` raises ValueError -/
structure QueOpts where
  handlers : Nat
  lev : Nat → Int
  respect : Bool
  level : Rc → Int
  done : Bool
  bad : Nat → Rc → Bool
def queItem : Option Rc → X | some r => .rc r | none => .none
def queW (P : QueOpts) : World Que X := { empty Que with
  attr := fun n o => match n, o with
    | "queue", .o 0 => pure (.o 1)
    | "handlers", .o 0 => pure (.o 2)
    | "_sentinel", .o 0 => pure .none
    | "_thread", .o 0 => fun s => (.ok (if s.thread then .o 3 else .none), s)
    | "respect_handler_level", .o 0 => pure (.bool P.respect)
    | "levelno", .rc r => pure (.int (P.level r))
    | "level", .o (k + 10) => pure (.int (P.lev k))
    | _, _ => odd
  setattr := fun n o v => match n, o, v with
    | "_thread", .o 0, .none => fun s => (.ok (), { s with thread := false })
    | _, _, _ => odd
  call := fun n a => match n, a with
    | "_.get(_)", [.o 1, .bool true] => fun s => match s.q with | [] => (.error (.exc "waits for ever"), s) | r :: q => (.ok (queItem r), { s with q := q })
    | "_.put_nowait(_)", [.o 1, .none] => fun s => (.ok .none, { s with q := s.q ++ [none], open_ := s.open_ + 1 })
    | "_.task_done()", [.o 1] => fun s => (.ok .none, { s with open_ := s.open_ - 1 })
    | "iter(_)", [.o 2] => fun s => (.ok (.o 4), { s with it := List.range P.handlers })
    | "_.handle(_)", [.o (k + 10), .rc r] => fun s => (if P.bad k r then .error (.exc "ValueError") else .ok .none, { s with given := s.given ++ [(k, r)] })
    | "_ >= _", [.int a, .int b] => pure (.bool (decide (a ≥ b)))
    | _, _ => odd
  test := fun n a => match n, a with
    | "hasattr(_, 'task_done')", [.o 1] => pure P.done
    | n, a => (empty Que).test n a
  next := fun o => match o with
    | .o 4 => fun s => match s.it with | [] => (.ok none, s) | k :: l => (.ok (some (.o (k + 10))), { s with it := l })
    | _ => odd }
/-- With the methods of the listener. The thread that runs `_monitor` ends with it, also by an exception; `join` waits for that, so it runs here. -/
def queW1 (P : QueOpts) : World Que X := { queW P with call := fun k a => match k, a with
  | "_.dequeue(_)", [h, b] => dequeue (queW P) (h, b)
  | "_.prepare(_)", [h, r] => listenerPrepare (h, r)
  | k, a => (queW P).call k a }
def queW2 (P : QueOpts) (n : Nat) : World Que X := { queW1 P with call := fun k a => match k, a with
  | "_.handle(_)", [.o 0, r] => do listenerHandle (queW1 P) n (.o 0, r); return .none
  | k, a => (queW1 P).call k a }
def queW3 (P : QueOpts) (n : Nat) : World Que X := { queW2 P n with call := fun k a => match k, a with
  | "_.enqueue_sentinel()", [h] => do enqueueSentinel (queW2 P n) h; return .none
  | "_.join()", [.o 3] => tryX (do monitor (queW2 P n) n (.o 0); return .none) (onAll fun _ s => (.ok .none, { s with died := true }))
  | k, a => (queW2 P n).call k a }
/-- What `handle` of the listener gives to the handlers -/
def QueOpts.wants (P : QueOpts) (r : Rc) (k : Nat) : Bool := !P.respect || decide (P.level r ≥ P.lev k)
def QueOpts.gives (P : QueOpts) (l : List Nat) (r : Rc) : List (Nat × Rc) := (l.filter (P.wants r)).map (·, r)
theorem queLoop_run (P : QueOpts) (hb : ∀ k r, P.bad k r = false) (r : Rc) : ∀ (l : List Nat) (n : Nat) (s : Que), l.length < n → s.it = l →
    forX (queW1 P) (fun (_ : Unit) handler => do
      let process ← if (← (queW1 P).truth (← (queW1 P).attr "respect_handler_level" (.o 0))) = false then pure true else do
        let l ← (queW1 P).attr "levelno" (.rc r)
        asks (queW1 P) "_ >= _" [l, ← (queW1 P).attr "level" handler]
      if process = true then do_ (queW1 P) "_.handle(_)" [handler, .rc r]) (.o 4) n () s = (.ok (), { s with given := s.given ++ P.gives l r, it := [] })
  | [], n, s, h, e => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    have nx : (queW1 P).next (.o 4) s = (.ok none, s) := by show (match s.it with | [] => _ | r :: l => _) = _; rw [e]
    unfold forX whileX; simp only [bind_run, nx, pure_run]; cases s; simp only at e; subst e; simp [QueOpts.gives]
  | k :: l, n, s, h, e => by
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
    have nx : (queW1 P).next (.o 4) s = (.ok (some (.o (k + 10))), { s with it := l }) := by show (match s.it with | [] => _ | r :: l => _) = _; rw [e]
    have re (s : Que) : (queW1 P).attr "respect_handler_level" (.o 0) s = (.ok (.bool P.respect), s) := rfl
    have tr (b : Bool) (s : Que) : (queW1 P).truth (.bool b) s = (.ok b, s) := rfl
    have le (s : Que) : (queW1 P).attr "levelno" (.rc r) s = (.ok (.int (P.level r)), s) := rfl
    have lv (s : Que) : (queW1 P).attr "level" (.o (k + 10)) s = (.ok (.int (P.lev k)), s) := rfl
    have ge (s : Que) : asks (queW1 P) "_ >= _" [.int (P.level r), .int (P.lev k)] s = (.ok (decide (P.level r ≥ P.lev k)), s) := rfl
    have ha (s : Que) : do_ (queW1 P) "_.handle(_)" [.o (k + 10), .rc r] s = (.ok (), { s with given := s.given ++ [(k, r)] }) := by
      refine do_run (x := .none) ?_; show ((if P.bad k r then Except.error (X.exc "ValueError") else Except.ok X.none), _) = _; rw [hb]; rfl
    have ih (g) := queLoop_run P hb r l n { s with it := l, given := g } (by simp at h; omega) rfl
    unfold forX at ih ⊢; unfold whileX
    simp only [bind_run, re, tr, le, lv, ge, ite_run, pure_run] at ih
    simp only [bind_run, nx, re, tr, le, lv, ge, ite_run, pure_run]
    cases a : P.respect <;> by_cases b : P.level r ≥ P.lev k <;> simp [a, b, ha, ih, QueOpts.gives, QueOpts.wants]
theorem queHandle_run (P : QueOpts) (hb : ∀ k r, P.bad k r = false) (n : Nat) (hn : P.handlers < n) (r : Rc) (s : Que) :
    do_ (queW2 P n) "_.handle(_)" [.o 0, .rc r] s = (.ok (), { s with given := s.given ++ P.gives (List.range P.handlers) r, it := [] }) := by
  show (do let _ ← (do listenerHandle (queW1 P) n (.o 0, .rc r); return X.none : M Que X X) : M Que X Unit) s = _
  have pr : (queW1 P).call "_.prepare(_)" [.o 0, .rc r] s = (.ok (.rc r), s) := rfl
  have hs : (queW1 P).attr "handlers" (.o 0) s = (.ok (.o 2), s) := rfl
  have it : (queW1 P).call "iter(_)" [.o 2] s = (.ok (.o 4), { s with it := List.range P.handlers }) := rfl
  have L := queLoop_run P hb r (List.range P.handlers) n { s with it := List.range P.handlers } (by simpa using hn) rfl
  unfold listenerHandle over
  simp only [bind_run] at L
  simp only [bind_run, pr, hs, it, L, pure_run]
/-- The thread, with these records and then the sentinel in the queue -/
theorem monitor_run (P : QueOpts) (hb : ∀ k r, P.bad k r = false) (n : Nat) (hn : P.handlers < n) : ∀ (rs : List Rc) (m : Nat) (s : Que), rs.length < m → s.q = rs.map some ++ [none] → ∃ s',
    whileX (queW2 P n) (fun (_ : Unit) => do if (← monitorStep (queW2 P n) (.o 0) (.o 1) P.done) = true then return .inr () else return .inl ()) m () s = (.ok (), s') ∧
    s'.q = [] ∧ s'.given = s.given ++ rs.flatMap (P.gives (List.range P.handlers)) ∧ s'.open_ = s.open_ - (if P.done then (rs.length : Int) + 1 else 0) ∧ s'.thread = s.thread ∧ s'.died = s.died
  | [], m, s, h, e => by
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at h; omega⟩
    have de : (queW2 P n).call "_.dequeue(_)" [.o 0, (queW2 P n).bool true] s = (.ok .none, { s with q := [] }) := by
      show dequeue (queW P) (.o 0, .bool true) s = _
      have a1 : (queW P).attr "queue" (.o 0) s = (.ok (.o 1), s) := rfl
      have a2 : (queW P).call "_.get(_)" [.o 1, .bool true] s = (.ok .none, { s with q := [] }) := by show (match s.q with | [] => _ | r :: q => _ : Res Que X X) = _; rw [e]; rfl
      unfold dequeue; simp only [bind_run, a1, a2]
    have se (s : Que) : (queW2 P n).attr "_sentinel" (.o 0) s = (.ok .none, s) := rfl
    have sa : (queW2 P n).same .none .none = true := rfl
    have td (s : Que) : do_ (queW2 P n) "_.task_done()" [.o 1] s = (.ok (), { s with open_ := s.open_ - 1 }) := rfl
    refine ⟨{ s with q := [], open_ := if P.done then s.open_ - 1 else s.open_ }, ?_, rfl, by simp, ?_, rfl, rfl⟩
    · have st : monitorStep (queW2 P n) (.o 0) (.o 1) P.done s = (.ok true, { s with q := [], open_ := if P.done then s.open_ - 1 else s.open_ }) := by
        refine tryX_ok ?_
        simp only [bind_run, de, se, sa, ite_true, ite_run, td, pure_run]
        cases P.done <;> simp
      unfold whileX; rw [bind_run, bind_run, st]; rfl
    · show (if P.done then s.open_ - 1 else s.open_) = _; cases P.done <;> simp
  | r :: rs, m, s, h, e => by
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by simp at h; omega⟩
    have de : (queW2 P n).call "_.dequeue(_)" [.o 0, (queW2 P n).bool true] s = (.ok (.rc r), { s with q := rs.map some ++ [none] }) := by
      show dequeue (queW P) (.o 0, .bool true) s = _
      have a1 : (queW P).attr "queue" (.o 0) s = (.ok (.o 1), s) := rfl
      have a2 : (queW P).call "_.get(_)" [.o 1, .bool true] s = (.ok (.rc r), { s with q := rs.map some ++ [none] }) := by show (match s.q with | [] => _ | r :: q => _ : Res Que X X) = _; rw [e]; rfl
      unfold dequeue; simp only [bind_run, a1, a2]
    have se (s : Que) : (queW2 P n).attr "_sentinel" (.o 0) s = (.ok .none, s) := rfl
    have sa : (queW2 P n).same (.rc r) .none = false := rfl
    have td (s : Que) : do_ (queW2 P n) "_.task_done()" [.o 1] s = (.ok (), { s with open_ := s.open_ - 1 }) := rfl
    obtain ⟨s', e', q', g', o', t', d'⟩ := monitor_run P hb n hn rs m { s with q := rs.map some ++ [none], given := s.given ++ P.gives (List.range P.handlers) r, it := [], open_ := if P.done then s.open_ - 1 else s.open_ } (by simp at h; omega) rfl
    refine ⟨s', ?_, q', by rw [g']; simp, ?_, t', d'⟩
    · unfold whileX
      have st : monitorStep (queW2 P n) (.o 0) (.o 1) P.done s = (.ok false, { s with q := rs.map some ++ [none], given := s.given ++ P.gives (List.range P.handlers) r, it := [], open_ := if P.done then s.open_ - 1 else s.open_ }) := by
        refine tryX_ok ?_
        simp only [bind_run, de, se, sa, Bool.false_eq_true, ite_false, queHandle_run P hb n hn, ite_run, td, pure_run]
        cases P.done <;> simp
      rw [bind_run, bind_run, st]; exact e'
    · rw [o']; cases P.done <;> simp <;> omega
/-- For any handlers whose `handle` does not raise, levels, records `rs` that were put before `stop()` and that the thread has not yet taken, and any calls of `handle` before: `stop()` returns, each handler (that has the level, if the levels are respected) was given each of these records once and in order,
nothing is left in the queue, the thread has ended, the listener has none, and `queue.join()` would return if the queue counts. -/
def StopLaw : Prop := ∀ (P : QueOpts) (n : Nat) (rs : List Rc) (before : List (Nat × Rc)), (∀ k r, P.bad k r = false) → P.handlers < n → rs.length < n → ∃ s, listenerStop (queW3 P n) (.o 0) { q := rs.map some, given := before, open_ := rs.length } = (.ok (), s) ∧
  s.given = before ++ rs.flatMap (P.gives (List.range P.handlers)) ∧ s.q = [] ∧ s.thread = false ∧ s.died = false ∧ (P.done = true → s.open_ = 0)
theorem stopLaw_proven : StopLaw := fun P n rs before hb hh hn => by
  obtain ⟨s', e', q', g', o', t', d'⟩ := monitor_run P hb n hh rs n { q := rs.map some ++ [none], given := before, open_ := rs.length + 1 } hn rfl
  have th (s : Que) : (queW3 P n).attr "_thread" (.o 0) s = (.ok (if s.thread then .o 3 else .none), s) := rfl
  have tr (s : Que) : (queW3 P n).truth (.o 3) s = (.ok true, s) := rfl
  have en : do_ (queW3 P n) "_.enqueue_sentinel()" [.o 0] { q := rs.map some, given := before, open_ := rs.length } = (.ok (), { q := rs.map some ++ [none], given := before, open_ := rs.length + 1 }) := rfl
  have jo : do_ (queW3 P n) "_.join()" [.o 3] { q := rs.map some ++ [none], given := before, open_ := rs.length + 1 } = (.ok (), s') := by
    show (do let _ ← tryX (do monitor (queW2 P n) n (.o 0); return X.none) (onAll fun _ s => (.ok .none, { s with died := true })) : M Que X Unit) _ = _
    have a1 (s : Que) : (queW2 P n).attr "queue" (.o 0) s = (.ok (.o 1), s) := rfl
    have a2 (s : Que) : (queW2 P n).test "hasattr(_, 'task_done')" [.o 1] s = (.ok P.done, s) := rfl
    have mo : monitor (queW2 P n) n (.o 0) { q := rs.map some ++ [none], given := before, open_ := rs.length + 1 } = (.ok (), s') := by unfold monitor; simp only [bind_run, a1, a2]; exact e'
    rw [bind_run, tryX_ok (a := X.none) (s' := s') (by rw [bind_run, mo]; rfl)]; rfl
  have st (s : Que) : (queW3 P n).setattr "_thread" (.o 0) (queW3 P n).none s = (.ok (), { s with thread := false }) := rfl
  refine ⟨{ s' with thread := false }, ?_, g', q', rfl, d', fun h => ?_⟩
  · unfold listenerStop; simp only [bind_run, th, ite_true, tr, en, jo, st]
  · show s'.open_ = 0; rw [o', h]; simp
/-- The same for handlers that can raise: after `stop()` nothing is left in the queue. -/
def StopLawAny : Prop := ∀ (P : QueOpts) (n : Nat) (rs : List Rc), P.handlers < n → rs.length < n → (listenerStop (queW3 P n) (.o 0) { q := rs.map some, open_ := rs.length }).2.q = []
/-- One handler that raises for the first of two records: the thread ends there, and `stop()` returns with the second record in the queue. -/
theorem stopLawAny_refuted : ¬StopLawAny := fun H => absurd (H ⟨1, fun _ => 0, false, fun _ => 20, true, fun _ r => r.id == 1⟩ 5 [⟨1, 1, 1⟩, ⟨2, 1, 1⟩] (by decide) (by decide)) (by decide +kernel)
end PyLean.TextLibs.Lh
