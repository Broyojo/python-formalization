import PyLean.CoreLibs.Thn.Model

/-! What the functions of a thread handle do. -/

namespace PyLean.CoreLibs.Thn
variable {S : Type}

/-- The state while the mutex of the handle is held, and after it is given back -/
def held (W : World S) (m : Mem S) : Mem S := (W.int .lock m).2
def freed (W : World S) (m : Mem S) : Mem S := (W.int .unlock m).2
def marked (W : World S) (s : Nat) (m : Mem S) : Mem S := freed W { held W m with h := { (held W m).h with state := s } }
/-- One of the two lists is changed under the mutex of the runtime -/
def listed (W : World S) (f : Mem S → Mem S) (m : Mem S) : Mem S := (W.int .headUnlock (f (W.int .headLock m).2)).2
/-- The handle is in no list any more, or not in this one -/
def unlisted (me : Nat) (l : List Nat) : List Nat := l.filter (· ≠ me)
def raised (W : World S) (cls text : String) (m : Mem S) : Mem S := (W.int (.raise cls text) m).2
def exits (W : World S) (m : Mem S) : Mem S := { (W.int .notify m).2 with h := { (W.int .notify m).2.h with exiting := true } }
def once (m : Mem S) : Mem S := { m with h := { m.h with once := true } }

def New (W : World S) (me : Nat) (m : Mem S) : Bool × Mem S :=
  let a := W.int .calloc m
  if a.1 = 0 then (false, (W.int .noMemory a.2).2)
  else (true, listed W (fun m => { m with handles := m.handles ++ [me] }) { a.2 with h := { ident := 0, os := 0, hasOs := false, state := 1, mutex := 0, exiting := false, once := false, refs := 1 } })
/-- -1 when the thread could not be detached -/
def Detached (W : World S) (m : Mem S) : Int × Mem S :=
  let a := W.int (.detachThread m.h.os) m
  if m.h.hasOs = true ∧ a.1 ≠ 0 then (-1, (W.int (.print "detach_thread: failed detaching thread\n") a.2).2)
  else (0, if m.h.hasOs then a.2 else m)
def Dropped (W : World S) (me : Nat) (m : Mem S) : Mem S :=
  let less := { m with h := { m.h with refs := m.h.refs - 1 } }
  let out := listed W (fun m => { m with handles := unlisted me m.handles }) less
  let d := Detached W out
  if 1 < m.h.refs then less
  else (W.int .rawFree (if out.h.state ≠ 3 then out else if d.1 = 0 then { d.2 with h := { d.2.h with state := 4 } } else d.2)).2
/-- The handle of another thread that was started, in the child process -/
def forgotten (W : World S) (me : Nat) (m : Mem S) : Mem S :=
  let m := exits W { m with h := { m.h with state := 4, once := true, mutex := 0 } }
  listed W (fun m => { m with shutdown := unlisted me m.shutdown }) { m with handles := unlisted me m.handles }
def Forked (W : World S) (l : List (Nat × Handle)) (m : Mem S) : List Handle × Mem S :=
  let mine := W.int .myIdent m
  l.foldl (fun (done, m) (me, h) =>
    let m := if h.ident = mine.1.toNat ∨ h.state = 1 then { m with h := h } else forgotten W me { m with h := h }
    (done ++ [m.h], m)) ([], mine.2)
/-- A function that only one thread runs with success -/
def Once (W : World S) (f : Mem S → Int × Mem S) (m : Mem S) : Int × Mem S :=
  let a := W.int .once m
  let b := f a.2
  if m.h.once then (0, m)
  else if a.1 ≠ 0 then (0, once a.2)
  else if b.1 < 0 then (-1, b.2) else (0, once b.2)
def Joined (W : World S) (m : Mem S) : Int × Mem S :=
  let a := held W m
  let b := W.int (.joinThread a.h.os) (W.int .detach (freed W a)).2
  let c := (W.int .attach b.2).2
  if a.h.hasOs = false then (0, marked W 4 (freed W a))
  else if b.1 = 0 then (0, marked W 4 c)
  else (-1, raised W "RuntimeError" "Failed joining thread" c)
def Ended (W : World S) (m : Mem S) : Int × Mem S :=
  let a := Detached W m
  if a.1 = 0 then (0, marked W 4 (exits W a.2)) else (-1, raised W "RuntimeError" "failed detaching handle" a.2)
/-- 0 for a handle whose thread was started, and -1 -/
def Started (W : World S) (m : Mem S) : Int × Mem S :=
  if 3 ≤ (held W m).h.state then (0, freed W (held W m)) else (-1, raised W "RuntimeError" "thread not started" (freed W (held W m)))
/-- 0 when this thread can wait for the thread, and -1 -/
def Waitable (W : World S) (m : Mem S) : Int × Mem S :=
  let mine := W.int .myIdent (freed W (held W m))
  let f := W.int .finalizing mine.2
  if m.h.exiting = true then (0, m)
  else if mine.1 = (held W m).h.ident then (-1, raised W "RuntimeError" "Cannot join current thread" mine.2)
  else if f.1 = 0 then (0, f.2)
  else (-1, raised W "PythonFinalizationError" "cannot join thread at interpreter shutdown" f.2)

/-- The time of the next wait: what is left is asked for twice, and the second answer is taken when the first is above 0. So it can be below 0, which is a wait without a limit. -/
def left (W : World S) (deadline ns : Int) (m : Mem S) : Int × Mem S :=
  let a := W.int (.deadlineGet deadline) m
  if deadline = 0 then (ns, m) else if a.1 ≤ 0 then (0, a.2) else W.int (.deadlineGet deadline) a.2
/-- The waits for the event with this deadline, from one with the time `ns`, end with this number: 1 for the event, 0 for a time that is over, -1 for an exception of a signal handler. -/
inductive Waited (W : World S) (deadline : Int) : Int → Mem S → Int × Mem S → Prop
  | set {ns m} : (W.int (.waitTimed ns 1) m).1 ≠ 0 → Waited W deadline ns m (1, (W.int (.waitTimed ns 1) m).2)
  | over {ns m a} : W.int (.waitTimed ns 1) m = (0, a) → (left W deadline ns a).1 = 0 → Waited W deadline ns m (0, (left W deadline ns a).2)
  | raised {ns m a b r} : W.int (.waitTimed ns 1) m = (0, a) → left W deadline ns a = b → b.1 ≠ 0 → W.int .pendingCalls b.2 = r → r.1 < 0 → Waited W deadline ns m (-1, r.2)
  | again {ns m a b r q} : W.int (.waitTimed ns 1) m = (0, a) → left W deadline ns a = b → b.1 ≠ 0 → W.int .pendingCalls b.2 = r → 0 ≤ r.1 → Waited W deadline b.1 r.2 q → Waited W deadline ns m q
def JoinSays (W : World S) (ns : Int) (m : Mem S) (r : Int × Mem S) : Prop :=
  let a := Started W m
  let b := Waitable W a.2
  let d := if ns = -1 then (0, b.2) else W.int (.deadlineInit ns) b.2
  if a.1 = -1 then r = a
  else if b.1 = -1 then r = b
  else ∃ q, Waited W d.1 ns d.2 q ∧ r = if q.1 = 1 then Once W (Joined W) q.2 else q
/-- The timeout of join(): `none` for an exception -/
def timeout (W : World S) (args : List (Option Nat)) (m : Mem S) : Option Int × Mem S :=
  match args with
  | [] | [none] => (some (-1), m)
  | [some o] => (if (W.seconds o m).1.1 < 0 then none else some (W.seconds o m).1.2, (W.seconds o m).2)
  | l => (none, raised W "TypeError" s!"join() takes at most 1 argument ({l.length} given)" m)
def JoinMethodSays (W : World S) (args : List (Option Nat)) (m : Mem S) (r : Res × Mem S) : Prop :=
  match timeout W args m with
  | (none, m) => r = (.null, m)
  | (some ns, m) => ∃ q, JoinSays W ns m q ∧ r = (if q.1 < 0 then .null else .none, q.2)

structure Fns (S : Type) where
  getState : World S → Mem S → Nat × Mem S
  setState : World S → Nat → Mem S → Mem S
  getIdent : World S → Mem S → Nat × Mem S
  getOs : World S → Mem S → Option Nat × Mem S
  add : World S → Nat → Mem S → Mem S
  clear : World S → Mem S → Mem S
  remove : World S → Nat → Mem S → Mem S
  new : World S → Nat → Mem S → Bool × Mem S
  incref : Mem S → Mem S
  detach : World S → Mem S → Int × Mem S
  decref : World S → Nat → Mem S → Mem S
  fork : World S → List (Nat × Handle) → Mem S → List Handle × Mem S
  joinThread : World S → Mem S → Int × Mem S
  started : World S → Mem S → Int × Mem S
  join : World S → Nat → Int → Mem S → Option (Int × Mem S)
  setDoneOnce : World S → Mem S → Int × Mem S
  setDone : World S → Mem S → Int × Mem S
  objNew : World S → Nat → Mem S → Int × Mem S
  objDealloc : World S → Nat → Mem S → Mem S
  objRepr : World S → Mem S → Int × Mem S
  objIdent : World S → Mem S → Int × Mem S
  objJoin : World S → Nat → List (Option Nat) → Mem S → Option (Res × Mem S)
  objIsDone : World S → Mem S → Res × Mem S
  objSetDone : World S → Mem S → Res × Mem S
def fns : Fns S := ⟨Thn.getState, Thn.setState, Thn.getIdent, Thn.getOs, addShutdown, clearShutdown, removeShutdown, Thn.new, Thn.incref, detachThread, Thn.decref, afterFork, Thn.joinThread, checkStarted, Thn.join, Thn.setDoneOnce, Thn.setDone, Thn.objNew, Thn.objDealloc, Thn.objRepr, Thn.objIdent, Thn.objJoin, Thn.objIsDone, Thn.objSetDone⟩

structure Law (F : Fns S) : Prop where
  getState : ∀ W m, F.getState W m = ((held W m).h.state, freed W (held W m))
  setState : ∀ W s m, F.setState W s m = marked W s m
  getIdent : ∀ W m, F.getIdent W m = ((held W m).h.ident, freed W (held W m))
  getOs : ∀ W m, F.getOs W m = (if (held W m).h.hasOs then some (held W m).h.os else none, freed W (held W m))
  add : ∀ W me m, F.add W me m = listed W (fun m => { m with shutdown := m.shutdown ++ [me] }) m
  clear : ∀ W m, F.clear W m = listed W (fun m => { m with shutdown := [] }) m
  remove : ∀ W me m, F.remove W me m = listed W (fun m => { m with shutdown := unlisted me m.shutdown }) m
  new : ∀ W me m, F.new W me m = New W me m
  incref : ∀ m, F.incref m = { m with h := { m.h with refs := m.h.refs + 1 } }
  detach : ∀ W m, F.detach W m = Detached W m
  decref : ∀ W me m, F.decref W me m = Dropped W me m
  fork : ∀ W l m, F.fork W l m = Forked W l m
  joinThread : ∀ W m, F.joinThread W m = Joined W m
  started : ∀ W m, F.started W m = Started W m
  join : ∀ W ns m r, (∃ n, F.join W n ns m = some r) ↔ JoinSays W ns m r
  setDoneOnce : ∀ W m, F.setDoneOnce W m = Ended W m
  setDone : ∀ W m, F.setDone W m = if (Started W m).1 < 0 then Started W m else Once W (Ended W) (Started W m).2
  objNew : ∀ W me m, F.objNew W me m =
    let a := New W me m
    let b := W.int .alloc a.2
    if a.1 = false then (0, a.2) else if b.1 = 0 then (0, Dropped W me b.2) else b
  objDealloc : ∀ W me m, F.objDealloc W me m = (W.int .decrefType (W.int .tpFree (Dropped W me (W.int .untrack m).2)).2).2
  objRepr : ∀ W m, F.objRepr W m = W.int (.format "<%s object: ident=%llu>" (held W m).h.ident) (freed W (held W m))
  objIdent : ∀ W m, F.objIdent W m = W.int (.ofNat (held W m).h.ident) (freed W (held W m))
  objJoin : ∀ W args m r, (∃ n, F.objJoin W n args m = some r) ↔ JoinMethodSays W args m r
  objIsDone : ∀ W m, F.objIsDone W m =
    let a := Once W (Joined W) m
    if m.h.exiting = false then (.false, m) else (if a.1 < 0 then .null else .true, a.2)
  objSetDone : ∀ W m, F.objSetDone W m =
    let a := if (Started W m).1 < 0 then Started W m else Once W (Ended W) (Started W m).2
    (if a.1 < 0 then .null else .none, a.2)

end PyLean.CoreLibs.Thn
