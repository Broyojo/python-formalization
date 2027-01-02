import PyLean.CoreLibs.Thr.Model

/-! What the functions of Python/thread.c do. -/

namespace PyLean.CoreLibs.Thr
variable {P K O S : Type}

/-- t nanoseconds as microseconds, rounded up -/
def up (t : Int) : Int := -((-t) / 1000)
/-- The timeout that _PyMutex_LockTimed() gets for t: -1 for no limit, or t as whole microseconds, at most the largest PyTime_t -/
def limit (t : Int) : Int := if t < 0 then -1 else min MAX (up t * 1000)

/-- The attributes of condition variables are made, with the clock CLOCK_MONOTONIC if the system takes it -/
def started (W : World P K O S) (rt : Rt) (s : S) : Rt × S :=
  let r := W.condattrSetclock 1 (W.condattrInit s).2
  ({ rt with initialized := 1, lib := if rt.lib = 0 then 1 else rt.lib, monotonic := decide (r.1 = 0) || rt.monotonic }, r.2)

/-- No try without waiting is interrupted -/
def Real (W : World P K O S) : Prop := ∀ lock s, (W.lockTimed lock 0 0 s).1 ≠ .intr

/-- The ways in which a lock is waited for, t nanoseconds, where d is the end of the time: what comes out -/
inductive Waits (W : World P K O S) (lock : P) (d : Int) : Int → S → LockStatus × S → Prop
  /-- It is free. -/
  | free {t s s1} : W.lockTimed lock 0 0 s = (.acquired, s1) → Waits W lock d t s (.acquired, s1)
  /-- It is not, and there is no time. -/
  | busy {t s s1} : W.lockTimed lock 0 0 s = (.failure, s1) → up t = 0 → Waits W lock d t s (.failure, s1)
  /-- It is waited for without the thread state, and the time is over or the lock is there. -/
  | slept {t s s1 r s2} : W.lockTimed lock 0 0 s = (.failure, s1) → up t ≠ 0 → W.lockTimed lock (limit t) 4 (W.detach s1) = (r, s2) → r ≠ .intr → Waits W lock d t s (r, W.attach s2)
  /-- A signal comes, and its handler raises. -/
  | raised {t s s1 s2 p s3} : W.lockTimed lock 0 0 s = (.failure, s1) → up t ≠ 0 → W.lockTimed lock (limit t) 4 (W.detach s1) = (.intr, s2) → W.pending (W.attach s2) = (p, s3) → p < 0 → Waits W lock d t s (.intr, s3)
  /-- The handler is done after the end of the time. -/
  | late {t s s1 s2 p s3 now s4} : W.lockTimed lock 0 0 s = (.failure, s1) → up t ≠ 0 → W.lockTimed lock (limit t) 4 (W.detach s1) = (.intr, s2) → W.pending (W.attach s2) = (p, s3) → 0 ≤ p → 0 < t → W.clock s3 = (now, s4) → d < now → Waits W lock d t s (.failure, s4)
  /-- There is time left. -/
  | again {t s s1 s2 p s3 now s4 x} : W.lockTimed lock 0 0 s = (.failure, s1) → up t ≠ 0 → W.lockTimed lock (limit t) 4 (W.detach s1) = (.intr, s2) → W.pending (W.attach s2) = (p, s3) → 0 ≤ p → 0 < t → W.clock s3 = (now, s4) → now ≤ d → Waits W lock d (d - now) s4 x → Waits W lock d t s x
  /-- There is no limit. -/
  | forever {t s s1 s2 p s3 x} : W.lockTimed lock 0 0 s = (.failure, s1) → up t ≠ 0 → W.lockTimed lock (limit t) 4 (W.detach s1) = (.intr, s2) → W.pending (W.attach s2) = (p, s3) → 0 ≤ p → t ≤ 0 → Waits W lock d t s3 x → Waits W lock d t s x
/-- The same from the start: the end of the time is taken from the clock once, before the first try -/
def Waited (W : World P K O S) (lock : P) (t : Int) (s : S) (x : LockStatus × S) : Prop :=
  if 0 < t then Waits W lock (min MAX ((W.clock s).1 + t)) t (W.clock s).2 x else Waits W lock 0 t s x

/-- What is left of a stack size that is not 0 -/
def sized (W : World P K O S) (n : Nat) (rt : Rt) (s : S) : Int × Rt × S :=
  let i := W.attrInit s
  let r := W.attrSetstacksize n i.2
  if i.1 ≠ 0 then (-1, rt, i.2) else if r.1 ≠ 0 then (-1, rt, W.attrDestroy r.2) else (0, { rt with stacksize := n }, W.attrDestroy r.2)

/-- The time that a number of seconds gives, in nanoseconds -/
def timed (W : World P K O S) (r : Option Int × S) : (Int × Option Int) × S :=
  match r.1 with
  | none => ((-1, none), r.2)
  | some t =>
    if t < 0 then ((-1, none), W.raise "ValueError" "timeout value must be a non-negative number" r.2)
    else if 9223372036854775000 < t then ((-1, none), W.raise "OverflowError" "timeout value is too large" r.2)
    else ((0, some t), r.2)

/-- What sys.thread_info is made of: the first failure ends it -/
def InfoSays (W : World P K O S) (s : S) (r : Option (O × List (Option O)) × S) : Prop :=
  let i := W.initType "sys.thread_info" s
  let o := W.newInfo "sys.thread_info" i.2
  let a := W.str "pthread" o.2
  let b := W.str "pymutex" a.2
  let c := W.confstr 255 b.2
  let d := W.decode (c.1.2.take (c.1.1 - 1).toNat) c.2
  if i.1 < 0 then r = (none, i.2)
  else match o.1, a.1, b.1 with
    | none, _, _ => r = (none, o.2)
    | some x, none, _ => r = (none, W.decref x a.2)
    | some x, some _, none => r = (none, W.decref x b.2)
    | some x, some name, some lock =>
      if c.1.1 ≤ 1 ∨ 255 ≤ c.1.1 then r = (some (x, [some name, some lock, none]), c.2)
      else match d.1 with
        | none => r = (some (x, [some name, some lock, none]), W.clearExc d.2)
        | some v => r = (some (x, [some name, some lock, some v]), d.2)

structure Fns (P K O S : Type) where
  init : World P K O S → Rt → S → Rt × S
  alloc : World P K O S → Rt → S → Option (P × Nat) × Rt × S
  free : World P K O S → Option P → S → S
  timedLock : World P K O S → P → Int → Int → S → LockStatus × S
  release : World P K O S → P → S → S
  reinit : World P K O S → P → S → Int × S
  lock : World P K O S → P → Int → S → LockStatus × S
  getStack : Rt → Nat
  setStack : World P K O S → Nat → Rt → S → Int × Rt × S
  parse : World P K O S → Arg O → Int → S → (Int × Option Int) × S
  retry : World P K O S → Nat → P → Int → S → Option (LockStatus × S)
  tssAlloc : World P K O S → S → Option (P × Key K) × S
  tssFree : World P K O S → Option (P × Key K) → S → S
  tssCreated : Key K → Int
  info : World P K O S → S → Option (O × List (Option O)) × S
  fini : World P K O S → S → S
def fns : Fns P K O S := ⟨initThread, allocateLock, freeLock, acquireTimed, releaseLock, atForkReinit, acquireLock, getStacksize, setStacksize, parseTimeout, retries, tssAlloc, tssFree, tssIsCreated, getInfo, finiType⟩

structure Law (F : Fns P K O S) : Prop where
  init : ∀ W rt s, F.init W rt s = if rt.initialized = 0 then started W rt s else (rt, s)
  alloc : ∀ W rt s, let b := if rt.initialized = 0 then started W rt s else (rt, s)
    F.alloc W rt s = ((W.malloc 1 b.2).1.map fun p => (p, 0), b.1, (W.malloc 1 b.2).2)
  free : ∀ W lock s, F.free W lock s = W.free lock s
  timedLock : ∀ W lock us intr s, F.timedLock W lock us intr s = W.lockTimed lock (if us < 0 then -1 else min MAX (us * 1000)) (if intr = 0 then 0 else 4) s
  release : ∀ W lock s, F.release W lock s = W.unlock lock s
  reinit : ∀ W lock s, F.reinit W lock s = (0, W.zero lock s)
  lock : ∀ W lock flag s, F.lock W lock flag s = W.lockTimed lock (if flag = 0 then 0 else -1) 0 s
  getStack : ∀ rt, F.getStack rt = rt.stacksize
  setStack : ∀ W n rt s, F.setStack W n rt s =
    if n = 0 then (0, { rt with stacksize := 0 }, s) else if (n : Int) < max 32768 W.stackMin then (-1, rt, s) else sized W n rt s
  parseNone : ∀ W a b s, a = .null ∨ a = .none → F.parse W a b s = ((0, some (if b = 0 then 0 else -1000000000)), s)
  parse : ∀ W o b s, F.parse W (.obj o) b s =
    if b = 0 then ((-1, none), W.raise "ValueError" "can't specify a timeout for a non-blocking call" s) else timed W (W.fromSeconds o 3 s)
  retry : ∀ W lock t s x, Real W → ((∃ n, F.retry W n lock t s = some x) ↔ Waited W lock t s x)
  more : ∀ W n k lock t s x, F.retry W n lock t s = some x → F.retry W (n + k) lock t s = some x
  tssAlloc : ∀ W s, F.tssAlloc W s = ((W.malloc 8 s).1.map fun p => (p, ⟨0, none⟩), (W.malloc 8 s).2)
  tssFree : ∀ W p k s, F.tssFree W (some (p, k)) s = W.free (some p) (if k.created = 0 then s else (W.keyDelete k.key s).2)
  tssNull : ∀ W s, F.tssFree W none s = s
  tssCreated : ∀ k, F.tssCreated k = k.created
  info : ∀ W s, InfoSays W s (F.info W s)
  fini : ∀ W s, F.fini W s = W.finiType "sys.thread_info" s

end PyLean.CoreLibs.Thr
