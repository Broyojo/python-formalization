import PyLean.CoreLibs.Tmc.Model

/-! What the clocks of the module time and sleep() do. -/

namespace PyLean.CoreLibs.Tmc
open PyLean.Binary64 (F64)
variable {S : Type}

/-- Calls one after the other whose answers are not looked at -/
def does (W : World S) (l : List Call) (s : S) : S := l.foldl (fun s c => (W.ask c s).2) s
def gives (W : World S) (c : Call) (s : S) : Obj × S := ((W.ask c s).1.r.toNat, (W.ask c s).2)
/-- t / 10 ** 9 -/
def secs (t : Int) : F64 := if t % 1000000000 = 0 then F64.ofInt (t / 1000000000) else F64.div (F64.ofInt t) (F64.ofInt 1000000000)
/-- A time as a float of seconds, or as an int of nanoseconds -/
def shown (W : World S) (ns : Bool) (t : Int) : S → Obj × S := gives W (if ns then .int64 t else .float (secs t))
def Clock (W : World S) (c : Call) (ns : Bool) (s : S) : Obj × S :=
  let a := W.ask c s
  if 0 ≤ a.1.r then shown W ns a.1.a a.2 else (0, a.2)
/-- The same for a clock of this file, called without an info -/
def Shown (W : World S) (ns : Bool) (o : Out × S) : Obj × S :=
  if 0 ≤ o.1.code then shown W ns (o.1.tp.getD 0) o.2 else (0, o.2)

/-- clock_gettime() gave ts; the resolution is asked for only for an info, before the time is converted. -/
def Got (W : World S) (clk : Int) (name : String) (ts : Ans) (info : Option Info) (s : S) : Out × S :=
  let t := W.ask (.fromTimespec ts.a ts.b)
  match info with
  | none => (⟨if 0 ≤ (t s).1.r then 0 else -1, some (t s).1.a, none⟩, (t s).2)
  | some i =>
    let r := W.ask (.getres clk) s
    if r.1.r = 0 then
      let j : Info := ⟨name, 1, 0, F64.add (F64.ofInt r.1.a) (F64.mul (F64.ofInt r.1.b) Ptm.em9)⟩
      (⟨if 0 ≤ (t r.2).1.r then 0 else -1, some (t r.2).1.a, some j⟩, (t r.2).2)
    else (⟨-1, none, some ⟨name, 1, 0, i.resolution⟩⟩, does W [.fromErrno none] r.2)
def Ticks (W : World S) (info : Option Info) (s : S) : Out × S :=
  let r := W.ask (.resolution false) s
  let i := info.map fun _ => (⟨"clock()", 1, 0, r.1.x⟩ : Info)
  let c := W.ask .clock (if info = none then s else r.2)
  let f := W.ask (.fraction false c.1.r) c.2
  if c.1.r = -1 then (⟨-1, none, i⟩, does W [.raise "RuntimeError" "the processor time used is not available or its value cannot be represented"] c.2)
  else (⟨0, some f.1.r, i⟩, f.2)
def Times (W : World S) (info : Option Info) (s : S) : Out × S :=
  let p := W.ask .times s
  let r := W.ask (.resolution true) p.2
  let u := W.ask (.fraction true p.1.a) (if info = none then p.2 else r.2)
  let k := W.ask (.fraction true p.1.b) u.2
  if p.1.r = -1 then (⟨0, none, info⟩, p.2)
  else (⟨1, some (wrap (u.1.r + k.1.r)), info.map fun _ => ⟨"times()", 1, 0, r.1.x⟩⟩, k.2)
/-- getrusage() gave the times of the user and of the system -/
def Usage (W : World S) (ru : Ans) (info : Option Info) (s : S) : Out × S :=
  let i := info.map fun _ => (⟨"getrusage(RUSAGE_SELF)", 1, 0, F64.ofRat (1 / 1000000)⟩ : Info)
  let u := W.ask (.fromTimeval ru.a ru.b) s
  let k := W.ask (.fromTimeval ru.c ru.d) u.2
  if u.1.r < 0 then (⟨-1, none, i⟩, u.2)
  else if k.1.r < 0 then (⟨-1, none, i⟩, k.2)
  else (⟨0, some (wrap (u.1.a + k.1.a)), i⟩, k.2)
/-- The process time is that of the first of four clocks that works. -/
def Process (W : World S) (info : Option Info) (s : S) : Out × S :=
  let g := W.ask (.gettime 2) s
  let u := W.ask .getrusage g.2
  let t := Times W info u.2
  if g.1.r = 0 then Got W 2 "clock_gettime(CLOCK_PROCESS_CPUTIME_ID)" g.1 info g.2
  else if u.1.r = 0 then Usage W u.1 info u.2
  else if t.1.code = 1 then ({ t.1 with code := 0 }, t.2)
  else Ticks W info t.2
def Thread (W : World S) (info : Option Info) (s : S) : Out × S :=
  let g := W.ask (.gettime 3) s
  if g.1.r = 0 then Got W 3 "clock_gettime(CLOCK_THREAD_CPUTIME_ID)" g.1 info g.2
  else (⟨-1, none, info⟩, does W [.fromErrno none] g.2)

def SetSays (W : World S) (format : String) (convert : Obj → Call) (s : S) : Obj × S :=
  let p := W.ask (.parse format) s
  let t := W.ask (convert p.1.b.toNat) p.2
  let a := W.ask (.asTimespec t.1.a) t.2
  let r := W.ask (.settime p.1.a a.1.a a.1.b) a.2
  if p.1.r = 0 then (0, p.2)
  else if t.1.r < 0 then (0, t.2)
  else if a.1.r = -1 then (0, a.2)
  else if r.1.r = 0 then (1, r.2) else (0, does W [.fromErrno none] r.2)

/-- The waits for one and the same point of the monotonic clock, each without the GIL. They end with 0 when it is reached, and with -1 for an error or for an exception of a signal handler. -/
inductive Slept (W : World S) (sec nsec : Int) : S → Int × S → Prop
  | over {s r t} : W.ask (.nanosleep 1 1 sec nsec) (does W [.detach] s) = (r, t) → r.r = 0 → Slept W sec nsec s (0, does W [.attach] t)
  | error {s r t} : W.ask (.nanosleep 1 1 sec nsec) (does W [.detach] s) = (r, t) → r.r ≠ 0 → r.r ≠ 4 → Slept W sec nsec s (-1, does W [.attach, .fromErrno (some r.r)] t)
  | raised {s r t} : W.ask (.nanosleep 1 1 sec nsec) (does W [.detach] s) = (r, t) → r.r = 4 → (W.ask .checkSignals (does W [.attach] t)).1.r ≠ 0 → Slept W sec nsec s (-1, (W.ask .checkSignals (does W [.attach] t)).2)
  | again {s r t q} : W.ask (.nanosleep 1 1 sec nsec) (does W [.detach] s) = (r, t) → r.r = 4 → (W.ask .checkSignals (does W [.attach] t)).1.r = 0 → Slept W sec nsec (W.ask .checkSignals (does W [.attach] t)).2 q → Slept W sec nsec s q
/-- A sleep of this many nanoseconds -/
def PauseSays (W : World S) (timeout : Int) (s : S) (r : Int × S) : Prop :=
  let m := W.ask .monotonic s
  let a := W.ask (.asTimespec (wrap (m.1.a + timeout))) m.2
  if m.1.r < 0 then r = (-1, m.2)
  else if a.1.r < 0 then r = (-1, a.2)
  else Slept W a.1.a a.1.b a.2 r
def SleepSays (W : World S) (o : Obj) (s : S) (r : Obj × S) : Prop :=
  let a := W.ask (.audit "time.sleep" "O" o) s
  let t := W.ask (.fromSeconds o 3) a.2
  if a.1.r < 0 then r = (0, a.2)
  else if t.1.r ≠ 0 then r = (0, t.2)
  else if t.1.a < 0 then r = (0, does W [.raise "ValueError" "sleep length must be non-negative"] t.2)
  else ∃ q, PauseSays W t.1.a t.2 q ∧ r = (if q.1 = 0 then 1 else 0, q.2)

/-- The clock with this name, or no info and the exception -/
def InfoFor (W : World S) (module : Obj) (name : String) (s : S) : Option Info × S :=
  let other (c : Call) : Option Info × S := let a := W.ask c s; (if 0 ≤ a.1.r then some ⟨a.1.t, a.1.b, a.1.c, a.1.x⟩ else none, a.2)
  let mine (o : Out × S) : Option Info × S := (if 0 ≤ o.1.code then o.1.info else none, o.2)
  let zero : Option Info := some ⟨"", 0, 0, F64.one⟩
  match name with
  | "time" => other .timeInfo
  | "monotonic" => other .monotonicInfo
  | "perf_counter" => other .perfCounterInfo
  | "process_time" => mine (Process W zero (does W [.moduleState module] s))
  | "thread_time" => mine (Thread W zero s)
  | _ => (none, does W [.raise "ValueError" "unknown clock"] s)
/-- One item of the dict -/
def putItem (W : World S) (dict : Obj) (key : String) (value : Call) (r : Bool × S) : Bool × S :=
  let o := gives W value r.2
  let p := W.ask (.dictSet dict key o.1) o.2
  if r.1 = false then r
  else if o.1 = 0 then (false, does W [.decref dict] o.2)
  else if p.1.r = -1 then (false, does W [.decref dict, .decref o.1] p.2)
  else (true, does W [.decref o.1] p.2)
def InfoSays (W : World S) (module : Obj) (s : S) : Obj × S :=
  let p := W.ask (.parse "s:get_clock_info") s
  let i := InfoFor W module p.1.t p.2
  if p.1.r = 0 then (0, p.2)
  else match i with
    | (none, s) => (0, s)
    | (some i, s) =>
      let d := gives W .newDict s
      let f := putItem W d.1 "resolution" (.float i.resolution) <| putItem W d.1 "adjustable" (.bool i.adjustable) <|
        putItem W d.1 "monotonic" (.bool i.monotonic) <| putItem W d.1 "implementation" (.str i.implementation) (true, d.2)
      let n := gives W (.namespace' d.1) f.2
      if d.1 = 0 then (0, d.2)
      else if f.1 = true then (n.1, does W [.decref d.1] n.2) else (0, f.2)

structure Fns (S : Type) where
  state : World S → Obj → S → Obj × S
  float : World S → Int → S → Obj × S
  time : World S → S → Obj × S
  timeNs : World S → S → Obj × S
  mono : World S → S → Obj × S
  monoNs : World S → S → Obj × S
  perf : World S → S → Obj × S
  perfNs : World S → S → Obj × S
  ticks : World S → Option Info → S → Out × S
  times : World S → Option Info → S → Out × S
  process : World S → Option Info → S → Out × S
  thread : World S → Option Info → S → Out × S
  processTime : World S → Obj → S → Obj × S
  processTimeNs : World S → Obj → S → Obj × S
  threadTime : World S → S → Obj × S
  threadTimeNs : World S → S → Obj × S
  clockId : World S → Obj → S → (Int × Option Int) × S
  gettime : World S → Int → S → Obj × S
  gettimeNs : World S → Int → S → Obj × S
  settime : World S → S → Obj × S
  settimeNs : World S → S → Obj × S
  getres : World S → S → Obj × S
  cpuClock : World S → S → Obj × S
  pause : World S → Nat → Int → S → Option (Int × S)
  sleep : World S → Nat → Obj → S → Option (Obj × S)
  info : World S → Obj → S → Obj × S
def fns : Fns S := ⟨getState, floatOf, Tmc.time, Tmc.timeNs, Tmc.monotonic, Tmc.monotonicNs, Tmc.perfCounter, Tmc.perfCounterNs, pyClock, processTimes, processClock, threadClock, Tmc.processTime, Tmc.processTimeNs, Tmc.threadTime, Tmc.threadTimeNs,
  Tmc.clockId, clockGettime, clockGettimeNs, clockSettime, clockSettimeNs, clockGetres, cpuClockId, pysleep, Tmc.sleep, getClockInfo⟩

structure Law (F : Fns S) : Prop where
  state : ∀ W m s, F.state W m s = gives W (.moduleState m) s
  float : ∀ W t s, F.float W t s = gives W (.float (secs t)) s
  time : ∀ W s, F.time W s = Clock W .time false s
  timeNs : ∀ W s, F.timeNs W s = Clock W .time true s
  mono : ∀ W s, F.mono W s = Clock W .monotonic false s
  monoNs : ∀ W s, F.monoNs W s = Clock W .monotonic true s
  perf : ∀ W s, F.perf W s = Clock W .perfCounter false s
  perfNs : ∀ W s, F.perfNs W s = Clock W .perfCounter true s
  ticks : ∀ W i s, F.ticks W i s = Ticks W i s
  times : ∀ W i s, F.times W i s = Times W i s
  process : ∀ W i s, F.process W i s = Process W i s
  thread : ∀ W i s, F.thread W i s = Thread W i s
  processTime : ∀ W m s, F.processTime W m s = Shown W false (Process W none (does W [.moduleState m] s))
  processTimeNs : ∀ W m s, F.processTimeNs W m s = Shown W true (Process W none (does W [.moduleState m] s))
  threadTime : ∀ W s, F.threadTime W s = Shown W false (Thread W none s)
  threadTimeNs : ∀ W s, F.threadTimeNs W s = Shown W true (Thread W none s)
  clockId : ∀ W o s, F.clockId W o s =
    let c := W.ask (.asInt o) s
    let e := W.ask .occurred c.2
    let n := W.ask (.typeName o) e.2
    if c.1.r ≠ -1 then ((1, some c.1.r), c.2)
    else if e.1.r = 0 then ((1, some (-1)), e.2)
    else ((0, none), does W [.raise "TypeError" s!"clk_id should be integer, not {n.1.t}"] n.2)
  gettime : ∀ W c s, F.gettime W c s =
    let t := W.ask (.gettime c) s
    if t.1.r = 0 then gives W (.float (F64.add (F64.ofInt t.1.a) (F64.mul (F64.ofInt t.1.b) Ptm.em9))) t.2 else (0, does W [.fromErrno none] t.2)
  gettimeNs : ∀ W c s, F.gettimeNs W c s =
    let t := W.ask (.gettime c) s
    let n := W.ask (.fromTimespec t.1.a t.1.b) t.2
    if t.1.r ≠ 0 then (0, does W [.fromErrno none] t.2) else if 0 ≤ n.1.r then gives W (.int64 n.1.a) n.2 else (0, n.2)
  settime : ∀ W s, F.settime W s = SetSays W "iO:clock_settime" (.fromSeconds · 0) s
  settimeNs : ∀ W s, F.settimeNs W s = SetSays W "iO:clock_settime" .asInt64 s
  getres : ∀ W s, F.getres W s =
    let p := W.ask (.parse "i:clock_getres") s
    let t := W.ask (.getres p.1.a) p.2
    if p.1.r = 0 then (0, p.2)
    else if t.1.r = 0 then gives W (.float (F64.add (F64.ofInt t.1.a) (F64.mul (F64.ofInt t.1.b) Ptm.em9))) t.2 else (0, does W [.fromErrno none] t.2)
  cpuClock : ∀ W s, F.cpuClock W s =
    let p := W.ask (.parse "k:pthread_getcpuclockid") s
    let e := W.ask (.getCpuClock p.1.a) p.2
    if p.1.r = 0 then (0, p.2) else if e.1.r = 0 then gives W (.long e.1.a) e.2 else (0, does W [.fromErrno (some e.1.r)] e.2)
  pause : ∀ W t s r, (∃ n, F.pause W n t s = some r) ↔ PauseSays W t s r
  sleep : ∀ W o s r, (∃ n, F.sleep W n o s = some r) ↔ SleepSays W o s r
  info : ∀ W m s, F.info W m s = InfoSays W m s

end PyLean.CoreLibs.Tmc
