import PyLean.CoreLibs.Ptm.Model

/-!
The clocks and sleep() of Modules/timemodule.c of CPython 3.15.2, as it is compiled for 64-bit Linux with glibc on x86-64: HAVE_CLOCK_GETTIME, HAVE_CLOCK_NANOSLEEP, HAVE_GETRUSAGE, HAVE_TIMES and HAVE_CLOCK are set, CLOCK_PROF is not, and NDEBUG is set.

Each call out of these functions is a `Call` with its arguments, and the world says what it answers; it can change the rest of the state, of which nothing is known here. Objects are numbers, 0 is NULL and 1 is None. A double is an `F64`.
-/

namespace PyLean.CoreLibs.Tmc
open PyLean.Binary64 (F64)

abbrev Obj := Nat
def NONE : Obj := 1

/-- _Py_clock_info_t -/
structure Info where
  implementation : String
  monotonic : Int
  adjustable : Int
  resolution : F64
  deriving DecidableEq

inductive Call where
  /-- PyTime_Time(&t), PyTime_Monotonic(&t), PyTime_PerfCounter(&t) -/
  | time | monotonic | perfCounter
  /-- _PyTime_TimeWithInfo(&t, &info), _PyTime_MonotonicWithInfo(), _PyTime_PerfCounterWithInfo() -/
  | timeInfo | monotonicInfo | perfCounterInfo
  /-- PyFloat_FromDouble(), PyLong_FromInt64(), PyLong_FromLong(), PyUnicode_FromString(), PyBool_FromLong() -/
  | float (x : F64) | int64 (n : Int) | long (n : Int) | str (t : String) | bool (n : Int)
  /-- clock_gettime(clk, &ts), clock_getres(clk, &ts), clock_settime(clk, &ts) -/
  | gettime (clk : Int) | getres (clk : Int) | settime (clk sec nsec : Int)
  /-- _PyTime_FromTimespec(&t, &ts), _PyTime_FromTimeval(&t, &tv), _PyTime_AsTimespec(t, &ts) -/
  | fromTimespec (sec nsec : Int) | fromTimeval (sec usec : Int) | asTimespec (t : Int)
  /-- PyErr_SetFromErrno(PyExc_OSError), with errno as the last call of the system left it or as it was set here -/
  | fromErrno (e : Option Int)
  | raise (cls text : String)
  | occurred
  /-- PyLong_AsInt(o) -/
  | asInt (o : Obj)
  /-- _PyType_Name(Py_TYPE(o)) -/
  | typeName (o : Obj)
  /-- clock(); times(&process); getrusage(RUSAGE_SELF, &ru) -/
  | clock | times | getrusage
  /-- _PyTimeFraction_Resolution(base) and _PyTimeFraction_Mul(ticks, base), of state->clock_base, or of state->times_base -/
  | resolution (ofTimes : Bool) | fraction (ofTimes : Bool) (ticks : Int)
  /-- _PyModule_GetState(module) -/
  | moduleState (module : Obj)
  /-- PyArg_ParseTuple(args, format, ...) -/
  | parse (format : String)
  /-- pthread_getcpuclockid(thread, &clk) -/
  | getCpuClock (thread : Int)
  /-- _PyTime_FromSecondsObject(&t, o, round), PyLong_AsInt64(o, &t) -/
  | fromSeconds (o : Obj) (round : Int) | asInt64 (o : Obj)
  /-- PySys_Audit(event, format, o) -/
  | audit (event format : String) (o : Obj)
  /-- Py_BEGIN_ALLOW_THREADS, Py_END_ALLOW_THREADS, clock_nanosleep(clk, flags, &ts, NULL), PyErr_CheckSignals() -/
  | detach | attach | nanosleep (clk flags sec nsec : Int) | checkSignals
  /-- PyDict_New(), PyDict_SetItemString(), _PyNamespace_New(), Py_DECREF() -/
  | newDict | dictSet (d : Obj) (key : String) (o : Obj) | namespace' (d : Obj) | decref (o : Obj)
  deriving DecidableEq

/-- What a call answers: its result, and what it stores -/
structure Ans where
  r : Int
  a : Int := 0
  b : Int := 0
  c : Int := 0
  d : Int := 0
  x : F64 := F64.zero false
  t : String := ""

structure World (S : Type) where
  ask : Call → S → Ans × S
variable {S : Type} (W : World S)
def World.act (c : Call) (s : S) : S := (W.ask c s).2
/-- A call that gives an object -/
def World.obj (c : Call) (s : S) : Obj × S := let (a, s) := W.ask c s; (a.r.toNat, s)
def World.fail (cls text : String) (s : S) : Obj × S := (0, W.act (.raise cls text) s)
/-- + of two PyTime_t; the build has -fno-strict-overflow -/
def wrap (x : Int) : Int := (x + 2 ^ 63) % 2 ^ 64 - 2 ^ 63
/-- ts.tv_sec + ts.tv_nsec * 1e-9 -/
def seconds (sec nsec : Int) : F64 := F64.add (F64.ofInt sec) (F64.mul (F64.ofInt nsec) Ptm.em9)

/-- timemodule.c:91-96 -/
def getState (module : Obj) (s : S) : Obj × S := W.obj (.moduleState module) s
/-- timemodule.c:100-104 -/
def floatOf (t : Int) (s : S) : Obj × S := W.obj (.float (Ptm.asSecondsDouble_ t)) s
/-- timemodule.c:108-115 -/
def time (s : S) : Obj × S := let (a, s) := W.ask .time s; if a.r < 0 then (0, s) else floatOf W a.a s
/-- timemodule.c:125-132 -/
def timeNs (s : S) : Obj × S := let (a, s) := W.ask .time s; if a.r < 0 then (0, s) else W.obj (.int64 a.a) s
/-- timemodule.c:1209-1216 -/
def monotonic (s : S) : Obj × S := let (a, s) := W.ask .monotonic s; if a.r < 0 then (0, s) else floatOf W a.a s
/-- timemodule.c:1224-1231 -/
def monotonicNs (s : S) : Obj × S := let (a, s) := W.ask .monotonic s; if a.r < 0 then (0, s) else W.obj (.int64 a.a) s
/-- timemodule.c:1240-1247 -/
def perfCounter (s : S) : Obj × S := let (a, s) := W.ask .perfCounter s; if a.r < 0 then (0, s) else floatOf W a.a s
/-- timemodule.c:1256-1263 -/
def perfCounterNs (s : S) : Obj × S := let (a, s) := W.ask .perfCounter s; if a.r < 0 then (0, s) else W.obj (.int64 a.a) s

/-- What a clock with an optional info gives: the code, *tp, and *info, which is there when it is asked for -/
structure Out where
  code : Int
  tp : Option Int
  info : Option Info
  deriving DecidableEq

/-- timemodule.c:150-170 -/
def pyClock (info : Option Info) (s : S) : Out × S :=
  let (info, s) := match info with
    | some _ => let (r, s) := W.ask (.resolution false) s; (some (⟨"clock()", 1, 0, r.x⟩ : Info), s)
    | none => (none, s)
  let (ticks, s) := W.ask .clock s
  if ticks.r = -1 then (⟨-1, none, info⟩, W.act (.raise "RuntimeError" "the processor time used is not available or its value cannot be represented") s)
  else
    let (t, s) := W.ask (.fraction false ticks.r) s
    (⟨0, some t.r, info⟩, s)
/-- timemodule.c:1274-1296 -/
def processTimes (info : Option Info) (s : S) : Out × S :=
  let (process, s) := W.ask .times s
  if process.r = -1 then (⟨0, none, info⟩, s)
  else
    let (info, s) := match info with
      | some _ => let (r, s) := W.ask (.resolution true) s; (some (⟨"times()", 1, 0, r.x⟩ : Info), s)
      | none => (none, s)
    let (u, s) := W.ask (.fraction true process.a) s
    let (k, s) := W.ask (.fraction true process.b) s
    (⟨1, some (wrap (u.r + k.r)), info⟩, s)
/-- timemodule.c:1386-1425: after clock_gettime() failed -/
def processRest (info : Option Info) (s : S) : Out × S :=
  let (ru, s) := W.ask .getrusage s
  if ru.r = 0 then
    let info := info.map fun _ => (⟨"getrusage(RUSAGE_SELF)", 1, 0, F64.ofRat (1 / 1000000)⟩ : Info)
    let (utime, s) := W.ask (.fromTimeval ru.a ru.b) s
    if utime.r < 0 then (⟨-1, none, info⟩, s)
    else
      let (stime, s) := W.ask (.fromTimeval ru.c ru.d) s
      if stime.r < 0 then (⟨-1, none, info⟩, s)
      else (⟨0, some (wrap (utime.a + stime.a)), info⟩, s)
  else
    let (res, s) := processTimes W info s
    if res.code < 0 then (⟨-1, res.tp, res.info⟩, s)
    else if res.code = 1 then (⟨0, res.tp, res.info⟩, s)
    else pyClock W res.info s
/-- timemodule.c:1360-1383 and 1572-1588: what is made of a time of clock_gettime(clk): the code, *tp and *info -/
def gotTime (clk : Int) (function : String) (ts : Ans) (info : Option Info) (s : S) : Out × S :=
  let (info, failed, s) : Option Info × Bool × S := match info with
    | some i =>
      let i := { i with implementation := function, monotonic := 1, adjustable := 0 }
      let (res, s) := W.ask (.getres clk) s
      if res.r ≠ 0 then (some i, true, W.act (.fromErrno none) s)
      else (some { i with resolution := seconds res.a res.b }, false, s)
    | none => (none, false, s)
  if failed then (⟨-1, none, info⟩, s)
  else
    let (t, s) := W.ask (.fromTimespec ts.a ts.b) s
    if t.r < 0 then (⟨-1, some t.a, info⟩, s) else (⟨0, some t.a, info⟩, s)
def CLOCK_MONOTONIC : Int := 1
def CLOCK_PROCESS_CPUTIME_ID : Int := 2
def CLOCK_THREAD_CPUTIME_ID : Int := 3
/-- timemodule.c:1301-1425 -/
def processClock (info : Option Info) (s : S) : Out × S :=
  let (ts, s) := W.ask (.gettime CLOCK_PROCESS_CPUTIME_ID) s
  if ts.r = 0 then gotTime W CLOCK_PROCESS_CPUTIME_ID "clock_gettime(CLOCK_PROCESS_CPUTIME_ID)" ts info s
  else processRest W info s
/-- timemodule.c:1563-1589 -/
def threadClock (info : Option Info) (s : S) : Out × S :=
  let (ts, s) := W.ask (.gettime CLOCK_THREAD_CPUTIME_ID) s
  if ts.r ≠ 0 then (⟨-1, none, info⟩, W.act (.fromErrno none) s)
  else gotTime W CLOCK_THREAD_CPUTIME_ID "clock_gettime(CLOCK_THREAD_CPUTIME_ID)" ts info s
/-- timemodule.c:1428-1436 -/
def processTime (module : Obj) (s : S) : Obj × S :=
  let s := W.act (.moduleState module) s
  let (o, s) := processClock W none s
  if o.code < 0 then (0, s) else floatOf W (o.tp.getD 0) s
/-- timemodule.c:1444-1452 -/
def processTimeNs (module : Obj) (s : S) : Obj × S :=
  let s := W.act (.moduleState module) s
  let (o, s) := processClock W none s
  if o.code < 0 then (0, s) else W.obj (.int64 (o.tp.getD 0)) s
/-- timemodule.c:1603-1610 -/
def threadTime (s : S) : Obj × S :=
  let (o, s) := threadClock W none s
  if o.code < 0 then (0, s) else floatOf W (o.tp.getD 0) s
/-- timemodule.c:1618-1625 -/
def threadTimeNs (s : S) : Obj × S :=
  let (o, s) := threadClock W none s
  if o.code < 0 then (0, s) else W.obj (.int64 (o.tp.getD 0)) s

/-- timemodule.c:186-206: 0 with an exception, or 1 and *p -/
def clockId (o : Obj) (s : S) : (Int × Option Int) × S :=
  let (clk, s) := W.ask (.asInt o) s
  let (bad, s) := if clk.r = -1 then (let (e, s) := W.ask .occurred s; (decide (e.r ≠ 0), s)) else (false, s)
  if bad then
    let (n, s) := W.ask (.typeName o) s
    ((0, none), W.act (.raise "TypeError" ("clk_id should be integer, not " ++ n.t)) s)
  else ((1, some clk.r), s)
/-- timemodule.c:228-238 -/
def clockGettime (clk : Int) (s : S) : Obj × S :=
  let (tp, s) := W.ask (.gettime clk) s
  if tp.r ≠ 0 then (0, W.act (.fromErrno none) s) else W.obj (.float (seconds tp.a tp.b)) s
/-- timemodule.c:250-265 -/
def clockGettimeNs (clk : Int) (s : S) : Obj × S :=
  let (ts, s) := W.ask (.gettime clk) s
  if ts.r ≠ 0 then (0, W.act (.fromErrno none) s)
  else
    let (t, s) := W.ask (.fromTimespec ts.a ts.b) s
    if t.r < 0 then (0, s) else W.obj (.int64 t.a) s
def ROUND_FLOOR : Int := 0
def ROUND_TIMEOUT : Int := 3
/-- timemodule.c:285-292 and 318-325 -/
def setClock (clk t : Int) (s : S) : Obj × S :=
  let (tp, s) := W.ask (.asTimespec t) s
  if tp.r = -1 then (0, s)
  else
    let (ret, s) := W.ask (.settime clk tp.a tp.b) s
    if ret.r ≠ 0 then (0, W.act (.fromErrno none) s) else (NONE, s)
/-- timemodule.c:270-293; the parser gives the int and the object -/
def clockSettime (s : S) : Obj × S :=
  let (p, s) := W.ask (.parse "iO:clock_settime") s
  if p.r = 0 then (0, s)
  else
    let (t, s) := W.ask (.fromSeconds p.b.toNat ROUND_FLOOR) s
    if t.r < 0 then (0, s) else setClock W p.a t.a s
/-- timemodule.c:301-326 -/
def clockSettimeNs (s : S) : Obj × S :=
  let (p, s) := W.ask (.parse "iO:clock_settime") s
  if p.r = 0 then (0, s)
  else
    let (t, s) := W.ask (.asInt64 p.b.toNat) s
    if t.r < 0 then (0, s) else setClock W p.a t.a s
/-- timemodule.c:336-352 -/
def clockGetres (s : S) : Obj × S :=
  let (p, s) := W.ask (.parse "i:clock_getres") s
  if p.r = 0 then (0, s)
  else
    let (tp, s) := W.ask (.getres p.a) s
    if tp.r ≠ 0 then (0, W.act (.fromErrno none) s) else W.obj (.float (seconds tp.a tp.b)) s
/-- timemodule.c:367-385 -/
def cpuClockId (s : S) : Obj × S :=
  let (p, s) := W.ask (.parse "k:pthread_getcpuclockid") s
  if p.r = 0 then (0, s)
  else
    let (e, s) := W.ask (.getCpuClock p.a) s
    if e.r ≠ 0 then (0, W.act (.fromErrno (some e.r)) s) else W.obj (.long e.a) s

def EINTR : Int := 4
def TIMER_ABSTIME : Int := 1
/-- The loop of timemodule.c:2252-2305 with the deadline in timeout_abs; `none` without fuel -/
def sleepLoop (sec nsec : Int) : Nat → S → Option (Int × S)
  | 0, _ => none
  | n + 1, s =>
    let s := W.act .detach s
    let (ret, s) := W.ask (.nanosleep CLOCK_MONOTONIC TIMER_ABSTIME sec nsec) s
    let s := W.act .attach s
    if ret.r = 0 then some (0, s)
    else if ret.r ≠ EINTR then some (-1, W.act (.fromErrno (some ret.r)) s)
    else
      let (e, s) := W.ask .checkSignals s
      if e.r ≠ 0 then some (-1, s) else sleepLoop sec nsec n s
/-- timemodule.c:2228-2407 -/
def pysleep (fuel : Nat) (timeout : Int) (s : S) : Option (Int × S) :=
  let (m, s) := W.ask .monotonic s
  if m.r < 0 then some (-1, s)
  else
    let deadline := wrap (m.a + timeout)
    let (abs, s) := W.ask (.asTimespec deadline) s
    if abs.r < 0 then some (-1, s) else sleepLoop W abs.a abs.b fuel s
/-- timemodule.c:394-412 -/
def sleep (fuel : Nat) (o : Obj) (s : S) : Option (Obj × S) :=
  let (a, s) := W.ask (.audit "time.sleep" "O" o) s
  if a.r < 0 then some (0, s)
  else
    let (t, s) := W.ask (.fromSeconds o ROUND_TIMEOUT) s
    if t.r ≠ 0 then some (0, s)
    else if t.a < 0 then some (W.fail "ValueError" "sleep length must be non-negative" s)
    else match pysleep W fuel t.a s with
      | none => none
      | some (r, s) => if r ≠ 0 then some (0, s) else some (NONE, s)

/-- timemodule.c:1650-1705: the info, or none for an exception -/
def clockInfo (module : Obj) (name : String) (s : S) : Option Info × S :=
  let info : Info := ⟨"", 0, 0, F64.one⟩
  let given (c : Call) (s : S) : Option Info × S :=
    let (a, s) := W.ask c s
    if a.r < 0 then (none, s) else (some ⟨a.t, a.b, a.c, a.x⟩, s)
  let ours (o : Out × S) : Option Info × S := if o.1.code < 0 then (none, o.2) else (o.1.info, o.2)
  if name = "time" then given .timeInfo s
  else if name = "monotonic" then given .monotonicInfo s
  else if name = "perf_counter" then given .perfCounterInfo s
  else if name = "process_time" then ours (processClock W (some info) (W.act (.moduleState module) s))
  else if name = "thread_time" then ours (threadClock W (some info) s)
  else (none, W.act (.raise "ValueError" "unknown clock") s)
/-- timemodule.c:1712-1760: each value is made, put into the dict and given back; the first failure gives the dict back, and the value when there is one. -/
def fillDict (dict : Obj) : List (String × Call) → S → Bool × S
  | [], s => (true, s)
  | (key, value) :: l, s =>
    let (obj, s) := W.obj value s
    if obj = 0 then (false, W.act (.decref dict) s)
    else
      let (r, s) := W.ask (.dictSet dict key obj) s
      if r.r = -1 then (false, W.act (.decref obj) (W.act (.decref dict) s))
      else fillDict dict l (W.act (.decref obj) s)
/-- timemodule.c:1641-1761; the parser gives the name -/
def getClockInfo (module : Obj) (s : S) : Obj × S :=
  let (p, s) := W.ask (.parse "s:get_clock_info") s
  if p.r = 0 then (0, s)
  else match clockInfo W module p.t s with
    | (none, s) => (0, s)
    | (some info, s) =>
      let (dict, s) := W.obj .newDict s
      if dict = 0 then (0, s)
      else match fillDict W dict [("implementation", .str info.implementation), ("monotonic", .bool info.monotonic), ("adjustable", .bool info.adjustable), ("resolution", .float info.resolution)] s with
        | (false, s) => (0, s)
        | (true, s) =>
          let (ns, s) := W.obj (.namespace' dict) s
          (ns, W.act (.decref dict) s)

end PyLean.CoreLibs.Tmc
