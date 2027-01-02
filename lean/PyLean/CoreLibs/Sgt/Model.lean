import PyLean.Binary64.FloatObj

/-!
The timers, the sets of signals and the functions that send a signal or wait for one, of Modules/signalmodule.c of CPython 3.15.2, as it is compiled for 64-bit Linux with glibc on x86-64: HAVE_STRSIGNAL, HAVE_SIGACTION, HAVE_SIGINTERRUPT, HAVE_SETITIMER, HAVE_SIGWAIT and the others are set, and Py_NSIG is 65.

Each call out of these functions is a `Call` with its arguments, and the world says what it answers; it can change the rest of the state, of which nothing is known here. Objects are numbers, 0 is NULL and 1 is None. A sigset_t is the number whose bit n - 1 is set for a signal n in it.
-/

namespace PyLean.CoreLibs.Sgt
open PyLean.Binary64 (F64)

abbrev Obj := Nat
def NONE : Obj := 1

inductive Call where
  | moduleState (module : Obj)
  /-- PySet_New(0), PyLong_FromLong(), PySet_Add(), PyFloat_FromDouble(), _PyTuple_FromPairSteal(), PyUnicode_FromString(), Py_DECREF() -/
  | newSet | long (n : Int) | setAdd (v o : Obj) | float (x : F64) | pair (a b : Obj) | str (t : List Char) | decref (o : Obj)
  /-- PyErr_SetFromErrno(PyExc_OSError, or state->itimer_error), with errno as the last call of the system left it or as it was set here -/
  | fromErrno (timer : Bool) (e : Option Int)
  /-- PyErr_SetString(), PyErr_SetNone(PyExc_KeyboardInterrupt) -/
  | raise (cls text : String) | interrupt
  /-- Py_BEGIN_ALLOW_THREADS, Py_END_ALLOW_THREADS, PyErr_CheckSignals() -/
  | detach | attach | checkSignals
  /-- alarm(), pause(), raise(), strsignal() with errno 0 before -/
  | alarm (n : Int) | pause | raiseSig (n : Int) | strsignal (n : Int)
  /-- sigaction(n, NULL, &act), which stores act.sa_flags and the rest of act; sigaction(n, &act, NULL) -/
  | getAction (n : Int) | setAction (n : Int) (flags : Nat) (rest : Int)
  /-- _PyTime_FromSecondsObject(&t, o, round), _PyTime_AsTimeval(t, &tv, round) -/
  | fromSeconds (o : Obj) (round : Int) | asTimeval (t round : Int)
  /-- setitimer(which, &new, &old) with the seconds and microseconds of value and interval, getitimer(which, &old); both store the old ones -/
  | setitimer (which sec usec isec iusec : Int) | getitimer (which : Int)
  /-- pthread_sigmask(how, &mask, &previous), sigpending(&mask), sigwait(&mask, &signum), sigemptyset(&mask), sigfillset(&mask) -/
  | sigmask (how : Int) (mask : Nat) | sigpending | sigwait (mask : Nat) | emptyset | fillset
  /-- PySys_Audit("signal.pthread_kill", "ki", thread, n), pthread_kill(thread, n) -/
  | audit (thread n : Int) | kill (thread n : Int)
  deriving DecidableEq

/-- What a call answers: its result, and what it stores -/
structure Ans where
  r : Int := 0
  a : Int := 0
  b : Int := 0
  c : Int := 0
  d : Int := 0
  text : Option (List Char) := none
  errno : Int := 0

structure World (S : Type) where
  ask : Call → S → Ans × S
variable {S : Type} (W : World S)
def World.act (c : Call) (s : S) : S := (W.ask c s).2
/-- A call that gives an object -/
def World.obj (c : Call) (s : S) : Obj × S := let (a, s) := W.ask c s; (a.r.toNat, s)

/-- signalmodule.c:144-149 -/
def getState (module : Obj) (s : S) : Obj × S := W.obj (.moduleState module) s
/-- signalmodule.c:170-183: tv, or `none` for -1; obj is 0 for NULL -/
def timeval (obj : Obj) (s : S) : Option (Int × Int) × S :=
  if obj = 0 then (some (0, 0), s)
  else
    let (t, s) := W.ask (.fromSeconds obj 1) s
    if t.r < 0 then (none, s)
    else
      let (v, s) := W.ask (.asTimeval t.a 1) s
      if v.r < 0 then (none, s) else (some (v.a, v.b), s)
/-- signalmodule.c:188-192 -/
def double (sec usec : Int) : F64 := F64.add (F64.ofInt sec) (F64.div (F64.ofInt usec) (F64.ofInt 1000000))
/-- signalmodule.c:195-207: a and b are it_value, c and d it_interval -/
def retval (iv : Ans) (s : S) : Obj × S :=
  let (value, s) := W.obj (.float (double iv.a iv.b)) s
  if value = 0 then (0, s)
  else
    let (interval, s) := W.obj (.float (double iv.c iv.d)) s
    if interval = 0 then (0, W.act (.decref value) s) else W.obj (.pair value interval) s
/-- signalmodule.c:222-228 -/
def defaultInt (s : S) : Obj × S := (0, W.act .interrupt s)
/-- signalmodule.c:384-389: the long that alarm() gives -/
def alarm (seconds : Int) (s : S) : Int × S := let (a, s) := W.ask (.alarm seconds) s; (a.r, s)
/-- signalmodule.c:402-415 -/
def pause (s : S) : Obj × S :=
  let s := W.act .attach (W.act .pause (W.act .detach s))
  let (c, s) := W.ask .checkSignals s
  if c.r ≠ 0 then (0, s) else (NONE, s)
/-- signalmodule.c:429-450 -/
def raiseSignal (signalnum : Int) (s : S) : Obj × S :=
  let s := W.act .detach s
  let (err, s) := W.ask (.raiseSig signalnum) s
  let s := W.act .attach s
  if err.r ≠ 0 then (0, W.act (.fromErrno false none) s)
  else
    let (c, s) := W.ask .checkSignals s
    if c.r ≠ 0 then (0, s) else (NONE, s)
/-- strstr(l, p) != NULL -/
def strstr (p : List Char) : List Char → Bool
  | [] => p.isPrefixOf []
  | c :: l => p.isPrefixOf (c :: l) || strstr p l
/-- signalmodule.c:592-654 -/
def strsignal (signalnum : Int) (s : S) : Obj × S :=
  if signalnum < 1 ∨ signalnum ≥ 65 then (0, W.act (.raise "ValueError" "signal number out of range") s)
  else
    let (res, s) := W.ask (.strsignal signalnum) s
    match res.text with
    | none => (NONE, s)
    | some t => if res.errno ≠ 0 ∨ strstr "Unknown signal".toList t = true then (NONE, s) else W.obj (.str t) s
/-- act.sa_flags with SA_RESTART = 0x10000000 taken out, or put in -/
def restart (flags : Nat) (flag : Int) : Nat := if flag ≠ 0 then flags &&& (2 ^ 32 - 1 - 2 ^ 28) else flags ||| 2 ^ 28
/-- signalmodule.c:672-697 -/
def siginterrupt (signalnum flag : Int) (s : S) : Obj × S :=
  if signalnum < 1 ∨ signalnum ≥ 65 then (0, W.act (.raise "ValueError" "signal number out of range") s)
  else
    let (act, s) := W.ask (.getAction signalnum) s
    let (r, s) := W.ask (.setAction signalnum (restart (act.a.toNat % 2 ^ 32) flag) act.b) s
    if r.r < 0 then (0, W.act (.fromErrno false none) s) else (NONE, s)
/-- signalmodule.c:858-880 -/
def setitimer (module : Obj) (which : Int) (seconds interval : Obj) (s : S) : Obj × S :=
  let s := W.act (.moduleState module) s
  match timeval W seconds s with
  | (none, s) => (0, s)
  | (some v, s) =>
    match timeval W interval s with
    | (none, s) => (0, s)
    | (some i, s) =>
      let (old, s) := W.ask (.setitimer which v.1 v.2 i.1 i.2) s
      if old.r ≠ 0 then (0, W.act (.fromErrno true none) s) else retval W old s
/-- signalmodule.c:895-907 -/
def getitimer (module : Obj) (which : Int) (s : S) : Obj × S :=
  let s := W.act (.moduleState module) s
  let (old, s) := W.ask (.getitimer which) s
  if old.r ≠ 0 then (0, W.act (.fromErrno true none) s) else retval W old s
/-- signalmodule.c:922-943: the loop, over the numbers that are left -/
def members (mask : Nat) (result : Obj) : List Nat → S → Obj × S
  | [], s => (result, s)
  | sig :: l, s =>
    if ¬ mask.testBit (sig - 1) then members mask result l s
    else
      let (signum, s) := W.obj (.long sig) s
      if signum = 0 then (0, W.act (.decref result) s)
      else
        let (r, s) := W.ask (.setAdd result signum) s
        if r.r = -1 then (0, W.act (.decref result) (W.act (.decref signum) s)) else members mask result l (W.act (.decref signum) s)
/-- signalmodule.c:914-945 -/
def setOf (mask : Nat) (s : S) : Obj × S :=
  let (result, s) := W.obj .newSet s
  if result = 0 then (0, s) else members W mask result ((List.range 64).map (· + 1)) s
/-- signalmodule.c:961-979 -/
def sigmask (how : Int) (mask : Nat) (s : S) : Obj × S :=
  let (err, s) := W.ask (.sigmask how mask) s
  if err.r ≠ 0 then (0, W.act (.fromErrno false (some err.r)) s)
  else
    let (c, s) := W.ask .checkSignals s
    if c.r ≠ 0 then (0, s) else setOf W err.a.toNat s
/-- signalmodule.c:996-1005 -/
def sigpending (s : S) : Obj × S :=
  let (err, s) := W.ask .sigpending s
  if err.r ≠ 0 then (0, W.act (.fromErrno false none) s) else setOf W err.a.toNat s
/-- signalmodule.c:1026-1040 -/
def sigwait (mask : Nat) (s : S) : Obj × S :=
  let s := W.act .detach s
  let (err, s) := W.ask (.sigwait mask) s
  let s := W.act .attach s
  if err.r ≠ 0 then (0, W.act (.fromErrno false (some err.r)) s) else W.obj (.long err.a) s
/-- signalmodule.c:1057-1081 -/
def validSignals (s : S) : Obj × S :=
  let (e, s) := W.ask .emptyset s
  if e.r ≠ 0 then (0, W.act (.fromErrno false none) s)
  else
    let (f, s) := W.ask .fillset s
    if f.r ≠ 0 then (0, W.act (.fromErrno false none) s) else setOf W f.a.toNat s
/-- signalmodule.c:1275-1297 -/
def pthreadKill (thread signalnum : Int) (s : S) : Obj × S :=
  let (a, s) := W.ask (.audit thread signalnum) s
  if a.r < 0 then (0, s)
  else
    let (err, s) := W.ask (.kill thread signalnum) s
    if err.r ≠ 0 then (0, W.act (.fromErrno false (some err.r)) s)
    else
      let (c, s) := W.ask .checkSignals s
      if c.r ≠ 0 then (0, s) else (NONE, s)

end PyLean.CoreLibs.Sgt
