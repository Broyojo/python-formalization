import PyLean.CoreLibs.Sgh.Model

/-! What the handlers of signals, the waits for a signal with its siginfo_t and the module _signal do. -/

namespace PyLean.CoreLibs.Sgh
open PyLean.CoreLibs.Loop
variable {S : Type}

/-- Calls one after the other whose answers are not looked at -/
def does (W : World S) (l : List Call) (m : M S) : M S := l.foldl (fun m c => (W.ask c m).2) m
def gives (W : World S) (c : Call) (m : M S) : Obj × M S := ((W.ask c m).1.r.toNat, (W.ask c m).2)
/-- The handler of the signal i, 0 for NULL; the stores of a handler and of its mark `tripped` -/
def func (i : Nat) (m : M S) : Obj := (m.hs.map (·.func)).getD i 0
def put (i : Nat) (f : Obj) (m : M S) : M S := { m with hs := m.hs.modify i fun h => ⟨h.tripped, f⟩ }
def mark (i : Nat) (v : Int) (m : M S) : M S := { m with hs := m.hs.modify i fun h => ⟨v, h.func⟩ }
/-- No signal is marked, but for the number 0, which is none -/
def unmark (m : M S) : M S := { m with hs := m.hs.mapIdx fun i h => if 1 ≤ i ∧ i ≤ 64 then ⟨0, h.func⟩ else h }
/-- Two ints, not NULL, with the same value -/
def equal (W : World S) (f a : Obj) : Bool := f ≠ 0 && a ≠ 0 && (W.int f).isSome && W.int f == W.int a
/-- No handler of Python: NULL, None, SIG_IGN or SIG_DFL -/
def silent (W : World S) (f : Obj) (m : M S) : Bool := f == 0 || f == 1 || equal W f m.ign || equal W f m.dfl
def all : List Nat := (List.range 64).map (· + 1)

def Trip (W : World S) (n : Nat) (m : M S) : M S :=
  let a := does W [.received] { mark n 1 m with isTripped := 1 }
  let w := W.ask (.write a.fd (n % 256)) a
  if a.fd = -1 then a else if w.1.r < 0 ∧ (w.2.warn ≠ 0 ∨ w.2.errno ≠ 11) then does W [.pending w.2.errno] w.2 else w.2
/-- One signal, unless a handler before failed or the signal has no mark -/
def Handle (W : World S) (frame : Obj) (r : Int × M S) (i : Nat) : Int × M S :=
  let m := mark i 0 r.2
  let o := gives W (.frameObject frame) m
  let a := if frame = 0 then gives W (.args i 1) m else if o.1 = 0 then o else gives W (.args i o.1) o.2
  let c := gives W (.call (func i m) a.1) a.2
  let failed (m : M S) : Int × M S := (-1, { m with isTripped := 1 })
  if r.1 ≠ 0 ∨ (r.2.hs.map (·.tripped)).getD i 0 = 0 then r
  else if silent W (func i m) m then (0, does W [.raise "OSError" ("Signal " ++ toString i ++ " ignored due to race condition"), .unraisable "Exception ignored while calling signal handler"] m)
  else if a.1 = 0 then failed a.2
  else if c.1 = 0 then failed (does W [.decref a.1] c.2)
  else (0, does W [.decref a.1, .decref c.1] c.2)
def Check (W : World S) (m : M S) : Int × M S :=
  let f := gives W .frame { m with isTripped := 0 }
  if m.isTripped = 0 then (0, m) else all.foldl (Handle W f.1) (0, f.2)
/-- No call changes a handler or a mark: no handler calls signal(), and no signal comes meanwhile. -/
def Quiet (W : World S) : Prop := ∀ c m, (W.ask c m).2.hs = m.hs
def marked (m : M S) (i : Nat) : Prop := (m.hs.map (·.tripped)).getD i 0 ≠ 0
/-- No signal is lost: after 0 none is marked. After -1 there is the signal k whose handler failed: it and those before it are not marked any more, those after it as before, and is_tripped is 1 again. -/
def NoneLost (m : M S) (r : Int × M S) : Prop :=
  (r.1 = 0 ∧ ∀ i ∈ all, ¬ marked r.2 i) ∨
  (r.1 = -1 ∧ r.2.isTripped = 1 ∧ ∃ k ∈ all, marked m k ∧ ∀ i ∈ all, (marked r.2 i ↔ marked m i ∧ k < i))
def CheckSignals (W : World S) (m : M S) : Int × M S :=
  let b := W.ask .breaker m
  let gc := b.1.a.toNat / 16 % 2 = 1
  let async := b.1.a.toNat / 8 % 2 = 1
  let g := if gc then does W [.unsetGC, .runGC] b.2 else b.2
  let a := W.ask .raiseAsync g
  let h := W.ask .canHandle (does W [.remote] (if async then a.2 else g))
  let c := Check W h.2
  if async ∧ a.1.r < 0 then (-1, a.2) else if h.1.r = 0 then (0, h.2) else (if c.1 < 0 then -1 else 0, c.2)
def Signal (W : World S) (module : Obj) (n : Int) (h : Obj) (m : M S) : Obj × M S :=
  let error (c t : String) (m : M S) : Obj × M S := (0, does W [.raise c t] m)
  let can := W.ask .canHandle (does W [.moduleState module] m)
  let k := W.ask (.callable h) can.2
  let set (a : Act) : Obj × M S :=
    let p := Check W k.2
    let s := W.ask (.setsig n.toNat a) p.2
    if p.1 ≠ 0 then (0, p.2)
    else if s.1.r = -1 then (0, does W [.fromErrno s.2.errno] s.2)
    else (if func n.toNat s.2 = 0 then 1 else func n.toNat s.2, put n.toNat h (does W [.incref h] s.2))
  if can.1.r = 0 then error "ValueError" "signal only works in main thread of the main interpreter" can.2
  else if ¬ (1 ≤ n ∧ n ≤ 64) then error "ValueError" "signal number out of range" can.2
  else if k.1.r ≠ 0 then set .handler
  else if equal W h k.2.mign then set .ign
  else if equal W h k.2.mdfl then set .dfl
  else error "TypeError" "signal handler must be signal.SIG_IGN, signal.SIG_DFL, or a callable object" k.2
def SetWakeup (W : World S) (o : Obj) (warn : Int) (m : M S) : Obj × M S :=
  let a := W.ask (.asInt o) m
  let fd := a.1.r
  let e := W.ask .occurred a.2
  let can := W.ask .canHandle (if fd = -1 then e.2 else a.2)
  let st := W.ask (.fstat fd) can.2
  let bl := W.ask (.blocking fd) st.2
  let store (m : M S) : Obj × M S := gives W (.long m.fd) { m with fd := fd, warn := warn }
  if fd = -1 ∧ e.1.r ≠ 0 then (0, e.2)
  else if can.1.r = 0 then (0, does W [.raise "ValueError" "set_wakeup_fd only works in main thread of the main interpreter"] can.2)
  else if fd = -1 then store can.2
  else if st.1.r ≠ 0 then (0, st.2)
  else if bl.1.r < 0 then (0, bl.2)
  else if bl.1.r = 0 then store bl.2
  else (0, does W [.raise "ValueError" ("the fd " ++ toString fd ++ " must be in non-blocking mode")] bl.2)
def InterruptEx (W : World S) (n : Int) (m : M S) : Int × M S :=
  let f := func n.toNat m
  if ¬ (1 ≤ n ∧ n ≤ 64) then (-1, m) else (0, if equal W f m.ign || equal W f m.dfl then m else Trip W n.toNat m)
def Interrupted (W : World S) (m : M S) : Int × M S :=
  let can := W.ask .canHandle m
  if can.1.r = 0 ∨ (can.2.hs.map (·.tripped)).getD 2 0 = 0 then (0, can.2) else (1, mark 2 0 can.2)
def AfterFork (m : M S) : M S := if m.isTripped = 0 then m else { unmark m with isTripped := 0 }
/-- signal.SIGPIPE is 13 and SIGXFSZ is 25. -/
def Install (W : World S) (m : M S) : Int × M S :=
  let a := gives W (.import "_signal") (does W [.setsig 13 .ign, .setsig 25 .ign] m)
  if a.1 = 0 then (-1, a.2) else (0, does W [.decref a.1] a.2)
def Init (W : World S) (install : Int) (m : M S) : Int × M S :=
  let d := gives W (.voidPtr 0) m
  let i := gives W (.voidPtr 1) { d.2 with dfl := d.1 }
  let r := Install W (unmark { i.2 with ign := i.1 })
  if d.1 = 0 then (-1, { d.2 with dfl := 0 })
  else if i.1 = 0 then (-1, { i.2 with ign := 0 })
  else if install = 0 then (0, unmark { i.2 with ign := i.1 }) else (if r.1 < 0 then -1 else 0, r.2)
/-- The reference to an object is given back, if there is one. -/
def drop (o : Obj) : List Call := if o = 0 then [] else [.decref o]
def Fini (W : World S) (m : M S) : M S :=
  let one (m : M S) (i : Nat) : M S := does W ((if silent W (func i m) m then [] else [.setsig i .dfl]) ++ drop (func i m)) (put i 0 (mark i 0 m))
  let a := all.foldl one m
  let b := does W (drop a.dfl) { a with dfl := 0 }
  does W (drop b.ign) { b with ign := 0 }

/-- The constants of the module in their order -/
def table : List (String × Int) := [("NSIG", 65), ("SIG_BLOCK", 0), ("SIG_UNBLOCK", 1), ("SIG_SETMASK", 2), ("SIGHUP", 1), ("SIGINT", 2), ("SIGQUIT", 3), ("SIGILL", 4), ("SIGTRAP", 5), ("SIGIOT", 6), ("SIGABRT", 6), ("SIGFPE", 8), ("SIGKILL", 9), ("SIGBUS", 7), ("SIGSEGV", 11), ("SIGSYS", 31), ("SIGPIPE", 13), ("SIGALRM", 14), ("SIGTERM", 15), ("SIGUSR1", 10), ("SIGUSR2", 12), ("SIGCLD", 17), ("SIGCHLD", 17), ("SIGPWR", 30), ("SIGIO", 29), ("SIGURG", 23), ("SIGWINCH", 28), ("SIGPOLL", 29), ("SIGSTOP", 19), ("SIGTSTP", 20), ("SIGCONT", 18), ("SIGTTIN", 21), ("SIGTTOU", 22), ("SIGVTALRM", 26), ("SIGPROF", 27), ("SIGXCPU", 24), ("SIGXFSZ", 25), ("SIGRTMIN", 34), ("SIGRTMAX", 64), ("SIGSTKFLT", 16), ("ITIMER_REAL", 0), ("ITIMER_VIRTUAL", 1), ("ITIMER_PROF", 2)]
def Constants (W : World S) (module : Obj) (m : M S) : Int × M S :=
  table.foldl (fun r c => let a := W.ask (.intConst module c.1 c.2) r.2; if r.1 ≠ 0 then r else (if a.1.r < 0 then -1 else 0, a.2)) (0, m)
def GetSet (W : World S) (dict : Obj) (m : M S) : Int × M S :=
  let one (m : M S) (i : Nat) : M S :=
    let g := W.ask (.getsig i) m
    let f := if g.1.r = 0 then g.2.dfl else if g.1.r = 1 then g.2.ign else 1
    does W (drop (func i g.2)) (put i f (does W [.incref f] g.2))
  let a := all.foldl one m
  let h := gives W (.getItem dict "default_int_handler") a
  if func 2 a ≠ a.dfl then (0, a) else if h.1 = 0 then (-1, h.2) else (0, does W [.decref a.dfl, .setsig 2 .handler] (put 2 h.1 h.2))
/-- The last three steps of exec: the type of siginfo, and the handlers, for the main interpreter only -/
def ExecTypes (W : World S) (module d : Obj) (m : M S) : Int × M S :=
  let t := gives W (.newStructType "signal.struct_siginfo(si_signo si_code si_errno si_pid si_uid si_status si_band)7") m
  let y := W.ask (.addType module t.1) { t.2 with info := t.1 }
  let p := W.ask .mainInterp y.2
  let g := GetSet W d p.2
  if t.1 = 0 then (-1, { t.2 with info := 0 })
  else if y.1.r < 0 then (-1, y.2)
  else if p.1.r = 0 then (0, p.2) else (if g.1 < 0 then -1 else 0, g.2)
/-- The three items before them -/
def ExecItems (W : World S) (module : Obj) (m : M S) : Int × M S :=
  let d := gives W (.dict module) m
  let a := W.ask (.setItem d.1 "SIG_DFL" d.2.dfl) d.2
  let b := W.ask (.setItem d.1 "SIG_IGN" a.2.ign) a.2
  let i := W.ask (.setItem d.1 "ItimerError" b.2.timer) b.2
  if a.1.r < 0 then (-1, a.2) else if b.1.r < 0 then (-1, b.2) else if i.1.r < 0 then (-1, i.2) else ExecTypes W module d.1 i.2
def Exec (W : World S) (module : Obj) (m : M S) : Int × M S :=
  let s := does W [.moduleState module] m
  let e := gives W (.newException "signal.ItimerError") { s with mdfl := s.dfl, mign := s.ign }
  let c := Constants W module { e.2 with timer := e.1 }
  if e.1 = 0 then (-1, { e.2 with timer := 0 }) else if c.1 < 0 then (-1, c.2) else ExecItems W module c.2
def Clear (W : World S) (module : Obj) (m : M S) : M S :=
  let s := does W [.moduleState module] m
  let a := does W (drop s.timer) { s with timer := 0 }
  does W (drop a.info) { a with info := 0 }

/-- The struct_siginfo of a signal. si_band is at the place of si_pid and si_uid. -/
def Fill (W : World S) (i : Info) (m : M S) : Obj × M S :=
  let n := gives W (.structNew m.info) m
  let low := i.pid % 4294967296 + 4294967296 * (i.uid : Int)
  let band := if low < 9223372036854775808 then low else low - 18446744073709551616
  let items : List (Nat × Call) := [(0, .long i.signo), (1, .long i.code), (2, .long i.errno), (3, .long i.pid), (4, .uid i.uid), (5, .long i.status), (6, .long band)]
  let f := items.foldl (fun m c => let v := gives W c.2 m; does W [.slot n.1 c.1 v.1] v.2) n.2
  let e := W.ask .occurred f
  if n.1 = 0 then (0, n.2) else if e.1.r = 0 then (n.1, e.2) else (0, does W [.decref n.1] e.2)
/-- One wait of sigwaitinfo(): another one after EINTR when no handler failed; else the result, or 0 after an exception -/
def InfoTurn (W : World S) (mask : Nat) (m : M S) : M S ⊕ Option Info × M S :=
  let w := W.ask (.sigwaitinfo mask) (does W [.detach] m)
  let a := does W [.attach] w.2
  let c := CheckSignals W a
  if w.1.r ≠ -1 then .inr (some w.1.info, a)
  else if a.errno ≠ 4 then .inr (none, does W [.fromErrno a.errno] a)
  else if c.1 = 0 then .inl c.2 else .inr (none, c.2)
/-- What is made of it; the state of the module is asked for its type -/
def Filled (W : World S) (module : Obj) (r : Option Info × M S) : Obj × M S :=
  match r.1 with
  | none => (0, r.2)
  | some i => Fill W i (does W [.moduleState module] r.2)
/-- One wait of sigtimedwait(), for this number of nanoseconds -/
def TimedTurn (W : World S) (mask : Nat) (deadline : Int) (p : Int × M S) : (Int × M S) ⊕ (Obj ⊕ Info) × M S :=
  let ts := W.ask (.asTimespec p.1) p.2
  let w := W.ask (.sigtimedwait mask ts.1.a ts.1.b) (does W [.detach] ts.2)
  let a := does W [.attach] w.2
  let c := CheckSignals W a
  let left := W.ask (.deadlineGet deadline) c.2
  if ts.1.r < 0 then .inr (.inl 0, ts.2)
  else if w.1.r ≠ -1 then .inr (.inr w.1.info, a)
  else if a.errno = 11 then .inr (.inl 1, a)
  else if a.errno ≠ 4 then .inr (.inl 0, does W [.fromErrno a.errno] a)
  else if c.1 ≠ 0 then .inr (.inl 0, c.2)
  else if 0 ≤ left.1.a then .inl (left.1.a, left.2) else .inr (.inr w.1.info, left.2)
def Timed (W : World S) (module : Obj) (r : (Obj ⊕ Info) × M S) : Obj × M S :=
  match r.1 with
  | .inl o => (o, r.2)
  | .inr i => Fill W i (does W [.moduleState module] r.2)
def TimedSays (W : World S) (module : Obj) (mask : Nat) (o : Obj) (m : M S) (r : Obj × M S) : Prop :=
  let t := W.ask (.fromSeconds o 1) m
  let d := W.ask (.deadlineInit t.1.a) t.2
  if t.1.r < 0 then r = (0, t.2)
  else if t.1.a < 0 then r = (0, does W [.raise "ValueError" "timeout must be non-negative"] t.2)
  else ∃ q, Runs (TimedTurn W mask d.1.a) (t.1.a, d.2) q ∧ r = Timed W module q
/-- One item of the iterable; none is an exception. A number that is not from 1 to 64 is an error, one that the system refuses with EINVAL a warning. -/
def MaskTurn (W : World S) (it : Obj) (p : Nat × M S) : (Nat × M S) ⊕ Option Nat × M S :=
  let x := gives W (.next it) p.2
  let n := W.ask (.asLong x.1) x.2
  let k := n.1.a
  let d := does W [.decref x.1] n.2
  let e := W.ask .occurred d
  let range : Call := .raise "ValueError" ("signal number " ++ toString k ++ " out of range [1; 64]")
  let s := W.ask (.addSig k) d
  let w := W.ask (.warn ("invalid signal number " ++ toString k ++ ", please use valid_signals()")) s.2
  if x.1 = 0 then .inr (some p.1, x.2)
  else if 1 ≤ k ∧ k ≤ 64 then
    (if s.1.r = 0 then .inl (p.1 ||| 2 ^ (k.toNat - 1), s.2)
    else if s.2.errno ≠ 22 then .inr (none, does W [.fromErrno s.2.errno] s.2)
    else if w.1.r = 0 then .inl (p.1, w.2) else .inr (none, w.2))
  else if k = -1 ∧ n.1.b = 0 then .inr (none, if e.1.r = 0 then does W [range] e.2 else e.2)
  else .inr (none, does W [range] d)
def Masked (W : World S) (it : Obj) (r : Option Nat × M S) : Option Nat × M S :=
  let e := W.ask .occurred r.2
  match r.1 with
  | none => (none, does W [.decref it] r.2)
  | some k => (if e.1.r = 0 then some k else none, does W [.decref it] e.2)
def MaskSays (W : World S) (o : Obj) (m : M S) (r : Option Nat × M S) : Prop :=
  let e := W.ask .emptyset m
  let it := gives W (.iter o) e.2
  if e.1.r < 0 then r = (none, does W [.fromErrno e.2.errno] e.2)
  else if it.1 = 0 then r = (none, it.2)
  else ∃ q, Runs (MaskTurn W it.1) (0, it.2) q ∧ r = Masked W it.1 q

structure Fns (S : Type) where
  get : Nat → M S → Obj
  set : Nat → Obj → M S → M S
  compare : World S → Obj → Obj → Bool
  report : World S → Int → M S → Int × M S
  trip : World S → Nat → M S → M S
  handler : World S → Nat → M S → M S
  signal : World S → Obj → Int → Obj → M S → Obj × M S
  getsignal : World S → Int → M S → Obj × M S
  setWakeup : World S → Obj → Int → M S → Obj × M S
  capiWakeup : Int → M S → Int × M S
  checkSignals : World S → M S → Int × M S
  checkTstate : World S → M S → Int × M S
  checkPrivate : World S → M S → Int × M S
  interruptEx : World S → Int → M S → Int × M S
  interrupt : World S → M S → M S
  occurred : World S → M S → Int × M S
  capiOccurred : World S → M S → Int × M S
  clearPending : M S → M S
  afterFork : M S → M S
  isMain : World S → M S → Int × M S
  install : World S → M S → Int × M S
  restore : World S → M S → M S
  init : World S → Int → M S → Int × M S
  fini : World S → M S → M S
  constants : World S → Obj → M S → Int × M S
  getSet : World S → Obj → M S → Int × M S
  exec : World S → Obj → M S → Int × M S
  clear : World S → Obj → M S → Int × M S
  free : World S → Obj → M S → M S
  initModule : World S → M S → Obj × M S
  fill : World S → Info → M S → Obj × M S
  waitinfo : World S → Nat → Obj → Nat → M S → Option (Obj × M S)
  timedwait : World S → Nat → Obj → Nat → Obj → M S → Option (Obj × M S)
  converter : World S → Nat → Obj → M S → Option (Option Nat × M S)
def fns : Fns S where
  get := getHandler
  set := setHandler
  compare := compareHandler
  report := reportWrite
  trip := tripSignal
  handler := signalHandler
  signal := Sgh.signal
  getsignal := Sgh.getsignal
  setWakeup := setWakeupFd
  capiWakeup := capiSetWakeupFd
  checkSignals := Sgh.checkSignals
  checkTstate := Sgh.checkTstate
  checkPrivate := Sgh.checkPrivate
  interruptEx := setInterruptEx
  interrupt := setInterrupt
  occurred := interruptOccurred
  capiOccurred := capiInterruptOccurred
  clearPending := Sgh.clearPending
  afterFork := Sgh.afterFork
  isMain := isMainThread
  install := installHandlers
  restore := restoreSignals
  init := Sgh.init
  fini := Sgh.fini
  constants W o m := addConstants W o Sgh.constants m
  getSet := getSetHandlers
  exec := Sgh.exec
  clear := Sgh.clear
  free := Sgh.free
  initModule := Sgh.initModule
  fill := Sgh.fill
  waitinfo := sigwaitinfo
  timedwait := sigtimedwait
  converter := sigsetConverter

structure Law (F : Fns S) : Prop where
  get : ∀ i m, F.get i m = func i m
  set : ∀ i f m, F.set i f m = put i f m
  compare : ∀ W f a, F.compare W f a = true ↔ ∃ n, f ≠ 0 ∧ a ≠ 0 ∧ W.int f = some n ∧ W.int a = some n
  report : ∀ W d m, F.report W d m =
    let x := gives W .getRaised { m with errno := d }
    (0, { does W [.fromErrno x.2.errno, .unraisable "Exception ignored while trying to write to the signal wakeup fd", .setRaised x.1] x.2 with errno := m.errno })
  trip : ∀ W n m, F.trip W n m = Trip W n m
  handler : ∀ W n m, F.handler W n m = { Trip W n m with errno := m.errno }
  signal : ∀ W o n h m, F.signal W o n h m = Signal W o n h m
  getsignal : ∀ W n m, F.getsignal W n m =
    let f := func n.toNat m
    if 1 ≤ n ∧ n ≤ 64 then (if f = 0 then (1, m) else (f, does W [.incref f] m)) else (0, does W [.raise "ValueError" "signal number out of range"] m)
  setWakeup : ∀ W o w m, F.setWakeup W o w m = SetWakeup W o w m
  capiWakeup : ∀ fd m, F.capiWakeup fd m = (m.fd, { m with fd := if 0 ≤ fd then fd else -1, warn := 1 })
  checkSignals : ∀ W m, F.checkSignals W m = CheckSignals W m
  checkTstate : ∀ W m, F.checkTstate W m = Check W m
  noneLost : ∀ W m, Quiet W → m.isTripped ≠ 0 → NoneLost m (F.checkTstate W m)
  checkPrivate : ∀ W m, F.checkPrivate W m = Check W m
  interruptEx : ∀ W n m, F.interruptEx W n m = InterruptEx W n m
  interrupt : ∀ W m, F.interrupt W m = (InterruptEx W 2 m).2
  occurred : ∀ W m, F.occurred W m = Interrupted W m
  capiOccurred : ∀ W m, F.capiOccurred W m = Interrupted W m
  clearPending : ∀ m, F.clearPending m = AfterFork m
  afterFork : ∀ m, F.afterFork m = AfterFork m
  isMain : ∀ W m, F.isMain W m = ((W.ask .canHandle m).1.r, (W.ask .canHandle m).2)
  install : ∀ W m, F.install W m = Install W m
  restore : ∀ W m, F.restore W m = does W [.setsig 13 .dfl, .setsig 25 .dfl] m
  init : ∀ W i m, F.init W i m = Init W i m
  fini : ∀ W m, F.fini W m = Fini W m
  constants : ∀ W o m, F.constants W o m = Constants W o m
  getSet : ∀ W d m, F.getSet W d m = GetSet W d m
  exec : ∀ W o m, F.exec W o m = Exec W o m
  clear : ∀ W o m, F.clear W o m = (0, Clear W o m)
  free : ∀ W o m, F.free W o m = Clear W o m
  initModule : ∀ W m, F.initModule W m = gives W (.defInit "_signal") m
  fill : ∀ W i m, F.fill W i m = Fill W i m
  waitinfo : ∀ W o k m r, (∃ n, F.waitinfo W n o k m = some r) ↔ ∃ q, Runs (InfoTurn W k) m q ∧ r = Filled W o q
  timedwait : ∀ W o k t m r, (∃ n, F.timedwait W n o k t m = some r) ↔ TimedSays W o k t m r
  converter : ∀ W o m r, (∃ n, F.converter W n o m = some r) ↔ MaskSays W o m r

end PyLean.CoreLibs.Sgh
