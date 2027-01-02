import PyLean.CoreLibs.Sgt.Model

/-! What the timers, the sets of signals and the functions that send a signal or wait for one do. -/

namespace PyLean.CoreLibs.Sgt
open PyLean.Binary64 (F64)
variable {S : Type}

/-- Calls one after the other whose answers are not looked at -/
def does (W : World S) (l : List Call) (s : S) : S := l.foldl (fun s c => (W.ask c s).2) s
def gives (W : World S) (c : Call) (s : S) : Obj × S := ((W.ask c s).1.r.toNat, (W.ask c s).2)
/-- None, unless a signal handler raises -/
def Handled (W : World S) (s : S) : Obj × S := let c := W.ask .checkSignals s; (if c.1.r = 0 then 1 else 0, c.2)
/-- A number of seconds as a struct timeval, rounded up; 0 for NULL -/
def Time (W : World S) (o : Obj) (s : S) : Option (Int × Int) × S :=
  let t := W.ask (.fromSeconds o 1) s
  let v := W.ask (.asTimeval t.1.a 1) t.2
  if o = 0 then (some (0, 0), s) else if t.1.r < 0 then (none, t.2) else (if 0 ≤ v.1.r then some (v.1.a, v.1.b) else none, v.2)
def Retval (W : World S) (o : Ans) (s : S) : Obj × S :=
  let sec (a b : Int) : Call := .float (F64.add (F64.ofInt a) (F64.div (F64.ofInt b) (F64.ofInt 1000000)))
  let v := gives W (sec o.a o.b) s
  let i := gives W (sec o.c o.d) v.2
  if v.1 = 0 then (0, v.2) else if i.1 = 0 then (0, does W [.decref v.1] i.2) else gives W (.pair v.1 i.1) i.2
/-- The old timer, or the itimer_error -/
def Old (W : World S) (c : Call) (s : S) : Obj × S := let o := W.ask c s; if o.1.r = 0 then Retval W o.1 o.2 else (0, does W [.fromErrno true none] o.2)
/-- "Unknown signal" begins somewhere in the text. -/
def unknown (t : List Char) : Bool := (List.range (t.length + 1)).any fun i => (t.drop i).take 14 == "Unknown signal".toList
/-- One signal is put into the set v, unless one before it failed. -/
def addOne (W : World S) (v : Obj) (r : Bool × S) (i : Nat) : Bool × S :=
  let o := gives W (.long (i + 1 : Nat)) r.2
  let a := W.ask (.setAdd v o.1) o.2
  if r.1 = false then r else if o.1 = 0 then (false, does W [.decref v] o.2) else if a.1.r = -1 then (false, does W [.decref o.1, .decref v] a.2) else (true, does W [.decref o.1] a.2)
/-- The new set of the signals of a mask, in their order -/
def SetOf (W : World S) (mask : Nat) (s : S) : Obj × S :=
  let v := gives W .newSet s
  let r := ((List.range 64).filter mask.testBit).foldl (addOne W v.1) (true, v.2)
  if v.1 = 0 then (0, v.2) else (if r.1 then v.1 else 0, r.2)

structure Fns (S : Type) where
  state : World S → Obj → S → Obj × S
  time : World S → Obj → S → Option (Int × Int) × S
  double : Int → Int → F64
  retval : World S → Ans → S → Obj × S
  defaultInt : World S → S → Obj × S
  alarm : World S → Int → S → Int × S
  pause : World S → S → Obj × S
  raiseSignal : World S → Int → S → Obj × S
  strsignal : World S → Int → S → Obj × S
  siginterrupt : World S → Int → Int → S → Obj × S
  setitimer : World S → Obj → Int → Obj → Obj → S → Obj × S
  getitimer : World S → Obj → Int → S → Obj × S
  setOf : World S → Nat → S → Obj × S
  sigmask : World S → Int → Nat → S → Obj × S
  sigpending : World S → S → Obj × S
  sigwait : World S → Nat → S → Obj × S
  valid : World S → S → Obj × S
  kill : World S → Int → Int → S → Obj × S
def fns : Fns S := ⟨getState, timeval, Sgt.double, Sgt.retval, Sgt.defaultInt, Sgt.alarm, Sgt.pause, Sgt.raiseSignal, Sgt.strsignal, Sgt.siginterrupt, Sgt.setitimer, Sgt.getitimer, Sgt.setOf, Sgt.sigmask, Sgt.sigpending, Sgt.sigwait, validSignals, pthreadKill⟩

structure Law (F : Fns S) : Prop where
  state : ∀ W m s, F.state W m s = gives W (.moduleState m) s
  time : ∀ W o s, F.time W o s = Time W o s
  double : ∀ a b, F.double a b = F64.add (F64.ofInt a) (F64.div (F64.ofInt b) (F64.ofInt 1000000))
  retval : ∀ W o s, F.retval W o s = Retval W o s
  defaultInt : ∀ W s, F.defaultInt W s = (0, does W [.interrupt] s)
  alarm : ∀ W n s, F.alarm W n s = ((W.ask (.alarm n) s).1.r, (W.ask (.alarm n) s).2)
  pause : ∀ W s, F.pause W s = Handled W (does W [.detach, .pause, .attach] s)
  raiseSignal : ∀ W n s, F.raiseSignal W n s =
    let r := W.ask (.raiseSig n) (does W [.detach] s)
    if r.1.r = 0 then Handled W (does W [.attach] r.2) else (0, does W [.attach, .fromErrno false none] r.2)
  strsignal : ∀ W n s, F.strsignal W n s =
    let a := W.ask (.strsignal n) s
    if 1 ≤ n ∧ n ≤ 64 then
      (if a.1.text = none ∨ a.1.errno ≠ 0 ∨ unknown (a.1.text.getD []) = true then (1, a.2) else gives W (.str (a.1.text.getD [])) a.2)
    else (0, does W [.raise "ValueError" "signal number out of range"] s)
  /-- Bit 28 of the flags is SA_RESTART; the other bits and the rest of the action stay. -/
  siginterrupt : ∀ W n flag s, F.siginterrupt W n flag s =
    let a := W.ask (.getAction n) s
    let f := a.1.a.toNat % 4294967296
    let r := W.ask (.setAction n (536870912 * (f / 536870912) + (if flag = 0 then 268435456 else 0) + f % 268435456) a.1.b) a.2
    if 1 ≤ n ∧ n ≤ 64 then (if 0 ≤ r.1.r then (1, r.2) else (0, does W [.fromErrno false none] r.2))
    else (0, does W [.raise "ValueError" "signal number out of range"] s)
  setitimer : ∀ W m w o i s, F.setitimer W m w o i s =
    match Time W o (does W [.moduleState m] s) with
    | (none, s) => (0, s)
    | (some v, s) => match Time W i s with
      | (none, s) => (0, s)
      | (some i, s) => Old W (.setitimer w v.1 v.2 i.1 i.2) s
  getitimer : ∀ W m w s, F.getitimer W m w s = Old W (.getitimer w) (does W [.moduleState m] s)
  setOf : ∀ W k s, F.setOf W k s = SetOf W k s
  sigmask : ∀ W h k s, F.sigmask W h k s =
    let p := W.ask (.sigmask h k) s
    let c := W.ask .checkSignals p.2
    if p.1.r ≠ 0 then (0, does W [.fromErrno false (some p.1.r)] p.2) else if c.1.r = 0 then SetOf W p.1.a.toNat c.2 else (0, c.2)
  sigpending : ∀ W s, F.sigpending W s =
    let p := W.ask .sigpending s
    if p.1.r = 0 then SetOf W p.1.a.toNat p.2 else (0, does W [.fromErrno false none] p.2)
  sigwait : ∀ W k s, F.sigwait W k s =
    let p := W.ask (.sigwait k) (does W [.detach] s)
    if p.1.r = 0 then gives W (.long p.1.a) (does W [.attach] p.2) else (0, does W [.attach, .fromErrno false (some p.1.r)] p.2)
  valid : ∀ W s, F.valid W s =
    let e := W.ask .emptyset s
    let f := W.ask .fillset e.2
    if e.1.r ≠ 0 then (0, does W [.fromErrno false none] e.2) else if f.1.r = 0 then SetOf W f.1.a.toNat f.2 else (0, does W [.fromErrno false none] f.2)
  kill : ∀ W t n s, F.kill W t n s =
    let a := W.ask (.audit t n) s
    let k := W.ask (.kill t n) a.2
    if a.1.r < 0 then (0, a.2) else if k.1.r = 0 then Handled W k.2 else (0, does W [.fromErrno false (some k.1.r)] k.2)

end PyLean.CoreLibs.Sgt
