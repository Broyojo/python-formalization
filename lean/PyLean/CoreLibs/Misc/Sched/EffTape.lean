import PyLean.DiffCore
import PyLean.CoreLibs.Misc.Sched.Eff

/-!
A concrete world for `Eff.lean`: every call of user code writes a line to a log and takes from a tape some commands to run on
the scheduler, and an outcome. difftest/corelibs_sched_eff.py runs Lib/sched.py on objects with the same scripts and compares
outcomes, scheduler and log; `EffWrong.lean` runs wrong functions in it.

Objects: 10-59 are times, priorities, actions and arguments, compared by their last digit unless the tape says otherwise;
4 and 6 are clocks, 5 and 7 delay functions, 200 + k results with a `__bool__`, 300 + k the dicts that `enterabs` makes.
-/

namespace PyLean.CoreLibs.Misc.Sched.Eff.Tape

open PyLean
open PyLean.CoreLibs.Functools.Eff (Ref EM raise)

inductive Cmd where
  | enter (time priority action : Ref) (argument kwargs : Option Ref)
  | cancel (i : Nat)
  | run (blocking : Ref)
  | queue
  | empty
  | setTime (f : Ref)
  | setDelay (f : Ref)
  deriving DecidableEq, Repr

inductive Res where
  | dflt
  | bool (b : Bool)
  | res (k : Nat)
  | exc (e : PyExc)
  deriving DecidableEq, Repr

structure Out where
  cmds : List Cmd
  res : Res
  deriving DecidableEq, Repr

structure TS where
  tape : List Out
  log : List String
  clock : Nat
  events : Nat
  dicts : Nat
  handles : List Event
  deriving DecidableEq, Repr

def user (o : Ref) : Bool := decide (10 ≤ o ∧ o < 300)
def boolRef (b : Bool) : Ref := if b then 8 else 9

def name (o : Ref) : String :=
  if o = 0 then "None" else if o = 1 then "()" else if o = 8 then "True" else if o = 9 then "False"
  else if 300 ≤ o then "dict" else toString o

def logLine (line : String) : EM (St TS) Unit := fun s => (.ok (), (s.1, { s.2 with log := line :: s.2.log }))

/-- A call of user code. -/
def call (cmds : List Cmd → EM (St TS) Unit) (line : String) : EM (St TS) Res := do
  logLine line
  let o ← (fun s => match s.2.tape with
    | [] => (.ok ⟨[], .dflt⟩, s)
    | o :: t => (.ok o, (s.1, { s.2 with tape := t })) : EM (St TS) Out)
  cmds o.cmds
  match o.res with
  | .exc e => raise e
  | r => pure r

/-- What an object is compared by. -/
def value (o : Ref) : Nat := if 300 ≤ o then 0 else o % 10

def valueOp : Cmp → Ref → Ref → Bool
  | .eq, a, b => decide (value a = value b)
  | .lt, a, b => decide (value a < value b)
  | .gt, a, b => decide (value b < value a)

def Cmp.name : Cmp → String
  | .eq => "eq" | .lt => "lt" | .gt => "gt"

def Cmp.swapped : Cmp → Cmp
  | .eq => .eq | .lt => .gt | .gt => .lt

/-- An object as the result of a call, `d` being the default. -/
def Res.ref (d : Ref) : Res → Ref
  | .bool b => boolRef b
  | .res k => 200 + k
  | _ => d

def truthE (cmds : List Cmd → EM (St TS) Unit) (o : Ref) : EM (St TS) Bool :=
  if o = 8 then pure true
  else if o = 9 ∨ o = 0 then pure false
  else do
    match ← call cmds s!"bool {o}" with
    | .bool b => pure b
    | .res k => pure (k % 2 = 1)
    | _ => pure (o % 2 = 1)

def mkWorld (cmds : List Cmd → EM (St TS) Unit) : World TS where
  none := 0
  zero := 50
  monotonic := 2
  sleep := 3
  emptyTuple := 1
  newDict s := (300 + s.dicts, { s with dicts := s.dicts + 1 })
  newEvent s := (1000 + s.events, { s with events := s.events + 1 })
  cmp op a b :=
    if user a then do
      let r ← call cmds s!"{Cmp.name op} {name a} {name b}"
      pure (r.ref (boolRef (valueOp op a b)))
    else if user b then do
      let r ← call cmds s!"{Cmp.name (Cmp.swapped op)} {name b} {name a}"
      pure (r.ref (boolRef (valueOp op a b)))
    else pure (boolRef (decide (op = .eq ∧ (a = b ∨ (300 ≤ a ∧ 300 ≤ b)))))
  truth := truthE cmds
  sub a b := do
    let r ← call cmds s!"sub {name a} {name b}"
    pure (r.ref (50 + (a % 10 + 10 - b % 10) % 10))
  call f args := do
    let r ← call cmds s!"call {f} {args.map name}"
    fun s =>
      if f % 2 = 0 then (.ok (r.ref (40 + min s.2.clock 9)), (s.1, { s.2 with clock := s.2.clock + 1 }))
      else (.ok (r.ref 0), s)
  callEx a arg kw := do
    let r ← call cmds s!"act {name a} {name arg} {name kw}"
    pure (r.ref 0)
  eqOther a o := do
    let r ← call cmds s!"eqev {o} {a.sequence}"
    truthE cmds (r.ref (boolRef false))
  isStop e := decide (e = .stopIteration)
  isStop_stop := rfl

def bigFuel : Nat := 400

def entered (ev : Event) : EM (St TS) Unit := fun s => (.ok (), (s.1, { s.2 with handles := s.2.handles ++ [ev] }))

def cmdE (W : World TS) : Cmd → EM (St TS) Unit
  | .enter t p a arg kw => do
    let ev ← enterabsE W t p a arg kw
    entered ev
    logLine s!"= {ev.sequence}"
  | .cancel i => fun s =>
    match s.2.handles[i]? with
    | some ev => cancelE W bigFuel (.event ev) s
    | none => (.ok (), s)
  | .run b => do
    let r ← runE W bigFuel b
    logLine s!"= {name r}"
  | .queue => do
    let l ← queueE W
    logLine s!"= {l.map (·.sequence)}"
  | .empty => do
    let b ← emptyE
    logLine s!"= {b}"
  | .setTime f => fun s => (.ok (), ({ s.1 with timefunc := f }, s.2))
  | .setDelay f => fun s => (.ok (), ({ s.1 with delayfunc := f }, s.2))

def cmdsE (W : World TS) : List Cmd → EM (St TS) Unit
  | [] => pure ()
  | c :: l => do cmdE W c; cmdsE W l

/-- Commands nest at most this deep; those of a deeper call are left out. -/
def world : Nat → World TS
  | 0 => mkWorld fun _ => pure ()
  | n + 1 => mkWorld (cmdsE (world n))

/-! ### Difftest -/

open Lean PyLean.Diff

def excOf (c m : String) : PyExc :=
  match c with
  | "ValueError" => .valueError m
  | "TypeError" => .typeError m
  | "StopIteration" => .stopIteration
  | c => .named c m

def optRef (j : Json) : Except String (Option Ref) :=
  match j with
  | .null => .ok none
  | j => some <$> j.getNat?

def decCmd (j : Json) : Except String Cmd := do
  let a ← j.getArr?
  let n (i : Nat) : Except String Nat := (a.getD i .null).getNat?
  match ← (a.getD 0 .null).getStr? with
  | "enter" => return .enter (← n 1) (← n 2) (← n 3) (← optRef (a.getD 4 .null)) (← optRef (a.getD 5 .null))
  | "cancel" => return .cancel (← n 1)
  | "run" => return .run (← n 1)
  | "queue" => return .queue
  | "empty" => return .empty
  | "settime" => return .setTime (← n 1)
  | "setdelay" => return .setDelay (← n 1)
  | c => throw s!"unknown command {c}"

def decOut (j : Json) : Except String Out := do
  let a ← j.getArr?
  let cmds ← (← (a.getD 0 .null).getArr?).toList.mapM decCmd
  let r ← (a.getD 1 .null).getArr?
  let v := r.getD 1 .null
  let res ← match ← (r.getD 0 .null).getStr? with
    | "d" => pure Res.dflt
    | "b" => Res.bool <$> v.getBool?
    | "r" => Res.res <$> v.getNat?
    | c => do pure (.exc (excOf c (← v.getStr?)))
  return ⟨cmds, res⟩

def attrsJ (S : Attrs) : Json :=
  Json.arr #[toJson (S.queue.map (·.sequence)), toJson S.seq, toJson S.timefunc, toJson S.delayfunc]

def runOp (W : World TS) (s : St TS) (op : Json) : Except String (St TS × Json) := do
  let a ← op.getArr?
  let n (i : Nat) : Except String Nat := (a.getD i .null).getNat?
  let fin {α : Type} (enc : α → Json) (r : Py α × St TS) : Except String (St TS × Json) := return (r.2, encPy enc r.1)
  match ← (a.getD 0 .null).getStr? with
  | "init" => fin (fun _ => .null) (initE W (← optRef (a.getD 1 .null)) (← optRef (a.getD 2 .null)) s)
  | "cancelobj" => fin (fun _ => .null) (cancelE W bigFuel (.other (← n 1)) s)
  | "cancelfake" =>
    -- `handle._replace(...)`: an event of its own identity.
    match s.2.handles[← n 1]? with
    | none => return (s, .null)
    | some ev =>
      let v ← n 3
      let ev := { ev with self := 999 }
      let ev ← match ← (a.getD 2 .null).getStr? with
        | "time" => pure { ev with time := v }
        | "priority" => pure { ev with priority := v }
        | "sequence" => pure { ev with sequence := v }
        | "action" => pure { ev with action := v }
        | "argument" => pure { ev with argument := v }
        | _ => pure { ev with kwargs := v }
      fin (fun _ => .null) (cancelE W bigFuel (.event ev) s)
  | _ => fin (fun _ => .null) (cmdE W (← decCmd op) s)

def runEff (j : Json) : Except String Json := do
  let tape ← (← (← field j "tape").getArr?).toList.mapM decOut
  let W := world 2
  let mut s : St TS := (⟨[], 0, 4, 5⟩, ⟨tape, [], 0, 0, 0, []⟩)
  let mut out : Array Json := #[]
  for op in ← (← field j "ops").getArr? do
    let (s', r) ← runOp W s op
    s := s'
    out := out.push (Json.arr #[r, attrsJ s.1])
  return Json.mkObj [("ok", Json.arr #[Json.arr out, toJson s.2.log.reverse])]

end PyLean.CoreLibs.Misc.Sched.Eff.Tape
