import PyLean.AsyncioFut.CTaskMore
import PyLean.AsyncioFut.CValDiff

/-!
Handler for `"mod": "asynciofut", "fn": "ctask"`: an `_asyncio.Task` made by `__new__`, three more futures, and a list of calls; what the C code
calls takes the next script. See `difftest/asyncio_ctask_diff.py`, which has the numbers of the objects.
-/

namespace PyLean.AsyncioFut.CTask.Diff

open Lean PyLean.Diff PyLean.AsyncioFut.CVal
open PyLean.AsyncioFut.Val (Ctx Exn Obj M)
open PyLean.AsyncioFut.Val.Diff (fld natO strO encO encArg encCtx ctxOf)

structure Rest where
  scripts : List Json
  log : Array Json := #[]
  handles : Array (Cb Nat × Option (Ob Nat)) := #[]
  /-- The entered contexts, with the value of the variable before. -/
  entered : List (Ctx × Int) := []

abbrev Sd := S Nat Rest
abbrev X := T Nat Rest

def modR (f : Rest → Rest) : X Unit := fun s => ({ s with rest := { s.rest with rest := f s.rest.rest } }, .ok ())
def log (a : Array Json) : X Unit := modR fun r => { r with log := r.log.push (.arr a) }
def pop : X (Option Json) := fun s => match s.rest.rest.scripts with
  | [] => (s, .ok none)
  | j :: js => ((modR fun r => { r with scripts := js }) s).1 |> fun s => (s, .ok (some j))

def callout {α : Type} (run : List Json → X Unit) (a : Array Json) (dflt : α) (val : Json → α) : X α := do
  log a
  match ← pop with
  | none => return dflt
  | some j => do
    run ((fld j "acts").getArr?.toOption.getD #[]).toList
    match natO (fld j "raise") with
    | some i => CVal.raise i
    | none => return val j

def encV : Option (Ob Nat) → Json
  | none => .null
  | some (.fut i) => Json.arr #["f", toJson i]
  | some (.other u) => Json.arr #["o", toJson u]
def decV (j : Json) : Option (Ob Nat) :=
  match j.getArr? with
  | .ok a => if a.getD 0 .null == "f" then some (.fut ((natO (a.getD 1 .null)).getD 0)) else some (.other ((natO (a.getD 1 .null)).getD 0))
  | _ => none
def encCb : Cb Nat → Json
  | .step t e => Json.arr #["step", toJson t, encO e]
  | .wakeup t => Json.arr #["wakeup", toJson t]
  | .user u => Json.arr #["user", toJson u]
def msgO (j : Json) : Option (String ⊕ Nat) := match j with | .null => none | t => some (.inl (strO t))
def encMsg : Option (String ⊕ Nat) → Json | none => .null | some m => encArg m

/-- `repr` of an ASCII text or one with printable characters. -/
def pyRepr (s : String) : String :=
  let q := if s.contains '\'' && !s.contains '"' then "\"" else "'"
  q ++ String.join (s.toList.map fun c => if c == '\\' then "\\\\" else if c == '\'' && q == "'" then "\\'" else c.toString) ++ q

/-- The value that a `StopIteration` of the test has as its argument. -/
def codeV : Option (Ob Nat) → List (String ⊕ Nat)
  | none => []
  | some (.fut i) => [.inr (1000 + i)]
  | some (.other u) => [.inr (2000 + u)]
def valueOf (x : Exn) : Option (Ob Nat) :=
  match x.args with
  | .inr n :: _ => if n < 2000 then some (.fut (n - 1000)) else some (.other (n - 2000))
  | .inl _ :: _ => some (.other 99)
  | [] => none

/-- The answer of the coroutine: a value, a `StopIteration` with a value, or an exception. -/
def answer (run : List Json → X Unit) (a : Array Json) : X (Option (Ob Nat)) := do
  match ← (callout run a (Except.error none) fun j => match fld j "ret" with
    | .bool true => .error (decV (fld j "v"))
    | _ => .ok (decV (fld j "v")) : X (Except (Option (Ob Nat)) (Option (Ob Nat)))) with
  | .ok v => return v
  | .error v => CVal.raise (← new { cls := "StopIteration", args := codeV v, isStop := true })

def ctxValue : Ctx → Int
  | .copy v => v
  | .obj i => 100 + i
  | .none => 0

def tyName (u : Nat) : String := if u = 23 then "str" else "Obj"

/-- Exact futures 1 and 2; 3 is of a subclass. 20 and 21 are objects with scripted attributes, 22 is a generator, 23 a str. -/
def mkOps (run : List Json → X Unit) : Ops Nat Rest :=
  let reprV : Option (Ob Nat) → X String := fun v => match v with
    | none => pure "None"
    | some (.other 22) => pure "<gen>"
    | some (.other 23) => pure "'s'"
    | v => callout run #["repr", encV v] "<R>" fun j => strO (fld j "t")
  let P0 : Ops Nat Rest :=
  { me := 0
    exact := fun i => i ≤ 2
    policyLoop := callout run #["loop"] 1 fun j => (natO (fld j "l")).getD 1
    getDebug := fun l => callout run #["debug", toJson l] false fun j => (fld j "b") == .bool true
    extractStack := callout run #["stack"] none fun j => decV (fld j "v")
    callSoon := callSoon fun (l : Option Nat) (args : List (Arg Nat)) (ctx : Ctx) => (do
      let (cb, arg) := match args with
        | [.cb c] => (c, none)
        | [.cb c, .ob o] => (c, some o)
        | _ => (.user 0, none)
      modR fun r => { r with handles := r.handles.push (cb, arg) }
      callout run #["soon", encO l, encCb cb, encV arg, encCtx ctx] () (fun _ => ()) : X Unit)
    send := fun c s => if c = 10 then (s, .ret none) else match answer run #["send", toJson c] s with
      | (s, .ok v) => (s, .next v)
      | (s, .error e) => if (exnOf s e).isStop then (s, .ret (valueOf (exnOf s e))) else (s, .err e)
    throw := fun c e => if c = 10 then CVal.raise e else answer run #["throw", toJson c, toJson e]
    stopValue := valueOf
    reprV
    reprE := fun e => do
      let x := exnOf (← get) e
      match x.args with
      | [] => return x.cls ++ "()"
      | .inl t :: _ => return x.cls ++ "(" ++ pyRepr t ++ ")"
      | .inr _ :: _ => return x.cls ++ "(" ++ (← reprV (valueOf x)) ++ ")"
    cancel := fun v m => callout run #["cancel", encV v, encMsg m] false fun j => (fld j "b") == .bool true
    blockingAttr := fun v => if v = .other 22 ∨ v = .other 23 then pure none else
      callout run #["battr", encV (some v)] none fun j => if (fld j "b") == .null then none else some 30
    truth := fun u => callout run #["truth", toJson u] false fun j => (fld j "b") == .bool true
    getLoopAttr := fun v => callout run #["getloop", encV (some v)] none fun j => if (fld j "b") == .bool true then some 40 else none
    call0 := fun u => callout run #["call", toJson u] none fun j => natO (fld j "l")
    loopAttr := fun v => callout run #["loopattr", encV (some v)] none fun j => natO (fld j "l")
    clearBlocking := fun v => callout run #["clear", encV (some v)] () fun _ => ()
    addDone := fun v cb ctx => do
      modR fun r => { r with handles := r.handles.push (cb, some v) }
      callout run #["add", encV (some v), encCb cb, encCtx ctx] () fun _ => ()
    isGen := fun v => if v = .other 22 then pure true else if v = .other 23 then pure false else
      callout run #["class", encV (some v)] false fun j => (fld j "b") == .bool true
    resultOf := fun v => callout run #["result", encV (some v)] none fun j => decV (fld j "v")
    hash := fun _ => pure ()
    isCoro := fun c => c = 10
    typeOf := fun c => c % 3
    isCoroutine := fun c => callout run #["iscoro", toJson c] true fun j => (fld j "b") != .bool false
    str := fun v => match v with
      | none => pure (.text "None")
      | some (.other 23) => pure (.text "s")
      | some (.fut 0) | some (.fut 1) | some (.fut 2) => do return .text (← reprV v)
      | v => callout run #["str", encV v] (.text "n") fun j => if (fld j "b") == .bool true then .obj 50 else .text (strO (fld j "t"))
    typeName := tyName
    isRunning := fun l => callout run #["running", encO l] true fun j => (fld j "b") != .bool false
    ctxEnter := fun c s =>
      if s.rest.rest.entered.any (·.1 == c) then (raiseNew "RuntimeError" "cannot enter context: <ctx> is already entered") s
      else ((modR fun r => { r with entered := (c, s.cur) :: r.entered }) { s with cur := ctxValue c })
    ctxExit := fun _ s => match s.rest.rest.entered with
      | (_, v) :: l => (modR fun r => { r with entered := l }) { s with cur := v }
      | [] => (s, .ok ()) }
  { P0 with cancel := fun v m => match v with
      | .fut i => if i = 1 ∨ i = 2 then on P0 i (CVal.cancel (P0.out i) m) else P0.cancel (.fut i) m
      | v => P0.cancel v m }

def logged {α : Type} (m : X α) (enc : α → Json) : X Unit := fun s =>
  match m s with
  | (s', .ok a) => log #["ret", enc a] s'
  | (s', .error e) => log #["exc", toJson e] s'

def encRet : Option Bool → Json | none => .null | some b => toJson b
def encName : Option (Name Nat) → Json
  | none => .null
  | some (.num n) => toJson n
  | some (.text t) => toJson t
  | some (.obj u) => toJson u
def nameArg (j : Json) : NameArg Nat := match j with
  | .null => .none
  | .str t => .text t
  | j => match decV j with | some o => .other o | none => .none

/-- Code of the user that is called while the future `i` is in the place of the task: it sees each at its own place. -/
def back {α : Type} (i : Nat) (m : X α) : X α := if i = 0 then m else onOther i m

def handler (run : List Json → X Unit) (i : Nat) : Handler Nat Rest where
  attr l := back i <| callout run #["handler", encO l] 60 fun _ => 60
  call _ l := back i <| callout run #["handle", Json.arr (l.map fun e => Json.arr #[toJson e.1, match e.2 with
    | .text t => toJson t
    | .exn e => toJson e
    | .obj v => encV v]).toArray] () fun _ => ()
  unraisable e _ := log #["unraisable", toJson e]

def helpers (run : List Json → X Unit) : Helpers Nat Rest where
  futureRepr i := back i <| callout run #["repr", encV (some (.fut i))] "<R>" fun j => strO (fld j "t")
  taskRepr i := callout run #["repr", encV (some (.fut i))] "<R>" fun j => strO (fld j "t")
  getStack i l := callout run #["getstack", encV (some (.fut i)), encO l] none fun j => decV (fld j "v")
  printStack i l f := callout run #["printstack", encV (some (.fut i)), encO l, encO f] none fun j => decV (fld j "v")

def runCall (run : List Json → X Unit) (j : Json) : X Unit := do
  let P := mkOps run
  let a := j.getArr?.toOption.getD #[]
  let g (i : Nat) := a.getD i .null
  let n (i : Nat) := (natO (g i)).getD 0
  let unit : Unit → Json := fun _ => .null
  match strO (g 0) with
  | "tinit" => logged (init P (n 1) (natO (g 2)) (nameArg (g 3))
      (match g 4 with | .null => .none | .str _ => .other 23 | c => .ctx (.obj ((natO c).getD 0))) (g 5 == .bool true)) unit
  | "within" => do
    let c : Ctx := .obj (n 1)
    let s ← get
    if s.rest.rest.entered.any (·.1 == c) then log #["entered"]
    else
      P.ctxEnter c
      run [g 2]
      P.ctxExit c
  | "tcancel" => logged (cancel P (msgO (g 1))) fun b => toJson b
  | "uncancel" => logged (uncancel (R := Rest) (U := Nat)) fun b => toJson b
  | "run" => do
    match (← get).rest.rest.handles[n 1]? with
    | none => log #["gone"]
    | some (c@(.step _ e), _) =>
      if wrapperNew ((wrapperSelf c).getD 9) e != c then log #["wrapper"] else logged (wrapperCall P e ((natO (g 2)).getD 0) ((natO (g 3)).getD 0)) encRet
    | some (.wakeup _, some o) => logged (wakeup P o) encRet
    | _ => log #["user"]
  | "fset" => logged (on P (n 1) (setResult (P.out (n 1)) (decV (g 2)))) unit
  | "fexc" => logged (on P (n 1) (do
      ensureAlive
      if (← get).fut.state ≠ .pending then raiseNew "InvalidStateError" "invalid state"
      finish (P.out (n 1)) (.exn (n 2)))) unit
  | "fcancel" => logged (on P (n 1) (CVal.cancel (P.out (n 1)) (msgO (g 2)))) fun b => toJson b
  | "fblock" => logged (on P (n 1) (modFut fun f => { f with blocking := g 2 == .bool true })) unit
  | "fadd" => logged (on P (n 1) (addCallback (P.out (n 1)) (.user (n 2)) (ctxOf (g 3)))) unit
  | "aw" => logged (on P (n 1) (awaitedAdd (fun _ => pure ()) (n 2))) unit
  | "tresult" => logged CVal.result encV
  | "texception" => logged CVal.exception encO
  | "tset" => logged (setResultC (R := Rest) (some (.other 20))) unit
  | "tsetexc" => logged (setExceptionC (R := Rest) (some (.other 20))) unit
  | "tdel" => fun s => if s.fut.loop.isNone then (s, .ok ()) else logged (finalizeTask (handler run 0) 0 "Task") unit s
  | "fdel" => logged (on P (n 1) (finalizeFut (handler run (n 1)) (n 1) (if n 1 = 3 then "Sub" else "Future"))) unit
  | "trepr" => logged (taskReprC (helpers run) 0) fun t => toJson t
  | "frepr" => logged (on P (n 1) (futureReprC (helpers run) (n 1))) fun t => toJson t
  | "getstack" => logged (match natO (g 1) with | none => getStackC (helpers run) 0 | l => getStackC (helpers run) 0 l) encV
  | "printstack" => logged (match natO (g 1) with | none => printStackC (helpers run) 0 | l => printStackC (helpers run) 0 l (natO (g 2))) encV
  | "mkexc" => logged (on P (n 1) (CVal.makeCancelled)) fun e => toJson e
  | "setloop" => fun s => ({ s with rest := { s.rest with loop := natO (g 1) } }, .ok ())
  | "current" => fun s => if s.rest.loop.isNone then (s, .ok ()) else ({ s with rest := { s.rest with current := (decV (g 1)).map some } }, .ok ())
  | "enter" => logged (do
      let s ← get
      if s.rest.loop.isNone then return
      match s.rest.current with
      | some c => do
        let a ← P.reprV none
        let b ← P.reprV c
        raiseNew "RuntimeError" ("Cannot enter into task " ++ a ++ " while another task " ++ b ++ " is being executed.")
      | none => setCurrent (some none)) unit
  | "now" => do log #["now", encV ((← get).rest.current.getD none)]
  | "reg" => do register P
  | "unreg" => do unregister 0
  | "get_name" => logged nameGet encName
  | "set_name" => logged (nameSet P (nameArg (g 1))) unit
  | "logdestroy" => logged (logDestroySet (P.truth 30)) unit
  | "cur" => fun s => ({ s with cur := (g 1).getInt?.toOption.getD 0 }, .ok ())
  | _ => log #["unknown"]

def runCalls (run : List Json → X Unit) : List Json → X Unit
  | [] => pure ()
  | j :: js => do runCall run j; runCalls run js

def runN : Nat → List Json → X Unit
  | 0 => fun _ => log #["depth"]
  | n + 1 => runCalls (runN n)

def dumpFut (i : Nat) (f : Fu Nat) : Json :=
  if f.loop.isNone then "uninit" else
  Json.arr #[toJson f.state.text, encV f.result, encO f.exception, encO f.loop,
    Json.arr (f.all.map fun c => Json.arr #[encCb c.1, encCtx c.2]).toArray, encV (f.srcTb.getD none),
    (match f.awBy with | none => .null | some _ => toJson (f.waiters.mergeSort (· ≤ ·))), encMsg f.cancelMsg, toJson f.blocking, toJson f.logTb, toJson i]

def dump (s : Sd) : Json :=
  let get {α : Type} (m : X α) (enc : α → Json) : Json := match m s with | (_, .ok a) => enc a | _ => "?"
  Json.arr #[dumpFut 0 s.fut,
    Json.arr #[get coroGet encO, get contextGet fun c => (match c with | none => .null | some c => encCtx c), get futWaiterGet encV,
      get mustCancelGet fun b => toJson b, get logDestroyGet fun b => toJson b, get cancelling fun b => toJson b,
      toJson (s.tasks.contains 0), encV (s.rest.current.getD none)],
    Json.arr ((List.range 3).map fun i => dumpFut (i + 1) (s.rest.others (i + 1))).toArray,
    Json.arr (s.exns.map fun x => Json.arr #[toJson x.cls, Json.arr (x.args.map encArg).toArray, encO x.cause,
      encO x.ctx, toJson x.suppress, encO x.tb]).toArray,
    Json.arr s.rest.rest.log]

def ctaskCase (j : Json) : Except String Json := do
  let exns := ((← (← field j "exns").getArr?).toList).map fun e =>
    let a := e.getArr?.toOption.getD #[]
    let c := strO (a.getD 0 .null)
    ({ cls := c, args := match a.getD 1 .null with | .null => [] | .str t => [.inl t] | v => codeV (decV v), tb := natO (a.getD 2 .null),
       isStop := c == "StopIteration" || c == "MyStop",
       bases := if c == "MyCancelled" then ["CancelledError"] else if c == "MyExit" then ["SystemExit"] else [] } : Exn)
  let scripts := (← (← field j "scripts").getArr?).toList
  let loops := ((← (← field j "loops").getArr?).toList).map fun l => (natO l).getD 0
  let mut s : Sd :=
    { fut := { task := some 0 }, exns, cur := 0,
      rest := { tk := ({} : Tk Nat), others := (fun i => ({ loop := some (loops.getD (i - 1) 0) } : Fu Nat)), loop := natO (← field j "loop"), rest := { scripts } } }
  let mut out : Array Json := #[]
  for c in ← (← field j "calls").getArr? do
    s := (runCall (runN (scripts.length + 1)) c s).1
    out := out.push (dump s)
    s := (modR (fun r => { r with log := #[] }) s).1
  return Json.mkObj [("ok", Json.arr out)]

end PyLean.AsyncioFut.CTask.Diff
