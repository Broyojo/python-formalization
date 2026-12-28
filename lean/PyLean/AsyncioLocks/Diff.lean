import PyLean.DiffCore
import PyLean.AsyncioLocks.Mixin
import PyLean.AsyncioLocks.QueueItems
import PyLean.AsyncioLocks.StepDiff

/-!
Differential-testing handler for `"mod": "asynciolocks"`. A case lists the primitives (`locks`
count, `events` count, `conds` as the index of each condition's lock, `sems` as
`[value, bounded]`, `queues` as `[kind, maxsize]`) and one program per task; the model runs the
FIFO loop to quiescence. The outcome is the operation log, each task's end state and the final
state of every primitive. See `difftest/asynciolocks_diff.py`.
-/

namespace PyLean.AsyncioLocks

open Lean PyLean.Diff

def getPred (j : Json) : Except String Pred := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "evIsSet" => return .evIsSet (← (a.getD 1 .null).getNat?)
  | "qSize" => return .qSize (← (a.getD 1 .null).getNat?)
  | "boom" => return .boom
  | s => throw s!"unknown predicate {s}"

def getOp (j : Json) : Except String Op := do
  let a ← j.getArr?
  let n (i : Nat) : Except String Nat := (a.getD i .null).getNat?
  let z (i : Nat) : Except String Int := (a.getD i .null).getInt?
  match ← (a.getD 0 .null).getStr? with
  | "lAcq" => return .lAcq (← n 1)
  | "lRel" => return .lRel (← n 1)
  | "lLocked" => return .lLocked (← n 1)
  | "lEnter" => return .lEnter (← n 1)
  | "lExit" => return .lExit (← n 1)
  | "eWait" => return .eWait (← n 1)
  | "eSet" => return .eSet (← n 1)
  | "eClear" => return .eClear (← n 1)
  | "eIsSet" => return .eIsSet (← n 1)
  | "cWait" => return .cWait (← n 1)
  | "cNotify" => return .cNotify (← n 1) (← z 2)
  | "cNotifyAll" => return .cNotifyAll (← n 1)
  | "cAcq" => return .cAcq (← n 1)
  | "cRel" => return .cRel (← n 1)
  | "cLocked" => return .cLocked (← n 1)
  | "sAcq" => return .sAcq (← n 1)
  | "sRel" => return .sRel (← n 1)
  | "sLocked" => return .sLocked (← n 1)
  | "qPut" => return .qPut (← n 1) (← z 2)
  | "qGet" => return .qGet (← n 1)
  | "qPutNw" => return .qPutNw (← n 1) (← z 2)
  | "qGetNw" => return .qGetNw (← n 1)
  | "qDone" => return .qDone (← n 1)
  | "qJoin" => return .qJoin (← n 1)
  | "qShutdown" => return .qShutdown (← n 1) (← (a.getD 2 .null).getBool?)
  | "qSize" => return .qSize (← n 1)
  | "qFull" => return .qFull (← n 1)
  | "qEmpty" => return .qEmpty (← n 1)
  | "sleep0" => return .sleep0
  | "cancel" => return .cancel (← n 1)
  | "cWaitFor" => return .cWaitFor (← n 1) (← getPred (a.getD 2 .null))
  | "bWait" => return .bWait (← n 1)
  | "bEnter" => return .bEnter (← n 1)
  | "bReset" => return .bReset (← n 1)
  | "bAbort" => return .bAbort (← n 1)
  | "bNWaiting" => return .bNWaiting (← n 1)
  | "bBroken" => return .bBroken (← n 1)
  | "sEnter" => return .sEnter (← n 1)
  | "sExit" => return .sExit (← n 1)
  | "cEnter" => return .cEnter (← n 1)
  | "cExit" => return .cExit (← n 1)
  | s => throw s!"unknown op {s}"

def encVal : Val → Json
  | .none => .null
  | .bool b => toJson b
  | .int i => toJson i

def encOut : Except Exc Val → Json
  | .ok v => Json.mkObj [("ok", encVal v)]
  | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

def encTEnd : TEnd → Json
  | .pending => "pending"
  | .ok => "ok"
  | .cancelled => "cancelled"

/-- `super().__repr__()` replaced by `<OBJ>` on both sides. -/
def objRes : List Char := "<OBJ>".toList

/-- The repr of every lock, event, condition and semaphore, in that order. -/
def reprs (w : World) : List Json :=
  w.locks.map (fun s => toJson (String.ofList (lockRepr objRes s))) ++
  w.events.map (fun s => toJson (String.ofList (evRepr objRes s))) ++
  w.conds.map (fun x => match condRepr objRes (.ok (w.locks.getD x.lock default).locked) x.waiters with
    | .ok r => toJson (String.ofList r)
    | .error _ => Json.null) ++
  (List.range w.sems.length).map (fun i => match (semRepr objRes i w).2 with
    | .ok r => toJson (String.ofList r)
    | .error _ => Json.null)

def encWorld (w : World) : Json :=
  Json.mkObj [
    ("log", Json.arr (w.log.map fun (t, k, r) => Json.arr #[toJson t, toJson k, encOut r]).toArray),
    ("tasks", Json.arr (w.tasks.map (encTEnd ·.done)).toArray),
    ("locks", Json.arr (w.locks.map fun s => Json.arr #[toJson s.locked, toJson s.waiters.length]).toArray),
    ("events", Json.arr (w.events.map fun s => Json.arr #[toJson s.value, toJson s.waiters.length]).toArray),
    ("conds", Json.arr (w.conds.map fun s => toJson s.waiters.length).toArray),
    ("sems", Json.arr (w.sems.map fun s => Json.arr #[toJson s.value, toJson s.waiters.length]).toArray),
    ("queues", Json.arr (w.queues.map fun x => Json.arr #[toJson x.items, toJson x.getters.length,
      toJson x.putters.length, toJson x.unfinished, toJson x.isShutdown, toJson x.finished.value,
      toJson x.finished.waiters.length]).toArray),
    ("bars", Json.arr (w.bars.map fun x => Json.arr #[toJson (String.ofList x.state.value), toJson x.count]).toArray),
    ("reprs", Json.arr (reprs w).toArray)]

def getKind (s : String) : Except String QKind :=
  match s with
  | "fifo" => .ok .fifo
  | "lifo" => .ok .lifo
  | "prio" => .ok .prio
  | _ => .error s!"unknown queue kind {s}"

def runCase (j : Json) : Except String Json := do
  let nLocks ← getNat j "locks"
  let nEvents ← getNat j "events"
  let conds ← (← (← field j "conds").getArr?).toList.mapM (·.getNat?)
  let semsJ ← (← (← field j "sems").getArr?).toList.mapM fun s => do
    let a ← s.getArr?
    pure (← (a.getD 0 .null).getInt?, ← (a.getD 1 .null).getBool?)
  let queues ← (← (← field j "queues").getArr?).toList.mapM fun s => do
    let a ← s.getArr?
    pure (← getKind (← (a.getD 0 .null).getStr?), ← (a.getD 1 .null).getInt?)
  let progs ← (← (← field j "tasks").getArr?).toList.mapM fun p => do
    (← p.getArr?).toList.mapM getOp
  let bars ← (← (← field j "bars").getArr?).toList.mapM (·.getInt?)
  match semsJ.mapM fun (v, b) => semNew v b with
  | .error e => return encOut (.error e)
  | .ok sems =>
    let w0 := bars.foldl (fun w p => match barNew intLt1 p w with
      | (w', .ok x) => { w' with bars := w'.bars ++ [x] }
      | (w', .error _) => w') (initWorld progs nLocks nEvents conds sems queues)
    match runLoop 100000 w0 with
    | none => return encOut (.error .modelFuel)
    | some w => return Json.mkObj [("ok", encWorld w)]

def getState (s : String) : Except String BState :=
  match s with
  | "filling" => .ok .filling
  | "draining" => .ok .draining
  | "resetting" => .ok .resetting
  | "broken" => .ok .broken
  | _ => .error s!"unknown state {s}"

/-- `Barrier(parties)` for an int, then (on success) the state and count set by hand, and the
repr, `n_waiting`, `broken` and the number of locks and conditions created. -/
def barrierCase (j : Json) : Except String Json := do
  let p ← getInt j "parties"
  let st ← getState (← (← field j "state").getStr?)
  let cnt ← getInt j "count"
  let w0 := initWorld [] 0 0 [] [] []
  match barNew intLt1 p w0 with
  | (_, .error e) => return encOut (.error e)
  | (w, .ok b) =>
    let b := { b with state := st, count := cnt }
    let r := match barRepr (fun p : Int => .ok (toString p).toList) objRes b with
      | .ok r => toJson (String.ofList r)
      | .error _ => Json.null
    return Json.mkObj [("ok", Json.mkObj [("repr", r), ("n_waiting", toJson (barNWaiting b)),
      ("broken", toJson (barBroken b)), ("parties", toJson b.parties),
      ("locks", toJson w.locks.length), ("conds", toJson w.conds.length),
      ("lock_locked", toJson (w.locks.getD (w.conds.getD b.cond default).lock default).locked)])]

/-! ### `__aenter__`/`__aexit__` over a scripted receiver

The receiver's `acquire()`/`wait()` is a script: the call logs `call` and may raise
`LookupError(callErr)`; the coroutine it returns awaits `n` objects yielding `0 .. n-1`, catching
(and logging `caught <class>`) or not an exception thrown in at each, then logs `end` and returns
`final` (or raises it). `release()` logs `release` and returns or raises, or is an `async def`
(not run). The Python side builds the receiver as a subclass of `Lock`, `Semaphore`,
`BoundedSemaphore`, `Barrier` overriding the method, or a `Condition` with the instance attribute
replaced, and drives the coroutine by hand. -/

def valOfJson (j : Json) : Except String Val :=
  match j with
  | .null => .ok .none
  | .bool b => .ok (.bool b)
  | _ => do return .int (← j.getInt?)

def excOfJson (j : Json) : Except String Exc := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "cancel" => return .cancelled
  | "raise" => return .raised "ValueError" (← (a.getD 1 .null).getStr?)
  | s => throw s!"unknown exception {s}"

def scriptLoop (n : Nat) (final : Except Exc Val) (j : Nat) (s : List String) :
    List String × Except Exc (Sum Val (Nat × Nat)) :=
  if j < n then (s, .ok (.inr (j, j + 1)))
  else match final with
    | .ok v => (s ++ ["end"], .ok (.inl v))
    | .error e => (s ++ ["end"], .error e)

def scriptAw (n : Nat) (catchIt : Bool) (final : Except Exc Val) (callErr : Option String) :
    Awaitable (List String) Exc Nat Val Nat where
  call s := match callErr with
    | some m => (s ++ ["call"], .error (.raised "LookupError" m))
    | none => (s ++ ["call"], .ok 0)
  step j x s :=
    if j = 0 then match x with
      | some e => (s, .error e)
      | none => scriptLoop n final 0 s
    else match x with
      | some e =>
        let s := s ++ ["caught " ++ e.className]
        if catchIt then scriptLoop n final j s else (s, .error e)
      | none => scriptLoop n final j s

def mixinCase (j : Json) : Except String Json := do
  let meth ← getStr j "meth"
  let sc ← field j "script"
  let n ← getNat sc "n"
  let catchIt ← getBool sc "catch"
  let fa ← (← field sc "final").getArr?
  let final ← match ← (fa.getD 0 .null).getStr? with
    | "ok" => do pure (Except.ok (← valOfJson (fa.getD 1 .null)))
    | _ => do pure (Except.error (Exc.raised "LookupError" (← (fa.getD 1 .null).getStr?)))
  let callErr ← match ← field sc "callErr" with
    | .null => pure none
    | m => do pure (some (← m.getStr?))
  let inputs ← (← (← field j "inputs").getArr?).toList.mapM fun x => match x with
    | .null => pure none
    | e => do pure (some (← excOfJson e))
  let A := scriptAw n catchIt final callErr
  let enc (ys : List Nat) (log : List String) (r : Option (Except Exc Val)) : Json :=
    Json.mkObj [("ok", Json.mkObj [("log", toJson log), ("ys", toJson ys),
      ("out", match r with | none => Json.null | some r => encOut r)])]
  match meth with
  | "aenter" =>
    let (ys, log, r) := drive (mixinAEnter A Val.none) .start inputs []
    return enc ys log r
  | "baenter" =>
    let (ys, log, r) := drive (barAEnter A) .start inputs []
    return enc ys log r
  | "aexit" =>
    let ra ← (← field j "rel").getArr?
    let rel : List String → List String × Except Exc Val ← match ← (ra.getD 0 .null).getStr? with
      | "ok" => do let v ← valOfJson (ra.getD 1 .null); pure fun s => (s ++ ["release"], .ok v)
      | "raise" => do
        let m ← (ra.getD 1 .null).getStr?
        pure fun s => (s ++ ["release"], .error (.raised "LookupError" m))
      | _ => pure fun s => (s, .ok .none)
    let (log, r) := mixinAExit rel Val.none (inputs.headD none) []
    return enc [] log (some r)
  | m => throw s!"unknown method {m}"

/-! ### The queue object on its own (`"fn": "qobj"`)

A queue of one of the three classes, of class `0` (that class), `1` (a subclass `MyQueue`) or
`2` (a subclass `FmtQueue` whose `_format` returns `'X' + super()._format()`), whose attributes
are set by hand: `maxsize` (an int `base * 10**pow`, a short str, `None`, an object whose `repr`
raises `LookupError('m')`, or an object whose `repr` runs a script of effects and returns `M`),
the items (ints; objects `R<n>` whose `repr` is `R<n>`; `B<n>` whose `repr` raises
`KeyError('r<n>')`; `M<n>` whose `repr` runs a script of effects on the queue, then returns
`M<n>`; all compare by `n`), the lengths of `_getters` and `_putters`, `_unfinished_tasks`,
`_is_shutdown`, and whether `_queue` was deleted. An effect appends a getter or a putter, pops a
getter, sets `_is_shutdown` or `_unfinished_tasks`, appends `R<k>` to `_queue` or deletes it
(when present), reassigns `q.__class__` to one of the three classes, or raises `KeyError('m<n>')`.
Then a list of calls, each logged: `_put(item)`, `_get()`, `str()`, `repr()` (the address
replaced by `0xadd`), `_format()`, `qsize()`, `empty()`; and the final attributes and class. The
items' `__lt__` counts its calls; the call numbered `raiseAt` raises `TypeError('cmp')` and the
one numbered `appendAt` first appends `R999` to `_queue`. -/

inductive QAct where
  | g | p | pg
  | sd (b : Bool)
  | u (v : Int)
  | q (n : Int)
  | dq
  | cls (j : Nat)
  | raise
  deriving Inhabited

/-- An item; `m` keeps its script's JSON for the final echo of `_queue`. -/
inductive DV where
  | int (i : Int)
  | r (n : Int)
  | b (n : Int)
  | m (n : Int) (acts : List QAct) (raw : Json)
  deriving Inhabited

def DV.key : DV → Int
  | .int i | .r i | .b i | .m i _ _ => i

inductive MV where
  | int (i : Int)
  | str (s : String)
  | none
  | boom
  | eff (acts : List QAct)

/-- The difftest's state: the queue object, its class, and the `__lt__` call counter. -/
structure QS where
  obj : QObj MV DV
  cls : Nat
  cnt : Nat

def qsMod (f : QObj MV DV → QObj MV DV) : SM QS Unit :=
  fun s => (.ok (), { s with obj := f s.obj })

def QAct.run (n : Int) : QAct → SM QS Unit
  | .g => qsMod fun o => { o with getters := o.getters ++ [0] }
  | .p => qsMod fun o => { o with putters := o.putters ++ [0] }
  | .pg => qsMod fun o => { o with getters := o.getters.drop 1 }
  | .sd b => qsMod fun o => { o with isShutdown := b }
  | .u v => qsMod fun o => { o with unfinished := v }
  | .q k => qsMod fun o => { o with queue := o.queue.map fun (c, xs) => (c, xs ++ [DV.r k]) }
  | .dq => qsMod fun o => { o with queue := none }
  | .cls j => fun s => (.ok (), { s with cls := j })
  | .raise => SM.lift (.error (.raised "KeyError" s!"'m{n}'"))

def runActs (n : Int) : List QAct → SM QS Unit
  | [] => pure ()
  | a :: as => do a.run n; runActs n as

def DV.repr : DV → SM QS (List Char)
  | .int i => SM.lift (fmtIntP i)
  | .r n => pure ("R" ++ toString n).toList
  | .b n => SM.lift (.error (.raised "KeyError" s!"'r{n}'"))
  | .m n acts _ => do runActs n acts; pure ("M" ++ toString n).toList

def MV.repr : MV → SM QS (List Char)
  | .int i => SM.lift (fmtIntP i)
  | .str s => pure ("'" ++ s ++ "'").toList
  | .none => pure "None".toList
  | .boom => SM.lift (.error (.raised "LookupError" "m"))
  | .eff acts => do runActs 0 acts; pure "M".toList

def bigOfJ (j : Json) : Except String Int := do
  let a ← j.getArr?
  return (← (a.getD 0 .null).getInt?) * 10 ^ (← (a.getD 1 .null).getNat?)

def QAct.ofJ (j : Json) : Except String QAct := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "g" => return .g
  | "p" => return .p
  | "pg" => return .pg
  | "sd" => return .sd (← (a.getD 1 .null).getBool?)
  | "u" => return .u (← bigOfJ (a.getD 1 .null))
  | "q" => return .q (← (a.getD 1 .null).getInt?)
  | "dq" => return .dq
  | "cls" => return .cls (← (a.getD 1 .null).getNat?)
  | "raise" => return .raise
  | s => throw s!"unknown act {s}"

def actsOfJ (j : Json) : Except String (List QAct) := do
  (← j.getArr?).toList.mapM QAct.ofJ

def DV.toJ : DV → Json
  | .int i => Json.arr #["int", toJson i]
  | .r n => Json.arr #["r", toJson n]
  | .b n => Json.arr #["b", toJson n]
  | .m n _ raw => Json.arr #["m", toJson n, raw]

def DV.ofJ (j : Json) : Except String DV := do
  let a ← j.getArr?
  let n ← (a.getD 1 .null).getInt?
  match ← (a.getD 0 .null).getStr? with
  | "int" => return .int n
  | "r" => return .r n
  | "b" => return .b n
  | "m" => return .m n (← actsOfJ (a.getD 2 .null)) (a.getD 2 .null)
  | s => throw s!"unknown item {s}"

def MV.ofJ (j : Json) : Except String MV := do
  let a ← j.getArr?
  match ← (a.getD 0 .null).getStr? with
  | "int" => return .int (← bigOfJ (a.getD 1 .null))
  | "str" => return .str (← (a.getD 1 .null).getStr?)
  | "none" => return .none
  | "boom" => return .boom
  | "eff" => return .eff (← actsOfJ (a.getD 1 .null))
  | s => throw s!"unknown maxsize {s}"

/-- The scripted `__lt__`: one call counter in the world's state. -/
def scriptLt (raiseAt appendAt : Option Nat) : PyLean.Accel.Heapq.Cmp Nat DV := fun a b =>
  ⟨fun w =>
    let c := w.st + 1
    if raiseAt = some c then (.error (.named "TypeError" "cmp"), { w with st := c })
    else
      let heap := if appendAt = some c then w.heap ++ [DV.r 999] else w.heap
      (.ok (decide (a.key < b.key)), { st := c, heap })⟩

def encPyE (e : PyExc) : Json := Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]
/-- The model renders these messages in full (the `~` marks only that they embed an object), so the
difftest compares the text after it. -/
def encExc (e : Exc) : Json :=
  Json.mkObj [("exc", toJson e.className), ("msg", toJson (if e.message.startsWith "~" then String.ofList (e.message.toList.drop 1) else e.message))]
def encStr (r : Except Exc (List Char)) : Json :=
  match r with
  | .ok s => Json.mkObj [("ok", toJson (String.ofList s))]
  | .error e => encExc e

def encCErr : PyLean.Accel.Heapq.CErr → Json
  | .py e => encPyE e
  | .crash w => Json.mkObj [("exc", "crash"), ("msg", toJson w)]

/-- `type(q).__name__` of the three classes. -/
def qName (k : QKind) : Nat → List Char
  | 0 => (match k with | .fifo => "Queue" | .lifo => "LifoQueue" | .prio => "PriorityQueue").toList
  | 1 => "MyQueue".toList
  | _ => "FmtQueue".toList

/-- `self._format` looked up on class `c`: `FmtQueue._format` is `'X' + super()._format()`. -/
def qFmtOf (c : Nat) : SM QS (List Char) :=
  if c = 2 then do let f ← qFormat (·.obj) MV.repr DV.repr; pure ("X".toList ++ f)
  else qFormat (·.obj) MV.repr DV.repr

def okNull : Json := Json.mkObj [("ok", Json.null)]

def setItems (s : QS) (xs : List DV) : QS :=
  { s with obj := { s.obj with queue := s.obj.queue.map fun (c, _) => (c, xs) } }

def qobjOp (k : QKind) (lt : PyLean.Accel.Heapq.Cmp Nat DV) (s : QS) (op : Json) :
    Except String (QS × Json) := do
  let a ← op.getArr?
  let tp := qName k s.cls
  match ← (a.getD 0 .null).getStr? with
  | "put" =>
    let x ← DV.ofJ (a.getD 1 .null)
    match s.obj.queue with
    | none => return (s, encExc (noQueueAttr tp))
    | some (_, xs) =>
      match k with
      | .fifo => return (setItems s (fifoPut xs x), okNull)
      | .lifo => return (setItems s (lifoPut xs x), okNull)
      | .prio =>
        match (prioPut lt x).run ⟨s.cnt, xs⟩ with
        | (.ok (), w) => return ({ setItems s w.heap with cnt := w.st }, okNull)
        | (.error e, w) => return ({ setItems s w.heap with cnt := w.st }, encCErr e)
  | "get" =>
    match s.obj.queue with
    | none => return (s, encExc (noQueueAttr tp))
    | some (_, xs) =>
      match k with
      | .fifo => match fifoGet xs with
        | .ok (x, r) => return (setItems s r, Json.mkObj [("ok", x.toJ)])
        | .error e => return (s, encExc e)
      | .lifo => match lifoGet xs with
        | .ok (x, r) => return (setItems s r, Json.mkObj [("ok", x.toJ)])
        | .error e => return (s, encExc e)
      | .prio =>
        match (prioGet lt).run ⟨s.cnt, xs⟩ with
        | (.ok x, w) => return ({ setItems s w.heap with cnt := w.st }, Json.mkObj [("ok", x.toJ)])
        | (.error e, w) => return ({ setItems s w.heap with cnt := w.st }, encCErr e)
  | "str" =>
    let (r, s) := qStr (·.cls) (qName k) qFmtOf s
    return (s, encStr r)
  | "repr" =>
    let (r, s) := qRepr (·.cls) (qName k) 0xadd qFmtOf s
    return (s, encStr r)
  | "format" =>
    -- `q._format()`: looked up on `type(q)`
    let (r, s) := (do let c ← SM.read (·.cls); qFmtOf c : SM QS (List Char)) s
    return (s, encStr r)
  | "qsize" => return (s, match qQsize tp s.obj with
      | .ok n => Json.mkObj [("ok", toJson n)]
      | .error e => encExc e)
  | "empty" => return (s, match qEmpty tp s.obj with
      | .ok b => Json.mkObj [("ok", toJson b)]
      | .error e => encExc e)
  | x => throw s!"unknown op {x}"

def bitLen (u : Int) : Nat := if u = 0 then 0 else Nat.log2 u.natAbs + 1

def qobjCase (j : Json) : Except String Json := do
  let k ← getKind (← getStr j "kind")
  let m ← MV.ofJ (← field j "maxsize")
  let items ← (← (← field j "items").getArr?).toList.mapM DV.ofJ
  let raiseAt ← (do let x ← getOptInt j "raiseAt"; pure (x.map Int.toNat))
  let appendAt ← (do let x ← getOptInt j "appendAt"; pure (x.map Int.toNat))
  let o0 : QObj MV DV := queueInit k m
  let o0 : QObj MV DV := { o0 with
    getters := List.replicate (← getNat j "getters") 0,
    putters := List.replicate (← getNat j "putters") 0,
    unfinished := ← bigOfJ (← field j "unfinished"),
    isShutdown := ← getBool j "shutdown",
    queue := if ← getBool j "noqueue" then none else o0.queue.map fun (c, _) => (c, items) }
  let lt := scriptLt raiseAt appendAt
  let ops := (← (← field j "ops").getArr?).toList
  let s0 : QS := ⟨o0, ← getNat j "cls", 0⟩
  let (s, log) ← ops.foldlM (fun (st : QS × List Json) op => do
    let (s, r) ← qobjOp k lt st.1 op
    pure (s, st.2 ++ [r])) (s0, [])
  let itemsJ := match s.obj.queue with
    | none => Json.null
    | some (_, xs) => Json.arr (xs.map DV.toJ).toArray
  let u := s.obj.unfinished
  return Json.mkObj [("ok", Json.mkObj [("log", Json.arr log.toArray), ("items", itemsJ),
    ("getters", toJson s.obj.getters.length), ("putters", toJson s.obj.putters.length),
    ("unfinished", Json.arr #[toJson (u % 1000003), toJson (bitLen u)]),
    ("shutdown", toJson s.obj.isShutdown), ("cls", toJson s.cls)])]

def handler : Handler := fun fn j =>
  match fn with
  | "run" => some (runCase j)
  | "barrier" => some (barrierCase j)
  | "mixin" => some (mixinCase j)
  | "qobj" => some (qobjCase j)
  | "step" => some (StepDiff.stepCase j)
  | _ => none

end PyLean.AsyncioLocks
