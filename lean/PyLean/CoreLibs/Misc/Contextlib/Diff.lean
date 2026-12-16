import PyLean.CoreLibs.Misc.Common
import PyLean.CoreLibs.Misc.Contextlib.Model
import PyLean.CoreLibs.Misc.Contextlib.Deco

/-!
`misc.ctx` cases. The concrete generator is a script of steps, run by `GS`; it follows CPython's
generator protocol (`gen_send_ex2`, `gen_throw`, `gen_close` in Objects/genobject.c): PEP 479
conversion, `close` ignoring `GeneratorExit` and `StopIteration`. Exit callbacks are scripts too.
Exceptions are compared by class, first argument, cause and context, to depth 3, and objects with a
role in the case by their label.
-/

namespace PyLean.CoreLibs.Misc.Contextlib

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Misc

def clsOf : String → Cls
  | "ValueError" => ["ValueError", "Exception", "BaseException"]
  | "KeyError" => ["KeyError", "LookupError", "Exception", "BaseException"]
  | "LookupError" => ["LookupError", "Exception", "BaseException"]
  | "RuntimeError" => clsRuntime
  | "MiscRt" => ["MiscRt", "RuntimeError", "Exception", "BaseException"]
  | "StopIteration" => clsStop
  | "StopAsyncIteration" => clsStopAsync
  | "GeneratorExit" => clsGenExit
  | "KeyboardInterrupt" => ["KeyboardInterrupt", "BaseException"]
  | "BadInit" => ["BadInit", "Exception", "BaseException"]
  | "ExceptionGroup" => clsEG
  | "BaseExceptionGroup" => clsBEG
  | "MiscEG" => ["MiscEG", "ExceptionGroup", "BaseExceptionGroup", "Exception", "BaseException"]
  | "MiscDerEG" => ["MiscDerEG", "ExceptionGroup", "BaseExceptionGroup", "Exception", "BaseException"]
  | "MiscBadEG" => ["MiscBadEG", "ExceptionGroup", "BaseExceptionGroup", "Exception", "BaseException"]
  | n => [n, "Exception", "BaseException"]

/-- `typ()`: class `BadInit` raises in `__init__`. -/
def instantiate {σ : Type} : Instantiate σ := fun s t =>
  match t with
  | "BadInit" :: _ =>
    let (s, e) := s.raiseNew (clsOf "ValueError") "init failed"
    (s, .error e)
  | _ =>
    let (h, e) := s.h.alloc { cls := t }
    ({ s with h := h }, .ok e)

/-- A generator body: what happens after each resumption. -/
inductive GStep where
  | yld (v : Int)
  | ret
  | raiseNew (c : String)
  | reraise
  deriving Repr, DecidableEq

structure GS where
  script : List GStep
  started : Bool
  finished : Bool
  /-- `sys.exception()` at the caller. -/
  handled : Option ExcId
  isAsync : Bool
  /-- `ag_closed` -/
  agClosed : Bool := false
  deriving Repr

/-- The mark for a traceback that a resumption extended. -/
def dirtyTb : Nat := 999999

def stopOf (a : Bool) : Cls := if a then clsStopAsync else clsStop

def finish (s : St GS) : St GS := { s with g := { s.g with finished := true } }

/-- The exception leaving a generator frame, after PEP 479 (`gen_send_ex2`). -/
def leaving (s : St GS) (e : ExcId) : St GS × ExcId :=
  let a := s.g.isAsync
  let pre := if a then "async generator raised " else "generator raised "
  let conv (n : String) : St GS × ExcId :=
    let (h, r) := s.h.alloc
      { cls := clsRuntime, msg := pre ++ n, context := some e, cause := some e }
    ({ s with h := h }, r)
  if s.h.isInst e "StopIteration" then conv "StopIteration"
  else if a && s.h.isInst e "StopAsyncIteration" then conv "StopAsyncIteration"
  else (s, e)

/-- Run the body from its resumption point. -/
def resume (s : St GS) (thrown handled : Option ExcId) : St GS × Res Int :=
  let ended (s : St GS) : St GS × Res Int :=
    let (h, e) := s.h.alloc { cls := stopOf s.g.isAsync }
    (finish { s with h := h }, .error e)
  match s.g.script with
  | [] => ended s
  | step :: rest =>
    let s := { s with g := { s.g with script := rest, started := true } }
    match step with
    | .yld v => (s, .ok v)
    | .ret => ended s
    | .raiseNew c =>
      let (s, e) := s.raiseNew (clsOf c) "gen" handled
      let (s, r) := leaving s e
      (finish s, .error r)
    | .reraise =>
      match thrown with
      | some t =>
        let s := { s with h := s.h.raiseCtx t handled }
        let (s, r) := leaving s t
        (finish s, .error r)
      | none =>
        let (s, e) := s.raiseNew clsRuntime "nothing" handled
        (finish s, .error e)

def gsNext (s : St GS) : St GS × Res Int :=
  if s.g.finished then
    let (h, e) := s.h.alloc { cls := stopOf s.g.isAsync }
    ({ s with h := h }, .error e)
  else
    let s' := { s with g := { s.g with started := true } }
    resume s' none s.g.handled

/-- `gen.throw`, and `agen.athrow`, `async_gen_athrow_send`: on a finished frame the awaitable just
ends, so `await agen.athrow(v)` returns `None`; on a closed one it raises `StopAsyncIteration`. -/
def gsThrow (s : St GS) (v : ExcId) : St GS × Res Int :=
  if s.g.finished && s.g.isAsync then (s, .ok 0)
  else if s.g.agClosed && s.g.isAsync then
    let (h, e) := s.h.alloc { cls := clsStopAsync }
    ({ s with h := h }, .error e)
  else
  let s := { s with h := s.h.setTb v (some dirtyTb) }
  if s.g.finished then (s, .error v)
  else if !s.g.started then
    -- The frame has not entered the body, so the PEP 479 handler does not cover it. A
    -- `StopIteration` leaving `athrow`'s `send` ends the await.
    let s := finish { s with h := s.h.raiseCtx v s.g.handled }
    if s.g.isAsync && s.h.isInst v "StopIteration" then (s, .ok 0)
    else if s.g.isAsync && (s.h.isInst v "StopAsyncIteration" || s.h.isInst v "GeneratorExit") then
      ({ s with g := { s.g with agClosed := true } }, .error v)
    else (s, .error v)
  else
    match resume s (some v) s.g.handled with
    | (s, .error e) =>
      if s.g.isAsync && (s.h.isInst e "StopAsyncIteration" || s.h.isInst e "GeneratorExit") then
        ({ s with g := { s.g with agClosed := true } }, .error e)
      else (s, .error e)
    | r => r

def gsClose (s : St GS) (handled : Option ExcId) : St GS × Res Unit :=
  if s.g.isAsync && s.g.agClosed && !s.g.finished then
    let (s, e) := s.raiseNew clsStopAsync "" handled
    (s, .error e)
  else
  let s := { s with g := { s.g with agClosed := s.g.isAsync } }
  if s.g.finished then (s, .ok ())
  else if !s.g.started then (finish s, .ok ())
  else
    let (h, ge) := s.h.alloc { cls := clsGenExit }
    let s := { s with h := h.raiseCtx ge handled }
    match resume s (some ge) handled with
    | (s, .ok _) =>
      let pre := if s.g.isAsync then "async generator" else "generator"
      let (s, e) := s.raiseNew clsRuntime (pre ++ " ignored GeneratorExit") handled
      (s, .error e)
    | (s, .error e) =>
      if s.h.isInst e (if s.g.isAsync then "StopAsyncIteration" else "StopIteration") ||
          s.h.isInst e "GeneratorExit" then (s, .ok ())
      else (s, .error e)

def gsOps : GenOps GS Int :=
  { next := gsNext, throw := gsThrow, close := gsClose, handled := fun s => s.g.handled }

def withHandled (s : St GS) (e : Option ExcId) : St GS := { s with g := { s.g with handled := e } }

def parseStep (j : Json) : Except String GStep := do
  match ← jStrAt j 0 with
  | "y" => return .yld (← jIntAt j 1)
  | "ret" => return .ret
  | "raise" => return .raiseNew (← jStrAt j 1)
  | "reraise" => return .reraise
  | o => throw s!"bad step {o}"

/-- Exception description; `labels` gives objects with a role in the case. -/
def desc (labels : List (ExcId × String)) (h : Heap) : Nat → Option ExcId → Json
  | _, none => Json.null
  | 0, some _ => jStr "..."
  | d + 1, some e =>
    match labels.lookup e with
    | some l => jStr l
    | none =>
      let o := h.get e
      Json.arr #[jStr (o.cls.headD ""), jStr o.msg, desc labels h d o.cause, desc labels h d o.context]

def encRes {α : Type} (labels : List (ExcId × String)) (h : Heap) (enc : α → Json) : Res α → Json
  | .ok v => Json.arr #["ok", enc v]
  | .error e => Json.arr #["exc", desc labels h 3 (some e)]

def cfgOf (a : Bool) : Cfg := if a then asyncCfg else syncCfg
def nameOf (a : Bool) : String :=
  if a then "_AsyncGeneratorContextManager" else "_GeneratorContextManager"

def enterOf (a : Bool) (self : GCM) (s : St GS) : GCM × St GS × Res Int :=
  if a then agcmEnter gsOps self s else gcmEnter syncCfg gsOps (nameOf false) self s

def exitOf (a : Bool) (s : St GS) (typ : Option Cls) (value : Option ExcId) (tb : Option Nat) :
    St GS × Res Bool :=
  if a then agcmExit gsOps instantiate s typ value tb
  else gcmExit syncCfg gsOps instantiate s typ value tb

def gcmCM (a : Bool) (self : GCM) : CM GS Int where
  enter := fun s =>
    let (_, s, r) := enterOf a self s
    (s, r)
  exit := fun s e =>
    let s := withHandled s e
    let (s, r) := match e with
      | none => exitOf a s none none none
      | some v => exitOf a s (some (s.h.get v).cls) (some v) (s.h.get v).tb
    (withHandled s none, r)

def initGS (script : List GStep) (a : Bool) : St GS :=
  { h := [], g := { script, started := false, finished := false, handled := none, isAsync := a } }

def runGcm (j : Json) : Except String Json := do
  let a ← getBool j "async"
  let script ← (← jArr (← field j "script")).mapM parseStep
  let mut s := initGS script a
  let mut self : GCM := { live := true }
  let mut out : Array Json := #[]
  let mut labels : List (ExcId × String) := []
  let mut vals : List (ExcId × Option Nat) := []
  for op in (← jArr (← field j "ops")) do
    match ← jStrAt op 0 with
    | "enter" =>
      let (g, s', r) := enterOf a self s
      self := g
      s := s'
      out := out.push (encRes labels s.h jInt r)
    | "exit_none" =>
      let (s', r) := exitOf a s none none none
      s := s'
      out := out.push (encRes labels s.h jBool r)
    | "exit_inst" =>
      let c := clsOf (← jStrAt op 1)
      let tb : Option Nat := if (← jBoolAt op 2) then some 7 else none
      let (h, v) := s.h.alloc { cls := c, msg := "body" }
      s := { s with h := h }
      labels := labels ++ [(v, "value")]
      vals := vals ++ [(v, tb)]
      let (s', r) := exitOf a s (some c) (some v) tb
      s := s'
      out := out.push (encRes labels s.h jBool r)
      out := out.push (jBool ((s.h.get v).tb == tb))
    | "exit_type" =>
      let (s', r) := exitOf a s (some (clsOf (← jStrAt op 1))) none none
      s := s'
      out := out.push (encRes labels s.h jBool r)
    | "recreate" =>
      let init : St GS → St GS × Res (GCM × Option String) := fun s => (s, .ok ({ live := true }, none))
      let (s', r) := gcmRecreate (nameOf a) self init none s
      s := s'
      out := out.push (encRes labels s.h (fun _ => jStr "new") r)
    | o => throw s!"bad op {o}"
  return Json.mkObj [("ok", Json.arr (out.push (jBool s.g.finished)))]

/-- `with cm: body`. `body = none` runs to the end; `some c` raises a new `c("body")`. -/
def bodyOf (b : Option String) (_ : Int) (s : St GS) : St GS × Res Int :=
  match b with
  | none => (s, .ok 1)
  | some c =>
    let (s, e) := s.raiseNew (clsOf c) "body"
    (s, .error e)

def jBody (j : Json) : Except String (Option String) :=
  match j with
  | .null => .ok none
  | v => some <$> v.getStr?

def runWith (j : Json) : Except String Json := do
  let a ← getBool j "async"
  let script ← (← jArr (← field j "script")).mapM parseStep
  let body ← jBody (← field j "body")
  let (s, r) := withStmt (gcmCM a { live := true }) (bodyOf body) (initGS script a)
  let (s, r) := if a then coBoundary s r else (s, r)
  return Json.mkObj [("ok", Json.arr #[encRes [] s.h (jOpt jInt) r, jBool s.g.finished])]

/-- Two calls of a function decorated with a generator context manager. `recreate` makes a new
generator from `func` each time. -/
def runDeco (j : Json) : Except String Json := do
  let a ← getBool j "async"
  let script ← (← jArr (← field j "script")).mapM parseStep
  let body ← jBody (← field j "body")
  let call (s : St GS) : St GS × Res (Option Int) :=
    let s := { s with g := (initGS script a).g }
    ContextDecorator.call
      (gcmRecreate (nameOf a) { live := true }
        (fun s => (s, .ok (({ live := true } : GCM), (none : Option String)))) none)
      (fun c => gcmCM a c.1)
      (fun s =>
        let (s, r) := bodyOf body 0 s
        if a then coBoundary s r else (s, r)) s
  let (s, r1) := call (initGS script a)
  let j1 := encRes [] s.h (jOpt jInt) r1
  let (s, r2) := call s
  return Json.mkObj [("ok", Json.arr #[j1, encRes [] s.h (jOpt jInt) r2])]

/-- `_GeneratorContextManager(func, (), {})` and the async class, built directly. `func` raises at
the call, or returns a generator; its `__doc__` is a string, `None`, or a property raising
`AttributeError` or `ValueError`. -/
def runInit (j : Json) : Except String Json := do
  let a ← getBool j "async"
  let fk ← getStr j "func"
  let call : St Unit → St Unit × Res Unit := fun s =>
    if fk == "raise" then
      let (s, e) := s.raiseNew (clsOf "ValueError") "call"
      (s, .error e)
    else (s, .ok ())
  let getDoc : St Unit → St Unit × Res (Option String) := fun s =>
    match fk with
    | "docattr" =>
      let (s, e) := s.raiseNew clsAttr "doc"
      (s, .error e)
    | "docval" =>
      let (s, e) := s.raiseNew (clsOf "ValueError") "doc"
      (s, .error e)
    | "nodoc" => (s, .ok none)
    | _ => (s, .ok (some "D"))
  let cdoc : Option String :=
    some (if a then "Helper for @asynccontextmanager decorator." else "Helper for @contextmanager decorator.")
  let (s, r) := contextmanagerCall call getDoc cdoc { h := [], g := () }
  return Json.mkObj [("ok", encRes [] s.h (fun (x : GCM × Option String) => jOpt jStr x.2) r)]

/-- A raw step of an object used as `gen` that is no async generator: `__anext__`, `athrow` and
`aclose` either return an awaitable that gives a value, or raise at the call. -/
inductive RStep where
  | val (v : Int)
  | stop
  | stopA
  | raiseNew (c : String)
  | reraise
  deriving Repr, DecidableEq

def parseRStep (j : Json) : Except String RStep := do
  match ← jStrAt j 0 with
  | "val" => return .val (← jIntAt j 1)
  | "stop" => return .stop
  | "stopa" => return .stopA
  | "raise" => return .raiseNew (← jStrAt j 1)
  | "reraise" => return .reraise
  | o => throw s!"bad raw step {o}"

def rawDo (s : St (List RStep)) (thrown handled : Option ExcId) : St (List RStep) × Res Int :=
  let (step, rest) := match s.g with
    | [] => (RStep.stopA, [])
    | x :: xs => (x, xs)
  let s := { s with g := rest }
  match step with
  | .val v => (s, .ok v)
  | .stop =>
    let (s, e) := s.raiseNew clsStop "" handled
    (s, .error e)
  | .stopA =>
    let (s, e) := s.raiseNew clsStopAsync "" handled
    (s, .error e)
  | .raiseNew c =>
    let (s, e) := s.raiseNew (clsOf c) "raw" handled
    (s, .error e)
  | .reraise =>
    match thrown with
    | some t => ({ s with h := s.h.raiseCtx t handled }, .error t)
    | none =>
      let (s, e) := s.raiseNew clsRuntime "raw" handled
      (s, .error e)

def rawOps : GenOps (List RStep) Int :=
  { next := fun s => rawDo s none none
    throw := fun s v => rawDo s (some v) none
    close := fun s hd =>
      match rawDo s none hd with
      | (s, .ok _) => (s, .ok ())
      | (s, .error e) => (s, .error e)
    handled := fun _ => none }

def runAgRaw (j : Json) : Except String Json := do
  let steps ← (← jArr (← field j "steps")).mapM parseRStep
  let mut s : St (List RStep) := { h := [], g := steps }
  let mut self : GCM := { live := true }
  let mut out : Array Json := #[]
  let mut labels : List (ExcId × String) := []
  for op in (← jArr (← field j "ops")) do
    match ← jStrAt op 0 with
    | "enter" =>
      let (g, s', r) := agcmEnter rawOps self s
      self := g
      s := s'
      out := out.push (encRes labels s.h jInt r)
    | "exit_none" =>
      let (s', r) := agcmExit rawOps instantiate s none none none
      s := s'
      out := out.push (encRes labels s.h jBool r)
    | "exit_inst" =>
      let c := clsOf (← jStrAt op 1)
      let (h, v) := s.h.alloc { cls := c, msg := "body" }
      s := { s with h := h }
      labels := labels ++ [(v, "value")]
      let (s', r) := agcmExit rawOps instantiate s (some c) (some v) none
      s := s'
      out := out.push (encRes labels s.h jBool r)
    | "exit_type" =>
      let (s', r) := agcmExit rawOps instantiate s (some (clsOf (← jStrAt op 1))) none none
      s := s'
      out := out.push (encRes labels s.h jBool r)
    | o => throw s!"bad op {o}"
  return Json.mkObj [("ok", Json.arr out)]

/-! ### `suppress` -/

partial def buildTree (j : Json) (h : Heap) : Except String (Heap × ExcId) := do
  match ← jStrAt j 0 with
  | "leaf" =>
    let (h, e) := h.alloc { cls := clsOf (← jStrAt j 1), msg := "leaf" }
    return (h, e)
  | "group" =>
    let cls := clsOf (← jStrAt j 1)
    let mut hp := h
    let mut ids : List ExcId := []
    for c in (← jArr (← jGetI j 2)) do
      let (h', e) ← buildTree c hp
      hp := h'
      ids := ids ++ [e]
    let cls := if cls == clsBEG then deriveCls hp ids else cls
    let (h'', e) := hp.alloc { cls, msg := "g", children := some ids }
    return (h'', e)
  | o => throw s!"bad tree {o}"

partial def treeJson (h : Heap) (orig : List (ExcId × String)) (e : ExcId) : Json :=
  match orig.lookup e with
  | some l => jStr l
  | none =>
    let o := h.get e
    match o.children with
    | none => Json.arr #[jStr (o.cls.headD ""), jStr o.msg]
    | some cs =>
      Json.arr #[jStr (o.cls.headD ""), jStr o.msg, Json.arr (cs.map (treeJson h orig)).toArray]

/-- The classes and objects a `suppress` case can be given. `MiscAbc` is an ABC with `ValueError`
registered, `MiscAbcExc` an exception class with metaclass `ABCMeta` and `KeyError` registered,
`tuple` is `(ValueError, KeyError)`, `three` the int `3`. -/
def supItem (handled : Option ExcId) (n : String) : SupItem Unit :=
  let hook (test : Cls → Bool) (exc : Option Cls) : SupItem Unit :=
    .hook (fun d s => match d with
      | .cls c => (s, .ok (test c))
      | .other =>
        let (s, e) := s.raiseNew clsType "issubclass() arg 1 must be a class" handled
        (s, .error e)) exc
  match n with
  | "MiscAbc" => hook (fun c => c.contains "ValueError" || c.contains "MiscAbc") none
  | "MiscAbcExc" => hook (fun c => c.contains "KeyError" || c.contains "MiscAbcExc")
      (some ["MiscAbcExc", "Exception", "BaseException"])
  | "tuple" => hook (fun c => c.contains "ValueError" || c.contains "KeyError") none
  | "three" => .other
  | c => .cls (clsOf c)

/-- `derive` of the group classes of the cases: `MiscDerEG` makes a `MiscDerEG("d:" + message)`,
`MiscBadEG` returns the int `5`, the others are the builtin. -/
def caseDerive : Derive Unit := fun orig excs s =>
  match (s.h.get orig).cls.head? with
  | some "MiscDerEG" =>
    let (h, e) := s.h.alloc
      { cls := clsOf "MiscDerEG", msg := "d:" ++ (s.h.get orig).msg, children := some excs }
    ({ s with h := h }, .ok e)
  | some "MiscBadEG" =>
    let (h, e) := s.h.alloc { cls := ["int", "object"] }
    ({ s with h := h }, .ok e)
  | _ => builtinDerive orig excs s

def runSuppress (j : Json) : Except String Json := do
  let cs ← (← jArr (← field j "classes")).mapM (fun x => x.getStr?)
  let (h, e) ← buildTree (← field j "tree") []
  let leafLabels : List (ExcId × String) := [(e, "orig")]
  let s : St Unit := { h, g := () }
  let handled : Option ExcId := if (← getBool j "with") then some e else none
  let items := cs.map (supItem handled)
  let exctype : Option Derived := match (← getStr j "exctype") with
    | "none" => none
    | "int" => some .other
    | _ => some (.cls (h.get e).cls)
  let excinst : Option ExcId := if (← getBool j "noinst") then none else some e
  match suppressExit items caseDerive s handled exctype excinst with
  | .error err => throw s!"model error {err.className}"
  | .ok (s, .ok v) => return Json.mkObj [("ok", Json.arr #["ok", jOpt jBool v])]
  | .ok (s, .error x) =>
    let ctx := (s.h.get x).context
    return Json.mkObj [("ok", Json.arr #["exc", treeJson s.h leafLabels x,
      jOpt (fun c => treeJson s.h leafLabels c) ctx, jBool (x == e)])]

/-! ### `ExitStack` and `AsyncExitStack` -/

inductive Beh where
  | ret (b : Bool)
  | raiseNew (c : String)
  | reraise
  | pushCb (b : Beh) (id : Nat)
  /-- `StopIteration("cb")` -/
  | stop
  /-- the behaviour of a plain function used where an awaitable is expected: it raises at the
  call, so no frame of its own turns a `StopIteration` into `RuntimeError` -/
  | plain (b : Beh)
  deriving Repr, DecidableEq, Inhabited

/-- The world of a stack case. -/
structure SW where
  log : List Json
  frame : Option ExcId
  labels : List (ExcId × String)

abbrev XF := Nat × Beh

def behRun : Beh → Xs SW XF XF Unit → Option ExcId → Xs SW XF XF Unit × Res Bool
  | .plain b, x, d => behRun b x d
  | .stop, x, _ =>
    let (s, e) := x.1.raiseNew clsStop "cb" x.1.g.frame
    ((s, x.2), .error e)
  | bh, x, d =>
  match bh with
  | .ret b => (x, .ok b)
  | .raiseNew c =>
    let (s, e) := x.1.raiseNew (clsOf c) "cb" x.1.g.frame
    ((s, x.2), .error e)
  | .reraise =>
    match d with
    | some e => (({ x.1 with h := x.1.h.raiseCtx e x.1.g.frame }, x.2), .error e)
    | none =>
      let (s, e) := x.1.raiseNew clsRuntime "nothing" x.1.g.frame
      ((s, x.2), .error e)
  | .pushCb b i => ((x.1, (true, .raw (i, b)) :: x.2), .ok false)
  | _ => (x, .ok false)

def stackLog (x : Xs SW XF XF Unit) (i : Nat) (d : Option ExcId) (tag : String) : Xs SW XF XF Unit :=
  let w := x.1.g
  let e := desc w.labels x.1.h 1 d
  ({ x.1 with g := { w with log := w.log ++ [Json.arr #[toJson i, jStr tag, e]] } }, x.2)

/-- An `async def` callback's frame converts `StopIteration`. -/
def behBoundary (tag : String) (b : Beh) (r : Xs SW XF XF Unit × Res Bool) :
    Xs SW XF XF Unit × Res Bool :=
  let plain := match b with
    | .plain _ => true
    | _ => false
  if tag == "a" && !plain then
    let (s, res) := coBoundary r.1.1 r.2
    ((s, r.1.2), res)
  else r

def mkCalls (tag : String) : Calls SW XF XF Unit where
  raw := fun f x d => behBoundary tag f.2 (behRun f.2 (stackLog x f.1 d tag) d)
  bound := fun m _ x d => behBoundary tag m.2 (behRun m.2 (stackLog x m.1 d tag) d)
  wrapped := fun f _ x =>
    match behBoundary tag f.2 (behRun f.2 (stackLog x f.1 none tag) none) with
    | (x, .error e) => (x, .error e)
    | (x, .ok _) => (x, .ok ())

def parseBeh : Nat → Json → Except String Beh
  | 0, _ => .error "too deep"
  | d + 1, j => do
    match ← jStrAt j 0 with
    | "ret" => return .ret (← jBoolAt j 1)
    | "raise" => return .raiseNew (← jStrAt j 1)
    | "reraise" => return .reraise
    | "stop" => return .stop
    | "plain" => return .plain (← parseBeh d (← jGetI j 1))
    | "pushcb" => return .pushCb (← parseBeh d (← jGetI j 1)) (← jNatAt j 2)
    | o => throw s!"bad beh {o}"

def fixFuel (h : Heap) : Nat := h.length + 1

def runStack (j : Json) : Except String Json := do
  let a ← getBool j "async"
  let mut x : Xs SW XF XF Unit := ({ h := [], g := { log := [], frame := none, labels := [] } }, [])
  let mut out : Array Json := #[]
  for op in (← jArr (← field j "ops")) do
    let beh (i : Nat) : Except String XF := do
      return (← jNatAt op 1, ← parseBeh 4 (← jGetI op i))
    match ← jStrAt op 0 with
    | "push_fn" =>
      let f ← beh 2
      let (ret, r) := if ← jBoolAt op 3
        then pushAsyncExit (fun _ => none) id x.2 f
        else push (fun _ => none) id x.2 f
      x := (x.1, ret)
      out := out.push (Json.arr #[toJson f.1, jBool (match r with | .ok o => o == f | .error _ => false)])
    | "push_cm" =>
      let f ← beh 2
      let look : ExitLookup XF XF Unit := fun o => some (.get (.ok (.bound o o)))
      let (ret, r) := if ← jBoolAt op 3
        then pushAsyncExit look id x.2 f
        else push look id x.2 f
      x := (x.1, ret)
      out := out.push (Json.arr #[toJson f.1, jBool (match r with | .ok o => o == f | .error _ => false)])
    | "push_static" =>
      let f ← beh 2
      let kind ← jStrAt op 4
      let look : ExitLookup XF XF Unit := fun o =>
        some (match kind with
          | "class" => .isClass (.raw o)
          | "noget" => .noGet (.raw o)
          | _ => .get (.ok (.raw o)))
      let (ret, r) := if ← jBoolAt op 3
        then pushAsyncExit look id x.2 f
        else push look id x.2 f
      x := (x.1, ret)
      out := out.push (Json.arr #[toJson f.1, jBool (match r with | .ok o => o == f | .error _ => false)])
    | "push_descfail" =>
      let (s, e) := x.1.raiseNew (clsOf "ValueError") "descr"
      let isAsync ← jBoolAt op 1
      let look : ExitLookup XF XF Unit := fun _ => some (.get (.error e))
      let (st, r) := if isAsync then pushAsyncExit look id x.2 (0, .ret false) else push look id x.2 (0, .ret false)
      x := (s, st)
      out := out.push (encRes x.1.g.labels x.1.h (fun _ => Json.null) r)
    | "callback" =>
      let f ← beh 2
      let (st, ret) := if ← jBoolAt op 3 then pushAsyncCallback x.2 f () else callback x.2 f ()
      x := (x.1, st)
      out := out.push (Json.arr #[toJson f.1, jBool (ret == f)])
    | "enter_ctx" =>
      let f ← beh 2
      let en : Int ← jIntAt op 3
      let en2 ← jStrAt op 4
      let isAsync ← jBoolAt op 5
      let m : XF → Option (Descr (Xs SW XF XF Unit → Xs SW XF XF Unit × Res Int)) := fun _ =>
        some (.get (.ok (fun x =>
          if en2 == "fail" then
            let (s, e) := x.1.raiseNew (clsOf "ValueError") "enter"
            ((s, x.2), .error e)
          else if en2 == "stop" then
            let (s, e) := x.1.raiseNew clsStop "enter"
            ((s, x.2), .error e)
          else (x, .ok en))))
      let (x', r) := if isAsync
        then aenterContext m (fun o => some (.get (.ok (.bound o o)))) "" none x f
        else enterContext m (fun o => some (.get (.ok (.bound o o)))) "" true none x f
      x := x'
      out := out.push (encRes x.1.g.labels x.1.h jInt r)
    | "enter_bad" =>
      let isAsync ← jBoolAt op 1
      let kind ← jStrAt op 2
      let inExc ← jBoolAt op 3
      let tail := if isAsync then "asynchronous context manager protocol" else "context manager protocol"
      let msg := s!"'__main__.{if kind == "noexit" then "MiscNoExit" else "MiscNoCM"}' object does not support the {tail}"
      let body : Xs SW XF XF Unit → Xs SW XF XF Unit × Res Int := fun x => (x, .ok 0)
      -- inside `except KeyError:` for a `KeyError("handled")`
      let (x0, handled) : Xs SW XF XF Unit × Option ExcId :=
        if inExc then
          let (h, e) := x.1.h.alloc { cls := clsOf "KeyError", msg := "handled" }
          (({ x.1 with h := h }, x.2), some e)
        else (x, none)
      let (x', r) ← match kind with
        | "none" => pure (enterContext (fun _ => none) (fun _ => none) msg true handled x0 ((0, .ret false) : XF))
        | "noexit" => pure (enterContext (fun _ => some (.noGet body)) (fun _ => none) msg true handled x0 ((0, .ret false) : XF))
        | "enterfail" =>
          let (s, e) := x0.1.raiseNew (clsOf "ValueError") "descr" handled
          let y : Xs SW XF XF Unit := (s, x0.2)
          pure (enterContext (fun _ => some (.get (.error e))) (fun _ => none) msg true handled y ((0, .ret false) : XF))
        | _ =>
          let (s, e) := x0.1.raiseNew (clsOf "ValueError") "descr" handled
          let y : Xs SW XF XF Unit := (s, x0.2)
          pure (enterContext (fun _ => some (.noGet body)) (fun _ => some (.get (.error e))) msg true handled y ((0, .ret false) : XF))
      let (s', r) := if isAsync then coBoundary x'.1 r else (x'.1, r)
      let x' := (s', x'.2)
      x := x'
      out := out.push (encRes x.1.g.labels x.1.h jInt r)
    | "pop_all" =>
      let fails ← jBoolAt op 1
      let mk : St SW → St SW × Res Unit := fun s =>
        if fails then
          let (s, e) := s.raiseNew (clsOf "ValueError") "init"
          (s, .error e)
        else (s, .ok ())
      let (s', kept, r) := popAll mk x.1 x.2
      match r with
      | .ok (_, new) =>
        out := out.push (toJson kept.length)
        x := (s', new)
      | .error e =>
        out := out.push (Json.arr #[encRes x.1.g.labels s'.h jUnit (.error e), toJson kept.length])
        x := (s', kept)
    | "exit" =>
      let excSpec ← jGetI op 1
      let frame ← jBoolAt op 2
      let mut exc : Option ExcId := none
      match excSpec with
      | .null => pure ()
      | v =>
        let cn ← v.getStr?
        let (h, e) := x.1.h.alloc { cls := clsOf cn, msg := "body" }
        exc := some e
        x := ({ x.1 with h := h, g := { x.1.g with labels := x.1.g.labels ++ [(e, "value")] } }, x.2)
      let f : Option ExcId := if frame then exc else none
      x := ({ x.1 with g := { x.1.g with frame := f } }, x.2)
      let c := mkCalls "s"
      let ac := mkCalls "a"
      let r : Py (Xs SW XF XF Unit × Res Bool) :=
        if a then aexit c ac 64 (fixFuel x.1.h + 40) x exc f
        else exit c 64 (fixFuel x.1.h + 40) x exc f
      match r with
      | .error e => throw s!"model error {e.className}"
      | .ok (x', res) =>
        x := ({ x'.1 with g := { x'.1.g with frame := none } }, x'.2)
        out := out.push (encRes x.1.g.labels x.1.h jBool res)
    | "close" =>
      let c := mkCalls "s"
      let ac := mkCalls "a"
      let r : Py (Xs SW XF XF Unit × Res Unit) :=
        if a then aclose c ac 64 (fixFuel x.1.h + 40) x none
        else close c 64 (fixFuel x.1.h + 40) x none
      match r with
      | .error e => throw s!"model error {e.className}"
      | .ok (x', res) =>
        x := x'
        out := out.push (encRes x.1.g.labels x.1.h jUnit res)
    | o => throw s!"bad op {o}"
  return Json.mkObj [("ok", Json.arr #[Json.arr out, Json.arr x.1.g.log.toArray, toJson x.2.length])]

/-! ### Small context managers -/

instance : Inhabited (Redirect Int) := ⟨Redirect.init 0⟩
instance : Inhabited (Chdir String) := ⟨Chdir.init ""⟩

def runRedirect (j : Json) : Except String Json := do
  let mut rs : Array (Redirect Int) := #[Redirect.init 1, Redirect.init 2]
  let mut cur : Option Int := some 0
  let mut out : Array Json := #[]
  for op in (← jArr (← field j "ops")) do
    let i ← jNatAt op 1
    let r := rs[i]!
    match ← jStrAt op 0 with
    | "enter" =>
      let got : Except String Int := match cur with
        | some c => .ok c
        | none => .error "module 'sys' has no attribute 'stdout'"
      let (r', res) := r.enter got
      rs := rs.set! i r'
      match res with
      | .ok (c, v) =>
        cur := some c
        out := out.push (jInt v)
      | .error m => out := out.push (Json.arr #["exc", "AttributeError", jStr m])
    | "exit" =>
      match r.exit with
      | none => out := out.push (Json.arr #["exc", "IndexError", jStr popEmpty])
      | some (r', c) =>
        rs := rs.set! i r'
        cur := some c
        out := out.push (jInt c)
    | "del" =>
      cur := none
      out := out.push Json.null
    | o => throw s!"bad op {o}"
    out := out.push (Json.arr #[jInt (cur.getD (-1)), jList jInt rs[0]!.oldTargets,
      jList jInt rs[1]!.oldTargets])
  return Json.mkObj [("ok", Json.arr out)]

def fsChdir (p _cwd : String) : Except String String :=
  if p == "/nonexistent" then .error s!"[Errno 2] No such file or directory: '{p}'"
  else if p == "." then .ok _cwd
  else .ok p

/-- `os.getcwd()`; `<gone>` is a removed directory. -/
def fsGetcwd (cwd : String) : Except String String :=
  if cwd == "<gone>" then .error "[Errno 2] No such file or directory" else .ok cwd

def runChdir (j : Json) : Except String Json := do
  let paths ← (← jArr (← field j "paths")).mapM (fun x => x.getStr?)
  let mut cs : Array (Chdir String) := (paths.map Chdir.init).toArray
  let mut cur : String := "/"
  let mut out : Array Json := #[]
  for op in (← jArr (← field j "ops")) do
    let i ← jNatAt op 1
    let c := cs[i]!
    match ← jStrAt op 0 with
    | "enter" =>
      let (c', cwd, r) := c.enter fsChdir (fsGetcwd cur) cur
      cs := cs.set! i c'
      cur := cwd
      out := out.push (match r with
        | .ok () => Json.arr #["ok", Json.null]
        | .error m => Json.arr #["exc", "FileNotFoundError", jStr m])
    | "exit" =>
      match c.exit fsChdir cur with
      | none => out := out.push (Json.arr #["exc", "IndexError", jStr popEmpty])
      | some (c', cwd, r) =>
        cs := cs.set! i c'
        cur := cwd
        out := out.push (match r with
          | .ok () => Json.arr #["ok", Json.null]
          | .error m => Json.arr #["exc", "FileNotFoundError", jStr m])
    | "gone" =>
      cur := "<gone>"
      out := out.push Json.null
    | o => throw s!"bad op {o}"
    out := out.push (jStr cur)
  return Json.mkObj [("ok", Json.arr out)]

def runHook (j : Json) : Except String Json := do
  let parseD (d : Json) : Except String (List (String × Bool)) := do
    (← jArr d).mapM (fun kv => do return ((← jStrAt kv 0), (← jBoolAt kv 1)))
  let mro : MroDicts ← (← jArr (← field j "mro")).mapM parseD
  let a ← getBool j "async"
  let exact ← getBool j "exact"
  let ms := if a then ["__aenter__", "__aexit__"] else ["__enter__", "__exit__"]
  return Json.mkObj [("ok", jOpt jBool (subclasshook exact ms mro))]

def runClosing (j : Json) : Except String Json := do
  let failClose ← getBool j "fail"
  let body ← jBody (← field j "body")
  let closeF (handled : Option ExcId) (s : St Nat) : St Nat × Res Unit :=
    let s := { s with g := s.g + 1 }
    if failClose then
      let (s, e) := s.raiseNew (clsOf "ValueError") "close" handled
      (s, .error e)
    else (s, .ok ())
  let cm : CM Nat Int :=
    { enter := fun s => (s, .ok (closingEnter (5 : Int)))
      exit := fun s e => closingExit (closeF e) s }
  let bodyF (_ : Int) (s : St Nat) : St Nat × Res Int :=
    match body with
    | none => (s, .ok 1)
    | some c =>
      let (s, e) := s.raiseNew (clsOf c) "body"
      (s, .error e)
  let (s, r) := withStmt cm bodyF { h := [], g := 0 }
  return Json.mkObj [("ok", Json.arr #[encRes [] s.h (jOpt jInt) r, toJson s.g])]

def runAclosing (j : Json) : Except String Json := do
  let kind ← getStr j "aclose"
  let body ← jBody (← field j "body")
  let acloseF (handled : Option ExcId) (s : St Nat) : St Nat × Res Unit :=
    let s := { s with g := s.g + 1 }
    match kind with
    | "raise" =>
      let (s, e) := s.raiseNew (clsOf "ValueError") "close" handled
      (s, .error e)
    | "stop" =>
      let (s, e) := s.raiseNew clsStop "" handled
      (s, .error e)
    | _ => (s, .ok ())
  let cm : CM Nat Int :=
    { enter := fun s => (s, .ok (closingEnter (5 : Int)))
      exit := fun s e => aclosingExit (acloseF e) s }
  let bodyF (_ : Int) (s : St Nat) : St Nat × Res Int :=
    match body with
    | none => (s, .ok 1)
    | some c =>
      let (s, e) := s.raiseNew (clsOf c) "body"
      (s, .error e)
  let (s, r) := withStmt cm bodyF { h := [], g := 0 }
  let (s, r) := coBoundary s r
  return Json.mkObj [("ok", Json.arr #[encRes [] s.h (jOpt jInt) r, toJson s.g])]

def runNull (j : Json) : Except String Json := do
  let v ← getInt j "v"
  let body ← jBody (← field j "body")
  let cm : CM Unit Int :=
    { enter := fun s => (s, .ok (nullEnter v))
      exit := fun s e => (s, .ok (nullExit e)) }
  let bodyF (x : Int) (s : St Unit) : St Unit × Res Int :=
    match body with
    | none => (s, .ok x)
    | some c =>
      let (s, e) := s.raiseNew (clsOf c) "body"
      (s, .error e)
  let (s, r) := withStmt cm bodyF { h := [], g := () }
  return Json.mkObj [("ok", encRes [] s.h (jOpt jInt) r)]

/-! ### `@wraps(func)` -/

/-- The values of a `wraps` case: strings, ints, `None`, tuples by length, a list, a function, the
decorated object itself, and `functools.Placeholder`. -/
inductive WV where
  | s (x : String)
  | i (n : Int)
  | none
  | t (n : Nat)
  | l
  | fn
  | self
  | ph
  deriving Repr, DecidableEq, Inhabited

def wvOps : ValOps WV where
  isStr := fun | .s _ => true | _ => false
  isTuple := fun | .t _ => true | _ => false
  isNone := fun | .none => true | _ => false
  callable := fun | .fn => true | .self => true | _ => false
  isPlaceholder := fun | .ph => true | _ => false
  ofStr := .s
  none := .none
  unit := .t 0

def parseWV (j : Json) : Except String WV := do
  match ← jStrAt j 0 with
  | "s" => return .s (← jStrAt j 1)
  | "i" => return .i (← jIntAt j 1)
  | "none" => return .none
  | "t" => return .t (← jNatAt j 1)
  | "l" => return .l
  | "fn" => return .fn
  | o => throw s!"bad value {o}"

def encWV : WV → Json
  | .s x => Json.arr #[jStr "s", jStr x]
  | .i n => Json.arr #[jStr "i", jInt n]
  | .none => Json.arr #[jStr "none"]
  | .t n => Json.arr #[jStr "t", toJson n]
  | .l => Json.arr #[jStr "l"]
  | .fn => Json.arr #[jStr "fn"]
  | .self => Json.arr #[jStr "self"]
  | .ph => Json.arr #[jStr "ph"]

/-- How the decorated object answers `getattr` for one name. -/
inductive WSpec where
  | attr
  | raise
  | val (v : WV)

def parseWSpec (j : Json) : Except String WSpec := do
  match ← jStrAt j 0 with
  | "attr" => return .attr
  | "raise" => return .raise
  | "val" => return .val (← parseWV (← jGetI j 1))
  | o => throw s!"bad spec {o}"

def wRaise {α : Type} (handled : Option ExcId) (s : St (List String)) (c : Cls) (m : String) :
    St (List String) × Res α :=
  let (s, e) := s.raiseNew c m handled
  (s, .error e)

/-- `contextmanager(obj)` or `asynccontextmanager(obj)`, where `obj.__getattribute__` answers each
name of `WRAPPER_ASSIGNMENTS` and `__dict__` by the case and logs it; `__dict__` is a dict, missing,
raising, or the int `5`. -/
def runWraps (j : Json) : Except String Json := do
  let isAsync ← getBool j "async"
  let ph ← getBool j "ph"
  let withH ← getBool j "with"
  let attrs ← (← jArr (← field j "attrs")).mapM
    (fun p => do return ((← jStrAt p 0), ← parseWSpec (← jGetI p 1)))
  let dj ← field j "dict"
  let dk ← jStrAt dj 0
  let pairs ← if dk == "dict" then
      (← jArr (← jGetI dj 1)).mapM (fun p => do return ((← jStrAt p 0), ← parseWV (← jGetI p 1)))
    else pure []
  let base : St (List String) := { h := [], g := [] }
  let (s0, handled, labels) : St (List String) × Option ExcId × List (ExcId × String) :=
    if withH then
      let (h, e) := base.h.alloc { cls := clsOf "KeyError", msg := "handled" }
      ({ base with h := h }, some e, [(e, "handled")])
    else (base, none, [])
  let fn : FuncView (List String) WV (Option (List (String × WV))) :=
    { read := fun a s =>
        let s := { s with g := s.g ++ [a] }
        match attrs.lookup a with
        | some .attr => wRaise handled s clsAttr a
        | some .raise => wRaise handled s (clsOf "ValueError") a
        | some (.val v) => (s, .ok v)
        | none => wRaise handled s clsAttr a
      getDict := fun s =>
        let s := { s with g := s.g ++ ["__dict__"] }
        if dk == "attr" then wRaise handled s clsAttr "__dict__"
        else if dk == "raise" then wRaise handled s (clsOf "ValueError") "__dict__"
        else if dk == "int" then (s, .ok none)
        else (s, .ok (some pairs))
      items := fun d s =>
        match d with
        | some ps => (s, .ok ps)
        | none => wRaise handled s clsType "'int' object is not iterable" }
  let self : WV := if ph then .ph else .self
  let (s, r) := contextmanagerDeco wvOps fn self isAsync handled s0
  let enc (w : FnAttrs WV) : Json :=
    Json.arr #[encWV w.name, encWV w.qualname, encWV w.module, encWV w.doc, encWV w.annotate,
      encWV w.typeParams, Json.arr (w.dict.map (fun p => Json.arr #[jStr p.1, encWV p.2])).toArray]
  return Json.mkObj [("ok", Json.arr #[encRes labels s.h enc r, Json.arr (s.g.map jStr).toArray])]

/-! ### `cdeco`: `ContextDecorator.__call__` and `AsyncContextDecorator.__call__`, Lib/contextlib.py:87-164.
The decorated function's generator is a `GS` script that logs `"start"` when its body begins; `lst` is the list a
function-like "generator function" returns. Requests are driven as the generator object does it (genobject.c); the
model is the frame. -/

structure DS where
  gs : GS
  log : List String
  lst : List Int

def dsLift {α : Type} (f : St GS → St GS × α) (s : St DS) : St DS × α :=
  match f { h := s.h, g := s.g.gs } with
  | (t, a) => ({ h := t.h, g := { s.g with gs := t.g } }, a)

def dsLog (s : St DS) (x : String) : St DS := { s with g := { s.g with log := s.g.log ++ [x] } }

def dsNext (s : St DS) : St DS × Res Int :=
  let s := if !s.g.gs.started && !s.g.gs.finished then dsLog s "start" else s
  dsLift gsNext s

def gsStepOf (s : St DS) (r : Res Int) : Step Int Unit :=
  match r with
  | .ok v => .yld v
  | .error e => if s.h.isInst e "StopIteration" then .ret () else .raise e

/-- A generator as the delegate of `yield from` or of the awaitable's `__await__`. -/
def gsSub : Sub DS Int Int Unit where
  send := fun _ s =>
    let (s, r) := dsNext s
    (s, gsStepOf s r)
  throw := fun e s =>
    let (s, r) := dsLift (fun t => gsThrow t e) s
    match r with
    | .ok v => (s, .yld v)
    | .error x => (s, .raise x)
  closeIter := fun s => dsLift (fun t => gsClose t none) s

/-- A list as the delegate, which 3.15 iterates with an index on the stack: no `send`, `throw` or `close`. -/
def listSub : Sub DS Int Int Unit where
  send := fun x s =>
    match x with
    | some _ =>
      let (s, e) := s.raiseNew clsAttr "'list' object has no attribute 'send'"
      (s, .raise e)
    | none =>
      match s.g.lst with
      | [] => (s, .ret ())
      | v :: rest => ({ s with g := { s.g with lst := rest } }, .yld v)
  throw := fun _ s => (s, .noMethod)
  closeIter := fun s => (s, .ok ())

def listNext (_ : Unit) (s : St DS) : St DS × Res (Option Int) :=
  match s.g.lst with
  | [] => (s, .ok none)
  | v :: rest => ({ s with g := { s.g with lst := rest } }, .ok (some v))

def listClose (_ : Unit) (handled : Option ExcId) (s : St DS) : St DS × Res Unit :=
  let (s, e) := s.raiseNew clsAttr "'list' object has no attribute 'close'" handled
  (s, .error e)

def gsCloseCall (_ : Unit) (handled : Option ExcId) (s : St DS) : St DS × Res Unit :=
  dsLift (fun t => gsClose t handled) s

def gsNextOpt (_ : Unit) (s : St DS) : St DS × Res (Option Int) :=
  let (s, r) := dsNext s
  (s, r.map some)

structure CdSpec where
  rec_ : Bool
  enter : Option String
  exit : String

def cdRec (sp : CdSpec) (s : St DS) : St DS × Res Unit :=
  let s := dsLog s "rec"
  if sp.rec_ then (s, .ok ()) else
    let (s, e) := s.raiseNew (clsOf "ValueError") "rec"
    (s, .error e)

/-- The test's context manager; an `async def` `__aenter__`/`__aexit__` turns a `StopIteration` it raises into a
`RuntimeError`. -/
def cdCM (sp : CdSpec) (isAsync : Bool) : CM DS Unit where
  enter := fun s =>
    let s := dsLog s "enter"
    match sp.enter with
    | none => (s, .ok ())
    | some c =>
      let (s, e) := s.raiseNew (clsOf c) "enter"
      if isAsync then coBoundary s (.error e) else (s, .error e)
  exit := fun s e =>
    let nm := match e with
      | none => "None"
      | some x => (s.h.get x).cls.headD ""
    let s := dsLog s ("exit:" ++ nm)
    match sp.exit with
    | "false" => (s, .ok false)
    | "true" => (s, .ok true)
    | "boolraise" =>
      match e with
      | none => (s, .ok false)
      | some _ =>
        let (s, x) := s.raiseNew (clsOf "ValueError") "bool" e
        (s, .error x)
    | x =>
      let (s, r) := s.raiseNew (clsOf ((x.drop 6).toString)) "exit" e
      if isAsync then coBoundary s (.error r) else (s, .error r)

inductive PReq where
  | send (x : Option Int)
  | throw (c : String)
  | close

def parsePReq (j : Json) : Except String PReq := do
  match ← jStrAt j 0 with
  | "send" => return .send (← jOptIntAt j 1)
  | "throw" => return .throw (← jStrAt j 1)
  | _ => return .close

/-- PEP 479 at the end of the wrapper's frame (`gen_send_ex2`, the frame's `INTRINSIC_STOPITERATION_ERROR`). -/
def pep479 (outer : String) (s : St DS) (e : ExcId) : St DS × ExcId :=
  let conv (n : String) : St DS × ExcId :=
    let pre := if outer == "gen" then "generator" else if outer == "coro" then "coroutine" else "async generator"
    let (h, r) := s.h.alloc
      { cls := clsRuntime, msg := pre ++ " raised " ++ n, context := some e, cause := some e }
    ({ s with h := h }, r)
  if s.h.isInst e "StopIteration" then conv "StopIteration"
  else if outer == "agen" && s.h.isInst e "StopAsyncIteration" then conv "StopAsyncIteration"
  else (s, e)

def ignoredMsg (outer : String) : String :=
  if outer == "gen" then "generator ignored GeneratorExit"
  else if outer == "coro" then "coroutine ignored GeneratorExit" else "async generator ignored GeneratorExit"

/-- Pair the frame's responses with the requests, then its end. -/
def protoResps (outer : String) (labels : List (ExcId × String)) :
    List (Req Int) → List (Resp Int) → St DS → St DS × List Json × Bool
  | q :: qs, r :: rs, s =>
    let (s, j) : St DS × Json := match r, q with
      | .yld _, .close _ =>
        let (s, x) := s.raiseNew clsRuntime (ignoredMsg outer)
        (s, Json.arr #[jStr "exc", desc labels s.h 3 (some x)])
      | .yld v, _ => (s, Json.arr #[jStr "y", jInt v])
      | .err e, _ => (s, Json.arr #[jStr "exc", desc labels s.h 3 (some e)])
    let stop := outer == "agen" && (match q with | .close _ => true | _ => false)
    if stop then (s, [j], true) else
    let (s, js, st) := protoResps outer labels qs rs s
    (s, j :: js, st)
  | _, _, s => (s, [], false)

def protoFinish {R : Type} (outer : String) (enc : R → Json)
    (frame : List (Req Int) → St DS → FRun DS Int Int R) (labels : List (ExcId × String)) (reqs : List (Req Int))
    (s : St DS) : St DS × List Json :=
  match reqs with
  | [] => (s, [])
  | .close _ :: _ => (s, [Json.arr #[jStr "ok", Json.null]])
  | .throw e :: _ => (s, [Json.arr #[jStr "exc", desc labels s.h 3 (some e)]])
  | .send _ :: rest =>
    let (s, rs, fin) := frame rest s
    let (s, js, stopped) := protoResps outer labels (.send none :: rest) rs s
    if stopped then (s, js) else
    let at_ : Option (Req Int) := (Req.send none :: rest)[rs.length]?
    let isClose := match at_ with | some (.close _) => true | _ => false
    match fin with
    | .susp => (s, js)
    | .ret r _ =>
      let j := if isClose then Json.arr #[jStr "ok", if outer == "agen" then Json.null else enc r]
        else Json.arr #[jStr "stop", if outer == "agen" then Json.null else enc r]
      (s, js ++ [j])
    | .raise e _ =>
      let (s, e) := pep479 outer s e
      let j := if isClose && s.h.isInst e "GeneratorExit" then Json.arr #[jStr "ok", Json.null]
        else Json.arr #[jStr "exc", desc labels s.h 3 (some e)]
      (s, js ++ [j])


def protoRun {R : Type} (outer : String) (enc : R → Json)
    (frame : List (Req Int) → St DS → FRun DS Int Int R) (preqs : List PReq) (s0 : St DS) : St DS × List Json :=
  Id.run do
  let mut s := s0
  let mut labels : List (ExcId × String) := []
  let mut reqs : List (Req Int) := []
  let mut i := 0
  for p in preqs do
    match p with
    | .send x => reqs := reqs ++ [.send x]
    | .close => reqs := reqs ++ [.close none]
    | .throw c =>
      let (h, e) := s.h.alloc { cls := clsOf c, msg := "thrown" }
      s := { s with h := h }
      labels := labels ++ [(e, s!"t{i}")]
      reqs := reqs ++ [.throw e]
    i := i + 1
  let s1 := s
  let labels1 := labels
  return protoFinish outer enc frame labels1 reqs s1
def jNone {α : Type} (_ : α) : Json := Json.null

def runCdeco (j : Json) : Except String Json := do
  let isAsyncCls := (← getStr j "cls") == "async"
  let f ← field j "func"
  let fk ← getStr f "k"
  let cmj ← field j "cm"
  let sp : CdSpec := { rec_ := (← getStr cmj "rec") == "ok",
                       enter := (← jBody (← field cmj "enter")), exit := ← getStr cmj "exit" }
  let script ← match f.getObjVal? "script" with
    | .ok sj => (← jArr sj).mapM parseStep
    | .error _ => pure []
  let callRaise := (f.getObjValAs? Bool "callraise").toOption.getD false
  let body ← match f.getObjVal? "body" with
    | .ok b => jBody b
    | .error _ => pure none
  let preqs ← (← jArr (← field j "reqs")).mapM parsePReq
  let agenSub := fk == "agen" || fk == "both"
  let s0 : St DS := { h := [], g := { gs := (initGS script agenSub).g, log := [], lst := [1, 2] } }
  let ok (b : Bool) : St DS → St DS × Res Bool := fun s => (s, .ok b)
  let raiseV (m : String) : St DS → St DS × Res Bool := fun s =>
    let (s, e) := s.raiseNew (clsOf "ValueError") m
    (s, .error e)
  let isAG := if fk == "codeerr" then raiseV "code" else ok (fk == "agen" || fk == "both")
  let isCo := ok (fk == "coro" || fk == "cogen")
  let isGen := ok (fk == "gen" || fk == "genlist")
  let wrap : DecoKind → St DS → St DS × Res Unit := fun _ s =>
    if fk == "nameerr" then
      let (s, e) := s.raiseNew (clsOf "ValueError") "name"
      (s, .error e)
    else (s, .ok ())
  let (s, k) := (if isAsyncCls then AsyncContextDecorator.decorate else ContextDecorator.decorate) isAG isCo isGen wrap s0
  match k with
  | .error e => return Json.mkObj [("ok", Json.arr #[jStr "decorate", desc [] s.h 3 (some e), jList jStr s.g.log])]
  | .ok k =>
  let rec_ := cdRec sp
  let toCM : Unit → CM DS Unit := fun _ => cdCM sp isAsyncCls
  let callU : St DS → St DS × Res Unit := fun s =>
    if callRaise then
      let (s, e) := s.raiseNew (clsOf "ValueError") "call"
      (s, .error e)
    else (s, .ok ())
  let callPlain : St DS → St DS × Res Int := fun s =>
    match body with
    | none => (s, .ok 1)
    | some c =>
      let (s, e) := s.raiseNew (clsOf c) "body"
      (s, .error e)
  let okU : Unit → St DS → St DS × Res Unit := fun _ s => (s, .ok ())
  let fins (s : St DS) : Json := if s.g.gs.started then jList jBool [s.g.gs.finished] else jList jBool []
  let fin (name : String) (s : St DS) (res : Json) : Json :=
    Json.mkObj [("ok", Json.arr #[jStr name, res, jList jStr s.g.log, fins s])]
  let isList := fk == "genlist"
  match k, isAsyncCls with
  | .plain, false =>
    let (s, r) := ContextDecorator.call rec_ toCM (fun s => callPlain s) s
    let res := match r with
      | .ok v => Json.arr #[jStr "ok", jOpt jInt v]
      | .error e => Json.arr #[jStr "exc", desc [] s.h 3 (some e)]
    return fin "inner" s res
  | .gen, false =>
    let (s, js) := protoRun "gen" jNone
      (ContextDecorator.genInner rec_ toCM callU (if isList then listClose else gsCloseCall) okU
        (fun _ => if isList then listSub else gsSub) (fun _ _ => ())) preqs s
    return fin "gen_inner" s (Json.arr js.toArray)
  | .coro, false =>
    let (s, js) := protoRun "coro" jNone
      (ContextDecorator.asyncInner rec_ toCM callU okU (fun _ => gsSub) (fun _ _ => ())) preqs s
    return fin "async_inner" s (Json.arr js.toArray)
  | .asyncgen, false =>
    let (s, js) := protoRun "agen" jNone
      (ContextDecorator.asyncgenInner rec_ toCM callU gsCloseCall okU gsNextOpt) preqs s
    return fin "asyncgen_inner" s (Json.arr js.toArray)
  | .plain, true =>
    let (s, js) := protoRun "coro" (fun (r : Option Int) => jOpt jInt r)
      (AsyncContextDecorator.inner rec_ toCM callPlain) preqs s
    return fin "inner" s (Json.arr js.toArray)
  | .gen, true =>
    let (s, js) := protoRun "agen" jNone
      (AsyncContextDecorator.genInner rec_ toCM callU (if isList then listClose else gsCloseCall) okU
        (if isList then listNext else gsNextOpt)) preqs s
    return fin "gen_inner" s (Json.arr js.toArray)
  | .coro, true =>
    let (s, js) := protoRun "coro" jNone
      (AsyncContextDecorator.asyncInner rec_ toCM callU okU (fun _ => gsSub) (fun _ _ => ())) preqs s
    return fin "async_inner" s (Json.arr js.toArray)
  | .asyncgen, true =>
    let (s, js) := protoRun "agen" jNone
      (AsyncContextDecorator.asyncgenInner rec_ toCM callU gsCloseCall okU gsNextOpt) preqs s
    return fin "asyncgen_inner" s (Json.arr js.toArray)

def runCase (j : Json) : Except String Json := do
  match ← getStr j "k" with
  | "cdeco" => runCdeco j
  | "gcm" => runGcm j
  | "with" => runWith j
  | "deco" => runDeco j
  | "suppress" => runSuppress j
  | "stack" => runStack j
  | "redirect" => runRedirect j
  | "chdir" => runChdir j
  | "hook" => runHook j
  | "closing" => runClosing j
  | "null" => runNull j
  | "init" => runInit j
  | "agraw" => runAgRaw j
  | "aclosing" => runAclosing j
  | "wraps" => runWraps j
  | k => throw s!"bad kind {k}"

end PyLean.CoreLibs.Misc.Contextlib
