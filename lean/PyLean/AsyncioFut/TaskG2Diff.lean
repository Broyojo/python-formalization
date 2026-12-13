import PyLean.AsyncioFut.TaskDiff
import PyLean.AsyncioFut.TaskG2Model

/-!
`opsG` (the difftest's classes with `_GatheringFuture` compiled over `_PyFuture` and `Co(k).close()`
recording its receiver) and the differential-testing handler for `"mod": "asynciofut", "fn":
"g2"` (`difftest/asynciofut_diff.py --suite g2`).
-/

namespace PyLean.AsyncioFut.H

open Lean PyLean.Diff

section
variable (P : Ops)

/-- `iter(o)` with CPython's message for an object that is not iterable
(`PyObject_GetIter`, `Objects/abstract.c`). -/
def iterG (v : V) : M (List V) := do
  let w ← getW
  match v with
  | .set _ | .fset _ | .tup4 .. | .ehctx .. => iterL0 v
  | .lst c => pure (w.lists c)
  | v => raiseNew .typeE s!"'{typeName w v}' object is not iterable"

def methG (o : V) (m : Meth) (args : List V) : M V := do
  let w ← getW
  match o, m, args with
  | .afut i, .cancel, [] => if (w.gf i).isGF then gfCancel P i .none else methT P o m args
  | .afut i, .cancel, [msg] => if (w.gf i).isGF then gfCancel P i msg else methT P o m args
  | .coro k, .close, [] => do
    modW fun w => { w with closed := w.closed ++ [.coro k] }
    pure .none
  | o, m, args => methT P o m args

end

/-- The concrete dispatch with `n` levels of nested calls. -/
def opsG : Nat → Ops
  | 0 => opsTFuel
  | n + 1 =>
    { meth := methG (opsG n)
      getA := getA0
      setA := setAT
      truth := truth0
      callF := callF0 (opsG n)
      unpack4 := unpack0
      iterL := iterG
      repr := reprT (opsG n)
      sorted := sorted0
      getItem := getItem0
      fmtCb := fmtCbT
      getEventLoop := gel0 }

/-- `_GatheringFuture.__new__`: class defaults. -/
def newGFObj : M Nat := fun w =>
  ({ w with af := upd w.af w.naf { name := "_GatheringFuture" }, gf := upd w.gf w.naf { isGF := true },
            naf := w.naf + 1 }, .ok w.naf)

def newList (xs : List V) : M V := fun w =>
  ({ w with lists := upd w.lists w.nlists xs, nlists := w.nlists + 1 }, .ok (.lst w.nlists))

inductive GOp where
  | t (op : TOp)
  | newList (xs : List TArg)
  | newGF (ch loop : TArg)
  | gfInit (i : Nat) (ch loop : TArg)
  | release (w : TArg) (args : List TArg)
  | ensure (x loop : TArg)
  | discard (py : Bool) (ch w : TArg)
  | addAw (f w : TArg)

def getGArg (j : Json) : Except String TArg := do
  if let .ok k := j.getObjVal? "lst" then return .v (.lst (← k.getNat?))
  if let .ok k := j.getObjVal? "aw" then return .v (.awt (← k.getNat?))
  getTArg j

def getGOp (j : Json) : Except String GOp := do
  let a ← j.getArr?
  let g (i : Nat) : Except String TArg := getGArg (a.getD i .null)
  let gl (i : Nat) : Except String (List TArg) := do (← (a.getD i .null).getArr?).toList.mapM getGArg
  match ← (a.getD 0 .null).getStr? with
  | "newList" => return .newList (← gl 1)
  | "newGF" => return .newGF (← g 1) (← g 2)
  | "gfInit" => return .gfInit (← (a.getD 1 .null).getNat?) (← g 2) (← g 3)
  | "release" => return .release (← g 1) (← gl 2)
  | "ensure" => return .ensure (← g 1) (← g 2)
  | "discard" => return .discard ((← (a.getD 1 .null).getStr?) == "py") (← g 2) (← g 3)
  | "addAw" => return .addAw (← g 1) (← g 2)
  | _ => return .t (← getTOp j)

def runG (P : Ops) : GOp → M V
  | .t op => runT P op
  | .newList xs => do newList (← xs.mapM evalTArg)
  | .newGF ch l => do
    let ch ← evalTArg ch
    let l ← evalTArg l
    let i ← newGFObj
    gfInit P i ch l
    pure (.afut i)
  | .gfInit i ch l => do
    let ch ← evalTArg ch
    let l ← evalTArg l
    gfInit P i ch l
    pure .none
  | .release wt args => do
    let wt ← evalTArg wt
    releaseWaiter P wt (← args.mapM evalTArg)
  | .ensure x l => do
    let x ← evalTArg x
    ensureFuture P x (← evalTArg l)
  | .discard py ch wt => do
    let ch ← evalTArg ch
    let wt ← evalTArg wt
    discardAwaitedBy P (if py then discardFromAwaitedBy P else discC) ch wt
    pure .none
  | .addAw f wt => do
    let f ← evalTArg f
    addToAwaitedBy P f (← evalTArg wt)

def encFinalG (w : CW) (log : List Json) : Json :=
  let e := encT w 6
  let base := encFinalT w log
  let afsAwait := (List.range w.naf).map fun i =>
    let g := w.gf i
    Json.arr #[e (w.af i).awaitedBy, if g.isGF then Json.arr #[(match g.children with | some c => e c | none => .null), toJson g.cancelReq] else .null]
  let lists := (List.range w.nlists).map fun c => Json.arr ((w.lists c).map e).toArray
  base.mergeObj (Json.mkObj [("g2", Json.arr afsAwait.toArray), ("lists", Json.arr lists.toArray),
    ("closed", Json.arr (w.closed.map e).toArray)])

def runListG (P : Ops) : List GOp → CW → List Json → CW × List Json
  | [], w, log => (w, log)
  | op :: ops, w, log =>
    let (w', r) := runG P op w
    runListG P ops w' (log ++ [encRT w' r])

def runCaseG (j : Json) : Except String Json := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM getGOp
  let cos ← (← (← field j "cos").getArr?).toList.mapM fun c => do
    (← c.getArr?).toList.mapM getStep
  let w0 : CW := { cos := fun k => cos.getD k [] }
  let w0 : CW := { w0 with hb := hbT }
  let (w, log) := runListG (opsG 60) ops w0 []
  return Json.mkObj [("ok", encFinalG w log)]

end PyLean.AsyncioFut.H
