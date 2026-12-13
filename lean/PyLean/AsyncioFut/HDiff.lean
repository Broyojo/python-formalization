import PyLean.DiffCore
import PyLean.AsyncioFut.HOps

/-!
Differential-testing handler for `"mod": "asynciofut", "fn": "h"`: programs over the world of
`HModel.lean` (pure-Python asyncio futures, `concurrent.futures.Future`s, loops) run with
`ops0`. See `difftest/asynciofut_diff.py` (`--suite h`).
-/

namespace PyLean.AsyncioFut.H

open Lean PyLean.Diff

def eclsOfKey (s : String) : Except String ECls :=
  match s with
  | "CancelledError" => .ok .cancelled
  | "InvalidStateError" => .ok .invalidState
  | "RuntimeError" => .ok .runtime
  | "ValueError" => .ok .valueE
  | "AttributeError" => .ok .attribute
  | "TypeError" => .ok .typeE
  | "AssertionError" => .ok .assertion
  | "IndexError" => .ok .indexE
  | "KeyError" => .ok .keyE
  | "cf.CancelledError" => .ok .cfCancelled
  | "cf.InvalidStateError" => .ok .cfInvalidState
  | "StopIteration" => .ok .stopIteration
  | "StopAsyncIteration" => .ok .stopAsyncIteration
  | "CancelledErrorSub" => .ok .cfCancelledSub
  | s =>
    if s.startsWith "U" then
      match (s.drop 1).toString.toNat? with
      | some n => .ok (.user n)
      | none => .error s!"bad class {s}"
    else .error s!"bad class {s}"

def methOf (s : String) : Except String Meth :=
  match [Meth.cancelled, .done, .cancel, .result, .exception, .setResult, .setException,
      .setRunningOrNotifyCancel, .getSnapshot, .addDoneCallback, .getLoop, .makeCancelledError,
      .scheduleCallbacks, .callSoon, .callSoonThreadsafe, .isClosed, .createFuture,
      .callExceptionHandler, .add, .discard].find? (·.pyName == s) with
  | some m => .ok m
  | none => .error s!"bad method {s}"

inductive Arg where
  | v (x : V)
  | newExc (c : ECls) (msg : Option V) (tag : Nat)

def getArg (j : Json) : Except String Arg := do
  match j with
  | .null => pure (.v .none)
  | .bool b => pure (.v (.bool b))
  | .num _ => pure (.v (.int (← j.getInt?)))
  | _ =>
    if let .ok s := j.getObjVal? "s" then return .v (.str (← s.getStr?))
    if let .ok s := j.getObjVal? "big" then
      match (← s.getStr?).toInt? with
      | some k => return .v (.int k)
      | none => .error "bad big"
    if let .ok k := j.getObjVal? "duck" then return .v (.duck (← k.getNat?))
    if let .ok k := j.getObjVal? "af" then return .v (.afut (← k.getNat?))
    if let .ok k := j.getObjVal? "cf" then return .v (.cfut (← k.getNat?))
    if let .ok k := j.getObjVal? "loop" then return .v (.loop (← k.getNat?))
    if let .ok k := j.getObjVal? "cb" then return .v (.ucb (← k.getNat?))
    if let .ok e := j.getObjVal? "newExc" then
      let a ← e.getArr?
      let c ← eclsOfKey (← (a.getD 0 .null).getStr?)
      let msg ← match a.getD 1 .null with
        | .null => pure none
        | .str m => pure (some (V.str m))
        | .num _ => pure (some (V.int (← (a.getD 1 .null).getInt?)))
        | m =>
          if let .ok s := m.getObjVal? "s" then pure (some (V.str (← s.getStr?)))
          else if let .ok s := m.getObjVal? "big" then
            match (← s.getStr?).toInt? with
            | some k => pure (some (V.int k))
            | none => .error "bad big"
          else .error s!"bad exception argument {m.compress}"
      return .newExc c msg (← (a.getD 2 .null).getNat?)
    .error s!"bad arg {j.compress}"

def evalArg : Arg → M V
  | .v x => pure x
  | .newExc c msg tag => newExc { cls := c, args := msg.toList, tag := some tag }

inductive Op where
  | newLoop (noCst : Bool)
  | setMaxDigits (k : Nat)
  | setARepr (c : RCfg)
  | newAF (l : Nat)
  | newUninit
  | newCF
  | setRunning (l : Option Nat)
  | closeLoop (l : Nat)
  | raiser (k : Nat) (c : ECls)
  | af (i : Nat) (m : Meth) (args : List Arg)
  | cf (j : Nat) (m : Meth) (args : List Arg)
  | setLogTb (i : Nat) (a : Arg)
  | del (i : Nat)
  | awaitedBy (i : Nat)
  | repr (i : Nat)
  | setCancelledExc (i : Nat) (a : Arg)
  | setSrcTb (i : Nat) (tb : List (String × Int))
  | getLoopH (a : Arg)
  | srUnless (a b : Arg)
  | convert (a : Arg)
  | setConc (a b : Arg)
  | copyState (a b : Arg)
  | chain (a b : Arg)
  | wrap (a b : Arg)
  | addAw (a b : Arg)
  | discAw (a b : Arg)
  | runOne (l : Nat)
  /-- `CB(k)`'s `__qualname__` hook acts on future `i` (`CbMut`). -/
  | mut (k i : Nat) (m : CbMut)

def getOp (j : Json) : Except String Op := do
  let a ← j.getArr?
  let n (i : Nat) : Except String Nat := (a.getD i .null).getNat?
  let g (i : Nat) : Except String Arg := getArg (a.getD i .null)
  let gs (i : Nat) : Except String (List Arg) := do (← (a.getD i .null).getArr?).toList.mapM getArg
  match ← (a.getD 0 .null).getStr? with
  | "newLoop" => return .newLoop (match a.getD 1 .null with
      | .bool b => b
      | _ => false)
  | "setMaxDigits" => return .setMaxDigits (← n 1)
  | "setARepr" =>
    let i (k : Nat) : Except String Int := (a.getD k .null).getInt?
    let ml ← i 1
    let ms ← i 2
    let mlong ← i 3
    let mo ← i 4
    let fv ← (a.getD 5 .null).getStr?
    let c : RCfg := { maxlevel := ml, maxstring := ms, maxlong := mlong, maxother := mo, fillvalue := fv }
    return Op.setARepr c
  | "newAF" => return .newAF (← n 1)
  | "newUninit" => return .newUninit
  | "newCF" => return .newCF
  | "setRunning" => return .setRunning (match a.getD 1 .null with
      | .null => none
      | x => x.getNat?.toOption)
  | "closeLoop" => return .closeLoop (← n 1)
  | "raiser" => return .raiser (← n 1) (← eclsOfKey (← (a.getD 2 .null).getStr?))
  | "af" => return .af (← n 1) (← methOf (← (a.getD 2 .null).getStr?)) (← gs 3)
  | "cf" => return .cf (← n 1) (← methOf (← (a.getD 2 .null).getStr?)) (← gs 3)
  | "setLogTb" => return .setLogTb (← n 1) (← g 2)
  | "del" => return .del (← n 1)
  | "awaitedBy" => return .awaitedBy (← n 1)
  | "repr" => return .repr (← n 1)
  | "setCancelledExc" => return .setCancelledExc (← n 1) (← g 2)
  | "setSrcTb" => return .setSrcTb (← n 1) (← (← (a.getD 2 .null).getArr?).toList.mapM fun f => do
      let p ← f.getArr?
      pure ((← (p.getD 0 .null).getStr?), (← (p.getD 1 .null).getInt?)))
  | "getLoopH" => return .getLoopH (← g 1)
  | "srUnless" => return .srUnless (← g 1) (← g 2)
  | "convert" => return .convert (← g 1)
  | "setConc" => return .setConc (← g 1) (← g 2)
  | "copyState" => return .copyState (← g 1) (← g 2)
  | "chain" => return .chain (← g 1) (← g 2)
  | "wrap" => return .wrap (← g 1) (← g 2)
  | "addAw" => return .addAw (← g 1) (← g 2)
  | "discAw" => return .discAw (← g 1) (← g 2)
  | "runOne" => return .runOne (← n 1)
  | "mut" =>
    let m ← match ← (a.getD 3 .null).getStr? with
      | "clear" => pure CbMut.clear
      | "pop" => pure .pop
      | "del" => pure .del
      | "rebind" => pure .rebind
      | s => .error s!"bad mut {s}"
    return .mut (← n 1) (← n 2) m
  | s => .error s!"unknown op {s}"

/-- Run the first handle of loop `l` with `l` as the running loop; its exception is the
operation's outcome. -/
def runOne (P : Ops) (l : Nat) : M V := do
  let x ← getLp l
  match x.ready with
  | [] => pure .none
  | h :: rest => do
    modLp l fun y => { y with ready := rest }
    let prev := (← getW).running
    modW fun w => { w with running := .loop l }
    let r ← capture (P.callF h.fn h.args)
    modW fun w => { w with running := prev }
    let _ ← rethrow r
    pure .none

def runH (P : Ops) : Op → M V
  | .newLoop b => fun w =>
    ({ w with lp := upd w.lp w.nlp { noCst := b }, nlp := w.nlp + 1 }, .ok (.loop w.nlp))
  | .setMaxDigits k => do modW (fun w => { w with maxStrDigits := k }); pure .none
  | .setARepr c => do modW (fun w => { w with aRepr := c }); pure .none
  | .newAF l => fun w =>
    ({ w with af := upd w.af w.naf { loop := .loop l, cbs := some w.ncbl }, naf := w.naf + 1,
              cbl := upd w.cbl w.ncbl [], ncbl := w.ncbl + 1 },
     .ok (.afut w.naf))
  | .mut k i m => do modW (fun w => { w with cbMut := (k, (i, m)) :: w.cbMut }); pure .none
  | .newUninit => fun w => ({ w with naf := w.naf + 1 }, .ok (.afut w.naf))
  | .newCF => fun w => ({ w with ncf := w.ncf + 1 }, .ok (.cfut w.ncf))
  | .setRunning l => do
    modW fun w => { w with running := match l with | some l => .loop l | none => .none }
    pure .none
  | .closeLoop l => do modLp l (fun y => { y with closed := true }); pure .none
  | .raiser k c => do modW (fun w => { w with raisers := (k, c) :: w.raisers }); pure .none
  | .af i m args => do P.meth (.afut i) m (← args.mapM evalArg)
  | .cf j m args => do P.meth (.cfut j) m (← args.mapM evalArg)
  | .setLogTb i a => do afSetLogTb P i (← evalArg a)
  | .del i => afDel P i
  | .awaitedBy i => afAwaitedBy P i
  | .repr i => do pure (.str (← afRepr P i))
  | .setCancelledExc i a => do
    let v ← evalArg a
    modAF i fun y => { y with cancelledExc := v }
    pure .none
  | .setSrcTb i tb => do modAF i (fun y => { y with srcTb := tb }); pure .none
  | .getLoopH a => do getLoopH P (← evalArg a)
  | .srUnless a b => do setResultUnlessCancelled P (← evalArg a) (← evalArg b)
  | .convert a => do convertFutureExc (← evalArg a)
  | .setConc a b => do setConcurrentFutureState P (← evalArg a) (← evalArg b)
  | .copyState a b => do copyFutureState P (← evalArg a) (← evalArg b)
  | .chain a b => do chainFuture P (← evalArg a) (← evalArg b)
  | .wrap a b => do wrapFuture P (← evalArg a) (← evalArg b)
  | .addAw a b => do addToAwaitedBy P (← evalArg a) (← evalArg b)
  | .discAw a b => do discardFromAwaitedBy P (← evalArg a) (← evalArg b)
  | .runOne l => runOne P l

def afIdx : V → Option Nat
  | .afut i => some i
  | _ => none

def encV (w : CW) : Nat → V → Json
  | 0, _ => "deep"
  | _, .none => .null
  | _, .bool b => toJson b
  | _, .int i =>
    if (toString i.natAbs).length > 4000 then Json.mkObj [("big", toJson (toString i))] else toJson i
  | _, .str s => Json.mkObj [("s", toJson s)]
  | _, .afut i => Json.mkObj [("af", toJson i)]
  | _, .cfut j => Json.mkObj [("cf", toJson j)]
  | _, .loop l => Json.mkObj [("loop", toJson l)]
  | _, .ukey k => Json.mkObj [("k", toJson k)]
  | _, .notImpl => "NI"
  | d + 1, .exc i =>
    let r := w.ex i
    Json.mkObj [("exc", Json.mkObj [("cls", toJson r.cls.key),
      ("args", Json.arr (r.args.map (encV w d)).toArray),
      ("tag", match r.tag with | some t => toJson t | none => .null),
      ("cause", match r.cause with
        | .exc c => toJson (w.ex c).cls.key
        | _ => .null)])]
  | _, .set s => Json.mkObj [("set", toJson (((w.sets s).filterMap afIdx).mergeSort))]
  | _, .fset s => Json.mkObj [("fset", toJson (((w.sets s).filterMap afIdx).mergeSort))]
  | _, .ctx _ => "ctx"
  | _, .ucb k => Json.mkObj [("cb", toJson k)]
  | _, .duck k => Json.mkObj [("duck", toJson k)]
  | d + 1, .checkCancel s sl => Json.mkObj [("checkCancel", Json.arr #[encV w d s, encV w d sl])]
  | d + 1, .callSetState t tl => Json.mkObj [("callSetState", Json.arr #[encV w d t, encV w d tl])]
  | _, .setStateFn => "setState"
  | _, .stack _ => "stack"
  | d + 1, .bound o m => Json.mkObj [("bound", Json.arr #[encV w d o, toJson m.pyName])]
  | d + 1, .tup4 a b c e => Json.mkObj [("tup", Json.arr #[encV w d a, encV w d b, encV w d c, encV w d e])]
  | d + 1, .ehctx msg e f tb => Json.mkObj [("ehctx", Json.arr #[toJson msg, encV w d e, encV w d f,
      match tb with
      | none => .null
      | some l => Json.arr (l.map fun (a, b) => Json.arr #[toJson a, toJson b]).toArray])]
  | _, .coro k => Json.mkObj [("coro", toJson k)]
  | _, .gen k => Json.mkObj [("gen", toJson k)]
  | d + 1, .tdctx t tb => Json.mkObj [("tdctx", Json.arr #[encV w d t,
      match tb with
      | none => .null
      | some l => Json.arr (l.map fun (a, b) => Json.arr #[toJson a, toJson b]).toArray])]
  | _, .lst c => Json.mkObj [("lst", toJson c)]
  | _, .awt k => Json.mkObj [("aw", toJson k)]
  | d + 1, .wrapAw a _ => Json.mkObj [("wrap", encV w d a)]
  | _, .flt x => Json.mkObj [("flt", toJson x.bits)]
  | _, .frame n _ => Json.mkObj [("frame", toJson n)]
  | _, .timer n => Json.mkObj [("timer", toJson n)]
  | _, .srUnlessFn => "srUnless"
  | d + 1, .partialRW a n => Json.mkObj [("partial", Json.arr #[encV w d a, toJson n])]
  | _, .releaseWaiterFn => "releaseWaiter"
  | d + 1, .tup2 a b => Json.mkObj [("tup", Json.arr #[encV w d a, encV w d b])]
  | _, .onCompl n => Json.mkObj [("onCompl", toJson n)]
  | _, .shInner n => Json.mkObj [("shInner", toJson n)]
  | _, .shOuter n => Json.mkObj [("shOuter", toJson n)]
  | _, .shClear n => Json.mkObj [("shClear", toJson n)]
  | _, .gDone n => Json.mkObj [("gDone", toJson n)]
  | _, .tmo n => Json.mkObj [("tmo", toJson n)]
  | _, .rctsCb n => Json.mkObj [("rctsCb", toJson n)]
  | _, .eagerFac n => Json.mkObj [("eagerFac", toJson n)]
  | _, .aci n => Json.mkObj [("aci", toJson n)]
  | _, .o8 k _ => Json.mkObj [("o8", toJson k)]
  | _, .fobj k => Json.mkObj [("fobj", toJson k)]

def encR (w : CW) (r : Except V V) : Json :=
  match r with
  | .ok v => Json.mkObj [("ok", encV w 6 v)]
  | .error e => Json.mkObj [("err", encV w 6 e)]

def encFinalH (w : CW) (log : List Json) : Json :=
  let e := encV w 6
  let afs := (List.range w.naf).map fun i =>
    let x := w.af i
    Json.arr #[toJson x.st.name, e x.result, e x.exc, e x.cancelMsg, e x.cancelledExc,
      toJson x.logTb,
      (match x.cbs with
       | none => .null
       | some r => Json.arr ((w.cbl r).map fun (f, _) => e f).toArray),
      e x.awaitedBy, e x.loop]
  let cfs := (List.range w.ncf).map fun j =>
    let c := w.cf j
    Json.arr #[toJson c.st.name, e c.result, e c.exc, Json.arr (c.cbs.map e).toArray]
  let lps := (List.range w.nlp).map fun l =>
    let x := w.lp l
    Json.arr #[toJson x.closed,
      Json.arr (x.ready.map fun h => Json.arr #[e h.fn, Json.arr (h.args.map e).toArray, toJson h.ts]).toArray,
      Json.arr (x.handled.map e).toArray]
  Json.mkObj [("log", Json.arr log.toArray), ("afs", Json.arr afs.toArray),
    ("cfs", Json.arr cfs.toArray), ("loops", Json.arr lps.toArray),
    ("calls", Json.arr (w.calls.map fun (k, x) => Json.arr #[toJson k, e x]).toArray),
    ("logged", toJson w.logged)]

def runListH (P : Ops) : List Op → CW → List Json → CW × List Json
  | [], w, log => (w, log)
  | op :: ops, w, log =>
    let (w', r) := runH P op w
    runListH P ops w' (log ++ [encR w' r])

/-- The pod's C `log10` (glibc's, the one `python3` there calls): Lean's `Float.log10` is the C
function. Only the difftest uses it; the theorems quantify over `CW.clog10`. -/
def podLog10 : PyLean.MathInt.CFun1 := fun x =>
  (PyLean.Binary64.F64.ofBits (Float.log10 (Float.ofBits x.bits.toUInt64)).toBits.toNat, .zero)

def runCaseH (j : Json) : Except String Json := do
  let ops ← (← (← field j "ops").getArr?).toList.mapM getOp
  let (w, log) := runListH (ops0 40) ops { clog10 := podLog10 } []
  return Json.mkObj [("ok", encFinalH w log)]

end PyLean.AsyncioFut.H
