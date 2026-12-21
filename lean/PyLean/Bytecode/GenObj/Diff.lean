import Lean.Data.Json
import PyLean.DiffCore
import PyLean.Bytecode.GenObj.Script

/-!
Differential-testing entry points for `Objects/genobject.c`
(`fn` names start with `gen_`; driver: `difftest/bytecode_gen_diff.py`).
-/

namespace PyLean.Bytecode.GenObj

open Lean PyLean PyLean.Diff
open PyLean.Bytecode.GenObj.Script

abbrev EJ := Except String

def arr (j : Json) : EJ (List Json) := do
  match j with
  | .arr a => pure a.toList
  | _ => throw "expected array"

def jstr (j : Json) : EJ String := j.getStr?
def jnat (j : Json) : EJ Nat := j.getNat?
def jint (j : Json) : EJ Int := j.getInt?

def parseReOp (j : Json) : EJ ReOp := do
  match ← arr j with
  | [t] =>
    match ← jstr t with
    | "next" => pure .next
    | "close" => pure .close
    | "flags" => pure .flags
    | "fclear" => pure .fclear
    | "anext" => pure .anext
    | "aclose" => pure .aclose
    | s => throw s!"bad reop {s}"
  | [t, a] =>
    match ← jstr t with
    | "send" => pure (.send (← jint a))
    | "throw" => pure (.throw (← jstr a))
    | "asend" => pure (.asend (← jint a))
    | "athrow" => pure (.athrow (← jstr a))
    | "hsend" => pure (.heldSend (← jnat a))
    | "hclose" => pure (.heldClose (← jnat a))
    | s => throw s!"bad reop {s}"
  | [t, a, b] =>
    match ← jstr t with
    | "hthrow" => pure (.heldThrow (← jnat a) (← jstr b))
    | s => throw s!"bad reop {s}"
  | _ => throw "bad reop"

mutual
  partial def parseAct (j : Json) : EJ Act := do
    match ← arr j with
    | t :: rest =>
      match ← jstr t, rest with
      | "y", [v] => pure (.yld (← jint v))
      | "yf", [s] => pure (.yldFrom (← parseSub s))
      | "ret", [.null] => pure (.ret none)
      | "ret", [v] => pure (.ret (some (← jint v)))
      | "raise", [c] => pure (.raise (← jstr c))
      | "try", [b, c, hd] => pure (.tryExc (← parseBody b) (← jstr c) (← parseBody hd))
      | "fin", [b, f] => pure (.tryFin (← parseBody b) (← parseBody f))
      | "loop", [n, b] => pure (.loop (← jnat n) (← parseBody b))
      | "re", [op, s] => pure (.reent (← parseReOp op) (← s.getBool?))
      | s, _ => throw s!"bad act {s}"
    | [] => throw "empty act"

  partial def parseBody (j : Json) : EJ (List Act) := do
    (← arr j).mapM parseAct

  partial def parseSub (j : Json) : EJ Sub := do
    match ← arr j with
    | t :: rest =>
      match ← jstr t, rest with
      | "s", [b] => pure (.script (← parseBody b))
      | "c", [b] => pure (.iterCoro (← parseBody b))
      | "bad", [k] => pure (.badAwait (← jnat k))
      | "f", [i, r, hs, tb, cb, re] =>
        pure (.foreign
          { items := ← jnat i
            retv := ← (match r with | .null => pure none | v => some <$> jint v)
            hasSend := ← hs.getBool?
            throwB := ← jnat tb
            closeB := ← jnat cb
            reent := ← (match re with | .null => pure none | v => some <$> jnat v) })
      | s, _ => throw s!"bad sub {s}"
    | [] => throw "empty sub"
end

def parseKind (s : String) : EJ GenKind :=
  match s with
  | "gen" => pure .gen
  | "coro" => pure .coro
  | "agen" => pure .asyncGen
  | _ => throw s!"bad kind {s}"

/-- A value argument: `null` is `None`, an int is an int, a string a string. -/
def parseArg (j : Json) : EJ O :=
  match j with
  | .null => pure .none
  | .str s => pure (.str s)
  | v => do pure (.other (.int (← jint v)))

/-- An argument of `throw()`. -/
def parseThrowArg (j : Json) : EJ O := do
  match ← arr j with
  | [t] =>
    match ← jstr t with
    | "none" => pure .none
    | "tb" => pure .traceback
    | "junk" => pure (.other (.int 42))
    | s => throw s!"bad throw arg {s}"
  | [t, a] =>
    match ← jstr t with
    | "cls" => let c ← jstr a; pure (.excClass (kindOfClass c) c)
    | "str" => pure (.str (← jstr a))
    | "int" => pure (.other (.int (← jint a)))
    | s => throw s!"bad throw arg {s}"
  | [t, a, m] =>
    match ← jstr t with
    | "inst" =>
      let c ← jstr a
      let e := raised c (← jstr m)
      pure e.toObj
    | s => throw s!"bad throw arg {s}"
  | _ => throw "bad throw arg"

def parseThrowArgs (j : Json) : EJ (List O) := do (← arr j).mapM parseThrowArg

def encRet : Ret SV → Json
  | .ok v => toJson ["ok", renderObj v]
  | .err none => toJson ["null"]
  | .err (some e) => toJson ["exc", e.cls, excStr e, renderObj e.value]

def encStatus (w : W) : CStatus SV → W × Json
  | .fail e => (w, encRet (.err e))
  | .ok => (w, toJson ["ok", "<aw>"])

/-- `yf`/`cr_await`/`ag_await`, or "None". -/
def yfRender (g : GenObj SV) : String := renderObj (genGetYieldFrom g)

/-- `inspect.getgeneratorstate` and its two siblings, which on 3.15 read `gi_state`, `cr_state`
and `ag_state`: `gen_getstate`, `cr_getstate`, `ag_getstate` by the object's type. So an async
generator is `AGEN_RUNNING` by its frame state, whatever `ag_running_async` says. -/
def stateName (w : W) (r : Ref) : String :=
  let g := w.get r
  match g.kind with
  | .gen => genGetstate g
  | .coro => crGetstate g
  | .asyncGen => agGetstate g

/-- `gi_frame`/`cr_frame`/`ag_frame` by type. -/
def frameAttr (h : H) (w : W) (r : Ref) : W × Ret SV :=
  match (w.get r).kind with
  | .gen => genGetframe h w r
  | .coro => crGetframe h w r
  | .asyncGen => agGetframe h w r

/-- `gi_code`/`cr_code`/`ag_code` by type. -/
def codeAttr (h : H) (w : W) (r : Ref) : W × Except (Exc SV) Code :=
  match (w.get r).kind with
  | .gen => genGetcode h w r
  | .coro => crGetcode h w r
  | .asyncGen => agGetcode h w r

/-- `__sizeof__` on the x86-64 build: `offsetof(PyGenObject, gi_iframe) +
offsetof(_PyInterpreterFrame, localsplus)`. -/
def genBase : Nat := 152

def encFlags (w : W) (r : Ref) : Json :=
  let g := w.get r
  let h := hooksAt depth
  let noFrame : Bool := match (frameAttr h w r).2 with
    | .ok .none => true
    | _ => false
  let codeName : String := match (codeAttr h w r).2 with
    | .ok c => c.name
    | .error e => "exc:" ++ e.cls
  toJson [toJson (runningFlag w r), toJson (genGetSuspended g),
          toJson noFrame, toJson (yfRender g), toJson (stateName w r), toJson codeName,
          toJson (genSizeof genBase g)]

def nextConv : W × Ret SV → W × Ret SV
  | (w, .err none) => (w, .err (some Exc.stopIterationNone))
  | res => res

def heldAt (w : W) (i : Nat) : Option (Bool × Ref) := w.ext.held[i]?

def addHeld (w : W) (isAsend : Bool) (a : Ref) : W :=
  { w with ext.held := w.ext.held ++ [(isAsend, a)] }

/-- One driver operation on the top object; `none` means this case ended. -/
def runOp (w : W) (op : Json) : EJ (W × Json) := do
  let h := hooksAt depth
  let n := depth
  let r : Ref := 0
  let ret := fun (p : W × Ret SV) => (p.1, encRet p.2)
  match ← arr op with
  | t :: rest =>
    match ← jstr t, rest with
    | "next", [] => pure (ret (nextCall h w r))
    | "send", [a] => pure (ret (genSend h w r (some (← parseArg a))))
    | "close", [] => pure (ret (genCloseF h n w r))
    | "throw", [as] => pure (ret (genThrow h n w r (← parseThrowArgs as)))
    | "cw_next", [] => pure (ret (nextConv (coroWrapperIternext h w (coroAwait r))))
    | "cw_send", [a] => pure (ret (coroWrapperSend h w (coroAwait r) (← parseArg a)))
    | "cw_throw", [as] => pure (ret (coroWrapperThrow h n w (coroAwait r) (← parseThrowArgs as)))
    | "cw_close", [] => pure (ret (coroWrapperClose h n w (coroAwait r)))
    | "fclear", [] =>
      if (w.get r).state.finished = true then pure (w, toJson ["skip"])
      else
        match pyGenClearFrame h w r with
        | (w1, .ok) => pure (w1, encRet (.ok .none))
        | (w1, .fail e) => pure (w1, encRet (.err e))
    | "new_anext", [] =>
      let (w0, a) := allocAw w
      match asyncGenAnext h w0 r a with
      | (w1, .ok) => pure (encStatus (addHeld w1 true a) .ok)
      | (w1, e) => pure (encStatus w1 e)
    | "new_asend", [v] =>
      let (w0, a) := allocAw w
      match asyncGenAsend h w0 r a (← parseArg v) with
      | (w1, .ok) => pure (encStatus (addHeld w1 true a) .ok)
      | (w1, e) => pure (encStatus w1 e)
    | "new_aclose", [] =>
      let (w0, a) := allocAw w
      match asyncGenAclose h w0 r a with
      | (w1, .ok) => pure (encStatus (addHeld w1 false a) .ok)
      | (w1, e) => pure (encStatus w1 e)
    | "new_athrow", [as] =>
      let (w0, a) := allocAw w
      match asyncGenAthrow h w0 r a (← parseThrowArgs as) with
      | (w1, .ok) => pure (encStatus (addHeld w1 false a) .ok)
      | (w1, e) => pure (encStatus w1 e)
    | "aw_next", [i] =>
      match heldAt w (← jnat i) with
      | some (true, a) => pure (ret (nextConvA (asyncGenAsendIternext h w a)))
      | some (false, a) => pure (ret (nextConvA (asyncGenAthrowIternext h n w a)))
      | none => pure (w, toJson ["skip"])
    | "aw_send", [i, v] =>
      match heldAt w (← jnat i) with
      | some (true, a) => pure (ret (asyncGenAsendSend h w a (some (← parseArg v))))
      | some (false, a) => pure (ret (asyncGenAthrowSend h n w a (← parseArg v)))
      | none => pure (w, toJson ["skip"])
    | "aw_throw", [i, as] =>
      match heldAt w (← jnat i) with
      | some (true, a) => pure (ret (asyncGenAsendThrow h n w a (← parseThrowArgs as)))
      | some (false, a) => pure (ret (asyncGenAthrowThrow h n w a (← parseThrowArgs as)))
      | none => pure (w, toJson ["skip"])
    | "aw_close", [i] =>
      match heldAt w (← jnat i) with
      | some (true, a) => pure (ret (asyncGenAsendClose h n w a))
      | some (false, a) => pure (ret (asyncGenAthrowClose h n w a))
      | none => pure (w, toJson ["skip"])
    | "del", [] =>
      let w1 := w.ext.held.foldl (fun w (p : Bool × Ref) =>
        if p.1 then asyncGenAsendFinalize h w p.2 else asyncGenAthrowFinalize h w p.2) w
      pure ({ genFinalize h n w1 r with ext.top := 0 }, toJson ["ok", "None"])
    | s, _ => throw s!"bad op {s}"
  | [] => throw "empty op"
where
  nextConvA (p : W × Ret SV) : W × Ret SV := nextConv p

def runDrive (j : Json) : EJ Json := do
  let kind ← parseKind (← getStr j "kind")
  let body ← parseBody (← field j "body")
  let ops ← arr (← field j "ops")
  let warnErr ← getBool j "warnerr"
  let w0 := initialWorld kind body warnErr (← getNat j "firstiter") (← getNat j "finalizer")
    (← getNat j "nlp") (← getNat j "stk")
  let mut w := w0
  let mut out : Array Json := #[]
  for op in ops do
    let (w1, res) ← runOp w op
    w := w1
    let gone := (← arr op).head?.bind (fun t => t.getStr?.toOption) == some "del"
    out := out.push (toJson [res, if gone then toJson "gone" else encFlags w 0])
  return Json.mkObj [("ok", Json.mkObj
    [("steps", Json.arr out), ("trace", toJson w.ext.trace.reverse)])]

/-- Name getter and setter sequences on a fresh object. -/
def runNames (j : Json) : EJ Json := do
  let kind ← parseKind (← getStr j "kind")
  let g : GenObj SV := pyGenNewWithKind kind (frameFor kind)
  let w0 : W := (initialWorld kind [] false 0 0).set 0 g
  let mut w := w0
  let mut out : Array Json := #[]
  for op in ← arr (← field j "ops") do
    match ← arr op with
    | [t, v] =>
      let value : Option O ← (match v with
        | .null => pure none
        | .str s => pure (some (.str s))
        | i => do pure (some (.other (.int (← jint i)))))
      let st ← (match ← jstr t with
        | "name" => pure (genSetName w 0 value)
        | "qualname" => pure (genSetQualname w 0 value)
        | s => throw s!"bad op {s}")
      w := st.1
      out := out.push (match st.2 with
        | .ok => toJson ["ok"]
        | .fail e => encRet (.err e))
      out := out.push (toJson [renderObj (genGetName (w.get 0)), renderObj (genGetQualname (w.get 0))])
    | _ => throw "bad op"
  return Json.mkObj [("ok", Json.arr out)]
where
  pyGenNewWithKind (kind : GenKind) (f : FrameIn SV) : GenObj SV :=
    genNewWithQualname kind f (some (.str "f")) (some (.str "f"))

/-- `_PyCoro_ComputeOrigin` and `_Py_MakeCoro`'s use of it. The stack is `n` frames
named `f`, then the thread's frames. -/
def runOrigin (j : Json) : EJ Json := do
  let d ← getNat j "depth"
  let n ← getNat j "frames"
  let stack : List (String × Nat × String) :=
    (List.replicate n ("", 0, "f")) ++
      [("", 0, "target"), ("", 0, "run"), ("", 0, "_bootstrap_inner"), ("", 0, "_bootstrap")]
  let w : W := { initialWorld .coro [] false 0 0 with originDepth := d, callStack := stack }
  match pyMakeCoro w (codeFor .coro) (.str "f") (.str "f") with
  | some g =>
    match g.origin with
    | some o => return Json.mkObj [("ok", toJson (o.map (·.2.2)))]
    | none => return Json.mkObj [("ok", Json.null)]
  | none => throw "no object"

/-- `repr()` by type. -/
def reprOf (str : StrHook SV Ext) (w : W) (r : Ref) (addr : String) :
    W × Except (Exc SV) String :=
  match (w.get r).kind with
  | .gen => genRepr str w r addr
  | .coro => coroRepr str w r addr
  | .asyncGen => asyncGenRepr str w r addr

def encStr : Except (Exc SV) String → Json
  | .ok s => toJson ["ok", s]
  | .error e => encRet (.err (some e))

/-- Bring the top object forward `k` times before an attribute read: `next` on a generator,
`send(None)` on a coroutine, `__anext__().send(None)` on an async generator, each result
dropped. -/
def prep (w : W) (kind : GenKind) : Nat → W
  | 0 => w
  | k + 1 =>
    let h := hooksAt depth
    let w1 := match kind with
      | .gen => (nextCall h w 0).1
      | .coro => (genSend h w 0 (some .none)).1
      | .asyncGen => (doReOp h depth w 0 .anext).1
    prep w1 kind k

/-- `gi_frame`/`gi_code` (and the `cr_`/`ag_` ones) under an audit hook that raises or re-enters. -/
def runAudit (j : Json) : EJ Json := do
  let kind ← parseKind (← getStr j "kind")
  let body ← parseBody (← field j "body")
  let w0 := initialWorld kind body false 0 0 (← getNat j "nlp") (← getNat j "stk")
  let w1 := prep w0 kind (← getNat j "prep")
  let w2 : W := { w1 with ext.auditB := ← getNat j "audit" }
  let h := hooksAt depth
  let (w3, res) := match ← getStr j "attr" with
    | "frame" =>
      let p := frameAttr h w2 0
      (p.1, encRet p.2)
    | _ =>
      let p := codeAttr h w2 0
      (p.1, match p.2 with
        | .ok c => toJson ["ok", c.name]
        | .error e => encRet (.err (some e)))
  let w4 : W := { w3 with ext.auditB := 0 }
  return Json.mkObj [("ok", toJson [res, encFlags w4 0, toJson w4.ext.trace.reverse])]

/-- `repr()` with a qualname whose `str()` does what `strB` says. -/
def runRepr (j : Json) : EJ Json := do
  let kind ← parseKind (← getStr j "kind")
  let body ← parseBody (← field j "body")
  let w0 := initialWorld kind body false 0 0 (← getNat j "nlp") (← getNat j "stk")
  let w1 := prep w0 kind (← getNat j "prep")
  let setq ← getBool j "setq"
  let strb ← getNat j "strb"
  let w2 := if setq then (genSetQualname w1 0 (some (.str "q"))).1 else w1
  let w3 : W := { w2 with ext.strB := if setq then strb else 0 }
  let (w4, res) := reprOf (scriptStr depth) w3 0 "ADDR"
  return Json.mkObj [("ok", toJson [encStr res, encFlags w4 0, toJson w4.ext.trace.reverse])]

def parseNameArg (j : Json) : EJ (Option O) :=
  match j with
  | .null => pure none
  | .str s => pure (some (.str s))
  | v => do pure (some (.other (.int (← jint v))))

/-- `PyGen_New`, `PyGen_NewWithQualName`, `PyCoro_New` and `PyAsyncGen_New` on the frame of a
returned call of a function named `_mkframe`. -/
def runNew (j : Json) : EJ Json := do
  let api ← getStr j "api"
  let name ← parseNameArg (← field j "name")
  let qual ← parseNameArg (← field j "qualname")
  let d ← getNat j "depth"
  let n ← getNat j "frames"
  let f : FrameIn SV :=
    { code := { name := "_mkframe", qualname := "_mkframe", nlocalsplus := ← getNat j "nlp",
                stacksize := ← getNat j "stk" }
      instr := InstrPtr.other, stackTop := .none }
  let stack : List (String × Nat × String) :=
    (List.replicate n ("", 0, "f")) ++
      [("", 0, "target"), ("", 0, "run"), ("", 0, "_bootstrap_inner"), ("", 0, "_bootstrap")]
  let w : W := { initialWorld .gen [] false 0 0 with originDepth := d, callStack := stack }
  let g : GenObj SV ← match api with
    | "gen" => pure (pyGenNew f)
    | "genq" => pure (pyGenNewWithQualName f name qual)
    | "coro" => pure (pyCoroNew w f name qual)
    | "agen" => pure (pyAsyncGenNew f name qual)
    | s => throw s!"bad api {s}"
  let w1 := w.set 0 g
  let origin : Json := match g.kind, g.origin with
    | .coro, some o => toJson (o.map (·.2.2))
    | _, _ => Json.null
  let kindName := match g.kind with
    | .gen => "generator" | .coro => "coroutine" | .asyncGen => "async_generator"
  return Json.mkObj [("ok", toJson [toJson kindName, toJson (renderObj (genGetName g)),
    toJson (renderObj (genGetQualname g)), toJson (genGetRunning g), encFlags w1 0, origin])]

/-- A value returned by a generator: `StopIteration.value` as `next()` sees it
(`_PyGen_SetStopIterationValue`) and what a delegating `yield from` gets
(`_PyGen_FetchStopIterationValue` through `PyIter_Send`... on the instance). -/
def stopValOf (s : String) : O :=
  match s with
  | "int" => .other (.int 7)
  | "tuple" => .other (.junk "tuple")
  | "etuple" => .other (.junk "tuple")
  | "exc" => .excInst .plain "ValueError" "x" .none
  | "si" => .excInst .stopIteration "StopIteration" "5" (.other (.int 5))
  | _ => .other (.junk "list")

def runStopVal (j : Json) : EJ Json := do
  let v := stopValOf (← getStr j "v")
  let (code, e) := pyGenSetStopIterationValue stopIterationCall (some v)
  let fetched : Json := match pyGenFetchStopIterationValue (some (e, some e.value)) with
    | .ok x => toJson ["ok", renderObj x]
    | .err e' => encRet (.err (some e'))
    | .nullDeref => toJson ["crash"]
  return Json.mkObj [("ok", toJson [toJson code, toJson e.cls, toJson (renderObj e.value), fetched])]

/-- Which object the `co_flags` select, and its initial state after
`RETURN_GENERATOR`. -/
def runMake (j : Json) : EJ Json := do
  let kind ← parseKind (← getStr j "kind")
  let w := initialWorld kind [] false 0 0
  let name ← getStr j "name"
  let qual ← getStr j "qualname"
  match pyMakeCoro w (codeFor kind) (.str name) (.str qual) with
  | some g =>
    let g' := { g with state := .created }
    let w1 := w.set 0 g'
    let rep := reprOf (scriptStr depth) w1 0 "ADDR"
    return Json.mkObj [("ok", toJson
      [toJson (renderObj (genGetName g')),
       toJson (renderObj (genGetQualname g')), toJson (genGetRunning g'),
       toJson (genGetSuspended g'), toJson g'.state.finished,
       toJson (match rep.2 with | .ok s => s | .error e => "exc:" ++ e.cls)])]
  | none => throw "no object"

def runSizeof (j : Json) : EJ Json := do
  let g : GenObj SV :=
    genNewWithQualname .gen (frameFor .gen (← getNat j "nlocals") (← getNat j "stacksize")) none none
  return Json.mkObj [("ok", toJson (genSizeof genBase g))]

def run? (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "gen_drive" => some (runDrive j)
  | "gen_names" => some (runNames j)
  | "gen_origin" => some (runOrigin j)
  | "gen_make" => some (runMake j)
  | "gen_sizeof" => some (runSizeof j)
  | "gen_audit" => some (runAudit j)
  | "gen_repr" => some (runRepr j)
  | "gen_new" => some (runNew j)
  | "gen_stopval" => some (runStopVal j)
  | _ => none

end PyLean.Bytecode.GenObj
