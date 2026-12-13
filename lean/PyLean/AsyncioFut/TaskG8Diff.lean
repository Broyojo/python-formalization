import PyLean.AsyncioFut.TaskG8Model

/-!
`opsG8`, the difftest's classes for `tasks.py` group 8, and the differential-testing handler for
`"mod": "asynciofut", "fn": "g8"` (`difftest/asynciofut_diff.py --suite g8`).

`opsG8` is `opsG7` (`TaskG7Diff.lean`) plus the group-8 task class `T8` (`TK.py8`: a `_PyTask`
subclass named `Task` with no override, so `get_name`, `get_stack` and `__repr__` are `Task`'s), the
scripted objects' `__repr__` (`<cls>(<k>)`) and `FileW(k)`. A case gives the world directly (tasks,
exceptions, the group-8 objects, the `linecache` answers, `sys.stdout`/`sys.stderr`, the files)
and a list of operations: `repr(task)`, `task.get_stack(limit=...)`,
`task.print_stack(limit=..., file=...)`.
-/

namespace PyLean.AsyncioFut.H

open Lean PyLean.Diff PyLean.Binary64

section
variable (P : Ops)

def methG8 (o : V) (m : Meth) (args : List V) : M V := do
  let w ← getW
  match o, m, args with
  | .afut i, .getName, [] => if (w.tk i).py8 then pure (w.tk i).name else methG7 P o m args
  | .afut i, .getStack, [limit] =>
    if (w.tk i).py8 then taskGetStack (g8c P) i limit else methG7 P o m args
  | o, m, args => methG7 P o m args

def reprG8 (o : V) : M String := do
  let w ← getW
  match o with
  | .afut i => if (w.tk i).py8 then taskRepr P (g8c P) i else reprT P o
  | .o8 k _ => pure s!"{(w.o8 k).cls}({k})"
  | .fobj k => pure s!"FileW({k})"
  | o => reprT P o

end

/-- The concrete dispatch with `n` levels of nested calls. -/
def opsG8 : Nat → Ops
  | 0 => opsTFuel
  | n + 1 =>
    { meth := methG8 (opsG8 n)
      getA := getA5
      setA := setA5
      truth := truthG4
      callF := callG7 (opsG8 n)
      unpack4 := unpack0
      iterL := iterG4
      repr := reprG8 (opsG8 n)
      sorted := sorted0
      getItem := getItem0
      fmtCb := fmtCb5
      getEventLoop := gel0 }

def ecls8 (s : String) : Except String ECls :=
  match s with
  | "CancelledError" => .ok .cancelled
  | "InvalidStateError" => .ok .invalidState
  | "RuntimeError" => .ok .runtime
  | "ValueError" => .ok .valueE
  | "TypeError" => .ok .typeE
  | "AttributeError" => .ok .attribute
  | "AssertionError" => .ok .assertion
  | "KeyError" => .ok .keyE
  | "U0" => .ok (.user 0)
  | "U1" => .ok (.user 1)
  | s => .error s!"bad class {s}"

/-- A value of a case; `cos k` says whether group-8 object `k` is a `C8`. -/
partial def dec8 (cos : Nat → Bool) (j : Json) : Except String V := do
  match j with
  | .null => pure .none
  | .bool b => pure (.bool b)
  | .num _ => pure (.int (← j.getInt?))
  | _ =>
    if let .ok s := j.getObjVal? "s" then return .str (← s.getStr?)
    if let .ok k := j.getObjVal? "af" then return .afut (← k.getNat?)
    if let .ok k := j.getObjVal? "o8" then do let k ← k.getNat?; return .o8 k (cos k)
    if let .ok k := j.getObjVal? "fobj" then return .fobj (← k.getNat?)
    if let .ok k := j.getObjVal? "cb" then return .ucb (← k.getNat?)
    if let .ok k := j.getObjVal? "exc" then return .exc (← k.getNat?)
    if let .ok b := j.getObjVal? "flt" then return .flt (F64.ofBits (← b.getNat?))
    if let .ok t := j.getObjVal? "tup" then do
      let a ← t.getArr?
      return .tup2 (← dec8 cos (a.getD 0 .null)) (← dec8 cos (a.getD 1 .null))
    .error s!"bad value {j.compress}"

/-- The encoding of results: exceptions by class key and arguments, lists by their items. -/
def enc8 (w : CW) : Nat → V → Json
  | 0, _ => "deep"
  | _, .none => .null
  | _, .bool b => toJson b
  | _, .int k => toJson k
  | _, .str s => Json.mkObj [("s", toJson s)]
  | _, .afut i => Json.mkObj [("af", toJson i)]
  | _, .o8 k _ => Json.mkObj [("o8", toJson k)]
  | _, .fobj k => Json.mkObj [("fobj", toJson k)]
  | _, .ucb k => Json.mkObj [("cb", toJson k)]
  | _, .flt x => Json.mkObj [("flt", toJson x.bits)]
  | d + 1, .exc j => Json.mkObj [("exc", Json.mkObj [("cls", toJson (w.ex j).cls.key),
      ("args", Json.arr ((w.ex j).args.map (enc8 w d)).toArray)])]
  | d + 1, .lst l => Json.mkObj [("list", Json.arr ((w.lists l).map (enc8 w d)).toArray)]
  | d + 1, .tup2 a b => Json.mkObj [("tup", Json.arr #[enc8 w d a, enc8 w d b])]
  | _, _ => "?"

inductive Op8 where
  | repr (i : Nat)
  | stack (i : Nat) (limit : V)
  | print (i : Nat) (limit file : V)

def runOp8 (n : Nat) : Op8 → M V
  | .repr i => do pure (.str (← (opsG8 n).repr (.afut i)))
  | .stack i limit => (opsG8 n).meth (.afut i) .getStack [limit]
  | .print i limit file => taskPrintStack (opsG8 n) (g8c (opsG8 n)) i limit file

def runList8 (n : Nat) : List Op8 → CW → List Json → CW × List Json
  | [], w, log => (w, log)
  | op :: ops, w, log =>
    match runOp8 n op w with
    | (w', .ok v) => runList8 n ops w' (log ++ [Json.mkObj [("ok", enc8 w' 8 v)]])
    | (w', .error x) => runList8 n ops w' (log ++ [Json.mkObj [("err", enc8 w' 8 x)]])

def fsOf (s : String) : Except String FS :=
  match s with
  | "PENDING" => .ok .pending
  | "CANCELLED" => .ok .cancelled
  | "FINISHED" => .ok .finished
  | s => .error s!"bad state {s}"

def runCaseG8 (j : Json) : Except String Json := do
  let arr (k : String) : Except String (List Json) := do
    match j.getObjVal? k with
    | .ok a => pure (← a.getArr?).toList
    | .error _ => pure []
  -- group-8 objects
  let o8s ← (← arr "o8").mapM fun o => do
    let cls ← (← field o "cls").getStr?
    let logged ← (← field o "logged").getBool?
    let attrs ← (← (← field o "attrs").getArr?).toList.mapM fun p => do
      let q ← p.getArr?
      pure ((← (q.getD 0 .null).getStr?), (← (q.getD 1 .null).getArr?).toList)
    pure (cls, logged, attrs)
  let cos : Nat → Bool := fun k => match o8s[k]? with
    | some (c, _, _) => c == "C8"
    | none => false
  let d := dec8 cos
  let o8t ← o8s.mapM fun (cls, logged, attrs) => do
    let attrs ← attrs.mapM fun (nm, ans) => do
      let ans ← ans.mapM fun a => do
        match a.getObjVal? "v" with
        | .ok v => pure (AR.val (← d v))
        | .error _ => pure (AR.err (← ecls8 (← (← field a "e").getStr?)))
      pure (nm, ans)
    pure ({ cls, logged, attrs } : O8)
  let excs ← (← arr "excs").mapM fun e => do
    let cls ← ecls8 (← (← field e "cls").getStr?)
    let args ← (← (← field e "args").getArr?).toList.mapM d
    let tb ← d (← field e "tb")
    pure ({ cls, args, tb } : ExcR)
  let tks ← (← arr "tasks").mapM fun t => do
    let st ← fsOf (← (← field t "st").getStr?)
    let result ← d (← field t "result")
    let exc ← d (← field t "exc")
    let cbs ← (← (← field t "cbs").getArr?).toList.mapM fun c => do pure (V.ucb (← c.getNat?), V.none)
    let src ← (← (← field t "src").getArr?).toList.mapM fun p => do
      let q ← p.getArr?
      pure ((← (q.getD 0 .null).getStr?), (← (q.getD 1 .null).getInt?))
    let name ← d (← field t "name")
    let nc ← (← field t "nc").getInt?
    let waiter ← d (← field t "waiter")
    let coro ← d (← field t "coro")
    pure (({ name := "Task", st, result, exc, cbs := none, srcTb := src } : AF), cbs,
      ({ isTask := true, py8 := true, logDestroy := false, name, ncancel := nc, waiter, coro } : TK))
  let lcs ← (← arr "lc").mapM fun e => do
    let q ← e.getArr?
    let fn ← d (q.getD 0 .null)
    let ln ← d (q.getD 1 .null)
    let r := q.getD 2 .null
    match r.getObjVal? "s" with
    | .ok s => pure ((fn, ln), (Except.ok (← s.getStr?) : Except ECls String))
    | .error _ => pure ((fn, ln), Except.error (← ecls8 (← (← field r "e").getStr?)))
  let chk ← (← arr "chk").mapM fun e => do
    let q ← e.getArr?
    pure ((← d (q.getD 0 .null)), (← ecls8 (← (q.getD 1 .null).getStr?)))
  let wf ← (← arr "wfail").mapM fun e => do
    let q ← e.getArr?
    pure ((← (q.getD 0 .null).getNat?), (← (q.getD 1 .null).getNat?), (← ecls8 (← (q.getD 2 .null).getStr?)))
  let ops ← (← arr "ops").mapM fun o => do
    let q ← o.getArr?
    let i ← (q.getD 1 .null).getNat?
    match ← (q.getD 0 .null).getStr? with
    | "repr" => pure (Op8.repr i)
    | "stack" => pure (.stack i (← d (q.getD 2 .null)))
    | "print" => pure (.print i (← d (q.getD 2 .null)) (← d (q.getD 3 .null)))
    | s => throw s!"bad op {s}"
  let w0 : CW := {}
  let w0 : CW := { w0 with
    af := fun i => { (tks.getD i default).1 with cbs := some i }
    naf := tks.length
    cbl := fun i => (tks.getD i default).2.1
    ncbl := tks.length
    tk := fun i => (tks.getD i default).2.2
    ex := fun j => excs.getD j { cls := .runtime }
    nex := excs.length
    o8 := fun k => o8t.getD k {}
    lcGet := fun fn ln _ => match lcs.find? (fun p => p.1 == (fn, ln)) with
      | some p => p.2
      | none => .ok ""
    lcChk := fun fn => (chk.find? (·.1 == fn)).map Prod.snd
    wfail := fun k => (wf.find? (·.1 == k)).map fun p => (p.2.1, p.2.2)
    sout := ← d (← field j "sout")
    serr := ← d (← field j "serr") }
  let (w, log) := runList8 60 ops w0 []
  return Json.mkObj [("ok", Json.mkObj [("log", Json.arr log.toArray),
    ("galog", Json.arr (w.galog.map fun (k, n) => Json.arr #[toJson k, toJson n]).toArray),
    ("lclog", Json.arr (w.lclog.map fun l => Json.arr (l.map (enc8 w 8)).toArray).toArray),
    ("wlog", Json.arr (w.wlog.map fun (k, s) => Json.arr #[toJson k, toJson s]).toArray)])]

end PyLean.AsyncioFut.H
