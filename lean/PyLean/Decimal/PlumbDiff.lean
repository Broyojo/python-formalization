import PyLean.DiffCore
import PyLean.Decimal.Plumbing
import PyLean.Decimal.DecMisc
import PyLean.Decimal.IsInt

/-!
Difftest driver for the context plumbing by identity (`Plumbing.lean`): a program of
operations on `_pydecimal` contexts and managers, run on the heap model, with every result and
the final state (each context's attributes, the dicts and lists it shares, the current context)
reported. Also the small `Decimal` functions of `DecMisc.lean`.
-/

namespace PyLean.Decimal

open Lean PyLean PyLean.Diff PyLean.Binary64

/-- A signal by its class name. -/
def sigByName (s : String) : Except String Signal :=
  match pySignals.find? (fun t => t.name == s) with
  | some t => pure t
  | none => throw s!"bad signal {s}"

/-- `d[key] = v` on a dict whose keys include `key`: the value replaced in place. -/
def dictSet (d : List (SigKey × SigVal)) (k : SigKey) (v : SigVal) : List (SigKey × SigVal) :=
  d.map (fun p => if p.1 = k then (k, v) else p)

/-- The machine: the heap, the contexts and managers the program holds (`objs[i]`, `mgrs[i]`). -/
structure PState where
  h : Heap
  objs : Array Nat
  mgrs : Array Nat

def emptyHeap : Heap :=
  { ctxs := fun i => if i = 0 then some demoCellP else none, dicts := fun _ => zeroFlags
    lists := fun _ => [], mgrs := fun _ => none, next := 1, var := none, dc := 0, bc := 0, ec := 0 }
where demoCellP : CtxCell :=
  { prec := 28, rounding := .halfEven, emin := -999999, emax := 999999, capitals := 1, clamp := 0,
    flags := 0, traps := 0, ignored := 0 }

def sigList (l : List Signal) : CtxArg := .list (l.map SigKey.sig)

/-- The three templates as the driver makes them afresh for each program (the `Context(...)`
calls at _pydecimal.py:6229-6255), then the program's first context list. -/
def initHeap : Except String PState := do
  let mk (h : Heap) (a : HInit) : Except String (Nat × Heap) :=
    match hInit h a with
    | .ok r => pure r
    | .error _ => throw "template"
  let (d, h) ← mk emptyHeap
    { prec := .int 28, rounding := .str "ROUND_HALF_EVEN", emin := .int (-999999), emax := .int 999999,
      capitals := .int 1, clamp := .int 0, flags := .arg (.list []),
      traps := .arg (sigList [.divisionByZero, .overflow, .invalidOperation]) }
  let h := { h with dc := d }
  let (b, h) ← mk h
    { prec := .int 9, rounding := .str "ROUND_HALF_UP", flags := .arg (.list []),
      traps := .arg (sigList [.divisionByZero, .overflow, .invalidOperation, .clamped, .underflow]) }
  let (e, h) ← mk h { prec := .int 9, rounding := .str "ROUND_HALF_EVEN", flags := .arg (.list []), traps := .arg (.list []) }
  return { h := { h with bc := b, ec := e }, objs := #[d, b, e], mgrs := #[] }

/-- A context result: `["old", i]` for an object the program holds, else `["new", i]` after
holding it. -/
def holdCtx (s : PState) (c : Nat) : PState × Json :=
  match s.objs.toList.idxOf? c with
  | some i => (s, Json.arr #[toJson "old", toJson i])
  | none => ({ s with objs := s.objs.push c }, Json.arr #[toJson "new", toJson s.objs.size])

def errJ (e : PyExc) : Json := Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]
def okJ (v : Json) : Json := Json.mkObj [("ok", v)]

def plArgOf (j : Json) : Except String CtxArg := do
  match j with
  | .null => pure .none
  | .num _ => pure (.int (← j.getInt?))
  | .str s => pure (.str s)
  | .arr a => pure (sigList (← a.toList.mapM (fun x => do sigByName (← x.getStr?))))
  | _ => throw "bad arg"

def kwOf (j : Json) : Except String (List (String × CtxArg)) := do
  (← j.getArr?).toList.mapM fun p => do
    let q ← p.getArr?
    return ((← (q[0]!).getStr?), ← plArgOf q[1]!)

def hinitOf (kw : List (String × CtxArg)) : HInit :=
  kw.foldl (fun a (k, v) => match k with
    | "prec" => { a with prec := v } | "rounding" => { a with rounding := v }
    | "Emin" => { a with emin := v } | "Emax" => { a with emax := v }
    | "capitals" => { a with capitals := v } | "clamp" => { a with clamp := v }
    | "flags" => { a with flags := .arg v } | "traps" => { a with traps := .arg v }
    | _ => a) {}

def namesSet (d : List (SigKey × SigVal)) : List String :=
  (setKeys d).map (fun k => match k with | .sig s => s.name | _ => "?")

def roundJ : CtxArg → Json
  | .str s => toJson s
  | _ => toJson "?"

def obj (s : PState) (j : Json) : Except String Nat := do
  let i ← j.getNat?
  match s.objs[i % s.objs.size]? with
  | some c => pure c
  | none => throw "bad obj"

/-- One operation: the new state and its result. -/
def plumbStep (s : PState) (op : Json) : Except String (PState × Json) := do
  let a ← op.getArr?
  let o := a.getD 0 Json.null
  let n := (← o.getStr?)
  let h := s.h
  match n with
  | "ctx" =>
    let kw ← kwOf a[1]!
    match hInit h (hinitOf kw) with
    | .ok (c, h) => let (s, r) := holdCtx { s with h } c; pure (s, okJ r)
    | .error e => pure (s, errJ e)
  | "get" =>
    match hGetcontext h with
    | .ok (c, h) => let (s, r) := holdCtx { s with h } c; pure (s, okJ r)
    | .error e => pure (s, errJ e)
  | "set" =>
    match hSetcontext h (← obj s a[1]!) with
    | .ok h => pure ({ s with h }, okJ .null)
    | .error e => pure (s, errJ e)
  | "shallow" | "copy" =>
    let f := if n == "shallow" then hShallowCopy else hCopy
    match f h (← obj s a[1]!) with
    | .ok (c, h) => let (s, r) := holdCtx { s with h } c; pure (s, okJ r)
    | .error e => pure (s, errJ e)
  | "clearf" | "cleart" =>
    let f := if n == "clearf" then hClearFlags else hClearTraps
    match f h (← obj s a[1]!) with
    | .ok h => pure ({ s with h }, okJ .null)
    | .error e => pure (s, errJ e)
  | "ignall" | "ign" =>
    let c ← obj s a[1]!
    let r ← if n == "ignall" then pure (hIgnoreAllFlags h c)
      else do
        let fl ← (← a[2]!.getArr?).toList.mapM (fun x => do sigByName (← x.getStr?))
        pure (hIgnoreFlags h c fl)
    match r with
    | .ok (l, h) => pure ({ s with h }, okJ (toJson (l.map Signal.name)))
    | .error e => pure (s, errJ e)
  | "reg" =>
    let fl ← (← a[2]!.getArr?).toList.mapM (fun x => do
      match x with
      | .arr ys => pure (RegArg.seq (← ys.toList.mapM (fun y => do sigByName (← y.getStr?))))
      | _ => pure (RegArg.sig (← sigByName (← x.getStr?))))
    let (h, e) := hRegardFlags h (← obj s a[1]!) fl
    pure ({ s with h }, match e with | some e => errJ e | none => okJ .null)
  | "setflag" =>
    let c ← obj s a[1]!
    let sg ← sigByName (← a[2]!.getStr?)
    -- `"boom"`: an object whose `__bool__` raises `ZeroDivisionError('boom')` (dumped as false)
    let v : SigVal ← match a[3]! with
      | .str "boom" => pure { truth := false, boolErr := some (.zeroDivisionError "boom") }
      | j => do pure { truth := (← j.getBool?) }
    match h.ctxs c with
    | some cell => pure ({ s with h := h.setDict cell.flags (dictSet (h.dicts cell.flags) (.sig sg) v) }, okJ .null)
    | none => throw "setflag"
  | "attr" =>
    let name ← a[2]!.getStr?
    match hSetattr h (← obj s a[1]!) name (.arg (← plArgOf a[3]!)) with
    | .ok h => pure ({ s with h }, okJ .null)
    | .error e => pure (s, errJ e)
  | "round" =>
    match hSetRounding h (← obj s a[1]!) (← plArgOf a[2]!) with
    | .ok (r, h) => pure ({ s with h }, okJ (roundJ r))
    | .error e => pure (s, errJ e)
  | "local" =>
    let ctx ← match a[1]! with
      | .null => pure none
      | j => some <$> obj s j
    let kw ← kwOf a[2]!
    match hLocalcontextSt h ctx (kw.map (fun (k, v) => (k, HArg.arg v))) with
    | .ok (m, h) => pure ({ s with h, mgrs := s.mgrs.push m }, okJ (toJson s.mgrs.size))
    | .error (e, h) => pure ({ s with h }, errJ e)
  | "enter" =>
    if s.mgrs.size = 0 then return (s, okJ .null)
    let m ← match s.mgrs[(← a[1]!.getNat?) % s.mgrs.size]? with | some m => pure m | none => throw "mgr"
    match hMgrEnter h m with
    | .ok (c, h) => let (s, r) := holdCtx { s with h } c; pure (s, okJ r)
    | .error e => pure (s, errJ e)
  | "exit" =>
    if s.mgrs.size = 0 then return (s, okJ .null)
    let m ← match s.mgrs[(← a[1]!.getNat?) % s.mgrs.size]? with | some m => pure m | none => throw "mgr"
    match hMgrExit h m with
    | .ok h => pure ({ s with h }, okJ .null)
    | .error e => pure (s, errJ e)
  | "repr" =>
    pure (s, encPy (fun (r : String) => toJson r) (hRepr (fun _ => .ok "?") h (← obj s a[1]!)))
  | "reduce" =>
    pure (s, encPy (fun (p : Nat × ReduceArgs) => let r := p.2; Json.arr #[toJson r.prec, roundJ r.rounding, toJson r.emin,
      toJson r.emax, toJson r.capitals, toJson r.clamp,
      toJson (r.flags.map (fun k => match k with | .sig s => s.name | _ => "?")),
      toJson (r.traps.map (fun k => match k with | .sig s => s.name | _ => "?"))])
      (hReduce (fun _ => 0) h (← obj s a[1]!)))
  | "del" =>
    pure (s, encPy (fun (_ : Unit) => Json.null) (pyDelattrMsg (← a[1]!.getStr?)))
  | _ => throw s!"bad op {n}"

/-- The state at the end: each held context's attributes, its flags and traps by dict identity
(the index of the first held context with the same dict object) and contents, its ignored list,
and the index of the current context (`-1`: none, `-2`: an object not held). -/
def plumbDump (s : PState) : Json :=
  let firstWith (f : CtxCell → Nat) (v : Nat) : Nat :=
    (s.objs.toList.findIdx? (fun c => match s.h.ctxs c with | some x => f x == v | none => false)).getD 0
  let cs := s.objs.toList.map fun c =>
    match s.h.ctxs c with
    | some x => Json.arr #[toJson x.prec, toJson x.rounding.name, toJson x.emin, toJson x.emax,
        toJson x.capitals, toJson x.clamp,
        toJson (namesSet (s.h.dicts x.flags)), toJson (namesSet (s.h.dicts x.traps)),
        toJson ((s.h.lists x.ignored).map Signal.name),
        toJson (firstWith CtxCell.flags x.flags), toJson (firstWith CtxCell.traps x.traps),
        toJson (firstWith CtxCell.ignored x.ignored)]
    | none => Json.null
  let cur : Int := match s.h.var with
    | none => -1
    | some v => match s.objs.toList.idxOf? v with | some i => i | none => -2
  Json.arr #[Json.arr cs.toArray, toJson cur]

def runPlumb (j : Json) : Except String Json := do
  let arr ← (← field j "ops").getArr?
  let s0 ← initHeap
  let ops ← arr.toList.foldlM (init := (s0, ([] : List Json)))
    fun (acc : PState × List Json) op => do
      let (s, out) := acc
      let (s, r) ← plumbStep s op
      return (s, out ++ [r])
  return okJ (Json.arr #[Json.arr ops.2.toArray, plumbDump ops.1])

/-! ## The small `Decimal` functions -/

def f64J (x : F64) : Json := toJson (toString x.bits)

def runMisc (fn : String) (j : Json) (d : Dec) : Except String Json := do
  match fn with
  | "float" => return encPy f64J (decFloat (exactSelf d))
  | "isint" => return okJ (toJson (isIntegerD d))
  | "iseven" => return encPy (fun (b : Bool) => toJson b) (isEvenD d)
  | "complex" => return encPy (fun (p : F64 × F64) => Json.arr #[f64J p.1, f64J p.2]) (decComplex (exactSelf d))
  | "reduce" => return encPy (fun (p : ClsId × List Char) => toJson (String.ofList p.2)) (decReduce (exactSelf d))
  | "triple" =>
    let cs := (← getStr j "co").toList
    let o := (pyDecFromTriple (← getBool j "sign") cs (.num (← getInt j "e"))).1
    return encPy (fun (s : List Char) => toJson (String.ofList s)) (pyStrObj o)
  | "workrep" =>
    let v (k : String) : Except String WVal := do
      let x ← field j k
      match x with
      | .null => pure .none
      | _ =>
        let q ← x.getArr?
        let tag ← (q[0]!).getStr?
        if tag == "pow" then pure (.int ((← (q[1]!).getInt?) * 10 ^ (← (q[2]!).getNat?)))
        else
          let t ← (q[1]!).getStr?
          if tag == "str" then pure (.str (t.toList.map Char.toNat))
          else pure (.int (t.toInt?.getD 0))
    let r ← (do return workRepRepr (← v "s") (← v "i") (← v "x"))
    return encPy (fun (s : List Nat) => toJson (String.ofList (s.map Char.ofNat))) r
  | "getattr" =>
    let name := (← getStr j "name").toList.map Char.toNat
    let warnRaises ← getBool j "raise"
    let warn : WarnCall → Py Unit := fun w =>
      if warnRaises then .error (.named w.category w.msg) else .ok ()
    return encPy (fun (s : String) => toJson s) (pyModGetattr warn name)
  | "cgetattr" =>
    let warnRaises ← getBool j "raise"
    let warn : WarnCall → Py Unit := fun w =>
      if warnRaises then .error (.named w.category w.msg) else .ok ()
    let lit (t : String) : List Nat := t.toList.map Char.toNat
    let args ← (← (← field j "args").getArr?).toList.mapM (fun x => do
      let q ← x.getArr?
      let tag ← (q[0]!).getStr?
      let t := ((q.getD 1 (Json.str "")).getStr?).toOption.getD ""
      match tag with
      | "str" | "sub" => pure (GetattrArg.str (lit t) (.ok (UnicodeObj.unicodeRepr (lit t))))
      | "subrepr" => pure (GetattrArg.str (lit t) (.ok (lit "R!")))
      | "subbad" => pure (GetattrArg.str (lit t) (.error (.valueError "boom")))
      | "int" => pure (GetattrArg.other (.ok (lit t)))
      | "badrepr" => pure (GetattrArg.other (.error (.valueError "boom")))
      | _ => throw s!"bad getattr arg {tag}")
    return encPy (fun (s : String) => toJson s) (cModGetattr warn args)
  | _ => throw s!"unknown misc {fn}"

end PyLean.Decimal
