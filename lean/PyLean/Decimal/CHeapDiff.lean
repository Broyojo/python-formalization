import PyLean.DiffCore
import PyLean.Decimal.ContextDiff
import PyLean.Decimal.CCtxSet

/-! Differential-testing handler `sdh`: a script of `SignalDict` and `Context` operations of the C
`_decimal` on one heap (CSdHeap.lean, CCtxSet.lean). Context `i` owns the `SignalDict`s `2*i` (traps)
and `2*i + 1` (flags); id 100 is `SignalDict()`. The answer is the outcome of every step, then every
live context, then the raw equality of every pair of live words. -/

namespace PyLean.Decimal

open Lean PyLean PyLean.Diff

def heapExc (e : PyExc) : Json := Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

def cresJ {α : Type} (f : α → Json) : CRes α → Json
  | .ok a => Json.mkObj [("ok", f a)]
  | .err e => heapExc e
  | .crash => Json.mkObj [("crash", toJson true)]

/-- A truth test: `"t"`, `"f"`, `"r"` (raises), or `["e", j, signal, bool, ret]`, which first runs
`ctx_j.flags[signal] = bool`. -/
def truthOf (j : Json) : Except String (SdHeap → SdHeap × Py Bool) := do
  let ret (s : String) : Py Bool :=
    if s == "t" then .ok true else if s == "f" then .ok false else .error (.named "RuntimeError" "boom")
  match j with
  | .str s => return fun h => (h, ret s)
  | _ =>
    let a ← j.getArr?
    let i ← (a[1]!).getNat?
    let k ← sigKeyOf a[2]!
    let b ← (a[3]!).getBool?
    let r ← (a[4]!).getStr?
    return fun h => ((sdSetitem h (2 * i + 1) k (some (fun h => (h, .ok b)))).1, ret r)

def anyDictOf (j : Json) : Except String (AnyDict SdHeap) := do
  let items ← (← j.getArr?).toList.mapM (fun p => do
    let q ← p.getArr?
    return ((← sigKeyOf q[0]!), (← truthOf q[1]!)))
  return { size := fun _ => items.length
           lookup := fun s h => (h, .ok ((items.find? (fun p => p.1 == .sig s)).map (·.2))) }

def setValOf (j : Json) : Except String SetVal := do
  match j with
  | .arr a =>
    match (a[0]!).getStr? with
    | .ok "sd" => return .sd (← (a[1]!).getNat?)
    | .ok "sdict" => return .dict (← anyDictOf a[1]!)
    | _ => return .val (← ctxArgOf j)
  | _ => return .val (← ctxArgOf j)

/-- `PyObject_GenericSetAttr` on a plain `Context` for the names the script uses beyond the getset
table. -/
def restSet : GenericSet := fun h _ name _ =>
  match name with
  | .str "copy" => (h, .err (.named "AttributeError" "'decimal.Context' object attribute 'copy' is read-only"))
  | .str s => (h, .err (.named "AttributeError" s!"'decimal.Context' object has no attribute '{s}'"))
  | .other => (h, .err (.typeError "attribute name must be string, not 'int'"))

def attrNameOf (j : Json) : AttrName :=
  match j with
  | .str s => .str s
  | _ => .other

def unitJ (_ : Unit) : Json := Json.null

def sdhStep (tmpl : CContext) (n : Nat) (h : SdHeap) (j : Json) : Except String (Nat × SdHeap × Json) := do
  let a ← j.getArr?
  let nat (i : Nat) : Except String Nat := (a[i]!).getNat?
  let done (r : SdHeap × CRes Unit) : Except String (Nat × SdHeap × Json) := return (n, r.1, cresJ unitJ r.2)
  match ← (a[0]!).getStr? with
  | "new" => return (n + 1, contextNewH (some tmpl) h n (2 * n) (2 * n + 1) (), cresJ unitJ (.ok ()))
  | "init" =>
    let kw := a[2]!
    let get (k : String) : Except String SetVal := match kw.getObjVal? k with
      | .ok v => setValOf v
      | .error _ => return .val .none
    done (contextInitH h (← nat 1)
      { prec := ← get "prec", rounding := ← get "rounding", emin := ← get "Emin", emax := ← get "Emax",
        capitals := ← get "capitals", clamp := ← get "clamp", flags := ← get "flags", traps := ← get "traps" })
  | "attr" => done (contextSetattrH (ctxGeneric restSet) h (← nat 1) (attrNameOf a[2]!) (some (← setValOf a[3]!)))
  | "del" => done (contextSetattrH (ctxGeneric restSet) h (← nat 1) (attrNameOf a[2]!) none)
  | "null" =>
    let some set := ctxGetset (← (a[2]!).getStr?) | throw "null: not a getset name"
    done (ctxNumSetter set h (← nat 1) none)
  | "act" =>
    let i ← nat 1
    let some c := h.ctxs i | throw "act on a dead context"
    return (n, h.setCtx i { c with status := orBits c.status (actionBits (← (a[2]!).getStr?)) }, cresJ unitJ (.ok ()))
  | "get" => return (n, h, match sdGetitem h (← nat 1) (← sigKeyOf a[2]!) with
      | .ok b => cresJ toJson (.ok b)
      | .error e => heapExc e)
  | "set" => done (sdSetitem h (← nat 1) (← sigKeyOf a[2]!) (some (← truthOf a[3]!)))
  | "dels" => done (sdSetitem h (← nat 1) (← sigKeyOf a[2]!) none)
  | "cmp" =>
    let op : SdCmp := match ← (a[2]!).getStr? with
      | "eq" => .eq | "ne" => .ne | "lt" => .lt | "le" => .le | "gt" => .gt | _ => .ge
    let w ← (a[3]!).getArr?
    let rhs : SdRhs ← match ← (w[0]!).getStr? with
      | "sd" => pure (.sd (← (w[1]!).getNat?))
      | "sdict" => pure (.dict (← anyDictOf w[1]!))
      | _ => pure (.other (["[]", "0.0", "''", "()"].contains (← (w[1]!).getStr?)))
    let r := sdRichcompare h (← nat 1) rhs op
    return (n, r.1, cresJ (fun (o : Option Bool) => match o with
      | some b => toJson b
      | none => toJson "NotImplemented") r.2)
  | "dealloc" => return (n, contextDeallocH h (← nat 1), cresJ unitJ (.ok ()))
  | s => throw s!"unknown sdh step {s}"

def runSdh (j : Json) : Except String Json := do
  let (_, tmpl) ← templateOf (← j.getObjVal? "tmpl")
  let mut h : SdHeap := { ctxs := fun _ => none, trapsOf := fun _ => 0, flagsOf := fun _ => 0, sds := fun _ => none }
  let mut n := 0
  let mut out : List Json := []
  for s in (← (← j.getObjVal? "steps").getArr?).toList do
    let (n', h', r) ← sdhStep tmpl n h s
    n := n'
    h := h'
    out := out ++ [r]
  let ctxs := (List.range n).map (fun i => match h.ctxs i with
    | some c => encCContext c
    | none => Json.null)
  let words := (List.range (2 * n)).filterMap h.view
  let eqs := words.map (fun a => words.map (wordEq a))
  return Json.mkObj [("ok", Json.arr #[toJson out, toJson ctxs, toJson eqs])]

end PyLean.Decimal
