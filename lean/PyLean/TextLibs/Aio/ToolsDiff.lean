import PyLean.TextLibs.Aio.ToolsRun
import PyLean.TextLibs.Aio.ReplMainDiff

/-! Handler for the cases of difftest/textlibs_aiotools.py -/

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

namespace Tools
def keyOf : V → Option Key | .int i => some (.int i) | .str t => some (.str t) | _ => none
def ofKey : Key → V | .int i => .int i | .str t => .str t
def elemOf : V → Option Elem
  | .str t => some (.text t)
  | v => match v.members with
    | some [.str f, .none, .str n] => some (.frame ⟨f, none, n⟩)
    | some [.str f, .cons .none .nil, .str n] => some (.frame ⟨f, some none, n⟩)
    | some [.str f, .cons (.int i) .nil, .str n] => some (.frame ⟨f, some (some i), n⟩)
    | _ => none
def listAs {α : Type} (f : V → Option α) (v : V) : Option (List α) := v.members.bind fun l => l.mapM f
def coroOf (v : V) : Option Coro := match v.members with | some [s, n] => do return ⟨← listAs elemOf s, ← keyOf n⟩ | _ => none
def taskOf (v : V) : Option Task := match v.members with | some [i, .str n, c, a] => do return ⟨← keyOf i, n, ← listAs coroOf c, ← listAs coroOf a⟩ | _ => none
def threadOf (v : V) : Option Thread := match v.members with | some [.int i, t] => do return ⟨i, ← listAs taskOf t⟩ | _ => none
def texts' (v : V) : Option (List T) := listAs (fun v => match v with | .str t => some t | _ => none) v
def awaitOf (v : V) : Option (Key × List T × Key) := match v.members with | some [p, s, c] => do return (← keyOf p, ← texts' s, ← keyOf c) | _ => none
def namePair (v : V) : Option (Key × T) := match v.members with | some [k, .str t] => do return (← keyOf k, t) | _ => none
def stackPair (v : V) : Option (Key × List T) := match v.members with | some [k, t] => do return (← keyOf k, ← texts' t) | _ => none
def setPair (v : V) : Option (Key × List Key) := match v.members with | some [k, l] => do return (← keyOf k, ← listAs keyOf l) | _ => none
def ofTexts (l : List T) : V := V.list (l.map .str)
def ofNames (l : List (Key × T)) : V := V.list (l.map fun p => V.list [ofKey p.1, .str p.2])
def ofKeys (l : List Key) : V := V.list (l.map ofKey)
def ofIx (i : Ix) : V := V.list [ofNames i.names, V.list (i.awaits.map fun a => V.list [ofKey a.1, ofTexts a.2.1, ofKey a.2.2]), V.list (i.stacks.map fun p => V.list [ofKey p.1, ofTexts p.2])]
def ofNode : Node → V | .task k => V.list [st "TASK", ofKey k] | .cor n => V.list [st "COROUTINE", .str (cs "c" ++ Bd.num n)]
def nodeOf' (v : V) : Option Node := match v.members with
  | some [.str t, k] => if t = cs "TASK" then (keyOf k).map .task else match k with | .int (.ofNat n) => some (.cor n) | _ => none
  | _ => none
def ofTree (t : List (Node × T) × List (Node × List Node)) : V := V.list [V.list (t.1.map fun p => V.list [ofNode p.1, .str p.2]), V.list (t.2.map fun p => V.list [ofNode p.1, V.list (p.2.map ofNode)])]
def ofRow (r : Row) : V := V.list [.int r.thread, .str r.task, .str r.name, .str r.stack, .str r.chain, .str r.awaiter, .str r.parent]
def ofShown : Option Shown → V
  | some (.cycle c n) => V.list [st "cycle", V.list (c.map ofKeys), ofNames n]
  | some (.trees l) => V.list [st "trees", V.list (l.map ofTexts)]
  | some (.noKey _) => st "KeyError"
  | none => st "the bound was not enough"
/-- A set is written in the order of its keys as texts. -/
def keyLe (a b : Key) : Bool := match a, b with | .int i, .int j => decide (i ≤ j) | .int _, .str _ => true | .str _, .int _ => false | .str s, .str t => decide (s ≤ t)
end Tools
open Tools in
def kopData (s : String) (args : List V) : Option (M V) := do
  let give := fun v : V => (return v : M V)
  match s, args with
  | "artEntry", [e] => return give (.str (fmtEntry (← elemOf e)))
  | "artIndex", [r] => return give (ofIx (index (← listAs threadOf r)))
  | "artGraph", [a] => return give (V.list ((taskGraph (← listAs awaitOf a)).map fun p => V.list [ofKey p.1, ofKeys (p.2.mergeSort keyLe)]))
  | "artBuild", [n, a, t] => return give (ofTree (buildTree ⟨← listAs namePair n, ← listAs awaitOf a, ← listAs stackPair t⟩))
  | "artRoots", [l, k] => do
    let l ← listAs (fun v => match v.members with | some [n, .str t] => do return (← nodeOf' n, t) | _ => none) l
    let k ← listAs (fun v => match v.members with | some [n, c] => do return (← nodeOf' n, ← listAs nodeOf' c) | _ => none) k
    return give (V.list ((roots l k).map ofNode))
  | "artFind", [g] => return give (match findCycles (← listAs setPair g) with | some c => V.list (c.map ofKeys) | none => st "the bound was not enough")
  | "artRows", [r] => do
    let r ← listAs threadOf r
    return (match buildTable r with | .ok l => return V.list (l.map ofRow) | .error e => raise e)
  | "artAsync", [r, te, ce, o] => do
    let r ← listAs threadOf r
    let o ← listAs setPair o
    let opt := fun v : V => match v with | .cons (.str t) .nil => some (Mark.text t) | .cons .none .nil => some .none | .cons (.bool b) .nil => some (.bool b) | .cons (.int i) .nil => some (.int i) | .cons (.cons (.str t) .nil) .nil => some (.other t) | _ => none
    return give (ofShown (buildAsync 2000 ⟨r, opt te, opt ce, fun k l => (dget o k).getD l⟩))
  | "artTell", [c, n] => do
    let c ← listAs (listAs keyOf) c
    let n ← listAs namePair n
    return fun w s => match (tvTell ⟨c, n⟩).run 3000 w s with | some r => r | none => (.ok (st "the bound was not enough"), s)
  | _, _ => none
/-- The exceptions of the test have the text mN when N others came before them, which are RuntimeErrors with the texts cN-1 to c0. -/
def ctxOf (e : X) : List X := match e.text with
  | [109, d] => (List.range (d - 48)).reverse.map fun i => builtinX "RuntimeError" [] [99, 48 + i]
  | _ => []
/-- Lib/asyncio/tools.py -/
def kopTools (j : Json) (s : String) (args : List V) : Except String (M V) := do
  let o ← left j
  let x := fun i => sixth o i
  let go := fun p : L V => (return total fun w s => p.run 3000 w s : Except String (M V))
  match s, args with
  | "artCycle", [o, c, n] => go (tvCycle (o, c, n))
  | "artAll", [p] => go (tvAll p)
  | "artHelp", [] => go (tvHelp [])
  | "artAsk", [p] => go (tvAsk ⟨p, x 0, ctxOf⟩)
  | "artTable", [p] => go (tvTable (p, x 0))
  | "artTree", [p] => go (tvTree (p, x 0))
  | s, args => match kopData s args with | some m => return m | none => throw s
end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
