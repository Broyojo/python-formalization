import PyLean.TextLibs.Dom.Diff
import PyLean.TextLibs.Dom.MendDtd
import PyLean.TextLibs.Dom.MendWrite
import PyLean.TextLibs.Dom.MendClone

/-! `dommend.*` difftest cases, see difftest/textlibs_dom_mend.py: one call on a heap with user data, entities, notations and infos of a DTD -/

namespace PyLean.TextLibs.Dom.Mend

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Dom PyLean.TextLibs.Dom.Easy

/-- The handlers of the test from number 10 on raise at some of the calls. -/
def testFails : Fl := fun c => if 10 ≤ c.h ∧ (c.h + c.op + c.key.length + c.data) % 4 = 0 then some (err "ValueError" s!"{c.h} {c.op}") else none
def rent (j : Json) : Except String Ent := do return (← rt (← ix j 0), ← rn (← ix j 1), ← ro rn (← ix j 2))
def jent (e : Ent) : Json := jp [jt e.1, jn e.2.1, jo jn e.2.2]
def jcall (c : Call) : Json := jp [jn c.h, jn c.op, jt c.key, jn c.data, jn c.src, jn c.dst]
def assoc (f : Json → Except String α) (d : α) (j : Json) : Except String (Nat → α) := do
  let l ← rl (fun p => do return (← rn (← ix p 0), ← f (← ix p 1))) j
  return fun i => ((l.find? fun p => p.1 = i).map (·.2)).getD d
/-- The handlers of the test for `_call_user_data_handler` by the number mod 4: nothing; raises; removes the user data of the node; adds an entry -/
def testAct : Act := fun c u => match c.h % 4 with
  | 1 => (some (err "ValueError" s!"{c.h} {c.op}"), u)
  | 2 => (none, none)
  | 3 => (none, some (let k := c.key ++ cs "x"; let l := u.getD []; if l.any (·.1 = k) then l.map fun e => if e.1 = k then (k, c.data + 1, none) else e else l ++ [(k, c.data + 1, none)]))
  | _ => (none, u)
def one1 (op : String) (a : Json) (x : X) (inf : Infs) : Except String (Except E Json × X) := do
  let n (i : Nat) : Except String Nat := do rn (← ix a i)
  let t (i : Nat) : Except String T := do rt (← ix a i)
  let ot (i : Nat) : Except String (Option T) := do ro rt (← ix a i)
  let b (i : Nat) : Except String Bool := do (← ix a i).getBool?
  let data (i : Nat) : Except String (T ⊕ Nat) := do match ← ot i with | some t => return .inl t | none => return .inr 0
  let ret {α : Type} (f : α → Json) (r : R α) : Except E Json × X := (r.1.map f, { x with h := r.2 })
  let retX {α : Type} (f : α → Json) (r : RX α) : Except E Json × X := (r.1.map f, r.2)
  let ju : Unit → Json := fun _ => .null
  match op with
  | "putAttr" => return (.ok .null, { x with h := putAttr (← n 0) (← n 1) x.h })
  | "setNamedItemNS" => return ret (jo jn) (setNamedItemNS (← n 0) (← n 1) (ensure (← n 0) x.h))
  | "setAttributeNS" => return ret ju (setAttributeNSI (inf (← n 0)) (← n 0) (← ot 1) (← t 2) (← t 3) x.h)
  | "removeAttribute" => return ret ju (removeByName (← n 0) (← t 1) x.h)
  | "removeAttributeNS" => return ret ju (removeByPair (← n 0) (← ot 1, ← ot 2) x.h)
  | "createTextNode" => return ret jn (createTextOf (← n 0) (← data 1) x.h)
  | "createCDATASection" => return ret jn (createCDATAOf (← n 0) (← data 1) x.h)
  | "writexml" =>
    let (r, w) := writeDoc fuelD (← n 0) (← t 1) (← t 2) (← t 3) (← ot 4) (← ro Json.getBool? (← ix a 5)) ([], x.h)
    return ((match r with | .ok () => .ok (jp [jt w.1, .null]) | .error e => .ok (jp [jt w.1, je e])), { x with h := w.2 })
  | "cloneType" => return retX (jo jn) (cloneType testFails (← n 0) (← b 1) x)
  | "clone" => return retX jn (cloneX testFails fuelD (← n 0) (← b 1) (← n 2) x)
  | "getElementById" => return ret (jo jn) (getById (← b 2) inf 400 (← n 0) (← t 1) x.h)
  | _ => throw s!"unknown {op}"
def runStep (j : Json) : Except String Json := do
  let nodes := (← (← ls (← field j "heap")).mapM rnd).toArray
  let h : H := ⟨fun i => nodes[i]?.getD {}, nodes.size⟩
  let x : X := { h := h, ents := ← assoc (rl rn) [] (← field j "ents"), nots := ← assoc (rl rn) [] (← field j "nots"), ud := ← assoc (ro (rl rent)) none (← field j "ud") }
  let il ← assoc (fun j => do return some (← rl rt j)) none (← field j "infos")
  let o ← field j "op"
  let (r, y) ← one1 (← (← ix o 0).getStr?) (← ix o 1) x fun i => (il i).map fun l t => l.any (· = t)
  let ns := (List.range y.h.top).toArray.map y.h.nd
  let ch := (List.range y.h.top).filter fun i => nodes[i]? ≠ some (ns[i]!)
  let ty := (List.range y.h.top).filter fun i => (ns[i]!).ty = 10
  return Json.mkObj [("ok", jp [match r with | .ok v => jp [toJson "ok", v] | .error e => je e, jp (ch.map fun i => jp [jn i, jnd (ns[i]!)]), jp (y.log.map jcall), jp (ty.map fun i => jp [jn i, jp ((y.ents i).map jn), jp ((y.nots i).map jn)])])]
def table (j : Json) : Except String (T → T) := do
  let l ← rl (fun p => do return (← rt (← ix p 0), ← rt (← ix p 1))) j
  return fun t => ((l.find? fun p => p.1 = t).map (·.2)).getD []
def runEasy (j : Json) : Except String Json := do
  let ok (v : Json) : Json := Json.mkObj [("ok", v)]
  match ← (← field j "op").getStr? with
  | "handler" =>
    let (r, u, l) := callHandler testAct (← rn (← field j "code")) (← rn (← field j "src")) (← rn (← field j "dst")) (← ro (rl rent) (← field j "ud")) []
    return ok (jp [match r with | .ok () => .null | .error e => je e, jo (fun l => jp (l.map jent)) u, jp (l.map jcall)])
  | "repr" => return ok (jt (infoRepr (← table (← field j "quote")) (← rt (← field j "cls")) (← ro rt (← field j "ns")) (← ro rt (← field j "name"))))
  | "doctype" =>
    let d := mkDoctype (← ro rt (← field j "name")) (← ro rn (← field j "pub")) (← ro rn (← field j "sys"))
    return ok (jp [jo jt d.name, jo jt d.nodeName, jo jn d.pub, jo jn d.sys, jo jt d.sub, jp (d.entities.map jn), jp (d.notations.map jn), jo jn d.doc, jo jn d.parent, jo jn d.prev, jo jn d.next])
  | "supported" =>
    let lower ← table (← field j "lower")
    let other ← field j "impl"
    let impl : T → Option T → Except E Bool := fun x v => match other with | .bool b => .ok b | .str s => .error (err "ValueError" s) | _ => .ok (hasFeature lower x v)
    return ok (match docSupported impl none (← rt (← field j "feature")) (← ro rt (← field j "version")) with | .ok b => toJson b | .error e => je e)
  | o => throw s!"unknown {o}"
def run (fn : String) (j : Json) : Except String Json := if fn.startsWith "dommend.easy" then runEasy j else runStep j
end PyLean.TextLibs.Dom.Mend
