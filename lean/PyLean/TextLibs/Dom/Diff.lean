import PyLean.DiffCore
import PyLean.TextLibs.Dom.Tree

/-! `dom.*` difftest cases, see difftest/textlibs_dom.py: a heap, and operations one after another; after each the result and the nodes that changed. -/

namespace PyLean.TextLibs.Dom

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli

def jt (t : T) : Json := toJson (String.ofList (t.map Char.ofNat))
def jo (f : α → Json) : Option α → Json | none => .null | some a => f a
def jn (n : Nat) : Json := toJson n
def jp (l : List Json) : Json := .arr l.toArray
def jnd (x : Nd) : Json := jp [jn x.ty, jt x.name, jt x.data, jo jt x.ns, jo jt x.pre, jo (fun o => jp [jo jt o]) x.loc,
  jo jn x.parent, jo jn x.prev, jo jn x.next, jo jn x.doc, jp (x.kids.map jn),
  jo (fun l => jp (l.map fun p => jp [jt p.1, jn p.2])) x.attrs, jo (fun l => jp (l.map fun p => jp [jo jt p.1.1, jo jt p.1.2, jn p.2])) x.attrsNS,
  toJson x.magic, jo jn x.owner, toJson x.isId, toJson x.spec, jp (x.cache.map fun p => jp [jt p.1, jn p.2]), jo (fun l => jp (l.map jn)) x.stack, toJson x.count, jo jn x.doctype]
def ls (j : Json) : Except String (List Json) := do return (← j.getArr?).toList
def rt (j : Json) : Except String T := do return cs (← j.getStr?)
def ro (f : Json → Except String α) (j : Json) : Except String (Option α) := if j == .null then .ok none else some <$> f j
def rl (f : Json → Except String α) (j : Json) : Except String (List α) := do (← ls j).mapM f
def rn : Json → Except String Nat := Json.getNat?
def ix (j : Json) (i : Nat) : Except String Json := j.getArrVal? i
def rnd (j : Json) : Except String Nd := do
  let loc ← ro (fun j => do ro rt (← ix j 0)) (← ix j 5)
  let attrs ← ro (rl fun p => do return (← rt (← ix p 0), ← rn (← ix p 1))) (← ix j 11)
  let ns ← ro (rl fun p => do return ((← ro rt (← ix p 0), ← ro rt (← ix p 1)), ← rn (← ix p 2))) (← ix j 12)
  let cache ← rl (fun p => do return (← rt (← ix p 0), ← rn (← ix p 1))) (← ix j 17)
  return ⟨← rn (← ix j 0), ← rt (← ix j 1), ← rt (← ix j 2), ← ro rt (← ix j 3), ← ro rt (← ix j 4), loc, ← ro rn (← ix j 6), ← ro rn (← ix j 7), ← ro rn (← ix j 8), ← ro rn (← ix j 9),
    ← rl rn (← ix j 10), attrs, ns, ← (← ix j 13).getInt?, ← ro rn (← ix j 14), ← (← ix j 15).getBool?, ← (← ix j 16).getBool?, cache, ← ro (rl rn) (← ix j 18), ← (← ix j 19).getInt?, ← ro rn (← ix j 20)⟩
def je (e : E) : Json := jp [toJson "exc", toJson e.cls, jp (e.args.map fun | .s t => jt t | .p a b => jp [jo jt a, jo jt b])]
def fuelD : Nat := 60
/-- An operation by its name, with the arguments in JSON -/
def step (op : String) (a : Json) (h : H) : Except String (Except E Json × H) := do
  let n (i : Nat) : Except String Nat := do rn (← ix a i)
  let on (i : Nat) : Except String (Option Nat) := do ro rn (← ix a i)
  let ret {α : Type} (f : α → Json) (r : R α) : Except E Json × H := (r.1.map f, r.2)
  match op with
  | "removeChild" => return ret jn (removeChild (← n 1) (← n 2) h)
  | "appendChild" => return ret jn (appendChild fuelD (← n 1) (← n 2) h)
  | "insertBefore" => return ret jn (insertBefore fuelD (← n 1) (← n 2) (← on 3) h)
  | "replaceChild" => return ret (jo jn) (replaceChild fuelD (← n 1) (← n 2) (← n 3) h)
  | _ => throw s!"unknown operation {op}"
def runDom (j : Json) : Except String Json := do
  let mut nodes := (← (← ls (← field j "heap")).mapM rnd).toArray
  let mut out : Array Json := #[]
  for a in ← ls (← field j "ops") do
    let cur := nodes
    let h : H := ⟨fun i => cur[i]?.getD {}, cur.size⟩
    let (r, h') ← step (← (← ix a 0).getStr?) a h
    nodes := (List.range h'.top).toArray.map h'.nd
    let ch := (List.range h'.top).filter fun i => cur[i]? ≠ some (h'.nd i)
    out := out.push (jp [match r with | .ok v => jp [toJson "ok", v] | .error e => je e, jp (ch.map fun i => jp [jn i, jnd (h'.nd i)])])
  return Json.mkObj [("ok", .arr out)]
def run (fn : String) (j : Json) : Except String Json :=
  if fn.startsWith "dom.seq" then runDom j else throw s!"unknown {fn}"
end PyLean.TextLibs.Dom
