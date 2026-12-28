import PyLean.TextLibs.Bd.Diff
import PyLean.TextLibs.Pdb.FindWrong

/-! `pdb.*` difftest cases, see difftest/textlibs_pdb.py -/

namespace PyLean.TextLibs.Pdb

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T E err rt ri ro rl rn rb jt jo jl ji jn je)

def rinstr (j : Json) : Except String Instr := do return ⟨← rt (← Dom.ix j 0), ← ro ri (← Dom.ix j 1)⟩
def rcode (j : Json) : Except String Code := do return ⟨← rt (← Dom.ix j 0), ← ri (← Dom.ix j 1), ← rl rinstr (← Dom.ix j 2)⟩
def rexc (j : Json) : Except String E := do return err (← j.getStr?) []
/-- An exception of the reading or of compile: its class; the arguments are those that the test got. -/
def jans (args : Bool) (r : Ans) : Json := match r with
  | .ok v => jo (fun p => jl [jt p.1, jt p.2.1, ji p.2.2]) v
  | .error e => jl [toJson "exc", toJson e.cls, if args = true then jl (e.args.map Bd.jarg) else .null]
def run (fn : String) (j : Json) : Except String Json := do
  let ok (v : Json) : Json := Json.mkObj [("ok", v)]
  match fn with
  | "pdb.first" => return ok (ji (ffel (← rcode (← field j "code"))))
  | "pdb.lasti" =>
    let l ← rl (fun p => do return (← ri (← Dom.ix p 0), ← ro ri (← Dom.ix p 1))) (← field j "starts")
    return ok (jl ((← rl ri (← field j "at")).map fun i => jo ji (lasti l i)))
  | "pdb.backend" =>
    let cur ← rt (← field j "cur")
    let (r, new) := setBackend (← rt (← field j "to")) cur
    return ok (jl [jt (getBackend cur).1, match r with | .ok () => .null | .error e => je e, jt (getBackend new).1, jn (rstrRepr 1)])
  | "pdb.find" =>
    let rcomp (r : Json) : Except String Comp := match r with
      | .null => pure Comp.exc
      | .str s => pure (Comp.base (err s []))
      | r => do let l ← rl rcode r; pure (Comp.code l)
    let table ← rl (fun p => do return (← rt (← Dom.ix p 0), ← rcomp (← Dom.ix p 1))) (← field j "table")
    let src ← field j "src"
    let lines ← rl rt (← Dom.ix src 1)
    let last ← ro rexc (← Dom.ix src 2)
    let s : Src := match ← (← Dom.ix src 0).getStr? with
      | "os" => .os
      | "bad" => .bad (last.getD (err "" []))
      | _ => .lines lines last
    -- A text that the test has not compiled is told apart from all else.
    let comp : T → Comp := fun t => match table.lookup t with | some c => c | none => .base (err "NOT IN THE TABLE" [])
    let file ← rt (← field j "file")
    let cache ← rl rt (← field j "cache")
    let bad := Comp.base (err "NOT ASKED" [])
    let r := findFunction ⟨fun f => if f = file then s else .bad (err "NOT ASKED" []), fun f => if f = file then cache else [], fun t f m => if f = file ∧ m = cs "exec" then comp t else bad⟩ (← rt (← field j "name")) file
    return ok (jl [jans false r, jl (lines.map fun l => toJson (isDef ((field j "name" >>= rt).toOption.getD []) l))])
  | x => throw x
end PyLean.TextLibs.Pdb
