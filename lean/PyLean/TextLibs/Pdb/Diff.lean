import PyLean.TextLibs.Bd.Diff
import PyLean.TextLibs.Pdb.FindWrong
import PyLean.TextLibs.Pdb.Cmd

/-! `pdb.*` difftest cases, see difftest/textlibs_pdb.py -/

namespace PyLean.TextLibs.Pdb

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (W T E err ri ro rl rn rb jo jl ji jn je)
/-- A text; one with a lone surrogate comes, and goes back, as an object with its code points. -/
def rt (j : Json) : Except String T := match j with | .str _ => Dom.rt j | j => do rl rn (← field j "u")
def jt (t : T) : Json := if t.any (fun c => 0xd800 ≤ c && c < 0xe000) then Json.mkObj [("u", jl (t.map jn))] else Dom.jt t

def rinstr (j : Json) : Except String Instr := do return ⟨← rt (← Dom.ix j 0), ← ro ri (← Dom.ix j 1)⟩
def rcode (j : Json) : Except String Code := do return ⟨← rt (← Dom.ix j 0), ← ri (← Dom.ix j 1), ← rl rinstr (← Dom.ix j 2)⟩
def rexc (j : Json) : Except String E := do return err (← j.getStr?) []
/-- An exception of the reading or of compile: its class; the arguments are those that the test got. -/
def jans (args : Bool) (r : Ans) : Json := match r with
  | .ok v => jo (fun p => jl [jt p.1, jt p.2.1, ji p.2.2]) v
  | .error e => jl [toJson "exc", toJson e.cls, if args = true then jl (e.args.map Bd.jarg) else .null]
/-! ### The commands -/
def rcodeO (j : Json) : Except String CodeO := do return ⟨← rt (← Dom.ix j 0), ← rcode (← Dom.ix j 1)⟩
def rlook (f : Json → Except String α) (j : Json) : Except String (Look α) := match j with
  | .str "no" => pure .no
  | .str _ => pure .raises
  | j => .has <$> f j
def robj1 (j : Json) (f : Look Obj) : Except String Obj := do return .mk f (← rlook rcodeO (← Dom.ix j 1)) (← rlook (fun j => do rn (← Dom.ix j 0)) (← Dom.ix j 2))
def robj (j : Json) : Except String Obj := do robj1 j (← rlook (fun j => robj1 j .no) (← Dom.ix j 0))
def rraised (j : Json) : Except String Raised := do return ⟨⟨← (← Dom.ix j 0).getStr?, []⟩, ← rb (← Dom.ix j 1), ← rl rt (← Dom.ix j 2)⟩
def rpair (f : Json → Except String α) (g : Json → Except String β) (j : Json) : Except String (α × β) := do return (← f (← Dom.ix j 0), ← g (← Dom.ix j 1))
abbrev Op := C Json
def unit (c : C Unit) : Op := do c; return .null
def rop (env : Env) (j : Json) : Except String Op := do
  let t (i : Nat) := do rt (← Dom.ix j i)
  let place (r : Option (T × T × Int)) : Json := jo (fun p => jl [jt p.1, jt p.2.1, ji p.2.2]) r
  match ← (← Dom.ix j 0).getStr? with
  | "break" => return unit (doBreak env 9 (← t 1))
  | "tbreak" => return unit (doTbreak env 9 (← t 1))
  | "enable" => return unit (doEnable env (← t 1))
  | "disable" => return unit (doDisable env (← t 1))
  | "condition" => return unit (doCondition env (← t 1))
  | "ignore" => return unit (doIgnore env (← t 1))
  | "clear" => return unit (doClear env (← t 1))
  | "commands" =>
    let lines ← rl rt (← Dom.ix j 2); let e ← ro (fun j => do return (⟨← j.getStr?, []⟩ : E)) (← Dom.ix j 3)
    let rec loop : List T → C Unit
      | [] => match e with | some e => raise e | none => pure ()
      | l :: r => do if (← defLine env l) = true then pure () else loop r
    let seen : C Unit := do modify fun p => { p with out := p.out ++ p.prompt ++ (if p.defining = true then cs "+" else cs "-") }; loop lines
    return unit (doCommands env seen (← t 1))
  | "line" => let l ← t 1; return do return toJson (← defLine env l)
  | "silence" => return unit (silence (← t 1))
  | "last" => return unit (restoreLast (← t 1))
  | "lookup" => let n ← t 1; return pure (jo jt (lookup env 9 n))
  | "lineinfo" => let n ← t 1; return do return place (← lineinfo env 9 n)
  | "check" => let f ← t 1; let l ← ri (← Dom.ix j 2); let g ← ro rn (← Dom.ix j 3); return do return ji (← checkline env f l g)
  | "default" => return do return jt (← defaultFile)
  | "hit" => let i ← rn (← Dom.ix j 1); let n ← rn (← Dom.ix j 2); return unit (modify fun p => if i < p.w.top then { p with w := p.w.setBp i fun b => { b with hits := n } } else p)
  | "confirm" => let a ← t 1; let b ← t 2; return do return jt (← confirm env a b)
  | "doc" => let a ← t 1; let u ← rb (← Dom.ix j 2); return do return jt (helpDoc a u (← get))
  | "message" => let a ← t 1; let e ← ro rt (← Dom.ix j 2); return unit (match e with | none => message a | some e => message a e)
  | "error" => return unit (error (← t 1))
  | "compile" => let a ← t 1; return do return jt (← compileMsg env a)
  | x => throw s!"pdb op {x}"
def dumpP (p : P) : Json := jl [jl (p.w.bynum.map (jo jn)), jl ((List.range p.w.top).map fun i => Bd.dumpBp (p.w.bp i)), jl (p.w.breaks.map fun x => jl [jt x.1, jl (x.2.map ji)]),
  jl (p.cmds.map fun x => jl [ji x.1, jl (x.2.map jt)]), toJson p.defining, jo ji p.bnum, jt p.prompt, jl (p.queue.map jt), jt p.lastcmd]
def runCmds (j : Json) : Except String Json := do
  let assoc {α : Type} (f : String) (g : Json → Except String α) : Except String (List (T × α)) := do rl (rpair rt g) (← field j f)
  let evals ← assoc "evals" (ro robj); let exists_ ← assoc "exists" rb; let links ← assoc "links" rt
  let evalC ← assoc "conds" (ro rraised); let docs ← assoc "docs" (ro rt); let meths ← assoc "methods" rt
  let inputs ← assoc "inputs" fun j => do match j with | .arr _ => return (.error ⟨← (← Dom.ix j 0).getStr?, []⟩ : Except E T) | _ => return .ok (← rt j)
  let files ← assoc "files" (rl rt)
  -- what linecache gave during each command
  let cached ← rl (rl fun p => do return ((← rt (← Dom.ix p 0), ← ro rn (← Dom.ix p 1)), ← rl rt (← Dom.ix p 2))) (← field j "cached")
  let rcomp (r : Json) : Except String Comp := match r with
    | .null => pure Comp.exc
    | r => do let l ← rl rcode r; pure (Comp.code l)
  let execs ← rl (fun p => do return ((← rt (← Dom.ix p 0), ← rt (← Dom.ix p 1)), ← rcomp (← Dom.ix p 2))) (← field j "execs")
  let glob ← ro rn (← field j "globals")
  let odd := err "NOT IN THE TABLE" []
  let path ← rl rt (← field j "path")
  let env (cached : List ((T × Option Nat) × List T)) : Env := {
    compile := fun t f m => match evalC.lookup t with | some r => if f = cs "<stdin>" ∧ m = cs "eval" then r else some ⟨odd, false, []⟩ | none => some ⟨odd, false, []⟩
    eval := fun t _ => (evals.lookup t).join
    globals := fun _ => glob.getD 99
    path := path
    exists_ := fun t => (exists_.lookup t).getD true
    link := fun t => links.lookup t
    lines := fun f g => (cached.lookup (f, g)).getD (List.replicate 100 (cs "NOT IN THE TABLE"))
    io := ⟨fun f => match files.lookup f with | some l => .lines l none | none => .os, fun _ => [], fun t f m => if m = cs "exec" then (execs.lookup (t, f)).getD (.base odd) else .base odd⟩
    input := fun t => (inputs.lookup t).getD (.error odd)
    doc := fun t => (docs.lookup t).join
    method := fun t => meths.lookup t }
  let w : W := { cwd := ← rt (← field j "cwd"), fr := fun _ => { line := 1, code := ⟨((do rt (← field j "curfile")).toOption.getD []), [], 1, false, []⟩ } }
  let p : P := { w := w, cur := if glob.isSome then some 0 else none, main := ← rt (← field j "main"), prompt := ← rt (← field j "prompt"), queue := ← rl rt (← field j "queue") }
  let ops ← (cached.zip (← (← field j "ops").getArr?).toList).mapM fun (c, o) => do return (c, ← rop (env c) o)
  let (out, p) := ops.foldl (fun (out, p) (c, o) => match o { p with out := [], w := { p.w with files := fun f => (c.lookup (f, none)).getD (List.replicate 100 (cs "NOT IN THE TABLE")) } } with
    | (.ok v, p) => (out ++ [jl [v, jt p.out, dumpP p]], p)
    | (.error e, p) => (out ++ [jl [jl [toJson "exc", toJson e.cls], jt p.out, dumpP p]], p)) (([] : List Json), p)
  return jl out
def run (fn : String) (j : Json) : Except String Json := do
  let ok (v : Json) : Json := Json.mkObj [("ok", v)]
  match fn with
  | "pdb.cmds" => return ok (← runCmds j)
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
