import PyLean.DiffCore
import PyLean.CoreLibs.Cln.Model

/-! Difftest of Cln, difftest/corelibs_cln.py: one code object, and calls in a row. -/

namespace PyLean.CoreLibs.Cln.Diff
open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
abbrev J := Except String
/-- The rest of the state: how many tuples were made, and which memory is refused, 1 for the cache, 2 for tuples -/
abbrev X := Nat × Nat
def world : World String X where
  newCache x := (x.2 != 1, x)
  newTuple n x := if n = 0 then (some "()", x) else if x.2 = 2 then (none, x) else (some s!"t{x.1}", (x.1 + 1, x.2))
def showErr (e : Err) : String := s!"{e.1}: {String.ofList e.2}"
def quote (l : List (Option String)) : String := "[" ++ ", ".intercalate (l.map fun x => "'" ++ x.getD "-" ++ "'") ++ "]"
def strs (j : Json) (k : String) : J (List String) := do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getStr?)
def nats (j : Json) (k : String) : J (List Nat) := do (← (← j.getObjVal? k).getArr?).toList.mapM (·.getNat?)
def go (j : Json) : J Json := do
  let co : Co String := { names := ← strs j "lnames", kinds := ← nats j "lkinds", nlocalsplus := ← getNat j "nlocalsplus", nlocals := ← getNat j "nlocals", ncellvars := ← getNat j "ncellvars", nfreevars := ← getNat j "nfreevars", cached := none }
  let mut s : St String X := { co := co, tuples := fun _ => [], out := (0, 0) }
  let mut out := #[]
  for op in (← (← j.getObjVal? "ops").getArr?) do
    let k ← getStr op "op"
    let how ← match op.getObjVal? "how" with | .ok v => v.getNat? | .error _ => pure 0
    s := { s with out := (s.out.1, how) }
    let get (r : Except Err String × St String X) : String × St String X := match r with | (.ok t, s) => (t ++ " " ++ quote (s.tuples t), s) | (.error e, s) => (showErr e, s)
    let (r, s') ← match k with
      | "init" => pure (match initCached_ world s with | (.ok n, s) => (toString n, s) | (.error e, s) => (showErr e, s))
      | "names" => do
        let r := names_ world (← getNat op "kind") (← getNat op "num") s
        -- This tuple is dropped again.
        pure (match r with | (.ok t, s') => (quote (s'.tuples t), s) | (.error e, s) => (showErr e, s))
      | "oparg" => pure ((match fromOparg_ s.co (← getInt op "i") with | .ok n => n | .error e => showErr e), s)
      | "_varnames" => pure (get (varnames_ world s)) | "varnames" => pure (get (varnamesC_ world s)) | "co_varnames" => pure (get (varnamesG_ world s))
      | "_cellvars" => pure (get (cellvars_ world s)) | "cellvars" => pure (get (cellvarsC_ world s)) | "co_cellvars" => pure (get (cellvarsG_ world s))
      | "_freevars" => pure (get (freevars_ world s)) | "freevars" => pure (get (freevarsC_ world s)) | "co_freevars" => pure (get (freevarsG_ world s))
      | k => throw k
    s := s'
    out := out.push (r ++ " | " ++ match s.co.cached with | none => "NULL" | some c => " ".intercalate ([Field.code, .varnames, .cellvars, .freevars].map fun f => (c f).getD "-"))
  return Json.mkObj [("ok", .arr (out.map .str))]
def counts (j : Json) : J Json := do
  match (← (← j.getObjVal? "ptrs").getArr?).toList with
  | [a, b, c] =>
    let p (j : Json) : J (Option Nat) := do return if ← j.getBool? then some 77 else none
    let (l, e, f) := counts_ (← getNat j "size") (← nats j "kinds") (← p a) (← p b) (← p c)
    let sh (d : String) (x : Option Nat) : Json := .str (match x with | none => d | some n => toString n)
    return Json.mkObj [("ok", .arr #[sh "-5" l, sh "-6" e, sh "-7" f])]
  | _ => throw "ptrs"
def set (j : Json) : J Json := do
  let names ← (← (← j.getObjVal? "names").getArr?).toList.mapM fun x => match x with | .null => pure none | x => some <$> x.getStr?
  let (ns, ks) := setInfo_ (← getNat j "offset") (← getStr j "name") (← getNat j "kind") names (← nats j "kinds")
  return Json.mkObj [("ok", .arr ((ns.map fun x => Json.str (x.getD "-")) ++ ks.map fun k => Json.str (toString k)).toArray)]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else if fn = "counts" then some (counts j) else if fn = "set" then some (set j) else none
end PyLean.CoreLibs.Cln.Diff
