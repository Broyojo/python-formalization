import PyLean.DiffCore
import PyLean.PyGrammar.Unparse.Vis.Tree

/-! The case `unpvis` of difftest/pygrammar_unparse_vis.py: the outcome of `Unparser().visit(node)` and the attributes of the
unparser after it. -/

namespace PyLean.PyGrammar.Unparse.Vis

open Lean PyLean PyLean.Diff PyLean.JsonMod
open PyLean.JsonMod.DecObj (Exn Out)

partial def V.ofJ (j : Json) : Except String V := do
  let nat (j : Json) : Except String Nat := do match (← j.getStr?).toNat? with
    | some n => return n
    | Option.none => throw "bad nat"
  match j with
  | .null => return .none
  | .bool b => return .bool b
  | .str t => return .str (t.toList.map Char.toNat)
  | .arr xs => return .list (← xs.toList.mapM V.ofJ)
  | _ =>
    match j.getObjVal? "n" with
    | .ok n =>
      let attrs ← (← (← j.getObjVal? "a").getArr?).toList.mapM fun p => do
        match (← p.getArr?).toList with
        | [k, v] => return (← k.getStr?, ← V.ofJ v)
        | _ => throw "bad attr"
      return .node (← n.getNat?) (← (← j.getObjVal? "c").getStr?) attrs (← fromJson? (← j.getObjVal? "f"))
    | .error _ =>
      match (← j.getObj?).toList with
      | [("dots", _)] => return .dots
      | [("i", v)] => match (← v.getStr?).toInt? with
        | some i => return .int i
        | Option.none => throw "bad int"
      | [("d", v)] => return .float (← nat v)
      | [("z", v)] => match (← v.getArr?).toList with
        | [a, b] => return .complex (← nat a) (← nat b)
        | _ => throw "bad complex"
      | [("s", v)] => return .str (← fromJson? v)
      | [("b", v)] => return .bytes (← fromJson? v)
      | [("t", v)] => return .tuple (← (← v.getArr?).toList.mapM V.ofJ)
      | _ => throw "bad value"

partial def V.toJ : V → Json
  | .none => .null
  | .bool b => .bool b
  | .dots => Json.mkObj [("dots", .bool true)]
  | .int i => Json.mkObj [("i", .str (toString i))]
  | .float b => Json.mkObj [("d", .str (toString b))]
  | .complex a b => Json.mkObj [("z", .arr #[.str (toString a), .str (toString b)])]
  | .str t => Json.mkObj [("s", toJson t)]
  | .bytes t => Json.mkObj [("b", toJson t)]
  | .list xs => .arr (xs.toArray.map V.toJ)
  | .tuple xs => Json.mkObj [("t", .arr (xs.toArray.map V.toJ))]
  | .node n _ _ _ => Json.mkObj [("n", toJson n)]
  | _ => Json.mkObj [("other", .bool true)]

def outcomeJ (r : Out (US Ext V) V PStr) : Json :=
  let s := r.2
  let o := match r.1 with
    | .ok t => Json.mkObj [("ok", toJson t)]
    | .error (.py e) => Json.mkObj [("exc", .str e.className), ("msg", .str e.message)]
    | .error _ => Json.mkObj [("outside", .bool true)]
  Json.mkObj [("out", o), ("src", .arr (s.source.toArray.map V.toJ)), ("ind", toJson s.indent), ("star", .bool s.star),
    ("inter", .bool s.inter), ("ign", .arr (s.ign.toArray.map fun e => .arr #[e.1.toJ, toJson e.2])),
    ("prec", .arr (s.prec.toArray.map fun e => .arr #[e.1.toJ, toJson e.2]))]

def runVis (j : Json) : Except String Json := do
  let v ← V.ofJ (← field j "v")
  return Json.mkObj [("ok", outcomeJ (unparse 100000 400 v))]

end PyLean.PyGrammar.Unparse.Vis
