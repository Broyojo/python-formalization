import PyLean.CoreLibs.Gta.Diff
import PyLean.CoreLibs.Msp.Real

/-! Difftest of Msp, difftest/corelibs_msp.py: the answer, the target of a converter, the exception that is set, what was called, and what was put into the module -/

namespace PyLean.CoreLibs.Msp.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Gta.Real PyLean.CoreLibs.Gta.Diff

def step (M : Msp.Real.Mcfg) (tab : List Gta.Real.Val) (o : Json) : X String := do
  let g (k : String) : Json := (o.getObjVal? k).toOption.getD .null
  let n (k : String) : X Nat := (g k).getNat?
  let i (k : String) : X Int := int? (g k)
  let W := Msp.Real.world M
  let s : Gta.Real.R := { cur := (← orNull Json.getNat? (g "cur")).map .out, mem := [], out := { tab := tab } }
  let fin (y : Bool × Gta.Real.R) : String := s!"{y.1} {match y.2.mem with | (_, .num _ i) :: _ => s!"{i}" | _ => "-"} {exc y.2.cur} {y.2.out.log.reverse}"
  match ← (g "op").getStr? with
  | "convert" => return fin (convert_ W (← n "o") ((← n "o") = 0) 1 s)
  | "nonneg" => return fin (convertNonNeg_ W (← n "o") ((← n "o") = 0) 1 s)
  | "ref" => return fin (addObjectRef_ W (← n "mod") (← nats (g "name")) (← orNull Json.getNat? (g "value")) s)
  | "add" => return fin (add_ W (← n "mod") (← nats (g "name")) (← orNull Json.getNat? (g "value")) s)
  | "object" => return fin (addObject_ W (← n "mod") (← nats (g "name")) (← orNull Json.getNat? (g "value")) s)
  | "int" => return fin (addInt_ W (← n "mod") (← nats (g "name")) (← i "int") s)
  | "string" => return fin (addString_ W (← n "mod") (← nats (g "name")) (← nats (g "text")) s)
  | "type" => return fin (addType_ W (← n "mod") (← n "o") s)
  | "check" =>
    let info ← orNull (fun j => do match ← nats j with | [a, b, c, d, e] => return (⟨a, b, c, d, e⟩ : Abi) | _ => throw "abi") (g "info")
    return fin (check_ W info (← orNull nats (g "name")) s)
  | "packfull" => return s!"{packFull_ (← i "x") (← i "y") (← i "z") (← i "level") (← i "serial")}"
  | "pack" => return s!"{pack_ (← i "x") (← i "y")}"
  | op => throw op
def go (j : Json) : X Json := do
  let arr (k : String) : X (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let G : Cfg := { names := ← (← arr "names").mapM text, error := ← (← j.getObjVal? "error").getBool? }
  let types ← (← arr "types").mapM fun t => do match (← t.getArr?).toList with
    | [k, b, r] => return ((← k.getNat?), (← orNull nats b), (← r.getBool?))
    | _ => throw "type"
  let M : Msp.Real.Mcfg := { G := G, mods := ← nats (← j.getObjVal? "mods"), types := types }
  return Json.mkObj [("ok", .arr ((← (← arr "ops").mapM (step M (← (← arr "vals").mapM val))).toArray.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Msp.Diff
