import PyLean.CoreLibs.Gta.Diff
import PyLean.CoreLibs.Bvl.Real
import PyLean.CoreLibs.Bvl.Laws

/-! Difftest of Bvl, difftest/corelibs_bvl.py: the object with all that is in it, the exception that is set, the calls of the converters, and the new references to the objects that are given -/

namespace PyLean.CoreLibs.Bvl.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Bvl.Real
open PyLean.CoreLibs.Gta.Diff (X nats orNull int? f64 exc)

def arg (j : Json) : X (Arg O) := do match ← j.getArr? with
  | #[.str "int", i] => return .int (← int? i)
  | #[.str "flt", x] => return .flt (← f64 x)
  | #[.str "cplx", x, y] => return .cplx (← f64 x) (← f64 y)
  | #[.str "str", b] => return .str (← orNull nats b)
  | #[.str "wide", b] => return .wide (← orNull nats b)
  | #[.str "obj", o] => return .obj (← orNull Json.getNat? o)
  | #[.str "conv", f] => return .conv (← f.getNat?)
  | _ => throw "arg"
def step (n : Nat) (o : Json) : X String := do
  let g (k : String) : Json := (o.getObjVal? k).toOption.getD .null
  let s : R := { cur := (← orNull Json.getNat? (g "cur")).map .out, mem := [], out := { tab := [.none, .bool true, .bool false] ++ (List.range n).map fun k => .orig (k + 3) } }
  let f := (← (g "f").getStr?).toList
  let va ← (← (g "va").getArr?).toList.mapM arg
  let fin (t : String) (ok : Bool) (s : R) : String := s!"{t} {exc s.cur} {s.out.log.reverse} {if ok ∧ '{' ∉ f then s!"{(List.range n).map fun k => s.out.refs.count (k + 3)}" else "-"}"
  let one (y : Option O × R) : String := match y with | (none, s) => fin "NULL" false s | (some o, s) => fin (shown 60 o s) true s
  match ← (g "op").getStr? with
  | "build" => return one (fns.build world f va s)
  | "buildS" => return one (fns.buildSizeT world f va s)
  | "va" => return one (fns.va world f va s)
  | "vaS" => return one (fns.vaSizeT world f va s)
  | "call" =>
    -- PyObject_CallFunction(): an array of 5 places; one value that is a tuple is taken apart
    let (p, k, s) := fns.vaStack world 5 f va s
    let l := (List.range (k.getD 0).toNat).map fun i => match s.get i with | .obj o => o | _ => 0
    let l := match l with | [o] => (match valOf o s with | .tup l => l | _ => [o]) | l => l
    return if p = .null then fin "NULL" false s else fin s!"({" ".intercalate (l.map fun o => shown 60 o s)})" true s
  | op => throw op
def go (j : Json) : X Json := do
  let n ← (← j.getObjVal? "objects").getNat?
  return Json.mkObj [("ok", .arr ((← (← (← j.getObjVal? "ops").getArr?).toList.mapM (step n)).toArray.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Bvl.Diff
