import PyLean.TextLibs.Tb.Diff
import PyLean.TextLibs.Ws.Body

/-! `ws.*` difftest cases, see difftest/textlibs_weakset.py: a body with its arguments, in the world of `Tb/Tape.lean`. -/

namespace PyLean.TextLibs.Ws

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli PyLean.TextLibs.Tb PyLean.TextLibs.Tb.Tp

/-- The tape world, in which the making of a generator expression and of a function is no step. -/
def tG : World St V := { tW with call := fun n a => if n.startsWith "(" then pure (ob 50) else if n = "_remove(selfref=_)" then pure [7, -2] else tW.call n a }

def run (fn : String) (j : Json) : Except String Json := do
  let s : St := { tape := (jList (fld j "tape")).map jItem }
  let args := jList (fld j "args")
  let o (i : Nat) : Opt V := match args.getD i .null with | .null => none | x => some (jInts x)
  let v (i : Nat) : V := (o i).getD []
  let ok (j : Json) : Json := Json.mkObj [("ok", j)]
  let oV (m : M St V) := ok (outJ (fun v => toJson v) (m s))
  let oU (m : M St Unit) := ok (outJ (fun _ => Json.null) (m s))
  let oB (m : M St Bool) := oV (do return tG.bool (← m))
  let n := s.tape.length + 2
  let W := tG
  match (fn.drop 3).toString with
  | "__init__" => return oU (init W (v 0) (o 1))
  | "remover" => return oU (remover W (v 0) (v 1))
  | "__iter__" => return oU (iter W n yl (v 0))
  | "__len__" => return oV (do return tG.int (← len W (v 0)))
  | "__contains__" => return oB (contains W (v 0) (v 1))
  | "__reduce__" => return oV (reduce W (v 0))
  | "add" => return oU (add W (v 0) (v 1))
  | "clear" => return oU (clear W (v 0))
  | "copy" => return oV (copy W (v 0))
  | "pop" => return oV (pop W n (v 0))
  | "remove" => return oU (drop W "_.remove(_)" (v 0) (v 1))
  | "discard" => return oU (drop W "_.discard(_)" (v 0) (v 1))
  | "update" => return oU (update W n (v 0) (v 1))
  | "__ior__" => return oV (ior W (v 0) (v 1))
  | "difference" => return oV (viaCopy W "_.difference_update(_)" (v 0) (v 1))
  | "symmetric_difference" => return oV (viaCopy W "_.symmetric_difference_update(_)" (v 0) (v 1))
  | "difference_update" => return oU (viaOp W "_.__isub__(_)" (v 0) (v 1))
  | "intersection_update" => return oU (viaOp W "_.__iand__(_)" (v 0) (v 1))
  | "symmetric_difference_update" => return oU (viaOp W "_.__ixor__(_)" (v 0) (v 1))
  | "__isub__" => return oV (orClear W "_.difference_update(_)" genRefs false (v 0) (v 1))
  | "__ixor__" => return oV (orClear W "_.symmetric_difference_update(_)" genRem true (v 0) (v 1))
  | "intersection" => return oV (inter W (v 0) (v 1))
  | "__iand__" => return oV (iand W (v 0) (v 1))
  | "issubset" => return oV (withRefs W "_.issubset(_)" genRefs [] (v 0) (v 1))
  | "issuperset" => return oV (withRefs W "_.issuperset(_)" genRefs [] (v 0) (v 1))
  | "__lt__" => return oV (order W "_ < _" (v 0) (v 1))
  | "__gt__" => return oV (order W "_ > _" (v 0) (v 1))
  | "__eq__" => return oV (eq W (v 0) (v 1))
  | "union" => return oV (union W (v 0) (v 1))
  | "isdisjoint" => return oB (isdisjoint W (v 0) (v 1))
  | "__repr__" => return oV (repr W (v 0))
  | "gen" => return oU (match (fld j "of").getStr?.toOption.getD "" with
    | "__ixor__" => refsRemGen W n yl (v 0) (ob 62)
    | "intersection" => inGen W n yl (v 0) (ob 62)
    | "union" => unionGen W n yl (v 0) (v 1)
    | _ => refsGen W n yl (ob 62))
  | f => throw s!"unknown fn ws.{f}"
end PyLean.TextLibs.Ws
