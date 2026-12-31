import PyLean.CoreLibs.Exs.Diff
import PyLean.CoreLibs.Unr.Real

/-! Difftest of Unr, difftest/corelibs_unr.py -/

namespace PyLean.CoreLibs.Unr.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Exs.Diff PyLean.CoreLibs.Unr PyLean.CoreLibs.Unr.Real

def go (j : Json) : Except String Json := do
  let arr (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let build : J (Array Cls × Array Act × Cfg) := do
    let g (k : String) : J Json := liftM (j.getObjVal? k)
    let mut C := Unr.Real.more
    let mut mods := []
    let mut strs := []
    for c in (← liftM (arr "classes")) do
      let g (k : String) := c.getObjVal? k
      if let some a := (← optAct (← liftM (g "mod"))) then mods := mods ++ [(21 + C.size, a)]
      if let some a := (← optAct (← liftM (g "str"))) then strs := strs ++ [(21 + C.size, a)]
      C := C.push { name := ← liftM (g "name" >>= Json.getStr?), base := ← liftM (g "base" >>= Json.getNat?) }
    let mut R := #[]
    for r in (← liftM (arr "objs")) do R := R.push (← decAct r)
    for e in (← liftM (arr "excs")) do
      let g (n : String) := e.getObjVal? n
      let args ← (← liftM (g "args" >>= Json.getArr?)).toList.mapM dec
      let c ← liftM (g "cls" >>= Json.getNat?)
      let tb ← dec? (← liftM (g "tb"))
      modify fun s => { s with out := { s.out with excs := s.out.excs.push ⟨c, args, tb, [], false⟩ } }
    let fails ← liftM ((← liftM (arr "fails")).mapM nats)
    let print ← (do match ← g "print" with | .null => return none | .str _ => return some none | a => return some (some (← decAct a)) : J (Option (Option Act)))
    let G : Cfg := { stderr := ← dec? (← g "stderr"), fails := fails, flush := ← liftM ((← g "flush").getBool?), hook := ← dec? (← g "hook"), hookAct := ← decAct (← g "act"), audit := ← optAct (← g "audit"), print := print, mods := mods, strs := strs }
    return (C, R, G)
  let ((C, R, G), s0) ← build.run { out := {} }
  let mut s := s0
  let W := Unr.Real.world C R G
  let mut names : Array Nat := Array.range s0.out.excs.size
  let mut log : Array String := #[]
  for o in (← arr "ops") do
    let name ← (← o.getArrVal? 0).getStr?
    let args := (← o.getArr?).toList.drop 1
    let v? (i : Nat) : J (Option V) := dec? (args.getD i .null)
    let v (i : Nat) : J V := dec (args.getD i .null)
    let by_ (i : Nat) : J (List Nat) := liftM (nats (args.getD i .null))
    let f : J (List (Pc V)) := do match args.getD 1 .null with
      | .str "R" => return [.t "a ", .R (← v 2), .t " b"] | .str "S" => return [.S (← v 2)] | .str "two" => return [.R (← v 2), .t "x", .R (← v 3)]
      | .str "sd" => return [.t "[", .s (← by_ 2), .t "] ", .d (← liftM (args.getD 3 .null).getInt?), .t "%"] | _ => return [.t "plain"]
    let run : J (P V Out (List (Option V))) := do
      match name with
      | "write" => let o ← v? 1; return (do fns.writeUnraisable W 0 o; return [])
      | "format" => let f ← f; return (do fns.formatUnraisable W 0 (some f); return [])
      | "type" => return (do let r ← fns.initTypes W; return if r.isNone then [] else [none])
      | "default" => do
        let a ← (if args.length = 1 then pure (V.i 3) else do let l ← args.tail.mapM dec; modifyGet (Exs.Real.newTuple (marker :: l)))
        return (do let r ← call_ (Unr.Real.default C R G a); return [r])
      | _ => throw name
    let cur ← dec? (args.getD 0 .null) |>.run s
    let (p, s') ← run.run s
    match p.run 500 { s' with cur := cur.1, out := { s'.out with log := #[] } } with
    | none => throw "steps"
    | some (.error (.new c m), _) => throw s!"{c} {m}"
    | some (.ok r, s1) =>
      let line : StateM (Array Nat) String := do
        let a ← r.mapM (show? C s1)
        let b ← show? C s1 s1.cur
        let l ← s1.out.log.toList.mapM fun x => match x.splitOn "@" with
          | [n, k] => do let l ← (s1.out.seqs.getD k.toNat! []).mapM (shows C s1); return s!"{n} {l}"
          | _ => return x
        let d ← dump C s1 0 []
        return s!"{name} -> {a} cur {b} {l} {d}"
      let (l, names') := line.run names
      names := names'
      log := log.push l
      s := s1
  return Json.mkObj [("ok", .arr (log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Unr.Diff
