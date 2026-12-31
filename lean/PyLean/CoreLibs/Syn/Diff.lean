import PyLean.CoreLibs.Exs.Diff
import PyLean.CoreLibs.Syn.Real

/-! Difftest of Syn, difftest/corelibs_syn.py -/

namespace PyLean.CoreLibs.Syn.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Exs.Diff PyLean.CoreLibs.Syn PyLean.CoreLibs.Syn.Real
open PyLean.CoreLibs.Osv (codes)

/-- Bytes with runs: a number, or a pair of a number and how often it comes -/
def runs (j : Json) : Except String (List Nat) := do
  (← j.getArr?).toList.flatMapM fun x => match x with | .arr #[a, n] => do return List.replicate (← n.getNat?) (← a.getNat?) | a => do return [← a.getNat?]
def go (j : Json) : Except String Json := do
  let arr (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let build : J (Array Cls × Array Act × Cfg) := do
    let mut C := Syn.Real.more
    let mut G : Cfg := { warn := ← optAct (← liftM (j.getObjVal? "warn")) }
    for c in (← liftM (arr "classes")) do
      let g (k : String) := c.getObjVal? k
      let n := 21 + C.size
      if let some a := (← optAct (← liftM (g "str"))) then G := { G with strs := (n, a) :: G.strs }
      if let some a := (← optAct (← liftM (g "get"))) then G := { G with gets := (n, a) :: G.gets }
      match (← liftM (g "set")) with
      | .arr #[l, a] => do
        let l ← liftM (do (← l.getArr?).toList.mapM fun (x : Json) => do return codes (← x.getStr?))
        G := { G with sets := (n, l, ← decAct a) :: G.sets }
      | _ => pure ()
      C := C.push { name := ← liftM (g "name" >>= Json.getStr?), base := ← liftM (g "base" >>= Json.getNat?) }
    for f in (← liftM (arr "files")) do
      let g (k : String) := f.getObjVal? k
      let e ← liftM (g "enc")
      G := { G with files := ⟨(← liftM (g "name" >>= nats)).map fun c => if c = 255 then 0xdcff else c, ← liftM (g "bytes" >>= runs), match e with | .str e => some (codes e) | _ => none⟩ :: G.files }
    let mut R := #[]
    modify fun s => { s with out := { s.out with seqs := #[[]] } }
    for r in (← liftM (arr "objs")) do R := R.push (← decAct r)
    for e in (← liftM (arr "excs")) do
      let g (n : String) := e.getObjVal? n
      let args ← (← liftM (g "args" >>= Json.getArr?)).toList.mapM dec
      let c ← liftM (g "cls" >>= Json.getNat?)
      modify fun s => { s with out := { s.out with excs := s.out.excs.push ⟨c, args, none, [], false⟩ } }
    return (C, R, G)
  let ((C, R, G), s0) ← build.run { out := {} }
  let mut s := s0
  let W := Syn.Real.world C R G
  let mut names : Array Nat := Array.range s0.out.excs.size
  let mut log : Array String := #[]
  for o in (← arr "ops") do
    let name ← (← o.getArrVal? 0).getStr?
    let args := (← o.getArr?).toList.drop 1
    let v? (i : Nat) : J (Option V) := dec? (args.getD i .null)
    let v (i : Nat) : J V := dec (args.getD i .null)
    let b? (i : Nat) : J (Option (List Nat)) := match args.getD i .null with | .null => return none | j => some <$> liftM (nats j)
    let n (i : Nat) : J Int := liftM (args.getD i .null).getInt?
    let u (p : P V Out Unit) : P V Out (List (Option V)) := do p; return []
    let one (p : P V Out (Option V)) : P V Out (List (Option V)) := do let a ← p; return [a]
    let run : J (P V Out (List (Option V))) := do
      match name with
      | "ranged" => return u (fns.locEx W (← v? 1) (← n 2) (← n 3) (← n 4) (← n 5))
      | "obj" => return u (fns.loc W (← v? 1) (← n 2) (← n 3))
      | "ex" => return u (fns.locC W (← b? 1) (← n 2) (← n 3))
      | "line" => return u (fns.locLine W (← b? 1) (← n 2))
      | "decoded" => return one (fns.decoded W (← v? 1) (← n 2) (← b? 3))
      | "progobj" => return one (fns.progObj W (← v? 1) (← n 2))
      | "prog" => return one (fns.prog W (← b? 1) (← n 2))
      | "emit" => do let m ← v 1; let f ← v 2; let l ← n 3; let c ← n 4; let el ← n 5; let ec ← n 6; return (do let r ← fns.emit W 0 m f l c el ec none; return [some (.i r)])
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
        let e ← (← get).toList.mapM fun k => do
          let l ← Syn.Real.names.filterMapM fun n => match getA C (.e k) n s1 with | some v => do return some s!"{n}={← shows C s1 v}" | none => return none
          return s!"<{", ".intercalate l}>"
        return s!"{name} -> {a} cur {b} {l} {d} {" ".intercalate e}"
      let (l, names') := line.run names
      names := names'
      log := log.push l
      s := s1
  return Json.mkObj [("ok", .arr (log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Syn.Diff
