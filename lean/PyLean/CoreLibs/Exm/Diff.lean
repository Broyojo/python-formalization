import PyLean.CoreLibs.Exs.Diff
import PyLean.CoreLibs.Exm.Real

/-! Difftest of Exm, difftest/corelibs_exm.py -/

namespace PyLean.CoreLibs.Exm.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Exs.Diff PyLean.CoreLibs.Exm

def go (j : Json) : Except String Json := do
  let arr (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let build : J (Array Cls × Array Act) := do
    let mut C := Exm.Real.more
    for c in (← liftM (arr "classes")) do
      let g (k : String) := c.getObjVal? k
      C := C.push ⟨← liftM (g "name" >>= Json.getStr?), ← liftM (g "base" >>= Json.getNat?), ← optAct (← liftM (g "new")), ← liftM (g "one" >>= Json.getBool?), ← optAct (← liftM (g "check"))⟩
    let mut R := #[]
    for r in (← liftM (arr "objs")) do R := R.push (← decAct r)
    modify fun s => { s with out := { s.out with excs := #[⟨5, [], none, [], false⟩, ⟨2, [], none, [], false⟩] } }
    let top ← dec? (← liftM (j.getObjVal? "top"))
    modify fun s => { s with top := top }
    return (C, R)
  let ((C, R), s0) ← build.run { out := {} }
  let mut s := s0
  let mut names : Array Nat := Array.range s0.out.excs.size
  let mut log : Array String := #[]
  for o in (← arr "ops") do
    let name ← (← o.getArrVal? 0).getStr?
    let args := (← o.getArr?).toList.drop 1
    let v? (i : Nat) : J (Option V) := dec? (args.getD i .null)
    let v (i : Nat) : J V := dec (args.getD i .null)
    let by_ (i : Nat) : J (List Nat) := liftM (nats (args.getD i .null))
    let b? (i : Nat) : J (Option (List Nat)) := match args.getD i .null with | .null => return none | j => some <$> liftM (nats j)
    let mut no : Int := 0
    let mut text : List Nat := []
    let mut sig : Option Act := none
    if name.startsWith "errno" then
      no ← (args.getD 3 .null).getInt?
      text ← nats (args.getD 4 .null)
      let (a, _) ← (optAct (args.getD 5 .null)).run s
      sig := a
    let W := Exm.Real.world C R no [(no, text)] sig
    let one (p : P V Out (Option V)) : P V Out (List (Option V)) := do let a ← p; return [a]
    let dict (i : Nat) : J (Option V) := match args.getD i .null with
      | .null => return none
      | j => do let l ← (← liftM j.getArr?).toList.mapM dec; some <$> modifyGet (Exs.Real.newTuple l)
    let made (d : Option V) (p : P V Out (Option V)) : P V Out (List (Option V)) := do
      let a ← p
      withS fun s => return (match a with | some (.t n) => (s.out.seqs.getD n []).map some | _ => [none]) ++ [d]
    let run : J (P V Out (List (Option V))) := do
      match name with
      | "errnoobjs" => return one (fns.errnoObjs W (← v 0) (← v? 1) (← v? 2))
      | "errnoobj" => return one (fns.errnoObj W (← v 0) (← v? 1))
      | "errno" => return one (fns.errno W (← v 0))
      | "errnoname" => return one (fns.errnoName W (← v 0) (← b? 1))
      | "importsub" => return one (fns.importSub W (← v 0) (← v? 1) (← v? 2) (← v? 3))
      | "import" => return one (fns.import' W (← v? 0) (← v? 1) (← v? 2))
      | "from" => return one (fns.importFrom W (← v? 0) (← v? 1) (← v? 2) (← v? 3))
      | "notfound" => do let a ← v? 0; return (do let _ ← fns.notFound W a; return [some (.i 0)])
      | "new" => do let d ← dict 2; return made d (fns.newExc W (← by_ 0) (← v? 1) d)
      | "newdoc" => do let d ← dict 2; return made d (fns.newExcDoc W (← by_ 0) (← b? 3) (← v? 1) d)
      | _ => throw name
    let (p, s') ← run.run s
    match p.run 500 { s' with cur := none, out := { s'.out with log := #[] } } with
    | none => throw "steps"
    | some (.error (.new c m), _) => throw s!"{c} {m}"
    | some (.ok r, s1) =>
      let line : StateM (Array Nat) String := do
        let a ← r.mapM (show? C s1)
        let b ← show? C s1 s1.cur
        let d ← dump C s1 0 []
        return s!"{name} -> {a} cur {b} {s1.out.log} {d}"
      let (l, names') := line.run names
      names := names'
      log := log.push l
      s := s1
  return Json.mkObj [("ok", .arr (log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Exm.Diff
