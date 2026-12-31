import PyLean.DiffCore
import PyLean.CoreLibs.Tbd.Proofs

/-! Difftest of Tbd, difftest/corelibs_tbd.py -/

namespace PyLean.CoreLibs.Tbd.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Tbd

def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?
def opt {α} (f : Json → Except String α) (j : Json) : Except String (Option α) := match j with | .null => return none | j => some <$> f j
def go (j : Json) : Except String Json := do
  let arr (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let show_ (o : Out) : Json := .arr ((o.flatten.map fun n => Json.num (.fromNat n)).toArray)
  match ← (← j.getObjVal? "op").getStr? with
  | "stack" =>
    let l ← (← arr "at").mapM fun x => do
      let p ← (← x.getArrVal? 0).getNat?
      return (UInt64.ofNat p, (⟨← opt nats (← x.getArrVal? 1), .ofNat (← (← x.getArrVal? 2).getNat?), ← opt nats (← x.getArrVal? 3), .ofNat (← (← x.getArrVal? 4).getNat?)⟩ : Info))
    let info (p : UInt64) : Info := ((l.find? (·.1 = p)).map (·.2)).getD ⟨none, 0, none, 0⟩
    return Json.mkObj [("ok", show_ (fns.stack info (l.map (·.1))))]
  | op =>
    -- The k-th thread is at the address 1000 * (k + 1), its n-th frame n behind that, and its number is k + 1.
    let mut T : Array Thread := #[]
    let mut F : Array (Array Frame) := #[]
    let ts ← arr "threads"
    for t in ts do
      let k := T.size
      let fl := (← (← t.getObjVal? "frames").getArr?).toList
      let fs ← fl.zipIdx.mapM fun (f, i) => do
        let previous : UInt64 := if i + 1 < fl.length then .ofNat (1000000 + 1000 * k + i + 1) else 0
        if f.isNull then return (⟨true, none, 0, previous⟩ : Frame)
        let line := (← f.getArrVal? 2).getInt?.toOption.getD (-1)
        return (⟨false, some ⟨some ⟨← nats (← f.getArrVal? 0), true⟩, some ⟨← nats (← f.getArrVal? 1), true⟩, fun _ => line⟩, 0, previous⟩ : Frame)
      T := T.push ⟨5000, .ofNat (k + 1), if fs = [] then 0 else .ofNat (1000000 + 1000 * k), if k + 1 < ts.length then .ofNat (1000 * (k + 2)) else 0, ← opt nats (← t.getObjVal? "name")⟩
      F := F.push fs.toArray
    let gc ← (← j.getObjVal? "gc").getBool?
    let M : Memory := { thread := fun p => T.getD (p.toNat / 1000 - 1) ⟨0, 0, 0, 0, none⟩, frame := fun p => (F.getD ((p.toNat - 1000000) / 1000) #[]).getD (p.toNat % 1000) ⟨false, none, 0, 0⟩, interp := fun _ => ⟨1000, gc⟩, this := .ofNat (1000 * (← (← j.getObjVal? "current").getNat?)), main := 5000 }
    match op with
    | "one" => return Json.mkObj [("ok", show_ (fns.traceback M (.ofNat (1000 * (← (← j.getObjVal? "which").getNat?)))).2)]
    | "all" => return Json.mkObj [("ok", show_ (fns.threads M (← (if (← j.getObjVal? "interp").getBool?.toOption = some true then pure 5000 else pure 0)) (← (if (← j.getObjVal? "null").getBool?.toOption = some true then pure 0 else pure M.this)) (← (← j.getObjVal? "max").getInt?)).2)]
    | _ => throw "op"
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Tbd.Diff
