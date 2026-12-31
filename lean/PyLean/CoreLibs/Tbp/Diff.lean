import PyLean.CoreLibs.Tbo.Diff
import PyLean.CoreLibs.Tbp.Real

/-! Difftest of Tbp, difftest/corelibs_tbp.py -/

namespace PyLean.CoreLibs.Tbp.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Exs.Diff PyLean.CoreLibs.Tbp

def value (j : Json) : Except String V := match j with
  | .arr #[.str "b", l] => do return .by_ (← nats l)
  | .arr #[.str "s", l] => do return .s (← nats l)
  | .arr #[.str "o", n] => do return .o (← n.getNat?)
  | .arr #[.str "n", n] => do return .by_ [7, ← n.getNat?]
  | .null => return .none
  | j => do return .i (← j.getInt?)
def deed (j : Json) : Except String (Nat × Act) := do
  let n ← (← j.getArrVal? 0).getNat?
  let v ← j.getArrVal? 2
  match ← (← j.getArrVal? 1).getStr? with
  | "exc" => return (n, .exc (← v.getNat?))
  | "set" => return (n, .set (← v.getNat?))
  | _ => return (n, .val (← value v))
def go (j : Json) : Except String Json := do
  let arr (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let F ← (← arr "frames").mapM fun f => do
    let l ← (← (← f.getObjVal? "lines").getArr?).toList.mapM fun x => do return (← (← x.getArrVal? 0).getNat?, ← (← x.getArrVal? 1).getNat?, (← x.getArrVal? 2).getInt?.toOption)
    return (⟨← (← f.getObjVal? "first").getInt?, l, ← (← f.getObjVal? "instr").getInt?⟩ : Tbo.Real.Code)
  let B ← (← arr "codes").mapM fun c => do return (← (← c.getArrVal? 0).getNat?, V.s (← nats (← c.getArrVal? 1)))
  let files ← (← arr "files").mapM fun f => do
    return (⟨← nats (← f.getObjVal? "name"), ← (match f.getObjValD "enc" with | .null => return none | j => return some (← nats j)), ← (← (← f.getObjVal? "lines").getArr?).toList.mapM nats, ← (← f.getObjVal? "odd").getBool?⟩ : Real.Src)
  let mut s : T := { out := {} }
  for t in (← arr "tbs") do
    match ← (← t.getArr?).toList.mapM Json.getInt? with
    | [n, f, i, k] => s := { s with out := { s.out with seqs := s.out.seqs.push [if n < 0 then .none else .tb n.toNat, .by_ [f.toNat], .i i, .i k] } }
    | _ => throw "tb"
  for c in (← arr "excs") do s := { s with out := { s.out with excs := s.out.excs.push ⟨← c.getNat?, [], .none, [], false⟩ } }
  let path ← match j.getObjValD "path" with
    | .arr l => some <$> l.toList.mapM value
    | _ => pure none
  let p ← match path, j.getObjValD "path" with
    | some l, _ => do let (v, s') := newTuple l s; s := s'; pure (some v)
    | none, .str "missing" => pure none
    | none, _ => pure (some V.none)
  let limit ← match j.getObjValD "limit" with | .str "missing" => pure none | v => some <$> value v
  let G : Real.Cfg := { files, strs := ← (← arr "strs").mapM nats, acts := ← (← arr "acts").mapM deed, empties := ← nats (← j.getObjVal? "empties"), io := ← (← j.getObjVal? "io").getNat?, path := p, limit }
  let W := Real.world Real.more F B G
  let o ← arr "op"
  let val (i : Nat) : Except String V := value (o.getD i .null)
  let n (i : Nat) : Except String Int := (o.getD i .null).getInt?
  let show_ (v : V) : String := (shows Real.more s v #[]).1
  let p : PyLean.CoreLibs.Exs.P V Out String ← match o.head? with
    | some (.str "print") => do
      let f ← val 2
      let v ← (match o.getD 1 .null with | .arr #[.str "tb", n] => do return some (V.tb (← n.getNat?)) | .str "NULL" => pure none | j => some <$> value j)
      pure (do return toString (← fns.printTb W 0 v f))
    | some (.str "display") => do
      let f ← val 1
      let v ← (match o.getD 2 .null with | .str "NULL" => pure none | j => some <$> value j)
      let l ← n 3; let i ← n 4; let t ← (match o.getD 5 .null with | .null => pure none | j => some <$> j.getInt?); let w ← (o.getD 6 .null).getBool?
      pure (do let (r, t, l) ← fns.display W f v l i t w; return s!"{r} {match t with | none => "none" | some t => s!"(some {t})"} {match l with | none => "none" | some l => s!"(some {show_ l})"}")
    | _ => throw "op"
  match p.run 400 s with
  | none => throw "steps"
  | some (.error (.new c m), _) => throw s!"{c} {m}"
  | some (.ok r, s1) =>
    let c := match s1.cur with
      | none => "NULL"
      | some (.e n) => let x := exOf n s1; s!"{(cls Real.more x.cls).name}{x.args.map show_} {(s1.ctx (.e n)).isSome}"
      | some _ => "?"
    return Json.mkObj [("ok", .arr #[.str r, .str c, .arr (s1.out.log.map .str)])]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Tbp.Diff
