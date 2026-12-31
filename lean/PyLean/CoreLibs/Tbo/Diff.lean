import PyLean.CoreLibs.Exs.Diff
import PyLean.CoreLibs.Tbo.Real

/-! Difftest of Tbo, difftest/corelibs_tbo.py -/

namespace PyLean.CoreLibs.Tbo.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real PyLean.CoreLibs.Exs.Diff PyLean.CoreLibs.Tbo

def showT (C : Array Cls) (s : T) (v : V) : StateM (Array Nat) String := match v with
  | .tb n => fun a => match a.findIdx? (· = n) with | some i => (s!"T{i}", a) | none => (s!"T{a.size}", a.push n)
  | .by_ [k] => if k < 1000 then return s!"F{k}" else match s.out.seqs.getD (k - 1000) [] with
    | [.t c, l] => do return s!"F({", ".intercalate (← (s.out.seqs.getD c []).mapM (shows C s))}, {← shows C s l})"
    | _ => return "?"
  | v => return (shows C s v #[]).1
partial def tbs (C : Array Cls) (W : World V Out) (s : T) (i : Nat) (l : List String) : StateM (Array Nat) String := do
  match (← get)[i]? with
  | none => return " ".intercalate l
  | some n =>
    let t := V.tb n
    let a ← showT C s (fns.getNext W t s)
    let b ← showT C s (W.frame t s)
    let c := match (fns.getLineno W t).run 9 s with | some (.ok (some v), _) => (shows C s v #[]).1 | _ => "?"
    tbs C W s (i + 1) (l ++ [s!"<{a}|{b}|{W.lasti t s}|{c}>"])
def go (j : Json) : Except String Json := do
  let arr (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let F ← (← arr "frames").mapM fun f => do
    let l ← (← (← f.getObjVal? "lines").getArr?).toList.mapM fun x => do return (← (← x.getArrVal? 0).getNat?, ← (← x.getArrVal? 1).getNat?, (← x.getArrVal? 2).getInt?.toOption)
    return (⟨← (← f.getObjVal? "first").getInt?, l, ← (← f.getObjVal? "instr").getInt?⟩ : Real.Code)
  let mut C := Real.more
  for c in (← arr "classes") do C := C.push { name := ← (← c.getArrVal? 0).getStr?, base := ← (← c.getArrVal? 1).getNat? }
  let W := Real.world C F
  let ne ← (← j.getObjVal? "excs").getArr?
  let mut s : T := { out := {} }
  for t in (← arr "tbs") do
    let l ← (← t.getArr?).toList.mapM Json.getInt?
    match l with
    | [n, f, i, k] => s := { s with out := { s.out with seqs := s.out.seqs.push [if n < 0 then .none else .tb n.toNat, .by_ [f.toNat], .i i, .i k] } }
    | _ => throw "tb"
  let nt := s.out.seqs.size
  for e in ne do
    let tb := (← e.getArrVal? 1).getNat?.toOption
    s := { s with out := { s.out with excs := s.out.excs.push ⟨← (← e.getArrVal? 0).getNat?, [], tb.map .tb, [], false⟩ } }
  let mut names : Array Nat := Array.range nt
  let mut enames : Array Nat := Array.range ne.size
  let mut log : Array String := #[]
  for o in (← arr "ops") do
    let name ← (← o.getArrVal? 0).getStr?
    let args := (← o.getArr?).toList.drop 1
    let val (i : Nat) : J (Option V) := match args.getD i .null with
      | .arr #[.str "f", n] => do return some (.by_ [← liftM n.getNat?])
      | j => dec? j
    let n (i : Nat) : J Int := liftM (args.getD i .null).getInt?
    let run : J (P V Out (List (Option V))) := do
      match name with
      | "new" => let a := (← val 0).getD .none; let f ← val 1; let i ← n 2; let l ← n 3; return (do let r ← fns.new W a f i l; return [r])
      | "set" => let t := (← val 0).getD .none; let v ← val 1; return (do let r ← fns.setNext W t v; return [some (.i r)])
      | "dir" => return (do let r ← fns.dir W; return [r])
      | "from" => let a ← val 0; let f := (← val 1).getD .none; return (do let r ← fns.fromFrame W a f; return [r])
      | "here" => let e ← val 0; let f := (← val 1).getD .none; return (do Exs.setRaised_ W.toWorld e; let r ← fns.here W f; return [some (.i r)])
      | "add" => let e ← val 0; let a ← liftM (nats (args.getD 1 .null)); let b ← liftM (nats (args.getD 2 .null)); let l ← n 3; return (do Exs.setRaised_ W.toWorld e; fns.add W a b l; return [])
      | _ => throw name
    let (p, s') ← run.run s
    match p.run 500 { s' with cur := none } with
    | none => throw "steps"
    | some (.error (.new c m), _) => throw s!"{c} {m}"
    | some (.ok r, s1) =>
      let excs : StateM (Array Nat × Array Nat) String := do
        let sh (v : Option V) : StateM (Array Nat × Array Nat) String := fun (a, b) => match v with
          | none => ("NULL", (a, b))
          | some (.e n) => let (x, b) := shows C s1 (.e n) b; (x, (a, b))
          | some (.t n) => (s!"{((s1.out.seqs.getD n []).map fun v => (shows C s1 v #[]).1)}", (a, b))
          | some v => let (x, a) := showT C s1 v a; (x, (a, b))
        let r ← r.mapM sh
        let c ← sh s1.cur
        let mut l := #[]
        for i in [0:100] do
          let (_, b) ← get
          match b[i]? with
          | none => pure ()
          | some n =>
            let x := exOf n s1
            l := l.push s!"{(cls C x.cls).name}<{x.args.map fun v => (shows C s1 v #[]).1}|{← sh (s1.ctx (.e n))}|{← sh x.tb}>"
        let (a, b) ← get
        let (t, a) := tbs C W s1 0 [] a
        set (a, b)
        return s!"{name} -> {r} cur {c} {" ".intercalate l.toList} {t}"
      let (l, (a, b)) := excs.run (names, enames)
      names := a
      enames := b
      log := log.push l
      s := s1
  return Json.mkObj [("ok", .arr (log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Tbo.Diff
