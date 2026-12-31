import PyLean.CoreLibs.Tva.Diff
import PyLean.CoreLibs.Tal.Real

/-! Difftest of Tal, difftest/corelibs_tal.py. The output is the log of what the outside is asked, with the result of each operation; a value ["r", k] is the result of operation k. -/

namespace PyLean.CoreLibs.Tal.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Tal
open PyLean.CoreLibs.Tva.Real hiding level
open PyLean.CoreLibs.Tva.Diff (dec decOpt decAct)
open PyLean.CoreLibs.Tal.Real (level)
open PyLean.CoreLibs.Cvar (step)

def fields (x : V) (s : St) : String := let a := alOf x s; s!"{show' 6 s x} {show' 6 s a.name} {show' 6 s a.qualname} {show' 6 s (a.params.getD (.t 0))}"
/-- The type parameters of a statement, made in their order: kind, name, evaluator of the default -/
def params (W : World V X St) : List (String × String × Option Nat) → L X St (List V)
  | [] => return []
  | (k, n, d) :: l => do
    let x ← (match k with | "tv" => Tva.fns.makeTypevar W.toWorld (.str n) none none | "ps" => Tva.fns.makeParamspec W.toWorld (.str n) | _ => Tva.fns.makeTvt W.toWorld (.str n) : L X St V)
    let x ← (match d with | some e => do step fun s => { s with owners := (e, x) :: s.owners }; Tva.fns.setDefault W.toWorld x (.f e) | none => return x : L X St V)
    let r ← params W l
    return x :: r
def go (j : Json) : Except String Json := do
  let arrOf (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let mut s : St := {}
  let str? (j : Json) : Option String := match j with | .str t => some t | _ => none
  let mut objs : Array Obj := #[]
  for o in ← arrOf "objs" do objs := objs.push { repr := str? o }
  let mut evs : Array Ev := #[]
  for o in ← arrOf "evs" do
    match ← o.getArr? with
    | #[l, r] => do
      let (l, s1) ← ((← l.getArr?).toList.mapM (decAct #[])).run s
      s := s1; evs := evs.push ⟨l, str? r⟩
    | _ => throw "ev"
  let mut fs : List (String × Act) := []
  for o in ← arrOf "fns" do
    match ← o.getArr? with
    | #[.str n, a] => do let (a, s1) ← (decAct #[] a).run s; s := s1; fs := (n, a) :: fs
    | _ => throw "fn"
  let (md, s1) ← (decOpt #[] (← j.getObjVal? "module")).run s
  s := s1
  let C : Case := { objs := objs, evs := evs, how := ← (← j.getObjVal? "how").getNat?, fns := fs, module := md }
  let mut regs : Array V := #[]
  let mut quals : List (Nat × String) := []
  for o in ← arrOf "ops" do
    if let .ok (.str "amake") := o.getArrVal? 0 then
      let q ← (← o.getArrVal? 2).getStr?; let e ← (← o.getArrVal? 4).getNat?
      quals := (e, q) :: quals
    let W := level C quals true 6
    let tps (l : Json) : StateT St (Except String) (List (String × String × Option Nat)) := do
      (← liftM l.getArr?).toList.mapM fun p => do match ← liftM p.getArr? with
        | #[.str k, .str n, d] => return (k, n, d.getNat?.toOption)
        | _ => throw "param"
    let one : StateT St (Except String) (L X St V × Bool) := do
      match (← liftM o.getArr?).toList with
      | [.str "make", k, n, _, _, d] => do
        let l ← tps (.arr #[.arr #[k, ← liftM (n.getArrVal? 1), d]])
        return (do let l ← params W l; return l.headD .none, false)
      | [.str "anew", name, value, ps, q] => do
        let name ← dec regs name; let value ← dec regs value; let ps ← decOpt regs ps; let q ← decOpt regs q
        return (fns.new W name value ps q, true)
      | [.str "amake", .str n, _, l, e] => do
        let l ← tps l
        let e ← liftM e.getNat?
        return (do
          let l ← params W l
          let t ← (if l.isEmpty then return .none else make (W.newTuple l) : L X St V)
          let x ← fns.make W (.str n) t (.f e)
          step fun s => { s with owners := (e, x) :: s.owners }
          return x, true)
      | [.str "gen", l] => do
        let l ← tps l
        return (do let l ← params W l; let t ← make (W.newTuple l); fns.subscriptGeneric W t, false)
      | .str "setmod" :: x :: v => do
        let x ← dec regs x; let v ← (match v with | [] => return none | v :: _ => some <$> dec regs v : StateT St (Except String) (Option V))
        return (match x with | .al _ => do fns.setModule W x v; return .none | _ => fail "LEFT OUT" "", false)
      | .str "generic" :: .str which :: .str cls :: k :: args => do
        let args ← args.mapM (dec regs); let k ← decOpt regs k
        let t ← modifyGet (newTup args)
        let kw ← (match k with | none => return none | some v => some <$> modifyGet (newTup [.str "k", v]) : StateT St (Except String) (Option V))
        let c : V := if cls = "K" then .k else .generic
        return (if which = "item" then fns.classGetitem W c t kw else fns.initSubclass W c t kw, false)
      | .str n :: rest => do
        let l ← rest.mapM (decOpt regs)
        let x := (l.getD 0 .none).getD .none; let y := (l.getD 1 .none).getD .none
        let p : L X St V := match x with
          | .al _ => (match n with
            | "value" => fns.value W x | "evvalue" => fns.evValue W x | "params" => fns.parameters W x | "tparams" => fns.typeParams W x | "module" => fns.module W x | "repr" => fns.repr W x | "reduce" => fns.reduce W x | "sub" => fns.subscript W x y
            | "iter" => Tva.fns.unpackIter W.toWorld x | _ => fail "?" n)
          | _ => fail "LEFT OUT" ""
        return (p, false)
      | _ => throw s!"operation {o.compress}"
    let ((p, isNew), s') ← one.run s
    let name := match o.getArrVal? 0 with | .ok (.str t) => t | _ => "?"
    let put (t : String) (s : St) : St := { s with log := s.log.push s!"{name} -> {t}" }
    match p.run 5000 s' with
    | none => s := put "steps" s'; regs := regs.push .none
    | some (.ok v, s1) => s := put (if isNew then fields v s1 else show' 6 s1 v) s1; regs := regs.push v
    | some (.error (.new c m), s1) => s := put (if c = "LEFT OUT" then "left out" else s!"!{c}: {m}") s1; regs := regs.push .none
    | some (.error (.out e), s1) => s := put s!"!{e.cls}: {e.msg}" s1; regs := regs.push .none
  return Json.mkObj [("ok", .arr (s.log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Tal.Diff
