import PyLean.DiffCore
import PyLean.CoreLibs.Osv.Real

/-! Difftest of Osv, difftest/corelibs_osv.py -/

namespace PyLean.CoreLibs.Osv.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Osv PyLean.CoreLibs.Osv.Real

def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM fun x => x.getNat?
partial def dec (j : Json) : StateT St (Except String) V := do
  let k ← liftM (j.getArrVal? 0 >>= Json.getStr?)
  let a := j.getArrVal? 1
  match k with
  | "none" => return .none | "ell" => return .ell | "ni" => return .ni
  | "b" => return .b (← liftM (a >>= Json.getBool?)) | "i" => return .i (← liftM (a >>= Json.getInt?)) | "o" => return .o (← liftM (a >>= Json.getNat?))
  | "s" => return .s (← liftM (a >>= nats)) | "ss" => return .ss (← liftM (a >>= nats)) | "by" => return .by_ (← liftM (a >>= nats)) | "bs" => return .bs (← liftM (a >>= nats))
  | "l" => do let l ← (← liftM (a >>= Json.getArr?)).toList.mapM dec; modifyGet (newSeq .l l)
  | "t" => do let l ← (← liftM (a >>= Json.getArr?)).toList.mapM dec; if l.isEmpty then return .e else modifyGet (newSeq .t l)
  | _ => throw k
def decAct (j : Json) : StateT St (Except String) Act := do
  match j.getArrVal? 0 with
  | .ok (.str "exc") => return .exc (← liftM (j.getArrVal? 1 >>= Json.getStr?))
  | _ => return .val (← dec (← liftM (j.getArrVal? 1)))
partial def shows (s : St) (v : V) : String := match v with
  | .none => "None" | .b v => if v then "True" else "False" | .ell => "Ellipsis" | .ni => "NotImplemented" | .i n => toString n | .s l => s!"s{l}" | .ss l => s!"ss{l}" | .by_ l => s!"b{l}" | .bs l => s!"bs{l}" | .e => "()"
  | .l n => s!"[{", ".intercalate ((s.seqs.getD n []).map (shows s))}]" | .t n => s!"({", ".intercalate ((s.seqs.getD n []).map (shows s))})" | .o n => s!"o{n}" | _ => "?"
def go (j : Json) : Except String Json := do
  let mut s : St := {}
  let mut C : Array Ob := #[]
  for o in (← (← j.getObjVal? "objs").getArr?) do
    let get (k : String) : StateT St (Except String) Act := do decAct (← liftM (o.getObjVal? k))
    let opt (k : String) : StateT St (Except String) (Option Act) := do match ← liftM (o.getObjVal? k) with | .null => return none | j => some <$> decAct j
    let str (k : String) : Except String String := do (← o.getObjVal? k).getStr?
    let ob : StateT St (Except String) Ob := do
      let cls ← liftM (str "cls")
      let mod ← liftM (str "mod")
      let a1 ← get "repr"
      let a2 ← get "str"
      let a3 ← opt "bytes"
      let a4 ← opt "hash"
      let a5 ← get "bool"
      let a6 ← get "ne"
      let a7 ← get "dir"
      let a8 ← get "qual"
      let a9 ← get "modu"
      let a10 ← get "abs"
      let call ← liftM (o.getObjVal? "call" >>= Json.getBool?)
      let del ← liftM (o.getObjVal? "del")
      return ⟨cls, mod, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, call, del.getBool?.toOption, true⟩
    let (b, s1) ← ob.run s
    C := C.push b; s := s1
  let W := world C
  let mut k := 0
  for o in (← (← j.getObjVal? "ops").getArr?) do
    let name ← (← o.getArrVal? 0).getStr?
    let args := (← o.getArr?).toList.drop 1
    let v (i : Nat) : StateT St (Except String) V := dec (args.getD i .null)
    let v? (i : Nat) : StateT St (Except String) (Option V) := match args.getD i .null with | .null => return none | j => some <$> dec j
    let n (i : Nat) : StateT St (Except String) Nat := liftM (args.getD i .null).getNat?
    let sh (p : L X St V) : L X St String := do let v ← p; withS fun s => return shows s v
    let yes (p : L X St Bool) : L X St String := do let b ← p; return (if b then "1" else "0")
    let int (p : L X St Int) : L X St String := do let b ← p; return toString b
    let one : StateT St (Except String) (L X St String) := do
      match name with
      | "ascii" => return sh (fns.ascii W (← v? 0))
      | "bytes" => return sh (fns.bytes W (← v? 0))
      | "fstr" => return sh (fns.functionStr W (← v 0))
      | "print" => do
        let fp ← n 1; let fl ← liftM (args.getD 2 .null).getInt?; let x ← v? 0
        return (do fns.print W x fp fl; return "0")
      | "dump" => do let x ← v? 0; return (do fns.dump W x; return "None")
      | "hashnot" => return int (fns.hashNot W (← v 0))
      | "hash" => return int (fns.hash W (← v 0))
      | "not" => return yes (fns.not W (← v 0))
      | "callable" => do let x ← v? 0; return withS fun s => return (if fns.callable W x s then "1" else "0")
      | "abstract" => do let x ← v 0; return yes (fns.isAbstract W (if x = .none then none else some x))
      | "selfiter" => return sh (fns.selfIter W (← v 0))
      | "nextnot" => return sh (fns.nextNot W (← v 0))
      | "dir" => return sh (fns.dir W (some (← v 0)))
      | "locals" => do let x ← v 0; modify fun s => { s with locals := x }; return sh (fns.dir W none)
      | "nonerepr" => return sh (fns.noneRepr W .none) | "nonebool" => return yes (fns.noneBool W .none) | "nonehash" => return int (fns.noneHash W .none)
      | "nirepr" => return sh (fns.niRepr W .ni) | "nireduce" => return sh (fns.niReduce W .ni) | "nibool" => return yes (fns.niBool W .ni)
      | "nonenew" | "ninew" => do
        let kw ← v? 0; let a ← (args.drop 1).mapM dec
        let kw : List (V × V) := match kw with | none => [] | some v => [(.s (codes "k"), v)]
        return sh (if name = "ninew" then fns.niNew W a kw else fns.noneNew W a kw)
      | "enter" => return yes (fns.enter W (← v 0))
      | "leave" => do let x ← v 0; return (do fns.leave W x; return "None")
      | "is" => do let x ← v 0; let y ← v 1; return withS fun _ => return (if fns.is W x y then "1" else "0")
      | "isnone" => do let x ← v 0; return return (if fns.isNone W x then "1" else "0")
      | "istrue" => do let x ← v 0; return return (if fns.isTrue W x then "1" else "0")
      | "isfalse" => do let x ← v 0; return return (if fns.isFalse W x then "1" else "0")
      | "const" => return sh (fns.getConstant W (← n 0))
      | "constb" => return sh (fns.getBorrowed W (← n 0))
      | "final" => do let x ← v 0; return (do fns.callFinalizer W x; return "None")
      | "dealloc" => do
        let x := V.f (← n 0) k
        let two ← n 1
        return (do
          let a ← fns.fromDealloc W x
          if a = true ∧ two = 2 then do let b ← fns.fromDealloc W x; return s!"1 {if b then "1" else "0"}" else return (if a then "1" else "0"))
      | "immortal" => do
        let x : V := match args.getD 0 .null with | .str "inst" => .f 0 k | .str "list" => .l 99 | .str "dict" => .td | .str "int" => .i 7 | .str "str" => .s [97] | .str "ss" => .ss [97] | .str "bytes" => .by_ [97] | _ => .mb []
        let more ← n 1
        let gc ← n 2
        modify fun s => { s with refs := [(x, 1 + more)], gcs := if gc = 1 then [x] else [] }
        return (do
          let a ← fns.setImmortal W x
          let r ← withS fun s => return s!"{if immortal (W.refcnt x s) then "1" else "0"} {if W.tracked x s then "1" else "0"}"
          let b ← fns.setImmortal W x
          return s!"{if a then "1" else "0"} {r} {if b then "1" else "0"}")
      | _ => throw name
    k := k + 1
    let (p, s') ← one.run s
    let s' := { s' with out := [], err := [], bad := [], refs := if name = "immortal" then s'.refs else [] }
    let written (s : St) : St := if name = "print" then { s with log := s.log.push s!"wrote {s.out}" } else if name = "dump" then { s with log := s.log.push s!"wrote {s.err}" } else s
    match p.run 5000 s' with
    | none => throw "steps"
    | some (.ok v, s1) => let s1 := written s1; s := { s1 with log := s1.log.push s!"{name} -> {v}" }
    | some (.error (.new c m), s1) => let s1 := written s1; s := { s1 with log := s1.log.push s!"{name} -> !{c}: {m}" }
    | some (.error (.out e), s1) => let s1 := written s1; s := { s1 with log := s1.log.push s!"{name} -> !{e.cls}: {e.msg}" }
  return Json.mkObj [("ok", .arr (s.log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Osv.Diff
