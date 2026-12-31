import PyLean.DiffCore
import PyLean.CoreLibs.Exs.Real

/-! Difftest of Exs, difftest/corelibs_exs.py -/

namespace PyLean.CoreLibs.Exs.Diff

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Blt PyLean.CoreLibs.Hamt PyLean.CoreLibs.Exs PyLean.CoreLibs.Exs.Real
open PyLean.CoreLibs.Osv (u8 codes)
open PyLean.CoreLibs.Cvar (step)

def nats (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM fun x => x.getNat?
abbrev J := StateT T (Except String)
partial def dec (j : Json) : J V := do
  let k ← liftM (j.getArrVal? 0 >>= Json.getStr?)
  let a := j.getArrVal? 1
  let n : J Nat := liftM (a >>= Json.getNat?)
  match k with
  | "none" => return .none | "deep" => return .deep
  | "i" => return .i (← liftM (a >>= Json.getInt?)) | "s" => return .s (← liftM (a >>= nats)) | "c" => return .c (← n) | "e" => return .e (← n) | "o" => return .o (← n) | "tb" => return .tb (← n)
  | "t" => do let l ← (← liftM (a >>= Json.getArr?)).toList.mapM dec; modifyGet (newTuple l)
  | _ => throw k
def dec? (j : Json) : J (Option V) := match j with | .null => return none | j => some <$> dec j
def decAct (j : Json) : J Act := do
  match j.getArrVal? 0 with
  | .ok (.str "exc") => return .exc (← liftM (j.getArrVal? 1 >>= Json.getNat?))
  | .ok (.str "set") => return .set (← liftM (j.getArrVal? 1 >>= Json.getNat?))
  | _ => return .val (← dec (← liftM (j.getArrVal? 1)))
def optAct (j : Json) : J (Option Act) := match j with | .null => return none | j => some <$> decAct j
/-- A value in a log; exceptions by the number of their first appearance -/
partial def shows (C : Array Cls) (s : T) (v : V) : StateM (Array Nat) String := match v with
  | .none => return "None" | .s l => return s!"s{l}" | .by_ l => return s!"b{l}" | .i n => return toString n | .c n => return (cls C n).name | .o n => return s!"o{n}" | .tb n => return s!"tb{n}" | .deep => return "deep"
  | .t n => return s!"({", ".intercalate (← (s.out.seqs.getD n []).mapM (shows C s))})"
  | .e n => fun a => match a.findIdx? (· = n) with | some i => (s!"e{i}", a) | none => (s!"e{a.size}", a.push n)
def show? (C : Array Cls) (s : T) : Option V → StateM (Array Nat) String | none => return "NULL" | some v => shows C s v
partial def dump (C : Array Cls) (s : T) (i : Nat) (l : List String) : StateM (Array Nat) String := do
  let a ← get
  match a[i]? with
  | none => return " ".intercalate l
  | some n =>
    let x := exOf n s
    let args ← x.args.mapM (shows C s)
    let c ← show? C s (s.ctx (.e n))
    let d ← show? C s (s.cause (.e n))
    let t ← show? C s x.tb
    dump C s (i + 1) (l ++ [s!"{(cls C x.cls).name}<{", ".intercalate args}|{c}|{d}|{s.suppress (.e n)}|{t}|{x.notes}>"])
def go (j : Json) : Except String Json := do
  let arr (k : String) : Except String (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let build : J (Array Cls × Array Act) := do
    let mut C := #[]
    for c in (← liftM (arr "classes")) do
      let g (k : String) := c.getObjVal? k
      C := C.push ⟨← liftM (g "name" >>= Json.getStr?), ← liftM (g "base" >>= Json.getNat?), ← optAct (← liftM (g "new")), ← liftM (g "one" >>= Json.getBool?), ← optAct (← liftM (g "check"))⟩
    let mut R := #[]
    for r in (← liftM (arr "objs")) do R := R.push (← decAct r)
    let mut k := 0
    for e in (← liftM (arr "excs")) do
      let g (n : String) := e.getObjVal? n
      let args ← (← liftM (g "args" >>= Json.getArr?)).toList.mapM dec
      let c ← liftM (g "cls" >>= Json.getNat?)
      let tb ← dec? (← liftM (g "tb"))
      let ctx ← dec? (← liftM (g "ctx"))
      let odd ← liftM (g "odd" >>= Json.getBool?)
      let me := V.e k
      modify fun s => { s with out := { s.out with excs := s.out.excs.push ⟨c, args, tb, [], odd⟩ }, ctx := upd s.ctx me ctx }
      k := k + 1
    let st ← (← liftM (arr "stack")).mapM dec?
    let cur ← dec? (← liftM (j.getObjVal? "cur"))
    modify fun s => { s with top := st.head?.join, below := st.drop 1, cur := cur }
    return (C, R)
  let ((C, R), s0) ← build.run { out := {} }
  let mut s := s0
  let W := world C R
  let mut names : Array Nat := Array.range s0.out.excs.size
  let mut log : Array String := #[]
  for o in (← arr "ops") do
    let name ← (← o.getArrVal? 0).getStr?
    let args := (← o.getArr?).toList.drop 1
    let v? (i : Nat) : J (Option V) := dec? (args.getD i .null)
    let v (i : Nat) : J V := dec (args.getD i .null)
    let by_ (i : Nat) : J (List Nat) := liftM (nats (args.getD i .null))
    let u (p : P V Out Unit) : P V Out (List (Option V)) := do p; return []
    let one (p : P V Out (Option V)) : P V Out (List (Option V)) := do let a ← p; return [a]
    let num (p : P V Out Bool) : P V Out (List (Option V)) := do let a ← p; return [some (.i (if a then 1 else 0))]
    let three (p : P V Out (Option V × Option V × Option V)) : P V Out (List (Option V)) := do let (a, b, c) ← p; return [a, b, c]
    let f : J (List (Pc V)) := do match args.getD 1 .null with
      | .str "R" => return [.t "a ", .R (← v 2), .t " b"] | .str "S" => return [.S (← v 2)] | .str "two" => return [.R (← v 2), .t "x", .R (← v 3)]
      | .str "sd" => return [.t "[", .s (← by_ 2), .t "] ", .d (← liftM (args.getD 3 .null).getInt?), .t "%"] | _ => return [.t "plain"]
    let run : J (P V Out (List (Option V))) := do
      match name with
      | "set" => return u (fns.setRaised W (← v? 0))
      | "get" => return one (fns.getRaised W)
      | "occ" => return withS fun s => return [fns.occurred W s]
      | "top" => return withS fun s => return [some (.i (fns.topmost W s).1), (fns.topmost W s).2]
      | "setobject" => return u (fns.setObject W (← v 0) (← v? 1))
      | "restore" => return u (fns.restore W (← v? 0) (← v? 1) (← v? 2))
      | "clear" => return u (fns.clear W)
      | "fetch" => return three (fns.fetch W)
      | "keyerror" => return u (fns.setKeyError W (← v 0))
      | "setnone" => return u (fns.setNone W (← v 0))
      | "setstring" => return u (fns.setString W (← v 0) (← by_ 1))
      | "setlocale" => return u (fns.setLocale W (← v 0) (← by_ 1))
      | "format" => return one (fns.format W (← v 0) (← f))
      | "badarg" => return (do let n ← fns.badArgument W; return [some (.i n)])
      | "nomem" => return one (fns.noMemory W)
      | "badcallat" => return u (fns.badCallAt W (← by_ 0) (← liftM (args.getD 1 .null).getInt?))
      | "badcall" => return u (fns.badCall W)
      | "given" => return num (fns.given W 0 (← v? 0) (← v? 1))
      | "matches" => return num (fns.matches' W 0 (← v? 0))
      | "normalize" => return three (fns.normalize W 0 (← v? 0) (← v? 1) (← v? 2))
      | "excinfo" => return withS fun s => let (a, b, c) := fns.excInfo W s; return [some a, b, some c]
      | "sysinfo" => return withS fun s => one (do let t ← fns.excTuple W (fns.topmost W s).2; return some t)
      | "handled" => return withS fun s => return [fns.handled W s]
      | "sethandled" => return u (fns.setHandled W (← v? 0))
      | "setexcinfo" => return u (fns.setExcInfo W (← v? 0) (← v? 1) (← v? 2))
      | "chain1" => return u (fns.chain1 W (← v? 0))
      | "throw" => do
        let e ← v 0
        let h ← v? 1
        return u (do fns.setRaised W (some e); step (fun s => { s with top := h, below := s.top :: s.below }); fns.chainItem W; step (fun s => { s with top := s.below.head?.join, below := s.below.drop 1 }); step fun s => match s.cur with | some (.e n) => setExc n (fun x => { x with tb := some (.tb 99) }) s | _ => s)
      | "cause" => return one (fns.formatCause W (← v 0) (← f))
      | "note" => return u (fns.formatNote W (← f))
      | _ => throw name
    let (p, s') ← run.run s
    match p.run 500 { s' with out := { s'.out with log := #[] } } with
    | none => throw "steps"
    | some (.error (.new c m), _) => throw s!"{c} {m}"
    | some (.ok r, s1) =>
      let line : StateM (Array Nat) String := do
        let a ← r.mapM (show? C s1)
        let b ← show? C s1 s1.cur
        let t ← (s1.top :: s1.below).mapM (show? C s1)
        let d ← dump C s1 0 []
        return s!"{name} -> {a} cur {b} stack {t} room {s1.headroom} {s1.out.log} {d}"
      let (l, names') := line.run names
      names := names'
      log := log.push l
      s := s1
  return Json.mkObj [("ok", .arr (log.map .str))]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Exs.Diff
