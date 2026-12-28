import PyLean.DiffCore
import PyLean.TextLibs.Rt.LogBasic
import PyLean.TextLibs.Rt.LogDictH
import PyLean.TextLibs.Rt.DiffL

/-! `lm.*` difftest cases, see difftest/textlibs_logcall.py -/

namespace PyLean.TextLibs.Rt.Lm

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)
open PyLean.TextLibs.Rt.Li (E arr pairsOf txt jT jE ofT)

def ex (f : Json → Except String α) (j : Json) : Except String (Except E α) := do
  match j.getObjVal? "e" with
  | .ok e => return .error ⟨← (← e.getArrVal? 0).getStr?, ← txt (← e.getArrVal? 1)⟩
  | .error _ => return .ok (← f (← field j "v"))
def unm : Except E α := .error ⟨"unmodelled", []⟩
namespace B
open Bc
def v (j : Json) : Except String Bc.V := match j with
  | .null => .ok .none
  | .bool b => .ok (.b b)
  | .str s => .ok (.s (cs s))
  | .num _ => do return .i (← j.getInt?)
  | _ => match j.getObjVal? "hs" with
    | .ok l => do return .hs (← (← arr l).mapM Json.getNat?)
    | .error _ => do return .o (← getNat j "o")
def jv : Bc.V → Json
  | .none => .null | .b x => .bool x | .i x => toJson x | .s t => jT t
  | .hs l => Json.mkObj [("hs", toJson l)] | .o n => Json.mkObj [("o", toJson n)]
def tab (n : Nat) (f : Json → Except String α) (j : Json) : Except String (List Bc.V → Except E α) := do
  let l ← (← arr j).mapM fun p => do return ((← (List.range n).mapM fun i => do v (← p.getArrVal? i)), ← ex f (← p.getArrVal? n))
  return fun k => ((l.find? fun p => decide (p.1 = k)).map (·.2)).getD unm
def jf : F → Json
  | .given x => toJson [toJson "given", jv x]
  | .new a b c => toJson [toJson "new", jv a, jv b, jv c]
def jk : K → Json
  | .there => toJson ["there"]
  | .file a b c d => toJson [toJson "file", jv a, jv b, jv c, jv d]
  | .stream a => toJson [toJson "stream", jv a]
def go (j : Json) : Except String Json := do
  let has ← tab 1 Json.getBool? (← field j "hasB")
  let enc ← tab 1 v (← field j "enc")
  let op ← tab 4 (fun _ => .ok ()) (← field j "opens")
  let fm ← tab 3 (fun _ => .ok ()) (← field j "fmt")
  let lv ← tab 1 Json.getInt? (← field j "level")
  let w : W := ⟨fun a => has [a], fun a => match enc [a] with | .ok x => x | .error _ => .o 999, fun a b c d => op [a, b, c, d], fun a b c => fm [a, b, c], fun a => lv [a]⟩
  let hs ← (← arr (← field j "tab")).mapM fun x => do let y ← v x; return ({ fmt := if x == .null then none else some (.given y) } : Hn)
  let s : S := ⟨← getInt j "root", ← (← arr (← field j "hands")).mapM Json.getNat?, fun i => hs[i]?.getD {}, hs.length⟩
  let (r, s') := basicConfig w (← pairsOf v (← field j "kw")) s
  return Json.mkObj [("ok", toJson [match r with | .ok () => Json.null | .error e => jE e, toJson s'.level, toJson s'.hands,
    toJson ((List.range s'.top).map fun i => let h := s'.tab i; toJson [jk h.kind, (match h.fmt with | none => Json.null | some f => jf f), toJson h.closed])])]
end B
namespace H
open Dh
def v (j : Json) : Except String Dh.V := match j with
  | .null => .ok .none
  | .str s => .ok (.s (cs s))
  | _ => do return .o (← j.getNat?)
def jv : Dh.V → Json | .none => .null | .s t => jT t | .o n => toJson n
def jfac : Fac → Json | .call x => toJson [toJson "call", jv x] | .queueH x => toJson [toJson "queue", jv x]
def jact : Act → Json
  | .fmt x => toJson [toJson "fmt", jv x] | .level x => toJson [toJson "level", jv x] | .filters x => toJson [toJson "filters", jv x]
  | .attr n x => toJson [toJson "attr", jT n, jv x]
def jd (d : D) : Json := toJson (d.map fun p => toJson [jT p.1, jv p.2])
def look (l : List (Json × Json)) (k : Json) : Except E Json := match l.find? fun p => p.1 == k with
  | none => unm
  | some p => match ex (fun j => .ok j) p.2 with | .ok r => r | .error _ => unm
def tb (j : Json) : Except String (List (Json × Json)) := do (← arr j).mapM fun p => do return (← p.getArrVal? 0, ← p.getArrVal? 1)
/-- A new list as a value: the numbers of its members, base 100 from 1000 on; 25 is the empty list -/
def code (l : List Dh.V) : Dh.V := if l = [] then .o 25 else .o (l.foldl (fun n v => match v with | .o k => n * 100 + k | _ => n * 100 + 99) 10)
def go (j : Json) : Except String Json := do
  let t ← tb (← field j "vals")
  let at' (f : String) (x : Dh.V) : Except E Json := match t.find? fun p => p.1 == jv x with
    | none => unm
    | some p => match p.2.getObjVal? f with
      | .error _ => unm
      | .ok r => match ex (fun j => .ok j) r with | .ok r => r | .error _ => unm
  let val (f : String) (x : Dh.V) : Except E Dh.V := at' f x >>= fun r => match v r with | .ok r => .ok r | .error _ => unm
  let is (f : String) (x : Dh.V) : Bool := match at' f x with | .ok (.bool b) => b | _ => false
  let makes ← tb (← field j "makes")
  let acts ← tb (← field j "acts")
  let bads ← (← arr (← field j "badids")).mapM txt
  let conv ← (← field j "conv").getBool?
  let w : W := {
    conv := conv
    truth := is "truth", repr := fun x => match at' "repr" x with | .ok (.str s) => cs s | _ => cs "?"
    fmtAt := val "fmt", handAt := val "hand", isHandler := is "isH", resolve := val "resolve", custom := val "custom", call0 := val "call0"
    tuple := fun x => (val "tuple" x).toOption.getD (.o 999), level := val "level", callable := is "callable"
    kind := fun x => match at' "kind" x with | .ok (.str "mem") => some .mem | .ok (.str "queue") => some .queue | .ok (.str "smtp") => some .smtp | .ok (.str "syslog") => some .syslog | .ok (.str "other") => some .other | _ => none
    isType := is "isType", isListener := is "isListener", isDict := is "isDict", parens := is "parens", queueLike := is "queueLike"
    items := fun x => match at' "items" x with
      | .error e => ([], some e)
      | .ok r => ((match r.getArrVal? 0 >>= arr >>= fun l => l.mapM v with | .ok l => l | .error _ => [.o 998]), if (r.getArrVal? 1 >>= Json.getBool?).toOption = some true then some ⟨"x", []⟩ else none)
    tup := fun x => match at' "tup" x with
      | .ok (.arr l) => (l.toList.mapM v).toOption
      | _ => none
    list := code, props := fun x => match at' "props" x with | .ok r => (match pairsOf v r with | .ok r => r | .error _ => []) | .error _ => []
    ident := fun t => t ∉ bads
    make := fun f kw => (look makes (toJson [jfac f, jd kw])).map fun _ => 0
    act := fun _ a => (look acts (jact a)).map fun _ => () }
  let (r, d) := configureHandler w (← pairsOf v (← field j "config"))
  return Json.mkObj [("ok", toJson [match r with | .ok n => toJson n | .error e => jE e, jd d])]
end H
def run (fn : String) (j : Json) : Except String Json := if fn == "lm.basic" then B.go j else H.go j
end PyLean.TextLibs.Rt.Lm
