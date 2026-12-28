import PyLean.DiffCore
import PyLean.TextLibs.Em.Parts
import PyLean.TextLibs.Em.Heads
import PyLean.TextLibs.Em.DocExt

/-! `emp.*` difftest cases, see difftest/textlibs_email_parts.py -/

namespace PyLean.TextLibs.Em.Pt

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)

def tx (j : Json) : Except String T := do return cs (← j.getStr?)
def otx (j : Json) : Except String (Option T) := do if j == .null then return none else return some (← tx j)
/-- A text as its code points: U+0085 would end a line of the output -/
def jt (t : T) : Json := toJson t
def rdP : Nat → Json → Except String P
  | 0, _ => throw "deep"
  | n + 1, j => do
    let a := (← j.getArr?)
    let g (i : Nat) : Json := a.getD i .null
    return .mk (← (g 0).getNat?) (← tx (g 1)) (← tx (g 2)) (← (g 3).getBool?) (← otx (g 4)) (← otx (g 5)) (← (g 6).getBool?) (← (← (g 7).getArr?).toList.mapM (rdP n))
def jev : Hd.Ev → Json
  | .raw n v => toJson [toJson "raw", jt n, jt v]
  | .defect c l => toJson [toJson "defect", toJson c, jt l]
  | .unix l => toJson [toJson "unix", jt l]
  | .unread l => toJson [toJson "unread", jt l]
def rdD (j : Json) : Except String (Option T) := do if j == .null then return none else return some (← (← j.getArr?).toList.mapM fun x => x.getNat?)
def rdT (j : Json) : Except String T := do return (← rdD j).getD []
def rdAttr (j : Json) : Except String Dx.Attr := do
  let a := ← j.getArr?
  let ls ← (← (a.getD 2 .null).getArr?).toList.mapM fun x => do
    let x := ← x.getArr?
    let l := x.getD 1 .null
    let k ← rdT (x.getD 0 .null)
    if l == .null then return (k, none)
    return (k, some (← rdD ((← l.getArr?).getD 0 .null)))
  return ⟨← rdT (a.getD 0 .null), ← rdD (a.getD 1 .null), ls⟩
def jd (d : Option T) : Json := match d with | none => .null | some t => toJson t
def run (fn : String) (j : Json) : Except String Json := do
  if fn == "emp.body" then
    let p ← rdP 50 (← field j "tree")
    let pr ← (← (← field j "prefs").getArr?).toList.mapM tx
    return Json.mkObj [("ok", toJson ((findBody pr p).map fun x => toJson [x.1, x.2.id]))]
  else if fn == "emp.att" then
    match iterAttachments (← rdP 50 (← field j "tree")) with
    | .ok l => return Json.mkObj [("ok", toJson (l.map P.id))]
    | .error e => return Json.mkObj [("exc", toJson e.1), ("msg", toJson (String.ofList (e.2.map Char.ofNat)))]
  else if fn == "emp.doc" then
    let c : Dx.Cls := ⟨← rdD (← field j "doc"), ← rdD (← field j "base0"), ← (← (← field j "attrs").getArr?).toList.mapM rdAttr⟩
    let (d, l, e) := Dx.extend c
    return Json.mkObj [("ok", toJson [jd d, toJson (l.map jd), match e with | none => Json.null | some e => toJson [toJson e.1, jt e.2]])]
  else
    let ls ← (← (← field j "lines").getArr?).toList.mapM tx
    let (ev, e) := Hd.parseHeaders (← (← field j "raises").getBool?) ls
    return Json.mkObj [("ok", toJson [toJson (ev.map jev), match e with
      | .done => Json.null | .raised c l => toJson [toJson c, jt l] | .assertion => toJson ["AssertionError"] | .index => toJson ["IndexError"]])]
end PyLean.TextLibs.Em.Pt
