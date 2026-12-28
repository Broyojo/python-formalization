import PyLean.DiffCore
import PyLean.TextLibs.Rt.LogHand

/-! `li.*` difftest cases, see difftest/textlibs_loginst.py -/

namespace PyLean.TextLibs.Rt.Li

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.TextLibs.Tb (T)

def arr (j : Json) : Except String (List Json) := do return (← j.getArr?).toList
def pairsOf (f : Json → Except String α) (j : Json) : Except String (List (T × α)) := do
  (← arr j).mapM fun p => do return (cs (← (← p.getArrVal? 0).getStr?), ← f (← p.getArrVal? 1))
def txt (j : Json) : Except String T := do return cs (← j.getStr?)
def outOf (j : Json) : Except String (Except E Nat) := do
  match j.getNat? with
  | .ok n => return .ok n
  | .error _ => return .error ⟨← (← j.getArrVal? 0).getStr?, ← txt (← j.getArrVal? 1)⟩
def cfgOf (j : Json) : Except String Cfg := do
  let s ← pairsOf (pairsOf txt) (← field j "sects")
  let l ← pairsOf Json.getInt? (← field j "levels")
  let i ← pairsOf (fun x => match x.getInt? with
    | .ok n => pure (.ok n)
    | .error _ => return .error ⟨← (← x.getArrVal? 0).getStr?, ← txt (← x.getArrVal? 1)⟩) (← field j "ints")
  return ⟨fun n => get n s, fun n => get n l, fun n => (get n i).getD (.error ⟨"not given", []⟩)⟩
def ofT (t : T) : String := String.ofList (t.map Char.ofNat)
def jT (t : T) : Json := toJson (ofT t)
def jE (e : E) : Json := toJson [toJson e.cls, jT e.arg]
def lgrOf (j : Json) : Except String (Option Lgr) := do
  if j == .null then return none
  return some ⟨← (← j.getArrVal? 0).getInt?, ← (← arr (← j.getArrVal? 1)).mapM Json.getNat?, ← (← j.getArrVal? 2).getInt?, ← (← j.getArrVal? 3).getInt?⟩
def jL (l : Lgr) : Json := toJson [toJson l.level, toJson l.handlers, toJson l.propagate, toJson l.disabled]
def jO (o : Option Nat) : Json := match o with | none => .null | some n => toJson n
def run (fn : String) (j : Json) : Except String Json := do
  let c ← cfgOf j
  if fn == "li.loggers" then
    let hs ← pairsOf Json.getNat? (← field j "handlers")
    let some root ← lgrOf (← field j "root") | throw "root"
    let s : Reg := ⟨root, ← pairsOf lgrOf (← field j "dict")⟩
    let (r, s') := installLoggers c hs (← getInt j "disable") s
    return Json.mkObj [("ok", toJson [match r with | .ok () => Json.null | .error e => jE e, jL s'.root,
      toJson (s'.dict.map fun p => toJson [jT p.1, match p.2 with | none => Json.null | some l => jL l])])]
  else
    let kl ← pairsOf outOf (← field j "classes")
    let ev ← pairsOf outOf (← field j "values")
    let bad ← (← arr (← field j "bad")).mapM fun p => do
      return (← (← p.getArrVal? 0).getNat?, ← (← p.getArrVal? 1).getNat?, ← (← p.getArrVal? 2).getNat?, E.mk (← (← p.getArrVal? 3).getStr?) (← txt (← p.getArrVal? 4)))
    let mem ← (← arr (← field j "mem")).mapM Json.getNat?
    let fs ← pairsOf Json.getNat? (← field j "formatters")
    let un : Except E Nat := .error ⟨"unmodelled", []⟩
    let o : Out := ⟨fun t => (get t kl).getD un, fun t => (get t ev).getD un,
      fun a b k => match bad.find? fun p => p.1 = a ∧ p.2.1 = b ∧ p.2.2.1 = k with | some p => .error p.2.2.2 | none => .ok (), fun a => mem.contains a⟩
    return Json.mkObj [("ok", match installHandlers c o fs with
      | .error e => toJson [jE e]
      | .ok (d, hp) => toJson [Json.null, toJson (d.map fun p => toJson [jT p.1, toJson p.2]),
        toJson (hp.map fun h => toJson [toJson h.cls, toJson h.args, toJson h.kw, jT h.name, toJson (h.level.getD 0), jO h.fmt, jO h.target])])]
end PyLean.TextLibs.Rt.Li
