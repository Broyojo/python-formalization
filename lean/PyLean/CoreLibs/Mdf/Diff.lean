import PyLean.DiffCore
import PyLean.CoreLibs.Mdf.Real
import PyLean.CoreLibs.Gta.Diff

/-! Difftest of Mdf, difftest/corelibs_mdf.py: after each call the answer, the exception, what was called, and the dict and the state of each module -/

namespace PyLean.CoreLibs.Mdf.Diff

open Lean PyLean PyLean.Diff
open PyLean.CoreLibs.Flp (Exc T cs)
open PyLean.CoreLibs.Mdf.Real
open PyLean.CoreLibs.Gta.Diff (nats orNull int?)

abbrev J := Except String
def ornat (j : Json) : J (Option Nat) := orNull Json.getNat? j
def pairs (j : Json) : J (List (O × O)) := do (← j.getArr?).toList.mapM fun p => do match ← nats p with | [a, b] => return (a, b) | _ => throw "pair"
def val (j : Json) : J Val := do match ← j.getArr? with
  | #[.str "none"] => return .none
  | #[.str "str", t] => return .str (← t.getStr?)
  | #[.str "sur", t] => return .sur (← t.getStr?)
  | #[.str "obj"] => return .obj
  | #[.str "mod", a, b] => return .mod (← ornat a) (← ornat b)
  | _ => throw s!"val {j}"
def slot (j : Json) : J (Slot O) := do match ← j.getArr? with
  | #[.str "exec", f] => return .exec (600 + (← f.getNat?))
  | #[.str "other"] => return .other
  | #[.str "bad", n] => return .invalid (.msg "SystemError" (cs s!"unknown module slot ID {← n.getNat?}"))
  | _ => throw "slot"
def sErr : Err O → String | .plain e => "raise " ++ excText e | .caused e c => s!"raise {excText e} from {excText c}"
def sOpt : Option O → String | none => "NULL" | some o => sO o
def sSt : Option (List Nat) → String | none => "NULL" | some l => toString l
def sExc : Option (Exc O) → String | none => "" | some e => " raise " ++ excText e
def unit (r : Res O Out Unit) : String × R := match r with | (.ok _, s) => ("0", s) | (.error e, s) => (sErr e, s)
def step (tab : List Val) (W : World O Out) (ms : List O) (o : Json) (s : R) : J (String × R) := do
  let s : R := { s with out := { s.out with log := [], strict := ← (← o.getObjVal? "strict").getBool? } }
  let m ← (← o.getObjVal? "m").getNat?
  let n ← int? (← o.getObjVal? "n")
  let line (r : (List O × List T) × R) : String × R := (s!"{r.1.1.map fun k => String.ofList (W.text k)} {r.1.2.map String.ofList}", r.2)
  let (r, s) ← match ← (← o.getObjVal? "op").getStr? with
    | "extension" => pure (if isExtension_ W m s then "1" else "0", s)
    | "size" => let (a, e) := getStateSize_ W m s; pure (s!"{a}{sExc e}", s)
    | "tokengc" => let (t, a, e) := getTokenGC_ W m s; pure (s!"{sOpt t} {a}{sExc e}", s)
    | "token" => let (t, a, e) := getToken_ W m s; pure (s!"{sOpt t} {a}{sExc e}", s)
    | "def" => let (t, e) := getDef_ W m s; pure (s!"{sOpt t}{sExc e}", s)
    | "stategc" => pure (sSt (getStateGC_ W m s), s)
    | "state" => let (t, e) := getState_ W m s; pure (s!"{sSt t}{sExc e}", s)
    | "exec" => pure (unit (exec_ W m s))
    | "execdef" => pure (unit (execDef_ W m (700 + n.toNat) s))
    | "functions" =>
      let l ← (← (← o.getObjVal? "defs").getArr?).toList.mapM fun d => do match ← d.getArr? with | #[a, b] => return ({ name := cs (← a.getStr?), flags := ← b.getNat?, entry := 0 } : Meth O) | _ => throw "def"
      pure (unit (addFunctions_ W m l s))
    | "filename" => pure (match filename_ W m n s with | (.ok (a, b), s) => (s!"{a} {b}", s) | (.error e, s) => (sErr e, s))
    | "clear" => pure (line (clear_ W n m s))
    | "tpclear" => let (a, s) := tpClear_ W m s; pure (toString a, s)
    | "api" => pure (unit (checkApi_ W (W.text m) n s))
    | op => throw op
  let sm (o : O) : String := match (s.mods o).dict with | none => "NULL" | some d => toString (d.map fun p => (if isStr (tab.getD p.1 .none) then String.ofList (W.text p.1) else sO p.1) ++ ": " ++ sO p.2)
  return (s!"{r} | {s.out.log} | {ms.map fun o => sm o ++ " " ++ sSt (s.mods o).state}", s)
def go (j : Json) : J Json := do
  let arr (j : Json) (k : String) : J (List Json) := do return (← (← j.getObjVal? k).getArr?).toList
  let tab ← (← arr j "vals").mapM val
  let fs ← (← arr j "funcs").mapM fun f => do match ← f.getArr? with | #[a, b] => return (← int? a, ← ornat b) | _ => throw "func"
  let defs ← (← arr j "defs").mapM fun d => do return ({ methods := ← (← d.getObjVal? "methods").getBool?, slots := ← orNull (fun l => do (← l.getArr?).toList.mapM slot) (← d.getObjVal? "slots") } : Def)
  let mods ← (← arr j "mods").mapM fun m => do
    let N (k : String) : J (Option Nat) := do ornat (← m.getObjVal? k)
    let isDef ← (← m.getObjVal? "isdef").getBool?
    let r : Mod O := { dict := some (← pairs (← m.getObjVal? "dict")), state := ← orNull nats (← m.getObjVal? "state"), size := ← int? (← m.getObjVal? "size"), clear := (← N "clear").map (600 + ·), exec := (← N "exec").map (600 + ·), tokenIsDef := isDef,
                       token := (← N "token").map fun t => if isDef then 700 + t else t, name := (← orNull Json.getStr? (← m.getObjVal? "name")).map cs }
    return ((← (← m.getObjVal? "at").getNat?), r)
  let W := world tab fs defs
  let blank : Mod O := ⟨none, none, 0, none, none, false, none, none⟩
  let mut s : R := { mods := fun o => (mods.lookup o).getD blank, out := {} }
  let mut out := #[]
  for o in ← arr j "ops" do
    let (r, s') ← step tab W (mods.map (·.1)) o s
    out := out.push (.str r); s := s'
  return Json.mkObj [("ok", .arr out)]
def handler : Handler := fun fn j => if fn = "run" then some (go j) else none
end PyLean.CoreLibs.Mdf.Diff
