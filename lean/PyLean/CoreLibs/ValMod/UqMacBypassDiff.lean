import PyLean.CoreLibs.Cli.Replay
import PyLean.CoreLibs.ValMod.UqMacBypass

/-! Difftest of `UqMacBypass.lean`: difftest/mend3_macbypass_diff.py. The answers of `fnmatch` are a table of the case. -/

namespace PyLean.CoreLibs.ValMod.Uq.Mac

open Lean PyLean PyLean.CoreLibs.Cli.Replay

def excOf (j : Json) : PyExc := match j.getArr?.toOption.getD #[] with
  | #[.str c, .str m] => if c == "ValueError" then .valueError m else if c == "TypeError" then .typeError m else .named c m
  | _ => .modelFuel

def ansOf : Json → Py Bool
  | .bool b => .ok b
  | j => .error (excOf j)

def settingsOf (j : Json) : Py (Option Settings) :=
  match j.getObjVal? "raise", j.getObjVal? "settings" with
  | .ok e, _ => .error (excOf e)
  | _, .ok (.arr #[.bool b, l]) => .ok (some ⟨b, match l with
    | .arr a => some (a.toList.map fun v => match v with | .null => none | v => some (natsOf v))
    | _ => none⟩)
  | _, _ => .ok none

def runMac (j : Json) : Json :=
  let get k := (j.getObjVal? k).toOption.getD .null
  let tab := ((get "fnmatch").getArr?.toOption.getD #[]).toList.map fun p => (natsOf (p.getArrVal? 0 |>.toOption.getD .null), ansOf (p.getArrVal? 1 |>.toOption.getD .null))
  let host := natsOf (get "host")
  match sysconf uniDig (settingsOf j) (fun h v => if h = host then (tab.lookup v).getD (.error .modelFuel) else .error .modelFuel) host with
  | .ok b => Json.mkObj [("ok", toJson b)]
  | .error e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]

end PyLean.CoreLibs.ValMod.Uq.Mac
