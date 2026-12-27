import PyLean.DiffCore
import PyLean.CoreLibs.GetoptObj.Rows

/-! Difftest of Lib/getopt.py, difftest/corelibs_getopt_diff.py. Strings are lists of code points, other objects `{"o": n}`, `n` as in `table`. -/

namespace PyLean.CoreLibs.GetoptObj

open Lean PyLean PyLean.Diff PyLean.CoreLibs.Cli
open PyLean.CoreLibs.Cli.Getopt (HasArg)

def decStr (j : Json) : Except String PStr := do (← j.getStr?).toList.mapM fun c => pure c.toNat
def encStr (s : PStr) : Json := String.ofList (s.map Char.ofNat)
def decItem (j : Json) : Except String (Item Nat) :=
  match j with
  | .str _ => return .str (← decStr j)
  | _ => return .obj (← fromJson? (← j.getObjVal? "o"))
def encItem : Item Nat → Json
  | .str s => encStr s
  | .obj o => Json.mkObj [("o", o)]
def decItems (j : Json) : Except String (List (Item Nat)) := do (← j.getArr?).toList.mapM decItem
def encItems (l : List (Item Nat)) : Json := .arr (l.map encItem).toArray
def decLongs (j : Json) : Except String (Longs Nat) :=
  match j with
  | .str _ => return .one (← decStr j)
  | .null => return .many (.error (.valueError "it"))
  | _ => return .many (.ok (← decItems j))
def encGot : Got Nat → Json
  | .opt n v => .arr #[encStr n, encItem v]
  | .args l => .arr #[.null, encItems l]
def encErr : Err → Json
  | .getopt m o => Json.mkObj [("getopt", .arr #[encStr m, encStr o])]
  | .py e => Json.mkObj [("exc", e.className), ("msg", e.message)]
def encRes : Res Nat → Json
  | .ok (o, a) => .arr #[.arr (o.map encGot).toArray, encItems a]
  | .error e => encErr e
def encKind : HasArg → Json | .no => .bool false | .yes => .bool true | .maybe => "?"

def handler (fn : String) (j : Json) : Option (Except String Json) :=
  let ok (m : Except String Json) : Option (Except String Json) := some do return Json.mkObj [("ok", ← m)]
  match fn with
  | "getopt" => ok do return encRes (getopt table (← decItems (← field j "args")) (← decStr (← field j "shorts")) (← decLongs (← field j "longs")))
  | "gnu" => ok do return encRes (gnuGetopt table (← fromJson? (← field j "posix")) (← decItems (← field j "args")) (← decStr (← field j "shorts"))
      (← decLongs (← field j "longs")))
  | "longs" => ok do return encRes (doLongs table [] (← decStr (← field j "text")) (← decItems (← field j "longs")) (← decItems (← field j "args")))
  | "shorts" => ok do return encRes (doShorts (← decStr (← field j "shorts")) [] (← decStr (← field j "text")) (← decItems (← field j "args")))
  | "longhas" => ok do
    match longHas table (← decStr (← field j "text")) (← decItems (← field j "longs")) with
    | .ok (k, n) => return .arr #[encKind k, encStr n]
    | .error e => return encErr e
  | "shorthas" => ok do
    match shortHas (← fromJson? (← field j "c")) (← decStr (← field j "shorts")) with
    | .ok k => return encKind k
    | .error e => return encErr e
  | "init" => ok do
    -- The attributes set so far, last first; the `fail`-th step raises.
    let fail : Nat ← fromJson? (← field j "fail")
    let step (n : String) (v : Json) : Functools.Eff.EM (List Json) Unit := fun s =>
      if s.length = fail then (.error (.valueError "set"), s) else (.ok (), .arr #[n, v] :: s)
    let W : IWorld (List Json) Json := ⟨"", step, fun l s => (.ok (), .arr #["args", .arr l.toArray] :: s)⟩
    let msg ← field j "msg"
    let opt := (j.getObjVal? "opt").toOption
    let r := init W msg opt []
    return .arr #[(match r.1 with | .ok _ => .null | .error e => e.message), .arr r.2.toArray]
  | _ => none

end PyLean.CoreLibs.GetoptObj
