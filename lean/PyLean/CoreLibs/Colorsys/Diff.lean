import PyLean.DiffCore
import PyLean.CoreLibs.Colorsys.Model

/-! Difftest of Lib/colorsys.py, difftest/corelibs_colorsys_diff.py. A float is `{"f": bits}`, an int a number, a scripted object `{"s": n}`. -/

namespace PyLean.CoreLibs.Colorsys

open Lean PyLean PyLean.Diff PyLean.Binary64

def decNum (j : Json) : Except String Num :=
  match j with
  | .obj _ => match j.getObjVal? "f" with
    | .ok x => return .f (F64.ofBits (← fromJson? x))
    | .error _ => return .s (← fromJson? (← j.getObjVal? "s"))
  | _ => return .i (← fromJson? j)

def handler (fn : String) (j : Json) : Option (Except String Json) :=
  let run (m : List Num → Functools.Eff.EM Tape (Num × Num × Num)) : Option (Except String Json) := some do
    let args ← (← (← field j "args").getArr?).toList.mapM decNum
    let tape ← (← (← field j "tape").getArr?).toList.mapM fun j => match j with | .null => .ok none | j => (decNum j).map some
    let (r, s) := m args ⟨tape, []⟩
    let out := match r with
      | .ok (a, b, c) => toJson [nameOf a, nameOf b, nameOf c]
      | .error e => Json.mkObj [("exc", e.className), ("msg", e.message)]
    return Json.mkObj [("ok", .arr #[out, toJson s.log.reverse])]
  let f3 (m : NWorld Tape Num → Num → Num → Num → Functools.Eff.EM Tape (Num × Num × Num)) := run fun
    | [a, b, c] => m numW a b c
    | _ => fun s => (.error .modelFuel, s)
  match fn with
  | "rgb_to_yiq" => f3 rgbToYiq
  | "yiq_to_rgb" => f3 yiqToRgb
  | "rgb_to_hls" => f3 rgbToHls
  | "hls_to_rgb" => f3 hlsToRgb
  | "rgb_to_hsv" => f3 rgbToHsv
  | "hsv_to_rgb" => f3 hsvToRgb
  | "_v" => f3 fun W a b c => do let x ← v W a b c; pure (x, x, x)
  | _ => none

end PyLean.CoreLibs.Colorsys
