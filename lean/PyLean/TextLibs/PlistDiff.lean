import PyLean.TextLibs.PlistDiffBase
import PyLean.TextLibs.PlistLeafDiff
import PyLean.TextLibs.PlistXmlDiff
import PyLean.TextLibs.PlistXmlReadDiff
import PyLean.TextLibs.PlistFileDiff

/-! The `plist.*` difftest dispatch; the cases are described in `PlistDiffBase.lean` and
`PlistLeafDiff.lean`. -/

namespace PyLean.TextLibs.Plist

open Lean PyLean PyLean.Diff

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "plist.loads" =>
    let r := loadsR noXml (← getNat j "r") (← argJ j) (fmtJ (← getStr j "fmt")) (← getBool j "aware")
    return encPy encRes r
  | "plist.detect" =>
    let b ← natsJ (← field j "b")
    return Json.mkObj [("ok", Json.arr #[toJson (isFmtXml b), toJson (isFmtBinary b)])]
  | "plist.dumps" =>
    let r := dumpsR noXmlW (← getNat j "r") (← heapJ j) (← getNat j "root")
      (fmtJ (← getStr j "fmt")) (← cfgJ j)
    return encPy toJson r
  | "plist.rt" =>
    let cfg ← cfgJ j
    let r1 ← getNat j "r"
    let r2 ← getNat j "r2"
    let H ← heapJ j
    let root ← getNat j "root"
    match dumpsR noXmlW r1 H root .binary cfg with
    | .error e => return Json.mkObj [("ok", Json.mkObj [("wexc", toJson e.className)])]
    | .ok b => return Json.mkObj [("ok", encPy encRes (loadsR noXml r2 (.bytes b) .none cfg.awareDatetime))]
  | "plist.dw" | "plist.xw" => runXml fn j
  | "plist.xr" => runXmlRead j
  | "plist.dump" | "plist.bw" | "plist.bp" | "plist.load" => runFile fn j
  | _ => runLeaf fn j

end PyLean.TextLibs.Plist
