import PyLean.DiffCore
import PyLean.PyIO.Open

/-! Difftest handler for `_pyio.open` (`fn` `open_py`, difftest/pyio_open_diff.py). -/

namespace PyLean.PyIO

open Lean PyLean PyLean.Diff

/-- `null` is success; `[cls, msg]` raises `cls(msg)`. -/
def getStep (j : Json) (key : String) : Except String (Py Unit) := do
  match ← field j key with
  | .null => return .ok ()
  | v =>
    let a ← v.getArr?
    return .error (.named (← (a.getD 0 .null).getStr?) (← (a.getD 1 .null).getStr?))

def getBytesArr (v : Json) : Except String (List Nat) := do
  (← v.getArr?).toList.mapM Json.getNat?

def getFsRet (v : Json) : Except String FsRet := do
  if let .ok s := v.getObjVal? "str" then return .str (← s.getStr?)
  if let .ok b := v.getObjVal? "bytes" then return .bytes (← getBytesArr b)
  if let .ok c := v.getObjVal? "bad" then return .bad (← c.getStr?)
  return .raise (← (← v.getObjVal? "raise").getStr?) (← (← v.getObjVal? "msg").getStr?)

def getFileArg (v : Json) : Except String FileArg := do
  if let .ok i := v.getObjVal? "int" then return .int (← i.getInt?)
  if let .ok s := v.getObjVal? "str" then return .str (← s.getStr?)
  if let .ok b := v.getObjVal? "bytes" then return .bytes (← getBytesArr b)
  if let .ok p := v.getObjVal? "path" then return .path (← getFsRet p)
  return .other (← (← v.getObjVal? "other").getStr?)

def getOStr (v : Json) : Except String OStr :=
  match v with
  | .null => .ok .none
  | .str s => .ok (.str s)
  | _ => .ok .other

def encOEv : OEv → Json
  | .fspath => Json.arr #[toJson "fspath"]
  | .warn c => Json.arr #[toJson "warn", toJson c]
  | .fileio m => Json.arr #[toJson "fileio", toJson m]
  | .isatty => Json.arr #[toJson "isatty"]
  | .buffer c n => Json.arr #[toJson "buffer", toJson c, toJson n]
  | .text e l => Json.arr #[toJson "text", toJson e, toJson l]
  | .setMode => Json.arr #[toJson "setMode"]
  | .close w => Json.arr #[toJson "close", toJson w]

def encOResult : OResult → Json
  | .raw => Json.arr #[toJson "raw"]
  | .buffered c n => Json.arr #[toJson "buffered", toJson c, toJson n]
  | .text c n l e => Json.arr #[toJson "text", toJson c, toJson n, toJson l, toJson e]

def runOpen (fn : String) (j : Json) : Option (Except String Json) :=
  match fn with
  | "open_py" => some do
    let aj ← field j "args"
    let ej ← field j "env"
    let mode ← match ← field aj "mode" with
      | .str s => pure (some s)
      | _ => pure none
    let buffering ← match ← field aj "buffering" with
      | .null => pure none
      | v => some <$> v.getInt?
    let a : OpenArgs := {
      file := ← getFileArg (← field aj "file"), mode, buffering,
      encoding := ← getOStr (← field aj "encoding"), errors := ← getOStr (← field aj "errors"),
      newline := ← (← field aj "newline").getBool? }
    let isatty : Py Bool ← match ← field ej "isatty" with
      | .bool b => pure (.ok b)
      | _ => do
        let r ← getStep ej "isatty"
        pure (r.map (fun _ => false))
    let env : OpenEnv := {
      utf8 := ← (← field ej "utf8").getBool?, warnFlag := ← (← field ej "warnFlag").getBool?,
      warn := ← getStep ej "warn", rawInit := ← getStep ej "rawInit", isatty,
      blksize := ← getInt ej "blksize", bufInit := ← getStep ej "bufInit",
      textInit := ← getStep ej "textInit", setMode := ← getStep ej "setMode",
      close := ← getStep ej "close" }
    let (log, r) := pyOpen env a
    return Json.mkObj [("ok", Json.mkObj [("r", encPy encOResult r),
      ("log", Json.arr (log.map encOEv).toArray)])]
  | _ => none

end PyLean.PyIO
