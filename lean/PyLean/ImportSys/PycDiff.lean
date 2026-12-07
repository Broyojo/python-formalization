import PyLean.DiffCore
import PyLean.ImportSys.Pyc

/-!
Differential-testing handlers for `ImportSys/Pyc.lean`: `pack`, `unpack`, `classify`, `vts`,
`vhash`, `tspyc`, `hashpyc`, `compile`. Bytes travel as JSON lists of ints. An operand is a JSON
int or bool (a Python `int`/`bool`), `null` (`None`), or `{"tp": T}` (an object of type `T`,
`float` or `str`, without `__and__`/`__lshift__` for `int`).
-/

namespace PyLean.ImportSys.Pyc

open Lean PyLean.Diff PyLean.ImportSys

def getBytes (j : Json) : Except String Bytes := do
  (← j.getArr?).toList.mapM (·.getNat?)

def getArg (j : Json) : Except String Arg :=
  match j with
  | .bool b => pure (.int (if b then 1 else 0))
  | .num _ => .int <$> j.getInt?
  | .null => pure (.other "NoneType")
  | _ => do pure (.other (← (← j.getObjVal? "tp").getStr?))

/-- `int(x)` for the operands above (`int(None)` is a `TypeError`; floats and strs are not
generated for `int()`). -/
def intOf (j : Json) : Except String (PyE Int) :=
  match j with
  | .bool b => pure (.ok (if b then 1 else 0))
  | .num _ => .ok <$> j.getInt?
  | .null => pure (.error (.typeError
      "int() argument must be a string, a bytes-like object or a real number, not 'NoneType'"))
  | _ => throw "intOf"

def encE {β : Type} (enc : β → Json) : PyE β → Json
  | .ok v => Json.mkObj [("ok", enc v)]
  | .error e => Json.mkObj [("exc", toJson e.cls), ("msg", toJson e.msg)]

def optStr (j : Json) : Except String (Option String) :=
  if j.isNull then pure none else some <$> j.getStr?

def runPyc (fn : String) (j : Json) : Except String Json := do
  let f k := j.getObjVal? k
  match fn with
  | "pack" => return encE toJson (packUint32 (← intOf (← f "x")))
  | "unpack" =>
    return encE toJson (unpackUint (← (← f "k").getNat?) (← getBytes (← f "data")))
  | "classify" =>
    return encE toJson (classifyPyc (← getBytes (← f "data")) (← (← f "name").getStr?)
      (← optStr (← f "det")))
  | "vts" =>
    let sz ← f "size"
    let size ← if sz.isNull then pure none else some <$> getArg sz
    return encE (fun _ => Json.null) (validateTimestampPyc (← getBytes (← f "data"))
      (← getArg (← f "mtime")) size (← (← f "name").getStr?) (← optStr (← f "det")))
  | "vhash" =>
    return encE (fun _ => Json.null) (validateHashPyc (← getBytes (← f "data"))
      (← getBytes (← f "hash")) (← (← f "name").getStr?) (← optStr (← f "det")))
  | "tspyc" =>
    return encE toJson (codeToTimestampPyc (← intOf (← f "mtime")) (← intOf (← f "size"))
      (.ok (← getBytes (← f "body"))))
  | "hashpyc" =>
    return encE toJson (codeToHashPyc (← getArg (← f "checked")) (← getBytes (← f "hash"))
      (.ok (← getBytes (← f "body"))))
  | "compile" =>
    let l ← f "loads"
    let loads : PyE Loaded ←
      if let .ok fnm := l.getObjVal? "code" then pure (.ok (.code (← fnm.getStr?)))
      else if let .ok tp := l.getObjVal? "other" then pure (.ok (.other (← tp.getStr?)))
      else do
        let a ← (← l.getObjVal? "exc").getArr?
        pure (.error { cls := ← (a.getD 0 .null).getStr?, msg := ← (a.getD 1 .null).getStr? })
    let r := compileBytecode loads (← optStr (← f "name")) (← optStr (← f "bp"))
      (← optStr (← f "sp"))
    return encE (fun | .code fnm => toJson fnm | .other tp => toJson tp) r
  | o => throw s!"unknown fn {o}"

end PyLean.ImportSys.Pyc
