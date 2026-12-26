import PyLean.DiffCore
import PyLean.TextLibs.Base64Tape

/-! `base64.eff` difftest cases: a function of `Lib/base64.py` on scripted objects; see `B64Eff` in `difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Base64.Tape

open Lean PyLean PyLean.Diff

def natsJ (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM Json.getNat?

/-- `null`, a `bool`, an `int`, `{"s": [...]}`, `{"b": [...]}` or `{"o": r}`. -/
def valJ (j : Json) : Except String Val := do
  match j with
  | .null => return .none
  | .bool b => return .bool b
  | _ =>
    if let .ok n := j.getInt? then return .int n
    if let .ok l := j.getObjVal? "s" then return .str (← natsJ l)
    if let .ok l := j.getObjVal? "b" then return .bytes (← natsJ l)
    return .obj (← (← field j "o").getNat?)

/-- An argument that may be left out: `"-"`. -/
def argJ (j : Json) : Except String (Option Val) := do
  if let .str "-" := j then return none
  return some (← valJ j)

def excJ (c m : String) : PyExc :=
  match c with
  | "TypeError" => .typeError m
  | "ValueError" => .valueError m
  | _ => .named c m

def ansJ (j : Json) : Except String Ans := do
  let poke ← match j.getObjVal? "poke" with
    | .ok p => do
      let l ← natsJ p
      pure (some (l.getD 0 0, l.getD 1 0, l.getD 2 0))
    | .error _ => pure none
  if let .ok x := j.getObjVal? "x" then
    let a ← x.getArr?
    return ⟨.error (excJ (← a[0]!.getStr?) (← a[1]!.getStr?)), poke⟩
  return ⟨.ok (← valJ (← field j "v")), poke⟩

def objJ (j : Json) : Except String TObj := do
  let mem ← natsJ (← field j "mem")
  if (← getBool j "array") then return { array := true, name := cps "bytearray", mem }
  let script ← (← (← field j "script").getArr?).toList.mapM fun p => do
    let a ← p.getArr?
    return ((← a[0]!.getStr?), (← (← a[1]!.getArr?).toList.mapM ansJ))
  return {
    name := ← natsJ (← field j "name")
    claim := match ← getStr j "claim" with
      | "str" => .str
      | "bytearray" => .bytearray
      | "bytes" => .bytes
      | _ => .real
    hasBuf := ← getBool j "hasBuf", fmt := ← natsJ (← field j "fmt"), ndim := ← getNat j "ndim", mem, script }

def runEff (j : Json) : Except String Json := do
  let objs ← (← (← field j "objs").getArr?).toList.mapM objJ
  let args ← (← (← field j "args").getArr?).toList.mapM argJ
  let o (i : Nat) : Option Val := args.getD i none
  let v (i : Nat) : Val := (o i).getD .none
  let s : TS := { objs }
  let W := worldOf s
  let out {α : Type} (enc : α → Json) (r : Py α × TS) : Json := Json.mkObj [("ok", Json.mkObj [
    ("r", encPy enc r.1), ("log", toJson r.2.log), ("mem", toJson ((r.2.objs.take objs.length).map (·.mem)))])]
  let bs (m : PyLean.CoreLibs.Functools.Eff.EM TS (List Nat)) : Json := out toJson (m s)
  let un (m : PyLean.CoreLibs.Functools.Eff.EM TS Unit) : Json := out (fun _ => Json.null) (m s)
  match ← getStr j "name" with
  | "_bytes_from_decode_data" => return out (fun
      | .bytes b => Json.mkObj [("b", toJson b)]
      | v => Json.str (showVal v)) (bytesFromDecode W (v 0) s)
  | "_input_type_check" => return un (inputTypeCheckE W (v 0))
  | "b64encode" => return bs (b64encodeE W (v 0) (o 1) (o 2) (o 3))
  | "b64decode" => return bs (b64decodeE W (v 0) (o 1) (o 2) (o 3) (o 4) (o 5))
  | "standard_b64encode" => return bs (standardB64encodeE W (v 0))
  | "standard_b64decode" => return bs (standardB64decodeE W (v 0))
  | "urlsafe_b64encode" => return bs (urlsafeB64encodeE W (v 0) (o 1))
  | "urlsafe_b64decode" => return bs (urlsafeB64decodeE W (v 0) (o 1))
  | "b32encode" => return bs (b32encodeE W (v 0) (o 1) (o 2))
  | "b32hexencode" => return bs (b32hexencodeE W (v 0) (o 1) (o 2))
  | "b32decode" => return bs (b32decodeE W (v 0) (o 1) (o 2) (o 3) (o 4) (o 5))
  | "b32hexdecode" => return bs (b32hexdecodeE W (v 0) (o 1) (o 2) (o 3) (o 4))
  | "b16encode" => return bs (b16encodeE W (v 0) (o 1))
  | "b16decode" => return bs (b16decodeE W (v 0) (o 1) (o 2))
  | "a85encode" => return bs (a85encodeE W (v 0) (o 1) (o 2) (o 3) (o 4))
  | "a85decode" => return bs (a85decodeE W (v 0) (o 1) (o 2) (o 3) (o 4))
  | "b85encode" => return bs (b85encodeE W (v 0) (o 1) (o 2))
  | "b85decode" => return bs (b85decodeE W (v 0) (o 1) (o 2))
  | "z85encode" => return bs (z85encodeE W (v 0) (o 1) (o 2))
  | "z85decode" => return bs (z85decodeE W (v 0) (o 1) (o 2))
  | "encodebytes" => return bs (encodebytesE W (v 0))
  | "decodebytes" => return bs (decodebytesE W (v 0))
  | "encode" => return un (encodeE W 200 (v 0) (v 1))
  | "decode" => return un (decodeE W 200 (v 0) (v 1))
  | n => throw s!"unknown base64.eff name {n}"

end PyLean.TextLibs.Base64.Tape
