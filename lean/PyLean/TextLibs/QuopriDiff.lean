import PyLean.DiffCore
import PyLean.TextLibs.BinasciiDiff
import PyLean.TextLibs.QuopriModel
import PyLean.TextLibs.QuopriTape
import PyLean.TextLibs.QuopriStrings

/-! `quopri.*` difftest cases; see `difftest/textlibs_diff.py`. -/

namespace PyLean.TextLibs.Quopri

open Lean PyLean PyLean.Diff PyLean.TextLibs.Binascii

def nats (j : Json) : Except String (List Nat) := do
  (← j.getArr?).toList.mapM Json.getNat?

def decLines (j : Json) : Except String (List (Py (List Nat))) := do
  (← (← field j "lines").getArr?).toList.mapM fun l => do
    if let .ok x := l.getObjVal? "raise" then return (.error (← decExcJ x) : Py (List Nat))
    return .ok (← nats l)

def decRd (j : Json) : Except String (Py (List Nat)) := do
  let l ← field j "rd"
  if let .ok x := l.getObjVal? "raise" then return (.error (← decExcJ x) : Py (List Nat))
  return .ok (← nats l)

/-- `quopri.any`: a function of `Lib/quopri.py` on scripted objects. -/
def runAny (j : Json) : Except String Json := do
  let objs ← (← (← field j "objs").getArr?).toList.mapM Base64.Tape.objJ
  let args ← (← (← field j "args").getArr?).toList.mapM Base64.Tape.argJ
  let accel ← getBool j "accel"
  let o (i : Nat) : Option Base64.Val := args.getD i none
  let v (i : Nat) : Base64.Val := (o i).getD .none
  let s : Base64.Tape.TS := { objs }
  let W := Any.Tape.worldOf s
  let F := Any.Tape.files 1 2
  let out {α : Type} (enc : α → Base64.Tape.TS → Json) (r : Py α × Base64.Tape.TS) : Json := Json.mkObj [("ok", Json.mkObj [
    ("r", encPy (enc · r.2) r.1), ("log", toJson r.2.log), ("mem", toJson ((r.2.objs.take objs.length).map (·.mem)))])]
  let val (x : Base64.Val) (s : Base64.Tape.TS) : Json := match (Any.Tape.showE x s).1 with
    | .ok t => toJson t
    | .error _ => Json.null
  let ls (x : List Nat) (_ : Base64.Tape.TS) : Json := toJson x
  let un (_ : Unit) (_ : Base64.Tape.TS) : Json := Json.null
  match ← getStr j "name" with
  | "needsquoting" => return out val (Any.needsquotingE W (v 0) (v 1) (v 2) s)
  | "quote" => return out ls (Any.quoteE W (v 0) s)
  | "ishex" => return out val (Any.ishexE W (v 0) s)
  | "unhex" => return out (fun n _ => toJson n) (Any.unhexE W 400 (v 0) s)
  | "encodestring" => return out ls (Any.encodestringE W accel (v 0) (o 1) (o 2) s)
  | "decodestring" => return out ls (Any.decodestringE W accel (v 0) (o 1) s)
  | "encode" => return out un (Any.encodeE W F accel 400 (v 0) (o 1) s)
  | "decode" => return out un (Any.decodeE W F accel 400 (o 0) s)
  | n => throw s!"unknown quopri.any name {n}"

/-- The right-hand sides of `EncodeFileLaw` and `DecodeFileLaw`, for lines and failures as in `encode_py`. -/
def runLaw (enc : Bool) (j : Json) (writes : List (Py Unit)) (q h : Bool) : Except String Json := do
  let lines ← decLines j
  let src := (lines.takeWhile fun l => l matches .ok _).filterMap fun
    | .ok l => some l
    | .error _ => none
  let stop : Option PyExc := (lines.drop src.length).head?.bind fun
    | .ok _ => none
    | .error e => some e
  let wr (k : Nat) : Option PyExc := match writes[k]? with
    | some (.error e) => some e
    | _ => none
  let f := Any.failOf stop src
  let items := if enc then Any.encItems q h f.isSome (Any.linesOf src) else Any.decItems h f.isSome [] (Any.linesOf src)
  let r := Base64.runItems wr f 0 (items.map .ok)
  return encFile { data := [], written := r.2 } r.1

def run (fn : String) (j : Json) : Except String Json := do
  if fn = "quopri.any" then return (← runAny j)
  let q := (j.getObjValAs? Bool "q").toOption.getD false
  let h := (j.getObjValAs? Bool "h").toOption.getD false
  let writes ← match j.getObjVal? "writes" with
    | .ok w => (← w.getArr?).toList.mapM decWrite
    | .error _ => pure []
  let f : FileSim := { data := [], writes }
  let ok (x : List Nat) : Json := encPy toJson (.ok x : Py (List Nat))
  match fn with
  | "quopri.encodestring" => return ok (encodestringC (← nats (← field j "d")) q h)
  | "quopri.decodestring" =>
    return encPy toJson (a2bQp (.bytes (← nats (← field j "d"))) h)
  | "quopri.py_encodestring" => return ok (encodestringPy (← nats (← field j "d")) q h)
  | "quopri.py_decodestring" => return ok (decodestringPy (← nats (← field j "d")) h)
  | "quopri.encode_c" =>
    let (f, x) := encodeC (← decRd j) f q h
    return encFile f x
  | "quopri.decode_c" =>
    let (f, x) := decodeC (← decRd j) f h
    return encFile f x
  | "quopri.encode_py" =>
    let (f, x) := encodePy (← decLines j) f q h
    return encFile f x
  | "quopri.decode_py" =>
    let (f, x) := decodePy (← decLines j) f h
    return encFile f x
  | "quopri.law_encode_py" => runLaw true j writes q h
  | "quopri.law_decode_py" => runLaw false j writes q h
  | "quopri.law_encodestring" =>
    return ok (Any.encItems q h false (Any.byteLines (← nats (← field j "d")))).flatten
  | "quopri.law_decodestring" =>
    return ok (Any.decItems h false [] (Any.byteLines (← nats (← field j "d")))).flatten
  | "quopri.helpers" =>
    let c ← getNat j "c"
    return ok ([if needsQuoting c q h then 1 else 0, if ishex c then 1 else 0] ++ quote c ++
      (if ishex c then [unhex [c, c]] else []))
  | _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Quopri
