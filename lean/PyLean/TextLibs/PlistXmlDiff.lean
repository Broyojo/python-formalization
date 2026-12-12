import PyLean.TextLibs.PlistLeafDiff
import PyLean.TextLibs.PlistXmlWrite

/-! Difftest cases for the XML writer (`plx_dw_case`, `plx_xw_case` in
`difftest/textlibs_diff.py`): `plist.dw` drives a `_DumbXMLWriter` through a list of calls,
`plist.xw` runs `_PlistWriter(...).write(value)`. The file is `PlxFile`: a Python `write` that
records each call and raises `ValueError('boom')` at call number `fail`. -/

namespace PyLean.TextLibs.Plist

open Lean PyLean PyLean.Diff

/-- `PlxFile.write`, a Python method: its state is the calls recorded so far. -/
def plxWrite (fail : Int) (out : List Chunk) (r : Nat) (x : Chunk) : Py (List Chunk) :=
  match r with
  | 0 => .error recErr
  | _ + 1 => if (out.length : Int) = fail then .error (.valueError "boom") else .ok (out ++ [x])

def chunkJ : Chunk → Json
  | .bytes b => Json.mkObj [("b", toJson b)]
  | .str s => Json.mkObj [("s", toJson s)]

def wresJ {α : Type} (fail : Int) (t : List Ev × Py α) : Json :=
  let (out, e) := replay (plxWrite fail) [] t.1 t.2
  let ej := match e with
    | .ok _ => Json.null
    | .error ex => Json.mkObj [("exc", toJson ex.className), ("msg", toJson ex.message)]
  Json.mkObj [("ok", Json.arr #[Json.arr (out.map chunkJ).toArray, ej])]

def dwOp (r : Nat) (j : Json) : Except String (TW Unit) := do
  let a ← j.getArr?
  let e ← natsJ (a.getD 1 Json.null)
  match ← (a.getD 0 Json.null).getStr? with
  | "b" => return beginElementT r e
  | "e" => return endElementT true r e
  | "s" => return simpleElementT r e (← match a.getD 2 Json.null with
      | .null => pure none
      | v => some <$> natsJ v)
  | _ =>
    let isStr ← (a.getD 2 Json.null).getBool?
    -- line.encode("utf-8", "surrogatepass")
    return writelnT r (if isStr then .str e else .bytes (e.flatMap UnicodeObj.utf8EncodeChar))

def seqT : List (TW Unit) → TW Unit
  | [] => pure ()
  | m :: ms => do m; seqT ms

def runXml (fn : String) (j : Json) : Except String Json := do
  let fail ← getInt j "fail"
  match fn with
  | "plist.dw" =>
    let r ← getNat j "r"
    let lvl ← getInt j "lvl"
    let ind ← natsJ (← field j "ind")
    let indent : Chunk := if ← getBool j "indb" then .bytes ind else .str ind
    let ops ← (← (← field j "ops").getArr?).toList.mapM (dwOp (r - 1))
    -- the writer is made outside pl_with_frames (1000: no recursion limit), then
    -- pl_with_frames(r, lambda: go()): go is called with r frames left, the methods from it
    let prog : TW Unit := do
      dumbInitT 1000 lvl indent
      callT r fun _ => seqT ops
    return wresJ fail (prog ⟨0, [], .str []⟩)
  | "plist.xw" =>
    let r ← getNat j "r"
    let cfg ← cfgJ j
    let hdr ← getBool j "hdr"
    let lvl ← getInt j "lvl"
    let H ← heapJ j
    let root ← getNat j "root"
    -- the writer is made outside pl_with_frames, then pl_with_frames(r, lambda: w.write(root))
    let prog : TW Unit := do
      plistWriterInitT 1000 hdr lvl (.bytes [9])
      plistWriteT cfg H true r root
    return wresJ fail (prog ⟨0, [], .str []⟩)
  | _ => throw s!"unknown plist case {fn}"

end PyLean.TextLibs.Plist
