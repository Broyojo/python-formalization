import PyLean.DiffCore
import PyLean.Pickle.Enc
import PyLean.Pickle.EncRec
import PyLean.Pickle.DecC
import PyLean.Pickle.Tools
import PyLean.Pickle.ToolsDisIO
import PyLean.Pickle.UDiff
import PyLean.Pickle.PDiff
import PyLean.Pickle.UBuildDiff
import PyLean.Pickle.PGlobDiff
import PyLean.Pickle.CW.Diff
import PyLean.Pickle.CW.UMemoDiff
import PyLean.Pickle.CU.LoadDiff

/-!
Differential-testing handler for `pickle` cases (`"mod": "pickle"`).

* `dumps`: `{"impl": "c"|"py", "proto": p, "val": V}` returns the pickle as a
  list of byte values.
* `dumpsr`: `{"impl", "proto": P, "bufcb": bool, "frames": n, "val": V}`, the bounded twins of
  `EncRec.lean`: `P` is a protocol object, `frames` the frames left where `pickle._dumps` is
  called (Python only; C runs with 100000 levels of stack room).
* `loads`: `{"impl": "c"|"py", "data": [bytes]}` returns the decoded object.
* `roundtrip`: `{"enc": .., "dec": .., "proto": p, "val": V}` returns
  `loads(dumps(val, p))`.

`V` encodes a `PV`: `{"t": kind, "o": oid, "v": payload}` with `oid` one of
`{"u": n}`, `{"s1": c}`, `{"b1": b}`. Decoded objects come back as
`{"t": kind, "v": payload}`; set and frozenset elements are sorted by their
compact JSON text, and a container reached again on the current path is
`{"t": "rec", "v": depth}` (`difftest/pickle_diff.py` does the same).

`unp` cases (`UDiff.lean`) run `_Unframer` and `_Unpickler` handlers over a scripted
file and callbacks.

`pickletools` cases take `{"data": [bytes]}` and `tell`, false for a file
without `tell`:

* `genops` returns `[name, arg, pos, end_pos]` for each opcode.
* `optimize` returns the optimized pickle.
* `dis` also takes `indent`, `annotate` and `memo`, pairs of key and stack
  object name. It returns the printed text, or the exception with that text
  and a NUL before the message.
* `disio` is `dis` of `ToolsDisIO.lean`: `tell` is `"yes"`, `"no"` or `"raise"`
  (a pipe), `theme` is `"none"`, `"color"` or `"raise"`, and `out.write` raises
  `OSError('boom')` on call `fail`. It returns every write and the memo afterwards.
-/

namespace PyLean.Pickle

open Lean PyLean PyLean.Diff

/-- Python's `hex(i)`: ints travel as hex text, which has no digit limit. -/
def hexInt (i : Int) : String :=
  let rec digits (n : Nat) (acc : List Char) (fuel : Nat) : List Char :=
    match fuel with
    | 0 => acc
    | f + 1 => if n < 16 then Char.ofNat (hexDigit n).toNat :: acc
               else digits (n / 16) (Char.ofNat (hexDigit (n % 16)).toNat :: acc) f
  (if i < 0 then "-0x" else "0x") ++ String.ofList (digits i.natAbs [] (i.natAbs.log2 + 2))

def parseHexInt (s : String) : Except String Int := do
  let (neg, r) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  unless r.startsWith "0x" do throw s!"bad hex {s}"
  let ds := (r.drop 2).toString.toList
  let v ← ds.foldlM (fun (a : Nat) c => do
    let d ← match hexVal c.toNat.toUInt8 with
      | some d => pure d
      | none => throw s!"bad hex {s}"
    return a * 16 + d) 0
  return if neg then -(v : Int) else v

def getOid (j : Json) : Except String Oid := do
  match j.getObjVal? "u", j.getObjVal? "s1", j.getObjVal? "b1" with
  | .ok n, _, _ => return .u (← n.getNat?)
  | _, .ok c, _ => return .str1 (← c.getNat?)
  | _, _, .ok b => return .bytes1 (← b.getNat?)
  | _, _, _ => throw "bad oid"

def getBytesArr (j : Json) : Except String Bytes := do
  let arr ← j.getArr?
  arr.toList.mapM fun x => do return (← x.getNat?).toUInt8

def getNats (j : Json) : Except String (List Nat) := do
  let arr ← j.getArr?
  arr.toList.mapM (·.getNat?)

partial def getPV (j : Json) : Except String PV := do
  let t ← getStr j "t"
  match t with
  | "none" => return .none
  | "bool" => return .bool (← getBool j "v")
  | "int" => return .int (← parseHexInt (← getStr j "v"))
  | _ =>
    let o ← getOid (← field j "o")
    let v ← field j "v"
    match t with
    | "str" => return .str o (← getNats v)
    | "bytes" => return .bytes o (← getBytesArr v)
    | "bytearray" => return .bytearray o (← getBytesArr v)
    | "tuple" => return .tuple o (← (← v.getArr?).toList.mapM getPV)
    | "list" => return .list o (← (← v.getArr?).toList.mapM getPV)
    | "set" => return .set o (← (← v.getArr?).toList.mapM getPV)
    | "frozenset" => return .frozenset o (← (← v.getArr?).toList.mapM getPV)
    | "dict" => return .dict o (← (← v.getArr?).toList.mapM fun p => do
        let a ← p.getArr?
        match a.toList with
        | [k, x] => return (← getPV k, ← getPV x)
        | _ => throw "bad dict item")
    | _ => throw s!"bad kind {t}"

def mk (t : String) (v : Json) : Json := Json.mkObj [("t", toJson t), ("v", v)]

def sortJson (xs : List Json) : List Json :=
  (xs.map fun x => (x.compress, x)).mergeSort (fun a b => decide (a.1 ≤ b.1)) |>.map (·.2)

def bytesJson (b : Bytes) : Json := toJson (b.map (·.toNat))

/-- The decoded object as JSON; `path` holds the heap addresses being visited. -/
def dvJson (h : Heap) : Nat → List Nat → DV → Json
  | 0, _, _ => mk "fuel" Json.null
  | _ + 1, _, .none => mk "none" Json.null
  | _ + 1, _, .bool b => mk "bool" (toJson b)
  | _ + 1, _, .int i => mk "int" (toJson (hexInt i))
  | _ + 1, _, .str s => mk "str" (toJson s)
  | _ + 1, _, .bytes b => mk "bytes" (bytesJson b)
  | _ + 1, _, .glob g => mk "glob" (toJson g.name)
  | f + 1, p, .tuple xs => mk "tuple" (Json.arr (xs.map (dvJson h f p)).toArray)
  | f + 1, p, .frozenset xs => mk "frozenset" (Json.arr (sortJson (xs.map (dvJson h f p))).toArray)
  | f + 1, p, .ref a =>
    match p.idxOf? a with
    | some i => mk "rec" (toJson (p.length - 1 - i))
    | none =>
      let p' := a :: p
      match h.get a with
      | .list xs => mk "list" (Json.arr (xs.map (dvJson h f p')).toArray)
      | .set xs => mk "set" (Json.arr (sortJson (xs.map (dvJson h f p'))).toArray)
      | .bytearray b => mk "bytearray" (bytesJson b)
      | .dict kvs => mk "dict" (Json.arr (kvs.map fun (k, v) =>
          Json.arr #[dvJson h f p' k, dvJson h f p' v]).toArray)

def loadsJson (r : Py (DV × Heap)) : Json :=
  encPy (fun (v, h) => dvJson h 100000 [] v) r

def tvJson : Option TV → Json
  | none => Json.null
  | some (.int i) => mk "int" (toJson (hexInt i))
  | some (.bool b) => mk "bool" (toJson b)
  | some (.bytes b) => mk "bytes" (bytesJson b)
  | some (.bytearray b) => mk "bytearray" (bytesJson b)
  | some (.str s) => mk "str" (toJson s)
  | some (.float b) => mk "float" (bytesJson b)

def genopJson (op : GenOp) : Json :=
  Json.arr #[toJson op.info.name, tvJson op.arg, toJson op.pos, toJson op.endPos]

/-- A `dis` outcome. A `~` message is not rendered, so its text is not compared. -/
def disJson : String × Option PyExc → Json
  | (out, none) => Json.mkObj [("ok", toJson out)]
  | (out, some e) =>
    if e.message.startsWith "~" then encPy (α := String) toJson (.error e)
    else Json.mkObj [("exc", toJson e.className), ("msg", toJson (out ++ "\x00" ++ e.message))]

/-- The `memo` dict of a `dis` case: a repeated key keeps the last value. -/
def getMemoPairs (j : Json) : Except String (List (Int × String)) := do
  let ps ← (← j.getArr?).toList.mapM fun p => do
    match (← p.getArr?).toList with
    | [k, n] => return ((← k.getInt?), (← n.getStr?))
    | _ => throw "bad memo pair"
  return ps.foldl (fun m kv => memoStore m kv.1 kv.2) []

/-- `{"k": "none"}`, `{"k": "int", "v": hex}`, `{"k": "float", "bits": n}`, `{"k": "other", "t": name}`. -/
def getProtoArg (j : Json) : Except String ProtoArg := do
  match ← getStr j "k" with
  | "none" => return .none
  | "int" => return .int (← parseHexInt (← getStr j "v"))
  | "float" => return .float (Binary64.F64.ofBits (← getNat j "bits"))
  | "other" => return .other (← getStr j "t")
  | k => throw s!"bad protocol kind {k}"

/-- `out.write` for `disio` cases: records each call; call `k` raises `OSError('boom')`
(`k = 0`: never). -/
def failAtW (k : Nat) : Writer (List String) := fun ws x =>
  if ws.length + 1 = k then (ws, some (.named "OSError" "boom")) else (ws ++ [x], none)

/-- `get_theme(...).pickletools` for `disio` cases: forced colour, no colour, or raising. -/
def themeOf : String → DIO (List String) PTheme
  | "color" => pure PTheme.dflt
  | "raise" => dThrow (.named "RuntimeError" "theme")
  | _ => pure PTheme.none

/-- A `disio` outcome: the writes and the memo dict afterwards (by key; its contents, not
its order, are modelled). On an exception they ride in `exc`, so they are compared even
when the message is a `~` one. -/
def disioJson (r : DW (List String) × Option PyExc) : Json :=
  let memo := r.1.memo.mergeSort (fun a b => decide (a.1 ≤ b.1))
  match r.2 with
  | none => Json.mkObj [("ok", Json.arr #[toJson r.1.out,
      Json.arr (memo.map fun (k, v) => Json.arr #[toJson k, toJson v]).toArray])]
  | some e => Json.mkObj [
      ("exc", toJson (e.className ++ "\x00" ++ "\x01".intercalate r.1.out ++ "\x00" ++
        ",".intercalate (memo.map fun (k, v) => toString k ++ "=" ++ v))),
      ("msg", toJson e.message)]

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "disio" =>
    let d ← getBytesArr (← field j "data")
    let memo ← getMemoPairs (← field j "memo")
    let tell : TellMode := match ← getStr j "tell" with
      | "yes" => .yes
      | "no" => .no
      | _ => .raises (.named "OSError" "[Errno 29] Illegal seek")
    return disioJson (disIO (failAtW (← getNat j "fail")) (themeOf (← getStr j "theme")) tell d memo
      (← getInt j "indent") (← getInt j "annotate") [])
  | "genops" =>
    let d ← getBytesArr (← field j "data")
    let tell ← getBool j "tell"
    return encPy (fun ops => Json.arr (ops.map genopJson).toArray) (genops tell d)
  | "optimize" =>
    return encPy bytesJson (optimize (← getBytesArr (← field j "data")))
  | "dis" =>
    let d ← getBytesArr (← field j "data")
    let tell ← getBool j "tell"
    let memo ← getMemoPairs (← field j "memo")
    return disJson (dis tell d memo (← getNat j "indent") (← getNat j "annotate"))
  | "dumps" =>
    let isC := (← getStr j "impl") == "c"
    let x ← getPV (← field j "val")
    let p ← getInt j "proto"
    return encPy bytesJson (if isC then cDumps x p else pyDumps x p)
  | "dumpsr" =>
    -- `frames`: frames left where `pickle._dumps` is called; C gets ample stack room
    let isC := (← getStr j "impl") == "c"
    let x ← getPV (← field j "val")
    let a : DumpsArgs := { protocol := ← getProtoArg (← field j "proto"), bufcb := ← getBool j "bufcb" }
    let frames ← getNat j "frames"
    return encPy bytesJson (if isC then cDumpsA 100000 x a else pyDumpsA frames x a)
  | "loads" =>
    let isC := (← getStr j "impl") == "c"
    let d ← getBytesArr (← field j "data")
    return loadsJson (if isC then cLoads d else pyLoads d)
  | "roundtrip" =>
    let encC := (← getStr j "enc") == "c"
    let decC := (← getStr j "dec") == "c"
    let x ← getPV (← field j "val")
    let p ← getInt j "proto"
    let r : Py (DV × Heap) := do
      let b ← if encC then cDumps x p else pyDumps x p
      if decC then cLoads b else pyLoads b
    return loadsJson r
  | "unp" => return Json.mkObj [("ok", ← U.runU j)]
  | "pkl" => return Json.mkObj [("ok", ← P.runP j)]
  | "bld" => return Json.mkObj [("ok", ← U.runB j)]
  | "glb" => return Json.mkObj [("ok", ← P.runG j)]
  | "um" => return Json.mkObj [("ok", ← CW.UM.run j)]
  | "ur" => return Json.mkObj [("ok", ← CU.D.run j)]
  | "uo" => return Json.mkObj [("ok", ← CU.O.run j)]
  | "ul" => return Json.mkObj [("ok", ← CU.L.run j)]
  | "uc" => return Json.mkObj [("ok", ← CU.C.run j)]
  | "cw" => return Json.mkObj [("ok", ← CW.runCW j)]
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j => some (run fn j)

end PyLean.Pickle
