import PyLean.DiffCore
import PyLean.TextLibs.PlistXmlRead
import PyLean.LongObj.Pylong
import PyLean.Binary64.Dtoa

/-! Difftest cases for the XML reader (`plr_case` in `difftest/textlibs_diff.py`): `plist.xr`
makes `_PlistParser(dict_type, aware)` and runs `parse(BytesIO(data))` with `r` frames left.
The case carries what expat delivers for `data` (recorded by a plain expat parser with the same
four handlers): `evs`, each `["s"|"e"|"c", text, line]` or `["n", line]`, and `fin`, null or the
`ExpatError`. `dt` is `dict_type`: `"dict"`, `"list"`, `"other"` (`object`) or `"raise"`
(`functools.partial(int, "x")`). `int()` and `float()` are the LongObj and Binary64 models. -/

namespace PyLean.TextLibs.Plist

open Lean PyLean PyLean.Diff

def xConvReal : XConv where
  int raw base := do
    let v ← LongObj.intOfStr 4300 raw base
    return v.toInt
  float raw := do
    let x ← Binary64.PyFloat_FromString (.str raw)
    return x.bits

def xEvJ (j : Json) : Except String XEv := do
  let a ← j.getArr?
  let tag ← (a.getD 0 Json.null).getStr?
  let nats (k : Nat) : Except String (List Nat) := do
    (← (a.getD k Json.null).getArr?).toList.mapM Json.getNat?
  match tag with
  | "s" => return .start (← nats 1) (← (a.getD 2 Json.null).getNat?)
  | "e" => return .stop (← nats 1) (← (a.getD 2 Json.null).getNat?)
  | "c" => return .chars (← nats 1) (← (a.getD 2 Json.null).getNat?)
  | _ => return .entity (← (a.getD 1 Json.null).getNat?)

def xLeafJ : Obj → Json
  | .bool b => Json.mkObj [("b", toJson b)]
  | .int i => Json.mkObj [("i", toJson ((if i < 0 then "-0x" else "0x") ++ String.ofList (Nat.toDigits 16 i.natAbs)))]
  | .real bits => Json.mkObj [("f", toJson bits)]
  | .date us a => Json.mkObj [("t", toJson us), ("a", toJson a)]
  | .data b => Json.mkObj [("y", toJson b)]
  | .str s => Json.mkObj [("s", toJson s)]
  | o => Json.mkObj [("?", toJson (reprStr o))]

/-- The value as a tree; containers numbered in the order they are met (each is met once: the
parser never stores a container twice). -/
def xValJ (heap : List XCont) : Nat → XVal → StateM Nat Json
  | _, .leaf o => pure (xLeafJ o)
  | 0, .ref _ => pure (Json.mkObj [("fuel", Json.null)])
  | fuel + 1, .ref a => do
    let n ← get
    set (n + 1)
    match heap.getD a .other with
    | .other => pure (Json.mkObj [("O", toJson n)])
    | .list xs => do
      let vs ← xs.mapM (xValJ heap fuel)
      pure (Json.mkObj [("L", toJson n), ("v", Json.arr vs.toArray)])
    | .dict items => do
      let vs ← items.mapM fun (k, v) => do
        let jv ← xValJ heap fuel v
        pure (Json.arr #[Json.mkObj [("s", toJson k)], jv])
      pure (Json.mkObj [("D", toJson n), ("v", Json.arr vs.toArray)])

def xResJ (res : Option XVal × List XCont) : Json :=
  match res.1 with
  | none => Json.mkObj [("n", toJson 0)]
  | some v => ((xValJ res.2 (res.2.length + 1) v).run 0).1

def runXmlRead (j : Json) : Except String Json := do
  let r ← getNat j "r"
  let aware ← getBool j "aware"
  let evs ← (← (← field j "evs").getArr?).toList.mapM xEvJ
  let fin ← match ← field j "fin" with
    | .null => pure none
    | f => pure (some (PyExc.named (← getStr f "exc") (← getStr f "msg")))
  let dt : Py DKind := match ← getStr j "dt" with
    | "dict" | "odict" => .ok .dict
    | "list" => .ok .list
    | "other" => .ok .other
    | _ => .error (.valueError "invalid literal for int() with base 10: 'x'")
  -- the parser is made outside pl_with_frames (no recursion limit)
  match xInit 1000 dt aware with
  | .error e => return encPy xResJ (.error e)
  | .ok s => return encPy xResJ (parseX xConvReal r evs fin s)

end PyLean.TextLibs.Plist
