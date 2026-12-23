import PyLean.UnicodeObj.CapiNewDiff
import PyLean.UnicodeObj.CapiFs

/-! Difftest handler for slice `capifs` of `difftest/unicodeobj_capi_diff.py` (`fn` names start with
`capifs_`): the filesystem-encoding functions of `CapiFs` (UTF-8 codec, `surrogateescape`), called
through `ctypes.pythonapi` with the real allocator (`fsNoFail`: nothing the tests ask for is refused),
`os.fsencode`/`os.fsdecode` of a `str`/`bytes`, and the `_nomem` cases: the `_testlimitedcapi`
wrappers called by `_testcapi.call_with_nomemory(0, 0, ...)`, where every hooked allocation fails
and a `PyBytesWriter` comes from the free list (`fsObjFail`). -/

namespace PyLean.UnicodeObj.CapiFsDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.CapiNewDiff
  PyLean.UnicodeObj.CapiFs

def decSB (j : Json) : Except String SB := do
  match ← getStr j "t" with
  | "str" => return .str (← getSeq j "u") (← getBool j "exact") (← getBool j "filled")
  | "bytes" => return .bytes (← getSeq j "b") (← getBool j "exact")
  | t => throw s!"bad sb {t}"

def decRet (j : Json) : Except String (Py FsRet) := do
  match ← getStr j "t" with
  | "raise" => return .error (.valueError "boom")
  | "other" => return .ok (.other (← getStr j "name"))
  | _ => return .ok (.sb (← decSB j))

def decArg (j : Json) : Except String (Option FsObj) := do
  if j.isNull then return none
  match ← getStr j "t" with
  | "obj" =>
    let name ← getStr j "name"
    match ← getStr j "look" with
    | "missing" => return some (.obj name (.ok none))
    | "none" => return some (.obj name (.ok none))
    | "raise" => return some (.obj name (.error (.valueError "x")))
    | _ => return some (.obj name (.ok (some (← decRet (← field j "call")))))
  | _ => return some (.sb (← decSB j))

def srcName : Src → String
  | .arg => "arg"
  | .ret => "ret"
  | .new => "new"

/-- The variable before the call when the argument is not NULL: an object no result can be (a
`bytes` holding a NUL), printed as `old`. -/
def sentinel : SB × Src := (.bytes [0] false, .new)

def encSlot (s : Option (SB × Src)) : Json :=
  match s with
  | none => Json.null
  | some p =>
    if p = sentinel then toJson "old" else
    match p with
    | (.str u ex _, src) => Json.mkObj [("t", toJson "str"), ("u", toJson u), ("exact", Json.bool ex),
        ("src", toJson (srcName src))]
    | (.bytes b ex, src) => Json.mkObj [("t", toJson "bytes"), ("b", toJson b), ("exact", Json.bool ex),
        ("src", toJson (srcName src))]

def encCv (r : CvR) : Except String Json :=
  match r with
  | .ub => throw "undefined behaviour case generated"
  | .ret code slot exc =>
    match exc with
    | some e => return Json.mkObj [("ok", Json.mkObj [("exc", toJson [e.className, e.message]),
        ("slot", encSlot slot)])]
    | none => return Json.mkObj [("ok", Json.mkObj [("code", toJson code), ("slot", encSlot slot)])]

def u8ArgOf (j : Json) : Except String U8Arg := do
  let v ← field j "s"
  if v.isNull then return .nonStr else return .str (← getSeq j "s") (← getBool j "filled")

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "capifs_enc" | "capifs_osenc" =>
    return encPy toJson (encodeFSDefault fsNoFail (← u8ArgOf j))
  | "capifs_enc_nomem" =>
    return encPy toJson (encodeFSDefault fsObjFail (← u8ArgOf j))
  | "capifs_dec" =>
    return encPy encSK (decodeFSDefaultAndSize fsNoFail (← getSeq j "b") (← getInt j "size"))
  | "capifs_dec_nomem" =>
    return encPy encSK (decodeFSDefaultAndSize fsObjFail (← getSeq j "b") (← getInt j "size"))
  | "capifs_osdec" =>
    let b ← getSeq j "b"
    return encPy (fun (r : Str × Kind) => toJson r.1) (decodeFSDefaultAndSize fsNoFail b b.length)
  | "capifs_decz" =>
    return encPy encSK (decodeFSDefault fsNoFail (← getSeq j "b"))
  | "capifs_decz_nomem" =>
    return encPy encSK (decodeFSDefault fsObjFail (← getSeq j "b"))
  | "capifs_conv" | "capifs_fsdec" =>
    let a ← decArg (← field j "arg")
    let slot : Option (SB × Src) := some sentinel
    let r := if fn = "capifs_conv" then fsConverter fsNoFail a slot
      else fsDecoder fsNoFail a slot
    encCv r
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "capifs_" then some (run fn j) else none

end PyLean.UnicodeObj.CapiFsDiff
