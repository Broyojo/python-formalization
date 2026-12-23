import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.CapiHelpers

/-! Difftest handler for `difftest/unicodeobj_capi_diff.py` (`fn` names start with `capi_`): the
constructors, copies and resizes of `CapiNew`, called through `ctypes.pythonapi`. -/

namespace PyLean.UnicodeObj.CapiNewDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew

def kindCode : Kind → Nat
  | .ascii => 0 | .ucs1 => 1 | .ucs2 => 2 | .ucs4 => 4

def decKind : Nat → Except String Kind
  | 0 => .ok .ascii | 1 => .ok .ucs1 | 2 => .ok .ucs2 | 4 => .ok .ucs4
  | n => throw s!"bad kind {n}"

def decObj (j : Json) : Except String UObj := do
  return { kind := ← decKind (← getNat j "k"), units := ← getSeq j "u",
           exact := ← getBool j "exact", modifiable := ← getBool j "mod" }

def decArg (j : Json) : Except String CArg := do
  match (← getStr j "t") with
  | "str" => return .str (← decObj j)
  | "other" => return .other (← getStr j "tp")
  | t => throw s!"bad arg {t}"

/-- Large sizes in the script are either harmless (at most a few thousand characters) or so large
that no allocator can satisfy them (2**48 characters or more). -/
def mallocFor (size : Int) : Bool := decide (size < 2 ^ 40)

def encSK (r : Str × Kind) : Json := Json.mkObj [("k", toJson (kindCode r.2)), ("u", toJson r.1)]

/-- An object result. The exact empty string is the empty singleton, so `.empty` for such an
argument is the argument itself. -/
def encORes (arg : Option CArg) (r : ORes) : Json :=
  let argEmpty := match arg with
    | some (.str o) => o.exact && o.units.isEmpty
    | _ => false
  match r with
  | .empty => if argEmpty then Json.mkObj [("id", "same")] else Json.mkObj [("id", "empty")]
  | .same _ => Json.mkObj [("id", "same")]
  | .latin1 c => Json.mkObj [("id", "latin1"), ("c", toJson c)]
  | .fresh k u => Json.mkObj [("id", "new"), ("k", toJson (kindCode k)), ("u", toJson u)]

def encNew : NewR → Json
  | .empty => Json.mkObj [("id", "empty")]
  | .alloc k n => Json.mkObj [("id", "new"), ("k", toJson (kindCode k)), ("len", toJson n),
      ("nul", toJson (0 : Nat))]

def encUcs (o : UcsOut) : Json :=
  Json.mkObj [("ok", Json.mkObj [("r", encPy (fun _ => Json.bool true) o.r), ("buf", toJson o.buf)])]

def encRz (modifiable : Bool) : RzOut → Json
  | .same => Json.mkObj [("id", "same")]
  | .empty => Json.mkObj [("id", "empty")]
  | .copy k pre n => Json.mkObj [("id", "new"), ("k", toJson (kindCode k)), ("pre", toJson pre),
      ("len", toJson n), ("nul", toJson (0 : Nat)), ("fresh", if modifiable then Json.null else Json.bool true)]
  | .grown k pre n => Json.mkObj [("id", "new"), ("k", toJson (kindCode k)), ("pre", toJson pre),
      ("len", toJson n), ("nul", toJson (0 : Nat)), ("fresh", if modifiable then Json.null else Json.bool false)]

def optBytes (j : Json) (key : String) : Except String (Option Bytes) := do
  let v ← field j key
  if v.isNull then return none else return some (← getSeq j key)

/-- The first index at which `sub` occurs in `s`, or -1 (`str.find` with default bounds). -/
def naiveFind (s sub : List Nat) : Int :=
  match (List.range (s.length + 1)).find? (fun i => (s.drop i).take sub.length == sub) with
  | some i => if i + sub.length ≤ s.length then i else -1
  | none => -1

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "capi_l1" =>
    let c ← getNat j "c"
    let sl := getLatin1Char c
    let (name, i) := match sl with
      | .ascii i => ("ascii", i)
      | .latin1 i => ("latin1", i)
    return Json.mkObj [("ok", Json.mkObj [("slot", toJson name), ("i", toJson i),
      ("k", toJson (kindCode sl.obj.1)), ("u", toJson sl.obj.2)])]
  | "capi_wsub" =>
    -- PyUnicodeWriter_Create(0) leaves maxchar 0, so WriteSubstring always asks FindMaxChar
    -- (unicode_writer.c:374-379); Prepare allocates PyUnicode_New(_, max(maxchar, 127)); Finish
    -- trims with _PyUnicode_ResizeCompact and applies _PyUnicode_Result.
    let u ← decObj (← field j "s")
    let a ← getNat j "a"
    let b ← getNat j "b"
    let m := findMaxCharC u a b
    let k := kindOfMax (max m 127)
    let units := ((u.units.drop a).take (b - a)).map (· % 2 ^ (8 * k.width))
    let r : ORes := if units.length = 1 ∧ k.width = 1 then .latin1 (units.headD 0) else .fresh k units
    return encPy (encORes none) (.ok r)
  | "capi_adj" =>
    let us ← getSeq j "u"
    let old ← getNat j "old"
    let new ← getNat j "new"
    let rep := us.map (fun c => if c = old then new else c)
    let o : UObj := { kind := canonicalKind us, units := rep }
    let r : Py (Str × Kind) := match adjustMaxchar o true with
      | .ok (.same o') => .ok (o'.units, o'.kind)
      | .ok (.fresh k u) => .ok (u, k)
      | .ok .empty => .ok ([], .ascii)
      | .ok (.latin1 c) => .ok ([c], kindOfMax c)
      | .error e => .error e
    return encPy encSK r
  | "capi_askind" =>
    let s ← getSeq j "s"
    let sub ← getSeq j "sub"
    match askindC (canonicalKind sub).width sub sub.length (canonicalKind s).width true with
    | .ok buf => return encPy toJson (.ok (naiveFind s buf) : Py Int)
    | .error e => return encPy toJson (.error e : Py Int)
  | "capi_new" =>
    let size ← getInt j "size"
    return encPy encNew (pyNew size (← getNat j "maxchar") (mallocFor size))
  | "capi_fsas" =>
    let size ← getInt j "size"
    let u ← optBytes j "b"
    return encPy encSK (fromStringAndSize u size (size.toNat + 2))
  | "capi_fs" =>
    let b ← getSeq j "b"
    return encPy encSK (fromString b (b.length + 2))
  | "capi_fkad" =>
    return encPy encSK (fromKindAndData (← getInt j "kind") (← getSeq j "b") (← getInt j "size"))
  | "capi_fascii" =>
    -- `s[a:b]` of an ASCII str: `PyUnicode_Substring` calls `_PyUnicode_FromASCII(data + a, b - a)`
    let s ← getSeq j "s"
    let a ← getNat j "a"
    let b ← getNat j "b"
    return encPy (encORes none) (fromASCII (s.drop a) ((b : Int) - a) true)
  | "capi_copy" =>
    let a ← decArg (← field j "a")
    return encPy (encORes (some a)) (unicodeCopy a true)
  | "capi_fobj" =>
    let a ← decArg (← field j "a")
    return encPy (encORes (some a)) (fromObject a true)
  | "capi_cc" =>
    let r := pyCopyCharacters (← decArg (← field j "to")) (← getInt j "ts") (← decArg (← field j "from"))
      (← getInt j "fs") (← getInt j "hm")
    return Json.mkObj [("ok", Json.mkObj [("r", encPy toJson r.1), ("to", toJson r.2)])]
  | "capi_asucs4" =>
    let s ← decObj (← field j "s")
    let n ← getNat j "n"
    let target := if (← getBool j "null") then none else some (List.replicate n 0xAAAAAAAA)
    let cn ← getInt j "cn"
    return encUcs (pyAsUcs4 s target (← getInt j "size") (cn != 0))
  | "capi_asucs4copy" =>
    return encUcs (pyAsUcs4Copy (← decObj (← field j "s")) true)
  | "capi_resize" =>
    let length ← getInt j "len"
    let pj ← field j "p"
    let p : Option (Option CArg) ← match pj with
      | .str "null" => pure none
      | .str "ptrnull" => pure (some none)
      | v => pure (some (some (← decArg v)))
    let modifiable := match p with
      | some (some (.str o)) => o.modifiable
      | _ => false
    return encPy (encRz modifiable) (pyResize p length (mallocFor length))
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "capi_" then some (run fn j) else none

end PyLean.UnicodeObj.CapiNewDiff
