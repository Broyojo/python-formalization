import PyLean.DiffCore
import PyLean.UnicodeObj.MethDiff
import PyLean.UnicodeObj.SearchApi
import PyLean.UnicodeObj.CompareApi
import PyLean.UnicodeObj.ConcatFill

/-! Difftest handler for the `scc` slice (`fn` names start with `scc_`): search (`str.find`,
`rfind`, `index`, `rindex`, `count`, `PyUnicode_Find`, `PyUnicode_Count`), comparison and
concatenation of `str` (Objects/unicodeobject.c). -/

namespace PyLean.UnicodeObj.SccDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj.SrchApi PyLean.UnicodeObj.CmpApi
  PyLean.UnicodeObj.CatFill

def encInt (i : Int) : Json := toJson i

def optArg (j : Json) (key : String) : Except String (Option Arg) :=
  match j.getObjVal? key with
  | .ok v => if v.isNull then .ok none else some <$> MethDiff.decArg v
  | .error _ => .ok none

def decObj (j : Json) (id : Nat) : Except String CObj := do
  match ← getStr j "k" with
  | "str" => return .str id (← getStr j "tp") (← getSeq j "s")
  | _ => return .other id (← getStr j "tp") (← getStr j "fq")

def encBoolInt (b : Bool) : Json := toJson (if b then (1 : Int) else 0)

def encRC : RC → Json
  | .bool b => toJson b
  | .notImplemented => Json.str "NI"

def utf8Of (s : Str) : List Nat := s.flatMap utf8EncodeChar


/-! ### concat / append / fill / replace_1char_inplace (`scc_cat*`) -/

/-- The empty-string singleton's identity in the cases. -/
def emptyId : Nat := 0

/-- A case object: an exact empty `str` is the singleton (Python's `''` always is). -/
def decCat (j : Json) (id : Nat) : Except String CObj := do
  match ← getStr j "k" with
  | "str" =>
    let s ← getSeq j "s"
    let tp ← getStr j "tp"
    return .str (if tp = "str" ∧ s = [] then emptyId else id) tp s
  | _ => return .other id (← getStr j "tp") (← getStr j "fq")

def optCat (j : Json) (key : String) (id : Nat) : Except String (Option CObj) := do
  let v ← field j key
  if v.isNull then return none else return some (← decCat v id)

def kindCode : Kind → Int
  | .ascii => 0 | .ucs1 => 1 | .ucs2 => 2 | .ucs4 => 4

/-- A result: its characters, whether it is an exact `str`, which inputs it is (a left grown in
place has a new length, so it is not the input as it was), and its kind (`PyUnicode_KIND` with
the ASCII flag, read from the object's state on the Python side). -/
def encCat (a b : Option CObj) (r : CRes) : Json :=
  let rid : Option Nat := match r with
    | .same o => some o.id
    | .fresh _ s => if s = [] then some emptyId else none
    | .grown .. => none
  let isOf (o : Option CObj) : Bool := match o, rid with
    | some o, some i => o.id == i
    | _, _ => false
  match r.value with
  | some v => Json.mkObj [("v", toJson v), ("exact", toJson r.exact), ("isLeft", toJson (isOf a)),
      ("isRight", toJson (isOf b)), ("kind", toJson ((r.kind.map kindCode).getD (-1)))]
  | none => Json.mkObj [("other", toJson true)]

def freshFlags : SFlags := ⟨1, -1, false⟩

def replDriver (s : Str) (c1 c2 : Nat) (count : Int) : Str :=
  if s.length < 1 then s
  else
    let mc : Int := if count < 0 then ssizeMax else count
    if mc = 0 then s
    else if maxCharValue s < maxCharValue [c1] then s
    else match s.findIdx? (· = c1) with
      | none => s
      | some pos =>
        let k := kindOfMax (max (maxCharValue s) (maxCharValue [c2]))
        replace1charInplace k s pos c1 c2 mc

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "scc_cmp" =>
    let a ← decObj (← field j "a") 1
    let b ← if (← getBool j "same") then pure a else decObj (← field j "b") 2
    match ← getStr j "api" with
    | "compare" => return encPy encInt (pyUnicodeCompare a b)
    | "equal" => return encPy encBoolInt (pyUnicodeEqual a b)
    | "equalpriv" =>
      match a, b with
      | .str i1 _ s1, .str i2 _ s2 => return encBoolInt (pyUnicodeEqualPriv i1 s1 i2 s2) |> fun x => Json.mkObj [("ok", x)]
      | _, _ => throw "equalpriv needs strings"
    | "contains" => return encPy encBoolInt (pyUnicodeContains a b true)
    | _ =>
      match richCompare a b (← getInt j "op") with
      | some r => return encPy encRC r
      | none => throw "Py_UNREACHABLE case generated"
  | "scc_concat" =>
    let a ← decCat (← field j "a") 1
    let b ← if (← getBool j "same") then pure a else decCat (← field j "b") 2
    return encPy (encCat (some a) (some b)) (concat a b emptyId true)
  | "scc_append" =>
    let mode ← getStr j "mode"
    let rt ← optCat j "right" 2
    let lt ← optCat j "left" 1
    -- the object in *p_left: through the _testlimitedcapi wrapper (mode "capi") a fresh exact
    -- copy of a str (id 3; the singleton for ''), else the object itself (ctypes drivers)
    let (lobj, f) : Option CObj × SFlags := match lt with
      | some (.str i tp s) =>
        if mode = "capi" then
          -- _testlimitedcapi's unicode_copy: a UTF-8 round trip (Modules/_testlimitedcapi/unicode.c:116-139),
          -- which gives the cached singleton for '' and for one Latin-1 character
          if s = [] then (some (.str emptyId "str" []), ⟨2 ^ 32, 0, true⟩)
          else if s.length = 1 ∧ s.getD 0 0 < 256 then
            (some (.str (if tp = "str" then i else 4) "str" s), ⟨2 ^ 32, 0, true⟩)
          else (some (.str 3 "str" s), freshFlags)
        else if mode = "hashed" then (some (.str i tp s), ⟨1, 0, false⟩)
        else if mode = "incref" then (some (.str i tp s), ⟨2, -1, false⟩)
        else (some (.str i tp s), freshFlags)
      | o => (o, freshFlags)
    let pl : Option (Option CObj) := if mode = "nullp" then none else some lobj
    let (out, rel) := appendAndDel pl rt none f emptyId true
    let res := match out.err with
      | some e => Json.mkObj [("exc", toJson e.className), ("msg", toJson e.message)]
      | none => match out.left with
        | some r => Json.mkObj [("ok", encCat lt rt r)]
        | none => Json.mkObj [("ok", Json.null)]
    if (← getStr j "api") = "appendanddel" then
      let delta : Int := (if rt.isSome then 1 else 0) - (if rel then 1 else 0)
      return Json.mkObj [("ok", Json.mkObj [("res", res), ("delta", toJson delta)])]
    else return Json.mkObj [("ok", Json.mkObj [("res", res)])]
  | "scc_fill" =>
    let mode ← getStr j "mode"
    let o ← field j "to"
    let arg : FArg ← match ← getStr o "k" with
      | "str" =>
        let s ← getSeq o "s"
        let tp ← getStr o "tp"
        -- through _testcapi.unicode_fill (mode "capi") a fresh exact copy, the singleton for ''
        let tp := if mode = "capi" then "str" else tp
        let flags : SFlags :=
          if s = [] ∧ tp = "str" then ⟨2 ^ 32, 0, true⟩
          else if mode = "hashed" then ⟨1, 0, false⟩
          else if mode = "incref" then ⟨2, -1, false⟩
          else freshFlags
        pure (.str ⟨1, tp, canonicalKind s, s, flags⟩)
      | _ => pure (.other (← getStr o "tp"))
    let k := match arg with
      | .str u => u.kind
      | .other _ => .ascii
    return encPy (fun (r : Option (Int × List Nat)) => match r with
        | some (n, us) => toJson [toJson us, toJson (kindCode k), toJson n]
        | none => Json.str "UB")
      (pyUnicodeFill arg (← getInt j "start") (← getInt j "length") (← getNat j "fill"))
  | "scc_repl1" =>
    return Json.mkObj [("ok", toJson (replDriver (← getSeq j "s") (← getNat j "c1") (← getNat j "c2")
      (← getInt j "count")))]
  | "scc_cwa" =>
    return Json.mkObj [("ok", encInt (compareWithAscii (← getSeq j "s") (← getSeq j "cs")))]
  | "scc_utf8" =>
    let s ← getSeq j "s"
    let b ← getSeq j "b"
    let cache : Option (List Nat) :=
      if (← getBool j "cache") && !(s.any isSurrogate) then some (utf8Of s) else none
    match (← field j "size").getInt? with
    | .ok size => return Json.mkObj [("ok", encBoolInt (equalToUtf8AndSize s cache b size))]
    | .error _ => return Json.mkObj [("ok", encBoolInt (equalToUtf8 s cache b))]
  | "scc_eqascii" =>
    return Json.mkObj [("ok", encBoolInt (equalToAsciiString (← getSeq j "s") (← getSeq j "cs")))]
  | "scc_find" =>
    let s ← getSeq j "s"
    let sub ← MethDiff.decArg (← field j "sub")
    let st ← optArg j "start"
    let en ← optArg j "end"
    let r := match ← getStr j "op" with
      | "find" => strFindM s sub st en true
      | "rfind" => strRFindM s sub st en true
      | "index" => strIndexM s sub st en true
      | "rindex" => strRIndexM s sub st en true
      | _ => strCountM s sub st en true
    return encPy encInt r
  | "scc_capi_find" =>
    let a ← MethDiff.decArg (← field j "str")
    let b ← MethDiff.decArg (← field j "sub")
    let st ← getInt j "start"
    let en ← getInt j "end"
    if (← getStr j "api") == "find" then
      return encPy encInt (pyUnicodeFind a b st en (← getInt j "dir") true)
    else
      return encPy encInt (pyUnicodeCount a b st en true)
  | _ => throw s!"unknown fn {fn}"

def handler : PyLean.Diff.Handler := fun fn j =>
  if fn.startsWith "scc_" then some (run fn j) else none

end PyLean.UnicodeObj.SccDiff
