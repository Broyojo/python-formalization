import PyLean.DiffCore
import PyLean.StrSearch.Diff
import PyLean.UnicodeObj.MiscKind
import PyLean.UnicodeObj.InternMisc
import PyLean.UnicodeObj.DedentObj
import PyLean.UnicodeObj.LocaleCodec

/-! Difftest handler for `difftest/unicodeobj_misc_diff.py` (`fn` names start with `misc_`):
`PyUnicode_KIND`, `PyUnicode_DATA`, `_PyUnicode_InternInPlace`, `_PyUnicode_FromId` and the
interned-string counts, `_PyUnicode_Dedent` (through `python -c`), and the current-locale codec. -/

namespace PyLean.UnicodeObj.MiscDiff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew
open PyLean.UnicodeObj.InternMisc

def decKind : Nat → Except String Kind
  | 0 => .ok .ascii | 1 => .ok .ucs1 | 2 => .ok .ucs2 | 4 => .ok .ucs4
  | n => throw s!"bad kind {n}"

def decKArg (j : Json) : Except String MiscKind.KArg := do
  match (← getStr j "t") with
  | "str" => return .str { kind := ← decKind (← getNat j "k"), units := ← getSeq j "u",
                           exact := ← getBool j "exact", modifiable := false }
  | "other" => return .other (← getStr j "n")
  | t => throw s!"bad arg {t}"

def encRes {α : Type} (enc : α → Json) : α × Option PyExc → Json
  | (_, some e) => encPy (fun (_ : Unit) => Json.null) (.error e)
  | (v, none) => Json.mkObj [("ok", enc v)]

/-! ## Interning -/

inductive MOp where
  | k (op : KOp)
  | priv (h : Nat)
  | fromid (k : Nat)

def getMOp (j : Json) : Except String MOp := do
  match ← getStr j "op" with
  | "new" => return .k (.newStr (← getSeq j "s"))
  | "sub" => return .k (.newSub (← getSeq j "s"))
  | "other" => return .k .newOther
  | "mortal" => return .k (.mortal (← getNat j "h"))
  | "immortal" => return .k (.immortal (← getNat j "h"))
  | "fromstring" => return .k (.fromString (← getSeq j "s"))
  | "priv" => return .priv (← getNat j "h")
  | "fromid" => return .fromid (← getNat j "id")
  | o => throw s!"bad op {o}"

/-- The two counts over the candidate keys (every text a case can intern). -/
def counts (W : IWorld) (cands : List Str) : Nat × Nat :=
  let keys := cands.filter (fun t => (W.dict t).isSome)
  (internedSize 0 keys, internedSizeImmortal 0 W keys)

structure MSt where
  W : IWorld
  hs : List ObjId
  T : IdTable
  ids : List PyIdent

def applyMOp (s : MSt) : MOp → MSt × Py Unit × Option Int
  | .k op =>
    let (W1, hs1, r) := applyKOp s.W s.hs op
    ({ s with W := W1, hs := hs1 }, r, none)
  | .priv h =>
    let (W1, i) := internInPlacePriv s.W (s.hs.getD h 0)
    ({ s with W := W1, hs := s.hs ++ [i] }, .ok (), none)
  | .fromid k =>
    let id := s.ids.getD k { string := [], index := -1 }
    let (W1, T1, id1, r) := fromId s.W s.T id true
    let ids1 := s.ids.set k id1
    match r with
    | .ok o => ({ W := W1, hs := s.hs ++ [o], T := T1, ids := ids1 }, .ok (), some id1.index)
    | .error e => ({ W := W1, hs := s.hs, T := T1, ids := ids1 }, .error e, some id1.index)

def runMOps (cands : List Str) : MSt → List MOp → MSt × List Json
  | s, [] => (s, [])
  | s, op :: t =>
    let (c0, i0) := counts s.W cands
    let (s1, r, ix) := applyMOp s op
    let (c1, i1) := counts s1.W cands
    let (s2, rs) := runMOps cands s1 t
    let ixJ : Json := match ix with | some i => toJson i | none => Json.null
    (s2, Json.arr #[encPy (fun (_ : Unit) => Json.null) r, toJson ((c1 : Int) - c0),
      toJson ((i1 : Int) - i0), ixJ] :: rs)

/-! ## Dedent -/

/-- The index of the first occurrence of `p` in `s` at or after `i`. -/
def findFrom (s p : List Nat) : Nat → Nat → Option Nat
  | 0, _ => none
  | f + 1, i => if i + p.length > s.length then none
    else if (s.drop i).take p.length = p then some i else findFrom s p f (i + 1)

/-- The text between the first `r'''` and the last `'''`: what the command prints. -/
def between (s : List Nat) : Option (List Nat) := do
  let st ← findFrom s (lit "r'''") (s.length + 1) 0
  let a := st + 4
  let rev := s.reverse
  let e ← findFrom rev (lit "'''") (s.length + 1) 0
  let stop := s.length - e - 3
  if stop < a then none else some ((s.drop a).take (stop - a))

/-! ## Locale -/

def decWith (L : LocaleCodec.Locale Unit) (buf : Bytes) (len : Nat) (errors : Option (List Nat))
    (z : Bool) : Py Str :=
  if z then LocaleCodec.pyDecodeLocale L buf errors {}
  else LocaleCodec.pyDecodeLocaleAndSize L buf len errors {}

def locDec (loc : String) (buf : Bytes) (len : Nat) (errors : Option (List Nat)) (z : Bool) :
    Except String (Py Str) := do
  match loc with
  | "C" => return decWith LocaleCodec.asciiLoc buf len errors z
  | "u8" => return decWith LocaleCodec.utf8Loc buf len errors z
  | "lat" => return decWith LocaleCodec.latin1Loc buf len errors z
  | l => throw s!"bad locale {l}"

def locEnc (loc : String) (a : Option CArg) (errors : Option (List Nat)) : Except String (Py Bytes) := do
  match loc with
  | "C" => return LocaleCodec.pyEncodeLocale LocaleCodec.asciiLoc a errors {}
  | "u8" => return LocaleCodec.pyEncodeLocale LocaleCodec.utf8Loc a errors {}
  | "lat" => return LocaleCodec.pyEncodeLocale LocaleCodec.latin1Loc a errors {}
  | l => throw s!"bad locale {l}"

def run (fn : String) (j : Json) : Except String Json := do
  match fn with
  | "misc_kind" =>
    return encRes (fun (k : Int) => toJson k) (MiscKind.pyUnicodeKind (← decKArg (← field j "a")))
  | "misc_data" =>
    return encRes (fun (d : Option Str) => toJson (d.getD [])) (MiscKind.pyUnicodeData (← decKArg (← field j "a")))
  | "misc_intern" =>
    let ops ← (← (← field j "ops").getArr?).toList.mapM getMOp
    let statics ← (← (← field j "statics").getArr?).toList.mapM fun x => do
      return (← (← x.getArr?).toList.mapM (·.getNat?))
    let idstrs ← (← (← field j "ids").getArr?).toList.mapM fun x => do
      return (← (← x.getArr?).toList.mapM (·.getNat?))
    let cands ← (← (← field j "cands").getArr?).toList.mapM fun x => do
      return (← (← x.getArr?).toList.mapM (·.getNat?))
    let s0 : MSt := { W := startWorld statics, hs := [], T := { next := 0, size := 0, arr := fun _ => none },
                      ids := idstrs.map fun b => { string := b, index := -1 } }
    let (s, rs) := runMOps cands s0 ops
    let show1 (h : ObjId) : Json :=
      let o := s.W.objs h
      Json.arr #[toJson (s.hs.findIdx (· == h)), toJson (o.state != .none), toJson o.immortal]
    return Json.mkObj [("ok", Json.arr #[Json.arr rs.toArray, Json.arr (s.hs.map show1).toArray])]
  | "misc_dedent" =>
    let u := (← getSeq j "cmd") ++ [10]
    match DedentObj.pyDedent (.str u false) true with
    | none => throw "negative memcpy"
    | some (.error e) => return encPy (fun (_ : Unit) => Json.null) (.error e)
    | some (.ok r) =>
      let out := match r with
        | .same => u
        | .fresh t _ => t
      match between out with
      | some x => return Json.mkObj [("ok", toJson x)]
      | none => throw "no string literal"
  | "misc_locale" =>
    let loc ← getStr j "loc"
    let errors ← getOptSeq j "errors"
    match ← getStr j "op" with
    | "dec" | "decz" =>
      let buf := (← getSeq j "b") ++ [0]
      let r ← locDec loc buf (← getNat j "len") errors ((← getStr j "op") == "decz")
      return encPy (fun (t : Str) => toJson t) r
    | "enc" =>
      let a ← field j "a"
      let arg : Option CArg ← match (← getStr a "t") with
        | "str" => pure (some (.str { kind := .ucs4, units := ← getSeq a "u", exact := ← getBool a "exact", modifiable := false }))
        | _ => pure (some (.other (← getStr a "n")))
      return encPy (fun (b : Bytes) => toJson b) (← locEnc loc arg errors)
    | o => throw s!"bad op {o}"
  | _ => throw s!"unknown fn {fn}"

def handler : Handler := fun fn j =>
  if fn.startsWith "misc_" then some (run fn j) else none

end PyLean.UnicodeObj.MiscDiff
