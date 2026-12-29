import PyLean.UnicodeObj.CodecsWrap
import PyLean.UnicodeObj.CodecDiff
import PyLean.UnicodeObj.CodecsDiff

/-! Difftest handler for the wrappers of `_codecsmodule.c` (`fn` is `wrap_<name>`); difftest/unicodeobj_wrap_diff.py. -/

namespace PyLean.UnicodeObj.Wrap.Diff

open Lean PyLean PyLean.Diff PyLean.StrSearch PyLean.UnicodeObj.CodecDiff

def excOf (j : Json) : Except String PyExc := do
  let m ← getStr j "msg"
  match ← getStr j "exc" with
  | "ValueError" => return .valueError m
  | "TypeError" => return .typeError m
  | "OverflowError" => return .overflowError m
  | c => return .named c m
def pyOf {α} (f : Json → Except String α) (j : Json) : Except String (Py α) :=
  match j.getObjVal? "ok" with | .ok v => return .ok (← f v) | .error _ => return .error (← excOf j)
def seqOf (j : Json) : Except String (List Nat) := do (← j.getArr?).toList.mapM (·.getNat?)
def optOf {α} (j : Json) (k : String) (f : Json → Except String α) : Except String (Option α) :=
  match j.getObjVal? k with | .ok .null | .error _ => return none | .ok v => return some (← f v)
def objOf (j : Json) : Except String O := do
  let fail ← optOf j "unmapped" excOf
  let dm : DecMap ← match fail with
    | some e => pure (.map fun _ => .raises e false)
    | none => pure ((← optOf j "dmap" getDecMap).getD (.map fun _ => .wrong))
  let em : EncMap ← match fail with
    | some e => pure (.map fun _ => .raises e false)
    | none => pure ((← optOf j "emap" getEncMap).getD (.map fun _ => .missing))
  return { tp := ← getStr j "tp", isNone := (getBool j "none").toOption.getD false, text := ← optOf j "text" seqOf,
           buffer := ← optOf j "buf" (pyOf seqOf), index := ← optOf j "index" (pyOf (·.getInt?)),
           truth := (← optOf j "truth" (pyOf (·.getBool?))).getD (.ok true), decMap := dm, encMap := em }
def envOf (j : Json) : Except String Env := do
  let ds ← optOf j "dscript" fun v => do (← v.getArr?).toList.mapM getDecResp
  let es ← optOf j "escript" fun v => do (← v.getArr?).toList.mapM getEncResp
  let names ← getNames j
  return { dec := fun t => if t = lit "uo_cb" then ds.map scriptDec else none, enc := fun t => if t = lit "uo_cb" then es.map scriptEnc else none,
           code := fun n => names.lookup n, name := ← getCodeNames j, warn := (getBool j "warn").toOption.getD false }

def valO : Codecs.Val → O
  | .str s => { tp := "str", text := some s }
  | .bytes b => { tp := "bytes", buffer := some (.ok b) }
  | v => { tp := v.tpName }
/-- The search path: one function that knows "utf-8", whose coders are the wrappers themselves as `encodings.utf_8`
calls them, and "uowrap", whose coders tell what they got. -/
def world : Codecs.World where
  call f a := ([], match f, a with
    | .obj 1 _, [.str t] =>
      if t = lit "utf-8" then .ok (.tuple 100 [.obj 2 "f", .obj 3 "f", .none, .none] false)
      else if t = lit "uowrap" then .ok (.tuple 101 [.obj 4 "f", .obj 4 "f", .none, .none] true)
      else .ok .none
    | .obj 2 _, o :: r => match utf8Enc {} 400 (valO o :: r.map valO) with
      | .error e => .error e
      | .ok (b, n) => .ok (.tuple 102 [.bytes b, .int n] true)
    | .obj 3 _, o :: r => match utf8Dec {} 400 [valO o, (r.head?.map valO).getD { tp := "str", text := some (lit "strict") }, { tp := "bool" }] with
      | .error e => .error e
      | .ok (t, n) => .ok (.tuple 103 [.str t, .int n] true)
    | .obj 4 _, _ :: r => .ok (.tuple 104 [match r with | [.str t] => .str (lit "errors " ++ t) | _ => .str (lit "alone"), .int 0] true)
    | _, _ => .error (.typeError "world"))
  getattr _ _ := .ok none
  truth _ := .ok true
  callable _ := true

def triple (r : Str × Nat × Int) : Json := Json.arr #[toJson r.1, toJson r.2.1, toJson r.2.2]
def pairs : List (String × Fn (Str × Nat)) := [("utf_7_decode", utf7Dec), ("utf_8_decode", utf8Dec), ("utf_16_decode", utf16Dec), ("utf_16_le_decode", utf16LeDec),
  ("utf_16_be_decode", utf16BeDec), ("utf_32_decode", utf32Dec), ("utf_32_le_decode", utf32LeDec), ("utf_32_be_decode", utf32BeDec), ("unicode_escape_decode", uniEscDec),
  ("raw_unicode_escape_decode", rawEscDec), ("latin_1_decode", latin1Dec), ("ascii_decode", asciiDec), ("charmap_decode", charmapDec), ("readbuffer_encode", readbufferEnc),
  ("utf_7_encode", utf7Enc), ("utf_8_encode", utf8Enc), ("utf_16_encode", utf16Enc), ("utf_16_le_encode", utf16LeEnc), ("utf_16_be_encode", utf16BeEnc),
  ("utf_32_encode", utf32Enc), ("utf_32_le_encode", utf32LeEnc), ("utf_32_be_encode", utf32BeEnc), ("unicode_escape_encode", uniEscEnc),
  ("raw_unicode_escape_encode", rawEscEnc), ("latin_1_encode", latin1Enc), ("ascii_encode", asciiEnc), ("charmap_encode", charmapEnc)]
def run (fn : String) (j : Json) : Except String Json := do
  let args ← (← (← field j "args").getArr?).toList.mapM fun v => match v with | .null => return none | v => return some (← objOf v)
  let a := args.filterMap id
  let E ← envOf j
  match pairs.lookup fn with
  | some f => return encPy encPair (f E 600 a)
  | none => match fn, args with
    | "utf_16_ex_decode", _ => return encPy triple (utf16ExDec E 600 a)
    | "utf_32_ex_decode", _ => return encPy triple (utf32ExDec E 600 a)
    | "charmap_build", [some o] => return encPy (fun m => match m with
        | .dict d => Json.arr (d.map fun e => Json.arr #[toJson e.1, toJson e.2]).toArray
        | .trie t => toJson (encodingMapSize t)) (charmapBuild o)
    | fn, [c, e] =>
      let obj : Codecs.Val ← match ← optOf j "ostr" seqOf with | some t => pure (.str t) | none => pure (.bytes (← getSeq j "obytes"))
      let r := (if fn = "encode" then encode else decode) world { path := [.obj 1 "f"], cache := [], errors := [] } obj c e
      return match r.2 with
        | .ok v => Json.mkObj [("ok", CodecsDiff.encVal v)]
        | .error ⟨e, notes⟩ => Json.mkObj [("exc", toJson e.className), ("msg", toJson (e.message ++ String.join (notes.map ("|" ++ ·))))]
    | _, _ => throw s!"bad wrap {fn}"
def handler : PyLean.Diff.Handler := fun fn j => if fn.startsWith "wrap_" then some (run (fn.drop 5).toString j) else none

end PyLean.UnicodeObj.Wrap.Diff
