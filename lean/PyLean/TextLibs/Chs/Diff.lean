import PyLean.TextLibs.Chs.Tables
import PyLean.TextLibs.Chs.Plain
import PyLean.UnicodeObj.CodecsWrapDiff

/-! Difftest handler for the table encodings (`chs.`); difftest/textlibs_charsets.py. -/

namespace PyLean.TextLibs.Chs.Diff

open Lean PyLean PyLean.Diff PyLean.UnicodeObj PyLean.UnicodeObj.Wrap PyLean.UnicodeObj.Wrap.Diff PyLean.UnicodeObj.CodecDiff

def told (r : Py (Str × Nat)) : Json := match r with
  | .ok (t, _) => toJson t
  | .error e => toJson (e.className ++ ": " ++ e.message)
def sweep (f : File) : Json :=
  let bytes := (List.range 256).map fun b => told (decode f {} 9 {tp := ""} (bytesO [b]) none)
  let m := f.encMap
  let chars := (List.range 0x110000).filterMap fun c => match charmapencodeOutput m c with | .ok (some b) => some (c :: b) | _ => none
  Json.mkObj [("dec", toJson bytes), ("enc", toJson chars)]
def run (fn : String) (j : Json) : Except String Json := do
  let some f := tables.lookup (← getStr j "file") | throw "no such file"
  if fn == "chs.sweep" then return Json.mkObj [("ok", sweep f)]
  let E ← envOf j
  let n := 600
  let input ← objOf (← field j "input")
  let errors ← optOf j "errors" objOf
  let self : Inc := { cls := (getStr j "cls").toOption.getD "", errors := errors }
  let none_ : O := { tp := "NoneType", isNone := true }
  match fn with
  | "chs.encode" => return encPy encPair (encode f E n none_ input errors)
  | "chs.decode" => return encPy encPair (decode f E n none_ input errors)
  | "chs.incEncode" => return encPy toJson (incEncode f E n self input none)
  | "chs.incDecode" => return encPy toJson (incDecode f E n self input none)
  | _ => throw s!"unknown fn {fn}"

def codecs : List (String × Codec) := [("ascii", asciiC), ("latin_1", latin1C), ("utf_7", utf7C), ("utf_8", utf8C), ("utf_16_le", utf16C true), ("utf_16_be", utf16C false), ("utf_32_le", utf32C true), ("utf_32_be", utf32C false),
  ("raw_unicode_escape", rawC), ("unicode_escape", uniC)]
/-- The codecs without a table (`chp.`); difftest/textlibs_plaincodecs.py. -/
def runPlain (fn : String) (j : Json) : Except String Json := do
  let some C := codecs.lookup (← getStr j "file") | throw "no such file"
  let E ← envOf j
  let n := 600
  let input ← objOf (← field j "input")
  let errors ← optOf j "errors" objOf
  let self : Inc := { cls := (getStr j "cls").toOption.getD "", errors := errors }
  match fn, errors with
  | "chp.decode", _ => return encPy encPair (plDecode C E n input errors)
  | "chp.incEncode", _ => return encPy toJson (plEncode C E n self input none)
  | "chp.incDecode", _ => return encPy toJson (plIncDecode C E n self input none)
  | "chp.buffer", some e => return encPy encPair (plBuffer C E n self input e (← objOf (← field j "final")))
  | "chp.reader", _ => return encPy encPair (plReader C E n self input errors)
  | _, _ => throw s!"unknown fn {fn}"

end PyLean.TextLibs.Chs.Diff
