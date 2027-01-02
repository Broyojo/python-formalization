import PyLean.TextLibs.Chs.Table2
import PyLean.TextLibs.Chs.Table7
import PyLean.TextLibs.Chs.Table10
import PyLean.TextLibs.Zco.WrongZco2

/-! Wrong functions that the laws of the table encodings refuse. -/

namespace PyLean.TextLibs.Chs

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.Wrap

deriving instance DecidableEq for Except

def EncLaw (f : File) (g : Env → Nat → O → Option O → Py (Bytes × Nat)) : Prop := ∀ E n input errors, 0 < n → EncodeAt f.dec E n input errors (g E n input errors)
def DecLaw (f : File) (g : Env → Nat → O → Option O → Py (Str × Nat)) : Prop := ∀ E n input errors, (∀ data, input.buffer = some (.ok data) → data.length < n) → DecodeAt f.dec E n input errors (g E n input errors)
def IncEncLaw (f : File) (g : Env → Nat → Inc → O → Py Bytes) : Prop := ∀ E n self input, 0 < n → IncEncodeAt f.dec E n self input (g E n self input)
def IncDecLaw (f : File) (g : Env → Nat → Inc → O → Py Str) : Prop := ∀ E n self input, (∀ data, input.buffer = some (.ok data) → data.length < n) → IncDecodeAt f.dec E n self input (g E n self input)
variable {f : File} {b : List Nat} {h : List (Nat × Nat)}
theorem noEnc {g} (r : Row f b h) (i : O) (e : Option O) (w : g {} 9 i e ≠ encode f {} 9 i i e) : ¬EncLaw f g :=
  fun l => w ((r.1.encode {} 9 i i e _ (by decide)).1 (l {} 9 i e (by decide)))
theorem noDec {g} (r : Row f b h) (d : Bytes) (e : Option O) (hd : d.length < 9) (w : g {} 9 (bytesO d) e ≠ decode f {} 9 (bytesO d) (bytesO d) e) : ¬DecLaw f g :=
  have q : ∀ data, (bytesO d).buffer = some (.ok data) → data.length < 9 := fun _ x => by cases x; exact hd
  fun l => w ((r.1.decode {} 9 _ _ e _ q).1 (l {} 9 _ e q))
theorem noIncEnc {g} (r : Row f b h) (s : Inc) (i : O) (w : g {} 9 s i ≠ incEncode f {} 9 s i none) : ¬IncEncLaw f g :=
  fun l => w ((r.1.incEncode {} 9 s i none _ (by decide)).1 (l {} 9 s i (by decide)))
theorem noIncDec {g} (r : Row f b h) (s : Inc) (d : Bytes) (hd : d.length < 9) (w : g {} 9 s (bytesO d) ≠ incDecode f {} 9 s (bytesO d) none) : ¬IncDecLaw f g :=
  have q : ∀ data, (bytesO d).buffer = some (.ok data) → data.length < 9 := fun _ x => by cases x; exact hd
  fun l => w ((r.1.incDecode {} 9 s _ none _ q).1 (l {} 9 s _ q))

/-- The exception names the codec of the file. -/
theorem encode_wrong1 : ¬EncLaw cp1252 (fun E n i e => match encode cp1252 E n i i e, i.text with
    | .error (.named "UnicodeEncodeError" _), some s => .error (encodeError "cp1252" s 0 1 "character maps to <undefined>") | r, _ => r) :=
  noEnc cp1252_row (textO [0x100]) none (by decide +kernel)
/-- Of two bytes for a character the first counts. -/
theorem encode_wrong2 : ¬EncLaw mac_arabic (fun E n i e => encode { mac_arabic with enc := mac_arabic.enc.map List.reverse } E n i i e) :=
  noEnc mac_arabic_row (textO [0x20]) none (by decide +kernel)
/-- Each character without a byte is an error of its own. -/
theorem encode_wrong3 : ¬EncLaw cp1252 (fun E n i e => match i.text with
    | some s => (match s.findIdx? fun c => (byteOf cp1252.dec c).isNone with
      | some p => .error (encodeError "charmap" s p (p + 1) "character maps to <undefined>") | none => encode cp1252 E n i i e)
    | none => encode cp1252 E n i i e) :=
  noEnc cp1252_row (textO [0x100, 0x101]) none (by decide +kernel)
/-- The number is that of the bytes. -/
theorem encode_wrong4 : ¬EncLaw cp1252 (fun E n i e => (encode cp1252 E n i i e).map fun r => (r.1, r.1.length)) :=
  noEnc cp1252_row (textO [0x100]) (some (textO (lit "ignore"))) (by decide +kernel)
/-- errors is not given on. -/
theorem encode_wrong5 : ¬EncLaw cp1252 (fun E n i _ => encode cp1252 E n i i none) :=
  noEnc cp1252_row (textO [0x100]) (some (textO (lit "ignore"))) (by decide +kernel)
/-- The table is that of a neighbour. -/
theorem encode_wrong6 : ¬EncLaw cp1252 (fun E n i e => encode cp1254 E n i i e) :=
  noEnc cp1252_row (textO [0xf0]) none (by decide +kernel)

/-- A byte without a character gives U+FFFE. -/
theorem decode_wrong1 : ¬DecLaw cp1252 (fun _ _ i _ => match i.buffer with
    | some (.ok d) => .ok (d.map fun b => cp1252.dec.getD b 0, d.length) | some (.error e) => .error e | none => .error .stopIteration) :=
  noDec cp1252_row [0x81] none (by decide) (by decide +kernel)
theorem decode_wrong2 : ¬DecLaw cp1252 (fun E n i e => match decode cp1252 E n i i e, i.buffer with
    | .error (.named "UnicodeDecodeError" _), some (.ok d) => .error (decodeError "cp1252" d 0 1 "character maps to <undefined>") | r, _ => r) :=
  noDec cp1252_row [0x81] none (by decide) (by decide +kernel)
theorem decode_wrong3 : ¬DecLaw cp1252 (fun E n i _ => decode cp1252 E n i i none) :=
  noDec cp1252_row [0x81] (some (textO (lit "replace"))) (by decide) (by decide +kernel)
/-- The number is that of the characters. -/
theorem decode_wrong4 : ¬DecLaw cp1252 (fun E n i e => (decode cp1252 E n i i e).map fun r => (r.1, r.1.length)) :=
  noDec cp1252_row [0x81] (some (textO (lit "ignore"))) (by decide) (by decide +kernel)
theorem decode_wrong5 : ¬DecLaw cp1252 (fun E n i e => decode cp1254 E n i i e) :=
  noDec cp1252_row [0xf0] none (by decide) (by decide +kernel)

/-- errors of self is not looked at. -/
theorem incEncode_wrong1 : ¬IncEncLaw cp1252 (fun E n _ i => (encode cp1252 E n i i none).map (·.1)) :=
  noIncEnc cp1252_row { errors := some (textO (lit "ignore")) } (textO [0x100]) (by decide +kernel)
/-- Without the attribute it is 'strict'. -/
theorem incEncode_wrong2 : ¬IncEncLaw cp1252 (fun E n s i => (encode cp1252 E n i i s.errors).map (·.1)) :=
  noIncEnc cp1252_row { errors := none } (textO [0x41]) (by decide +kernel)
/-- input is looked at before self.errors. -/
theorem incEncode_wrong3 : ¬IncEncLaw cp1252 (fun E n s i => if i.text.isNone then (encode cp1252 E n i i none).map (·.1) else incEncode cp1252 E n s i none) :=
  noIncEnc cp1252_row { errors := none } (bytesO []) (by decide +kernel)
theorem incEncode_wrong4 : ¬IncEncLaw cp1252 (fun E n s i => incEncode cp1254 E n s i none) :=
  noIncEnc cp1252_row { errors := some (textO (lit "strict")) } (textO [0xf0]) (by decide +kernel)
theorem incDecode_wrong1 : ¬IncDecLaw cp1252 (fun E n _ i => (decode cp1252 E n i i none).map (·.1)) :=
  noIncDec cp1252_row { errors := some (textO (lit "ignore")) } [0x81] (by decide) (by decide +kernel)
theorem incDecode_wrong2 : ¬IncDecLaw cp1252 (fun E n s i => (decode cp1252 E n i i s.errors).map (·.1)) :=
  noIncDec cp1252_row { errors := none } [0x41] (by decide) (by decide +kernel)
/-- A byte without a character at the end is kept back, as if final were looked at. -/
theorem incDecode_wrong3 : ¬IncDecLaw cp1252 (fun E n s i => match incDecode cp1252 E n s i none with | .error (.named "UnicodeDecodeError" _) => .ok [] | r => r) :=
  noIncDec cp1252_row { errors := some (textO (lit "strict")) } [0x81] (by decide) (by decide +kernel)
theorem incDecode_wrong4 : ¬IncDecLaw cp1252 (fun E n s i => incDecode cp1254 E n s i none) :=
  noIncDec cp1252_row { errors := some (textO (lit "strict")) } [0xf0] (by decide) (by decide +kernel)

end PyLean.TextLibs.Chs

namespace PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio

open PyLean PyLean.CoreLibs.Cli Pr
open PyLean.TextLibs.Bd (T)

theorem chsPair_wrong1 : ¬Law (ChsPair true "cp1252") (fun a => chsPair true "cp1254" a) := refutedBy chsPair_iff () zcW
/-- Both methods are those of one object. -/
theorem chsPair_wrong2 : ¬Law (ChsPair true "cp1252") (fun a => hear "Codec" (o 50) (chsPair true "cp1252" a)) := refutedBy chsPair_iff () zcW
theorem chsPair_wrong3 : ¬Law (ChsPair true "cp1252") (fun a => argK "codecs.CodecInfo" (·.take 6) (chsPair true "cp1252" a)) := refutedBy chsPair_iff () zcW
theorem chsPair_wrong4 : ¬Law (ChsPair true "cp1252") (fun a => andV .none (chsPair true "cp1252" a)) := refutedBy chsPair_iff () zcW
/-- The writer is named before the reader. -/
theorem chsPair_wrong5 : ¬Law (ChsPair true "cp1252") (fun a => chsPair false "cp1252" a) := refutedBy chsPair_iff () zcW
theorem chsPlain_wrong1 : ¬Law (ChsPlain true "utf-8" "encode" "decode") (fun a => chsPlain true "utf-7" "encode" "decode" a) := refutedBy chsPlain_iff () zcW
theorem chsPlain_wrong2 : ¬Law (ChsPlain true "utf-8" "encode" "decode") (fun a => chsPlain true "utf-8" "decode" "encode" a) := refutedBy chsPlain_iff () zcW
theorem chsPlain_wrong3 : ¬Law (ChsPlain true "utf-8" "encode" "decode") (fun a => argK "codecs.CodecInfo" (·.take 6) (chsPlain true "utf-8" "encode" "decode" a)) := refutedBy chsPlain_iff () zcW
theorem chsPlain_wrong4 : ¬Law (ChsPlain true "utf-8" "encode" "decode") (fun a => andV .none (chsPlain true "utf-8" "encode" "decode" a)) := refutedBy chsPlain_iff () zcW

end PyLean.TextLibs.Pdb.Out.Dt.Ut.Sl.Sk.Wh.Mf.Mu.Mq.Cp.Cn.Sy.Aio
