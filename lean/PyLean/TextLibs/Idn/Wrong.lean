import PyLean.TextLibs.Idn.Codec
import PyLean.TextLibs.Spr.Wrong

/-! Lib/encodings/idna.py: wrong functions that the laws refuse -/

namespace PyLean.TextLibs.Idn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pun (Ex Res Er raiseD toAscii asciiR codecDecode Law)
open PyLean.TextLibs.Spr (Ucd wrongU)

/-- A database in which Hebrew letters are written from the right, and U+E000 is for private use. NFKC changes nothing but "ab". -/
def uI : Ucd := ⟨fun c => cs (if c = 0xE000 then "Co" else "Ll"), fun c => cs (if 0x5D0 ≤ c ∧ c ≤ 0x5EA then "R" else if c = 0x31 then "EN" else "L"), fun t => if t = [0x61, 0x62] then [0x63] else t⟩
/-- The place and the object of an exception are changed. -/
def moved (f : List Nat → List Nat) (g : Int → Int) : Ex → Ex
  | .enc n o i j r => .enc n (f o) (g i) (g j) r
  | .dec n o i j r q => .dec n (f o) (g i) (g j) r q
  | e => e
def strictE : Er := .str (cs "strict")
def onErr {α : Type} (f : Ex → Ex) : Res α → Res α
  | .error e => .error (f e)
  | r => r

/-- No character is prohibited. -/
theorem nameprep_wrong1 : ¬∀ u, Law (NameprepAt u) (fun a => .ok (prepared u a)) := wrongU (q := fun u a => .ok (prepared u a)) nameprep_law uI [0xE000] (by decide +kernel)
/-- The exception has the label that was given, and not the mapped one. -/
theorem nameprep_wrong2 : ¬∀ u, Law (NameprepAt u) (fun a => onErr (moved (fun _ => a) id) (nameprep u a)) := wrongU (q := fun u a => onErr (moved (fun _ => a) id) (nameprep u a)) nameprep_law uI [0xAD, 0xE000] (by decide +kernel)
/-- The last character is not tested. -/
theorem nameprep_wrong3 : ¬∀ u, Law (NameprepAt u) (fun a => match nameprep u a with | .error (.enc n o (.ofNat (i + 1)) j r) => if r = cs "Violation of BIDI requirement 3" then .ok o else .error (.enc n o (.ofNat (i + 1)) j r) | r => r) := wrongU (q := fun u a => match nameprep u a with | .error (.enc n o (.ofNat (i + 1)) j r) => if r = cs "Violation of BIDI requirement 3" then .ok o else .error (.enc n o (.ofNat (i + 1)) j r) | r => r) nameprep_law uI [0x5D0, 0x31] (by decide +kernel)
/-- Letters of both directions are taken. -/
theorem nameprep_wrong4 : ¬∀ u, Law (NameprepAt u) (fun a => match nameprep u a with | .error (.enc n o i j r) => if r = cs "Violation of BIDI requirement 2" then .ok o else .error (.enc n o i j r) | r => r) := wrongU (q := fun u a => match nameprep u a with | .error (.enc n o i j r) => if r = cs "Violation of BIDI requirement 2" then .ok o else .error (.enc n o i j r) | r => r) nameprep_law uI [0x5D0, 97, 0x5D0] (by decide +kernel)
/-- NFKC of the whole is not made. -/
theorem nameprep_wrong5 : ¬∀ u, Law (NameprepAt u) (fun a => .ok ((a.filter fun c => decide ¬Gone c).flatMap fun c => Spr.b2 u (Spr.b3 c))) := wrongU (q := fun u a => .ok ((a.filter fun c => decide ¬Gone c).flatMap fun c => Spr.b2 u (Spr.b3 c))) nameprep_law uI [97, 98] (by decide +kernel)
/-- A label of ASCII is prepared too. -/
theorem toASCII_wrong1 : ¬∀ u, Law (LabelAt u) (fun a => do steps (← nameprep u a)) := wrongU (q := fun u a => do steps (← nameprep u a)) toASCII_law uI [65] (by decide +kernel)
/-- 64 characters are not too many. -/
theorem toASCII_wrong2 : ¬∀ u, Law (LabelAt u) (fun a => if a = List.replicate 64 97 then .ok a else toASCII u a) := wrongU (q := fun u a => if a = List.replicate 64 97 then .ok a else toASCII u a) toASCII_law uI (List.replicate 64 97) (by decide +kernel)
/-- An empty label is taken. -/
theorem toASCII_wrong3 : ¬∀ u, Law (LabelAt u) (fun a => if a = [] then .ok [] else toASCII u a) := wrongU (q := fun u a => if a = [] then .ok [] else toASCII u a) toASCII_law uI [] (by decide +kernel)
/-- The prefix xn-- is not looked for. -/
theorem toASCII_wrong4 : ¬∀ u, Law (LabelAt u) (fun a => do let m ← nameprep u a; let p ← Pun.encodeT m; return xn ++ p) := wrongU (q := fun u a => do let m ← nameprep u a; let p ← Pun.encodeT m; return xn ++ p) toASCII_law uI (cs "xn--ü") (by decide +kernel)
/-- The prefix is not written. -/
theorem toASCII_wrong5 : ¬∀ u, Law (LabelAt u) (fun a => (toASCII u a).map fun b => b.drop 4) := wrongU (q := fun u a => (toASCII u a).map fun b => b.drop 4) toASCII_law uI (cs "ü") (by decide +kernel)
/-- What was decoded is not encoded again. -/
theorem toUnicode_wrong1 : ¬∀ u, Law (UnicodeAt u) (fun a => match a with | .bytes b => if (Spr.lowerB b).take 4 = xn then (codecDecode (.bytes (b.drop 4)) none).map (·.1) else .ok b | a => toUnicode u a) := wrongU (q := fun u a => match a with | .bytes b => if (Spr.lowerB b).take 4 = xn then (codecDecode (.bytes (b.drop 4)) none).map (·.1) else .ok b | a => toUnicode u a) toUnicode_law uI (.bytes (cs "xn--a-")) (by decide +kernel)
/-- A prefix in capitals is none. -/
theorem toUnicode_wrong2 : ¬∀ u, Law (UnicodeAt u) (fun a => match a with | .bytes b => if b.take 4 = xn then toUnicode u a else .ok b | a => toUnicode u a) := wrongU (q := fun u a => match a with | .bytes b => if b.take 4 = xn then toUnicode u a else .ok b | a => toUnicode u a) toUnicode_law uI (.bytes (cs "XN--TDA")) (by decide +kernel)
/-- The place is counted from behind the prefix. -/
theorem toUnicode_wrong3 : ¬∀ u, Law (UnicodeAt u) (fun a => onErr (moved id (· - 4)) (toUnicode u a)) := wrongU (q := fun u a => onErr (moved id (· - 4)) (toUnicode u a)) toUnicode_law uI (.bytes (cs "xn--!")) (by decide +kernel)
/-- The prefix is taken away from the object too. -/
theorem toUnicode_wrong4 : ¬∀ u, Law (UnicodeAt u) (fun a => onErr (moved (·.drop 4) id) (toUnicode u a)) := wrongU (q := fun u a => onErr (moved (·.drop 4) id) (toUnicode u a)) toUnicode_law uI (.bytes (cs "xn--!")) (by decide +kernel)
/-- A label of 1025 characters is taken. -/
theorem toUnicode_wrong5 : ¬∀ u, Law (UnicodeAt u) (fun a => match a with | .bytes b => .ok b | a => toUnicode u a) := wrongU (q := fun u a => match a with | .bytes b => .ok b | a => toUnicode u a) toUnicode_law uI (.bytes (List.replicate 1025 97)) (by decide +kernel)
/-- errors is not looked at. -/
theorem encode_wrong1 : ¬∀ u, Law (EncodeAt u) (fun a => encode u a.1 none) := wrongU (q := fun u a => encode u a.1 none) encode_law uI (.str [97], some (.str (cs "ignore"))) (by decide +kernel)
/-- errors left out is no 'strict'. -/
theorem encode_wrong2 : ¬∀ u, Law (EncodeAt u) (fun a => encode u a.1 (some (a.2.getD (.other (cs "None"))))) := wrongU (q := fun u a => encode u a.1 (some (a.2.getD (.other (cs "None"))))) encode_law uI (.str [97], none) (by decide +kernel)
/-- The dot at the end is lost. -/
theorem encode_wrong3 : ¬∀ u, Law (EncodeAt u) (fun a => (encode u a.1 a.2).map fun p => (if p.1.getLast? = some 46 then p.1.dropLast else p.1, p.2)) := wrongU (q := fun u a => (encode u a.1 a.2).map fun p => (if p.1.getLast? = some 46 then p.1.dropLast else p.1, p.2)) encode_law uI (.str (cs "ü."), none) (by decide +kernel)
/-- The number is that of the bytes. -/
theorem encode_wrong4 : ¬∀ u, Law (EncodeAt u) (fun a => (encode u a.1 a.2).map fun p => (p.1, p.1.length)) := wrongU (q := fun u a => (encode u a.1 a.2).map fun p => (p.1, p.1.length)) encode_law uI (.str (cs "ü"), none) (by decide +kernel)
/-- The dots before a label are not counted. -/
theorem encode_wrong5 : ¬∀ u, Law (EncodeAt u) (fun a => onErr (moved id (· - 1)) (encode u a.1 a.2)) := wrongU (q := fun u a => onErr (moved id (· - 1)) (encode u a.1 a.2)) encode_law uI (.str (cs "a..b"), none) (by decide +kernel)
/-- Bytes are taken. -/
theorem encode_wrong6 : ¬∀ u, Law (EncodeAt u) (fun a => match a.1 with | .bytes _ b => encode u (.str b) a.2 | i => encode u i a.2) := wrongU (q := fun u a => match a.1 with | .bytes _ b => encode u (.str b) a.2 | i => encode u i a.2) encode_law uI (.bytes false [97], none) (by decide +kernel)
/-- An mmap is no buffer. -/
theorem decode_wrong6 : ¬∀ u, Law (DecodeAt u) (fun a => match a.1 with | .mmap _ => decode u (.other (cs "mmap.mmap") true) a.2 | i => decode u i a.2) := wrongU (q := fun u a => match a.1 with | .mmap _ => decode u (.other (cs "mmap.mmap") true) a.2 | i => decode u i a.2) decode_law uI (.mmap (some [97]), none) (by decide +kernel)
/-- The number is the length of the array. -/
theorem decode_wrong7 : ¬∀ u, Law (DecodeAt u) (fun a => match a.1 with | .array _ n => (decode u a.1 a.2).map fun p => (p.1, n) | i => decode u i a.2) := wrongU (q := fun u a => match a.1 with | .array _ n => (decode u a.1 a.2).map fun p => (p.1, n) | i => decode u i a.2) decode_law uI (.array [97, 98] 1, none) (by decide +kernel)
/-- A text is taken. -/
theorem decode_wrong1 : ¬∀ u, Law (DecodeAt u) (fun a => match a.1 with | .str t => decode u (.bytes false t) a.2 | i => decode u i a.2) := wrongU (q := fun u a => match a.1 with | .str t => decode u (.bytes false t) a.2 | i => decode u i a.2) decode_law uI (.str [97], none) (by decide +kernel)
/-- The number is that of the characters. -/
theorem decode_wrong2 : ¬∀ u, Law (DecodeAt u) (fun a => (decode u a.1 a.2).map fun p => (p.1, p.1.length)) := wrongU (q := fun u a => (decode u a.1 a.2).map fun p => (p.1, p.1.length)) decode_law uI (.bytes false (cs "xn--tda"), none) (by decide +kernel)
/-- The prefix is looked for in small letters only. -/
theorem decode_wrong3 : ¬∀ u, Law (DecodeAt u) (fun a => match a.1 with | .bytes _ b => if holds b then decode u a.1 a.2 else .ok (b, b.length) | i => decode u i a.2) := wrongU (q := fun u a => match a.1 with | .bytes _ b => if holds b then decode u a.1 a.2 else .ok (b, b.length) | i => decode u i a.2) decode_law uI (.bytes false (cs "a.XN--TDA"), none) (by decide +kernel)
/-- The exception is that of encoding. -/
theorem decode_wrong4 : ¬∀ u, Law (DecodeAt u) (fun a => match decode u a.1 a.2 with | .error (.dec n o i j r _) => .error (.enc n o i j r) | r => r) := wrongU (q := fun u a => match decode u a.1 a.2 with | .error (.dec n o i j r _) => .error (.enc n o i j r) | r => r) decode_law uI (.bytes false (cs "a.xn--!"), none) (by decide +kernel)
/-- The dots before a label are not counted. -/
theorem decode_wrong5 : ¬∀ u, Law (DecodeAt u) (fun a => onErr (moved id (· - 1)) (decode u a.1 a.2)) := wrongU (q := fun u a => onErr (moved id (· - 1)) (decode u a.1 a.2)) decode_law uI (.bytes false (cs "a.xn--!"), none) (by decide +kernel)
/-- final is not looked at: nothing is kept. -/
theorem bufferEncode_wrong1 : ¬∀ u, Law (BufferEncodeAt u) (fun a => bufferEncode u a.1 a.2.1 true) := wrongU (q := fun u a => bufferEncode u a.1 a.2.1 true) bufferEncode_law uI ([97], strictE, false) (by decide +kernel)
/-- The last label is always kept. -/
theorem bufferEncode_wrong2 : ¬∀ u, Law (BufferEncodeAt u) (fun a => bufferEncode u a.1 a.2.1 false) := wrongU (q := fun u a => bufferEncode u a.1 a.2.1 false) bufferEncode_law uI ([97], strictE, true) (by decide +kernel)
/-- The dot is not counted. -/
theorem bufferEncode_wrong3 : ¬∀ u, Law (BufferEncodeAt u) (fun a => (bufferEncode u a.1 a.2.1 a.2.2).map fun p => (p.1, p.2 - 1)) := wrongU (q := fun u a => (bufferEncode u a.1 a.2.1 a.2.2).map fun p => (p.1, p.2 - 1)) bufferEncode_law uI ([97, 46, 98], strictE, false) (by decide +kernel)
/-- An empty label before another one is taken. -/
theorem bufferEncode_wrong4 : ¬∀ u, Law (BufferEncodeAt u) (fun a => match a.1 with | 46 :: t => (bufferEncode u t a.2.1 a.2.2).map fun p => (46 :: p.1, p.2 + 1) | _ => bufferEncode u a.1 a.2.1 a.2.2) := wrongU (q := fun u a => match a.1 with | 46 :: t => (bufferEncode u t a.2.1 a.2.2).map fun p => (46 :: p.1, p.2 + 1) | _ => bufferEncode u a.1 a.2.1 a.2.2) bufferEncode_law uI ([46, 97, 46], strictE, false) (by decide +kernel)
/-- Codec.decode() gives the place. -/
theorem bufferDecode_wrong1 : ¬∀ u, Law (BufferDecodeAt u) (fun a => match a.1 with | .bytes b => decode u (.bytes false b) (some a.2.1) | _ => bufferDecode u a.1 a.2.1 a.2.2) := wrongU (q := fun u a => match a.1 with | .bytes b => decode u (.bytes false b) (some a.2.1) | _ => bufferDecode u a.1 a.2.1 a.2.2) bufferDecode_law uI (.bytes (cs "a.xn--!"), strictE, true) (by decide +kernel)
/-- Empty labels at the beginning are counted. -/
theorem bufferDecode_wrong2 : ¬∀ u, Law (BufferDecodeAt u) (fun a => match a.1 with | .bytes b => decode u (.bytes false b) (some a.2.1) | _ => bufferDecode u a.1 a.2.1 a.2.2) := wrongU (q := fun u a => match a.1 with | .bytes b => decode u (.bytes false b) (some a.2.1) | _ => bufferDecode u a.1 a.2.1 a.2.2) bufferDecode_law uI (.bytes (cs ".a"), strictE, true) (by decide +kernel)
/-- final is not looked at: nothing is kept. -/
theorem bufferDecode_wrong3 : ¬∀ u, Law (BufferDecodeAt u) (fun a => bufferDecode u a.1 a.2.1 true) := wrongU (q := fun u a => bufferDecode u a.1 a.2.1 true) bufferDecode_law uI (.bytes [97], strictE, false) (by decide +kernel)
/-- The last label is always kept. -/
theorem bufferDecode_wrong4 : ¬∀ u, Law (BufferDecodeAt u) (fun a => bufferDecode u a.1 a.2.1 false) := wrongU (q := fun u a => bufferDecode u a.1 a.2.1 false) bufferDecode_law uI (.bytes [97], strictE, true) (by decide +kernel)
/-- A text is split at the full stop only. -/
theorem bufferDecode_wrong5 : ¬∀ u, Law (BufferDecodeAt u) (fun a => match a.1 with | .str t => if t.contains 0x3002 then .ok (t, t.length) else bufferDecode u a.1 a.2.1 a.2.2 | _ => bufferDecode u a.1 a.2.1 a.2.2) := wrongU (q := fun u a => match a.1 with | .str t => if t.contains 0x3002 then .ok (t, t.length) else bufferDecode u a.1 a.2.1 a.2.2 | _ => bufferDecode u a.1 a.2.1 a.2.2) bufferDecode_law uI (.str [97, 0x3002], strictE, true) (by decide +kernel)

end PyLean.TextLibs.Idn
