import PyLean.TextLibs.Spr.Model
import PyLean.TextLibs.ReApi
import PyLean.UnicodeObj.Repr

/-! Lib/encodings/idna.py. The Unicode database 3.2.0 is a parameter, as in Spr/Model.lean, and the codec punycode is that of Pun/Model.lean. -/

namespace PyLean.TextLibs.Idn

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pun (Ex Res Er raiseD toAscii asciiR typeE released cut encodeT codecDecode)
open PyLean.TextLibs.Spr (Ucd)

def idna : T := cs "idna"
def xn : T := cs "xn--"

/-! ### nameprep(), ToASCII() and ToUnicode() (:14-174) -/
/-- What the functions in_table_...() answer for a character, for which none of them fails -/
def yes : Res Bool → Bool
  | .ok b => b
  | .error _ => false
/-- The characters that are prohibited (:31-39) -/
def bad (u : Ucd) (c : Nat) : Bool :=
  yes (Spr.inC12 u (.chr c)) || yes (Spr.inC22 u (.chr c)) || yes (Spr.inC3 u (.chr c)) || yes (Spr.inC4 (.chr c)) || yes (Spr.inC5 u (.chr c)) ||
  yes (Spr.inC6 (.chr c)) || yes (Spr.inC7 (.chr c)) || yes (Spr.inC8 (.chr c)) || yes (Spr.inC9 (.chr c))
/-- The loop `for c in label` of the mapping (:16-22) -/
def mapL (u : Ucd) : T → List T → List T
  | [], r => r
  | c :: l, r => if yes (Spr.inB1 (.chr c)) then mapL u l r else mapL u l (r ++ [Spr.b2 u (Spr.b3 c)])
/-- The first member for which p holds, with its place, counted from i -/
def first (p : Nat → Bool) : T → Nat → Option (Nat × Nat)
  | [], _ => none
  | c :: l, i => if p c then some (i, c) else first p l (i + 1)
def encE (label : T) (i j : Int) (r : T) : Ex := .enc idna label i j r
def nameprep (u : Ucd) (label : T) : Res T :=
  let label := u.nfkc (mapL u label []).flatten
  match first (bad u) label 0 with
  | some (i, c) => .error (encE label i (i + 1) (cs "Invalid character " ++ UnicodeObj.unicodeRepr [c]))
  | none =>
    let ral := label.map fun c => yes (Spr.inD1 u (.chr c))
    if ral.any id then
      match first (fun c => yes (Spr.inD2 u (.chr c))) label 0 with
      | some (i, _) => .error (encE label i (i + 1) (cs "Violation of BIDI requirement 2"))
      | none =>
        if ral.head? ≠ some true then .error (encE label 0 1 (cs "Violation of BIDI requirement 3"))
        else if ral.getLast? ≠ some true then .error (encE label (label.length - 1) label.length (cs "Violation of BIDI requirement 3"))
        else .ok label
    else .ok label
/-- The test of the length of an ASCII label (:75-80 and :93-98) -/
def sized (label : T) (b : List Nat) : Res (List Nat) :=
  if 0 < b.length ∧ b.length < 64 then .ok b
  else if label.length = 0 then .error (encE label 0 1 (cs "label empty")) else .error (encE label 0 label.length (cs "label too long"))
/-- label.lower().startswith("xn--"); str.lower() is that of each character, but for a capital sigma at the end of a word, which gives another small sigma and no part of "xn--". -/
def startsAce (label : T) : Bool := (label.flatMap UnicodeObj.toLowerFull).take 4 = xn
def toASCII (u : Ucd) (label : T) : Res (List Nat) :=
  match toAscii label with
  | .ok b => sized label b
  | .error _ => do
    let label ← nameprep u label
    match toAscii label with
    | .ok b => sized label b
    | .error _ =>
      if startsAce label then .error (encE label 0 4 (cs "Label starts with ACE prefix"))
      else do
        let p ← encodeT label
        let b := xn ++ p
        if b.length < 64 then return b else .error (encE label 0 label.length (cs "label too long"))
/-- A label, which is a text or bytes -/
inductive Lab
  | str (t : T)
  | bytes (b : List Nat)
  deriving DecidableEq, Repr
def Lab.len : Lab → Nat
  | .str t => t.length
  | .bytes b => b.length
/-- `\xhh`, `\uhhhh` or `\Uhhhhhhhh`, the shortest that holds c -/
def slash (c : Nat) : T :=
  let pad := fun n => List.replicate (n - (Nat.toDigits 16 c).length) 48 ++ (Nat.toDigits 16 c).map Char.toNat
  if c < 0x100 then cs "\\x" ++ pad 2 else if c < 0x10000 then cs "\\u" ++ pad 4 else cs "\\U" ++ pad 8
/-- label.encode("utf-8", errors="backslashreplace") -/
def utf8 (t : T) : List Nat := t.flatMap fun c =>
  if c < 0x80 then [c] else if c < 0x800 then [0xC0 + c / 64, 0x80 + c % 64]
  else if 0xD800 ≤ c ∧ c ≤ 0xDFFF then slash c
  else if c < 0x10000 then [0xE0 + c / 4096, 0x80 + c / 64 % 64, 0x80 + c % 64]
  else [0xF0 + c / 262144, 0x80 + c / 4096 % 64, 0x80 + c / 64 % 64, 0x80 + c % 64]
/-- str(b, "ascii") -/
def asciiStr (b : List Nat) : Res T := match first (128 ≤ ·) b 0 with
  | some (i, _) => .error (raiseD (cs "ascii") b i (i + 1) asciiR false)
  | none => .ok b
def decE (b : List Nat) (i j : Int) (r : T) : Ex := raiseD idna b i j r false
/-- A label as bytes of ASCII, or any bytes that were given (:131-147) -/
def toBytes (u : Ucd) : Lab → Res (List Nat)
  | .bytes b => .ok b
  | .str t => match toAscii t with
    | .ok b => .ok b
    | .error _ => do
      let t ← nameprep u t
      match toAscii t with
      | .error (.enc _ _ i j _) => .error (encE t i j (cs "Invalid character in IDN label"))
      | r => r
/-- Steps 3 to 8 (:150-174) -/
def fromBytes (u : Ucd) (b : List Nat) : Res T :=
  if (Spr.lowerB b).take 4 ≠ xn then asciiStr b
  else
    let b1 := b.drop 4
    match codecDecode (.view (some (b1, b1.length))) none with
    | .error (.dec _ _ i j r _) => .error (decE b (4 + i) (4 + j) r)
    | .error e => .error e
    | .ok (result, _) => do
      let b2 ← toASCII u result
      let s ← asciiStr b
      let s2 ← asciiStr b2
      if Spr.lowerB s ≠ s2 then .error (decE b 0 b.length (cs "IDNA does not round-trip, '" ++ PyLean.TextLibs.Re.bytesRepr b ++ cs "' != '" ++ PyLean.TextLibs.Re.bytesRepr b2 ++ cs "'"))
      else return result
def toUnicode (u : Ucd) (label : Lab) : Res T :=
  if label.len > 1024 then
    let b := match label with | .str t => utf8 t | .bytes b => b
    .error (decE b 0 b.length (cs "label way too long"))
  else do fromBytes u (← toBytes u label)

/-! ### The codec (:178-369) -/
/-- Splits at each member for which p holds: dots.split(t) and b.split(b"."), which have at least one piece -/
def split (p : Nat → Bool) : List Nat → List (List Nat)
  | [] => [[]]
  | c :: l => if p c then [] :: split p l else match split p l with | [] => [[c]] | x :: r => (c :: x) :: r
/-- dots: full stop, ideographic full stop, fullwidth and halfwidth full stop (:7) -/
def isDot (c : Nat) : Bool := c = 0x2E || c = 0x3002 || c = 0xFF0E || c = 0xFF61
def isStop (c : Nat) : Bool := c = 0x2E
/-- The labels, and whether the last one is empty, which is then taken away -/
def cutLast (l : List (List Nat)) : List (List Nat) × Bool := if l.getLast? = some [] then (l.dropLast, true) else (l, false)
/-- cutLast of the incremental codecs: without final a last label that is not empty is left out too, and the dot is written when there is another one before it. -/
def cutInc (l : List (List Nat)) (final : Bool) : List (List Nat) × Bool :=
  if l.getLast? = some [] then (l.dropLast, true) else if final then (l, false) else (l.dropLast, l.dropLast ≠ [])
/-- The loop over the labels. s is the number by which a place in a label is moved: ent changes it before the label is converted by f, and ext behind it, with the length of the label; an exception of f goes through mv. -/
def eachL {α : Type} (f : List Nat → Res α) (mv : Nat → Ex → Ex) (ent : Nat → Nat) (ext : Nat → Nat → Nat) : List (List Nat) → Nat → List α → Res (List α × Nat)
  | [], s, r => .ok (r, s)
  | l :: ls, s, r => match f l with
    | .error e => .error (mv (ent s) e)
    | .ok x => eachL f mv ent ext ls (ext (ent s) l.length) (r ++ [x])
/-- `if result: result.extend(b'.')` and `result.extend(...)` -/
def glue (r b : List Nat) : List Nat := (if r = [] then [] else r ++ [46]) ++ b
def dot (b : Bool) : List Nat := if b then [46] else []
/-- `except (UnicodeEncodeError, UnicodeDecodeError) as exc: raise UnicodeEncodeError("idna", input, n + exc.start, n + exc.end, exc.reason)` -/
def movedE (input : T) (n : Nat) : Ex → Ex
  | .enc _ _ i j r => encE input (n + i) (n + j) r
  | .dec _ _ i j r _ => encE input (n + i) (n + j) r
  | e => e
/-- The same with UnicodeDecodeError -/
def movedD (input : List Nat) (n : Nat) : Ex → Ex
  | .enc _ _ i j r => decE input (n + i) (n + j) r
  | .dec _ _ i j r _ => decE input (n + i) (n + j) r
  | e => e
/-- errors != 'strict' -/
def strictOnly : Er → Res Unit
  | .str t => if t ≠ cs "strict" then .error (.exc "UnicodeError" (cs "Unsupported error handling: " ++ t)) else .ok ()
  | .other t => .error (.exc "UnicodeError" (cs "Unsupported error handling: " ++ t))
/-- input of the codec: a text; bytes, or a bytearray; a memoryview with its bytes and its length, or none when it was released; an mmap with its bytes, or none when it is closed; an array.array of integers with its bytes and its length; an int; another object of a class with the name k, whose truth is b -/
inductive Src
  | str (t : T)
  | bytes (arr : Bool) (b : List Nat)
  | view (v : Option (List Nat × Nat))
  | mmap (v : Option (List Nat))
  | array (b : List Nat) (n : Nat)
  | int (bool : Bool) (n : Int)
  | other (k : T) (b : Bool)
  deriving DecidableEq, Repr
def Src.truth : Src → Res Bool
  | .str t => .ok (t ≠ [])
  | .bytes _ b => .ok (b ≠ [])
  | .view none => .error released
  | .view (some (_, n)) => .ok (n ≠ 0)
  | .mmap none => .error Pun.closedMap
  | .mmap (some b) => .ok (b ≠ [])
  | .array _ n => .ok (n ≠ 0)
  | .int _ n => .ok (n ≠ 0)
  | .other _ b => .ok b
def Src.kind : Src → T
  | .str _ => cs "str"
  | .bytes arr _ => Spr.bytesK arr
  | .view _ => cs "memoryview"
  | .mmap _ => cs "mmap.mmap"
  | .array _ _ => cs "array.array"
  | .int b _ => if b then cs "bool" else cs "int"
  | .other k _ => k
/-- The label with the number i of labels[:-1] or of labels that p refuses, and its offset (:191-201): sum(len(l) for l in labels[:i]) + i -/
def firstLabel (p : List Nat → Bool) : List (List Nat) → Nat → Option (Nat × List Nat)
  | [], _ => none
  | l :: ls, n => if p l then some (n, l) else firstLabel p ls (n + l.length + 1)
/-- Codec.encode() of a text that is not empty (:187-230) -/
def encodeS (u : Ucd) (t : T) : Res (List Nat × Nat) := match toAscii t with
  | .ok b =>
    let labels := split isStop b
    match firstLabel (·.length == 0) labels.dropLast 0 with
    | some (n, _) => .error (encE t n (n + 1) (cs "label empty"))
    | none => match firstLabel (·.length ≥ 64) labels 0 with
      | some (n, l) => .error (encE t n (n + l.length) (cs "label too long"))
      | none => .ok (b, t.length)
  | .error _ => do
    let (labels, d) := cutLast (split isDot t)
    let (r, _) ← eachL (toASCII u) (movedE t) id (fun s n => s + n + 1) labels 0 []
    return (r.foldl glue [] ++ dot d, t.length)
/-- Codec.encode(input, errors='strict') (:179-230) -/
def encode (u : Ucd) (i : Src) (errors : Option Er) : Res (List Nat × Nat) := do
  strictOnly (errors.getD (.str (cs "strict")))
  if (← i.truth) = false then return ([], 0)
  match i with
  | .str t => encodeS u t
  | i => .error (.exc "AttributeError" (cs "'" ++ cut 100 i.kind ++ cs "' object has no attribute 'encode'"))
/-- bytes(input) (Objects/bytesobject.c:2872-2956 and PyBytes_FromObject(), :3124-3164), for what is no bytes -/
def toB : Src → Res (List Nat)
  | .str _ => .error (typeE (cs "string argument without an encoding"))
  | .bytes _ b => .ok b
  | .view none => .error released
  | .view (some (b, _)) => .ok b
  | .mmap none => .error Pun.closedMap
  | .mmap (some b) => .ok b
  | .array b _ => .ok b
  | .int _ n => if n < 0 then (if n < -Pun.maxN - 1 then .error (.exc "OverflowError" (cs "cannot fit 'int' into an index-sized integer")) else .error (.exc "ValueError" (cs "negative count"))) else .ok (List.replicate n.toNat 0)
  | .other k _ => .error (typeE (cs "cannot convert '" ++ cut 200 k ++ cs "' object to bytes"))
/-- ".".join(l) -/
def joinDot (l : List T) : T := List.intercalate [46] l
/-- xn in b -/
def holds : List Nat → Bool
  | [] => false
  | c :: l => (c :: l).take 4 = xn || holds l
/-- ace_prefix in input.lower() -/
def hasAce (b : List Nat) : Bool := holds (Spr.lowerB b)
/-- Codec.decode() of bytes that are not empty (:244-271) -/
def decodeS (u : Ucd) (b : List Nat) : Res (T × Nat) :=
  let slow := do
    let (labels, d) := cutLast (split isStop b)
    let (r, _) ← eachL (fun l => toUnicode u (.bytes l)) (movedD b) id (fun s n => s + n + 1) labels 0 []
    return (joinDot r ++ dot d, b.length)
  if hasAce b then slow else match asciiStr b with
    | .ok s => .ok (s, b.length)
    | .error _ => slow
/-- Codec.decode(input, errors='strict') (:232-271) -/
def decode (u : Ucd) (i : Src) (errors : Option Er) : Res (T × Nat) := do
  strictOnly (errors.getD (.str (cs "strict")))
  if (← i.truth) = false then return ([], 0)
  decodeS u (← toB i)
/-- How _buffer_encode() and _buffer_decode() put 1 to size when it is not 0 -/
def bump (s : Nat) : Nat := if s ≠ 0 then s + 1 else s
/-- _buffer_encode(input, errors, final) (:274-315), for a text and the truth of final -/
def bufferEncode (u : Ucd) (t : T) (errors : Er) (final : Bool) : Res (List Nat × Nat) := do
  strictOnly errors
  if t = [] then return ([], 0)
  let (labels, d) := cutInc (split isDot t) final
  let (r, s) ← eachL (toASCII u) (movedE t) bump (· + ·) labels 0 []
  return (r.foldl glue [] ++ dot d, s + (dot d).length)
/-- input.encode("ascii", errors="backslashreplace") -/
def slashed (t : T) : List Nat := t.flatMap fun c => if c < 128 then [c] else slash c
/-- _buffer_decode(input, errors, final) (:318-369), for a text or bytes and the truth of final -/
def bufferDecode (u : Ucd) (i : Lab) (errors : Er) (final : Bool) : Res (T × Nat) := do
  strictOnly errors
  if i.len = 0 then return ([], 0)
  let (t, l) ← match i with
    | .str t => .ok (t, split isDot t)
    | .bytes b => match asciiStr b with
      | .error (.dec _ _ i j r _) => .error (decE b i j r)
      | .error e => .error e
      | .ok t => .ok (t, split isStop t)
  let (labels, d) := cutInc l final
  let (r, s) ← eachL (fun l => toUnicode u (.str l)) (movedD (slashed t)) id (fun s n => bump s + n) labels 0 []
  return (joinDot r ++ dot d, s + (dot d).length)

end PyLean.TextLibs.Idn
