import PyLean.TextLibs.Bd.Model

/-! Lib/encodings/punycode.py. A text is the list of its code points and bytes are the list of their numbers. An exception has its class and the attributes that the code gives it. -/

namespace PyLean.TextLibs.Pun

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)

/-- An exception: UnicodeDecodeError(enc, obj, start, stop, reason), where quiet says that it was raised `from None`; UnicodeEncodeError; any other with its text -/
inductive Ex
  | dec (enc : T) (obj : List Nat) (start stop : Int) (reason : T) (quiet : Bool)
  | enc (enc : T) (obj : T) (start stop : Int) (reason : T)
  | exc (cls : String) (msg : T)
  deriving DecidableEq, Repr
abbrev Res (α : Type) := Except Ex α
/-- The greatest Py_ssize_t -/
def maxN : Int := 9223372036854775807
def tooLarge : Ex := .exc "OverflowError" (cs "Python int too large to convert to C ssize_t")
/-- `raise UnicodeDecodeError(enc, obj, start, stop, reason)`: start and stop have to be a Py_ssize_t (Objects/exceptions.c:3823-3835). -/
def raiseD (enc : T) (obj : List Nat) (start stop : Int) (reason : T) (quiet : Bool) : Ex :=
  if -maxN - 1 ≤ start ∧ start ≤ maxN ∧ -maxN - 1 ≤ stop ∧ stop ≤ maxN then .dec enc obj start stop reason quiet else tooLarge
def puny : T := cs "punycode"

/-! ### The encoder (:10-123) -/
/-- x is put to a sorted list. -/
def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x ≤ y then x :: y :: l else y :: ins x l
/-- segregate() (:10-20): base and the set extended, which is sorted at the end -/
def segregateL : T → List Nat × List Nat → List Nat × List Nat
  | [], r => r
  | c :: s, (b, e) => if c < 128 then segregateL s (b ++ [c], e) else segregateL s (b, if c ∈ e then e else e ++ [c])
def segregate (s : T) : List Nat × List Nat := let r := segregateL s ([], []); (r.1, r.2.foldr ins [])
/-- selective_len() (:22-28) -/
def selLenL (m : Int) : T → Int → Int
  | [], n => n
  | c :: s, n => selLenL m s (if (c : Int) < m then n + 1 else n)
def selectiveLen (s : T) (m : Int) : Int := selLenL m s 0
/-- What s[p], s[p + 1], ... are until the end of s, where an index below 0 counts from the end, so that the whole of s comes behind its tail; none: s[p] is an IndexError. -/
def ahead (s : List Nat) (p : Int) : Option (List Nat) :=
  if 0 ≤ p then (if p ≤ s.length then some (s.drop p.toNat) else none) else if -s.length ≤ p then some (s.drop (s.length + p).toNat ++ s) else none
/-- The loop of selective_find() (:36-46), at the place pos + 1 -/
def findL (c : Nat) : List Nat → Int → Int → Int × Int
  | [], _, _ => (-1, -1)
  | x :: l, i, p => if x = c then (i + 1, p + 1) else if x < c then findL c l (i + 1) (p + 1) else findL c l i (p + 1)
def selectiveFind (s : T) (c : Nat) (i p : Int) : Res (Int × Int) := match ahead s (p + 1) with
  | some l => .ok (findL c l i p)
  | none => .error (.exc "IndexError" (cs "string index out of range"))
/-- The inner loop of insertion_unsort() (:58-65); the answer is result and oldindex. -/
def unsortC (s : T) (c : Nat) : Nat → Int → Int → Int → List Int → Int → Res (List Int × Int)
  | 0, _, _, _, r, o => .ok (r, o)
  | n + 1, i, p, d, r, o => match selectiveFind s c i p with
    | .error e => .error e
    | .ok (i, p) => if i = -1 then .ok (r, o) else unsortC s c n i p 0 (r ++ [d + (i - o) - 1]) i
def unsortL (s : T) : List Nat → Int → List Int → Int → Res (List Int)
  | [], _, r, _ => .ok r
  | c :: l, old, r, o => match unsortC s c (s.length + 1) (-1) (-1) ((selectiveLen s c + 1) * (c - old)) r o with
    | .error e => .error e
    | .ok (r, o) => unsortL s l c r o
/-- insertion_unsort() (:48-68) -/
def insertionUnsort (s : T) (e : List Nat) : Res (List Int) := unsortL s e 0x80 [] (-1)
/-- T() (:70-75) -/
def tee (j b : Int) : Int := let r := 36 * (j + 1) - b; if r < 1 then 1 else if r > 26 then 26 else r
def digits : List Nat := cs "abcdefghijklmnopqrstuvwxyz0123456789"
/-- digits[i] (:77) -/
def digitAt (i : Int) : Res Nat := match digits[(if i < 0 then i + 36 else i).toNat]? with
  | some d => if -36 ≤ i then .ok d else .error (.exc "IndexError" (cs "index out of range"))
  | none => .error (.exc "IndexError" (cs "index out of range"))
/-- generate_generalized_integer() (:78-89) -/
def genL (b : Int) : Nat → Int → Int → List Nat → Res (List Nat)
  | 0, _, _, r => .ok r
  | n + 1, v, j, r => let t := tee j b
    if v < t then (match digitAt v with | .ok d => .ok (r ++ [d]) | .error e => .error e)
    else match digitAt (t + (v - t) % (36 - t)) with | .ok d => genL b n ((v - t) / (36 - t)) (j + 1) (r ++ [d]) | .error e => .error e
def generateInteger (v b : Int) : Res (List Nat) := genL b (v.toNat + 1) v 0 []
def divZero : Ex := .exc "ZeroDivisionError" (cs "division by zero")
/-- `a // b` -/
def floordiv (a b : Int) : Res Int := if b = 0 then .error divZero else .ok (a.fdiv b)
/-- The loop of adapt() (:98-101) -/
def adaptL : Nat → Int → Int → Int × Int
  | 0, d, k => (d, k)
  | n + 1, d, k => if d > 455 then adaptL n (d / 35) (k + 36) else (d, k)
/-- adapt() (:91-103) -/
def adapt (d : Int) (first : Bool) (n : Int) : Res Int := do
  let d := if first then d / 700 else d / 2
  let q ← floordiv d n
  let (d, k) := adaptL (d + q).toNat (d + q) 0
  let q ← floordiv (36 * d) (d + 38)
  return k + q
/-- generate_integers() (:106-115); i is the number of the delta. -/
def intsL (len : Int) : List Int → Nat → Int → List Nat → Res (List Nat)
  | [], _, _, r => .ok r
  | d :: l, i, b, r => do let s ← generateInteger d b; let b ← adapt d (i == 0) (len + i + 1); intsL len l (i + 1) b (r ++ s)
def generateIntegers (len : Int) (ds : List Int) : Res (List Nat) := intsL len ds 0 72 []
/-- How many bytes a character takes in UTF-8 -/
def width (c : Nat) : Nat := if c < 0x80 then 1 else if c < 0x800 then 2 else if c < 0x10000 then 3 else 4
/-- `%.ns`: the longest head of whole characters in n bytes of UTF-8 -/
def cut : Nat → T → T
  | _, [] => []
  | n, c :: l => if width c ≤ n then c :: cut (n - width c) l else []
/-- What a caller gives as input: a text; bytes, a bytearray; a memoryview with its bytes and its length, or none when it was released; an mmap with its bytes and its position, at which the next read() would begin, or none when it is closed; an array.array of integers with its bytes and its length; an object of another class with the name k, that cannot be iterated and has no rfind() -/
inductive In
  | str (t : T)
  | bytes (b : List Nat)
  | view (v : Option (List Nat × Nat))
  | mmap (v : Option (List Nat × Nat))
  | array (b : List Nat) (n : Nat)
  | other (k : T)
  deriving DecidableEq, Repr
def typeE (m : T) : Ex := .exc "TypeError" m
def released : Ex := .exc "ValueError" (cs "operation forbidden on released memoryview object")
def closedMap : Ex := .exc "ValueError" (cs "mmap closed or invalid")
def noUpper : Ex := .exc "AttributeError" (cs "'mmap.mmap' object has no attribute 'upper'")
def noRfind (k : T) : Ex := .exc "AttributeError" (cs "'" ++ cut 100 k ++ cs "' object has no attribute 'rfind'")
/-- punycode_encode() of a text (:117-123) -/
def encodeT (t : T) : Res (List Nat) := do
  let (b, e) := segregate t
  let ds ← insertionUnsort t e
  let e ← generateIntegers b.length ds
  if b = [] then return e else return b ++ [45] ++ e
def ordE : Ex := typeE (cs "ord() expected string of length 1, but int found")
/-- punycode_encode(): `for c in str` and ord(c) fail for what is no text (:14-15), and nothing fails when there is no member. An mmap is iterated as bytes of length 1, for which ord() is right, but its members by number are ints, which selective_find() compares with them (:42-45). -/
def punycodeEncode : In → Res (List Nat)
  | .str t => encodeT t
  | .bytes [] => encodeT []
  | .bytes _ => .error ordE
  | .view none => .error released
  | .view (some (_, 0)) => encodeT []
  | .view (some _) => .error ordE
  | .mmap none => .error closedMap
  | .mmap (some (b, _)) => if ∀ c ∈ b, c < 128 then encodeT b else .error (typeE (cs "'<' not supported between instances of 'int' and 'bytes'"))
  | .array _ 0 => encodeT []
  | .array _ _ => .error ordE
  | .other k => .error (typeE (cs "'" ++ cut 200 k ++ cs "' object is not iterable"))
/-- len(input); an input without one does not get here. -/
def In.len : In → Nat
  | .str t => t.length
  | .bytes b => b.length
  | .view (some (_, n)) => n
  | .mmap (some (b, _)) => b.length
  | .array _ n => n
  | _ => 0
/-- Codec.encode() (:216-218) -/
def codecEncode (i : In) : Res (List Nat × Nat) := do let r ← punycodeEncode i; return (r, i.len)

/-! ### The decoder (:127-210) -/
/-- The value of a digit, of which the letters are capitals (:142-145) -/
def digitOf (c : Nat) : Option Int := if 0x41 ≤ c ∧ c ≤ 0x5A then some (c - 0x41) else if 0x30 ≤ c ∧ c ≤ 0x39 then some (c - 22) else none
/-- The loop of decode_generalized_number() (:133-155), with what is ahead of extpos -/
def numberL (ext : List Nat) (b : Int) (errors : T) : List Nat → Int → Int → Int → Int → Res (Int × Option Int)
  | [], p, _, _, _ => if errors = cs "strict" then .error (raiseD puny ext p (p + 1) (cs "incomplete punycode string") false) else .ok (p + 1, none)
  | c :: l, p, r, w, j => match digitOf c with
    | some d => let t := tee j b; let r := r + d * w; if d < t then .ok (p + 1, some r) else numberL ext b errors l (p + 1) r (w * (36 - t)) (j + 1)
    | none => if errors = cs "strict" then .error (raiseD puny ext (p + 1 - 1) (p + 1) (cs "Invalid extended code point '" ++ cs (toString c) ++ cs "'") false) else .ok (p + 1, none)
/-- decode_generalized_number() (:127-155) -/
def decodeNumber (ext : List Nat) (p b : Int) (errors : T) : Res (Int × Option Int) := numberL ext b errors ((ahead ext p).getD []) p 0 1 0
def hexN (n : Nat) : T := (Nat.toDigits 16 n).map Char.toNat
/-- The loop of insertion_sort() (:167-185) -/
def sortL (ext : List Nat) (errors : T) : Nat → T → Int → Int → Int → Int → Res T
  | 0, base, _, _, _, _ => .ok base
  | n + 1, base, char, pos, bias, p =>
    if p < ext.length then match decodeNumber ext p bias errors with
      | .error e => .error e
      | .ok (_, none) => .ok base
      | .ok (q, some d) =>
        let pos := pos + (d + 1)
        let char := char + pos / (base.length + 1)
        if char > 0x10FFFF ∧ errors = cs "strict" then .error (raiseD puny ext (pos - 1) pos (cs "Invalid character U+" ++ hexN char.toNat) false)
        else
          let char := if char > 0x10FFFF then 63 else char
          let pos := pos % (base.length + 1)
          let base := base.take pos.toNat ++ [char.toNat] ++ base.drop pos.toNat
          match adapt d (p == 0) base.length with
          | .error e => .error e
          | .ok bias => sortL ext errors n base char pos bias q
    else .ok base
/-- insertion_sort() (:158-186) -/
def insertionSort (base : T) (ext : List Nat) (errors : T) : Res T := sortL ext errors (ext.length + 1) base 0x80 (-1) 72 0
/-- text.rfind(b"-") -/
def rfind (b : List Nat) : Int := match b.reverse.idxOf? 45 with | some k => b.length - 1 - k | none => -1
/-- rfind(b"-") of an mmap begins at its position p (Modules/mmapmodule.c:601 and 628-646), and gives a place in the whole. When it is not -1 it is the last '-' of all (mapRfind_eq), so that the slices and the places behind it are those of decodeB. -/
def mapRfind (b : List Nat) (p : Nat) : Int := if rfind (b.drop p) = -1 then -1 else p + rfind (b.drop p)
def upperB (b : List Nat) : List Nat := b.map fun c => if 97 ≤ c ∧ c ≤ 122 then c - 32 else c
def asciiR : T := cs "ordinal not in range(128)"
/-- str(b, "ascii", errors) for the three handlers, where i is the place of b in the whole -/
def asciiL (whole : List Nat) (errors : T) : List Nat → Int → T → Res T
  | [], _, r => .ok r
  | c :: l, i, r => if c < 128 then asciiL whole errors l (i + 1) (r ++ [c])
    else if errors = cs "strict" then .error (raiseD (cs "ascii") whole i (i + 1) asciiR true)
    else asciiL whole errors l (i + 1) (if errors = cs "replace" then r ++ [0xFFFD] else r)
/-- base and extended of punycode_decode() (:193-203) -/
def halves (b : List Nat) (errors : T) : Res (T × List Nat) :=
  let pos := rfind b
  if pos = -1 then .ok ([], upperB b) else match asciiL b errors (b.take pos.toNat) 0 [] with
    | .ok s => .ok (s, upperB (b.drop (pos + 1).toNat))
    | .error e => .error e
/-- punycode_decode() behind the two conversions (:193-210) -/
def decodeB (b : List Nat) (errors : T) : Res T := match halves b errors with
  | .error e => .error e
  | .ok (base, ext) => match insertionSort base ext errors with
    | .error (.dec _ _ i j r _) => .error (raiseD puny b (rfind b + 1 + i) (rfind b + 1 + j) r true)
    | r => r
/-- text.encode("ascii"): the first run of characters that are not ASCII is the fault. -/
def toAscii (t : T) : Res (List Nat) :=
  let a := t.takeWhile (· < 128); let r := t.drop a.length
  if r = [] then .ok t else .error (.enc (cs "ascii") t a.length (a.length + (r.takeWhile (128 ≤ ·)).length) asciiR)
/-- punycode_decode() (:188-210) -/
def punycodeDecode (i : In) (errors : T) : Res T := match i with
  | .str t => do decodeB (← toAscii t) errors
  | .bytes b => decodeB b errors
  | .view none => .error released
  | .view (some (b, _)) => decodeB b errors
  | .mmap none => .error closedMap
  | .mmap (some (b, p)) => if mapRfind b p = -1 then .error noUpper else decodeB b errors
  | .array _ _ => .error (noRfind (cs "array.array"))
  | .other k => .error (noRfind k)
/-- errors: a text, or another object, whose format() is t -/
inductive Er
  | str (t : T)
  | other (t : T)
  deriving DecidableEq, Repr
def handlers : List T := [cs "strict", cs "replace", cs "ignore"]
/-- What errors is when it is one of the three, and else the exception of :222 and :233 -/
def checked : Er → Res T
  | .str t => if t ∈ handlers then .ok t else .error (.exc "UnicodeError" (cs "Unsupported error handling: " ++ t))
  | .other t => .error (.exc "UnicodeError" (cs "Unsupported error handling: " ++ t))
/-- Codec.decode(input, errors='strict') (:220-224) -/
def codecDecode (i : In) (errors : Option Er) : Res (T × Nat) := do
  let e ← checked (errors.getD (.str (cs "strict")))
  let r ← punycodeDecode i e
  return (r, i.len)
/-- IncrementalEncoder.encode(input, final=False) (:227-228); s is the state of self. -/
def incEncode {σ : Type} (s : σ) (i : In) (_final : Option In) : Res (List Nat) × σ := (punycodeEncode i, s)
/-- IncrementalDecoder.decode(input, final=False) (:231-234); errors is self.errors. -/
def incDecode (errors : Er) (i : In) (_final : Option In) : Res T × Er := (do let e ← checked errors; punycodeDecode i e, errors)

end PyLean.TextLibs.Pun
