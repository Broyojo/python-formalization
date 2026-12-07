import PyLean.UnicodeObj.CodecCallback

/-!
UTF-7 as RFC 2152 defines it, written from the RFC and not from Objects/unicodeobject.c.

* The base64 alphabet is RFC 2045 Table 1 (RFC 2152 Rule 2 uses it, without `=`): `b64Alphabet`,
  value `i` at index `i`.
* A shift sequence is `+`, a run of base64 characters, and a terminator. The run's bits, six per
  character, most significant first, are cut into 16-bit UTF-16 code units (`runUnits`); the bits
  left over are fewer than 16 (`6 * n % 16`) and their value is `runValue run % 2 ^ left`.
  RFC 2152 Rule 2: "When decoding, any bits at the end of the Modified Base64 sequence that do not
  constitute a complete 16-bit Unicode character are discarded. If such discarded bits are non-zero
  the sequence is ill-formed."
* The code units are UTF-16 (The Unicode Standard D91): a high surrogate followed by a low one is
  one supplementary character; `pairUp` keeps any other surrogate as itself (CPython decodes lone
  surrogates, so that a `str` with one encodes and decodes back) and reports a high surrogate
  that ends the run separately.
* "+-" is "+" (Rule 2: "the special case of "+-" ... encodes "+""); "-" ending a shift is absorbed,
  any other terminator is itself (Rule 2).

`u7Spec` reads a byte string from the start to its first error, as CPython's decoder reports
errors: the reasons are CPython's (the RFC has none), each with the span CPython gives it:
* "+" followed by a byte that is neither base64 nor "-": "ill-formed sequence" over the two bytes;
* a byte above 127 outside a shift: "unexpected special character" over that byte;
* a shift ended by a terminator with six or more bits left: "partial character in shift
  sequence", from the "+" to after the terminator; with fewer, non-zero bits left: "non-zero
  padding bits in shift sequence", the same span;
* a shift that reaches the end of the input (final): "unterminated shift sequence" from the "+" to
  the end, when bits are left that are not zero padding or a high surrogate is pending.
On error it gives the characters written before the error: those of the shift so far count, a
pending high surrogate does not. A high surrogate that ends a run is written when the terminator
is ASCII; with a terminator above 127 it is dropped (CPython's choice, :4712-4715: DECODE_DIRECT).
With `final = false` a shift that reaches the end is left for the next call: the text stops before
its "+" and that is the number of bytes consumed.
-/

namespace PyLean.UnicodeObj

open PyLean

/-- RFC 2045 Table 1, The Base64 Alphabet: values 0-25 are A-Z, 26-51 a-z, 52-61 0-9, 62 is '+',
63 is '/'. -/
def b64Alphabet : List Nat :=
  (List.range 26).map (65 + ·) ++ (List.range 26).map (97 + ·) ++ (List.range 10).map (48 + ·) ++
    [43, 47]

/-- A character of the alphabet. -/
def isB64 (c : Nat) : Bool := b64Alphabet.contains c

/-- Its value: its index in the table. -/
def b64Val (c : Nat) : Nat := b64Alphabet.idxOf c

/-- The character of a value below 64. -/
def b64Char (v : Nat) : Nat := b64Alphabet.getD v 0

/-- The bits of a run of base64 characters, as a number: six per character, first character most
significant. -/
def runValue (run : List Nat) : Nat := run.foldl (fun v c => v * 64 + b64Val c) 0

/-- The 16-bit code units of a run: unit `k` is bits `16k .. 16k+15` counted from the top. -/
def runUnits (run : List Nat) : List Nat :=
  (List.range (6 * run.length / 16)).map fun k =>
    runValue run / 2 ^ (6 * run.length - 16 * (k + 1)) % 65536

/-- The number of bits left after the last whole unit. -/
def runLeft (run : List Nat) : Nat := 6 * run.length % 16

/-- D91: a high and a low surrogate code unit make one code point. -/
def specJoin (hi lo : Nat) : Nat := 0x10000 + (hi - 0xD800) * 0x400 + (lo - 0xDC00)

def specHigh (u : Nat) : Bool := decide (0xD800 ≤ u) && decide (u ≤ 0xDBFF)
def specLow (u : Nat) : Bool := decide (0xDC00 ≤ u) && decide (u ≤ 0xDFFF)

/-- UTF-16 code units to code points, lone surrogates kept, and a high surrogate at the very end
reported apart. -/
def pairUp : List Nat → Str × Option Nat
  | [] => ([], none)
  | [u] => if specHigh u then ([], some u) else ([u], none)
  | u :: v :: t =>
    if specHigh u && specLow v then
      let r := pairUp t
      (specJoin u v :: r.1, r.2)
    else
      let r := pairUp (v :: t)
      (u :: r.1, r.2)

theorem dropWhile_len_le {α : Type} (p : α → Bool) : ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => by simp
  | a :: l => by
    simp only [List.dropWhile]
    split
    · have := dropWhile_len_le p l; simp; omega
    · simp

/-- What the decoder does up to its first error. -/
inductive U7Res where
  /-- No error: the text and the number of bytes consumed. -/
  | done (out : Str) (consumed : Nat)
  /-- The first error: the text written before it, its span and reason. -/
  | err (out : Str) (start stop : Nat) (reason : String)
  deriving Repr, DecidableEq

def U7Res.prepend (w : Str) : U7Res → U7Res
  | .done out n => .done (w ++ out) n
  | .err out s e r => .err (w ++ out) s e r

/-- The text a shift's run gives before a terminator `t0`: its code points, and the high surrogate
that ends it if `t0` is ASCII. -/
def runText (run : List Nat) (t0 : Nat) : Str :=
  (pairUp (runUnits run)).1 ++
    match (pairUp (runUnits run)).2 with
    | some h => if t0 ≤ 127 then [h] else []
    | none => []

/-- The bits left are a valid end: fewer than six, all zero. -/
def runPadOk (run : List Nat) : Bool :=
  decide (runLeft run < 6) && (runLeft run == 0 || runValue run % 2 ^ runLeft run == 0)

/-- RFC 2152 decoding of `r`, which starts at byte `pos` of the input, up to the first error. -/
def u7Spec (final : Bool) (pos : Nat) (r : List Nat) : U7Res :=
  match r with
  | [] => .done [] pos
  | c :: t =>
    if c = 43 then
      if t.head? = some 45 then (u7Spec final (pos + 2) (t.drop 1)).prepend [43]
      else if t.head?.map isB64 = some false then .err [] pos (pos + 2) "ill-formed sequence"
      else
        let run := t.takeWhile isB64
        let n := run.length
        match hd : t.dropWhile isB64 with
        | [] =>
          if !final then .done [] pos
          else if (pairUp (runUnits run)).2.isSome || !runPadOk run then
            .err (pairUp (runUnits run)).1 pos (pos + 1 + n) "unterminated shift sequence"
          else .done (pairUp (runUnits run)).1 (pos + 1 + n)
        | t0 :: rest =>
          if 6 ≤ runLeft run then
            .err (pairUp (runUnits run)).1 pos (pos + n + 2) "partial character in shift sequence"
          else if !runPadOk run then
            .err (pairUp (runUnits run)).1 pos (pos + n + 2) "non-zero padding bits in shift sequence"
          else if t0 = 45 then (u7Spec final (pos + n + 2) rest).prepend (runText run t0)
          else (u7Spec final (pos + n + 1) (t0 :: rest)).prepend (runText run t0)
    else if c ≤ 127 then (u7Spec final (pos + 1) t).prepend [c]
    else .err [] pos (pos + 1) "unexpected special character"
termination_by r.length
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | (have := dropWhile_len_le isB64 t; rw [hd] at this; simp at this; omega)
    | (cases t <;> simp_all <;> omega)

/-! ## The encoder, RFC 2152

Rule 1 and Rule 3 characters are written as themselves; CPython's encoder takes Set D, Set O and
the four whitespace characters (RFC 2152's Set D, Set O and Rule 3) as direct, every other
character (including NUL, `\`, `~` and DEL) goes into a shift, and "+" outside a shift is "+-".
A shift holds the longest run of characters that are not direct; its UTF-16 code units are written
in base64 with zero bits added to fill the last character (Rule 2: "the last base64 character
... padded with zero bits"), and it ends with "-" when the next character is a base64 character
or "-", or the string ends; otherwise the next character ends it. -/

/-- RFC 2152 Set D: A-Z a-z 0-9 ' ( ) , - . / : ? -/
def setD (c : Nat) : Bool :=
  (decide (65 ≤ c) && decide (c ≤ 90)) || (decide (97 ≤ c) && decide (c ≤ 122)) ||
    (decide (48 ≤ c) && decide (c ≤ 57)) || [39, 40, 41, 44, 45, 46, 47, 58, 63].contains c

/-- RFC 2152 Set O: ! " # $ % & * ; < = > @ [ ] ^ _ ` { | } -/
def setO (c : Nat) : Bool :=
  [33, 34, 35, 36, 37, 38, 42, 59, 60, 61, 62, 64, 91, 93, 94, 95, 96, 123, 124, 125].contains c

/-- Rule 3: space, tab, carriage return, line feed. -/
def rule3 (c : Nat) : Bool := [32, 9, 13, 10].contains c

def specDirect (c : Nat) : Bool := setD c || setO c || rule3 c

/-- D91: the UTF-16 code units of a code point. -/
def specUnits (c : Nat) : List Nat :=
  if c < 0x10000 then [c] else [0xD800 + (c - 0x10000) / 0x400, 0xDC00 + (c - 0x10000) % 0x400]

/-- The value of a list of 16-bit units, first unit most significant. -/
def unitsValue (us : List Nat) : Nat := us.foldl (fun v u => v * 65536 + u) 0

/-- The base64 characters of the units of a run: `16 m` bits padded with zeros to `6 n`. -/
def encRun (run : Str) : Bytes :=
  let us := run.flatMap specUnits
  let m := us.length
  let n := (16 * m + 5) / 6
  let W := unitsValue us * 2 ^ (6 * n - 16 * m)
  (List.range n).map fun i => b64Char (W / 2 ^ (6 * (n - 1 - i)) % 64)

/-- The "-" that ends a shift before `rest`: needed when `rest` is empty or starts with a base64
character or "-" (Rule 2), left out otherwise. -/
def dashAfter (rest : List Nat) : Bytes :=
  match rest.head? with
  | none => [45]
  | some d => if isB64 d || d == 45 then [45] else []

/-- RFC 2152 encoding, as CPython chooses among its options. -/
def u7EncSpec (s : Str) : Bytes :=
  match s with
  | [] => []
  | c :: t =>
    if c = 43 then [43, 45] ++ u7EncSpec t
    else if specDirect c then c :: u7EncSpec t
    else
      let run := (c :: t).takeWhile (fun x => !specDirect x)
      let rest := (c :: t).dropWhile (fun x => !specDirect x)
      [43] ++ encRun run ++ dashAfter rest ++ u7EncSpec rest
termination_by s.length
decreasing_by
  all_goals simp_wf
  all_goals
    first
    | omega
    | (have h1 := dropWhile_len_le (fun x => !specDirect x) t
       simp_all [List.dropWhile]
       omega)

/-- D91 read back: a high surrogate followed by a low one is one code point; that is the only
change a UTF-16 round trip makes. -/
def joinPairs : Str → Str
  | a :: b :: t => if specHigh a && specLow b then specJoin a b :: joinPairs t else a :: joinPairs (b :: t)
  | l => l

end PyLean.UnicodeObj
