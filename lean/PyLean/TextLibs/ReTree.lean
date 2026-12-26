import PyLean.Core

/-!
The constants and the parse tree of `Lib/re/_parser.py` and `Lib/re/_constants.py`, CPython 3.15.2,
the width of a tree in closed form, and the message of `PatternError`. The parser itself is in
`ReParserTok.lean`, `ReParserEsc.lean` and `ReParse.lean`.
-/

namespace PyLean.TextLibs.Re

open PyLean

def MAXREPEAT : Nat := 4294967295
/-- `_sre.MAXGROUPS`: `(SRE_CODE)INT32_MAX / 2`, `Modules/_sre/sre.h:21`, `Modules/_sre/sre.c:3447`. -/
def MAXGROUPS : Nat := 1073741823
def MAXWIDTH : Nat := 2 ^ 64

def FLAG_IGNORECASE : Nat := 2
def FLAG_LOCALE : Nat := 4
def FLAG_MULTILINE : Nat := 8
def FLAG_DOTALL : Nat := 16
def FLAG_UNICODE : Nat := 32
def FLAG_VERBOSE : Nat := 64
def FLAG_DEBUG : Nat := 128
def FLAG_ASCII : Nat := 256
def TYPE_FLAGS : Nat := FLAG_ASCII ||| FLAG_LOCALE ||| FLAG_UNICODE
def GLOBAL_FLAGS : Nat := FLAG_DEBUG

inductive AtCode where
  | beginning | beginningString | boundary | nonBoundary | end_ | endString
  deriving Repr, DecidableEq, Inhabited

inductive Cat where
  | digit | notDigit | space | notSpace | word | notWord
  deriving Repr, DecidableEq, Inhabited

inductive SetItem where
  | literal (c : Nat)
  | range (lo hi : Nat)
  | category (c : Cat)
  | negate
  deriving Repr, DecidableEq, Inhabited

inductive RepeatKind where
  | max | min | possessive
  deriving Repr, DecidableEq, Inhabited

/-- One `(op, av)` of a `SubPattern`. -/
inductive Node where
  | literal (c : Nat)
  | notLiteral (c : Nat)
  | any
  | in_ (set : List SetItem)
  | at_ (a : AtCode)
  | groupref (g : Nat)
  | grouprefExists (g : Nat) (yes : List Node) (no : Option (List Node))
  | branch (alts : List (List Node))
  | subpattern (group : Option Nat) (add del : Nat) (p : List Node)
  | repeat_ (k : RepeatKind) (lo hi : Nat) (p : List Node)
  | atomic (p : List Node)
  | assert_ (dir : Int) (p : List Node)
  | assertNot (dir : Int) (p : List Node)
  | failure
  deriving Repr, Inhabited

/-- Python's `==` on two `(op, av)` tuples, as `_parse_sub` uses it. A `SubPattern` has no
`__eq__`, so any two tuples that hold one compare by identity, and are different objects. -/
def atomEq : Node → Node → Bool
  | .literal a, .literal b | .notLiteral a, .notLiteral b | .groupref a, .groupref b => a == b
  | .any, .any | .failure, .failure => true
  | .in_ a, .in_ b => a == b
  | .at_ a, .at_ b => a == b
  | _, _ => false

/-- The final `min(lo, MAXWIDTH), min(hi, MAXWIDTH)`. -/
def clampW (w : Nat × Nat) : Nat × Nat := (Nat.min w.1 MAXWIDTH, Nat.min w.2 MAXWIDTH)

mutual
  /-- `SubPattern.getwidth`, `Lib/re/_parser.py:178-228`. `gw` is `state.groupwidths`. -/
  def widthList (gw : List (Option (Nat × Nat))) : List Node → Nat × Nat
    | [] => (0, 0)
    | n :: ns =>
      let (lo, hi) := widthNode gw n (widthList gw ns).1 (widthList gw ns).2
      (lo, hi)

  /-- The contribution of one item, added to the `lo`, `hi` of the items after it. Addition is
  commutative, except that a repeat with `MAXREPEAT` sets `hi` outright; `getwidth` clamps
  that with `min(hi, MAXWIDTH)` at the end, so `hi` only needs to stay above it. -/
  def widthNode (gw : List (Option (Nat × Nat))) : Node → Nat → Nat → Nat × Nat
    | .branch alts, lo, hi =>
      let (i, j) := widthAlts gw alts
      (lo + i, hi + j)
    | .atomic p, lo, hi =>
      let (i, j) := clampW (widthList gw p)
      (lo + i, hi + j)
    | .subpattern _ _ _ p, lo, hi =>
      let (i, j) := clampW (widthList gw p)
      (lo + i, hi + j)
    | .repeat_ _ mn mx p, lo, hi =>
      let (i, j) := clampW (widthList gw p)
      (lo + i * mn, if mx = MAXREPEAT ∧ j ≠ 0 then hi + MAXWIDTH else hi + j * mx)
    | .literal _, lo, hi | .notLiteral _, lo, hi | .any, lo, hi | .in_ _, lo, hi =>
      (lo + 1, hi + 1)
    | .groupref g, lo, hi =>
      let (i, j) := ((gw.getD g none).getD (0, 0))
      (lo + i, hi + j)
    | .grouprefExists _ yes no, lo, hi =>
      let (i, j) := clampW (widthList gw yes)
      match no with
      | some n =>
        let (l, h) := clampW (widthList gw n)
        (lo + Nat.min i l, hi + Nat.max j h)
      | none => (lo, hi + j)
    | _, lo, hi => (lo, hi)

  def widthAlts (gw : List (Option (Nat × Nat))) : List (List Node) → Nat × Nat
    | [] => (MAXWIDTH, 0)
    | a :: as =>
      let (l, h) := clampW (widthList gw a)
      let (i, j) := widthAlts gw as
      (Nat.min i l, Nat.max j h)
end

def getwidth (gw : List (Option (Nat × Nat))) (p : List Node) : Nat × Nat :=
  clampW (widthList gw p)

/-- `DIGITS`, `OCTDIGITS`, `HEXDIGITS`, `ASCIILETTERS`, `Lib/re/_parser.py:20-24`. -/
def isDigit (c : Nat) : Bool := 48 ≤ c && c ≤ 57
def isOct (c : Nat) : Bool := 48 ≤ c && c ≤ 55
def isHex (c : Nat) : Bool := isDigit c || (97 ≤ c && c ≤ 102) || (65 ≤ c && c ≤ 70)
def isLetter (c : Nat) : Bool := (97 ≤ c && c ≤ 122) || (65 ≤ c && c ≤ 90)

/-! ### `PatternError` -/

def textOf (s : List Nat) : String := String.ofList (s.map Char.ofNat)

/-- `pattern[0:pos]`: a negative end counts from the end. -/
def beforePos (pattern : List Nat) (pos : Int) : List Nat :=
  pattern.take (if pos < 0 then pos + pattern.length else pos).toNat

/-- `PatternError.lineno`: `pattern.count(newline, 0, pos) + 1`, `Lib/re/_constants.py:47`. -/
def linenoOf (pattern : List Nat) (pos : Int) : Nat :=
  ((beforePos pattern pos).filter (· == 10)).length + 1

/-- `PatternError.colno`: `pos - pattern.rfind(newline, 0, pos)`, `Lib/re/_constants.py:48`. -/
def colnoOf (pattern : List Nat) (pos : Int) : Int :=
  let before := beforePos pattern pos
  let lastNl : Int :=
    match (before.reverse.findIdx? (· == 10)) with
    | some i => (before.length : Int) - 1 - i
    | none => -1
  pos - lastNl

/-- `PatternError.__init__`, `Lib/re/_constants.py:37-53`; `pattern` and `pos` are present. -/
def patternMessage (msg : String) (pattern : List Nat) (pos : Int) : String :=
  let msg1 := msg ++ s!" at position {pos}"
  if pattern.contains 10 then
    msg1 ++ s!" (line {linenoOf pattern pos}, column {colnoOf pattern pos})" else msg1

def reError (msg : String) (pattern : List Nat) (pos : Int) : PyExc :=
  .named "PatternError" (patternMessage msg pattern pos)

end PyLean.TextLibs.Re
