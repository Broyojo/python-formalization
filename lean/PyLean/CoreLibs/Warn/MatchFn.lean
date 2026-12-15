import PyLean.Core

/-!
`_match_filename(pattern, filename, *, MS_WINDOWS=(sys.platform == 'win32'))`,
Lib/_py_warnings.py:523-553 (new in CPython 3.15). Both twins call it to match a filter's module
pattern against the warning's filename when `warn_explicit` gets no module: Python
`warn_explicit` (:582-585), and C `check_matched` with `arg == NULL`, which imports
`_py_warnings._match_filename` and calls it (Python/_warnings.c:201-208), so there is one
implementation and no twin to compare.

Scope:
* `filename` is a str (a Lean string, no lone surrogates); `warn_explicit` documents it as one.
  `MS_WINDOWS` is a parameter (keyword-only; its default is `sys.platform == 'win32'`).
* `pattern.match(s)` and `pattern.match(s, pos)` are one callback that can raise; it returns
  `None` or another object whose `bool()` (used by `if pattern.match(...)`, :534 and :549) is a
  callback too. `is not None` (:525, :527) does not call `bool()`.
* `s.lower() == t` (:529, :537, :540) for the ASCII targets `'.py'`, `'.pyw'`, `'\__init__'` and
  `'/__init__'` is `lowerEq`: the same length and each character's ASCII lower case equal. This is
  exact: a non-ASCII character whose full lower case is all ASCII is only U+212A KELVIN SIGN
  (`'k'`, in no target), and U+0130's lower case `'i̇'` keeps the non-ASCII U+0307, so neither
  can make `.lower()` equal to a target, and any other non-ASCII character's lower case is
  non-ASCII.
-/

namespace PyLean.CoreLibs.Warn.MatchFn

open PyLean

/-- What `pattern.match(...)` returned: `None`, or another object with its `bool()`. -/
inductive MR where
  | none
  | obj (truth : Py Bool)

/-- `pattern.match(s)` (`pos = none`) and `pattern.match(s, pos)`. -/
abbrev Pat := String → Option Nat → Py MR

def notNone : MR → Bool
  | .none => false
  | .obj _ => true

/-- `bool(r)`: `None` is false. -/
def truthMR : MR → Py Bool
  | .none => .ok false
  | .obj t => t

def asciiLower (c : Char) : Char := if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- `s.lower() == t` for an all-lowercase ASCII `t` (see the scope note). -/
def lowerEq (s t : String) : Bool := s.toList.map asciiLower == t.toList

/-- `s[-n:]` -/
def lastN (s : String) (n : Nat) : String := String.ofList (s.toList.drop (s.length - n))

/-- `s[:-n]` -/
def dropR (s : String) (n : Nat) : String := String.ofList (s.toList.take (s.length - n))

/-- `s.find(c, i)` when found. -/
def findFrom (cs : List Char) (c : Char) (i : Nat) : Option Nat :=
  ((cs.drop i).findIdx? (· == c)).map (· + i)

/-- `while True:` of :547-553 from position `i`, with fuel. -/
def loop (p : Pat) (f : String) : Nat → Nat → Py Bool
  | 0, _ => .error .modelFuel
  | fuel + 1, i => do
    if ← truthMR (← p f (some i)) then return true
    match findFrom f.toList '.' i with
    | none => return false
    | some j => loop p f fuel (j + 1)

/-- The name after the backward-compatibility test, :536-545. -/
def tail (win isPy : Bool) (f : String) : String :=
  if win then
    let (f, isPy) := if !isPy && lowerEq (lastN f 4) ".pyw" then (dropR f 4, true) else (f, isPy)
    let f := if isPy && (lowerEq (lastN f 9) "\\__init__" || lowerEq (lastN f 9) "/__init__") then dropR f 9 else f
    f.replace "\\" "/"
  else
    if isPy && f.endsWith "/__init__" then dropR f 9 else f

def matchFilename (p : Pat) (filename : String) (win : Bool) : Py Bool := do
  -- :524-527
  if filename.isEmpty then return notNone (← p "<unknown>" none)
  if filename.front = '<' ∧ filename.back = '>' then return notNone (← p filename none)
  -- :529-533
  let isPy := if win then lowerEq (lastN filename 3) ".py" else filename.endsWith ".py"
  let filename := if isPy then dropR filename 3 else filename
  -- :534-535
  if ← truthMR (← p filename none) then return true
  -- :536-545
  let filename := (tail win isPy filename).replace "/" "."
  -- :546-553
  loop p filename (filename.length + 1) 0

end PyLean.CoreLibs.Warn.MatchFn
