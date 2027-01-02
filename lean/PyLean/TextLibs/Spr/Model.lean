import PyLean.TextLibs.Pun.Model
import PyLean.TextLibs.Spr.Table
import PyLean.UnicodeObj.Ctype

/-! Lib/stringprep.py. The Unicode database 3.2.0, unicodedata.ucd_3_2_0, is a parameter: its category() and bidirectional() of a character, and its NFKC of a text. -/

namespace PyLean.TextLibs.Spr

open PyLean PyLean.CoreLibs.Cli
open PyLean.TextLibs.Bd (T)
open PyLean.TextLibs.Pun (Ex Res typeE cut)

/-- unicodedata.ucd_3_2_0 -/
structure Ucd where
  cat : Nat → T
  bidi : Nat → T
  nfkc : T → T

/-- code: a text of one character; any other text; bytes, or a bytearray when arr is true; an object of another class with the name k -/
inductive Arg
  | chr (c : Nat)
  | text (n : Nat)
  | bytes (arr : Bool) (b : List Nat)
  | other (k : T)
  deriving DecidableEq, Repr
def noneT : T := cs "NoneType"
/-- The name of a class in the errors of _PyArg_BadArgument() (Python/getargs.c:663-670) -/
def kind50 (k : T) : T := if k = noneT then cs "None" else cut 50 k
def bytesK (arr : Bool) : T := if arr then cs "bytearray" else cs "bytes"
def lenE (n : Nat) : Ex := typeE (cs "ord() expected a character, but string of length " ++ cs (toString n) ++ cs " found")
/-- ord(code) (Python/bltinmodule.c:2232-2274) -/
def ord : Arg → Res Nat
  | .chr c => .ok c
  | .text n => .error (lenE n)
  | .bytes _ [b] => .ok b
  | .bytes _ b => .error (lenE b.length)
  | .other k => .error (typeE (cs "ord() expected string of length 1, but " ++ cut 200 k ++ cs " found"))
/-- The argument of category() and bidirectional() (Modules/clinic/unicodedata.c.h:175-186) -/
def charOf (fn : T) : Arg → Res Nat
  | .chr c => .ok c
  | .text n => .error (typeE (fn ++ cs "(): argument must be a unicode character, not a string of length " ++ cs (toString n)))
  | .bytes arr _ => .error (typeE (fn ++ cs "() argument must be a unicode character, not " ++ bytesK arr))
  | .other k => .error (typeE (fn ++ cs "() argument must be a unicode character, not " ++ kind50 k))
def category (u : Ucd) (a : Arg) : Res T := do return u.cat (← charOf (cs "category") a)
def bidirectional (u : Ucd) (a : Arg) : Res T := do return u.bidi (← charOf (cs "bidirectional") a)
/-- code == " " -/
def isSpace (a : Arg) : Bool := a = .chr 32

def inA1 (u : Ucd) (a : Arg) : Res Bool := do
  if (← category u a) ≠ cs "Cn" then return false
  let c ← ord a
  if 0xFDD0 ≤ c ∧ c < 0xFDF0 then return false
  return !(c &&& 0xFFFF ∈ [0xFFFE, 0xFFFF])
def b1Set : List Nat := [173, 847, 6150, 6155, 6156, 6157, 8203, 8204, 8205, 8288, 65279] ++ List.range' 65024 16
def inB1 (a : Arg) : Res Bool := do return (← ord a) ∈ b1Set
/-- What map_table_b3() and map_table_b2() give: a text, or bytes, or a bytearray when arr is true -/
inductive Out
  | text (t : T)
  | bytes (arr : Bool) (b : List Nat)
  deriving DecidableEq, Repr
def lowerB (b : List Nat) : List Nat := b.map fun c => if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- code.lower(), for an argument that ord() takes -/
def lower : Arg → Out
  | .chr c => .text (UnicodeObj.toLowerFull c)
  | .bytes arr b => .bytes arr (lowerB b)
  | _ => .text []
def mapB3 (a : Arg) : Res Out := do
  match b3Exceptions.lookup (← ord a) with
  | some r => return .text r
  | none => return lower a
/-- map_table_b3() of a character -/
def b3 (c : Nat) : T := (b3Exceptions.lookup c).getD (UnicodeObj.toLowerFull c)
/-- map_table_b2() behind its first line, for a text al; the members of a text are characters, for which map_table_b3() is b3. -/
def b2 (u : Ucd) (al : T) : T :=
  let b := u.nfkc al
  let bl := (b.map b3).flatten
  let c := u.nfkc bl
  if b ≠ c then c else al
def mapB2 (u : Ucd) (a : Arg) : Res Out := do
  match ← mapB3 a with
  | .text al => return .text (b2 u al)
  | .bytes arr _ => .error (typeE (cs "normalize() argument 2 must be str, not " ++ bytesK arr))
def inC11 (a : Arg) : Res Bool := .ok (isSpace a)
def inC12 (u : Ucd) (a : Arg) : Res Bool := do return (← category u a) = cs "Zs" && !isSpace a
def inC11C12 (u : Ucd) (a : Arg) : Res Bool := do return (← category u a) = cs "Zs"
def inC21 (u : Ucd) (a : Arg) : Res Bool := do if (← ord a) < 128 then return (← category u a) = cs "Cc" else return false
def c22Specials : List Nat := [1757, 1807, 6158, 8204, 8205, 8232, 8233, 65279] ++ List.range' 8288 4 ++ List.range' 8298 6 ++ List.range' 65529 4 ++ List.range' 119155 8
def inC22 (u : Ucd) (a : Arg) : Res Bool := do
  let c ← ord a
  if c < 128 then return false
  if (← category u a) = cs "Cc" then return true
  return c ∈ c22Specials
def inC21C22 (u : Ucd) (a : Arg) : Res Bool := do if (← category u a) = cs "Cc" then return true else return (← ord a) ∈ c22Specials
def inC3 (u : Ucd) (a : Arg) : Res Bool := do return (← category u a) = cs "Co"
def inC4 (a : Arg) : Res Bool := do
  let c ← ord a
  if c < 0xFDD0 then return false
  if c < 0xFDF0 then return true
  return (← ord a) &&& 0xFFFF ∈ [0xFFFE, 0xFFFF]
def inC5 (u : Ucd) (a : Arg) : Res Bool := do return (← category u a) = cs "Cs"
def c6Set : List Nat := List.range' 65529 5
def inC6 (a : Arg) : Res Bool := do return (← ord a) ∈ c6Set
def c7Set : List Nat := List.range' 12272 12
def inC7 (a : Arg) : Res Bool := do return (← ord a) ∈ c7Set
def c8Set : List Nat := [832, 833, 8206, 8207] ++ List.range' 8234 5 ++ List.range' 8298 6
def inC8 (a : Arg) : Res Bool := do return (← ord a) ∈ c8Set
def c9Set : List Nat := [917505] ++ List.range' 917536 96
def inC9 (a : Arg) : Res Bool := do return (← ord a) ∈ c9Set
def inD1 (u : Ucd) (a : Arg) : Res Bool := do return (← bidirectional u a) ∈ [cs "R", cs "AL"]
def inD2 (u : Ucd) (a : Arg) : Res Bool := do return (← bidirectional u a) = cs "L"

end PyLean.TextLibs.Spr
