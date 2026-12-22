import PyLean.Core
import PyLean.StrSearch.Model

/-!
Shared vocabulary of the `UnicodeObj` model (`Objects/unicodeobject.c`,
CPython 3.15.2).

A `str` is the list of its code points and a `bytes` the list of its byte
values. Code points are `Nat`, not `Char`: Python strings can hold lone
surrogates, which Lean's `Char` and `String` cannot. Every model that takes a
`Str` may assume the type invariant `Str.Valid` (each code point at most
0x10FFFF), and a property that needs it says so.
-/

namespace PyLean.UnicodeObj

open PyLean

abbrev Str := StrSearch.Seq
abbrev Bytes := StrSearch.Seq

/-- `MAX_UNICODE`, Objects/unicodeobject.c. -/
def maxUnicode : Nat := 0x10FFFF

/-- Type invariant of `str`: every element is a code point. -/
def Str.Valid (s : Str) : Prop := ∀ c ∈ s, c ≤ maxUnicode

/-- Type invariant of `bytes`. -/
def Bytes.Valid (b : Bytes) : Prop := ∀ c ∈ b, c < 256

/-- Largest code point, 0 for the empty string. -/
def maxCharOf (s : Str) : Nat := s.foldl max 0

/-- The four PEP 393 representations. `ascii` is compact-ASCII (1 byte per
character with `state.ascii` set). -/
inductive Kind where
  | ascii | ucs1 | ucs2 | ucs4
  deriving Repr, DecidableEq, Inhabited

/-- Bytes per character (`PyUnicode_KIND`). -/
def Kind.width : Kind → Nat
  | .ascii | .ucs1 => 1
  | .ucs2 => 2
  | .ucs4 => 4

/-- `PyUnicode_MAX_CHAR_VALUE`, Include/cpython/unicodeobject.h. -/
def Kind.maxChar : Kind → Nat
  | .ascii => 0x7f
  | .ucs1 => 0xff
  | .ucs2 => 0xffff
  | .ucs4 => 0x10ffff

/-- The kind selection of `PyUnicode_New`, unicodeobject.c:1278-1371. -/
def kindOfMax (maxchar : Nat) : Kind :=
  if maxchar < 128 then .ascii
  else if maxchar < 256 then .ucs1
  else if maxchar < 65536 then .ucs2
  else .ucs4

/-- The canonical kind of a string: what `_PyUnicode_CheckConsistency`
requires of every ready string. -/
def canonicalKind (s : Str) : Kind := kindOfMax (maxCharOf s)

/-- The code points of an ASCII Lean string literal. -/
def lit (s : String) : Str := s.toList.map Char.toNat

/-- Lower-case hexadecimal digit. -/
def hexLower (d : Nat) : Nat := if d < 10 then 48 + d else 87 + d

/-- `width` lower-case hex digits of `n`, most significant first. -/
def hexDigits (width n : Nat) : Str :=
  (List.range width).reverse.map fun i => hexLower ((n >>> (4 * i)) &&& 15)

/-- Render code points as a Lean string, for exception messages. Models only
pass valid scalar values here; anything else prints as U+FFFD. -/
def toLeanString (s : Str) : String :=
  String.ofList (s.map fun c => if c.isValidChar then Char.ofNat c else '�')

/-- The longest prefix of `cs` whose UTF-8 encoding fits in `n` bytes. -/
def utf8CutN : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: utf8CutN (n - c.utf8Size) cs else []

/-- `%.Ns` of `Py_TYPE(obj)->tp_name` in `PyErr_Format`: `unicode_fromformat_write_utf8`,
Objects/unicodeobject.c:2623-2661, reads at most `n` bytes and, when it stops at the limit
(:2633-2643), decodes with `pconsumed` set, which drops a UTF-8 sequence cut short there. A
`tp_name` is the UTF-8 of the type's name, with no NUL and no surrogate (`type_new` refuses both),
so the text shown is the longest prefix of whole characters whose UTF-8 fits in `n` bytes. -/
def tpCutS (n : Nat) (tp : String) : String := String.ofList (utf8CutN n tp.toList)

/-- A class as error messages print it. `name` is `tp_name`, which for a class made by a `class`
statement or `type()` is the UTF-8 of its `__name__` (and for a static type its C name). `%T` prints
`_PyType_GetFullyQualifiedName(type, '.')`, Objects/typeobject.c:1693-1724 (with
`PyUnicode_FromFormat` %T, Objects/unicodeobject.c:3049-3073): a static type's `tp_name`; a heap
type's `__qualname__`, after `__module__` and a dot unless the module is `builtins` or `__main__`
(:1712-1720). The defaults are a class defined at the top level of `__main__`, and they also give a
static type, whose `%T` is its `tp_name`. Scope limit: `__module__` is a `str` (the full case
analysis is `TName`/`typeFullName` of the `PyUnicode_FromFormat` model). -/
structure TpN where
  name : String
  module : String := "__main__"
  qualname : String := name
  deriving Repr, DecidableEq, Inhabited

instance : Coe String TpN := ⟨fun s => { name := s }⟩

/-- `%T` of an instance of the class (`_PyType_GetFullyQualifiedName`, typeobject.c:1693-1724). -/
def TpN.full (t : TpN) : String :=
  if t.module = "builtins" ∨ t.module = "__main__" then t.qualname else t.module ++ "." ++ t.qualname

end PyLean.UnicodeObj
