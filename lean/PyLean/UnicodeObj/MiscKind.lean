import PyLean.UnicodeObj.CapiWide
import PyLean.UnicodeObj.ObjectWriterProps

/-!
Three small functions of Objects/unicodeobject.c (CPython 3.15.2):

* `unicode_invalid_character(exc, ch)` (:1587-1593), new in 3.15: the error for a character above
  U+10FFFF. In a release build its only caller is `find_maxchar_surrogates` (:1630-1633, with
  `PyExc_ValueError`); the calls with `PyExc_SystemError` (:2241, :2294) are inside `#ifdef Py_DEBUG`.
* `PyUnicode_KIND(op)` (:15088-15096) and `PyUnicode_DATA(op)` (:15098-15106), the exported
  functions behind the macros (`#undef` at :15088 and :15098): both refuse a non-`str` with
  `TypeError('expect str, got %T')`.

`%T` is `_PyType_GetFullyQualifiedName(Py_TYPE(op), '.')`: the qualified name, with the module and
a dot in front unless the module is `builtins`. A non-`str` argument is modelled by that name.
A `str` is `CapiNew.UObj`: its stored kind and units, exact or a subclass instance; the kind is not
assumed canonical (`PyUnicode_New` with a wider `maxchar` makes such strings).
-/

namespace PyLean.UnicodeObj.MiscKind

open PyLean PyLean.UnicodeObj PyLean.UnicodeObj.CapiNew

/-! ## `unicode_invalid_character` -/

/-- `unicode_invalid_character(exc, ch)`, :1587-1593: `PyErr_Format(exc, "character U+%x is not in
range [U+0000; U+%x]", ch, MAX_UNICODE)`. `exc` is the class, given by the constructor of its
message; `%x` of an unsigned value is lowercase hexadecimal with no padding (`hexPlain`). -/
def unicodeInvalidCharacter (exc : String → PyExc) (ch : Nat) : PyExc :=
  exc s!"character U+{hexPlain ch} is not in range [U+0000; U+{hexPlain maxUnicode}]"

/-- `find_maxchar_surrogates` for a four-byte `wchar_t` (:1608-1637) with the error built by
`unicode_invalid_character(PyExc_ValueError, ch)` (:1631), the release-build caller. -/
def findMaxcharC : Str → Nat → Py Nat
  | [], m => .ok m
  | ch :: t, m =>
    if ch > m then                                                      -- :1628
      if ch > maxUnicode then .error (unicodeInvalidCharacter .valueError ch)  -- :1630-1633
      else findMaxcharC t ch
    else findMaxcharC t m

/-! ## `PyUnicode_KIND` and `PyUnicode_DATA` -/

/-- The argument: a `str` (exact or subclass instance) or another object, by the fully qualified
name of its type. -/
inductive KArg where
  | str (o : UObj)
  | other (fqName : String)
  deriving Repr, DecidableEq

/-- `PyErr_Format(PyExc_TypeError, "expect str, got %T", op)`. -/
def expectStr (fqName : String) : PyExc := .typeError s!"expect str, got {fqName}"

/-- `state.kind`: 1 for the ASCII and Latin-1 kinds, 2, 4. -/
def kindCode (k : Kind) : Int := k.width

/-- `PyUnicode_KIND(op)`, :15088-15096: the value returned and the exception set. -/
def pyUnicodeKind : KArg → Int × Option PyExc
  | .other n => (-1, some (expectStr n))                                -- :15091-15094
  | .str o => (kindCode o.kind, none)                                   -- :15095

/-- `PyUnicode_DATA(op)`, :15098-15106: what the returned pointer addresses (the units in the
stored kind and the NUL after them, `_PyUnicode_DATA`), or `NULL`, and the exception set. -/
def pyUnicodeData : KArg → Option Str × Option PyExc
  | .other n => (none, some (expectStr n))                              -- :15101-15104
  | .str o => (some (o.units ++ [0]), none)                             -- :15105

/-! ## Properties -/

/-- `unicode_invalid_character` in its release-build caller, for every array of `wchar_t` units
(each read as its `Py_UCS4` value, so a negative `wchar_t` is above U+10FFFF) and every running
maximum that is a code point: the scan fails exactly when some unit is above U+10FFFF, and the
error is a `ValueError` naming the first such unit in lowercase hexadecimal with no padding and the
limit as `10ffff`, which is the message the existing models of `PyUnicode_FromWideChar` and
`PyUnicodeWriter_WriteWideChar` raise (`wideError`). Rejected: a `SystemError` (the debug-build
calls), the running maximum or the last bad unit named, upper-case or zero-padded digits. -/
def InvalidCharacterSpec : Prop :=
  ∀ (t : Str) (m : Nat), m ≤ maxUnicode →
    findMaxcharC t m =
      (match t.find? (· > maxUnicode) with
       | some c => .error (.valueError s!"character U+{hexPlain c} is not in range [U+0000; U+10ffff]")
       | none => .ok (t.foldl max m)) ∧
    findMaxcharC t m = findMaxcharSurrogates t m

theorem hexPlain_max : hexPlain maxUnicode = "10ffff" := by decide

theorem invalid_eq_wide (ch : Nat) : unicodeInvalidCharacter .valueError ch = wideError ch := by
  unfold unicodeInvalidCharacter wideError
  rw [hexPlain_max]
  have h : (" is not in range [U+0000; U+" ++ "10ffff" ++ "]" : String) =
      " is not in range [U+0000; U+10ffff]" := by decide
  simp only [toString, String.append_assoc] at h ⊢
  rw [h]

theorem findMaxC_eq (t : Str) (m : Nat) : findMaxcharC t m = findMaxcharSurrogates t m := by
  induction t generalizing m with
  | nil => rfl
  | cons ch t ih =>
    simp only [findMaxcharC, findMaxcharSurrogates, ih, invalid_eq_wide]

theorem invalidCharacterSpec_proven : InvalidCharacterSpec := by
  intro t m hm
  refine ⟨?_, findMaxC_eq t m⟩
  rw [findMaxC_eq, findMax_spec t m hm]
  rfl

/-- `PyUnicode_KIND` and `PyUnicode_DATA` for every object: a `str` or an instance of a subclass
gives its stored kind (1 for ASCII and Latin-1, 2, 4: what `PyUnicode_New` chose, not recomputed
from the characters) with no exception, and the data pointer addresses its units in that kind with
a NUL after them; when the kind is the canonical one (every `str` Python code makes), 1, 2 and 4
mean the largest character is below 256, below 65536, and above that. Any other object gives -1 or
`NULL` and `TypeError('expect str, got <fully qualified type name>')` (`%T`: the module is left out
for `builtins` and `__main__`, so `int`, `MiscOther`, `fractions.Fraction`). Rejected:
`PyUnicode_CheckExact` (a subclass refused), the kind recomputed from the characters (a string made
by `PyUnicode_New(n, 0xffff)` holding ASCII is 2), 0 for the ASCII kind, `tp_name` in the message,
no exception set for a non-`str`. -/
def KindDataSpec : Prop :=
  (∀ n : String, pyUnicodeKind (.other n) = (-1, some (.typeError s!"expect str, got {n}")) ∧
    pyUnicodeData (.other n) = (none, some (.typeError s!"expect str, got {n}"))) ∧
  (∀ o : UObj,
    pyUnicodeKind (.str o) = ((o.kind.width : Int), none) ∧
    pyUnicodeData (.str o) = (some (o.units ++ [0]), none) ∧
    (o.kind = canonicalKind o.units →
      ((pyUnicodeKind (.str o)).1 = 1 ↔ maxCharOf o.units < 256) ∧
      ((pyUnicodeKind (.str o)).1 = 2 ↔ 256 ≤ maxCharOf o.units ∧ maxCharOf o.units < 65536) ∧
      ((pyUnicodeKind (.str o)).1 = 4 ↔ 65536 ≤ maxCharOf o.units)))

theorem kindDataSpec_proven : KindDataSpec := by
  refine ⟨fun n => ⟨rfl, rfl⟩, fun o => ⟨rfl, rfl, fun hc => ?_⟩⟩
  simp only [pyUnicodeKind, kindCode, hc, canonicalKind, kindOfMax]
  by_cases h1 : maxCharOf o.units < 128
  · simp [h1, Kind.width]; omega
  · by_cases h2 : maxCharOf o.units < 256
    · simp [h1, h2, Kind.width]; omega
    · by_cases h3 : maxCharOf o.units < 65536
      · simp [h1, h2, h3, Kind.width]; omega
      · simp [h1, h2, h3, Kind.width]; omega

/-! ## Wrong functions -/

/-- A string stored in the two-byte kind that holds only ASCII, as `PyUnicode_New(1, 0xffff)` makes. -/
def wideAscii : UObj := { kind := .ucs2, units := [97] }

/-- A subclass instance. -/
def subAb : UObj := { kind := .ascii, units := [97, 98], exact := false }

/-- `PyUnicode_KIND` with `PyUnicode_CheckExact`, with the kind recomputed from the characters, and
with 0 for the ASCII kind; each fails `KindDataSpec`. -/
def kindExact : KArg → Int × Option PyExc
  | .str o => if o.exact then (kindCode o.kind, none) else (-1, some (expectStr "str"))
  | .other n => (-1, some (expectStr n))

def kindCanon : KArg → Int × Option PyExc
  | .str o => (kindCode (canonicalKind o.units), none)
  | .other n => (-1, some (expectStr n))

def kindZeroAscii : KArg → Int × Option PyExc
  | .str o => (if o.kind = .ascii then 0 else kindCode o.kind, none)
  | .other n => (-1, some (expectStr n))

theorem kind_wrong_rejected :
    kindExact (.str subAb) ≠ ((subAb.kind.width : Int), none) ∧
    kindCanon (.str wideAscii) ≠ ((wideAscii.kind.width : Int), none) ∧
    kindZeroAscii (.str subAb) ≠ ((subAb.kind.width : Int), none) := by
  decide

end PyLean.UnicodeObj.MiscKind
