import PyLean.CoreLibs.Easy.Core

/-! C functions that read or write one field, or give a constant, over a memory of objects with named fields. -/

namespace PyLean.CoreLibs.Easy.C

/-- Memory: at each address the integer fields, the pointer fields (none is NULL) and the `char *` fields; the address of `Py_None`; and whether an allocation works. -/
structure Mem where
  i : Nat → String → Int
  p : Nat → String → Option Nat
  t : Nat → String → String
  none : Nat
  room : Bool
/-- What a function gives: a C integer or none for `void`; a pointer; a `char *`; the address of a static object; the address of a field; a new object; NULL with a MemoryError set. -/
inductive Out where
  | void | c (n : Int) | ptr (a : Option Nat) | chars (t : String) | static (name : String) | int (n : Int) | str (t : String) | float (bits : Int)
  /-- `&a->f`, where the first argument is at the address `a`: another address for another `a`. -/
  | addr (a : Nat) (f : String)
  | tuple1 (x : Out) | dec (sign : Nat) (digits : Nat) (exp : Int) | noMemory
  deriving DecidableEq, Repr
/-- A C function: the address of its first argument, the addresses of the others, and the memory before and after. -/
abbrev Fn := Nat → List Nat → Mem → Out × Mem

/-- `PyLong_FromLong`: the ints from -5 to 1024 exist already (`Include/internal/pycore_runtime_structs.h:97-98`); any other one is allocated. -/
def newInt (n : Int) (m : Mem) : Out := if -5 ≤ n ∧ n < 1025 ∨ m.room = true then .int n else .noMemory
/-- A new object, or NULL. -/
def fresh (o : Out) (m : Mem) : Out := if m.room then o else .noMemory
/-- `PyUnicode_FromString` of an ASCII text: the empty str and the str of one character exist already; any other one is allocated (`Objects/unicodeobject.c:2042-2051`, 5314-5327). -/
def newStr (t : String) (m : Mem) : Out := if t.length ≤ 1 then .str t else fresh (.str t) m
def pyBool (b : Bool) : Out := .static (if b then "True" else "False")
/-- An int of the cache cannot fail. -/
def Small : Prop := ∀ n m, -5 ≤ n → n < 1025 → newInt n m = .int n
theorem small : Small := fun n m h g => by simp [newInt, h, g]
def Mem.setP (m : Mem) (a : Nat) (n : String) (v : Option Nat) : Mem := { m with p := fun b k => if b = a ∧ k = n then v else m.p b k }

/-- `PyUnicode_READ(kind, data, pos)` on a little-endian machine: `d` is the bytes at `data`. -/
def read (kind : Nat) (d : Nat → Nat) (pos : Nat) : Nat :=
  if kind = 1 then d pos else if kind = 2 then d (2 * pos) + 256 * d (2 * pos + 1)
  else d (4 * pos) + 256 * d (4 * pos + 1) + 65536 * d (4 * pos + 2) + 16777216 * d (4 * pos + 3)
/-- `_Py_ascii_whitespace`, `Objects/unicodeobject.c:381`. -/
def asciiTable : List Nat := [
  0, 0, 0, 0, 0, 0, 0, 0,  0, 1, 1, 1, 1, 1, 0, 0,  0, 0, 0, 0, 0, 0, 0, 0,  0, 0, 0, 0, 1, 1, 1, 1,
  1, 0, 0, 0, 0, 0, 0, 0,  0, 0, 0, 0, 0, 0, 0, 0,  0, 0, 0, 0, 0, 0, 0, 0,  0, 0, 0, 0, 0, 0, 0, 0] ++ List.replicate 64 0
/-- The cases of `_PyUnicode_IsWhitespace`, `Objects/unicodetype_db.h:6546-6581`. -/
def spaces : List Nat := [0x9, 0xA, 0xB, 0xC, 0xD, 0x1C, 0x1D, 0x1E, 0x1F, 0x20, 0x85, 0xA0, 0x1680, 0x2000, 0x2001, 0x2002, 0x2003, 0x2004, 0x2005, 0x2006, 0x2007,
  0x2008, 0x2009, 0x200A, 0x2028, 0x2029, 0x202F, 0x205F, 0x3000]
/-- `Py_UNICODE_ISSPACE`, `Include/cpython/unicodeobject.h:742-747`. -/
def isspace (ch : Nat) : Nat := if ch < 128 then asciiTable.getD ch 0 else if spaces.contains ch then 1 else 0
/-- `is_space`, `Modules/_decimal/_decimal.c:2255-2260`. -/
def is_space (kind : Nat) (d : Nat → Nat) (pos : Nat) : Nat := isspace (read kind d pos)
/-- 1 for the 29 white space characters and 0 for every other one: the short table for ASCII and the switch agree. -/
def IsSpace : Prop := ∀ kind d pos, is_space kind d pos = if read kind d pos ∈ spaces then 1 else 0
theorem isSpace : IsSpace := by
  intro kind d pos
  unfold is_space isspace
  generalize read kind d pos = ch
  by_cases h : ch < 128
  · rw [if_pos h]
    have : ∀ c < 128, asciiTable.getD c 0 = if c ∈ spaces then 1 else 0 := by decide
    exact this ch h
  · rw [if_neg h]; simp

/-! ### Wrong functions -/

/-- A memory where the field `n` is 1 and the others 0; the address 5 is a copy of every other one. -/
def m1 (n : String) : Mem := ⟨fun _ k => if k = n then 1 else 0, fun _ k => if k = n then some 1 else none, fun _ k => if k = n then "a" else "", 9, true⟩
/-- For a read of the field `n`: not a read of another field, a constant or the address of the object. A function that also writes is not one that leaves the memory as it is.
An identity test is not the equality of what is in the objects. -/
def CPins : Prop :=
  (∀ n k, n ≠ k → ¬ (∀ self (m : Mem), newInt (m.i self k) m = newInt (m.i self n) m) ∧ ¬ (∀ self (m : Mem), m.i self k = m.i self n) ∧
    ¬ (∀ self (m : Mem), m.p self k = m.p self n) ∧ ¬ (∀ self (m : Mem), m.t self k = m.t self n)) ∧
  (∀ n (o : Out), ¬ (∀ self (m : Mem), o = newInt (m.i self n) m) ∧ ¬ (∀ self (m : Mem), o = .c (m.i self n)) ∧ ¬ (∀ self (m : Mem), o = .ptr (m.p self n))) ∧
  (∀ n, ¬ (∀ self (m : Mem), Out.ptr (some self) = .ptr (m.p self n))) ∧
  (∀ (o : Out) n v, ¬ (∀ self (m : Mem), (o, m.setP self n v) = (o, m))) ∧
  ¬ (∀ (a b : Nat) (m : Mem), pyBool (decide (∀ n, n ∈ ["value"] → m.i a n = m.i b n)) = pyBool (decide (a = b)))
theorem cPins : CPins := by
  refine ⟨fun n k e => ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun n o => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun n h => ?_, fun o n v h => ?_, fun h => ?_⟩
  · have := h 0 (m1 n); simp [m1, newInt, Ne.symm e] at this
  · have := h 0 (m1 n); simp [m1, Ne.symm e] at this
  · have := h 0 (m1 n); simp [m1, Ne.symm e] at this
  · have := h 0 (m1 n); simp [m1, Ne.symm e] at this
  · have := (h 0 (m1 n)).symm.trans (h 0 { m1 n with i := fun _ _ => 0 }); simp [m1, newInt] at this
  · have := (h 0 (m1 n)).symm.trans (h 0 { m1 n with i := fun _ _ => 0 }); simp [m1] at this
  · have := (h 0 (m1 n)).symm.trans (h 0 { m1 n with p := fun _ _ => none }); simp [m1] at this
  · have := h 0 (m1 n); simp [m1] at this
  · cases v with
    | none => have := congrArg (fun x => x.2.p 0 n) (h 0 (m1 n)); simp [m1, Mem.setP] at this
    | some v => have := congrArg (fun x => x.2.p 0 n) (h 0 { m1 n with p := fun _ _ => none }); simp [Mem.setP] at this
  · have := h 0 1 (m1 "value"); revert this; decide
end PyLean.CoreLibs.Easy.C
