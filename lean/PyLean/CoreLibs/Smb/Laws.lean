import PyLean.CoreLibs.Smb.Model
import PyLean.CoreLibs.Gta.Laws

/-! What the functions of Python/structmember.c and Python/pystrcmp.c give (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Smb

open PyLean.Binary64 (F64)
open PyLean.CoreLibs.Gta (T B St Exc Op Call Num cs b8 utf8)

variable {O S : Type}

/-- Py_T_SHORT, INT, LONG, BYTE, UBYTE, USHORT, UINT, ULONG, LONGLONG, ULONGLONG and PYSSIZET, with the bytes that each has and its range -/
def ints : List (Nat × Nat × Int × Int) :=
  [(0, 2, -32768, 32767), (1, 4, -2147483648, 2147483647), (2, 8, -9223372036854775808, 9223372036854775807), (8, 1, -128, 127), (9, 1, 0, 255), (10, 2, 0, 65535), (11, 4, 0, 4294967295), (12, 8, 0, 18446744073709551615),
   (17, 8, -9223372036854775808, 9223372036854775807), (18, 8, 0, 18446744073709551615), (19, 8, -9223372036854775808, 9223372036854775807)]
/-- The k bytes b are those of the number n in two's complement, the lowest first. -/
def Is (b : B) (k : Nat) (n : Int) : Prop := b.length = k ∧ ∀ i, i < k → (b.getD i 0 : Int) = n / 256 ^ i % 256

section
variable (W : World O S) (ob : Ob O) (m : Member)
/-- Where the member is: with `_Py_AFTER_ITEMS` behind the items, whose size is rounded up to the next multiple of 8 -/
def Place (p : Nat) : Prop := (m.flags.testBit 4 = false → p = m.offset) ∧ (m.flags.testBit 4 = true → m.offset + ob.size * ob.item ≤ p ∧ p < m.offset + ob.size * ob.item + 8 ∧ (p - m.offset) % 8 = 0)
/-- The k bytes of the member, and the object at a PyObject * -/
def field (p k : Nat) (s : St O S) : B := ((raw s).drop p).take k
def pointer (p : Nat) (s : St O S) : Nat := little (field p 8 s)
structure GetAt (p : Nat) (s : St O S) (y : Option (Val O) × St O S) : Prop where
  relative : m.flags.testBit 3 = true → y = (none, s.setString "SystemError" (b8 "PyMember_GetOne used with Py_RELATIVE_OFFSET"))
  int : m.flags.testBit 3 = false → ∀ t ∈ ints, m.type = t.1 → ∃ n, t.2.2.1 ≤ n ∧ n ≤ t.2.2.2 ∧ Is (field p t.2.1 s) t.2.1 n ∧ y = (some (.int n), s)
  bool : m.flags.testBit 3 = false → m.type = 14 → y = (some (.bool (field p 1 s ≠ [0])), s)
  float : m.flags.testBit 3 = false → m.type = 3 → y = (some (.float (F64.ofBits (TextLibs.castFloatToDouble (little (field p 4 s))))), s)
  double : m.flags.testBit 3 = false → m.type = 4 → y = (some (.float (F64.ofBits (little (field p 8 s)))), s)
  string : m.flags.testBit 3 = false → m.type = 5 → (pointer p s = 0 → y = (some (.obj W.none), s)) ∧ (pointer p s ≠ 0 →
    (∀ t, strict (W.cstr (pointer p s) s) = some t → y = (some (.str t), s)) ∧ (strict (W.cstr (pointer p s) s) = none → y = (none, { s with cur := some (.undecodable (W.cstr (pointer p s) s)) })))
  inplace : m.flags.testBit 3 = false → m.type = 13 → ∀ b rest, (raw s).drop p = b ++ 0 :: rest → 0 ∉ b →
    (∀ t, strict b = some t → y = (some (.str t), s)) ∧ (strict b = none → y = (none, { s with cur := some (.undecodable b) }))
  char : m.flags.testBit 3 = false → m.type = 7 → ∀ c, field p 1 s = [c] → (c < 128 → y = (some (.str [Char.ofNat c]), s)) ∧ (128 ≤ c → y = (none, { s with cur := some (.undecodable [c]) }))
  object : m.flags.testBit 3 = false → m.type = 6 → (pointer p s = 0 → y = (some (.obj W.none), s)) ∧ (pointer p s ≠ 0 → y = (some (.obj (W.obj (pointer p s))), s))
  objectEx : m.flags.testBit 3 = false → m.type = 16 → (pointer p s = 0 → y = (none, s.format "AttributeError" (cs "'" ++ W.fullName ob.self s ++ cs "' object has no attribute '" ++ m.name ++ cs "'"))) ∧
    (pointer p s ≠ 0 → y = (some (.obj (W.obj (pointer p s))), s))
  none_ : m.flags.testBit 3 = false → m.type = 20 → y = (some (.obj W.none), s)
  other : m.flags.testBit 3 = false → m.type = 15 ∨ 20 < m.type → y = (none, s.setString "SystemError" (b8 "bad memberdescr type"))

/-- The bytes from p on are b, and all others are as they were. -/
def Poke (p : Nat) (b : B) (s s' : St O S) : Prop := s' = s.put 0 (.room (raw s')) ∧ (raw s').length = (raw s).length ∧ ∀ i, i < (raw s).length → (raw s').getD i 0 = if p ≤ i ∧ i < p + b.length then b.getD (i - p) 0 else (raw s).getD i 0
/-- The k bytes of the number n are written, all higher ones are lost; the object has to have these bytes still, behind the calls of the outside. -/
def Write (p k : Nat) (n : Int) (s : St O S) (K : St O S → Prop) : Prop := p + k ≤ (raw s).length → ∀ b s', Is b k n → Poke p b s s' → K s'
/-- A RuntimeWarning, behind which the call gives 0; when it raises, -1 -/
def Warned (t : String) (y : Bool × St O S) (s : St O S) : Prop := Call (W.warn "RuntimeWarning" (cs t) 1 s) (fun s => y = (false, s)) fun _ s => y = (true, s)
/-- The types that PyLong_AsLong() reads and that are smaller than a long, with their C names; the types of 8 bytes; the unsigned types that take a negative int with a warning -/
def small : List (Nat × String) := [(8, "char"), (9, "unsigned char"), (0, "short"), (10, "unsigned short"), (1, "int")]
def wide : List (Nat × (O → Op O S Int)) := [(2, W.asLong), (19, W.asSsize), (17, W.asLongLong)]
def big : List (Nat × (O → Op O S Int)) := [(11, W.asULong), (12, W.asULong), (18, W.asULongLong)]
structure SetAt (p : Nat) (v : Option O) (s : St O S) (y : Bool × St O S) : Prop where
  relative : m.flags.testBit 3 = true → y = (false, s.setString "SystemError" (b8 "PyMember_SetOne used with Py_RELATIVE_OFFSET"))
  readonly : m.flags.testBit 3 = false → m.flags.testBit 0 = true → y = (false, s.setString "AttributeError" (b8 "readonly attribute"))
  delete : m.flags.testBit 3 = false → m.flags.testBit 0 = false → v = none → m.type ≠ 6 → m.type ≠ 16 → y = (false, s.setString "TypeError" (b8 "can't delete numeric/char attribute"))
  bool : m.flags.testBit 3 = false → m.flags.testBit 0 = false → m.type = 14 → ∀ o, v = some o → (W.isBool o s = false → y = (false, s.setString "TypeError" (b8 "attribute value type must be bool"))) ∧
    (W.isBool o s = true → Write p 1 (if W.addr o = W.addr W.true_ then 1 else 0) s fun s => y = (true, s))
  small : m.flags.testBit 3 = false → m.flags.testBit 0 = false → ∀ t ∈ small, ∀ u ∈ ints, m.type = t.1 → u.1 = t.1 → ∀ o, v = some o →
    Num (W.asLong o s) (fun s => y = (false, s)) fun n s => Write p u.2.1 n s fun s => (u.2.2.1 ≤ n ∧ n ≤ u.2.2.2 → y = (true, s)) ∧ (¬(u.2.2.1 ≤ n ∧ n ≤ u.2.2.2) → Warned W ("Truncation of value to " ++ t.2) y s)
  wide : m.flags.testBit 3 = false → m.flags.testBit 0 = false → ∀ t ∈ wide W, m.type = t.1 → ∀ o, v = some o → Num (t.2 o s) (fun s => y = (false, s)) fun n s => Write p 8 n s fun s => y = (true, s)
  big : m.flags.testBit 3 = false → m.flags.testBit 0 = false → ∀ t ∈ big W, ∀ u ∈ ints, m.type = t.1 → u.1 = t.1 → ∀ o, v = some o → Call (W.index o s) (fun s => y = (false, s)) fun o s =>
    (W.negative o s = true → Num (W.asLong o s) (fun s => y = (false, s)) fun n s => Write p u.2.1 n s (Warned W "Writing negative value into unsigned field" y)) ∧
    (W.negative o s = false → Call (t.2 o s) (fun s => y = (false, s)) fun n s => (n = 18446744073709551615 ∧ s.cur ≠ none → y = (false, s)) ∧ (¬(n = 18446744073709551615 ∧ s.cur ≠ none) → Write p u.2.1 n s fun s =>
      (m.type = 11 ∧ u.2.2.2 < n → Warned W "Truncation of value to unsigned int" y s) ∧ (¬(m.type = 11 ∧ u.2.2.2 < n) → y = (true, s))))
  /-- -1.0 with an exception that is set counts as a failure. -/
  float : m.flags.testBit 3 = false → m.flags.testBit 0 = false → m.type = 3 ∨ m.type = 4 → ∀ o, v = some o → Call (W.asDouble o s) (fun s => y = (false, s)) fun x s => (x.bits = 0xbff0000000000000 ∧ s.cur ≠ none → y = (false, s)) ∧
    (¬(x.bits = 0xbff0000000000000 ∧ s.cur ≠ none) → (m.type = 3 → Write p 4 (TextLibs.castDoubleToFloat x.bits) s fun s => y = (true, s)) ∧ (m.type = 4 → Write p 8 x.bits s fun s => y = (true, s)))
  /-- v is NULL to delete; Py_T_OBJECT_EX refuses that when nothing is there. -/
  object : m.flags.testBit 3 = false → m.flags.testBit 0 = false → m.type = 6 ∨ m.type = 16 → Write p 8 ((v.map W.addr).getD 0 : Nat) s fun s' =>
    (v = none ∧ pointer p s = 0 ∧ m.type = 16 → y = (false, s'.setString "AttributeError" (utf8 m.name))) ∧ (¬(v = none ∧ pointer p s = 0 ∧ m.type = 16) → y = (true, s'))
  char : m.flags.testBit 3 = false → m.flags.testBit 0 = false → m.type = 7 → ∀ o, v = some o → let bad := fun (s : St O S) => y = (false, s.setString "TypeError" (b8 "bad argument type for built-in operation"))
    Call (W.asUtf8 o s) bad fun b s => (b.length ≠ 1 → bad s) ∧ (∀ c, b = [c] → p < (raw s).length → ∀ s', Poke p [c] s s' → y = (true, s'))
  string : m.flags.testBit 3 = false → m.flags.testBit 0 = false → m.type = 5 ∨ m.type = 13 → ∀ o, v = some o → y = (false, s.setString "TypeError" (b8 "readonly attribute"))
  other : m.flags.testBit 3 = false → m.flags.testBit 0 = false → m.type = 15 ∨ 19 < m.type → ∀ o, v = some o → y = (false, s.format "SystemError" (cs "bad memberdescr type for " ++ m.name))
end

/-- The first place where the two strings end or differ, upper and lower case being the same, or the last one of the first n; the answer is the difference of the bytes there. -/
def CmpAt (a b : B) (n : Option Nat) (y : Int) : Prop :=
  let c (l : B) (i : Nat) := lower (l.getD i 0)
  ∃ i, (∀ j, j < i → j < a.length ∧ j < b.length ∧ c a j = c b j) ∧ (∀ k, n = some k → i < k) ∧ (n = some (i + 1) ∨ a.length ≤ i ∨ b.length ≤ i ∨ c a i ≠ c b i) ∧ y = (c a i : Int) - c b i

structure Fns where
  offset : ∀ {O : Type}, Ob O → Member → Nat
  object : ∀ {O S : Type}, World O S → Ob O → Member → Nat → St O S → Option O × St O S
  get : ∀ {O S : Type}, World O S → Ob O → Member → St O S → Option (Val O) × St O S
  set : ∀ {O S : Type}, World O S → Ob O → Member → Option O → St O S → Bool × St O S
  ncmp : B → B → Int → Int
  icmp : B → B → Int
def fns : Fns where
  offset := getOffset_
  object W := memberGetObject_ W
  get W := getOne_ W
  set W := setOne_ W
  ncmp := mystrnicmp_
  icmp := mystricmp_

/-- How many bytes PyMember_GetOne() reads at the member for a type: none for Py_T_STRING_INPLACE (13; it has a NUL, as the field inplace says), `_Py_T_NONE` (20) and an unknown type -/
def reads : Nat → Nat
  | 7 => 1 | 8 => 1 | 9 => 1 | 14 => 1 | 0 => 2 | 10 => 2 | 1 => 4 | 3 => 4 | 11 => 4
  | 2 => 8 | 4 => 8 | 5 => 8 | 6 => 8 | 12 => 8 | 16 => 8 | 17 => 8 | 18 => 8 | 19 => 8 | _ => 0
/-- The memory of the object has bytes, and those that are read at p belong to it; with Py_RELATIVE_OFFSET none is read. -/
def Inside (m : Member) (p : Nat) (s : St O S) : Prop := (m.flags.testBit 3 = false → p + reads m.type ≤ (raw s).length) ∧ ∀ b ∈ raw s, b < 256
structure Law (F : Fns) : Prop where
  offset : ∀ {O : Type} (ob : Ob O) m, Place ob m (F.offset ob m)
  object : ∀ {O S : Type} (W : World O S) ob m p s, (pointer p s = 0 → F.object W ob m p s = (none, s.format "AttributeError" (cs "'" ++ W.fullName ob.self s ++ cs "' object has no attribute '" ++ m.name ++ cs "'"))) ∧
    (pointer p s ≠ 0 → F.object W ob m p s = (some (W.obj (pointer p s)), s))
  get : ∀ {O S : Type} (W : World O S) ob m s p, Place ob m p → Inside m p s → GetAt W ob m p s (F.get W ob m s)
  set : ∀ {O S : Type} (W : World O S) ob m v s p, Place ob m p → SetAt W m p v s (F.set W ob m v s)
  /-- a and b are strings without a NUL in them; a negative size acts as 1. -/
  ncmp : ∀ a b size, 0 ∉ a → 0 ∉ b → (size = 0 → F.ncmp a b size = 0) ∧ (size ≠ 0 → CmpAt a b (some (max 1 size).toNat) (F.ncmp a b size))
  icmp : ∀ a b, 0 ∉ a → 0 ∉ b → CmpAt a b none (F.icmp a b)
end PyLean.CoreLibs.Smb
