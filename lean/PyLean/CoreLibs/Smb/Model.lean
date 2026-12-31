import PyLean.CoreLibs.Gta.Model
import PyLean.TextLibs.Bits
import PyLean.UnicodeObj.CodecUtf8

/-! Python/structmember.c and Python/pystrcmp.c, CPython 3.15.2, as they are written -/

namespace PyLean.CoreLibs.Smb

open PyLean.Binary64 (F64)
open PyLean.CoreLibs.Gta

variable {O S : Type}

/-- What the functions of structmember.c ask of the outside, beside what those of getargs.c ask -/
structure World (O S : Type) extends Gta.World O S where
  /-- the number of a PyObject * and back; Py_True -/
  addr : O → Nat
  obj : Nat → O
  true_ : O
  isBool : O → St O S → Bool
  /-- _PyLong_IsNegative() of an int, PyLong_AsUnsignedLong(), PyLong_AsUnsignedLongLong() -/
  negative : O → St O S → Bool
  asULong : O → Op O S Int
  asULongLong : O → Op O S Int
  /-- the bytes from an address to the first NUL -/
  cstr : Nat → St O S → B

/-- PyMemberDef -/
structure Member where
  name : T
  type : Nat
  offset : Nat
  flags : Nat
  deriving DecidableEq
/-- The object: itself, Py_SIZE() and tp_itemsize -/
structure Ob (O : Type) where
  self : O
  size : Nat
  item : Nat
/-- The new or old object that PyMember_GetOne() gives -/
inductive Val (O : Type) | int (n : Int) | bool (b : Bool) | float (x : F64) | str (t : T) | obj (o : O)
  deriving DecidableEq

/-- The memory of the object is the target 0 of the state. -/
def raw (s : St O S) : B := match s.get 0 with | .room b => b | _ => []
def load (s : St O S) (at_ k : Nat) : B := ((raw s).drop at_).take k
def store (s : St O S) (at_ : Nat) (b : B) : St O S := s.put 0 (.room ((raw s).take at_ ++ b ++ (raw s).drop (at_ + b.length)))
/-- The number in bytes, the lowest first, and the two's complement of k bytes; the k bytes of a number that is cut to them -/
def little : B → Nat | [] => 0 | b :: l => b + 256 * little l
def signed (k n : Nat) : Int := if 2 ^ (8 * k - 1) ≤ n then (n : Int) - 2 ^ (8 * k) else n
def bytes : Nat → Int → B | 0, _ => [] | k + 1, n => (n % 256).toNat :: bytes k (n / 256)

section
variable (W : World O S) (ob : Ob O) (m : Member)
/-- _PyMember_GetOffset() (:24-33): `_Py_AFTER_ITEMS` is 16; the size of the items is rounded up to 8. -/
def getOffset_ : Nat := if m.flags &&& 16 ≠ 0 then m.offset + (ob.size * ob.item + 7) / 8 * 8 else m.offset
/-- member_get_object() (:12-22) -/
def memberGetObject_ (at_ : Nat) (s : St O S) : Option O × St O S :=
  let v := little (load s at_ 8)
  if v = 0 then (none, s.format "AttributeError" (['\''] ++ W.fullName ob.self s ++ cs "' object has no attribute '" ++ m.name ++ ['\''])) else (some (W.obj v), s)
/-- PyUnicode_FromString(), with the strict decoder of UnicodeObj -/
def strict (b : B) : Option T := match UnicodeObj.utf8Decode b .strict with | .ok l => some (l.map Char.ofNat) | .error _ => none
def fromString (b : B) (s : St O S) : Option (Val O) × St O S := match strict b with | some t => (some (.str t), s) | none => (none, { s with cur := some (.undecodable b) })
/-- PyMember_GetOne() (:35-147), of a build with the GIL -/
def getOne_ (s : St O S) : Option (Val O) × St O S :=
  if m.flags &&& 8 ≠ 0 then (none, s.setString "SystemError" (b8 "PyMember_GetOne used with Py_RELATIVE_OFFSET")) else
  let a := getOffset_ ob m
  let int (k : Nat) : Option (Val O) × St O S := (some (.int (signed k (little (load s a k)))), s)
  let uint (k : Nat) : Option (Val O) × St O S := (some (.int (little (load s a k))), s)
  match m.type with
  | 14 => (some (.bool (signed 1 (little (load s a 1)) ≠ 0)), s)
  | 8 => int 1
  | 9 => uint 1
  | 0 => int 2
  | 10 => uint 2
  | 1 => int 4
  | 11 => uint 4
  | 2 => int 8
  | 12 => uint 8
  | 19 => int 8
  | 3 => (some (.float (F64.ofBits (TextLibs.castFloatToDouble (little (load s a 4))))), s)
  | 4 => (some (.float (F64.ofBits (little (load s a 8)))), s)
  | 5 => if little (load s a 8) = 0 then (some (.obj W.none), s) else fromString (W.cstr (little (load s a 8)) s) s
  | 13 => fromString (((raw s).drop a).takeWhile (· ≠ 0)) s
  | 7 => fromString (load s a 1) s
  | 6 => (some (.obj (if little (load s a 8) = 0 then W.none else W.obj (little (load s a 8)))), s)
  | 16 => match memberGetObject_ W ob m a s with | (some o, s) => (some (.obj o), s) | (none, s) => (none, s)
  | 17 => int 8
  | 18 => uint 8
  | 20 => (some (.obj W.none), s)
  | _ => (none, s.setString "SystemError" (b8 "bad memberdescr type"))

/-- `n = PyLong_As...(v); if (n == -1 && PyErr_Occurred()) return -1;` -/
def num_ (r : Except (Exc O) Int × St O S) (k : Int → St O S → Bool × St O S) : Bool × St O S := match r with
  | (.error e, s) => (false, { s with cur := some e })
  | (.ok n, s) => if n = -1 ∧ s.cur.isSome = true then (false, s) else k n s
/-- WARN, then 0 -/
def warn_ (t : String) (s : St O S) : Bool × St O S := match W.warn "RuntimeWarning" (cs t) 1 s with
  | (.error e, s) => (false, { s with cur := some e })
  | (.ok _, s) => (true, s)
/-- A type that is read with PyLong_AsLong() and cut to k bytes, with a warning outside lo to hi -/
def cut_ (a k : Nat) (lo hi : Int) (t : String) (v : O) (s : St O S) : Bool × St O S := num_ (W.asLong v s) fun n s =>
  let s := store s a (bytes k n)
  if hi < n ∨ n < lo then warn_ W ("Truncation of value to " ++ t) s else (true, s)
/-- An unsigned type: a negative int goes through PyLong_AsLong(), another one through `as`. -/
def unsigned_ (a k : Nat) (as : O → Op O S Int) (v : O) (cut : Bool) (s : St O S) : Bool × St O S := match W.index v s with
  | (.error e, s) => (false, { s with cur := some e })
  | (.ok v, s) =>
    if W.negative v s = true then num_ (W.asLong v s) fun n s => warn_ W "Writing negative value into unsigned field" (store s a (bytes k n))
    else match as v s with
      | (.error e, s) => (false, { s with cur := some e })
      | (.ok n, s) =>
        -- (unsigned long)-1
        if n = 18446744073709551615 ∧ s.cur.isSome = true then (false, s) else
        let s := store s a (bytes k n)
        if cut = true ∧ 4294967295 < n then warn_ W "Truncation of value to unsigned int" s else (true, s)
/-- `x = PyFloat_AsDouble(v); if (x == -1 && PyErr_Occurred()) return -1;` -/
def dbl_ (v : O) (s : St O S) (k : F64 → St O S → Bool × St O S) : Bool × St O S := match W.asDouble v s with
  | (.error e, s) => (false, { s with cur := some e })
  | (.ok x, s) => if x.bits = 0xbff0000000000000 ∧ s.cur.isSome = true then (false, s) else k x s
/-- The switch of PyMember_SetOne() (:176-391) for the address a -/
def setType_ (a : Nat) (v : Option O) (s : St O S) : Bool × St O S :=
  let o := v.getD W.none
  let object : Bool × St O S :=
    let old := little (load s a 8)
    let s := store s a (bytes 8 ((v.map W.addr).getD 0))
    if v.isNone = true ∧ old = 0 ∧ m.type = 16 then (false, s.setString "AttributeError" (utf8 m.name)) else (true, s)
  let wide (r : Except (Exc O) Int × St O S) : Bool × St O S := num_ r fun n s => (true, store s a (bytes 8 n))
  match m.type with
  | 14 =>
    if W.isBool o s = false then (false, s.setString "TypeError" (b8 "attribute value type must be bool"))
    else (true, store s a [if W.addr o = W.addr W.true_ then 1 else 0])
  | 8 => cut_ W a 1 (-128) 127 "char" o s
  | 9 => cut_ W a 1 0 255 "unsigned char" o s
  | 0 => cut_ W a 2 (-32768) 32767 "short" o s
  | 10 => cut_ W a 2 0 65535 "unsigned short" o s
  | 1 => cut_ W a 4 (-2147483648) 2147483647 "int" o s
  | 11 => unsigned_ W a 4 W.asULong o true s
  | 2 => wide (W.asLong o s)
  | 12 => unsigned_ W a 8 W.asULong o false s
  | 19 => wide (W.asSsize o s)
  | 3 => dbl_ W o s fun x s => (true, store s a (bytes 4 (TextLibs.castDoubleToFloat x.bits)))
  | 4 => dbl_ W o s fun x s => (true, store s a (bytes 8 x.bits))
  | 6 => object
  | 16 => object
  | 7 => match W.asUtf8 o s with
    | (.ok [c], s) => (true, store s a [c])
    | (_, s) => (false, s.setString "TypeError" (b8 "bad argument type for built-in operation"))
  | 5 => (false, s.setString "TypeError" (b8 "readonly attribute"))
  | 13 => (false, s.setString "TypeError" (b8 "readonly attribute"))
  | 17 => wide (W.asLongLong o s)
  | 18 => unsigned_ W a 8 W.asULongLong o false s
  | _ => (false, s.format "SystemError" (cs "bad memberdescr type for " ++ m.name))
/-- PyMember_SetOne() (:155-392); v is NULL to delete. -/
def setOne_ (v : Option O) (s : St O S) : Bool × St O S :=
  if m.flags &&& 8 ≠ 0 then (false, s.setString "SystemError" (b8 "PyMember_SetOne used with Py_RELATIVE_OFFSET")) else
   if m.flags &&& 1 ≠ 0 then (false, s.setString "AttributeError" (b8 "readonly attribute")) else
  if v.isNone = true ∧ m.type ≠ 16 ∧ m.type ≠ 6 then (false, s.setString "TypeError" (b8 "can't delete numeric/char attribute")) else
  setType_ W m (getOffset_ ob m) v s
end

/-! ### Python/pystrcmp.c -/

/-- Py_TOLOWER() -/
def lower (c : Nat) : Nat := if 65 ≤ c ∧ c ≤ 90 then c + 32 else c
/-- PyOS_mystrnicmp() (:6-19): the strings without their NULs -/
def nloop_ : Int → B → B → Int
  | size, a, b =>
    let size := size - 1
    match a, b with
    | x :: a, y :: b => if 0 < size ∧ x ≠ 0 ∧ y ≠ 0 ∧ lower x = lower y then nloop_ size a b else (lower x : Int) - lower y
    | a, b => (lower (a.headD 0) : Int) - lower (b.headD 0)
def mystrnicmp_ (a b : B) (size : Int) : Int := if size = 0 then 0 else nloop_ size a b
/-- PyOS_mystricmp() (:21-30) -/
def mystricmp_ : B → B → Int
  | x :: a, y :: b => if x ≠ 0 ∧ y ≠ 0 ∧ lower x = lower y then mystricmp_ a b else (lower x : Int) - lower y
  | a, b => (lower (a.headD 0) : Int) - lower (b.headD 0)
end PyLean.CoreLibs.Smb
