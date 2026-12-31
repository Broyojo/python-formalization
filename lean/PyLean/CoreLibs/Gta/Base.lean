import PyLean.CoreLibs.Blt.Base
import PyLean.TextLibs.Bits

/-! Python/getargs.c, CPython 3.15.2: what its functions see of the outside, the state of the thread, and texts and bytes -/

namespace PyLean.CoreLibs.Gta

open PyLean.Binary64 (F64)
export PyLean.CoreLibs.Blt (cutUtf8)

/-- The text of a C string in UTF-8, and bytes -/
abbrev T := List Char
abbrev B := List Nat
def cs (t : String) : T := t.toList
def utf8c (n : Nat) : B :=
  if n < 128 then [n] else if n < 2048 then [192 + n / 64, 128 + n % 64]
  else if n < 65536 then [224 + n / 4096, 128 + n / 64 % 64, 128 + n % 64] else [240 + n / 262144, 128 + n / 4096 % 64, 128 + n / 64 % 64, 128 + n % 64]
def utf8 (t : T) : B := t.flatMap fun c => utf8c c.toNat
def b8 (t : String) : B := utf8 (cs t)
/-- The text of UTF-8, `none` for bytes that end within a character; `need` more bytes belong to the character `acc`. -/
def decode : Nat → Nat → B → Option T
  | 0, _, [] => some []
  | _ + 1, _, [] => none
  | 0, _, b :: l => if b < 128 then (decode 0 0 l).map (Char.ofNat b :: ·) else if b < 192 then none else if b < 224 then decode 1 (b - 192) l
    else if b < 240 then decode 2 (b - 224) l else if b < 248 then decode 3 (b - 240) l else none
  | k + 1, acc, b :: l => if b < 128 ∨ 192 ≤ b then none else if k = 0 then (decode 0 0 l).map (Char.ofNat (acc * 64 + (b - 128)) :: ·) else decode k (acc * 64 + (b - 128)) l
/-- A number in decimal digits, and %zd -/
def nat (n : Nat) : T := (toString n).toList
def int (n : Int) : T := if n < 0 then '-' :: nat n.natAbs else nat n.natAbs

/-- An exception: one that is made here, by class and text; the UnicodeDecodeError of PyUnicode_FromString() for these bytes; or an object of the outside -/
inductive Exc (O : Type) | new (cls : String) (text : T) | undecodable (bytes : B) | out (e : O)
  deriving DecidableEq
/-- A Py_buffer: its object, NULL without one, the bytes, NULL without any, and whether it is readonly -/
structure Buf (O : Type) where
  obj : Option O
  data : Option B
  ro : Bool
  deriving DecidableEq
/-- What a target of the parsing holds: a number of a C type; float (its bits), double and Py_complex; an object; a pointer to the bytes that belong to an object, with a
NUL behind them; memory from PyMem_Malloc() or of the caller with these bytes and a NUL; NULL; a buffer; and a buffer that was released. -/
inductive Cell (O : Type) | num (ty : String) (n : Int) | flt (bits : Nat) | dbl (x : F64) | cpl (re im : F64) | obj (o : O) | str (o : O) (b : B) | fresh (b : B) | room (b : B) | null | buf (b : Buf O) | released
  deriving DecidableEq
/-- The exception that is set, the targets (the last write first), and everything else -/
structure St (O S : Type) where
  cur : Option (Exc O)
  mem : List (Nat × Cell O)
  out : S
  deriving DecidableEq
/-- A call of the outside: an answer, or an exception that it sets. It gets the whole state and can change it, also leave an exception set behind an answer. -/
abbrev Op (O S α : Type) := St O S → Except (Exc O) α × St O S

variable {O S α : Type}
def St.put (s : St O S) (p : Nat) (c : Cell O) : St O S := { s with mem := (p, c) :: s.mem }
def St.get (s : St O S) (p : Nat) : Cell O := ((s.mem.find? (·.1 = p)).map (·.2)).getD .null
/-- PyErr_Format(), whose text is this, PyErr_SetString() with these bytes, PyErr_Clear() -/
def St.format (s : St O S) (cls : String) (t : T) : St O S := { s with cur := some (.new cls t) }
def St.setString (s : St O S) (cls : String) (b : B) : St O S := { s with cur := some (match decode 0 0 b with | some t => .new cls t | none => .undecodable b) }
def St.clear (s : St O S) : St O S := { s with cur := none }

/-- What the C functions ask of the outside -/
structure World (O S : Type) where
  none : O
  /-- PyTuple_Check(), PyTuple_CheckExact(), its items; PyDict_Check(), PyDict_CheckExact(), its keys in order; PySequence_Check(), PyIndex_Check() -/
  isTuple : O → St O S → Bool
  tupleExact : O → St O S → Bool
  items : O → St O S → List O
  isDict : O → St O S → Bool
  dictExact : O → St O S → Bool
  keys : O → St O S → List O
  isSeq : O → St O S → Bool
  isIndex : O → St O S → Bool
  /-- PyUnicode_Check() and the code points, PyBytes_Check(), PyByteArray_Check() and the bytes -/
  isStr : O → St O S → Bool
  chars : O → St O S → List Nat
  isBytes : O → St O S → Bool
  isBytearray : O → St O S → Bool
  bytesOf : O → St O S → B
  /-- tp_name of the class of an object, %T, tp_name of a class; PyType_IsSubtype(Py_TYPE(o), c); bf_releasebuffer != NULL -/
  tpName : O → St O S → T
  fullName : O → St O S → T
  className : O → St O S → T
  isInstance : O → O → St O S → Bool
  releases : O → St O S → Bool
  /-- PyLong_AsLong(), PyLong_AsLongLong(), _PyNumber_Index(), PyLong_AsSsize_t(); PyLong_AsNativeBytes() with n bytes and the flags of getargs.c: the unsigned number
  that the n bytes hold, and how many bytes the int needs -/
  asLong : O → Op O S Int
  asLongLong : O → Op O S Int
  index : O → Op O S O
  asSsize : O → Op O S Int
  asNative : O → Nat → Op O S (Nat × Nat)
  /-- PyFloat_AsDouble(), PyComplex_AsCComplex(), PyObject_IsTrue() -/
  asDouble : O → Op O S F64
  asComplex : O → Op O S (F64 × F64)
  isTrue : O → Op O S Bool
  /-- PyUnicode_AsUTF8AndSize(), PyUnicode_AsEncodedString(), PyObject_GetBuffer() with PyBUF_SIMPLE or PyBUF_WRITABLE and the address of the Py_buffer, in which a call that fails can leave
  anything; PyBuffer_Release() of a buffer with an object -/
  asUtf8 : O → Op O S B
  encode : O → T → Op O S O
  getBuffer : O → Bool → Nat → Op O S (Buf O)
  release : Buf O → St O S → St O S
  /-- PyErr_WarnEx() and PyErr_WarnFormat(): class, text, level -/
  warn : String → T → Nat → Op O S Unit
  /-- PySequence_Size(), PySequence_Tuple() -/
  size : O → Op O S Int
  toTuple : O → Op O S O
  /-- a converter of 'O&' with an object, or NULL to clean up, and its address: its int -/
  convert : Nat → Option O → Nat → St O S → Int × St O S
  /-- PyMem_Malloc() of n bytes finds memory -/
  alloc : Nat → St O S → Bool
  /-- `__FILE__` of getargs.c -/
  file : T

/-- An argument behind the format: an address (0 for NULL), the name of an encoding, a class, a converter -/
inductive VA (O : Type) | adr (a : Nat) | enc (t : T) | typ (o : O) | conv (f : Nat)
  deriving DecidableEq
/-- An entry of the freelist: cleanup_ptr or cleanup_buffer with an address, or a converter -/
inductive Clean | ptr (a : Nat) | buf (a : Nat) | conv (f a : Nat)
  deriving DecidableEq
/-- Where the parsing is: the rest of the format, the rest of the arguments behind it, the freelist -/
structure Cur (O : Type) where
  f : T
  va : List (VA O)
  fr : List Clean
  deriving DecidableEq
/-- A message in msgbuf with the levels -/
structure Msg where
  text : B
  levels : List Nat
  deriving DecidableEq
/-- What the conversion of an item gives: NULL, with *p_format and *p_va moved on, or a message; the freelist grows in both cases. -/
inductive Got (O : Type) | ok (k : Cur O) | bad (m : Msg) (fr : List Clean)
  deriving DecidableEq
abbrev Step (O S : Type) := Cur O → St O S → Got O × St O S
/-- What a function that parses gives: 1, 0, or the end of the process by Py_FatalError() -/
inductive Ret | yes | no | fatal (t : String)
  deriving DecidableEq

def VA.toAdr : VA O → Nat | .adr a => a | _ => 0
def VA.toFn : VA O → Nat | .conv f => f | _ => 0
def adr (va : List (VA O)) : Nat := (va.headD (.adr 0)).toAdr
/-- Py_ISALPHA() -/
def alpha (c : Char) : Bool := ('a' ≤ c ∧ c ≤ 'z') ∨ ('A' ≤ c ∧ c ≤ 'Z')
end PyLean.CoreLibs.Gta
