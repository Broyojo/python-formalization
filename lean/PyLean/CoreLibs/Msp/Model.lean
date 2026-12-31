import PyLean.CoreLibs.Smb.Model

/-! Python/modsupport.c, CPython 3.15.2, as it is written: the two converters, what puts an object into a module, PyABIInfo_Check() and the version numbers -/

namespace PyLean.CoreLibs.Msp

open PyLean.CoreLibs.Gta

variable {O S : Type}

/-- What these functions ask of the outside, beside what those of getargs.c ask -/
structure World (O S : Type) extends Gta.World O S where
  /-- PyNumber_AsSsize_t(o, PyExc_OverflowError) -/
  asIndexSize : O → Op O S Int
  /-- PyModule_Check(), the dict of a module, the name of a module in the text of an exception -/
  isModule : O → St O S → Bool
  dictOf : O → St O S → Option O
  modName : O → St O S → T
  /-- PyDict_SetItemString() with the dict, the bytes of the name and the value; Py_DECREF() -/
  setItem : O → B → O → Op O S Unit
  decref : O → St O S → St O S
  /-- PyLong_FromLong(), PyUnicode_FromString() -/
  fromLong : Int → Op O S O
  fromString : B → Op O S O
  /-- _PyType_IsReady(), PyType_Ready(), tp_name of a class -/
  ready : O → St O S → Bool
  makeReady : O → Op O S Unit
  nameOf : O → St O S → B
  /-- The steps of a PyUnicodeWriter that need memory: made, a text written, finished -/
  create : Op O S Unit
  write : T → Op O S Unit
  finish : Op O S Unit

/-- PyABIInfo: the fields of 8, 8, 16, 32 and 32 bits -/
structure Abi where
  major : Nat
  minor : Nat
  flags : Nat
  build : Nat
  abi : Nat
  deriving DecidableEq

section
variable (W : World O S)
/-- _Py_convert_optional_to_ssize_t() (:14-35); the second argument is the address of the target. -/
def convert_ (o : O) (none? : Bool) (p : Nat) (s : St O S) : Bool × St O S :=
  if none? = true then (true, s)
  else if W.isIndex o s = true then match W.asIndexSize o s with
    | (.error e, s) => (false, { s with cur := some e })
    | (.ok n, s) => if n = -1 ∧ s.cur.isSome = true then (false, s) else (true, s.put p (.num "Py_ssize_t" n))
  else (false, s.format "TypeError" (cs "argument should be integer or None, not '" ++ cutUtf8 200 (W.tpName o s) ++ ['\'']))
/-- `*((Py_ssize_t *)result)` -/
def num (c : Cell O) : Int := match c with | .num _ n => n | _ => 0
/-- _Py_convert_optional_to_non_negative_ssize_t() (:37-48) -/
def convertNonNeg_ (o : O) (none? : Bool) (p : Nat) (s : St O S) : Bool × St O S := match convert_ W o none? p s with
  | (false, s) => (false, s)
  | (true, s) => if none? = false ∧ num (s.get p) < 0 then (false, s.setString "ValueError" (b8 "argument cannot be negative")) else (true, s)

/-- `return call(...)` of a call that gives 0, or -1 with an exception -/
def answer (r : Except (Exc O) Unit × St O S) : Bool × St O S := match r with
  | (.error e, s) => (false, { s with cur := some e })
  | (.ok _, s) => (true, s)
/-- PyModule_AddObjectRef() (:601-627) -/
def addObjectRef_ (mod : O) (name : B) (value : Option O) (s : St O S) : Bool × St O S :=
  if W.isModule mod s = false then (false, s.setString "TypeError" (b8 "PyModule_AddObjectRef() first argument must be a module"))
  else match value with
    | none => (false, if s.cur.isNone = true then s.setString "SystemError" (b8 "PyModule_AddObjectRef() must be called with an exception raised if value is NULL") else s)
    | some v => match W.dictOf mod s with
      | none => (false, s.format "SystemError" (cs "module '" ++ W.modName mod s ++ cs "' has no __dict__"))
      | some d => answer (W.setItem d name v s)
/-- PyModule_Add() (:629-635) -/
def add_ (mod : O) (name : B) (value : Option O) (s : St O S) : Bool × St O S :=
  let (res, s) := addObjectRef_ W mod name value s
  (res, match value with | some v => W.decref v s | none => s)
/-- PyModule_AddObject() (:637-645); a value that is NULL never comes to Py_DECREF(). -/
def addObject_ (mod : O) (name : B) (value : Option O) (s : St O S) : Bool × St O S :=
  let (res, s) := addObjectRef_ W mod name value s
  if res = true then (res, match value with | some v => W.decref v s | none => s) else (res, s)
/-- A new object, or NULL with an exception -/
def new_ (r : Except (Exc O) O × St O S) : Option O × St O S := match r with
  | (.error e, s) => (none, { s with cur := some e })
  | (.ok o, s) => (some o, s)
/-- PyModule_AddIntConstant() (:647-651), PyModule_AddStringConstant() (:653-657) -/
def addInt_ (mod : O) (name : B) (value : Int) (s : St O S) : Bool × St O S := let (o, s) := new_ (W.fromLong value s); add_ W mod name o s
def addString_ (mod : O) (name : B) (value : B) (s : St O S) : Bool × St O S := let (o, s) := new_ (W.fromString value s); add_ W mod name o s
/-- _PyType_Name(): behind the last '.' -/
def typeName (b : B) : B := (b.reverse.takeWhile (· ≠ 46)).reverse
/-- PyModule_AddType() (:659-670) -/
def addType_ (mod type : O) (s : St O S) : Bool × St O S :=
  let go (s : St O S) := addObjectRef_ W mod (typeName (W.nameOf type s)) (some type) s
  if W.ready type s = false then match W.makeReady type s with
    | (.error e, s) => (false, { s with cur := some e })
    | (.ok _, s) => go s
  else go s

/-- `if (call(...) < 0) return -1;` -/
def step (r : Except (Exc O) Unit × St O S) (k : St O S → Bool × St O S) : Bool × St O S := match r with
  | (.error e, s) => (false, { s with cur := some e })
  | (.ok _, s) => k s
/-- _abiinfo_raise() (:672-704) with the text that the format makes -/
def raise_ (name : Option B) (t : T) (s : St O S) : Bool × St O S :=
  step (W.create s) fun s =>
  let rest (head : T) (s : St O S) := step (W.write t s) fun s => step (W.finish s) fun s => (false, s.format "ImportError" (head ++ t))
  match name with
  | none => rest [] s
  | some b => match Smb.strict b with
    | none => (false, { s with cur := some (.undecodable b) })
    | some n => step (W.write n s) fun s => step (W.write (cs ": ") s) fun s => rest (n ++ cs ": ") s
def hex (n : Nat) : T := Nat.toDigits 16 n
/-- PY_VERSION_HEX of 3.15.2 -/
def versionHex : Nat := 0x030f02f0
/-- PyABIInfo_Check() (:706-783), of a build with the GIL -/
def check_ (info : Option Abi) (name : Option B) (s : St O S) : Bool × St O S := match info with
  | none => raise_ W name (cs "NULL PyABIInfo") s
  | some i =>
    if i.major = 0 then (true, s) else
    if 1 < i.major then raise_ W name (cs "PyABIInfo version too high") s else
    if i.flags &&& 8 ≠ 0 ∧ i.abi ≠ 0 ∧ i.abi ≠ versionHex then raise_ W name (cs "incompatible internal ABI (0x" ++ hex i.abi ++ cs " != 0x" ++ hex versionHex ++ cs ")") s else
    let xy := nat (i.abi >>> 24 &&& 0xff) ++ ['.'] ++ nat (i.abi >>> 16 &&& 0xff) ++ [')']
    let gil := if i.flags &&& 6 = 4 then raise_ W name (cs "only compatible with free-threaded CPython") s else (true, s)
    if i.flags &&& 1 ≠ 0 then
      if i.abi ≠ 0 ∧ versionHex &&& 0xffff0000 < i.abi &&& 0xffff0000 then raise_ W name (cs "incompatible future stable ABI version (" ++ xy) s else
      if i.abi ≠ 0 ∧ i.abi < 0x03020000 then raise_ W name (cs "invalid stable ABI version (" ++ xy) s else
      if i.flags &&& 8 ≠ 0 then raise_ W name (cs "cannot use both internal and stable ABI") s else gil
    else if i.abi ≠ 0 ∧ i.abi &&& 0xffff0000 ≠ versionHex &&& 0xffff0000 then raise_ W name (cs "incompatible ABI version (" ++ xy) s
    else gil
end

/-- `x & m` of an int, whose 32 bits are taken -/
def and_ (x : Int) (m : Nat) : Nat := (x % 4294967296).toNat &&& m
/-- _Py_PACK_FULL_VERSION() of patchlevel.h:34-39 -/
def packFull_ (x y z level serial : Int) : Nat := and_ x 0xff <<< 24 ||| and_ y 0xff <<< 16 ||| and_ z 0xff <<< 8 ||| and_ level 0xf <<< 4 ||| and_ serial 0xf <<< 0
def pack_ (x y : Int) : Nat := packFull_ x y 0 0 0
end PyLean.CoreLibs.Msp
