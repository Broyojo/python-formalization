import PyLean.CoreLibs.Msp.Model
import PyLean.CoreLibs.Gta.Laws

/-! What these functions of Python/modsupport.c give (CPython 3.15.2) -/

namespace PyLean.CoreLibs.Msp

open PyLean.CoreLibs.Gta (T B St Exc Op Call Num cs b8 cutUtf8)

variable {O S : Type}

section
variable (W : World O S)
/-- An object that is converted to a Py_ssize_t, or None -/
structure ConvertAt (o : O) (isNone : Bool) (p : Nat) (s : St O S) (y : Bool × St O S) : Prop where
  none_ : isNone = true → y = (true, s)
  index : isNone = false → W.isIndex o s = true → Num (W.asIndexSize o s) (fun s => y = (false, s)) fun n s => y = (true, s.put p (.num "Py_ssize_t" n))
  other : isNone = false → W.isIndex o s = false → y = (false, s.format "TypeError" (cs "argument should be integer or None, not '" ++ cutUtf8 200 (W.tpName o s) ++ cs "'"))
structure NonNegAt (o : O) (isNone : Bool) (p : Nat) (s : St O S) (y : Bool × St O S) : Prop where
  none_ : isNone = true → y = (true, s)
  index : isNone = false → W.isIndex o s = true → Num (W.asIndexSize o s) (fun s => y = (false, s)) fun n s => let s := s.put p (.num "Py_ssize_t" n)
    (0 ≤ n → y = (true, s)) ∧ (n < 0 → y = (false, s.setString "ValueError" (b8 "argument cannot be negative")))
  other : isNone = false → W.isIndex o s = false → y = (false, s.format "TypeError" (cs "argument should be integer or None, not '" ++ cutUtf8 200 (W.tpName o s) ++ cs "'"))

structure RefAt (mod : O) (name : B) (value : Option O) (s : St O S) (y : Bool × St O S) : Prop where
  noModule : W.isModule mod s = false → y = (false, s.setString "TypeError" (b8 "PyModule_AddObjectRef() first argument must be a module"))
  null : W.isModule mod s = true → value = none → (s.cur ≠ none → y = (false, s)) ∧ (s.cur = none → y = (false, s.setString "SystemError" (b8 "PyModule_AddObjectRef() must be called with an exception raised if value is NULL")))
  noDict : W.isModule mod s = true → ∀ v, value = some v → W.dictOf mod s = none → y = (false, s.format "SystemError" (cs "module '" ++ W.modName mod s ++ cs "' has no __dict__"))
  set : W.isModule mod s = true → ∀ v d, value = some v → W.dictOf mod s = some d → Call (W.setItem d name v s) (fun s => y = (false, s)) fun _ s => y = (true, s)
/-- PyModule_AddObjectRef(), and then a reference to the value is given back, if there is one -/
def TakeAt (mod : O) (name : B) (value : Option O) (s : St O S) (y : Bool × St O S) : Prop := ∃ r, RefAt W mod name value s r ∧ (∀ v, value = some v → y = (r.1, W.decref v r.2)) ∧ (value = none → y = r)
/-- The same, but only when it has worked -/
def KeepAt (mod : O) (name : B) (value : Option O) (s : St O S) (y : Bool × St O S) : Prop := ∃ r, RefAt W mod name value s r ∧ (r.1 = false → y = r) ∧ (r.1 = true → ∀ v, value = some v → y = (true, W.decref v r.2))
/-- The new object is put into the module and given back; without one, NULL is. -/
def NewAt (r : Except (Exc O) O × St O S) (mod : O) (name : B) (y : Bool × St O S) : Prop := Call r (fun s => TakeAt W mod name none s y) fun o s => TakeAt W mod name (some o) s y
/-- a is behind the last '.' (46) of b. -/
def LastName (b a : B) : Prop := 46 ∉ a ∧ (a = b ∨ ∃ h, b = h ++ 46 :: a)
structure TypeAt (mod type : O) (s : St O S) (y : Bool × St O S) : Prop where
  ready : W.ready type s = true → ∀ n, LastName (W.nameOf type s) n → RefAt W mod n (some type) s y
  new : W.ready type s = false → Call (W.makeReady type s) (fun s => y = (false, s)) fun _ s => ∀ n, LastName (W.nameOf type s) n → RefAt W mod n (some type) s y

/-- An ImportError with this text behind the name of the module and ': '; a step of the text can fail for want of memory, and a name that is no UTF-8 is a UnicodeDecodeError. -/
def Raises (name : Option B) (t : T) (s : St O S) (y : Bool × St O S) : Prop :=
  let E (s : St O S) := y = (false, s)
  let Rest (head : T) (s : St O S) := Call (W.write t s) E fun _ s => Call (W.finish s) E fun _ s => y = (false, s.format "ImportError" (head ++ t))
  Call (W.create s) E fun _ s => (name = none → Rest [] s) ∧ ∀ b, name = some b → (Smb.strict b = none → y = (false, { s with cur := some (.undecodable b) })) ∧
    ∀ n, Smb.strict b = some n → Call (W.write n s) E fun _ s => Call (W.write (cs ": ") s) E fun _ s => Rest (n ++ cs ": ") s
end

section
variable (i : Abi)
/-- The flags PyABIInfo_STABLE, GIL, FREETHREADED and INTERNAL -/
def Stable : Prop := i.flags.testBit 0 = true
def Gil : Prop := i.flags.testBit 1 = true
def Free : Prop := i.flags.testBit 2 = true
def Internal : Prop := i.flags.testBit 3 = true
/-- The version X.Y of abi_version, as X * 256 + Y; 3.15 is 783 and 3.2 is 770. -/
def xy : Nat := i.abi / 65536
def showXY : T := (toString (i.abi / 16777216)).toList ++ cs "." ++ (toString (i.abi / 65536 % 256)).toList ++ cs ")"
/-- The first check that fails, with its text, for a PyABIInfo of version 1 -/
def BadInternal : Prop := Internal i ∧ i.abi ≠ 0 ∧ i.abi ≠ 51315440
def Future : Prop := ¬BadInternal i ∧ Stable i ∧ 783 < xy i
def Old : Prop := ¬BadInternal i ∧ Stable i ∧ i.abi ≠ 0 ∧ xy i < 770
def Both : Prop := ¬BadInternal i ∧ Stable i ∧ (i.abi = 0 ∨ 770 ≤ xy i ∧ xy i ≤ 783) ∧ Internal i
def Other : Prop := ¬BadInternal i ∧ ¬Stable i ∧ i.abi ≠ 0 ∧ xy i ≠ 783
def NoGil : Prop := ¬BadInternal i ∧ ¬Future i ∧ ¬Old i ∧ ¬Both i ∧ ¬Other i ∧ Free i ∧ ¬Gil i
end
structure AbiAt (W : World O S) (info : Option Abi) (name : Option B) (s : St O S) (y : Bool × St O S) : Prop where
  null : info = none → Raises W name (cs "NULL PyABIInfo") s y
  empty : ∀ i, info = some i → i.major = 0 → y = (true, s)
  high : ∀ i, info = some i → 1 < i.major → Raises W name (cs "PyABIInfo version too high") s y
  internal : ∀ i, info = some i → i.major = 1 → BadInternal i → Raises W name (cs "incompatible internal ABI (0x" ++ Nat.toDigits 16 i.abi ++ cs " != 0x30f02f0)") s y
  future : ∀ i, info = some i → i.major = 1 → Future i → Raises W name (cs "incompatible future stable ABI version (" ++ showXY i) s y
  old : ∀ i, info = some i → i.major = 1 → Old i → Raises W name (cs "invalid stable ABI version (" ++ showXY i) s y
  both : ∀ i, info = some i → i.major = 1 → Both i → Raises W name (cs "cannot use both internal and stable ABI") s y
  other : ∀ i, info = some i → i.major = 1 → Other i → Raises W name (cs "incompatible ABI version (" ++ showXY i) s y
  noGil : ∀ i, info = some i → i.major = 1 → NoGil i → Raises W name (cs "only compatible with free-threaded CPython") s y
  good : ∀ i, info = some i → i.major = 1 → ¬BadInternal i → ¬Future i → ¬Old i → ¬Both i → ¬Other i → ¬NoGil i → y = (true, s)

structure Fns where
  convert : ∀ {O S : Type}, World O S → O → Bool → Nat → St O S → Bool × St O S
  nonNeg : ∀ {O S : Type}, World O S → O → Bool → Nat → St O S → Bool × St O S
  ref : ∀ {O S : Type}, World O S → O → B → Option O → St O S → Bool × St O S
  add : ∀ {O S : Type}, World O S → O → B → Option O → St O S → Bool × St O S
  object : ∀ {O S : Type}, World O S → O → B → Option O → St O S → Bool × St O S
  int : ∀ {O S : Type}, World O S → O → B → Int → St O S → Bool × St O S
  string : ∀ {O S : Type}, World O S → O → B → B → St O S → Bool × St O S
  type : ∀ {O S : Type}, World O S → O → O → St O S → Bool × St O S
  raise : ∀ {O S : Type}, World O S → Option B → T → St O S → Bool × St O S
  check : ∀ {O S : Type}, World O S → Option Abi → Option B → St O S → Bool × St O S
  packFull : Int → Int → Int → Int → Int → Nat
  pack : Int → Int → Nat
def fns : Fns := ⟨convert_, convertNonNeg_, addObjectRef_, add_, addObject_, addInt_, addString_, addType_, raise_, check_, packFull_, pack_⟩

structure Law (F : Fns) : Prop where
  convert : ∀ {O S : Type} (W : World O S) o isNone p s, ConvertAt W o isNone p s (F.convert W o isNone p s)
  nonNeg : ∀ {O S : Type} (W : World O S) o isNone p s, NonNegAt W o isNone p s (F.nonNeg W o isNone p s)
  ref : ∀ {O S : Type} (W : World O S) mod name value s, RefAt W mod name value s (F.ref W mod name value s)
  add : ∀ {O S : Type} (W : World O S) mod name value s, TakeAt W mod name value s (F.add W mod name value s)
  object : ∀ {O S : Type} (W : World O S) mod name value s, KeepAt W mod name value s (F.object W mod name value s)
  /-- The exception of PyLong_FromLong() and PyUnicode_FromString() is set before the module is looked at. -/
  int : ∀ {O S : Type} (W : World O S) mod name n s, NewAt W (W.fromLong n s) mod name (F.int W mod name n s)
  string : ∀ {O S : Type} (W : World O S) mod name b s, NewAt W (W.fromString b s) mod name (F.string W mod name b s)
  type : ∀ {O S : Type} (W : World O S) mod c s, TypeAt W mod c s (F.type W mod c s)
  raise : ∀ {O S : Type} (W : World O S) name t s, Raises W name t s (F.raise W name t s)
  check : ∀ {O S : Type} (W : World O S) info name s, (∀ i, info = some i → i.abi < 4294967296) → AbiAt W info name s (F.check W info name s)
  packFull : ∀ x y z level serial, (F.packFull x y z level serial : Int) = x % 256 * 16777216 + y % 256 * 65536 + z % 256 * 256 + level % 16 * 16 + serial % 16
  pack : ∀ x y, (F.pack x y : Int) = x % 256 * 16777216 + y % 256 * 65536
end PyLean.CoreLibs.Msp
