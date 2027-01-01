import PyLean.CoreLibs.Gta.Model
import PyLean.CoreLibs.Cln.Model

/-! What is done with the names before a code object is made, and the check of its parts: Objects/codeobject.c:114-137, 181-197, 307-346, 445-501, CPython 3.15.2, as it is written -/

namespace PyLean.CoreLibs.Cin
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Gta (cutUtf8)
open PyLean.CoreLibs.Cwx (Err)

/-- The loop of should_intern_string() (:131-134) -/
def word_ : T → Int
  | [] => 1
  | c :: l =>
    let n := c.toNat
    if ¬(48 ≤ n ∧ n ≤ 57 ∨ 65 ≤ n ∧ n ≤ 90 ∨ 97 ≤ n ∧ n ≤ 122) ∧ c ≠ '_' then 0 else word_ l
/-- should_intern_string() (:116-137) in the build with the GIL -/
def should_ (text : T) : Int := if ¬text.all (fun c => c.toNat < 128) then 0 else word_ text

/-- An object in a tuple: an exact str, one of a subclass of str, or another one -/
inductive Sort_ where
  | exact
  | sub
  | other
  deriving DecidableEq
/-- What is outside. S is the rest of the state. -/
structure World (O S : Type) where
  sort : O → Sort_
  /-- tp_name of the type -/
  typeName : O → T
  /-- PyTuple_New(), NULL with a MemoryError when there is no memory -/
  newTuple : Nat → S → Option O × S
  /-- _PyUnicode_Copy(): a new exact str with the same text, NULL with a MemoryError when there is no memory -/
  copy : O → S → Option O × S
  /-- _PyUnicode_InternImmortal(): the str that stands for this text from now on, which can be the same one -/
  intern : O → S → O × S
section
variable {O S : Type} (W : World O S)
/-- The loop of validate_and_copy_tuple() (:321-343); made: what is in the new tuple already -/
def copyLoop_ : List O → List O → S → Except Err (List O) × S
  | [], made, x => (.ok made, x)
  | item :: l, made, x => match W.sort item with
    | .exact => copyLoop_ l (made ++ [item]) x
    | .other => (.error ("TypeError", cs "name tuples must contain only strings, not '" ++ cutUtf8 500 (W.typeName item) ++ cs "'"), x)
    | .sub => match W.copy item x with
      | (none, x) => (.error ("MemoryError", []), x)
      | (some c, x) => copyLoop_ l (made ++ [c]) x
/-- validate_and_copy_tuple() (:307-346), for a tuple with these items: the new tuple and its items -/
def names_ (items : List O) (x : S) : Except Err (O × List O) × S := match W.newTuple items.length x with
  | (none, x) => (.error ("MemoryError", []), x)
  | (some t, x) => match copyLoop_ W items [] x with
    | (.error e, x) => (.error e, x)
    | (.ok made, x) => (.ok (t, made), x)
/-- The loop of intern_strings() (:187-195), where i places are left: what is in the tuple afterwards; `none` for a NULL in it -/
def internLoop_ : Nat → List (Option O) → S → Except Err Unit × List (Option O) × S
  | 0, t, x => (.ok (), t, x)
  | i + 1, t, x =>
    let bad : Except Err Unit × List (Option O) × S := (.error ("SystemError", cs "non-string found in code slot"), t, x)
    match t[i]? with
    | some (some v) => if W.sort v ≠ .exact then bad else let r := W.intern v x; internLoop_ i (t.set i (some r.1)) r.2
    | _ => bad
/-- intern_strings() (:181-197) -/
def strings_ (t : List (Option O)) (x : S) : Except Err Unit × List (Option O) × S := internLoop_ W t.length t x
end

/-- A pointer of struct _PyCodeConstructor: NULL, an object of a wrong type, one of the type that is asked for, a subclass too -/
inductive Slot (A : Type) where
  | null
  | wrong
  | good (a : A)
  deriving DecidableEq
def Slot.bad {A : Type} : Slot A → Bool | .good _ => false | _ => true
/-- struct _PyCodeConstructor without firstlineno, which is not looked at. code has its size in bytes, and whether its bytes stand at an even address; localsplusnames has its length. -/
structure Con where
  argcount : Int
  posonly : Int
  kwonly : Int
  stacksize : Int
  flags : Int
  code : Slot (Nat × Bool)
  consts : Slot Unit
  names : Slot Unit
  lnames : Slot Nat
  lkinds : Slot (List Nat)
  name : Slot Unit
  qualname : Slot Unit
  filename : Slot Unit
  linetable : Slot Unit
  exctable : Slot Unit
def wrap32 (n : Int) : Int := (n + 2 ^ 31) % 2 ^ 32 - 2 ^ 31
/-- Bit k of a C int that is not negative, as 0 or 1 -/
def flag_ (flags : Int) (m : Nat) : Int := if flags.toNat &&& m ≠ 0 then 1 else 0
/-- _PyCode_Validate() (:445-501); file: the name __FILE__ of the source -/
def validate_ (file : T) (c : Con) : Except Err Unit :=
  let internal : Except Err Unit := .error ("SystemError", file ++ cs ":465: bad argument to internal function")
  if c.argcount < c.posonly ∨ c.posonly < 0 ∨ c.kwonly < 0 ∨ c.stacksize < 0 ∨ c.flags < 0 ∨ c.code.bad ∨ c.consts.bad ∨ c.names.bad ∨ c.lnames.bad ∨ c.lkinds.bad then internal else
  match c.code, c.lnames, c.lkinds with
  | .good (size, even), .good n, .good kinds =>
    if n ≠ kinds.length ∨ c.name.bad ∨ c.qualname.bad ∨ c.filename.bad ∨ c.linetable.bad ∨ c.exctable.bad then internal else
    if size > 2147483647 then .error ("OverflowError", cs "code: co_code larger than INT_MAX") else
    if size % 2 ≠ 0 ∨ even = false then .error ("ValueError", cs "code: co_code is malformed") else
    let nlocals : Int := ((Cln.counts_ n kinds (some 0) none none).1.getD 0 : Nat)
    let plain := wrap32 (wrap32 (wrap32 (wrap32 (nlocals - c.argcount) - c.kwonly) - flag_ c.flags 0x04) - flag_ c.flags 0x08)
    if plain < 0 then .error ("ValueError", cs "code: co_varnames is too small") else .ok ()
  | _, _, _ => internal
end PyLean.CoreLibs.Cin
