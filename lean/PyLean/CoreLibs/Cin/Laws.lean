import PyLean.CoreLibs.Cin.Model

/-! What the functions of Cin give (Objects/codeobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Cin
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Gta (cutUtf8)
open PyLean.CoreLibs.Cwx (Err)

def wordChars : T := cs "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_"
section
variable {O S : Type} (W : World O S)
/-- The items of l are copied, from the first one on, and l' is what stands for them: an exact str itself, a copy for one of a subclass. -/
inductive Copied : List O → S → List O → S → Prop
  | nil {x : S} : Copied [] x [] x
  | same {v : O} {l l' : List O} {x y : S} : W.sort v = .exact → Copied l x l' y → Copied (v :: l) x (v :: l') y
  | copy {v c : O} {l l' : List O} {x y z : S} : W.sort v = .sub → W.copy v x = (some c, y) → Copied l y l' z → Copied (v :: l) x (c :: l') z
/-- The items of l are interned, from the last one on. -/
inductive Interned : List (Option O) → S → List (Option O) → S → Prop
  | nil {x : S} : Interned [] x [] x
  | cons {v w : O} {l l' : List (Option O)} {x y z : S} : Interned l x l' y → W.sort v = .exact → W.intern v y = (w, z) → Interned (some v :: l) x (some w :: l') z
/-- r is what validate_and_copy_tuple() gives. -/
def Names (items : List O) (x : S) (r : Except Err (O × List O) × S) : Prop :=
  let q := W.newTuple items.length x
  (q.1 = none → r = (.error ("MemoryError", []), q.2)) ∧ ∀ t, q.1 = some t →
    (∃ l y, Copied W items q.2 l y ∧ r = (.ok (t, l), y)) ∨
    ∃ p v l p' y, items = p ++ v :: l ∧ Copied W p q.2 p' y ∧
      (W.sort v = .other ∧ r = (.error ("TypeError", cs "name tuples must contain only strings, not '" ++ cutUtf8 500 (W.typeName v) ++ cs "'"), y) ∨
       W.sort v = .sub ∧ (W.copy v y).1 = none ∧ r = (.error ("MemoryError", []), (W.copy v y).2))
def isExact : Option O → Bool | some v => W.sort v == .exact | none => false
/-- r is what intern_strings() gives: the answer, the items afterwards, the state. -/
def Strings (t : List (Option O)) (x : S) (r : Except Err Unit × List (Option O) × S) : Prop :=
  (∃ t' y, Interned W t x t' y ∧ r = (.ok (), t', y)) ∨
  ∃ p v l l' y, t = p ++ v :: l ∧ Interned W l x l' y ∧ isExact W v = false ∧ r = (.error ("SystemError", cs "non-string found in code slot"), p ++ v :: l', y)
end
/-- Each number and each object is one that _PyCode_Validate() takes without a look at the contents. -/
def Formed (c : Con) (size : Nat) (even : Bool) (kinds : List Nat) : Prop :=
  0 ≤ c.posonly ∧ c.posonly ≤ c.argcount ∧ 0 ≤ c.kwonly ∧ 0 ≤ c.stacksize ∧ 0 ≤ c.flags ∧ c.code = .good (size, even) ∧ c.consts = .good () ∧ c.names = .good () ∧
  c.lnames = .good kinds.length ∧ c.lkinds = .good kinds ∧ c.name = .good () ∧ c.qualname = .good () ∧ c.filename = .good () ∧ c.linetable = .good () ∧ c.exctable = .good ()
/-- The variables that are no arguments, as the C int that the function has for it -/
def spare (c : Con) (kinds : List Nat) : Int :=
  ((((kinds.filter (·.testBit 5)).length : Nat) - c.argcount - c.kwonly - (if c.flags.toNat.testBit 2 then 1 else 0) - (if c.flags.toNat.testBit 3 then 1 else 0)) + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

structure Fns where
  should : T → Int
  names : ∀ {O S : Type}, World O S → List O → S → Except Err (O × List O) × S
  strings : ∀ {O S : Type}, World O S → List (Option O) → S → Except Err Unit × List (Option O) × S
  validate : T → Con → Except Err Unit
def fns : Fns := ⟨should_, fun W => names_ W, fun W => strings_ W, validate_⟩

structure Law (F : Fns) : Prop where
  should : ∀ text, ((∀ c, c ∈ text → c ∈ wordChars) → F.should text = 1) ∧ (¬(∀ c, c ∈ text → c ∈ wordChars) → F.should text = 0)
  names : ∀ {O S : Type} (W : World O S) items x, Names W items x (F.names W items x)
  strings : ∀ {O S : Type} (W : World O S) t x, Strings W t x (F.strings W t x)
  validate : ∀ file c,
    (∀ size even kinds, Formed c size even kinds →
      (size ≤ 2147483647 → size % 2 = 0 → even = true → 0 ≤ spare c kinds → F.validate file c = .ok ()) ∧
      (size > 2147483647 → F.validate file c = .error ("OverflowError", cs "code: co_code larger than INT_MAX")) ∧
      (size ≤ 2147483647 → (size % 2 ≠ 0 ∨ even = false) → F.validate file c = .error ("ValueError", cs "code: co_code is malformed")) ∧
      (size ≤ 2147483647 → size % 2 = 0 → even = true → spare c kinds < 0 → F.validate file c = .error ("ValueError", cs "code: co_varnames is too small"))) ∧
    ((∀ size even kinds, ¬Formed c size even kinds) → F.validate file c = .error ("SystemError", file ++ cs ":465: bad argument to internal function"))
end PyLean.CoreLibs.Cin
