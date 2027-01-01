import PyLean.CoreLibs.Ccd.Model

/-! What the functions of Ccd give (Objects/codeobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Ccd
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)
open PyLean.CoreLibs.Cln (Field)

/-- An instruction begins at unit i: at the first one, and behind each instruction and its cache entries. -/
inductive Starts (caches : Nat → Nat) (base : Int → Unit2) (len : Nat) : Nat → Prop
  | first : Starts caches base len 0
  | next {i : Nat} : Starts caches base len i → i < len → Starts caches base len (i + caches (base i).1 + 1)
/-- The cache entries of the last instruction end with the code, as in what the compiler makes. -/
def Whole (caches : Nat → Nat) (base : Int → Unit2) (len : Nat) : Prop := ∀ i, Starts caches base len i → i < len → i + caches (base i).1 < len
/-- The code without what has become of it: each instruction as it was, and zeros in its cache entries -/
def Plain (caches : Nat → Nat) (base : Int → Unit2) (len : Nat) (l : List Unit2) : Prop :=
  l.length = len ∧ ∀ i, i < len → (Starts caches base len i → l[i]? = some (base i)) ∧ (¬Starts caches base len i → l[i]? = some (0, 0))
section
variable {O S : Type} [DecidableEq O]
/-- r is what the attribute co_code gives in the state s: the bytes object that _co_cached has, without any change; else a new one with the code, which is kept from now on. -/
def Coded (W : World O S) (len : Nat) (s : St O S) (r : Except Err O × St O S) : Prop :=
  (∀ b, s.cached.bind (· .code) = some b → r = (.ok b, s)) ∧
  (s.cached.bind (· .code) = none →
    let p := if s.cached.isSome = true then (true, s.out) else W.newCache s.out
    let c := s.cached.getD fun _ => none
    (p.1 = false → r = (.error ("MemoryError", []), { s with out := p.2 })) ∧
    (p.1 = true → let q := W.newBytes len p.2
      (q.1 = none → r = (.error ("MemoryError", []), { s with cached := some c, out := q.2 })) ∧
      ∀ b, q.1 = some b → Whole W.caches (W.base q.2) len → ∃ l, Plain W.caches (W.base q.2) len l ∧
        r = (.ok b, ⟨some fun f => if f = .code then some b else c f, fun o => if o = b then l else s.bytes o, q.2⟩)))
end
/-- k is the place of the first None in co_consts. -/
def FirstNone (consts : List Bool) (k : Nat) : Prop := consts[k]? = some true ∧ ∀ j, j < k → consts[j]? = some false

structure Fns where
  deopt : (Nat → Nat) → (Int → Unit2) → Nat → List Unit2 → List Unit2
  getCode : ∀ {O S : Type} [DecidableEq O], World O S → Nat → St O S → Except Err O × St O S
  getCodeC : ∀ {O S : Type} [DecidableEq O], World O S → Nat → St O S → Except Err O × St O S
  getCodeG : ∀ {O S : Type} [DecidableEq O], World O S → Nat → St O S → Except Err O × St O S
  adaptive : ∀ {O S : Type} [DecidableEq O], World O S → Nat → St O S → Except Err O × St O S
  pure : Nat → Option (Option T) → Nat × Option (Option T)
  onlyNone : (Nat → Nat) → (Int → Unit2) → Nat → Nat → List Bool → Nat
  onlyNoneC : (Nat → Nat) → (Int → Unit2) → Nat → Nat → List Bool → Nat
def fns : Fns := ⟨fun c b n l => deopt_ c b n n 0 l, fun W => getCode_ W, fun W => getCodeC_ W, fun W => getCodeG_ W, fun W => adaptive_ W, pure_, onlyNone_, onlyNoneC_⟩

/-- The answer 1 of _PyCode_ReturnsOnlyNone() -/
def Only (caches : Nat → Nat) (base : Int → Unit2) (len flags : Nat) (consts : List Bool) : Prop :=
  flags.testBit 5 = false ∧ flags.testBit 7 = false ∧ flags.testBit 8 = false ∧ flags.testBit 9 = false ∧
  ∀ i : Nat, Starts caches base len i → i < len → (base i).1 = 33 → base ((i : Int) - 1) = (80, 7) ∨ ∃ k, FirstNone consts k ∧ base ((i : Int) - 1) = (81, k)

structure Law (F : Fns) : Prop where
  deopt : ∀ caches base len l, l.length = len → Whole caches base len → Plain caches base len (F.deopt caches base len l)
  getCode : ∀ {O S : Type} [DecidableEq O] (W : World O S) len s, Coded W len s (F.getCode W len s)
  getCodeC : ∀ {O S : Type} [DecidableEq O] (W : World O S) len s, Coded W len s (F.getCodeC W len s)
  getCodeG : ∀ {O S : Type} [DecidableEq O] (W : World O S) len s, Coded W len s (F.getCodeG W len s)
  adaptive : ∀ {O S : Type} [DecidableEq O] (W : World O S) len s, let q := W.newBytes len s.out
    (q.1 = none → F.adaptive W len s = (.error ("MemoryError", []), { s with out := q.2 })) ∧
    ∀ b, q.1 = some b → F.adaptive W len s = (.ok b, { s with bytes := fun o => if o = b then (List.range len).map (W.raw q.2) else s.bytes o, out := q.2 })
  pure : ∀ flags p, let say (t : String) := F.pure flags p = (0, p.map fun _ => some (cs t))
    (flags.testBit 5 = true → say "generators not supported") ∧
    (flags.testBit 5 = false → flags.testBit 7 = true ∨ flags.testBit 8 = true → say "coroutines not supported") ∧
    (flags.testBit 5 = false → flags.testBit 7 = false → flags.testBit 8 = false → flags.testBit 9 = true → say "generators not supported") ∧
    (flags.testBit 5 = false → flags.testBit 7 = false → flags.testBit 8 = false → flags.testBit 9 = false → F.pure flags p = (1, p))
  onlyNone : ∀ caches base len flags consts, (Only caches base len flags consts → F.onlyNone caches base len flags consts = 1) ∧ (¬Only caches base len flags consts → F.onlyNone caches base len flags consts = 0)
  onlyNoneC : ∀ caches base len flags consts, (Only caches base len flags consts → F.onlyNoneC caches base len flags consts = 1) ∧ (¬Only caches base len flags consts → F.onlyNoneC caches base len flags consts = 0)
end PyLean.CoreLibs.Ccd
