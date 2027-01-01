import PyLean.CoreLibs.Cst.Model

/-! What the functions of Cst give (Objects/codeobject.c, CPython 3.15.2) -/

namespace PyLean.CoreLibs.Cst
open PyLean.CoreLibs.Flp (T cs)
open PyLean.CoreLibs.Cwx (Err)

/-! ### The kinds of the variables. Bits: 1 argument by position, 2 by name, 3 *args or **kwargs, 4 hidden, 6 cell, 7 free -/
def isArg (k : Nat) : Bool := k.testBit 1 || k.testBit 2 || k.testBit 3
/-- How many of the kinds that are not free have the property p -/
def num (kinds : List Nat) (p : Nat → Bool) : Int := ((kinds.filter fun k => !k.testBit 7 && p k).length : Nat)
/-- 1 when one of them has it, else 0 -/
def one (kinds : List Nat) (p : Nat → Bool) : Int := if kinds.any fun k => !k.testBit 7 && p k then 1 else 0
/-- c is what _PyCode_GetVarCounts() stores for these kinds and so many names. -/
structure Tally (kinds : List Nat) (names : Nat) (c : Counts) : Prop where
  free : c.free = ((kinds.filter (·.testBit 7)).length : Nat)
  locals : c.locals.total = num kinds fun _ => true
  args : c.locals.args = num kinds isArg
  varargs : c.locals.varargs = one kinds fun k => k.testBit 3 && k.testBit 1
  varkwargs : c.locals.varkwargs = one kinds fun k => k.testBit 3 && !k.testBit 1
  posonly : c.locals.posonly = num kinds fun k => !k.testBit 3 && k.testBit 1 && !k.testBit 2
  posorkw : c.locals.posorkw = num kinds fun k => !k.testBit 3 && k.testBit 1 && k.testBit 2
  kwonly : c.locals.kwonly = num kinds fun k => !k.testBit 3 && !k.testBit 1 && k.testBit 2
  cells : c.locals.cells = num kinds (·.testBit 6)
  cellArgs : c.locals.cellArgs = num kinds fun k => isArg k && k.testBit 6
  cellOthers : c.locals.cellOthers = num kinds fun k => !isArg k && k.testBit 6
  pure : c.locals.pure = num kinds fun k => !isArg k && !k.testBit 6
  hidden : c.locals.hidden = num kinds fun k => !isArg k && k.testBit 4
  hiddenPure : c.locals.hiddenPure = num kinds fun k => !isArg k && !k.testBit 6 && k.testBit 4
  hiddenCells : c.locals.hiddenCells = num kinds fun k => !isArg k && k.testBit 6 && k.testBit 4
  unbound : c.unbound = ⟨names, 0, 0, 0, 0, 0, names⟩
  total : c.total = c.free + c.locals.total + names

/-! ### The names that the instructions read -/
section
variable {N : Type} [DecidableEq N]
/-- The unit reads an attribute (true) or a global name (false): this one. -/
def reading (co : Code N) (i : Nat) : Option (Bool × N) :=
  if (co.base i).1 = 79 then some (true, co.name ((co.base i).2 / 2)) else if (co.base i).1 = 91 then some (false, co.name ((co.base i).2 / 2)) else none
/-- l is what the instructions read, in their order. -/
def Reads (co : Code N) (l : List (Bool × N)) : Prop :=
  ∃ at_ : List Nat, at_.Pairwise (· < ·) ∧ (∀ i, i ∈ at_ ↔ Ccd.Starts co.caches co.base co.len i ∧ i < co.len) ∧ l = at_.filterMap (reading co)
/-- The sets when the names of l have been added -/
def after (s : Sets N) (l : List (Bool × N)) : Sets N := ⟨fun n => s.globals n || decide ((false, n) ∈ l), fun n => s.attrs n || decide ((true, n) ∈ l)⟩
/-- The name stands in its set already. -/
def had (s : Sets N) (r : Bool × N) : Bool := if r.1 then s.attrs r.2 else s.globals r.2
/-- PySet_Add() has memory for the name r, that comes behind those of p. -/
def fits (co : Code N) (s : Sets N) (p : List (Bool × N)) (r : Bool × N) : Bool := co.room r.1 (if r.1 then (after s p).attrs else (after s p).globals) r.2
/-- There is memory for each name of l that is new when it comes. -/
def Fine (co : Code N) (s : Sets N) (l : List (Bool × N)) : Prop := ∀ p r q, l = p ++ r :: q → had (after s p) r = false → fits co s p r = true
def within (m : Option (N → Bool)) (n : N) : Bool := (m.map (· n)).getD false
/-- u and d are the numbers of the new names of l: as are those of attributes, gs the global ones, each once. d is the number of names that stand in both sets now, and did not before. -/
def Found (gns bns : Option (N → Bool)) (s : Sets N) (l : List (Bool × N)) (u : Unbound) (d : Int) : Prop :=
  ∃ as gs : List N, as.Nodup ∧ gs.Nodup ∧ (∀ n, n ∈ as ↔ (true, n) ∈ l ∧ s.attrs n = false) ∧ (∀ n, n ∈ gs ↔ (false, n) ∈ l ∧ s.globals n = false) ∧
    u = { total := as.length + gs.length, attrs := as.length, globals := gs.length, known := (gs.filter (within gns)).length,
          builtin := (gs.filter fun n => !within gns n && within bns n).length, neither := (gs.filter fun n => !within gns n && !within bns n).length, unknown := 0 } ∧
    d = (as.filter (after s l).globals).length + (gs.filter s.attrs).length
/-- All names are added, and u and d are their numbers. -/
def Done (co : Code N) (gns bns : Option (N → Bool)) (s : Sets N) (u : Unbound) (d : Int) (s' : Sets N) : Prop :=
  ∃ l, Reads co l ∧ Fine co s l ∧ Found gns bns s l u d ∧ s' = after s l
/-- There is no memory for a larger table when the first new name behind those of p comes; it is added, like those of p, and the loop ends. -/
def Stuck (co : Code N) (s s' : Sets N) : Prop :=
  ∃ p r q, Reads co (p ++ r :: q) ∧ Fine co s p ∧ had (after s p) r = false ∧ fits co s p r = false ∧ s' = after s (p ++ [r])
end

section
variable {N O S : Type} [DecidableEq N]
/-- a is taken: a set as it is, and an empty one for NULL when there is memory. -/
def Taken (W : World O S) (a : Arg N O) (x : S) (m : N → Bool) (y : S) : Prop := a = .set m ∧ y = x ∨ a = .null ∧ m = (fun _ => false) ∧ W.newSet x = (true, y)
/-- a is refused with the exception e. -/
def Refused (W : World O S) (text : String) (a : Arg N O) (x : S) (e : Err) (y : S) : Prop :=
  (∃ o, a = .other o ∧ (e, y) = W.format "TypeError" (cs text) o x) ∨ a = .null ∧ W.newSet x = (false, y) ∧ e = ("MemoryError", [])
def gtext : String := "expected a set for \"globalnames\", got %R"
def atext : String := "expected a set for \"attrnames\", got %R"
/-- r is what _PyCode_SetUnboundVarCounts() gives. -/
def Split (W : World O S) (co : Code N) (c : Counts) (gn an : Arg N O) (gns bns : Option (N → Bool)) (x : S) (r : Except Err Unit × Counts × Arg N O × Arg N O × S) : Prop :=
  (∃ e y, Refused W gtext gn x e y ∧ r = (.error e, c, gn, an, y)) ∨
  ∃ g y, Taken W gn x g y ∧
    ((∃ e z, Refused W atext an y e z ∧ r = (.error e, c, gn, an, z)) ∨
     ∃ a z, Taken W an y a z ∧ ∃ s' : Sets N,
      let gn' := match gn with | .set _ => .set s'.globals | o => o
      let an' := match an with | .set _ => .set s'.attrs | o => o
      (Stuck co ⟨g, a⟩ s' ∧ r = (.error ("MemoryError", []), c, gn', an', z)) ∨
      ∃ u d, Done co gns bns ⟨g, a⟩ u d s' ∧
        r = (.ok (), { c with total := c.total + d, unbound := { u with total := c.unbound.total + d, unknown := c.unbound.total + d - u.total } }, gn', an', z))
/-- r is what _PyCode_VerifyStateless() gives. -/
def Alone (W : World O S) (co : Code N) (kinds : List Nat) (names : Nat) (extra : Bool) (gn : Arg N O) (gns bns : Option (N → Bool)) (x : S) (r : Except Err Unit × Arg N O × S) : Prop :=
  ∃ c, Tally kinds names c ∧ ∃ q, Split W co c gn .null gns bns x q ∧
    (∀ e, q.1 = .error e → r = (.error e, q.2.2.1, q.2.2.2.2)) ∧
    (q.1 = .ok () → let say (t : String) := r = (.error ("ValueError", cs t), q.2.2.1, q.2.2.2.2)
      let u := q.2.1.unbound
      (extra = true → say "only basic code objects are supported") ∧
      (extra = false → q.2.1.free > 0 → say "closures not supported") ∧
      (extra = false → q.2.1.free ≤ 0 → (u.known > 0 ∨ bns.isSome = true ∧ u.neither > 0) → say "globals not supported") ∧
      (extra = false → q.2.1.free ≤ 0 → ¬(u.known > 0 ∨ bns.isSome = true ∧ u.neither > 0) → r = (.ok (), q.2.2.1, q.2.2.2.2)))
end

structure Fns where
  varCounts : List Nat → Nat → Counts
  unbound : ∀ {N : Type} [DecidableEq N], Code N → Option (N → Bool) → Option (N → Bool) → Sets N → Option Unbound → Option Int → Int × Option Unbound × Option Int × Sets N
  setUnbound : ∀ {N O S : Type} [DecidableEq N], World O S → Code N → Counts → Arg N O → Arg N O → Option (N → Bool) → Option (N → Bool) → S → Except Err Unit × Counts × Arg N O × Arg N O × S
  internal : Bool → Option (Option T) → Int × Option (Option T)
  external : Counts → Option (Option T) → Int × Option (Option T)
  stateless : ∀ {N O S : Type} [DecidableEq N], World O S → Code N → List Nat → Nat → Bool → Arg N O → Option (N → Bool) → Option (N → Bool) → S → Except Err Unit × Arg N O × S
def fns : Fns := ⟨varCounts_, fun co => unbound_ co, fun W co => setUnbound_ W co, internal_, external_, fun W co => stateless_ W co⟩

structure Law (F : Fns) : Prop where
  varCounts : ∀ kinds names, Tally kinds names (F.varCounts kinds names)
  unbound : ∀ {N : Type} [DecidableEq N] (co : Code N) gns bns s c d, ∃ s',
    (Stuck co s s' ∧ F.unbound co gns bns s c d = (-1, c, d, s')) ∨ ∃ u m, Done co gns bns s u m s' ∧ F.unbound co gns bns s c d = (0, c.map fun _ => u, d.map fun _ => m, s')
  setUnbound : ∀ {N O S : Type} [DecidableEq N] (W : World O S) (co : Code N) c gn an gns bns x, Split W co c gn an gns bns x (F.setUnbound W co c gn an gns bns x)
  internal : ∀ p, F.internal false p = (1, p) ∧ F.internal true p = (0, p.map fun _ => some (cs "only basic code objects are supported"))
  external : ∀ c p, let say (t : String) := F.external c p = (0, p.map fun _ => some (cs t))
    let globals := c.unbound.known > 0 ∨ c.unbound.builtin > 0 ∧ c.unbound.neither > 0
    (c.free ≤ 0 → ¬globals → F.external c p = (1, p)) ∧ (c.free > 0 → say "closures not supported") ∧ (c.free ≤ 0 → globals → say "globals not supported")
  stateless : ∀ {N O S : Type} [DecidableEq N] (W : World O S) (co : Code N) kinds names extra gn gns bns x, Alone W co kinds names extra gn gns bns x (F.stateless W co kinds names extra gn gns bns x)
end PyLean.CoreLibs.Cst
