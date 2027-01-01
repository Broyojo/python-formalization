import PyLean.CoreLibs.Imt.Model

/-! What the functions of Imt do (Python/import.c, CPython 3.15.2). The entries of a new table are those of the old one, with the same addresses as names, and `text` is not changed: a name is not copied. -/

namespace PyLean.CoreLibs.Imt
open PyLean.CoreLibs.Flp (T cs)

section
variable {P F S O : Type} (W : World P F S O)
/-- The str of each entry of the table in order, each appended to the list when it is made; `r` is the answer, with the objects `l` that are in the list already. -/
def Names (text : Nat → Bytes) : List (Entry F) → List O → S → Option (List O) × S → Prop
  | [], l, s, r => r = (some l, s)
  | e :: t, l, s, r => let o := W.str (text e.name) s
    (o.1 = none → r = (none, o.2)) ∧ ∀ x, o.1 = some x → let a := W.append x o.2
      (a.1 = false → r = (none, a.2)) ∧ (a.1 = true → Names text t (l ++ [x]) a.2 r)
end

structure Fns where
  lookup : ∀ {F : Type}, (Nat → Bytes) → Bytes → List (Entry F) → Option Nat
  extend : ∀ {P F S O : Type} [DecidableEq P], World P F S O → List (Entry F) → St P F S → Res Int P F S
  append : ∀ {P F S O : Type} [DecidableEq P], World P F S O → Option Nat → Option F → St P F S → Res Int P F S
  init : ∀ {P F S O : Type} [DecidableEq P], World P F S O → St P F S → Int × St P F S
  fini : ∀ {P F S O : Type}, World P F S O → St P F S → St P F S
  getNames : ∀ {P F S O : Type}, World P F S O → (Nat → Bytes) → List (Entry F) → S → Option (List O) × S
def fns : Fns := ⟨lookup_, fun W => extend_ W, fun W => append_ W, fun W => init_ W, fun W => fini_ W, fun W => getNames_ W⟩

structure Law (F : Fns) : Prop where
  lookup : ∀ {G : Type} text name (table : List (Entry G)), ((∀ e ∈ table, text e.name ≠ name) → F.lookup text name table = none) ∧
    ∀ (before : List (Entry G)) (e : Entry G) after, table = before ++ e :: after → (∀ e ∈ before, text e.name ≠ name) → text e.name = name → F.lookup text name table = some before.length
  extend : ∀ {P G S O : Type} [DecidableEq P] (W : World P G S O) new (s : St P G S), let r := F.extend W new s
    (s.internal ≠ none → r = .fatal (cs "PyImport_ExtendInittab") (cs "PyImport_ExtendInittab() may not be called after Py_Initialize()") s) ∧
    (s.internal = none → (new = [] → r = .val 0 s) ∧
      (new ≠ [] → let n := (s.mem s.inittab ++ new).length
        (2 ^ 60 - 2 < n → r = .val (-1) s) ∧
        (n ≤ 2 ^ 60 - 2 → let a := W.realloc s.copy (16 * (n + 1)) s.out
          (a.1 = none → r = .val (-1) { s with out := a.2 }) ∧
          ∀ p mem, a.1 = some p → mem p = s.mem s.inittab ++ new → (∀ x, x ≠ p → mem x = s.mem x) → r = .val 0 { s with inittab := p, copy := some p, mem := mem, out := a.2 })))
  append : ∀ {P G S O : Type} [DecidableEq P] (W : World P G S O) name init (s : St P G S), let r := F.append W name init s
    (s.internal ≠ none → r = .fatal (cs "PyImport_AppendInittab") (cs "PyImport_AppendInittab() may not be called after Py_Initialize()") s) ∧
    (s.internal = none → (name = none → r = .val 0 s) ∧ ∀ n, name = some n → r = F.extend W [⟨n, init⟩] s)
  init : ∀ {P G S O : Type} [DecidableEq P] (W : World P G S O) (s : St P G S), let r := F.init W s; let a := W.malloc (16 * ((s.mem s.inittab).length + 1)) s.out
    (a.1 = none → r = (-1, { s with out := a.2 })) ∧
    ∀ p mem, a.1 = some p → mem p = s.mem s.inittab → (∀ x, x ≠ p → mem x = s.mem x) → r = (0, { s with internal := some p, mem := mem, out := a.2 })
  fini : ∀ {P G S O : Type} (W : World P G S O) (s : St P G S), F.fini W s = { s with internal := none, out := W.free s.internal s.out }
  getNames : ∀ {P G S O : Type} (W : World P G S O) text table s, let l := W.newList s
    (l.1 = false → F.getNames W text table s = (none, l.2)) ∧ (l.1 = true → Names W text table [] l.2 (F.getNames W text table s))
end PyLean.CoreLibs.Imt
