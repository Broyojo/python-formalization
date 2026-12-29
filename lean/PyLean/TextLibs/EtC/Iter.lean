import PyLean.TextLibs.EtC.Methods

/-! Modules/_elementtree.c:2147-2339, CPython 3.15.2: the iterator of `iter()` and `itertext()`. -/

namespace PyLean.TextLibs.EtC
open PyLean
variable {ω : Type} (E : IO ω)

/-- `parent_stack_push_new`, :2210-2227 -/
def pushParent (it parent : Obj) : M ω Unit := updIter it fun i => { i with stack := (parent, 0) :: i.stack, size := if i.stack.length ≥ i.size then i.size * 2 else i.size }
/-- `gettext:`, :2316-2331: `none` goes on with the loop. -/
def giveText (text : Obj) : M ω (Option (Option Obj)) := do
  if text = E.none then return none
  if (← E.truth text) = true then return some (some text) else return none
/-- :2291-2314, for the next element -/
def visit (it elem : Obj) : M ω (Option (Option Obj)) := do
  pushParent it elem
  let i ← now fun s => s.iter it
  let tag ← now fun s => (s.get elem).tag
  if i.gettext = true then
    if tag ≠ E.none ∧ E.isStr tag = false then return none
    giveText E (← getText E elem)
  else if i.sought = E.none then return some (some elem)
  else if (← E.eq tag i.sought) = true then return some (some elem) else return none
/-- One turn of the loop at :2249: `none` goes on, `some none` is the end, `some (some x)` the answer `x`. -/
def turn (it : Obj) : M ω (Option (Option Obj)) := do
  let i ← now fun s => s.iter it
  match i.stack with
  | [] => match i.root with
    | none => return some none
    | some r => do
      updIter it fun i => { i with root := none }
      visit E it r
  | (elem, k) :: rest => do
    match ← now (childAt elem k) with
    | none => do
      updIter it fun i => { i with stack := rest }
      if i.gettext = true ∧ rest ≠ [] then giveText E (← getTail E elem) else return none
    | some c => do
      updIter it fun i => { i with stack := (elem, k + 1) :: rest }
      visit E it c
/-- `elementiter_next`, :2230-2339; no answer is the end, StopIteration. -/
def next (it : Obj) : Nat → M ω (Option Obj)
  | 0 => err fuelOut
  | n + 1 => do
    match ← turn E it with
    | none => next it n
    | some r => return r
end PyLean.TextLibs.EtC
