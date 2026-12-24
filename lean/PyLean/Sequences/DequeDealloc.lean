import PyLean.Sequences.DequeDeallocModel
import PyLean.Sequences.ArrayCtor

/-!
`deque_dealloc` (Modules/_collectionsmodule.c:1546-1566, CPython 3.15.2): the order of what it
runs.
-/

namespace PyLean.Sequences

open PyLean

set_option linter.unusedSectionVars false

/-- The witness world: a log of numbers. Weak references in list order (newest first): `c`
(logs 99, raises `E2`), a basic reference, `b` (logs 98), `a` (logs 97, raises `E1`); a callback
logs 0 instead when its reference is still alive. Dropping item `x` logs `x`, releasing the type
logs 68. -/
def dDeallocWitness : List (AWRef (List Nat)) :=
  [.cb (fun alive w => (w ++ [if alive then 0 else 99], some (.typeError "E2"))), .basic,
   .cb (fun alive w => (w ++ [if alive then 0 else 98], none)),
   .cb (fun alive w => (w ++ [if alive then 0 else 97], some (.valueError "E1")))]

def dDeallocWitnessHooks : Deque.DeallocHooks (List Nat) Nat := ⟨fun x w => w ++ [x], fun w => w ++ [68]⟩

def dDeallocWitnessDeque : Deque Nat := ⟨CENTER + 1, CENTER + 3, [1, 2, 3], -1, 0, "deque"⟩

/-- `deque_dealloc`, whole body, for every element type, world, hooks, deque, weak reference
list, `leftblock != NULL` and outcome of `newblock` in `deque_clear`: the callbacks of the weak
references to the deque all run first (:1553), each on a reference already dead, in list order
(newest first), in the world the previous one left, their exceptions reported to
`sys.unraisablehook` in order without stopping the rest; only then, when the deque has its
block, are the items dropped (:1555), from left to right, or right to left when `newblock`
failed (`deque_clear`'s `alternate_method`); then the type is released (:1565). The witnesses
pin the order: `c b a` (99 98 97), with `E2` then `E1` reported, then the items `1 2 3`, then
the type (68); `3 2 1` on the alternate path; no item drop without a block. Smoke-tested on
3.15.2: callbacks run newest first on dead references, a raising one is reported and the rest
still run, then the items' `__del__` run left to right, across blocks for 70 items. -/
def DequeDealloc : Prop :=
  (∀ (α W : Type) (h : Deque.DeallocHooks W α) (leftblock newblockOk : Bool) (d : Deque α)
      (wl : List (AWRef W)) (w : W),
    Deque.dealloc h leftblock newblockOk d wl w =
      (h.dropType
        (if leftblock then
          (if newblockOk then d.items else d.items.reverse).foldl (fun w x => h.dropItem x w)
            (wl.foldl clearStepA (w, [])).1
        else (wl.foldl clearStepA (w, [])).1),
       (wl.foldl clearStepA (w, [])).2)) ∧
  Deque.dealloc dDeallocWitnessHooks true true dDeallocWitnessDeque dDeallocWitness [] =
    ([99, 98, 97, 1, 2, 3, 68], [.typeError "E2", .valueError "E1"]) ∧
  Deque.dealloc dDeallocWitnessHooks true false dDeallocWitnessDeque dDeallocWitness [] =
    ([99, 98, 97, 3, 2, 1, 68], [.typeError "E2", .valueError "E1"]) ∧
  Deque.dealloc dDeallocWitnessHooks false true dDeallocWitnessDeque dDeallocWitness [] =
    ([99, 98, 97, 68], [.typeError "E2", .valueError "E1"])

theorem dequeDealloc_proven : DequeDealloc := by
  refine ⟨fun α W h leftblock newblockOk d wl w => ?_, by decide, by decide, by decide⟩
  have hw : (if wl.isEmpty then (w, []) else clearWeakRefsA wl w) = wl.foldl clearStepA (w, []) := by
    rw [clearA_fold wl w []]
    cases wl with
    | nil => simp [clearWeakRefsA]
    | cons r rest => simp
  unfold Deque.dealloc
  rw [hw]
  cases leftblock with
  | false => simp
  | true =>
    simp only [ite_true]
    unfold Deque.clearDrop
    by_cases h0 : d.items.length = 0
    · rw [List.length_eq_zero_iff] at h0
      simp [h0]
    · cases newblockOk <;> simp [h0]

end PyLean.Sequences
