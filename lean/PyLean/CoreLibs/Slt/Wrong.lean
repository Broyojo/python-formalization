import PyLean.CoreLibs.Slt.Use

/-! Functions that the laws of Slt refuse, each with one change: one call in a small world shows another answer than the law leaves. -/

namespace PyLean.CoreLibs.Slt.Wrong
open PyLean.CoreLibs.Flp (Exc T cs)

/-- A warning is noted; one with stack level 0 raises when the state says so. -/
abbrev R := Bool × List (Nat × T)
/-- Arrays at 1000, 2000, ...: number, flags, value -/
def mem (l : List (Nat × List (Int × Nat × Nat))) : World Nat R where
  read _ a := match (l.lookup (a / 1000)).bind (·[a % 1000 / 16]?) with | some (i, f, v) => ⟨i, f, 0, v⟩ | none => ⟨0, 0, 0, 0⟩
  warn _ n t s := (if s.1 then some (.out 7) else none, (s.1, s.2 ++ [(n, t)]))
def it0 : It := ⟨[⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩], 0, 0, [5, 5, 5, 5], .type, true, false, some (cs "n"), 9, 9, 9, 9⟩
def it1 : It := { it0 with states := it0.states.set 1 ⟨1000, .mod⟩, cur := 1, level := 1, atEnd := false, seen := [0, 0, 1048576, 0] }
def s0 : R := (false, [])
def s1 : R := (true, [])

theorem kindName_wrong1 : ¬Law { fns with kindName := fun k => match k with | .mod => "mod" | k => kindName_ k } := fun q => absurd (kindName_det q .mod) (by decide +kernel)
theorem kindName_wrong2 : ¬Law { fns with kindName := fun _ => "type" } := fun q => absurd (kindName_det q .mod) (by decide +kernel)
theorem kindName_wrong3 : ¬Law { fns with kindName := fun k => match k with | .slot => "slot" | k => kindName_ k } := fun q => absurd (kindName_det q .slot) (by decide +kernel)

/-- What was seen before stays, a second run, always PySlot -/
theorem init_wrong1 : ¬Law { fns with init := fun it a k sk => { init_ it a k sk with seen := it.seen } } := fun q => absurd (init_det q it0 1000 .mod .mod rfl rfl) (by decide +kernel)
theorem init_wrong2 : ¬Law { fns with init := fun it a k sk => { init_ it a k sk with first := it.first } } := fun q => absurd (init_det q it0 1000 .mod .mod rfl rfl) (by decide +kernel)
theorem init_wrong3 : ¬Law { fns with init := fun it a k _ => init_ it a k .slot } := fun q => absurd (init_det q it0 1000 .mod .mod rfl rfl) (by decide +kernel)
theorem initSlots_wrong1 : ¬Law { fns with initSlots := initLegacy_ } := fun q => absurd (initSlots_det q it0 1000 .mod rfl rfl) (by decide +kernel)
theorem initSlots_wrong2 : ¬Law { fns with initSlots := fun it a _ => initSlots_ it a .type } := fun q => absurd (initSlots_det q it0 1000 .mod rfl rfl) (by decide +kernel)
theorem initSlots_wrong3 : ¬Law { fns with initSlots := fun it a k => { initSlots_ it a k with name := it.name } } := fun q => absurd (initSlots_det q it0 1000 .mod rfl rfl) (by decide +kernel)
theorem initLegacy_wrong1 : ¬Law { fns with initLegacy := initSlots_ } := fun q => absurd (initLegacy_det q it0 1000 .mod rfl rfl) (by decide +kernel)
theorem initLegacy_wrong2 : ¬Law { fns with initLegacy := fun it a k => init_ it a k .type } := fun q => absurd (initLegacy_det q it0 1000 .mod rfl rfl) (by decide +kernel)
theorem initLegacy_wrong3 : ¬Law { fns with initLegacy := fun it a k => { initLegacy_ it a k with atEnd := it.atEnd } } := fun q => absurd (initLegacy_det q it0 1000 .mod rfl rfl) (by decide +kernel)
/-- A first run again, nothing seen any more, PySlot -/
theorem rewind_wrong1 : ¬Law { fns with rewind := fun it a => { rewind_ it a with first := true } } := fun q => absurd (rewind_det q it0 1000) (by decide +kernel)
theorem rewind_wrong2 : ¬Law { fns with rewind := fun it a => { rewind_ it a with seen := [0, 0, 0, 0] } } := fun q => absurd (rewind_det q it0 1000) (by decide +kernel)
theorem rewind_wrong3 : ¬Law { fns with rewind := fun it a => { rewind_ it a with states := it.states.set it.cur ⟨a, .type⟩ } } := fun q => absurd (rewind_det q it0 1000) (by decide +kernel)
theorem seenIndex_wrong1 : ¬Law { fns with seenIndex := fun i => i / 64 } := fun q => absurd (seenIndex_det q 84 (by decide)) (by decide +kernel)
theorem seenIndex_wrong2 : ¬Law { fns with seenIndex := fun i => i % 32 } := fun q => absurd (seenIndex_det q 84 (by decide)) (by decide +kernel)
theorem seenIndex_wrong3 : ¬Law { fns with seenIndex := fun _ => 0 } := fun q => absurd (seenIndex_det q 84 (by decide)) (by decide +kernel)
theorem seenMask_wrong1 : ¬Law { fns with seenMask := fun i => i % 32 } := fun q => absurd (seenMask_det q 84 (by decide)) (by decide +kernel)
theorem seenMask_wrong2 : ¬Law { fns with seenMask := fun i => 1 <<< (i / 32) } := fun q => absurd (seenMask_det q 84 (by decide)) (by decide +kernel)
theorem seenMask_wrong3 : ¬Law { fns with seenMask := fun i => 1 <<< i } := fun q => absurd (seenMask_det q 84 (by decide)) (by decide +kernel)
/-- Yes for any slot of the same number, never, the slot behind it -/
theorem sawSlot_wrong1 : ¬Law { fns with sawSlot := fun it i => it.seen.getD (i / 32) 0 ≠ 0 } := fun q => absurd (sawSlot_det q it1 85 (by decide)) (by decide +kernel)
theorem sawSlot_wrong2 : ¬Law { fns with sawSlot := fun _ _ => false } := fun q => absurd (sawSlot_det q it1 84 (by decide)) (by decide +kernel)
theorem sawSlot_wrong3 : ¬Law { fns with sawSlot := fun it i => sawSlot_ it (i + 1) } := fun q => absurd (sawSlot_det q it1 84 (by decide)) (by decide +kernel)
/-- 8 bytes, the outermost array, the array becomes one of PySlot -/
theorem advance_wrong1 : ¬Law { fns with advance := fun it => { it with states := it.states.set it.cur ⟨(top it).addr + 8, (top it).kind⟩ } } := fun q => absurd (advance_det q it1) (by decide +kernel)
theorem advance_wrong2 : ¬Law { fns with advance := fun it => { it with states := it.states.set 0 ⟨(top it).addr + 16, (top it).kind⟩ } } := fun q => absurd (advance_det q it1) (by decide +kernel)
theorem advance_wrong3 : ¬Law { fns with advance := fun it => { it with states := it.states.set it.cur ⟨(top it).addr + 16, .slot⟩ } } := fun q => absurd (advance_det q it1) (by decide +kernel)

/-- An iterator with a PySlot in `current` behind the first structure of an array of PySlot -/
def at_ (i f v : Nat) (seen : List Nat) : It := { it0 with states := [⟨1016, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩], seen := seen, kind := .mod, first := true, atEnd := false, id := i, flags := f, reserved := 0, val := v }
abbrev H := ∀ {O S : Type}, World O S → It → S → Except (Exc O) It × S
instance : DecidableEq (Except (Exc Nat) It) := fun a b => match a, b with
  | .ok x, .ok y => decidable_of_iff (x = y) ⟨congrArg _, Except.ok.inj⟩
  | .error x, .error y => decidable_of_iff (x = y) ⟨congrArg _, Except.error.inj⟩
  | .ok _, .error _ => isFalse nofun
  | .error _, .ok _ => isFalse nofun
def on {O S : Type} (r : Except (Exc O) It × S) (g : It → It) : Except (Exc O) It × S := (r.1.map g, r.2)
theorem first_no (h : H) (it : It) (s : R) (a : it.seen.length = 4) (b : it.id < 111) (x : h (mem []) it s ≠ handleFirst_ (mem []) it s) : ¬Law { fns with handleFirst := h } := fun q => x (handleFirst_det q (mem []) it s a b)
/-- NULL is let through, a second one is let through, PySlot_STATIC is not asked for, the exception of a warning is lost, no warning, the slot is not noted, the name is left out, an old array gives a warning too, NULL is refused for every slot -/
theorem handleFirst_wrong1 : ¬Law { fns with handleFirst := fun W it s => on (handleFirst_ W { it with val := 1 } s) fun i => { i with val := it.val } } := first_no _ (at_ 85 0 0 [0, 0, 0, 0]) s0 rfl (by decide) (by decide +kernel)
theorem handleFirst_wrong2 : ¬Law { fns with handleFirst := fun W it s => on (handleFirst_ W { it with seen := [0, 0, 0, 0] } s) fun i => { i with seen := it.seen } } := first_no _ (at_ 84 0 1 [0, 0, 1048576, 0]) s0 rfl (by decide) (by decide +kernel)
theorem handleFirst_wrong3 : ¬Law { fns with handleFirst := fun W it s => on (handleFirst_ W { it with flags := it.flags ||| 2 } s) fun i => { i with flags := it.flags } } := first_no _ (at_ 103 0 1 [0, 0, 0, 0]) s0 rfl (by decide) (by decide +kernel)
theorem handleFirst_wrong4 : ¬Law { fns with handleFirst := fun W it s => handleFirst_ { W with warn := fun c n t s => (none, (W.warn c n t s).2) } it s } := first_no _ (at_ 84 0 0 [0, 0, 0, 0]) s1 rfl (by decide) (by decide +kernel)
theorem handleFirst_wrong5 : ¬Law { fns with handleFirst := fun W it s => handleFirst_ { W with warn := fun _ _ _ s => (none, s) } it s } := first_no _ (at_ 84 0 0 [0, 0, 0, 0]) s0 rfl (by decide) (by decide +kernel)
theorem handleFirst_wrong6 : ¬Law { fns with handleFirst := fun W it s => on (handleFirst_ W it s) fun i => { i with seen := it.seen } } := first_no _ (at_ 84 0 1 [0, 0, 0, 0]) s0 rfl (by decide) (by decide +kernel)
theorem handleFirst_wrong7 : ¬Law { fns with handleFirst := fun W it s => on (handleFirst_ W { it with name := none } s) fun i => { i with name := it.name } } := first_no _ (at_ 84 0 1 [0, 0, 1048576, 0]) s0 rfl (by decide) (by decide +kernel)
theorem handleFirst_wrong8 : ¬Law { fns with handleFirst := fun W it s => on (handleFirst_ W { it with states := it.states.set 0 ⟨1016, .slot⟩ } s) fun i => { i with states := it.states } } :=
  first_no _ { at_ 84 0 0 [0, 0, 0, 0] with states := [⟨1016, .mod⟩, ⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩] } s0 rfl (by decide) (by decide +kernel)
theorem handleFirst_wrong9 : ¬Law { fns with handleFirst := fun W it s => if it.val = 0 then (.error (system (cs "NULL not allowed for slot " ++ called it.id)), s) else handleFirst_ W it s } := first_no _ (at_ 102 0 0 [0, 0, 0, 0]) s0 rfl (by decide) (by decide +kernel)

abbrev Rnd := ∀ {O S : Type}, World O S → It → S → Out O × S
def run (r : Rnd) {O S : Type} (W : World O S) : Nat → It → S → Option (Ret O × S)
  | 0, _, _ => none
  | n + 1, it, s => match r W it s with
    | (.ret y, s) => some (y, s)
    | (.again it, s) => run r W n it s
/-- The arrays: 1 a module with functions and an end; 2 an optional unknown slot, 3 an unknown one; 4 an included array at 1 and a slot behind it; 5 to 9 arrays that include the next one -/
def W1 : World Nat R := mem [(1, [(84, 0, 5), (85, 0, 6), (0, 0, 0)]), (2, [(200, 1, 0), (84, 0, 5)]), (3, [(200, 0, 0)]), (4, [(92, 0, 1000), (87, 0, 1)]), (5, [(92, 2, 6000), (84, 0, 1)]), (6, [(92, 2, 7000)]), (7, [(92, 2, 8000)]), (8, [(92, 2, 9000), (0, 0, 0)]), (9, [(101, 0, 1)]), (10, [(65536 + 84, 0, 5)]), (11, [(84, 0, 0)])]
def start (a : Nat) (sk : Sk) (first : Bool) : It := { init_ it0 a .mod sk with first := first }
def differ (a b : Option (Ret Nat × R)) : Bool := match a, b with | some a, some b => decide (a ≠ b) | _, _ => false
theorem next_no (r : Rnd) (it : It) (l : it.seen.length = 4) (x : differ (run r W1 20 { it with id := invalid } s0) (next_ W1 20 it s0) = true) : ¬Law { fns with next := fun W n it s => run r W n { it with id := invalid } s } := fun q => by
  cases e : run r W1 20 { it with id := invalid } s0 with
  | none => rw [e] at x; cases x
  | some a => cases f : next_ W1 20 it s0 with
    | none => rw [e, f] at x; cases x
    | some b => rw [e, f] at x; exact of_decide_eq_true x (next_det q W1 it s0 l 20 20 a b e f)
def reading (g : Raw → Raw) {O S : Type} (W : World O S) : World O S := { W with read := fun k a => g (W.read k a) }
/-- PySlot_OPTIONAL is not looked at, an unknown slot is passed, included arrays are passed, PySlot_STATIC is not asked for below a definition, the end of an included array is the end, a slot is not looked at in the first run, or looked at in the second one too, four levels are too many, the iterator stays at the slot, the int of an old structure is not cut to 16 bits -/
theorem next_wrong1 : ¬Law { fns with next := fun W n it s => run (fun W => round_ (reading (fun r => { r with flags := r.flags &&& 6 }) W)) W n { it with id := invalid } s } := next_no _ (start 2000 .slot true) rfl (by decide +kernel)
theorem next_wrong2 : ¬Law { fns with next := fun W n it s => run (fun W => round_ (reading (fun r => if r.id = 200 then { r with flags := 1 } else r) W)) W n { it with id := invalid } s } := next_no _ (start 3000 .slot true) rfl (by decide +kernel)
theorem next_wrong3 : ¬Law { fns with next := fun W n it s => run (fun W => round_ (reading (fun r => if r.id = 92 then { r with val := 0 } else r) W)) W n { it with id := invalid } s } := next_no _ (start 4000 .slot true) rfl (by decide +kernel)
theorem next_wrong4 : ¬Law { fns with next := fun W n it s => run (fun W => round_ (reading (fun r => if r.id = 92 then { r with flags := 2 } else r) W)) W n { it with id := invalid } s } := next_no _ { start 4000 .mod true with states := [⟨0, .mod⟩, ⟨4000, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩], cur := 1, level := 1 } rfl (by decide +kernel)
theorem next_wrong5 : ¬Law { fns with next := fun W n it s => run (fun W it s => if (top it).addr = 0 then (.ret ⟨{ it with atEnd := true }, false, none⟩, s) else round_ W it s) W n { it with id := invalid } s } :=
  next_no _ { start 5000 .slot true with states := [⟨5000, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩, ⟨0, .slot⟩], cur := 1, level := 1 } rfl (by decide +kernel)
theorem next_wrong6 : ¬Law { fns with next := fun W n it s => run (fun W it s => round_ W { it with first := false } s) W n { it with id := invalid } s } := next_no _ (start 11000 .slot true) rfl (by decide +kernel)
theorem next_wrong7 : ¬Law { fns with next := fun W n it s => run (fun W it s => round_ W { it with first := true } s) W n { it with id := invalid } s } := next_no _ (start 11000 .slot false) rfl (by decide +kernel)
theorem next_wrong8 : ¬Law { fns with next := fun W n it s => run (fun W it s => if it.level = 4 then (fail_ it (system (cs "too many levels of nested slots")), s) else round_ W it s) W n { it with id := invalid } s } := next_no _ (start 5000 .slot true) rfl (by decide +kernel)
theorem next_wrong9 : ¬Law { fns with next := fun W n it s => run (fun W it s => match round_ W it s with | (.ret y, s) => (.ret { y with it := { y.it with states := it.states } }, s) | y => y) W n { it with id := invalid } s } := next_no _ (start 1000 .slot true) rfl (by decide +kernel)
theorem next_wrong10 : ¬Law { fns with next := fun W n it s => run (fun W => round_ (reading (fun r => if r.id ≥ 65536 then { r with id := 200 } else r) W)) W n { it with id := invalid } s } := next_no _ (start 10000 .mod true) rfl (by decide +kernel)
end PyLean.CoreLibs.Slt.Wrong
