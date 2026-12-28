import PyLean.BytesObj.Seq.SliceProps
import PyLean.BytesObj.Seq.CApiContent
import PyLean.BytesObj.Seq.MiscProps

/-!
`l[slice]` with the step 0, and `PyList_AsTuple` and two tuple constructors for every length, the
empty one too (Objects/listobject.c, Objects/tupleobject.c, CPython 3.15.2).
-/

namespace PyLean.BytesObj.Seq.Mend

open PyLean PyLean.RangeSlice PyLean.BytesObj.Seq

/-- `list_slice_subscript` (listobject.c:3694-3703) and `_PyList_SliceSubscript` (:3706-3709), which is a
call of it: the read of `l[s]` for every slice. -/
def ListSliceOf (get : {α : Type} → List α → Slice → Py (LObj α)) : Prop :=
  ∀ (α : Type) (l : List α) (s : Slice), (l.length : Int) ≤ (ssizeMax - tupleBase) / 8 →
    (s.step = some 0 → get l s = .error (.valueError "slice step cannot be zero")) ∧
    (s.step ≠ some 0 → ∃ ps o, listSlicePositions l.length s = .ok ps ∧
      (∀ p ∈ ps, 0 ≤ p ∧ p < l.length) ∧ get l s = .ok o ∧ o.items.map some = ps.map (slot l))

def ListSlice : Prop := ListSliceOf listGetSlice

theorem listSlice_proven : ListSlice := by
  intro α l s hl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have e : sliceUnpack s = .error (.valueError "slice step cannot be zero") := by
      have h0 : clampSsize 0 = 0 := by decide
      simp only [sliceUnpack, h, h0]
      rfl
    simp only [listGetSlice, e, bind, Except.bind]
  · obtain ⟨ps, h1, h2, _, o, h3, h4⟩ := sliceReads_proven α { items := l, tracked := true } s hl h
    exact ⟨ps, o, h1, h2, h3, h4⟩

/-- An empty list for `l[::0]` (the review's). -/
theorem zeroStepEmpty_wrong : ¬ ListSliceOf (fun l s => if s.step = some 0 then .ok LObj.empty else listGetSlice l s) :=
  fun h => absurd (congrArg (·.toOption.map (·.items)) ((h Nat [1] ⟨none, none, some 0⟩ (by decide)).1 rfl)) (by decide)
/-- `l[::0]` read as `l[::1]`. -/
theorem zeroStepOne_wrong : ¬ ListSliceOf (fun l s => listGetSlice l (if s.step = some 0 then { s with step := none } else s)) :=
  fun h => absurd (congrArg (·.toOption.map (·.items)) ((h Nat [1] ⟨none, none, some 0⟩ (by decide)).1 rfl))
    (by decide +kernel)
/-- Always the error. -/
theorem alwaysError_wrong : ¬ ListSliceOf (fun _ _ => .error (.valueError "slice step cannot be zero")) := fun h => by
  obtain ⟨_, _, _, _, h3, _⟩ := (h Nat [1] ⟨none, none, none⟩ (by decide)).2 (by decide)
  exact absurd h3 (by simp)

/-- `PyList_AsTuple` (listobject.c:3281-3293), `_PyTuple_FromStackRefStealOnSuccess` (tupleobject.c:472-494)
and `_PyTuple_FromArraySteal` (:497-516), for every number of items: none gives the one empty tuple,
otherwise a new tuple of the items in order. `mt` tells which items the collector may track. -/
def ToTupleOf (asTuple : {α : Type} → (α → Bool) → Option (List α) → Py (TRes α))
    (stack : {α : Type} → (α → Bool) → List α → Py (TRes α)) (steal : {α : Type} → List α → Py (TRes α)) : Prop :=
  ∀ (α : Type) (mt : α → Bool) (l : List α),
    asTuple mt (none : Option (List α)) = .error systemError ∧
    (l = [] → asTuple mt (some l) = .ok .empty ∧ stack mt l = .ok .empty ∧ steal l = .ok .empty) ∧
    (l ≠ [] → (l.length : Int) ≤ tupleLimit →
      asTuple mt (some l) = .ok (.fresh { items := l, tracked := l.any mt }) ∧
      stack mt l = .ok (.fresh { items := l, tracked := l.any mt }) ∧
      steal l = .ok (.fresh { items := l, tracked := true })) ∧
    (tupleLimit < l.length → asTuple mt (some l) = .error memoryError ∧ stack mt l = .error memoryError ∧
      steal l = .error memoryError)

def ToTuple : Prop := ToTupleOf pyListAsTuple tupleFromStackRef tupleFromArraySteal

theorem toTuple_proven : ToTuple := by
  intro α mt l
  refine ⟨rfl, fun h => by subst h; exact ⟨rfl, rfl, rfl⟩, fun h hl => ?_, fun hl => ?_⟩
  · obtain ⟨a, b, c, _⟩ := tupleConstruct_proven α mt mt l { items := l, tracked := true } true true [] 0 h hl
    exact ⟨a, b, c⟩
  · have hlim : tupleLimit = (ssizeMax - tupleBase) / 8 := rfl
    have h0 : (0 : Int) ≤ tupleLimit := by decide
    have hne : l.length ≠ 0 := by omega
    have ha : tupleAlloc l.length = .error memoryError := by
      unfold tupleAlloc
      rw [if_neg (by omega), if_pos (by omega)]
    refine ⟨?_, ?_, ?_⟩
    · simp only [pyListAsTuple, tupleFromArray, if_neg hne, ha]
    · simp only [tupleFromStackRef, tupleFromArray, if_neg hne, ha]
    · simp only [tupleFromArraySteal, if_neg hne, ha]

/-- `SystemError` for an empty list, whose `ob_item` is NULL (the review's). -/
theorem emptyListError_wrong (b c) : ¬ ToTupleOf (fun mt l => match l with
    | some [] => .error systemError | l => pyListAsTuple mt l) b c :=
  fun h => absurd ((h Nat (fun _ => false) []).2.1 rfl).1 (by simp)
/-- A new empty tuple (the review's), in each of the two constructors. -/
theorem freshEmpty_wrong (a c) : ¬ ToTupleOf a (fun mt l => .ok (.fresh { items := l, tracked := l.any mt })) c :=
  fun h => absurd ((h Nat (fun _ => false) []).2.1 rfl).2.1 (by simp)
theorem freshEmptySteal_wrong (a b) : ¬ ToTupleOf a b (fun l => .ok (.fresh { items := l, tracked := true })) :=
  fun h => absurd ((h Nat (fun _ => false) []).2.1 rfl).2.2 (by simp)
/-- The items in reverse. -/
theorem reversed_wrong (a c) : ¬ ToTupleOf a (fun mt l => tupleFromStackRef mt l.reverse) c :=
  fun h => absurd (congrArg (fun r : Py (TRes Nat) => match r with | .ok (.fresh t) => t.items | _ => [])
    ((h Nat (fun _ => false) [1, 2]).2.2.1 (by decide) (by decide)).2.1) (by decide)

end PyLean.BytesObj.Seq.Mend
