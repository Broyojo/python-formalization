import PyLean.DictSet.ViewOps315

/-!
Properties of the dict-view set operations (`ViewOps315.lean`): for every world, every step of
each body (callbacks that raise or change the world included), and, for operands that behave as
finite sets, that comparisons and `isdisjoint` are the set relations the documentation promises
("keys views are set-like", `Doc/library/stdtypes.rst`, dictionary view objects).
-/

namespace PyLean.DictSet

open PyLean

/-! ## The bodies -/

/-- `all_contained_in`, step by step, for every world: a failed `PyObject_GetIter(self)` is the
result; otherwise the loop runs from the state it left. Each turn: a raising `PyIter_Next` is the
result, the end is `True`; an item is tested by `PySequence_Contains(other, item)` in the state the
`next` left, whose exception or `False` is the result, and a `True` goes on from the state it
left. -/
def ViewAllContainedBody : Prop :=
  ∀ (O I σ : Type) (W : ViewWorld O I σ) (self other : O) (it : I) (fuel : Nat) (s : σ),
    (∀ e s', W.getIter self s = (.error e, s') → allContainedIn315 W self other fuel s = (.error e, s')) ∧
    (∀ s', W.getIter self s = (.ok it, s') → allContainedIn315 W self other fuel s = acLoop W it other fuel s') ∧
    acLoop W it other 0 s = (.error .modelFuel, s) ∧
    (∀ e s', W.next it s = (.error e, s') → acLoop W it other (fuel + 1) s = (.error e, s')) ∧
    (∀ s', W.next it s = (.ok none, s') → acLoop W it other (fuel + 1) s = (.ok true, s')) ∧
    (∀ x s', W.next it s = (.ok (some x), s') →
      (∀ e s'', W.contains other x s' = (.error e, s'') → acLoop W it other (fuel + 1) s = (.error e, s'')) ∧
      (∀ s'', W.contains other x s' = (.ok false, s'') → acLoop W it other (fuel + 1) s = (.ok false, s'')) ∧
      (∀ s'', W.contains other x s' = (.ok true, s'') →
        acLoop W it other (fuel + 1) s = acLoop W it other fuel s''))

theorem viewAllContainedBody_proven : ViewAllContainedBody := by
  intro O I σ W self other it fuel s
  refine ⟨fun e s' h => ?_, fun s' h => ?_, rfl, fun e s' h => ?_, fun s' h => ?_,
    fun x s' h => ⟨fun e s'' h2 => ?_, fun s'' h2 => ?_, fun s'' h2 => ?_⟩⟩
  all_goals first | simp [allContainedIn315, acLoop, h, h2] | simp [allContainedIn315, acLoop, h]

/-- The length test of each operator of `dictview_richcompare` (:6530-6555). -/
def rcTest : CmpOp → Nat → Nat → Bool
  | .eq, a, b | .ne, a, b => a == b
  | .lt, a, b => decide (a < b)
  | .le, a, b => decide (a ≤ b)
  | .gt, a, b => decide (a > b)
  | .ge, a, b => decide (a ≥ b)

/-- The operators that test `other` against `self` (:6548-6555). -/
def rcFlip : CmpOp → Bool
  | .gt | .ge => true
  | _ => false

/-- `dictview_richcompare`, for every world: an `other` that is neither a set nor a keys or items
view is `NotImplemented` with nothing run. Otherwise `len(self)` and then `len(other)`, from the
state the first left, either exception being the result. Then, as a decision table independent of
the `switch`: when the operator's length test fails the answer is `False`, or `True` for `!=`, in
the state the sizes left; when it holds, `all_contained_in` runs from that state, of `self` in
`other`, or of `other` in `self` for `>` and `>=`, and its exception is the result and its answer the
answer, negated for `!=`. -/
def ViewRichcompareBody : Prop :=
  ∀ (O I σ : Type) (W : ViewWorld O I σ) (self other : O) (op : CmpOp) (fuel : Nat) (s : σ),
    (W.isAnySet other = false → W.isViewSet other = false →
      dictviewRichcompare315 W self other op fuel s = (.ok none, s)) ∧
    ((W.isAnySet other || W.isViewSet other) = true →
      (∀ e s1, W.size self s = (.error e, s1) →
        dictviewRichcompare315 W self other op fuel s = (.error e, s1)) ∧
      (∀ ls s1, W.size self s = (.ok ls, s1) →
        (∀ e s2, W.size other s1 = (.error e, s2) →
          dictviewRichcompare315 W self other op fuel s = (.error e, s2)) ∧
        (∀ lo s2, W.size other s1 = (.ok lo, s2) →
          dictviewRichcompare315 W self other op fuel s =
            if rcTest op ls lo then
              match allContainedIn315 W (if rcFlip op then other else self)
                  (if rcFlip op then self else other) fuel s2 with
              | (.ok r, s3) => (.ok (some (if op = .ne then !r else r)), s3)
              | (.error e, s3) => (.error e, s3)
            else (.ok (some (decide (op = .ne))), s2))))

theorem viewRichcompareBody_proven : ViewRichcompareBody := by
  intro O I σ W self other op fuel s
  refine ⟨fun h1 h2 => ?_, fun hset => ⟨fun e s1 h => ?_, fun ls s1 h => ⟨fun e s2 h2 => ?_,
    fun lo s2 h2 => ?_⟩⟩⟩
  · simp [dictviewRichcompare315, h1, h2]
  · have : (!W.isAnySet other && !W.isViewSet other) = false := by
      cases ha : W.isAnySet other <;> cases hb : W.isViewSet other <;> simp_all
    simp [dictviewRichcompare315, this, h]
  · have : (!W.isAnySet other && !W.isViewSet other) = false := by
      cases ha : W.isAnySet other <;> cases hb : W.isViewSet other <;> simp_all
    simp [dictviewRichcompare315, this, h, h2]
  · have : (!W.isAnySet other && !W.isViewSet other) = false := by
      cases ha : W.isAnySet other <;> cases hb : W.isViewSet other <;> simp_all
    cases op
    · simp only [dictviewRichcompare315, this, h, h2, rcArm, rcTest, rcFlip, Bool.false_eq_true,
        ite_false, ite_true]
      cases hc : decide (ls < lo) <;> simp only [ite_false, ite_true, Bool.false_eq_true]
      · rfl
      · rcases allContainedIn315 W self other fuel s2 with ⟨q, s3⟩
        cases q <;> rfl
    · simp only [dictviewRichcompare315, this, h, h2, rcArm, rcTest, rcFlip, Bool.false_eq_true,
        ite_false, ite_true]
      cases hc : decide (ls ≤ lo) <;> simp only [ite_false, ite_true, Bool.false_eq_true]
      · rfl
      · rcases allContainedIn315 W self other fuel s2 with ⟨q, s3⟩
        cases q <;> rfl
    · simp only [dictviewRichcompare315, this, h, h2, rcArm, rcTest, rcFlip, Bool.false_eq_true,
        ite_false, ite_true]
      cases hc : (ls == lo) <;> simp only [ite_false, ite_true, Bool.false_eq_true]
      · rfl
      · rcases allContainedIn315 W self other fuel s2 with ⟨q, s3⟩
        cases q <;> rfl
    · simp only [dictviewRichcompare315, this, h, h2, rcArm, rcTest, rcFlip, Bool.false_eq_true,
        ite_false, ite_true]
      cases hc : (ls == lo) <;> simp only [ite_false, ite_true, Bool.false_eq_true]
      · rfl
      · rcases allContainedIn315 W self other fuel s2 with ⟨q, s3⟩
        cases q <;> rfl
    · simp only [dictviewRichcompare315, this, h, h2, rcArm, rcTest, rcFlip, Bool.false_eq_true,
        ite_false, ite_true]
      cases hc : decide (ls > lo) <;> simp only [ite_false, ite_true, Bool.false_eq_true]
      · rfl
      · rcases allContainedIn315 W other self fuel s2 with ⟨q, s3⟩
        cases q <;> rfl
    · simp only [dictviewRichcompare315, this, h, h2, rcArm, rcTest, rcFlip, Bool.false_eq_true,
        ite_false, ite_true]
      cases hc : decide (ls ≥ lo) <;> simp only [ite_false, ite_true, Bool.false_eq_true]
      · rfl
      · rcases allContainedIn315 W other self fuel s2 with ⟨q, s3⟩
        cases q <;> rfl

/-- `dictviews_isdisjoint`, step by step, for every world. `self is other` answers whether the
view is empty, nothing run. Otherwise, when `other` is a set or a keys or items view, the view's
length is read in the state before `len(other)` runs (so a `__len__` that changes the dict does not
change it), `len(other)`'s exception is the result, and the two swap when `other` is longer; any
other `other` is iterated as it is. `PyObject_GetIter` of the one iterated, from the state so far,
may fail; otherwise the loop, whose turns are: a raising `PyIter_Next` is the result, the end is
`True`, an item is tested against the other operand by `PySequence_Contains`, whose exception is the
result, whose `True` is `False`, and whose `False` goes on from the state it left. -/
def ViewIsdisjointBody : Prop :=
  ∀ (O I σ : Type) (W : ViewWorld O I σ) (self other : O) (fuel : Nat) (s : σ),
    (W.same self other = true →
      dictviewsIsdisjoint315 W self other fuel s = (.ok (W.viewLen self s == 0), s)) ∧
    (W.same self other = false →
      ((W.isAnySet other || W.isViewSet other) = true →
        (∀ e s1, W.size other s = (.error e, s1) →
          dictviewsIsdisjoint315 W self other fuel s = (.error e, s1)) ∧
        (∀ lo s1, W.size other s = (.ok lo, s1) →
          let a := if lo > W.viewLen self s then other else self
          let b := if lo > W.viewLen self s then self else other
          (∀ e s2, W.getIter b s1 = (.error e, s2) →
            dictviewsIsdisjoint315 W self other fuel s = (.error e, s2)) ∧
          (∀ it s2, W.getIter b s1 = (.ok it, s2) →
            dictviewsIsdisjoint315 W self other fuel s = disjLoop W a it fuel s2))) ∧
      ((W.isAnySet other || W.isViewSet other) = false →
        (∀ e s2, W.getIter other s = (.error e, s2) →
          dictviewsIsdisjoint315 W self other fuel s = (.error e, s2)) ∧
        (∀ it s2, W.getIter other s = (.ok it, s2) →
          dictviewsIsdisjoint315 W self other fuel s = disjLoop W self it fuel s2))) ∧
    (∀ (a : O) (it : I),
      disjLoop W a it 0 s = (.error .modelFuel, s) ∧
      (∀ e s', W.next it s = (.error e, s') → disjLoop W a it (fuel + 1) s = (.error e, s')) ∧
      (∀ s', W.next it s = (.ok none, s') → disjLoop W a it (fuel + 1) s = (.ok true, s')) ∧
      (∀ x s', W.next it s = (.ok (some x), s') →
        (∀ e s'', W.contains a x s' = (.error e, s'') → disjLoop W a it (fuel + 1) s = (.error e, s'')) ∧
        (∀ s'', W.contains a x s' = (.ok true, s'') → disjLoop W a it (fuel + 1) s = (.ok false, s'')) ∧
        (∀ s'', W.contains a x s' = (.ok false, s'') →
          disjLoop W a it (fuel + 1) s = disjLoop W a it fuel s'')))

theorem viewIsdisjointBody_proven : ViewIsdisjointBody := by
  intro O I σ W self other fuel s
  refine ⟨fun h => ?_, fun hs => ⟨fun hset => ⟨fun e s1 h => ?_, fun lo s1 h => ?_⟩, fun hset => ?_⟩,
    fun a it => ⟨rfl, fun e s' h => ?_, fun s' h => ?_, fun x s' h => ⟨fun e s'' h2 => ?_,
      fun s'' h2 => ?_, fun s'' h2 => ?_⟩⟩⟩
  · simp [dictviewsIsdisjoint315, h]
  · simp [dictviewsIsdisjoint315, hs, hset, h]
  · refine ⟨fun e s2 h2 => ?_, fun it s2 h2 => ?_⟩ <;>
    · by_cases hl : lo > W.viewLen self s
      · simp only [hl, if_true] at h2
        simp [dictviewsIsdisjoint315, hs, hset, h, hl, h2]
      · simp only [hl, if_false] at h2
        simp [dictviewsIsdisjoint315, hs, hset, h, hl, h2]
  · exact ⟨fun e s2 h2 => by simp [dictviewsIsdisjoint315, hs, hset, h2],
      fun it s2 h2 => by simp [dictviewsIsdisjoint315, hs, hset, h2]⟩
  all_goals first | simp [disjLoop, h, h2] | simp [disjLoop, h]

/-- `_PyDictView_Intersect`, step by step, for every world. When `self` is not a keys or items
view the operands swap. With `n` the view's length in the state on entry: an exact set `other` with
`n ≤ len(other)` is `other.intersection(self)`, whatever that call does. Otherwise, when `other` is
a keys or items view longer than `n` the two swap; then `PySet_New(NULL)`, `PyObject_GetIter` of the
one iterated, each failure being the result, and the loop, whose failure is the result and whose
end gives the new set. Each turn: a raising `next` is the result; the end ends it; an item is tested
against the view (`dict_contains`), whose exception is the result, a miss goes on from the state it
left, and a hit is `PySet_Add(result, item)`, whose failure is the result and which otherwise goes
on. -/
def ViewIntersectBody : Prop :=
  ∀ (O I σ : Type) (W : ViewWorld O I σ) (self0 other0 : O) (fuel : Nat) (s : σ),
    let self := if W.isViewSet self0 then self0 else other0
    let other := if W.isViewSet self0 then other0 else self0
    let n := W.viewLen self s
    ((W.isSetExact other && decide (n ≤ W.exactSetLen other s)) = true →
      dictviewIntersect315 W self0 other0 fuel s = W.callMethod other .intersection self s) ∧
    ((W.isSetExact other && decide (n ≤ W.exactSetLen other s)) = false →
      let sw := W.isViewSet other && decide (W.viewLen other s > n)
      let a := if sw then other else self
      let b := if sw then self else other
      (∀ e s1, W.setNew none s = (.error e, s1) →
        dictviewIntersect315 W self0 other0 fuel s = (.error e, s1)) ∧
      (∀ result s1, W.setNew none s = (.ok result, s1) →
        (∀ e s2, W.getIter b s1 = (.error e, s2) →
          dictviewIntersect315 W self0 other0 fuel s = (.error e, s2)) ∧
        (∀ it s2, W.getIter b s1 = (.ok it, s2) →
          dictviewIntersect315 W self0 other0 fuel s =
            match interLoop W a result it fuel s2 with
            | (.error e, s3) => (.error e, s3)
            | (.ok (), s3) => (.ok result, s3)))) ∧
    (∀ (a result : O) (it : I),
      interLoop W a result it 0 s = (.error .modelFuel, s) ∧
      (∀ e s', W.next it s = (.error e, s') → interLoop W a result it (fuel + 1) s = (.error e, s')) ∧
      (∀ s', W.next it s = (.ok none, s') → interLoop W a result it (fuel + 1) s = (.ok (), s')) ∧
      (∀ x s', W.next it s = (.ok (some x), s') →
        (∀ e s'', W.contains a x s' = (.error e, s'') →
          interLoop W a result it (fuel + 1) s = (.error e, s'')) ∧
        (∀ s'', W.contains a x s' = (.ok false, s'') →
          interLoop W a result it (fuel + 1) s = interLoop W a result it fuel s'') ∧
        (∀ s'', W.contains a x s' = (.ok true, s'') →
          (∀ e s3, W.setAdd result x s'' = (.error e, s3) →
            interLoop W a result it (fuel + 1) s = (.error e, s3)) ∧
          (∀ s3, W.setAdd result x s'' = (.ok (), s3) →
            interLoop W a result it (fuel + 1) s = interLoop W a result it fuel s3))))

theorem viewIntersectBody_proven : ViewIntersectBody := by
  intro O I σ W self0 other0 fuel s
  refine ⟨fun h => ?_, fun h => ⟨fun e s1 h1 => ?_, fun result s1 h1 => ⟨fun e s2 h2 => ?_,
    fun it s2 h2 => ?_⟩⟩, fun a result it => ⟨rfl, fun e s' hn => ?_, fun s' hn => ?_,
    fun x s' hn => ⟨fun e s'' hc => ?_, fun s'' hc => ?_, fun s'' hc => ⟨fun e s3 ha => ?_,
      fun s3 ha => ?_⟩⟩⟩⟩
  · simp only [dictviewIntersect315]
    rw [if_pos h]
  · simp only [dictviewIntersect315]
    rw [if_neg (by simp [h])]
    simp only [h1]
  · simp only [dictviewIntersect315]
    rw [if_neg (by simp [h])]
    simp only [h1, h2]
  · simp only [dictviewIntersect315]
    rw [if_neg (by simp [h])]
    simp only [h1, h2]
    split <;> rename_i heq <;> rw [heq]
  all_goals first | simp [interLoop, hn, hc, ha] | simp [interLoop, hn, hc] | simp [interLoop, hn]

/-- `dictviews_to_set`, `dictviews_sub`, `dictviews_or` and `dictviews_xor`, for every world.
`dictviews_to_set(x)` is `PySet_New` of the dict of a keys view of an exact dict or frozendict, and
`PySet_New(x)` for anything else (an items view, a keys view of a dict subclass, or the other operand
of a reflected operator). `-` and `|` and a `^` that is not between two items views are that set,
whose failure is the result, then `difference_update(other)`, `_PySet_Update(set, other)` or
`symmetric_difference_update(other)` from the state it left, whose failure is the result, and
otherwise the set; `^` between two items views is `dictitems_xor` of their dicts. -/
def ViewSetOpsBody : Prop :=
  ∀ (O I σ : Type) (W : ViewWorld O I σ) (self other : O) (fuel : Nat) (s : σ),
    (W.viewKind self = some .keys → W.dictExact self = true →
      dictviewsToSet315 W self s = W.setNew (some (W.viewDict self)) s) ∧
    ((W.viewKind self = some .keys → W.dictExact self = false) →
      dictviewsToSet315 W self s = W.setNew (some self) s) ∧
    (∀ e s1, dictviewsToSet315 W self s = (.error e, s1) →
      dictviewsSub315 W self other s = (.error e, s1) ∧
      dictviewsOr315 W self other s = (.error e, s1) ∧
      ((W.viewKind self = some .items ∧ W.viewKind other = some .items) ∨
        dictviewsXor315 W self other fuel s = (.error e, s1))) ∧
    (∀ r s1, dictviewsToSet315 W self s = (.ok r, s1) →
      (∀ e s2, W.callMethod r .differenceUpdate other s1 = (.error e, s2) →
        dictviewsSub315 W self other s = (.error e, s2)) ∧
      (∀ x s2, W.callMethod r .differenceUpdate other s1 = (.ok x, s2) →
        dictviewsSub315 W self other s = (.ok r, s2)) ∧
      (∀ e s2, W.setUpdate r other s1 = (.error e, s2) →
        dictviewsOr315 W self other s = (.error e, s2)) ∧
      (∀ s2, W.setUpdate r other s1 = (.ok (), s2) →
        dictviewsOr315 W self other s = (.ok r, s2)) ∧
      (¬(W.viewKind self = some .items ∧ W.viewKind other = some .items) →
        (∀ e s2, W.callMethod r .symmetricDifferenceUpdate other s1 = (.error e, s2) →
          dictviewsXor315 W self other fuel s = (.error e, s2)) ∧
        (∀ x s2, W.callMethod r .symmetricDifferenceUpdate other s1 = (.ok x, s2) →
          dictviewsXor315 W self other fuel s = (.ok r, s2)))) ∧
    (W.viewKind self = some .items → W.viewKind other = some .items →
      dictviewsXor315 W self other fuel s =
        dictitemsXorLockHeld315 W (W.viewDict self) (W.viewDict other) fuel s)

theorem viewSetOpsBody_proven : ViewSetOpsBody := by
  intro O I σ W self other fuel s
  refine ⟨fun h1 h2 => ?_, fun h => ?_, fun e s1 h => ⟨?_, ?_, ?_⟩, fun r s1 h =>
    ⟨fun e s2 h2 => ?_, fun x s2 h2 => ?_, fun e s2 h2 => ?_, fun s2 h2 => ?_, fun hn =>
      ⟨fun e s2 h2 => ?_, fun x s2 h2 => ?_⟩⟩, fun h1 h2 => ?_⟩
  · simp [dictviewsToSet315, h1, h2]
  · cases hk : W.viewKind self with
    | none => simp [dictviewsToSet315, hk]
    | some k => cases k <;> simp_all [dictviewsToSet315]
  · simp [dictviewsSub315, h]
  · simp [dictviewsOr315, h]
  · by_cases hi : W.viewKind self = some .items ∧ W.viewKind other = some .items
    · exact .inl hi
    · right
      have : (W.viewKind self == some .items && W.viewKind other == some .items) = false := by
        cases h1 : W.viewKind self == some .items <;> cases h2 : W.viewKind other == some .items <;>
          simp_all
      simp [dictviewsXor315, this, h]
  · simp [dictviewsSub315, h, h2]
  · simp [dictviewsSub315, h, h2]
  · simp [dictviewsOr315, h, h2]
  · simp [dictviewsOr315, h, h2]
  · have : (W.viewKind self == some .items && W.viewKind other == some .items) = false := by
      cases h1 : W.viewKind self == some .items <;> cases h3 : W.viewKind other == some .items <;>
        simp_all
    simp [dictviewsXor315, this, h, h2]
  · have : (W.viewKind self == some .items && W.viewKind other == some .items) = false := by
      cases h1 : W.viewKind self == some .items <;> cases h3 : W.viewKind other == some .items <;>
        simp_all
    simp [dictviewsXor315, this, h, h2]
  · simp [dictviewsXor315, dictitemsXor315, h1, h2]

/-- `dictitems_xor_lock_held`, step by step, for every world: the copy of `d1`, then
`PySet_New(NULL)`, each failure being the result; the loop from position 0; then `temp.items()`
and `_PySet_Update(result, remaining)`, each failure being the result, and otherwise the new set.
Each turn reads `d2` by `_PyDict_Next` as the world has it then (nothing checks that it kept its
size): the end ends the loop; otherwise the key is looked up in `temp` with `d2`'s stored hash, an
exception being the result; a hit compares `temp`'s value with `d2`'s, `temp`'s on the left, an
exception being the result; an equal pair is deleted from `temp` and an unequal pair or a miss is
added to the result as a new tuple `(key, d2's value)`, each failure being the result, and the loop
goes on from the next position and the state the turn left. -/
def ItemsXorBody : Prop :=
  ∀ (O I σ : Type) (W : ViewWorld O I σ) (d1 d2 temp result : O) (fuel : Nat) (pos : Int) (s : σ),
    (∀ e s1, W.copyDict d1 s = (.error e, s1) → dictitemsXorLockHeld315 W d1 d2 fuel s = (.error e, s1)) ∧
    (∀ s1, W.copyDict d1 s = (.ok temp, s1) →
      (∀ e s2, W.setNew none s1 = (.error e, s2) →
        dictitemsXorLockHeld315 W d1 d2 fuel s = (.error e, s2)) ∧
      (∀ s2, W.setNew none s1 = (.ok result, s2) →
        (∀ e s3, xorLoop W temp result d2 fuel 0 s2 = (.error e, s3) →
          dictitemsXorLockHeld315 W d1 d2 fuel s = (.error e, s3)) ∧
        (∀ s3, xorLoop W temp result d2 fuel 0 s2 = (.ok (), s3) →
          (∀ e s4, W.itemsOf temp s3 = (.error e, s4) →
            dictitemsXorLockHeld315 W d1 d2 fuel s = (.error e, s4)) ∧
          (∀ rem s4, W.itemsOf temp s3 = (.ok rem, s4) →
            (∀ e s5, W.setUpdate result rem s4 = (.error e, s5) →
              dictitemsXorLockHeld315 W d1 d2 fuel s = (.error e, s5)) ∧
            (∀ s5, W.setUpdate result rem s4 = (.ok (), s5) →
              dictitemsXorLockHeld315 W d1 d2 fuel s = (.ok result, s5)))))) ∧
    xorLoop W temp result d2 0 pos s = (.error .modelFuel, s) ∧
    (W.dictNext d2 pos s = none → xorLoop W temp result d2 (fuel + 1) pos s = (.ok (), s)) ∧
    (∀ pos' key val2 hash, W.dictNext d2 pos s = some (pos', key, val2, hash) →
      (∀ e s1, W.getKnownHash temp key hash s = (.error e, s1) →
        xorLoop W temp result d2 (fuel + 1) pos s = (.error e, s1)) ∧
      (∀ val1 s1, W.getKnownHash temp key hash s = (.ok (some val1), s1) →
        ∀ e s2, W.richEq val1 val2 s1 = (.error e, s2) →
          xorLoop W temp result d2 (fuel + 1) pos s = (.error e, s2)) ∧
      (∀ s1, ((∃ val1 s0, W.getKnownHash temp key hash s = (.ok (some val1), s0) ∧
                W.richEq val1 val2 s0 = (.ok true, s1))) →
        (∀ e s2, W.delKnownHash temp key hash s1 = (.error e, s2) →
          xorLoop W temp result d2 (fuel + 1) pos s = (.error e, s2)) ∧
        (∀ s2, W.delKnownHash temp key hash s1 = (.ok (), s2) →
          xorLoop W temp result d2 (fuel + 1) pos s = xorLoop W temp result d2 fuel pos' s2)) ∧
      (∀ s1, (W.getKnownHash temp key hash s = (.ok none, s1) ∨
              ∃ val1 s0, W.getKnownHash temp key hash s = (.ok (some val1), s0) ∧
                W.richEq val1 val2 s0 = (.ok false, s1)) →
        (∀ e s2, W.pairOf key val2 s1 = (.error e, s2) →
          xorLoop W temp result d2 (fuel + 1) pos s = (.error e, s2)) ∧
        (∀ pair s2, W.pairOf key val2 s1 = (.ok pair, s2) →
          (∀ e s3, W.setAdd result pair s2 = (.error e, s3) →
            xorLoop W temp result d2 (fuel + 1) pos s = (.error e, s3)) ∧
          (∀ s3, W.setAdd result pair s2 = (.ok (), s3) →
            xorLoop W temp result d2 (fuel + 1) pos s = xorLoop W temp result d2 fuel pos' s3))))

theorem itemsXorBody_proven : ItemsXorBody := by
  intro O I σ W d1 d2 temp result fuel pos s
  refine ⟨fun e s1 h => ?_, fun s1 h => ⟨fun e s2 h2 => ?_, fun s2 h2 => ⟨fun e s3 h3 => ?_,
    fun s3 h3 => ⟨fun e s4 h4 => ?_, fun rem s4 h4 => ⟨fun e s5 h5 => ?_, fun s5 h5 => ?_⟩⟩⟩⟩,
    rfl, fun h => ?_, fun pos' key val2 hash hn => ⟨fun e s1 hg => ?_, fun val1 s1 hg e s2 he => ?_,
      fun s1 hq => ?_, fun s1 hq => ?_⟩⟩
  · simp [dictitemsXorLockHeld315, h]
  · simp [dictitemsXorLockHeld315, h, h2]
  · simp [dictitemsXorLockHeld315, h, h2, h3]
  · simp [dictitemsXorLockHeld315, h, h2, h3, h4]
  · simp [dictitemsXorLockHeld315, h, h2, h3, h4, h5]
  · simp [dictitemsXorLockHeld315, h, h2, h3, h4, h5]
  · simp [xorLoop, h]
  · simp [xorLoop, hn, hg]
  · simp [xorLoop, hn, hg, he]
  · obtain ⟨val1, s0, hg, he⟩ := hq
    exact ⟨fun e s2 hd => by simp [xorLoop, hn, hg, he, hd],
      fun s2 hd => by simp [xorLoop, hn, hg, he, hd]⟩
  · rcases hq with hg | ⟨val1, s0, hg, he⟩
    · refine ⟨fun e s2 hp => ?_, fun pair s2 hp => ⟨fun e s3 ha => ?_, fun s3 ha => ?_⟩⟩ <;>
        first | simp [xorLoop, hn, hg, hp, ha] | simp [xorLoop, hn, hg, hp]
    · refine ⟨fun e s2 hp => ?_, fun pair s2 hp => ⟨fun e s3 ha => ?_, fun s3 ha => ?_⟩⟩ <;>
        first | simp [xorLoop, hn, hg, he, hp, ha] | simp [xorLoop, hn, hg, he, hp]

/-! ## Operands that are finite sets -/

/-- An equivalence on objects: `__eq__` of the elements, assumed reflexive, symmetric and
transitive (a documented precondition of `set` and `dict`: "objects which compare equal must have
the same hash value", Doc/reference/datamodel.rst `__hash__`). -/
structure BEquiv {O : Type} (r : O → O → Bool) : Prop where
  refl : ∀ a, r a a = true
  symm : ∀ a b, r a b = r b a
  trans : ∀ a b c, r a b = true → r b c = true → r a c = true

section Finite
variable {O I σ : Type} (W : ViewWorld O I σ)

/-- From state `s`, `PyIter_Next(it)` yields `xs` in order and then reports the end. -/
def Yields (it : I) : List O → σ → Prop
  | [], s => ∃ s', W.next it s = (.ok none, s')
  | x :: xs, s => ∃ s', W.next it s = (.ok (some x), s') ∧ Yields it xs s'

/-- An operand that behaves as the finite set `xs` under `r`: `len()` is `len(xs)` and changes
nothing, `iter()` yields `xs` from any state, `x in o` asks whether some element equals `x` and
changes nothing, and no two elements are equal. A view of a dict with honest keys, a set, and a
set subclass that overrides nothing are such operands. -/
structure SetLike (r : O → O → Bool) (a : O) (xs : List O) : Prop where
  size : ∀ s, W.size a s = (.ok xs.length, s)
  iter : ∀ s, ∃ it s', W.getIter a s = (.ok it, s') ∧ Yields W it xs s'
  mem : ∀ x s, W.contains a x s = (.ok (xs.any (r · x)), s)
  nodup : xs.Pairwise (fun x y => r x y = false)

theorem acLoop_yields {other : O} {p : O → Bool} (hc : ∀ x s, W.contains other x s = (.ok (p x), s))
    (it : I) : ∀ (xs : List O) (s : σ) (fuel : Nat), Yields W it xs s → xs.length < fuel →
      (acLoop W it other fuel s).1 = .ok (xs.all p) := by
  intro xs
  induction xs with
  | nil =>
    intro s fuel hy hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨s', h⟩ := hy
    simp [acLoop, h]
  | cons x xs ih =>
    intro s fuel hy hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨s', h, hy'⟩ := hy
    cases hp : p x with
    | false => simp [acLoop, h, hc, hp]
    | true =>
      simp only [acLoop, h, hc, hp, List.all_cons, Bool.true_and]
      exact ih s' n hy' (by simp at hf; omega)

theorem disjLoop_yields {a : O} {p : O → Bool} (hc : ∀ x s, W.contains a x s = (.ok (p x), s))
    (it : I) : ∀ (xs : List O) (s : σ) (fuel : Nat), Yields W it xs s → xs.length < fuel →
      (disjLoop W a it fuel s).1 = .ok (!xs.any p) := by
  intro xs
  induction xs with
  | nil =>
    intro s fuel hy hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨s', h⟩ := hy
    simp [disjLoop, h]
  | cons x xs ih =>
    intro s fuel hy hf
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨s', h, hy'⟩ := hy
    cases hp : p x with
    | true => simp [disjLoop, h, hc, hp]
    | false =>
      simp only [disjLoop, h, hc, hp, List.any_cons, Bool.false_or]
      exact ih s' n hy' (by simp at hf; omega)

end Finite

section Pigeon
variable {O : Type} {r : O → O → Bool}

/-- A list of elements all found in another, with no two equal in either, is no longer than it. -/
theorem vpigeon (H : BEquiv r) :
    ∀ (l m : List O), l.Pairwise (fun a b => r a b = false) →
      m.Pairwise (fun a b => r a b = false) → l.all (fun k => m.any (r · k)) = true →
      l.length ≤ m.length := by
  intro l
  induction l with
  | nil => intro _ _ _ _; simp
  | cons x t ih =>
    intro m hl hm ha
    have hall := List.all_eq_true.mp ha
    obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp (hall x (by simp))
    let m' := m.filter fun w => !r w x
    have hlt : m'.length < m.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨y, hy, by simp [hyx]⟩
    have hrest : t.all (fun k => m'.any (r · k)) = true := by
      apply List.all_eq_true.mpr
      intro z hz
      obtain ⟨w, hw, hwz⟩ := List.any_eq_true.mp (hall z (by simp [hz]))
      apply List.any_eq_true.mpr
      refine ⟨w, List.mem_filter.mpr ⟨hw, ?_⟩, hwz⟩
      have hxz : r x z = false := (List.pairwise_cons.mp hl).1 z hz
      cases hq : r w x with
      | false => rfl
      | true =>
        have : r x z = true := H.trans x w z (by rw [H.symm]; exact hq) hwz
        rw [hxz] at this
        simp at this
    have := ih m' (List.pairwise_cons.mp hl).2 (hm.filter _) hrest
    simp only [List.length_cons]
    omega

/-- A list of elements all found in another at least as long, with no two equal in either, holds
every element of the other. -/
theorem vcaught (H : BEquiv r) (l m : List O) (hl : l.Pairwise (fun a b => r a b = false))
    (hm : m.Pairwise (fun a b => r a b = false)) (hsub : l.all (fun k => m.any (r · k)) = true)
    (hle : m.length ≤ l.length) : m.all (fun k => l.any (r · k)) = true := by
  apply List.all_eq_true.mpr
  intro y hy
  cases hs : l.any (r · y) with
  | true => rfl
  | false =>
    exfalso
    let m' := m.filter fun w => !r w y
    have hlt : m'.length < m.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      exact ⟨y, hy, by simp [H.refl y]⟩
    have hall : l.all (fun k => m'.any (r · k)) = true := by
      apply List.all_eq_true.mpr
      intro k hk
      obtain ⟨w, hw, hwk⟩ := List.any_eq_true.mp (List.all_eq_true.mp hsub k hk)
      apply List.any_eq_true.mpr
      refine ⟨w, List.mem_filter.mpr ⟨hw, ?_⟩, hwk⟩
      cases hq : r w y with
      | false => rfl
      | true =>
        have hky : r k y = true := H.trans k w y (by rw [H.symm]; exact hwk) hq
        have := List.any_eq_false.mp hs k hk
        simp [hky] at this
    have := vpigeon H l m' hl (hm.filter _) hall
    omega

theorem any_any_comm (H : BEquiv r) (xs ys : List O) :
    (xs.any fun x => ys.any (r · x)) = (ys.any fun y => xs.any (r · y)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨y, hy, x, hx, by rw [H.symm]; exact h⟩
  · rintro ⟨y, hy, x, hx, h⟩
    exact ⟨x, hx, y, hy, by rw [H.symm]; exact h⟩

end Pigeon

/-- The set relation an operator asks for, on two lists of elements: `a ⊆ b` is "every element of
`a` equals some element of `b`". -/
def setCmp {O : Type} (r : O → O → Bool) (op : CmpOp) (xs ys : List O) : Bool :=
  let ab := xs.all fun x => ys.any (r · x)
  let ba := ys.all fun y => xs.any (r · y)
  match op with
  | .eq => ab && ba
  | .ne => !(ab && ba)
  | .lt => ab && !ba
  | .le => ab
  | .gt => ba && !ab
  | .ge => ba

/-- Views compare as sets: for a keys or items view `a` and a set or view `b` that behave as the
finite sets `xs` and `ys` under an equivalence (`SetLike`), `a == b`, `a != b`, `a < b`, `a <= b`,
`a > b`, `a >= b` answer the subset relations of `xs` and `ys` (equal, not equal, proper subset,
subset, proper superset, superset), although `dictview_richcompare` tests only one direction and
the lengths. The fuel is any amount above the two lengths. -/
def ViewCompareRefines : Prop :=
  ∀ (O I σ : Type) (W : ViewWorld O I σ) (r : O → O → Bool), BEquiv r →
    ∀ (a b : O) (xs ys : List O), SetLike W r a xs → SetLike W r b ys →
      (W.isAnySet b || W.isViewSet b) = true →
      ∀ (op : CmpOp) (fuel : Nat), xs.length + ys.length < fuel → ∀ s,
        (dictviewRichcompare315 W a b op fuel s).1 = .ok (some (setCmp r op xs ys))

/-- The length tests and one containment answer give the set relations, once a containment bounds
the lengths (pigeonhole) and a containment between lists of equal length goes both ways. -/
theorem cmp_table (xl yl : Nat) (A B : Bool) (L1 : A = true → xl ≤ yl)
    (L2 : A = true → yl ≤ xl → B = true) (L3 : B = true → yl ≤ xl)
    (L4 : B = true → xl ≤ yl → A = true) :
    (if decide (xl < yl) = true then A else false) = (A && !B) ∧
    (if decide (xl ≤ yl) = true then A else false) = A ∧
    (if (xl == yl) = true then A else false) = (A && B) ∧
    (if (xl == yl) = true then !A else true) = !(A && B) ∧
    (if decide (xl > yl) = true then B else false) = (B && !A) ∧
    (if decide (xl ≥ yl) = true then B else false) = B := by
  rcases Nat.lt_trichotomy xl yl with h | h | h
  · have hB : B = false := by
      cases B
      · rfl
      · exact absurd (L3 rfl) (by omega)
    subst hB
    have h1 : decide (xl < yl) = true := by simp [h]
    have h2 : decide (xl ≤ yl) = true := by simp; omega
    have h3 : (xl == yl) = false := by simp; omega
    have h4 : decide (xl > yl) = false := by simp; omega
    have h5 : decide (xl ≥ yl) = false := by simp; omega
    simp only [h1, h2, h3, h4, h5]
    cases A <;> simp
  · subst h
    have h1 : decide (xl < xl) = false := by simp
    have h2 : decide (xl ≤ xl) = true := by simp
    have h3 : (xl == xl) = true := by simp
    have h4 : decide (xl > xl) = false := by simp
    have h5 : decide (xl ≥ xl) = true := by simp
    simp only [h1, h2, h3, h4, h5]
    cases A <;> cases B <;> simp
    · exact absurd (L4 rfl (Nat.le_refl _)) (by simp)
    · exact absurd (L2 rfl (Nat.le_refl _)) (by simp)
  · have hA : A = false := by
      cases A
      · rfl
      · exact absurd (L1 rfl) (by omega)
    subst hA
    have h1 : decide (xl < yl) = false := by simp; omega
    have h2 : decide (xl ≤ yl) = false := by simp; omega
    have h3 : (xl == yl) = false := by simp; omega
    have h4 : decide (xl > yl) = true := by simp; omega
    have h5 : decide (xl ≥ yl) = true := by simp; omega
    simp only [h1, h2, h3, h4, h5]
    cases B <;> simp

theorem viewCompareRefines_proven : ViewCompareRefines := by
  intro O I σ W r H a b xs ys ha hb hset op fuel hf s
  have body := (viewRichcompareBody_proven O I σ W a b op fuel s).2 hset
  have h1 := ((body.2 xs.length s (ha.size s)).2 ys.length s (hb.size s))
  rw [h1]
  have hab : ∀ s', (allContainedIn315 W a b fuel s').1 = .ok (xs.all fun x => ys.any (r · x)) := by
    intro s'
    obtain ⟨it, s'', hg, hy⟩ := ha.iter s'
    simp only [allContainedIn315, hg]
    exact acLoop_yields W (p := fun x => ys.any (r · x)) hb.mem it xs s'' fuel hy (by omega)
  have hba : ∀ s', (allContainedIn315 W b a fuel s').1 = .ok (ys.all fun y => xs.any (r · y)) := by
    intro s'
    obtain ⟨it, s'', hg, hy⟩ := hb.iter s'
    simp only [allContainedIn315, hg]
    exact acLoop_yields W (p := fun y => xs.any (r · y)) ha.mem it ys s'' fuel hy (by omega)
  obtain ⟨sa, hqa⟩ : ∃ s3, allContainedIn315 W a b fuel s = (.ok (xs.all fun x => ys.any (r · x)), s3) :=
    ⟨_, Prod.ext (hab s) rfl⟩
  obtain ⟨sb, hqb⟩ : ∃ s3, allContainedIn315 W b a fuel s = (.ok (ys.all fun y => xs.any (r · y)), s3) :=
    ⟨_, Prod.ext (hba s) rfl⟩
  have T := cmp_table xs.length ys.length _ _ (vpigeon H xs ys ha.nodup hb.nodup)
    (vcaught H xs ys ha.nodup hb.nodup) (vpigeon H ys xs hb.nodup ha.nodup)
    (vcaught H ys xs hb.nodup ha.nodup)
  obtain ⟨Tlt, Tle, Teq, Tne, Tgt, Tge⟩ := T
  cases op
  · simp only [rcTest, rcFlip, setCmp, Bool.false_eq_true, if_false, hqa, reduceCtorEq]
    rw [← Tlt]; split <;> rfl
  · simp only [rcTest, rcFlip, setCmp, Bool.false_eq_true, if_false, hqa, reduceCtorEq]
    rw [← Tle]; split <;> rfl
  · simp only [rcTest, rcFlip, setCmp, Bool.false_eq_true, if_false, hqa, reduceCtorEq]
    rw [← Teq]; split <;> rfl
  · simp only [rcTest, rcFlip, setCmp, Bool.false_eq_true, if_false, if_true, hqa]
    rw [← Tne]; split <;> rfl
  · simp only [rcTest, rcFlip, setCmp, if_true, hqb, reduceCtorEq]
    rw [← Tgt]; split <;> rfl
  · simp only [rcTest, rcFlip, setCmp, if_true, hqb, reduceCtorEq]
    rw [← Tge]; split <;> rfl


/-- `isdisjoint` is "no element in common": for a keys or items view `a` and an operand `b` that
behave as the finite sets `xs` and `ys` under an equivalence (`SetLike`; the view's length is
`len(xs)`), and `a is not b`, `a.isdisjoint(b)` is `True` exactly when no element of `ys` equals an
element of `xs`, whichever of the two the body iterates. -/
def ViewDisjointRefines : Prop :=
  ∀ (O I σ : Type) (W : ViewWorld O I σ) (r : O → O → Bool), BEquiv r →
    ∀ (a b : O) (xs ys : List O), SetLike W r a xs → SetLike W r b ys →
      (∀ s, W.viewLen a s = xs.length) → W.same a b = false →
      ∀ (fuel : Nat), xs.length + ys.length < fuel → ∀ s,
        (dictviewsIsdisjoint315 W a b fuel s).1 = .ok (!(ys.any fun y => xs.any (r · y)))

theorem viewDisjointRefines_proven : ViewDisjointRefines := by
  intro O I σ W r H a b xs ys ha hb hl hsame fuel hf s
  have body := (viewIsdisjointBody_proven O I σ W a b fuel s).2.1 hsame
  cases hset : (W.isAnySet b || W.isViewSet b) with
  | false =>
    obtain ⟨it, s2, hg, hy⟩ := hb.iter s
    rw [(body.2 hset).2 it s2 hg]
    exact disjLoop_yields W (p := fun y => xs.any (r · y)) ha.mem it ys s2 fuel hy (by omega)
  | true =>
    have h1 := (body.1 hset).2 ys.length s (hb.size s)
    simp only [hl] at h1
    by_cases hc : ys.length > xs.length
    · simp only [hc, if_true] at h1
      obtain ⟨it, s2, hg, hy⟩ := ha.iter s
      rw [h1.2 it s2 hg, ← any_any_comm H]
      exact disjLoop_yields W (p := fun x => ys.any (r · x)) hb.mem it xs s2 fuel hy (by omega)
    · simp only [hc, if_false] at h1
      obtain ⟨it, s2, hg, hy⟩ := hb.iter s
      rw [h1.2 it s2 hg]
      exact disjLoop_yields W (p := fun y => xs.any (r · y)) ha.mem it ys s2 fuel hy (by omega)

/-! ## In the world of the dict and set models -/

/-- `-`, `|` and `^` of a view, run in `envWorld` (the reviewed dict and set models as callees):
`d.keys() - o` is `set(d)` (by the dict fast path of `set_update_internal` for an exact dict, by
iterating the view otherwise) then `difference_update(o)`; `|` is that set then `set.update(o)`;
`^` (unless both are items views) is that set then `symmetric_difference_update(o)`; each failure is
the result. These are the compositions of `makeNewSet`, `setDifferenceUpdateMulti`, `setUpdate` and
`setSymmetricDifferenceUpdate` that `Views.lean` spells out. -/
def ViewSetOpsModel : Prop :=
  ∀ (K V : Type) [DecidableEq K] (E : Env K V) (id fuel : Nat) (v : View K V) (o : ViewArg K V),
    vRunSet (dictviewsSub315 (envWorld E id false) (.arg (.view v)) (.arg o)) =
      dictviewsSub E (.view v) o id ∧
    vRunSet (dictviewsOr315 (envWorld E id false) (.arg (.view v)) (.arg o)) =
      dictviewsOr E (.view v) o id ∧
    (v.kind ≠ .items ∨ (∀ w, o ≠ .view w) ∨ (∀ w, o = .view w → w.kind ≠ .items) →
      vRunSet (dictviewsXor315 (envWorld E id false) (.arg (.view v)) (.arg o) fuel) =
        dictviewsXor E (.view v) o id)

theorem viewSetOpsModel_proven : ViewSetOpsModel := by
  intro K V _ E id fuel v o
  have hts : ∀ st : VSt K V, dictviewsToSet315 (envWorld E id false) (.arg (.view v)) st =
      match dictviewsToSet E (.view v) id with
      | .ok r => (.ok .res, { st with res := r })
      | .error e => (.error e, st) := by
    intro st
    cases hk : v.kind <;> cases hx : v.exactDict <;>
      simp [dictviewsToSet315, dictviewsToSet, envWorld, hk, hx, ViewArg.toSetArg] <;>
      split <;> (rename_i h; simp only [h])
  refine ⟨?_, ?_, fun hn => ?_⟩
  · simp only [vRunSet, dictviewsSub315, hts, dictviewsSub]
    cases dictviewsToSet E (.view v) id with
    | error e => rfl
    | ok r =>
      simp only [envWorld, onRes, runNew]
      cases setDifferenceUpdateMulti E.S [o.toSetArg E] (tempId id) r with
      | mk q s => cases q <;> rfl
  · simp only [vRunSet, dictviewsOr315, hts, dictviewsOr]
    cases dictviewsToSet E (.view v) id with
    | error e => rfl
    | ok r =>
      simp only [envWorld, onRes, runNew]
      cases setUpdate E.S (o.toSetArg E) r with
      | mk q s => cases q <;> rfl
  · have hno : (ViewWorld.viewKind (envWorld E id false) (.arg (.view v)) == some .items &&
        ViewWorld.viewKind (envWorld E id false) (.arg o) == some .items) = false := by
      rcases hn with h | h | h
      · simp [envWorld, h]
      · cases o with
        | view w => exact absurd rfl (h w)
        | _ => simp [envWorld]
      · cases o with
        | view w => simp [envWorld, h w rfl]
        | _ => simp [envWorld]
    have hold : dictviewsXor E (.view v) o id =
        match dictviewsToSet E (.view v) id with
        | .error e => .error e
        | .ok r => runNew (setSymmetricDifferenceUpdate E.S (o.toSetArg E) (tempId id)) r := by
      rcases hn with h | h | h
      · cases o <;> simp [dictviewsXor, h] <;> split <;> (rename_i h; simp only [h])
      · cases o with
        | view w => exact absurd rfl (h w)
        | _ => simp [dictviewsXor] <;> split <;> (rename_i h; simp only [h])
      · cases o with
        | view w => simp [dictviewsXor, h w rfl] <;> split <;> (rename_i h; simp only [h])
        | _ => simp [dictviewsXor] <;> split <;> (rename_i h; simp only [h])
    rw [hold]
    simp only [vRunSet, dictviewsXor315, hno, hts]
    simp only [Bool.false_eq_true, ite_false]
    cases dictviewsToSet E (.view v) id with
    | error e => rfl
    | ok r =>
      simp only [envWorld, onRes, runNew]
      cases setSymmetricDifferenceUpdate E.S (o.toSetArg E) (tempId id) r with
      | mk q s => cases q <;> rfl


/-! ## `repr` of a view -/

/-- `dictview_repr`, for every world: a failed `Py_ReprEnter` is the result, with no leave; a view
already being printed is `...`, with no leave; otherwise a failed `list(view)` or a failed `repr` of
the list is the result, and a success is `<type name>(<repr of the list>)`, and in each of these
three cases `Py_ReprLeave` is the last thing done, on the state the failing or last call left. -/
def ViewReprBody : Prop :=
  ∀ (O σ : Type) (tp : String) (enter : σ → Py Bool × σ) (toList : σ → Py O × σ)
    (lrepr : O → σ → Py String × σ) (leave : σ → σ) (s : σ),
    (∀ e s1, enter s = (.error e, s1) → dictviewRepr315 tp enter toList lrepr leave s = (.error e, s1)) ∧
    (∀ s1, enter s = (.ok true, s1) → dictviewRepr315 tp enter toList lrepr leave s = (.ok "...", s1)) ∧
    (∀ s1, enter s = (.ok false, s1) →
      (∀ e s2, toList s1 = (.error e, s2) →
        dictviewRepr315 tp enter toList lrepr leave s = (.error e, leave s2)) ∧
      (∀ seq s2, toList s1 = (.ok seq, s2) →
        (∀ e s3, lrepr seq s2 = (.error e, s3) →
          dictviewRepr315 tp enter toList lrepr leave s = (.error e, leave s3)) ∧
        (∀ r s3, lrepr seq s2 = (.ok r, s3) →
          dictviewRepr315 tp enter toList lrepr leave s = (.ok s!"{tp}({r})", leave s3))))

theorem viewReprBody_proven : ViewReprBody := by
  intro O σ tp enter toList lrepr leave s
  refine ⟨fun e s1 h => ?_, fun s1 h => ?_, fun s1 h => ⟨fun e s2 h2 => ?_, fun seq s2 h2 =>
    ⟨fun e s3 h3 => ?_, fun r s3 h3 => ?_⟩⟩⟩
  · simp [dictviewRepr315, h]
  · simp [dictviewRepr315, h]
  · simp [dictviewRepr315, h, h2]
  · simp [dictviewRepr315, h, h2, h3]
  · simp [dictviewRepr315, h, h2, h3]

end PyLean.DictSet

