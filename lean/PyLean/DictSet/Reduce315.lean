import PyLean.DictSet.Iter

/-!
`__reduce__` of the six dict iterators (CPython 3.15.2, `dictiter_reduce`,
`Objects/dictobject.c:6360-6373`): `(iter, (list(copy of it),))`.
-/

namespace PyLean.DictSet

open PyLean

/-- `it.__reduce__()` for every dict and every iterator state, forward or reverse, of keys, values or
items, and every outcome of the builtins lookup and the tuple allocation:
* it is what `list(it)` would give at that moment, and `it` itself is not advanced (the model's
  `dictiterReduce` returns no iterator, so `list(it)` afterwards still gives that list);
* a failure of that `list` is the result even when the builtins lookup would fail too; after a
  successful `list`, a failed lookup of `builtins.iter` is the result, then a failed allocation;
* an iterator whose dict changed size (and is not exhausted) gives `RuntimeError("dictionary changed
  size during iteration")`, an exhausted one `[]`;
* on a well-formed dict, combined or split, a new forward iterator gives the dict's list in order and
  a new reverse one the list reversed.
Source: the pickle protocol (`__reduce__` gives a callable and its arguments that rebuild the
object); checked on 3.15.2: `iter({1: 2, 3: 4, 5: 6}).__reduce__()` is `(iter, ([1, 3, 5],))`, after
one `next` `(iter, ([3, 5],))` and `list(it)` is still `[3, 5]`, `reversed`/items/values alike,
exhausted `(iter, ([],))`; after `d[7] = 8` it raises `RuntimeError: dictionary changed size during
iteration`; with `builtins.iter` deleted it raises `AttributeError: iter`, unless the dict changed
size, which raises the `RuntimeError`. -/
def ReduceSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool)
    (d : PyDict K V) (di : DictIter) (iterB pack : Py Unit),
    dictiterReduce d di (.ok ()) (.ok ()) = (dictiterToList d di).1 ∧
    (∀ e, (dictiterToList d di).1 = .error e → dictiterReduce d di iterB pack = .error e) ∧
    (∀ l, (dictiterToList d di).1 = .ok l →
      (∀ e, iterB = .error e → dictiterReduce d di iterB pack = .error e) ∧
      (∀ e, iterB = .ok () → pack = .error e → dictiterReduce d di iterB pack = .error e)) ∧
    (di.alive = true → di.used ≠ d.used →
      dictiterReduce d di iterB pack =
        .error (runtimeError "dictionary changed size during iteration")) ∧
    (di.alive = false → dictiterReduce d di (.ok ()) (.ok ()) = .ok []) ∧
    ((DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d) → ∀ kind : IterKind,
      dictiterReduce d (dictiterNew d kind false) (.ok ()) (.ok ()) = .ok (dictAssoc d) ∧
      dictiterReduce d (dictiterNew d kind true) (.ok ()) (.ok ()) = .ok (dictAssoc d).reverse)

theorem reduceSpec_proven : ReduceSpec := by
  intro K V _ hf eqv isStr d di iterB pack
  have hok : dictiterReduce d di (.ok ()) (.ok ()) = (dictiterToList d di).1 := by
    simp only [dictiterReduce]
    cases (dictiterToList d di).1 <;> rfl
  refine ⟨hok, fun e h => by simp [dictiterReduce, h], fun l h => ⟨fun e he => ?_,
    fun e hb hp => ?_⟩, fun ha hu => ?_, fun ha => ?_, fun hd kind => ?_⟩
  · simp [dictiterReduce, h, he]
  · simp [dictiterReduce, h, hb, hp]
  · have hne : (di.used != (d.used : Int)) = true := by simpa using hu
    have hl : (dictiterToList d di).1 =
        .error (runtimeError "dictionary changed size during iteration") := by
      have hfuel : d.body.nentries + d.used + 2 = (d.body.nentries + d.used + 1) + 1 := rfl
      simp only [dictiterToList, dictiterLengthHint, dictiterLen, ha, Bool.true_and,
        decide_eq_true_eq, hu, if_false]
      simp only [toU64, Nat.zero_le, ge_iff_le]
      rw [hfuel]
      simp only [dictiterDrain, dictiterNext]
      cases hr : di.rev
      · simp [dictiterNextForward, ha, hne]
      · simp [dictiterNextReverse, ha, hne]
    simp [dictiterReduce, hl]
  · have hl : (dictiterToList d di).1 = .ok [] := by
      have hfuel : d.body.nentries + d.used + 2 = (d.body.nentries + d.used + 1) + 1 := rfl
      simp only [dictiterToList, dictiterLengthHint, dictiterLen, ha, Bool.false_and,
        Bool.false_eq_true, if_false]
      rw [hfuel]
      simp only [dictiterDrain, dictiterNext]
      cases hr : di.rev
      · simp [dictiterNextForward, ha]
      · simp [dictiterNextReverse, ha]
    rw [hok, hl]
  · obtain ⟨h1, h2⟩ := iter_toList d hd kind
    have e1 : ∀ di', dictiterReduce d di' (.ok ()) (.ok ()) = (dictiterToList d di').1 := by
      intro di'
      simp only [dictiterReduce]
      cases (dictiterToList d di').1 <;> rfl
    rw [e1, e1]
    exact ⟨h1, h2⟩

end PyLean.DictSet
