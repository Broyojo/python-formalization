import PyLean.CoreLibs.EnumDC.DictUpdate
import PyLean.CoreLibs.EnumDC.EnumTypeG2Props

/-!
The whole body of `DictUpdate.lean`: `dict.update(arg)` on a `str`-keyed dict, every path of `dict_update_arg`,
`dict_merge`, `dict_dict_merge`, `PyMapping_Keys`/`method_output_as_list`, the generic merge loop,
`merge_from_seq2_lock_held` and `PySequence_Fast`.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O D : Type}

/-- `d.update(arg)` (CPython 3.15.2, Objects/dictobject.c:3991-4005, :4258-4354, :4170-4256, :4051-4138,
Objects/abstract.c:2432-2469, :2103-2129), every outcome and the exact state of `d` after it, for every object model,
attribute lookup, call, iterator, `__getitem__` and state (scope of `DictUpdate.lean`):

* `dict_update_arg`: an exact `dict`/`frozendict` goes to `dict_merge` with no Python code; any other argument (a dict
  subclass included) first has `keys` looked up: an `AttributeError` (or subclass) goes to `dict_merge_from_seq2`, any
  other exception goes out, a found `keys` goes to `dict_merge`, each in the state the lookup left;
* `dict_merge`: a `dict`/`frozendict` (or subclass) whose type keeps `dict_iter` has its stored items copied
  (`ddmState`), whatever its `keys` or `__getitem__` do; anything else takes the generic path: `PyMapping_Keys`
  (exception out) and the loop;
* `dict_dict_merge`: `d.update(d)` or an empty argument leaves the state as it was; otherwise the argument's items, in
  order, are stored into `d` (an existing key keeps its place and takes the new value, a new key goes last);
* `PyMapping_Keys`: an exact dict's keys; otherwise `keys` looked up (exception out) and called with no arguments
  (exception out); an exact list is used as it is (read live by the loop); otherwise `iter()` of it, whose
  `TypeError` (or subclass) becomes `TypeError("<T>.keys() must return an iterable, not <U>")` and any other exception
  goes out, then `list()` of the iterator (exception out);
* the generic loop: at index `i` of the key list as it is now, the end stops with success; otherwise `arg[key]`
  (exception out, keeping every item stored before), then `d[key] = value` (an exact `str` by its text, any other key
  through its own `__hash__`/`__eq__`), then index `i + 1`;
* `dict_merge_from_seq2`: `iter(arg)` (exception out), then per element `next()` (exception out; the end is success),
  `PySequence_Fast` (an exact list's current items, an exact tuple's items, otherwise `iter()` whose `TypeError`
  becomes `TypeError("object is not iterable")`, then `list()`), a length other than 2 the `ValueError` "dictionary
  update sequence element #i has length n; 2 is required", otherwise `d[key] = value`, the items stored so far kept;
* the loops run with `2 ^ 64` steps of fuel (a successor), `modelFuel` only after that many. -/
def DictUpdateExact : Prop :=
  ∀ (X : DUEnv σ O D) (d : D) (s : σ),
    (∀ arg src it, X.anyDict arg = some (src, true, it) → dictUpdate X d arg s = dictMerge X d arg s) ∧
    (∀ arg, (∀ src it, X.anyDict arg ≠ some (src, true, it)) →
      (∀ e s1, X.getattrO arg "keys".toList s = .error e s1 → dictUpdate X d arg s =
        if excIs X.excParent e "AttributeError" then mergeSeq2 X d arg s1 else .error e s1) ∧
      (∀ v s1, X.getattrO arg "keys".toList s = .ok v s1 → dictUpdate X d arg s = dictMerge X d arg s1)) ∧
    (∀ b src ex, X.anyDict b = some (src, ex, true) → dictMerge X d b s = .ok () (ddmState X d src s)) ∧
    (∀ b, (∀ src ex, X.anyDict b ≠ some (src, ex, true)) →
      (∀ e s1, mappingKeys X b s = .error e s1 → dictMerge X d b s = .error e s1) ∧
      (∀ ks s1, mappingKeys X b s = .ok ks s1 → dictMerge X d b s = mergeKeysLoop X d b ks duFuel 0 s1)) ∧
    (∀ src, (X.sameD src d = true ∨ X.nsGet s src = []) → ddmState X d src s = s) ∧
    (∀ src, X.sameD src d = false → X.nsGet s src ≠ [] → ddmState X d src s =
      X.nsSet d ((X.nsGet s src).foldl (fun acc p => nsStore acc p.1 p.2) (X.nsGet s d)) s) ∧
    (∀ b src it, X.anyDict b = some (src, true, it) →
      mappingKeys X b s = .ok (.fresh ((X.nsGet s src).map (fun p => X.ofStr p.1))) s) ∧
    (∀ b, (∀ src it, X.anyDict b ≠ some (src, true, it)) →
      (∀ e s1, X.getattrO b "keys".toList s = .error e s1 → mappingKeys X b s = .error e s1) ∧
      ∀ f s1, X.getattrO b "keys".toList s = .ok f s1 →
      (∀ e s2, X.call f [] s1 = .error e s2 → mappingKeys X b s = .error e s2) ∧
      ∀ out s2, X.call f [] s1 = .ok out s2 →
      (X.isExactList out = true → mappingKeys X b s = .ok (.live out) s2) ∧
      (X.isExactList out = false →
        (∀ e s3, X.getIter out s2 = .error e s3 → mappingKeys X b s =
          .error (if excIs X.excParent e "TypeError" then
            .typeError (mustIterMsg X b "keys".toList out)
            else e) s3) ∧
        ∀ it s3, X.getIter out s2 = .ok it s3 →
        (∀ e s4, X.seqList it s3 = .error e s4 → mappingKeys X b s = .error e s4) ∧
        (∀ l s4, X.seqList it s3 = .ok l s4 → mappingKeys X b s = .ok (.fresh l) s4))) ∧
    (∀ b ks i, mergeKeysLoop X d b ks 0 i s = .error .modelFuel s) ∧
    (∀ b ks n i, (ks.items X s)[i]? = none → mergeKeysLoop X d b ks (n + 1) i s = .ok () s) ∧
    (∀ b ks n i k, (ks.items X s)[i]? = some k →
      (∀ e s1, X.getitem b k s = .error e s1 → mergeKeysLoop X d b ks (n + 1) i s = .error e s1) ∧
      (∀ v s1, X.getitem b k s = .ok v s1 → mergeKeysLoop X d b ks (n + 1) i s =
        andThen (setItem X d k v s1) (fun _ s2 => mergeKeysLoop X d b ks n (i + 1) s2))) ∧
    (∀ ks, KeySrc.items X s (.fresh ks) = ks) ∧ (∀ o, KeySrc.items X s (.live o) = X.listItems s o) ∧
    (∀ k v n, X.asStr k = some n → setItem X d k v s = .ok () (X.nsSet d (nsStore (X.nsGet s d) n v) s)) ∧
    (∀ k v, X.asStr k = none → setItem X d k v s = X.setOther d k v s) ∧
    (∀ seq2,
      (∀ e s1, X.getIter seq2 s = .error e s1 → mergeSeq2 X d seq2 s = .error e s1) ∧
      (∀ it s1, X.getIter seq2 s = .ok it s1 → mergeSeq2 X d seq2 s = seq2Loop X d it duFuel 0 s1)) ∧
    (∀ it i, seq2Loop X d it 0 i s = .error .modelFuel s) ∧
    (∀ it n i,
      (∀ e s1, X.iterNext it s = .error e s1 → seq2Loop X d it (n + 1) i s = .error e s1) ∧
      (∀ s1, X.iterNext it s = .ok none s1 → seq2Loop X d it (n + 1) i s = .ok () s1) ∧
      ∀ item s1, X.iterNext it s = .ok (some item) s1 →
      (∀ e s2, seqFast X item s1 = .error e s2 → seq2Loop X d it (n + 1) i s = .error e s2) ∧
      (∀ k v s2, seqFast X item s1 = .ok [k, v] s2 → seq2Loop X d it (n + 1) i s =
        andThen (setItem X d k v s2) (fun _ s3 => seq2Loop X d it n (i + 1) s3)) ∧
      (∀ l s2, seqFast X item s1 = .ok l s2 → l.length ≠ 2 → seq2Loop X d it (n + 1) i s =
        .error (.valueError (seq2LenMsg i l.length)) s2)) ∧
    (∀ item, X.isExactList item = true → seqFast X item s = .ok (X.listItems s item) s) ∧
    (∀ item l, X.isExactList item = false → X.exactTuple item = some l → seqFast X item s = .ok l s) ∧
    (∀ item, X.isExactList item = false → X.exactTuple item = none →
      (∀ e s1, X.getIter item s = .error e s1 → seqFast X item s =
        .error (if excIs X.excParent e "TypeError" then .typeError "object is not iterable" else e) s1) ∧
      (∀ it s1, X.getIter item s = .ok it s1 → seqFast X item s = X.seqList it s1)) ∧
    duFuel = (2 ^ 64 - 1) + 1

theorem dictUpdate_notExact (X : DUEnv σ O D) (d : D) (arg : O) (h : ∀ src it, X.anyDict arg ≠ some (src, true, it)) :
    dictUpdate X d arg = (do
      let hk ← hasAttrE X arg "keys".toList
      if hk then dictMerge X d arg else mergeSeq2 X d arg) := by
  unfold dictUpdate
  rcases h0 : X.anyDict arg with _ | ⟨src, ex, it⟩
  · rfl
  · cases ex
    · rfl
    · exact absurd h0 (h src it)

theorem dictMerge_generic (X : DUEnv σ O D) (d : D) (b : O) (h : ∀ src ex, X.anyDict b ≠ some (src, ex, true)) :
    dictMerge X d b = dictMergeGeneric X d b := by
  unfold dictMerge
  rcases h0 : X.anyDict b with _ | ⟨src, ex, it⟩
  · rfl
  · cases it
    · rfl
    · exact absurd h0 (h src ex)

theorem mappingKeys_notExact (X : DUEnv σ O D) (b : O) (h : ∀ src it, X.anyDict b ≠ some (src, true, it)) :
    mappingKeys X b = methodOutputAsList X b "keys".toList := by
  unfold mappingKeys
  rcases h0 : X.anyDict b with _ | ⟨src, ex, it⟩
  · rfl
  · cases ex
    · rfl
    · exact absurd h0 (h src it)

theorem dictUpdateExact_proven : @DictUpdateExact σ O D := by
  intro X d s
  refine ⟨fun arg src it h => ?_, fun arg hne => ⟨fun e s1 h1 => ?_, fun v s1 h1 => ?_⟩,
    fun b src ex h => ?_, fun b hne => ⟨fun e s1 h1 => ?_, fun ks s1 h1 => ?_⟩,
    fun src h => ?_, fun src h1 h2 => ?_, fun b src it h => ?_,
    fun b hne => ⟨fun e s1 h1 => ?_, fun f s1 h1 => ⟨fun e s2 h2 => ?_, fun out s2 h2 =>
      ⟨fun h3 => ?_, fun h3 => ⟨fun e s3 h4 => ?_, fun it s3 h4 => ⟨fun e s4 h5 => ?_, fun l s4 h5 => ?_⟩⟩⟩⟩⟩,
    fun b ks i => rfl, fun b ks n i h => ?_, fun b ks n i k h => ⟨fun e s1 h1 => ?_, fun v s1 h1 => ?_⟩,
    fun _ => rfl, fun _ => rfl, fun k v n h => ?_, fun k v h => ?_,
    fun seq2 => ⟨fun e s1 h1 => ?_, fun it s1 h1 => ?_⟩, fun it i => rfl,
    fun it n i => ⟨fun e s1 h1 => ?_, fun s1 h1 => ?_, fun item s1 h1 => ⟨fun e s2 h2 => ?_,
      fun k v s2 h2 => ?_, fun l s2 h2 h3 => ?_⟩⟩,
    fun item h => ?_, fun item l h1 h2 => ?_, fun item h1 h2 => ⟨fun e s1 h3 => ?_, fun it s1 h3 => ?_⟩, by decide⟩
  -- dict_update_arg
  · simp only [dictUpdate, h]
  · rw [dictUpdate_notExact X d arg hne, bind_apply]
    simp only [hasAttrE, h1]
    by_cases ha : excIs X.excParent e "AttributeError" = true
    · simp only [ha, ↓reduceIte, Bool.false_eq_true]
    · simp only [ha, Bool.false_eq_true, ↓reduceIte]
  · rw [dictUpdate_notExact X d arg hne, bind_apply]
    simp only [hasAttrE, h1, ↓reduceIte]
  -- dict_merge
  · simp only [dictMerge, h, modify_apply]
  · rw [dictMerge_generic X d b hne]
    simp only [dictMergeGeneric, bind_apply, h1]
  · rw [dictMerge_generic X d b hne]
    simp only [dictMergeGeneric, bind_apply, h1]
  -- ddmState
  · unfold ddmState
    rcases h with h | h
    · simp only [h, Bool.true_or, ↓reduceIte]
    · simp only [h, List.isEmpty_nil, Bool.or_true, ↓reduceIte]
  · unfold ddmState
    have he : (X.nsGet s src).isEmpty = false := by
      cases hq : X.nsGet s src with
      | nil => exact absurd hq h2
      | cons _ _ => rfl
    simp only [h1, he, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  -- PyMapping_Keys
  · simp only [mappingKeys, h]
  · rw [mappingKeys_notExact X b hne]
    simp only [methodOutputAsList, bind_apply, h1]
  · rw [mappingKeys_notExact X b hne]
    simp only [methodOutputAsList, bind_apply, h1, h2]
  · rw [mappingKeys_notExact X b hne]
    simp only [methodOutputAsList, bind_apply, h1, h2, h3, ↓reduceIte, pure_apply]
  · rw [mappingKeys_notExact X b hne]
    simp only [methodOutputAsList, bind_apply, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, getIterOr, h4]
    by_cases ht : excIs X.excParent e "TypeError" = true
    · simp only [ht, ↓reduceIte]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
  · rw [mappingKeys_notExact X b hne]
    simp only [methodOutputAsList, bind_apply, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, getIterOr, h4, h5]
  · rw [mappingKeys_notExact X b hne]
    simp only [methodOutputAsList, bind_apply, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, getIterOr, h4, h5, pure_apply]
  -- the generic loop
  · simp only [mergeKeysLoop, h]
  · simp only [mergeKeysLoop, h, bind_apply, h1]
  · simp only [mergeKeysLoop, h, bind_apply, h1, andThen]
  -- setItem
  · simp only [setItem, h, modify_apply]
  · simp only [setItem, h]
  -- dict_merge_from_seq2
  · simp only [mergeSeq2, bind_apply, h1]
  · simp only [mergeSeq2, bind_apply, h1]
  · simp only [seq2Loop, bind_apply, h1]
  · simp only [seq2Loop, bind_apply, h1, pure_apply]
  · simp only [seq2Loop, bind_apply, h1, h2]
  · simp only [seq2Loop, bind_apply, h1, h2, andThen]
  · simp only [seq2Loop, bind_apply, h1, h2]
    match l, h3 with
    | [], _ => rfl
    | [_], _ => rfl
    | [_, _], h => exact absurd rfl h
    | _ :: _ :: _ :: _, _ => rfl
  -- PySequence_Fast
  · simp only [seqFast, h, ↓reduceIte]
  · simp only [seqFast, h1, Bool.false_eq_true, ↓reduceIte, h2]
  · simp only [seqFast, h1, Bool.false_eq_true, ↓reduceIte, h2, bind_apply, getIterOr, h3]
    by_cases ht : excIs X.excParent e "TypeError" = true
    · simp only [ht, ↓reduceIte]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
  · simp only [seqFast, h1, Bool.false_eq_true, ↓reduceIte, h2, bind_apply, getIterOr, h3]

def DictUpdateExactAll : Prop := ∀ (σ O D : Type), @DictUpdateExact σ O D
theorem dictUpdateExactAll_proven : DictUpdateExactAll := fun σ O D => @dictUpdateExact_proven σ O D

end PyLean.CoreLibs.EnumDC
