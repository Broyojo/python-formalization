import PyLean.DictSet.Props2
import PyLean.DictSet.DictProps2

/-!
The entry points that take the hash from the caller (CPython 3.15.2, `Objects/dictobject.c`):
`_PyDict_GetItem_KnownHash` (:2489-2509), behind `collections._count_elements` and
`_testinternalcapi.dict_getitem_knownhash`, and `_PyDict_SetItem_KnownHash` (:2839-2862) with
`_PyDict_SetItem_KnownHash_LockHeld` (:2828-2837), behind `OrderedDict.__setitem__`,
`_count_elements` and `functools.lru_cache`. Neither calls `__hash__`: the hash is whatever the
caller passes.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `_PyDict_SetItem_KnownHash` (:2839-2862): `PyDict_Check` (:2846-2855), a frozendict being refused
with "does not support item assignment" and anything else with `PyErr_BadInternalCall`, then
`_PyDict_SetItem_KnownHash_LockHeld` (:2828-2837) in the critical section. -/
def dictSetItemKnownHashChecked (isAny : Bool) (key : K) (value : V) (hash : Int) :
    DM K V Unit := fun mp =>
  if !isAny then (.error badInternalCall, mp)
  else if mp.frozen then (.error (frozendictNoSupport "assignment"), mp)
  else dictSetItemKnownHash P key value hash mp

end

/-- The known-hash entry points branch by branch, for every key protocol (an `__eq__` that raises or
changes the dict included) and every hash the caller passes, whether or not it is the key's.
`_PyDict_GetItem_KnownHash` refuses what is neither a dict nor a frozendict with `SystemError`, the
receiver untouched; otherwise it never calls `__hash__`: a failing lookup is the result in the state
it left, and otherwise the answer is the value the lookup found (NULL for none, no `KeyError`), in
that state. `_PyDict_SetItem_KnownHash` refuses a non-dict with `SystemError` and a frozendict with
`TypeError`; otherwise, without calling `__hash__`, it stores by `insert_to_emptydict` on the empty
keys and by `insertdict` otherwise, under the hash given. -/
def KnownHashBody : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (key : K) (value : V) (hash : Int)
    (d : PyDict K V),
    dictGetItemKnownHash P false key hash d = (.error badInternalCall, d) ∧
    (∀ e s, dictLookup P key hash d = (.error e, s) →
      dictGetItemKnownHash P true key hash d = (.error e, s)) ∧
    (∀ ix v s, dictLookup P key hash d = (.ok (ix, v), s) →
      dictGetItemKnownHash P true key hash d = (.ok v, s)) ∧
    dictSetItemKnownHashChecked P false key value hash d = (.error badInternalCall, d) ∧
    (d.frozen = true → dictSetItemKnownHashChecked P true key value hash d =
      (.error (frozendictNoSupport "assignment"), d)) ∧
    (d.frozen = false → d.body.isEmptyKeys = true →
      dictSetItemKnownHashChecked P true key value hash d = insertToEmptyDict P key hash value d) ∧
    (d.frozen = false → d.body.isEmptyKeys = false →
      dictSetItemKnownHashChecked P true key value hash d = insertDict P key hash value d)

theorem knownHashBody_proven : KnownHashBody := by
  intro K V _ P key value hash d
  refine ⟨rfl, fun e s hl => ?_, fun ix v s hl => ?_, rfl, fun hfz => ?_, fun hfz hE => ?_,
    fun hfz hE => ?_⟩
  · simp only [dictGetItemKnownHash, Bool.not_true, Bool.false_eq_true, if_false]
    show (pure PUnit.unit >>= fun _ => dictLookup P key hash >>= fun r => pure r.2) d = _
    simp only [M.bind_run, M.pure_run, hl]
  · simp only [dictGetItemKnownHash, Bool.not_true, Bool.false_eq_true, if_false]
    show (pure PUnit.unit >>= fun _ => dictLookup P key hash >>= fun r => pure r.2) d = _
    simp only [M.bind_run, M.pure_run, hl]
  · simp [dictSetItemKnownHashChecked, hfz]
  · simp [dictSetItemKnownHashChecked, dictSetItemKnownHash, hfz, hE, M.bind_run]
  · simp [dictSetItemKnownHashChecked, dictSetItemKnownHash, hfz, hE, M.bind_run]

/-- For an honest key protocol and a well-formed dict, with the key's own hash: the known-hash
entry points are `d.get(key)` (the value held for the key, or NULL, the dict unchanged) and
`d[key] = value` (the pair stored as the list's `assocSet`, or `MemoryError` when the table is too
big to grow), so `OrderedDict.__setitem__` and `collections.Counter` store as `dict` does. Checked
on 3.15.2: `_testinternalcapi.dict_getitem_knownhash({1: 2, 'a': 3}, 'a', hash('a'))` is 3, and
with the hash 5 for the key 1 the helper raises `KeyError(1)` (the lookup misses); a frozendict
answers, a list raises `SystemError`. -/
def KnownHashRefines : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool),
    Honest P hf eqv → ∀ (d : PyDict K V), DictInv hf eqv P.isStr d → ∀ (key : K) (value : V),
      dictGetItemKnownHash P true key (hf key) d = (.ok (assocGet eqv (dictAssoc d) key), d) ∧
      (d.frozen = false →
        (TooBig d.used ∧
          dictSetItemKnownHashChecked P true key value (hf key) d = (.error memoryError, d)) ∨
        ∃ d', dictSetItemKnownHashChecked P true key value (hf key) d = (.ok (), d') ∧
          DictInv hf eqv P.isStr d' ∧ dictAssoc d' = assocSet eqv (dictAssoc d) key value)

theorem knownHashRefines_proven : KnownHashRefines := by
  intro K V _ P hf eqv H d hd key value
  refine ⟨(read_family H d hd key).2.1, fun hfz => ?_⟩
  have hs : dictSetItemKnownHashChecked P true key value (hf key) d = dictSetItem P key value d := by
    simp only [dictSetItemKnownHashChecked, dictSetItemKnownHash, dictSetItem, H.hash_ok,
      H.hash_quiet, hfz, Bool.not_true, Bool.false_eq_true, if_false, M.bind_run, M.get_run]
    split <;> rfl
  rw [hs]
  exact dictSetItem_spec H d hd key value

end PyLean.DictSet
