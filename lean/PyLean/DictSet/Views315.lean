import PyLean.DictSet.Ctor315

/-!
`(key, value) in d.items()` (CPython 3.15.2, `dictitems_contains`, `Objects/dictobject.c:7038-7056`):
`PyDict_GetItemRef` on the key, whose `__hash__` and `__eq__` are Python code, then
`found == value`, which is Python code too and may raise or change the dict.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- The object tested by `dictitems_contains`: a tuple of exactly two items, or anything else
(`!PyTuple_Check(obj) || PyTuple_GET_SIZE(obj) != 2`, :7046). -/
inductive ItemsProbe (K V : Type) where
  | pair (key : K) (value : V)
  | other

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `dictitems_contains` (:7038-7056). The `dv_dict == NULL` test at :7044 cannot be reached from
Python: a view always holds its dict. `PyDict_GetItemRef` on the view's dict, which is a dict or a
frozendict, so its type test passes; its failure (`-1`, the hash or a comparison raising) is the
result; a miss is `False`; a hit runs `PyObject_RichCompareBool(found, value, Py_EQ)` (`veq`), whose
answer or exception is the result, in the state it leaves. -/
def dictitemsContains315 (veq : V → V → DM K V Bool) (obj : ItemsProbe K V) : DM K V Bool :=
  match obj with
  | .other => pure false
  | .pair key value => fun d =>
    match pyDictGetItemRef P true key d with
    | (.error e, s) => (.error e, s)
    | (.ok none, s) => (.ok false, s)
    | (.ok (some found), s) => veq found value s

end

/-- `dictitems_contains`, for every key protocol and every value comparison, which may raise and may
change the dict: an object that is not a 2-tuple is not there, with nothing run; otherwise a failed
`PyDict_GetItemRef` is the result in the state it left, a missing key is `False`, and a present one
answers `found == value` in the state the lookup left. -/
def ItemsContainsBody : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (veq : V → V → DM K V Bool) (d : PyDict K V),
    dictitemsContains315 P veq .other d = (.ok false, d) ∧
    ∀ key value,
      (∀ e s, pyDictGetItemRef P true key d = (.error e, s) →
        dictitemsContains315 P veq (.pair key value) d = (.error e, s)) ∧
      (∀ s, pyDictGetItemRef P true key d = (.ok none, s) →
        dictitemsContains315 P veq (.pair key value) d = (.ok false, s)) ∧
      (∀ found s, pyDictGetItemRef P true key d = (.ok (some found), s) →
        dictitemsContains315 P veq (.pair key value) d = veq found value s)

theorem itemsContainsBody_proven : ItemsContainsBody := by
  intro K V _ P veq d
  refine ⟨rfl, fun key value => ⟨fun e s h => ?_, fun s h => ?_, fun found s h => ?_⟩⟩ <;>
    simp [dictitemsContains315, h]

/-- `(key, value) in d.items()` is "`key` is in `d` and `d[key] == value`": for an honest key protocol
and a well-formed dict, with any value comparison (which may raise or change the dict), a key the
dict does not hold gives `False` with nothing changed, and one it holds with value `w` gives what
`w == value` gives, run on the dict as it was. The value comparison has `found` on the left. -/
def ItemsContainsRefines : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool),
    Honest P hf eqv → ∀ (veq : V → V → DM K V Bool) (d : PyDict K V), DictInv hf eqv P.isStr d →
    ∀ key value,
      dictitemsContains315 P veq (.pair key value) d =
        match assocGet eqv (dictAssoc d) key with
        | none => (.ok false, d)
        | some w => veq w value d

theorem itemsContainsRefines_proven : ItemsContainsRefines := by
  intro K V _ P hf eqv H veq d hd key value
  obtain ⟨ix, hl, _, _⟩ := lookup_assoc H d hd key
  have hg : pyDictGetItemRef P true key d = (.ok (assocGet eqv (dictAssoc d) key), d) := by
    have hh : hashKey P key d = (.ok (hf key), d) := by
      simp [hashKey, H.hash_ok, H.hash_quiet]
    simp only [pyDictGetItemRef, dictGetItemRefKnownHash, Bool.not_true]
    show (hashKey P key >>= fun hash => (do
      let r ← dictLookup P key hash
      match r.snd with
        | none => pure none
        | some v => pure (some v) : DM K V (Option V))) d = _
    rw [M.bind_ok hh, M.bind_ok hl]
    cases assocGet eqv (dictAssoc d) key <;> rfl
  simp only [dictitemsContains315, hg]
  cases assocGet eqv (dictAssoc d) key <;> rfl

end PyLean.DictSet
