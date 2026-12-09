import PyLean.DictSet.Props2
import PyLean.DictSet.DictProps2
import PyLean.DictSet.Body

/-!
The C-string entry points `PyDict_GetItemStringRef`, `PyDict_SetItemString`, `PyDict_DelItemString`
and `PyDict_ContainsString` (CPython 3.15.2, `Objects/dictobject.c`): decode the key with
`PyUnicode_FromString`, then the object API. `mk` is the outcome of that decoding: the new `str`, or
`UnicodeDecodeError` (a key that is not UTF-8) or `MemoryError`.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `PyDict_GetItemStringRef` (:5523-5534): a failed decoding sets `*result = NULL` and is the
result (:5526-5530), before `v` is looked at; otherwise `PyDict_GetItemRef` on the new key (:5531).
`some x` is return value 1 with `*result = x`, `none` is 0. -/
def pyDictGetItemStringRef (isAny : Bool) (mk : Py K) : DM K V (Option V) := fun mp =>
  match mk with
  | .error e => (.error e, mp)
  | .ok kv => pyDictGetItemRef P isAny kv mp

/-- `PyDict_SetItemString` (:5536-5549): a failed decoding is the result (:5541-5543); otherwise the
key is interned (`_PyUnicode_InternImmortal`, :5544-5545: `intern` gives the interned `str` equal to
it, an object already interned if there is one) and `PyDict_SetItem` stores under it (:5546). -/
def pyDictSetItemString (isAny : Bool) (mk : Py K) (intern : K → K) (value : V) : DM K V Unit :=
  fun mp =>
    match mk with
    | .error e => (.error e, mp)
    | .ok kv => dictSetItemChecked P isAny (intern kv) value mp

/-- `PyDict_DelItemString` (:5551-5562): a failed decoding is the result (:5556-5558); otherwise
`PyDict_DelItem` on the new key (:5559). -/
def pyDictDelItemString (isAny : Bool) (mk : Py K) : DM K V Unit := fun mp =>
  match mk with
  | .error e => (.error e, mp)
  | .ok kv => dictDelItemChecked P isAny kv mp

/-- `PyDict_ContainsString` (:5258-5268): a failed decoding is the result (:5261-5264); otherwise
`PyDict_Contains` on the new key (:5265). -/
def pyDictContainsString (isAny : Bool) (mk : Py K) : DM K V Bool := fun mp =>
  match mk with
  | .error e => (.error e, mp)
  | .ok kv => pyDictContainsChecked P isAny kv mp

end

/-- The four C-string entry points, for every key protocol, receiver, value and outcome of the
decoding. A failed decoding is the result with the receiver untouched, whatever it is (a list
included): the decoding comes first. A decoded key goes to the object API: `PyDict_GetItemRef`,
`PyDict_SetItem` on the interned key, `PyDict_DelItem`, `PyDict_Contains`, which refuse what is not
a dict (frozendicts pass the readers and are refused by the writers). For an honest protocol and a
well-formed dict that is not frozen: `GetItemStringRef` answers the value the dict holds for the key
(0 for none), `ContainsString` whether it holds the key, both leaving it as it was;
`SetItemString` stores the value under the interned key as `d[key] = value` would, or raises
`MemoryError` when the table is too big to grow; `DelItemString` deletes the key as `del d[key]`
would, or raises `KeyError(key)` when it is absent, changing nothing. Source: `Doc/c-api/dict.rst`
(each "is the same as" its object-API function "but key is specified as a const char* UTF-8 encoded
bytes string"); checked on 3.15.2 through `_testlimitedcapi.dict_setitemstring`/`dict_delitemstring`
and `_testcapi.dict_getitemstringref`/`dict_containsstring`: `b'\xff'` raises `UnicodeDecodeError`
for a dict and for a list alike; `([], b'a')` raises `SystemError`; a frozendict refuses assignment
and deletion but answers the readers; the key stored for `b's6'` is the interned `'s6'`, while an
equal key already present stays; deleting a missing key raises `KeyError('s6')`. -/
def StringApiSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (isAny : Bool) (intern : K → K)
    (value : V) (d : PyDict K V),
    (∀ e, pyDictGetItemStringRef P isAny (.error e) d = (.error e, d) ∧
      pyDictSetItemString P isAny (.error e) intern value d = (.error e, d) ∧
      pyDictDelItemString P isAny (.error e) d = (.error e, d) ∧
      pyDictContainsString P isAny (.error e) d = (.error e, d)) ∧
    (∀ kv, pyDictGetItemStringRef P isAny (.ok kv) d = pyDictGetItemRef P isAny kv d ∧
      pyDictSetItemString P isAny (.ok kv) intern value d =
        dictSetItemChecked P isAny (intern kv) value d ∧
      pyDictDelItemString P isAny (.ok kv) d = dictDelItemChecked P isAny kv d ∧
      pyDictContainsString P isAny (.ok kv) d = pyDictContainsChecked P isAny kv d) ∧
    (∀ kv, pyDictGetItemStringRef P false (.ok kv) d = (.error badInternalCall, d) ∧
      pyDictContainsString P false (.ok kv) d = (.error badInternalCall, d)) ∧
    (∀ hf eqv, Honest P hf eqv → DictInv hf eqv P.isStr d → d.frozen = false → ∀ kv,
      pyDictGetItemStringRef P true (.ok kv) d = (.ok (assocGet eqv (dictAssoc d) kv), d) ∧
      pyDictContainsString P true (.ok kv) d = (.ok (assocGet eqv (dictAssoc d) kv).isSome, d) ∧
      ((TooBig d.used ∧ pyDictSetItemString P true (.ok kv) intern value d = (.error memoryError, d)) ∨
        ∃ d', pyDictSetItemString P true (.ok kv) intern value d = (.ok (), d') ∧
          DictInv hf eqv P.isStr d' ∧ dictAssoc d' = assocSet eqv (dictAssoc d) (intern kv) value) ∧
      (((dictAssoc d).any (fun p => eqv p.1 kv) = false ∧
          pyDictDelItemString P true (.ok kv) d = (.error (keyErr P kv), d)) ∨
        ((dictAssoc d).any (fun p => eqv p.1 kv) = true ∧
          ∃ d', pyDictDelItemString P true (.ok kv) d = (.ok (), d') ∧ DictInv hf eqv P.isStr d' ∧
            dictAssoc d' = assocDel eqv (dictAssoc d) kv)))

theorem stringApiSpec_proven : StringApiSpec := by
  intro K V _ P isAny intern value d
  refine ⟨fun e => ⟨rfl, rfl, rfl, rfl⟩, fun kv => ⟨rfl, rfl, rfl, rfl⟩, fun kv => ⟨?_, ?_⟩,
    fun hf eqv H hd hfz kv => ⟨?_, ?_, ?_, ?_⟩⟩
  · simp [pyDictGetItemStringRef, pyDictGetItemRef, M.bind_run, M.throw]
  · simp [pyDictContainsString, pyDictContainsChecked, M.throw]
  · exact (read_family H d hd kv).2.2.2.1
  · show pyDictContainsChecked P true kv d = _
    simp only [pyDictContainsChecked, if_true]
    exact (contains_spec H d hd kv).1
  · have hs : pyDictSetItemString P true (.ok kv) intern value d =
        dictSetItem P (intern kv) value d := by
      simp [pyDictSetItemString, dictSetItemChecked, hfz]
    rw [hs]
    exact dictSetItem_spec H d hd (intern kv) value
  · have hs : pyDictDelItemString P true (.ok kv) d = dictDelItem P kv d := by
      simp [pyDictDelItemString, dictDelItemChecked, dictDelItem, dictDelItemKnownHashChecked,
        H.hash_ok, H.hash_quiet, hfz]
    rw [hs]
    exact dictDelItem_spec H d hd kv

end PyLean.DictSet
