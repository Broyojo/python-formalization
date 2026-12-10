import PyLean.DictSet.LookupIndex315
import PyLean.DictSet.GetItemString315
import PyLean.DictSet.DelItemIf315

/-!
More of the C API of `Objects/dictobject.c` (CPython 3.15.2): `PyDict_GetItem` (:2434-2440) with
its unraisable message, `PyDict_Size` (:4608-4615), `_PyDict_GetItemWithError` (:2644-2652),
`_PyDict_GetItemStringWithError` (:2655-2665), the critical-section wrappers
`_PyDict_SetItem_Take2` (:2763-2770), `_PyDict_SetItem_Take2_KnownHash` (:2773-2780) and
`_PyDict_DelItem_KnownHash` (:2972-2979), `_PyAnyDict_SetItem` (:2809-2816), which stores into a
frozendict while it is being built, and `_PyDict_ReplaceItemIf` (:3037-3061), which the lazy-import
machinery (`Objects/lazyimportobject.c:660`, `:682`) uses to swap a placeholder for the module.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- The `warnmsg` `PyDict_GetItem` gives `dict_getitem` (:2437-2438). -/
def getItemWarn : String :=
  "Exception ignored in PyDict_GetItem(); consider using PyDict_GetItemRef() or PyDict_GetItemWithError()"

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `PyDict_GetItem` (:2434-2440): `dict_getitem(op, key, warnmsg)`. The report is what
`PyErr_FormatUnraisable(warnmsg)` hands `sys.unraisablehook`: the message and the exception. -/
def pyDictGetItem (isKeyError : PyExc → Bool) (isAny : Bool) (key : K) :
    DM K V (Option V × Option (String × PyExc)) := fun mp =>
  match dictGetitemFull P isKeyError isAny key mp with
  | (.ok (v, r), s) => (.ok (v, r.map fun e => (getItemWarn, e)), s)
  | (.error e, s) => (.error e, s)

/-- `PyDict_Size` (:4608-4615): NULL or neither a dict nor a frozendict is `PyErr_BadInternalCall`
and -1; otherwise `GET_USED(mp)`. -/
def pyDictSize (isAny : Bool) (d : PyDict K V) : Py Nat :=
  if !isAny then .error badInternalCall else .ok d.used

/-- `_PyDict_GetItemWithError` (:2644-2652): `Py_TYPE(kv)->tp_hash(kv)` on the (asserted exact
`str`) key, its failure returned as it is (no `dict_unhashable_type`), then
`_PyDict_GetItem_KnownHash(dp, kv, hash)`, which makes the type test on `dp` (:2493-2496), so after
the hash. -/
def dictGetItemWithErrorInternal (isAny : Bool) (key : K) : DM K V (Option V) := fun mp0 =>
  let mp := P.hashEff key mp0
  match P.hash key with
  | .error e => (.error e, mp)
  | .ok hash => dictGetItemKnownHash P isAny key hash mp

/-- `_PyDict_GetItemStringWithError` (:2655-2665): `PyUnicode_FromString(key)` (`mk`, which fails
on bytes that are not UTF-8), its failure the result, then `PyDict_GetItemWithError(v, kv)`. -/
def dictGetItemStringWithError (isAny : Bool) (mk : Py K) : DM K V (Option V) := fun mp =>
  match mk with
  | .error e => (.error e, mp)
  | .ok kv => pyDictGetItemWithError P isAny kv mp

/-- `_PyDict_SetItem_Take2` (:2763-2770): `setitem_take2_lock_held` in the critical section, which
the GIL build does not have. -/
def dictSetItemTake2 (key : K) (value : V) : DM K V Unit := fun mp => dictSetItem P key value mp

/-- `_PyDict_SetItem_Take2_KnownHash` (:2773-2780): `setitem_take2_lock_held_known_hash`
(:2734-2745), `insert_to_emptydict` on `Py_EMPTY_KEYS` and `insertdict` otherwise, under the hash
the caller gives (`_STORE_SUBSCR_DICT_KNOWN_HASH`, `Python/bytecodes.c:1473-1480`), in the critical
section. No type test: the caller has one. -/
def dictSetItemTake2KnownHash (key : K) (value : V) (hash : Int) : DM K V Unit := fun mp =>
  if mp.body.isEmptyKeys then insertToEmptyDict P key hash value mp
  else insertDict P key hash value mp

/-- `_PyDict_DelItem_KnownHash` (:2972-2979): `_PyDict_DelItem_KnownHash_LockHeld` in the critical
section. -/
def dictDelItemKnownHashApi (isAny : Bool) (key : K) (hash : Int) : DM K V Unit := fun mp =>
  dictDelItemKnownHashChecked P isAny key hash mp

/-- `_PyAnyDict_SetItem` (:2809-2816): `_PyDict_SetItem_Take2` on a dict or a frozendict, with no
type test, so a frozendict under construction takes the item (`frozendict_vectorcall`,
:5427). -/
def anyDictSetItem (key : K) (value : V) : DM K V Unit := fun mp => dictSetItemTake2 P key value mp

/-- `_PyDict_GetItemRef_KnownHash_LockHeld` (:2515-2531), behind the bounded `functools.lru_cache`
(`Modules/_functoolsmodule.c:1422`, `:1455`): `_Py_dict_lookup` under the hash given, no
`__hash__`; `DKIX_ERROR` is -1, no value 0 (missing), a value 1. `some v` is 1, `none` 0. -/
def dictGetItemRefKnownHashLockHeld (key : K) (hash : Int) : DM K V (Option V) := fun mp =>
  match dictLookup P key hash mp with
  | (.error e, s) => (.error e, s)
  | (.ok (_, value), s) =>
    match value with
    | none => (.ok none, s)
    | some v => (.ok (some v), s)

/-- `_PyDict_GetItemRef_Unicode_LockHeld` (:2584-2609), behind `type.__setattr__`
(`Objects/typeobject.c:6752`) and lazy imports (`Python/import.c:4208`): `_PyObject_HashFast` of
the (asserted exact `str`) key, `dict_unhashable_type` on failure (:2590-2594), then the lookup as
above (:2597-2607). -/
def dictGetItemRefUnicodeLockHeld (key : K) : DM K V (Option V) := fun mp0 =>
  let mp := P.hashEff key mp0
  match P.hash key with
  | .error e => (.error (dictUnhashableType P mp.frozen key e), mp)
  | .ok hash => dictGetItemRefKnownHashLockHeld P key hash mp

/-- `replace_value` (:1967-1992) on a slot whose value is `old`: when `value` is not the same object
(`old_value != value`, a pointer comparison), store it at `ix`, in a split table's values or the
combined entry. `Py_DECREF(old_value)` may run a finalizer, which this model does not have. -/
def replaceValue (same : V → V → Bool) (ix : Nat) (old value : V) : DM K V Unit := fun mp =>
  if same old value then (.ok (), mp) else storeValue value ix mp

/-- `_PyDict_ReplaceItemIf` (:3037-3061): `PyObject_Hash(key)`, its failure returned as it is
(:3044-3047); then `_Py_dict_lookup` (:3051), its failure the result (`result = -1`, :3052-3053);
then, when the value found is the very object `expected` (`current == expected`, :3055; NULL never
is), `replace_value` at the index found, without a second lookup (:3056-3057), answering 1;
otherwise 0. `true` is 1, `false` 0, an exception -1. -/
def dictReplaceItemIf (same : V → V → Bool) (key : K) (expected repl : V) : DM K V Bool :=
  fun mp0 =>
  let mp := P.hashEff key mp0
  match P.hash key with
  | .error e => (.error e, mp)
  | .ok hash =>
    match dictLookup P key hash mp with
    | (.error e, s) => (.error e, s)
    | (.ok (ix, cur), s) =>
      match cur with
      | some c =>
        if same c expected then
          match replaceValue same ix.toNat c repl s with
          | (.ok _, s2) => (.ok true, s2)
          | (.error e, s2) => (.error e, s2)
        else (.ok false, s)
      | none => (.ok false, s)

end

/-! ## `PyDict_GetItem` and `PyDict_Size` -/

/-- `PyDict_GetItem`, for every key protocol: not a dict or frozendict is NULL with nothing reported;
a failing `__hash__` is NULL with its exception reported under `PyDict_GetItem`'s own message, in the
state the hash left; a failing lookup is NULL, reported under that message unless the exception
matches `KeyError`; a lookup that succeeds gives the value it found (NULL for none), nothing reported.
For an honest protocol and a well-formed dict, combined or split, the answer is the value the dict
holds for the key, the dict unchanged. Source: `Doc/c-api/dict.rst` `PyDict_GetItem` (errors are
ignored and reported through `sys.unraisablehook`); checked on 3.15.2 through
`_testlimitedcapi.dict_getitem`: `({}, [])` gives NULL and the hook gets `TypeError("unhashable
type: 'list'")`, not reworded by `dict_unhashable_type`, with `err_msg` "Exception ignored in
PyDict_GetItem(); consider using PyDict_GetItemRef() or PyDict_GetItemWithError()". -/
def PyDictGetItemSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (isKeyError : PyExc → Bool)
    (key : K) (d : PyDict K V),
    pyDictGetItem P isKeyError false key d = (.ok (none, none), d) ∧
    (∀ e, P.hash key = .error e →
      pyDictGetItem P isKeyError true key d = (.ok (none, some (getItemWarn, e)), P.hashEff key d)) ∧
    (∀ h, P.hash key = .ok h →
      (∀ r s, dictLookup P key h (P.hashEff key d) = (.ok r, s) →
        pyDictGetItem P isKeyError true key d = (.ok (r.2, none), s)) ∧
      (∀ e s, dictLookup P key h (P.hashEff key d) = (.error e, s) →
        pyDictGetItem P isKeyError true key d =
          (.ok (none, if isKeyError e then none else some (getItemWarn, e)), s))) ∧
    (∀ hf eqv, Honest P hf eqv → (DictInv hf eqv P.isStr d ∨ SplitInv hf eqv P.isStr d) →
      pyDictGetItem P isKeyError true key d = (.ok (assocGet eqv (dictAssoc d) key, none), d))

theorem pyDictGetItemSpec_proven : PyDictGetItemSpec := by
  intro K V _ P isKeyError key d
  have hb := dictGetitemBody_proven K V P isKeyError
  refine ⟨rfl, fun e hh => ?_, fun h hh => ⟨fun r s hl => ?_, fun e s hl => ?_⟩, fun hf eqv H hd => ?_⟩
  · simp [pyDictGetItem, (hb key d d e 0 (0, none)).2.1 hh]
  · simp [pyDictGetItem, ((hb key d s .modelFuel h r).2.2 hh).1 hl]
  · cases hk : isKeyError e
    · simp [pyDictGetItem, ((hb key d s e h (0, none)).2.2 hh).2.2 hk hl]
    · simp [pyDictGetItem, ((hb key d s e h (0, none)).2.2 hh).2.1 hk hl]
  · obtain ⟨ix, hl, _⟩ := lookup_any H d hd key
    have hq : P.hashEff key d = d := H.hash_quiet key d
    have := ((hb key d d .modelFuel (hf key) (ix, assocGet eqv (dictAssoc d) key)).2.2
      (H.hash_ok key)).1 (by rw [hq]; exact hl)
    simp [pyDictGetItem, this]

/-- `len()` through the C API: `PyDict_Size` of something that is neither a dict nor a frozendict
(or NULL) is `SystemError` (bad internal call) and -1; of a well-formed dict or frozendict, combined
or split, it is the number of items the dict holds. Source: `Doc/c-api/dict.rst` `PyDict_Size`
("Return the number of items in the dictionary. This is equivalent to len(p) on a dictionary.");
checked on 3.15.2 through `_testlimitedcapi.dict_size`: `{1: 2, 3: 4}` gives 2, a frozendict its
length, a list raises `SystemError`. -/
def PyDictSizeSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (d : PyDict K V),
    pyDictSize false d = .error badInternalCall ∧
    (∀ (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool),
      (DictInv hf eqv isStr d ∨ SplitInv hf eqv isStr d) → pyDictSize true d = .ok (dictAssoc d).length)

theorem pyDictSizeSpec_proven : PyDictSizeSpec := by
  intro K V _ d
  refine ⟨rfl, fun hf eqv isStr hd => ?_⟩
  simp only [pyDictSize, Bool.not_true, Bool.false_eq_true, ite_false]
  congr 1
  rcases hd with hd | ⟨k, v, hb, w⟩
  · exact len_spec d hf eqv isStr hd
  · rw [dictAssoc_split d k v hb w, List.length_map]
    exact (live_length w).symm

/-! ## `_PyDict_GetItemWithError` and `_PyDict_GetItemStringWithError` -/

/-- `_PyDict_GetItemWithError` and `_PyDict_GetItemStringWithError`, for every key protocol and
receiver. `_PyDict_GetItemWithError` hashes first: a failing hash is the result as raised (not
reworded by `dict_unhashable_type`, unlike `PyDict_GetItemWithError`), even when the receiver is not
a dict; then a receiver that is neither a dict nor a frozendict is `SystemError`; then the lookup's
failure is the result, or its value (NULL for none), in the state it left. For an honest protocol
and a well-formed dict, combined or split, it is the value the dict holds, the dict unchanged.
`_PyDict_GetItemStringWithError` fails with the decoding's exception before it looks at the receiver,
and otherwise is `PyDict_GetItemWithError` on the new str, for every key protocol: `SystemError` for a
non-dict; a failing hash reworded by `dict_unhashable_type` in the state the hash left; a failing
lookup (a stored key with the str's hash whose `__eq__` raises) is that exception, in the state the
lookup left, never NULL without an exception; otherwise the value found (NULL for none) in that
state. For an honest protocol on a well-formed dict the value held, NULL for none, the dict unchanged. Checked on
3.15.2 through `ctypes.pythonapi._PyDict_GetItemStringWithError`: `({'a': 1}, b'a')` gives 1,
`b'b'` NULL without an exception, `b'\xff'` raises `UnicodeDecodeError`, also on a list, and
`([], b'a')` raises `SystemError`. -/
def GetItemWithErrorInternalSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (isAny : Bool) (d : PyDict K V),
    (∀ key e, P.hash key = .error e →
      dictGetItemWithErrorInternal P isAny key d = (.error e, P.hashEff key d)) ∧
    (∀ key h, P.hash key = .ok h →
      dictGetItemWithErrorInternal P false key d = (.error badInternalCall, P.hashEff key d) ∧
      (∀ e s, dictLookup P key h (P.hashEff key d) = (.error e, s) →
        dictGetItemWithErrorInternal P true key d = (.error e, s)) ∧
      (∀ r s, dictLookup P key h (P.hashEff key d) = (.ok r, s) →
        dictGetItemWithErrorInternal P true key d = (.ok r.2, s))) ∧
    (∀ e, dictGetItemStringWithError P isAny (.error e) d = (.error e, d)) ∧
    (∀ kv, dictGetItemStringWithError P false (.ok kv) d = (.error badInternalCall, d)) ∧
    (∀ kv,
      (∀ e, P.hash kv = .error e →
        dictGetItemStringWithError P true (.ok kv) d =
          (.error (dictUnhashableType P (P.hashEff kv d).frozen kv e), P.hashEff kv d)) ∧
      (∀ h, P.hash kv = .ok h →
        (∀ e s, dictLookup P kv h (P.hashEff kv d) = (.error e, s) →
          dictGetItemStringWithError P true (.ok kv) d = (.error e, s)) ∧
        (∀ r s, dictLookup P kv h (P.hashEff kv d) = (.ok r, s) →
          dictGetItemStringWithError P true (.ok kv) d = (.ok r.2, s)))) ∧
    (∀ hf eqv, Honest P hf eqv → (DictInv hf eqv P.isStr d ∨ SplitInv hf eqv P.isStr d) → ∀ key,
      dictGetItemWithErrorInternal P true key d = (.ok (assocGet eqv (dictAssoc d) key), d) ∧
      dictGetItemStringWithError P true (.ok key) d = (.ok (assocGet eqv (dictAssoc d) key), d))

theorem getItemWithErrorInternalSpec_proven : GetItemWithErrorInternalSpec := by
  intro K V _ P isAny d
  refine ⟨fun key e he => ?_, fun key h hh => ⟨?_, fun e s hl => ?_, fun r s hl => ?_⟩,
    fun e => rfl, fun kv => ?_, fun kv => ⟨fun e he => ?_, fun h hh => ⟨fun e s hl => ?_,
      fun r s hl => ?_⟩⟩, fun hf eqv H hd key => ?_⟩
  · simp [dictGetItemWithErrorInternal, he]
  · simp only [dictGetItemWithErrorInternal, hh, dictGetItemKnownHash, Bool.not_false, ite_true]
    rfl
  · simp only [dictGetItemWithErrorInternal, hh, dictGetItemKnownHash, Bool.not_true,
      Bool.false_eq_true, ite_false]
    show (pure PUnit.unit >>= fun _ => dictLookup P key h >>= fun r => pure r.2) _ = _
    simp only [M.bind_run, M.pure_run, hl]
  · simp only [dictGetItemWithErrorInternal, hh, dictGetItemKnownHash, Bool.not_true,
      Bool.false_eq_true, ite_false]
    show (pure PUnit.unit >>= fun _ => dictLookup P key h >>= fun r => pure r.2) _ = _
    simp only [M.bind_run, M.pure_run, hl]
  · simp only [dictGetItemStringWithError, pyDictGetItemWithError, Bool.not_false, ite_true]
    rfl
  · simp only [dictGetItemStringWithError, pyDictGetItemWithError, Bool.not_true,
      Bool.false_eq_true, ite_false]
    show (pure PUnit.unit >>= fun _ => hashKey P kv >>= fun hash =>
      dictLookup P kv hash >>= fun r => pure r.2) _ = _
    simp only [M.bind_run, M.pure_run, hashKey, he]
  · simp only [dictGetItemStringWithError, pyDictGetItemWithError, Bool.not_true,
      Bool.false_eq_true, ite_false]
    show (pure PUnit.unit >>= fun _ => hashKey P kv >>= fun hash =>
      dictLookup P kv hash >>= fun r => pure r.2) _ = _
    simp only [M.bind_run, M.pure_run, hashKey, hh, hl]
  · simp only [dictGetItemStringWithError, pyDictGetItemWithError, Bool.not_true,
      Bool.false_eq_true, ite_false]
    show (pure PUnit.unit >>= fun _ => hashKey P kv >>= fun hash =>
      dictLookup P kv hash >>= fun r => pure r.2) _ = _
    simp only [M.bind_run, M.pure_run, hashKey, hh, hl]
  · obtain ⟨ix, hl, _⟩ := lookup_any H d hd key
    have hq : P.hashEff key d = d := H.hash_quiet key d
    refine ⟨?_, ?_⟩
    · simp only [dictGetItemWithErrorInternal, H.hash_ok, hq, dictGetItemKnownHash, Bool.not_true,
        Bool.false_eq_true, ite_false]
      show (pure PUnit.unit >>= fun _ => dictLookup P key (hf key) >>= fun r => pure r.2) _ = _
      simp only [M.bind_run, M.pure_run, hl]
    · simp only [dictGetItemStringWithError, pyDictGetItemWithError, Bool.not_true,
        Bool.false_eq_true, ite_false]
      show (pure PUnit.unit >>= fun _ => hashKey P key >>= fun hash =>
        dictLookup P key hash >>= fun r => pure r.2) _ = _
      simp only [M.bind_run, M.pure_run, hashKey, H.hash_ok, hq, hl]

/-! ## The setters and the deleter -/

/-- The store and delete wrappers, for every key protocol. `_PyDict_SetItem_Take2` (and
`setitem_lock_held`, which `_PyDict_FromItems` calls) hashes the key: a failing `__hash__` is its
exception, reworded by `dict_unhashable_type` when it is an exact `TypeError`, in the state the hash
left; on the empty keys it inserts with no lookup; otherwise a failing lookup is the result.
`_PyDict_SetItem_Take2_KnownHash` never calls `__hash__`: the state is untouched before the insert,
on the empty keys `insert_to_emptydict` and otherwise `insertdict`, under the hash given.
`_PyDict_DelItem_KnownHash` refuses a non-dict (`SystemError`) and a frozendict (`TypeError: frozendict
object does not support item deletion`), never calls `__hash__`, gives the lookup's failure, and a
miss is `KeyError(key)` in the state the lookup left. `_PyAnyDict_SetItem` makes no type test, so it
stores into a frozendict, and a failing hash there is reworded as a `frozendict` key. For an honest
protocol and a well-formed dict, frozen or not, with the key's own hash: the three setters store as
the list's `assocSet` (or `MemoryError` with nothing changed when the table cannot grow), and the
deleter deletes as `assocDel`, or raises `KeyError(key)` with nothing changed. Checked on 3.15.2 through
`ctypes.pythonapi`: `_PyDict_SetItem_Take2_KnownHash(d, k, v, hash(k))` is `d[k] = v`, and with a
wrong hash a second equal key is stored; `_PyDict_DelItem_KnownHash` on a frozendict raises that
`TypeError`, and on a missing key `KeyError`. Branch by branch, for every key protocol:
`_PyAnyDict_SetItem` is `_PyDict_SetItem_Take2` after the hash (`insert_to_emptydict` on the empty
keys, `insertdict` otherwise), so on a combined table, or a split one with a key that is not an
exact `str`, a failing lookup (a stored key's `__eq__` raising) is that exception in the state the
lookup left, not a success with nothing stored, and a good lookup hands its answer to the tail of
`insertdict` in that state. `_PyDict_DelItem_KnownHash` on a hit runs `delitem_common` at the index
found on the dict as the lookup left it (a `__eq__` that mutates the dict included), not on the dict
it was given. -/
def SetDelWrappersSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (key : K) (value : V) (d : PyDict K V),
    let d1 := P.hashEff key d
    (∀ e, P.hash key = .error e →
      dictSetItemTake2 P key value d = (.error (dictUnhashableType P d1.frozen key e), d1) ∧
      anyDictSetItem P key value d = (.error (dictUnhashableType P d1.frozen key e), d1)) ∧
    (∀ h, P.hash key = .ok h →
      (d1.body.isEmptyKeys = true → dictSetItemTake2 P key value d = insertToEmptyDict P key h value d1) ∧
      (d1.body.isEmptyKeys = false → dictSetItemTake2 P key value d = insertDict P key h value d1) ∧
      (d1.body.isEmptyKeys = true → anyDictSetItem P key value d = insertToEmptyDict P key h value d1) ∧
      (d1.body.isEmptyKeys = false → anyDictSetItem P key value d = insertDict P key h value d1) ∧
      (d1.body.isEmptyKeys = false → (d1.body.isSplit = false ∨ P.isStr key = false) →
        (∀ e s, dictLookup P key h d1 = (.error e, s) →
          anyDictSetItem P key value d = (.error e, s) ∧ dictSetItemTake2 P key value d = (.error e, s)) ∧
        (∀ ix old s, dictLookup P key h d1 = (.ok (ix, old), s) →
          anyDictSetItem P key value d = insertAfterLookup P key h value ix old s ∧
          dictSetItemTake2 P key value d = insertAfterLookup P key h value ix old s))) ∧
    (∀ h, dictSetItemTake2KnownHash P key value h d =
      if d.body.isEmptyKeys then insertToEmptyDict P key h value d else insertDict P key h value d) ∧
    (∀ h, dictDelItemKnownHashApi P false key h d = (.error badInternalCall, d)) ∧
    (∀ h, d.frozen = true →
      dictDelItemKnownHashApi P true key h d = (.error (frozendictNoSupport "deletion"), d)) ∧
    (∀ h, d.frozen = false →
      (∀ e s, dictLookup P key h d = (.error e, s) →
        dictDelItemKnownHashApi P true key h d = (.error e, s)) ∧
      (∀ ix old s, dictLookup P key h d = (.ok (ix, old), s) → (ix = DKIX_EMPTY ∨ old = none) →
        dictDelItemKnownHashApi P true key h d = (.error (keyErr P key), s)) ∧
      (∀ ix v s, dictLookup P key h d = (.ok (ix, some v), s) → ix ≠ DKIX_EMPTY →
        dictDelItemKnownHashApi P true key h d = delitemCommon h ix.toNat s)) ∧
    (∀ hf eqv, Honest P hf eqv → DictInv hf eqv P.isStr d →
      (∀ f : V → DM K V Unit,
        (f = (fun v => dictSetItemTake2 P key v) ∨ f = (fun v => anyDictSetItem P key v) ∨
          f = (fun v => dictSetItemTake2KnownHash P key v (hf key))) →
        (TooBig d.used ∧ f value d = (.error memoryError, d)) ∨
        ∃ d', f value d = (.ok (), d') ∧ DictInv hf eqv P.isStr d' ∧
          dictAssoc d' = assocSet eqv (dictAssoc d) key value) ∧
      (d.frozen = false →
        ((dictAssoc d).any (fun p => eqv p.1 key) = false ∧
          dictDelItemKnownHashApi P true key (hf key) d = (.error (keyErr P key), d)) ∨
        ((dictAssoc d).any (fun p => eqv p.1 key) = true ∧
          ∃ d', dictDelItemKnownHashApi P true key (hf key) d = (.ok (), d') ∧
            DictInv hf eqv P.isStr d' ∧ dictAssoc d' = assocDel eqv (dictAssoc d) key)))

theorem setDelWrappersSpec_proven : SetDelWrappersSpec := by
  intro K V _ P key value d
  dsimp only
  refine ⟨fun e he => ⟨?_, ?_⟩, fun h hh => ⟨fun hE => ?_, fun hE => ?_, fun hE => ?_, fun hE => ?_,
      fun hE hS => ⟨fun e s hl => ?_, fun ix old s hl => ?_⟩⟩, fun h => rfl,
    fun h => rfl, fun h hfz => ?_, fun h hfz => ⟨fun e s hl => ?_, fun ix old s hl hc => ?_,
      fun ix v s hl hne => ?_⟩,
    fun hf eqv H hd => ⟨fun f hf' => ?_, fun hfz => ?_⟩⟩
  · simp [dictSetItemTake2, dictSetItem, he]
  · simp [anyDictSetItem, dictSetItemTake2, dictSetItem, he]
  · simp [dictSetItemTake2, dictSetItem, hh, hE]
  · simp [dictSetItemTake2, dictSetItem, hh, hE]
  · simp [anyDictSetItem, dictSetItemTake2, dictSetItem, hh, hE]
  · simp [anyDictSetItem, dictSetItemTake2, dictSetItem, hh, hE]
  · have hi : insertDict P key h value (P.hashEff key d) = (.error e, s) := by
      unfold insertDict
      cases hb : (P.hashEff key d).body with
      | combined k => simp [hl]
      | split ks vs =>
        rw [hb] at hS
        simp only [Body.isSplit, Bool.true_eq_false, false_or] at hS
        simp [hS, hl]
    have h2 : dictSetItemTake2 P key value d = (.error e, s) := by
      simp only [dictSetItemTake2, dictSetItem, hh, hE, Bool.false_eq_true, ite_false]; exact hi
    exact ⟨h2, h2⟩
  · have hi : insertDict P key h value (P.hashEff key d) = insertAfterLookup P key h value ix old s := by
      unfold insertDict
      cases hb : (P.hashEff key d).body with
      | combined k => simp [hl]
      | split ks vs =>
        rw [hb] at hS
        simp only [Body.isSplit, Bool.true_eq_false, false_or] at hS
        simp [hS, hl]
    have h2 : dictSetItemTake2 P key value d = insertAfterLookup P key h value ix old s := by
      simp only [dictSetItemTake2, dictSetItem, hh, hE, Bool.false_eq_true, ite_false]; exact hi
    exact ⟨h2, h2⟩
  · simp [dictDelItemKnownHashApi, dictDelItemKnownHashChecked, hfz]
  · simp [dictDelItemKnownHashApi, dictDelItemKnownHashChecked, hfz, dictDelItemKnownHash, hl]
  · rcases hc with rfl | rfl
    · cases old <;> simp [dictDelItemKnownHashApi, dictDelItemKnownHashChecked, hfz,
        dictDelItemKnownHash, hl]
    · simp [dictDelItemKnownHashApi, dictDelItemKnownHashChecked, hfz, dictDelItemKnownHash, hl]
  · have : (ix == DKIX_EMPTY) = false := by simpa using hne
    simp [dictDelItemKnownHashApi, dictDelItemKnownHashChecked, hfz, dictDelItemKnownHash, hl, this]
  · have hs : ∀ v, dictSetItemTake2KnownHash P key v (hf key) d = dictSetItem P key v d := by
      intro v
      simp only [dictSetItemTake2KnownHash, dictSetItem, H.hash_ok, H.hash_quiet]
    rcases hf' with rfl | rfl | rfl
    · exact dictSetItem_spec H d hd key value
    · exact dictSetItem_spec H d hd key value
    · show (TooBig d.used ∧ dictSetItemTake2KnownHash P key value (hf key) d = _) ∨
        ∃ d', dictSetItemTake2KnownHash P key value (hf key) d = _ ∧ _
      rw [hs]; exact dictSetItem_spec H d hd key value
  · have hs : dictDelItemKnownHashApi P true key (hf key) d = dictDelItem P key d := by
      simp only [dictDelItemKnownHashApi, dictDelItemKnownHashChecked, dictDelItem, H.hash_ok,
        H.hash_quiet, hfz, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [hs]
    exact dictDelItem_spec H d hd key

/-! ## The `_LockHeld` readers -/

/-- `_PyDict_GetItemRef_KnownHash_LockHeld` and `_PyDict_GetItemRef_Unicode_LockHeld`, for every key
protocol. The known-hash reader never calls `__hash__`: a failing lookup (a stored key's `__eq__`
raising) is -1 with its exception, in the state the lookup left; otherwise the value found is 1 with
it, and none is 0, in that state. The unicode reader hashes first: a failing hash is reworded by
`dict_unhashable_type` in the state the hash left; then it is the known-hash reader under that hash.
For an honest protocol and a well-formed dict, combined or split, both answer the value the dict
holds for the key (1) or nothing (0), the dict unchanged, with the key's own hash. Checked on 3.15.2:
`functools.lru_cache(maxsize=2)` over keys whose `__eq__` raises propagates it from the call. -/
def GetItemRefLockHeldSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (key : K) (d : PyDict K V),
    (∀ h e s, dictLookup P key h d = (.error e, s) →
      dictGetItemRefKnownHashLockHeld P key h d = (.error e, s)) ∧
    (∀ h ix v s, dictLookup P key h d = (.ok (ix, v), s) →
      dictGetItemRefKnownHashLockHeld P key h d = (.ok v, s)) ∧
    (∀ e, P.hash key = .error e →
      dictGetItemRefUnicodeLockHeld P key d =
        (.error (dictUnhashableType P (P.hashEff key d).frozen key e), P.hashEff key d)) ∧
    (∀ h, P.hash key = .ok h →
      dictGetItemRefUnicodeLockHeld P key d = dictGetItemRefKnownHashLockHeld P key h (P.hashEff key d)) ∧
    (∀ hf eqv, Honest P hf eqv → (DictInv hf eqv P.isStr d ∨ SplitInv hf eqv P.isStr d) →
      dictGetItemRefKnownHashLockHeld P key (hf key) d = (.ok (assocGet eqv (dictAssoc d) key), d) ∧
      dictGetItemRefUnicodeLockHeld P key d = (.ok (assocGet eqv (dictAssoc d) key), d))

theorem getItemRefLockHeldSpec_proven : GetItemRefLockHeldSpec := by
  intro K V _ P key d
  refine ⟨fun h e s hl => by simp [dictGetItemRefKnownHashLockHeld, hl],
    fun h ix v s hl => ?_, fun e he => by simp [dictGetItemRefUnicodeLockHeld, he],
    fun h hh => by simp [dictGetItemRefUnicodeLockHeld, hh], fun hf eqv H hd => ?_⟩
  · cases v <;> simp [dictGetItemRefKnownHashLockHeld, hl]
  · obtain ⟨ix, hl, _⟩ := lookup_any H d hd key
    have hq : P.hashEff key d = d := H.hash_quiet key d
    have h1 : dictGetItemRefKnownHashLockHeld P key (hf key) d =
        (.ok (assocGet eqv (dictAssoc d) key), d) := by
      cases hv : assocGet eqv (dictAssoc d) key <;>
        simp [dictGetItemRefKnownHashLockHeld, hl, hv]
    refine ⟨h1, ?_⟩
    simp only [dictGetItemRefUnicodeLockHeld, H.hash_ok, hq]
    exact h1

/-! ## `_PyDict_ReplaceItemIf` -/

/-- `_PyDict_ReplaceItemIf` branch by branch, for every key protocol (a `__hash__` or `__eq__` that
raises or changes the dict included) and every identity test `same`; `d1` is the dict as `__hash__`
left it. A failing hash is the result exactly as raised; a failing lookup is the result in the state
it left; no value, or a value that is not the object `expected`, answers 0 with nothing stored; the
value `expected` is replaced at the index the lookup found, in the state the lookup left, with no
second lookup, and the answer is 1 (when the replacement is that same object nothing is written). -/
def ReplaceItemIfBody : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (same : V → V → Bool) (key : K)
    (expected repl : V) (d : PyDict K V),
    let d1 := P.hashEff key d
    (∀ e, P.hash key = .error e → dictReplaceItemIf P same key expected repl d = (.error e, d1)) ∧
    (∀ h, P.hash key = .ok h →
      (∀ e s, dictLookup P key h d1 = (.error e, s) →
        dictReplaceItemIf P same key expected repl d = (.error e, s)) ∧
      (∀ ix s, dictLookup P key h d1 = (.ok (ix, none), s) →
        dictReplaceItemIf P same key expected repl d = (.ok false, s)) ∧
      (∀ ix c s, dictLookup P key h d1 = (.ok (ix, some c), s) → same c expected = false →
        dictReplaceItemIf P same key expected repl d = (.ok false, s)) ∧
      (∀ ix c s, dictLookup P key h d1 = (.ok (ix, some c), s) → same c expected = true →
        same c repl = true → dictReplaceItemIf P same key expected repl d = (.ok true, s)) ∧
      (∀ ix c s, dictLookup P key h d1 = (.ok (ix, some c), s) → same c expected = true →
        same c repl = false →
        dictReplaceItemIf P same key expected repl d =
          match storeValue repl ix.toNat s with
          | (.ok _, s2) => (.ok true, s2)
          | (.error e, s2) => (.error e, s2)))

theorem replaceItemIfBody_proven : ReplaceItemIfBody := by
  intro K V _ P same key expected repl d
  dsimp only
  refine ⟨fun e he => by simp [dictReplaceItemIf, he], fun h hh => ⟨fun e s hl => ?_,
    fun ix s hl => ?_, fun ix c s hl hc => ?_, fun ix c s hl hc hr => ?_,
    fun ix c s hl hc hr => ?_⟩⟩
  · simp [dictReplaceItemIf, hh, hl]
  · simp [dictReplaceItemIf, hh, hl]
  · simp [dictReplaceItemIf, hh, hl, hc]
  · simp [dictReplaceItemIf, hh, hl, hc, replaceValue, hr]
  · simp only [dictReplaceItemIf, hh, hl, hc, replaceValue, hr, ite_true, Bool.false_eq_true,
      ite_false]

/-- What `_PyDict_ReplaceItemIf` does to a well-formed dict for an honest key protocol: a key the dict
does not hold, or one whose value is not the object `expected`, answers 0 and leaves the dict as it
was; one whose value is `expected` answers 1 and now maps to `repl` (the dict as the list's
`assocSet`, still well formed), or, when `repl` is that same object, the dict is left as it was. So
the swap is a compare-and-set on object identity: an equal but distinct value is not replaced. -/
def ReplaceItemIfRefines : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool),
    Honest P hf eqv → ∀ (d : PyDict K V), DictInv hf eqv P.isStr d →
    ∀ (same : V → V → Bool) (key : K) (expected repl : V),
      (assocGet eqv (dictAssoc d) key = none →
        dictReplaceItemIf P same key expected repl d = (.ok false, d)) ∧
      (∀ v, assocGet eqv (dictAssoc d) key = some v → same v expected = false →
        dictReplaceItemIf P same key expected repl d = (.ok false, d)) ∧
      (∀ v, assocGet eqv (dictAssoc d) key = some v → same v expected = true → same v repl = true →
        dictReplaceItemIf P same key expected repl d = (.ok true, d)) ∧
      (∀ v, assocGet eqv (dictAssoc d) key = some v → same v expected = true → same v repl = false →
        ∃ d', dictReplaceItemIf P same key expected repl d = (.ok true, d') ∧
          DictInv hf eqv P.isStr d' ∧ dictAssoc d' = assocSet eqv (dictAssoc d) key repl)

theorem replaceItemIfRefines_proven : ReplaceItemIfRefines := by
  intro K V _ P hf eqv H d hd same key expected repl
  have hq : P.hashEff key d = d := H.hash_quiet key d
  have body := replaceItemIfBody_proven K V P same key expected repl d
  simp only [hq] at body
  have hb2 := body.2 (hf key) (H.hash_ok key)
  obtain ⟨ix0, hl0, hnone, _⟩ := lookup_assoc H d hd key
  refine ⟨fun hn => ?_, fun v hv hc => ?_, fun v hv hc hr => ?_, fun v hv hc hr => ?_⟩
  · rw [hn] at hl0
    exact hb2.2.1 ix0 d hl0
  · rw [hv] at hl0
    exact hb2.2.2.1 ix0 v d hl0 hc
  · rw [hv] at hl0
    exact hb2.2.2.2.1 ix0 v d hl0 hc hr
  · obtain ⟨k, hb, w, hu⟩ := hd.wf
    have ha : dictAssoc d = k.items := by simp [dictAssoc, hb]
    rcases dichotomy (eqv := eqv) k key with ⟨ix, e, h1, h2⟩ | hno
    · have hf1 := lookup_found H d k hb w key ix e h1 h2
      have hv' := hv
      rw [hv'] at hl0
      rw [hl0] at hf1
      simp only [Prod.mk.injEq, Except.ok.injEq, Option.some.injEq] at hf1
      obtain ⟨⟨rfl, rfl⟩, -⟩ := hf1
      obtain ⟨d', hs, hd', ha'⟩ := storeValue_spec H d k hb w hu key repl ix e h1 h2
      refine ⟨d', ?_, hd', by rw [ha', ha]⟩
      rw [hb2.2.2.2.2 (ix : Int) e.value d hl0 hc hr]
      simp [hs]
    · have hm := lookup_missing H d k hb w key hno
      rw [hv] at hl0
      rw [hl0] at hm
      simp at hm
