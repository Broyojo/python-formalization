import PyLean.DictSet.KnownHash315
import PyLean.DictSet.Props3

/-!
The lookups the interpreter calls directly (CPython 3.15.2, `Objects/dictobject.c`):
`_PyDict_LookupIndexAndValue` and `_PyDict_LookupIndex` (:2463-2483), which the specializer
(`Python/specialize.c`) calls on module and instance dicts; the default-build
`_Py_dict_lookup_threadsafe` and `_Py_dict_lookup_threadsafe_stackref` (:1726-1745);
`_PyDict_GetMethodStackRef` (:1752-1795), behind `_PyObject_GetMethodStackRef`;
`_PyDict_LoadGlobalStackRef` (:2668-2692), `LOAD_GLOBAL` when globals and builtins are exact dicts
(`Python/ceval.c:3597-3609`); `_PyDict_LoadBuiltinsFromGlobals` (:2695-2726), which every new
function and frame runs on its globals; and `_PyDict_StoreSubscript` (:3797-3803), `dict`'s
`mp_ass_subscript`. Each of these runs `__eq__` of a stored key whose hash equals the name's, and
that `__eq__` may raise or change the dict.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `_PyDict_LookupIndexAndValue` (:2463-2476): `_PyObject_HashFast(key)`, `dict_unhashable_type`
on failure (:2469-2473), then `_Py_dict_lookup` (:2475): the index and the value found. -/
def dictLookupIndexAndValue (key : K) : DM K V (Int × Option V) := fun mp =>
  match hashKey P key mp with
  | (.error e, s) => (.error e, s)
  | (.ok h, s) => dictLookup P key h s

/-- `_PyDict_LookupIndex` (:2479-2483): the index, the value discarded. -/
def dictLookupIndex (key : K) : DM K V Int := fun mp =>
  match dictLookupIndexAndValue P key mp with
  | (.error e, s) => (.error e, s)
  | (.ok r, s) => (.ok r.1, s)

/-- `_Py_dict_lookup_threadsafe` in the default build (:1726-1731): `_Py_dict_lookup`, the value
with a new reference. -/
def dictLookupThreadsafe (key : K) (hash : Int) : DM K V (Int × Option V) :=
  dictLookup P key hash

/-- `_Py_dict_lookup_threadsafe_stackref` in the default build (:1734-1745): `_Py_dict_lookup`;
a NULL value is `PyStackRef_NULL` (:1738-1740), any other a new reference (:1741-1743). -/
def dictLookupThreadsafeStackref (key : K) (hash : Int) : DM K V (Int × Option V) := fun mp =>
  match dictLookup P key hash mp with
  | (.error e, s) => (.error e, s)
  | (.ok (ix, v), s) =>
    match v with
    | none => (.ok (ix, none), s)
    | some x => (.ok (ix, some x), s)

/-- `_PyDict_GetMethodStackRef` (:1752-1795), default build: the key is an exact `str`, its hash
the cached one (`hash_unicode_key`, :1756), given here as `hash`. A failing lookup clears `*method`
and answers -1 (:1784-1787); a hit stores the value in `*method` and answers 1 (:1788-1791); a miss
answers 0 and leaves `*method` as it was (:1792), which may already hold a value. -/
def dictGetMethodStackRef (key : K) (hash : Int) (method : Option V) :
    DM K V (Int × Option V) := fun mp =>
  match dictLookupThreadsafe P key hash mp with
  | (.error _, s) => (.ok (-1, none), s)
  | (.ok (ix, obj), s) =>
    match obj with
    | some o => if ix ≥ 0 then (.ok (1, some o), s) else (.ok (0, method), s)
    | none => (.ok (0, method), s)

/-- The exception `_PyDict_GetMethodStackRef` leaves set when it answers -1. -/
def dictGetMethodStackRefErr (key : K) (hash : Int) (mp : PyDict K V) : Option PyExc :=
  match dictLookupThreadsafe P key hash mp with
  | (.error e, _) => some e
  | _ => none

end

/-- Where `_PyDict_LoadGlobalStackRef` found the name: the namespace it answers with. -/
inductive LoadGlobalRes (V : Type) where
  | globals (v : V)
  | builtins (v : V)
  /-- NULL with no exception: `_PyEval_LoadGlobalStackRef` raises `NameError` (ceval.c:3604-3607). -/
  | missing
  deriving DecidableEq, Repr

section
variable [DecidableEq K] (PG PB : Proto K (PyDict K V))

/-- `_PyDict_LoadGlobalStackRef` (:2668-2692) on globals `g` and builtins `b`. The key is a name
from `co_names`, an exact `str`, so `_PyObject_HashFast` (:2673) is its cached hash and runs no
Python code: `hash` is its answer. Then the lookup in globals (:2680-2686): a failure is the result;
a slot with a value answers globals, and builtins is not looked at. Otherwise the lookup in
builtins (:2689-2691): a value answers builtins, and NULL is the result otherwise, with the lookup's
exception if it failed and none for a miss. Scope: each lookup's `__eq__` acts on the dict it
probes (`PG` on globals, `PB` on builtins). -/
def loadGlobalStackRef (hash : Py Int) (key : K) (g b : PyDict K V) :
    Py (LoadGlobalRes V) × PyDict K V × PyDict K V :=
  match hash with
  | .error e => (.error e, g, b)
  | .ok h =>
    match dictLookupThreadsafeStackref PG key h g with
    | (.error e, g') => (.error e, g', b)
    | (.ok (ix, v), g') =>
      match v with
      | some x => if ix != DKIX_EMPTY then (.ok (.globals x), g', b) else
          match dictLookupThreadsafeStackref PB key h b with
          | (.error e, b') => (.error e, g', b')
          | (.ok (_, some y), b') => (.ok (.builtins y), g', b')
          | (.ok (_, none), b') => (.ok .missing, g', b')
      | none =>
        match dictLookupThreadsafeStackref PB key h b with
        | (.error e, b') => (.error e, g', b')
        | (.ok (_, some y), b') => (.ok (.builtins y), g', b')
        | (.ok (_, none), b') => (.ok .missing, g', b')

end

/-- What `_PyDict_LoadBuiltinsFromGlobals` answers. -/
inductive BuiltinsRes (V : Type) where
  /-- No `__builtins__` key: `PyEval_GetBuiltins()`, the running frame's builtins (:2714-2716). -/
  | current
  /-- The value of `__builtins__`, or its module's dict (:2717-2721). -/
  | obj (v : V)
  deriving DecidableEq, Repr

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `_PyDict_LoadBuiltinsFromGlobals` (:2695-2726). `isAny` is `PyAnyDict_Check(globals)`; `name` is
`__builtins__`, whose hash `unicode_get_hash` reads from the interned string (:2703), given as
`hash`; `modDict v` is `_PyModule_GetDict(v)` when `PyModule_Check(v)`. A failing lookup is the
result (:2711-2713); a miss answers the current builtins; a module answers its dict, any other
object itself, a non-dict included. -/
def loadBuiltinsFromGlobals (isAny : Bool) (name : K) (hash : Int) (modDict : V → Option V) :
    DM K V (BuiltinsRes V) := fun mp =>
  if !isAny then (.error badInternalCall, mp) else
  match dictLookupThreadsafeStackref P name hash mp with
  | (.error e, s) => (.error e, s)
  | (.ok (_, none), s) => (.ok .current, s)
  | (.ok (_, some v), s) =>
    match modDict v with
    | some d => (.ok (.obj d), s)
    | none => (.ok (.obj v), s)

end

/-- The specializer's lookups, the threadsafe variants and `_PyDict_GetMethodStackRef`, for every
key protocol (`__hash__` and `__eq__` that raise or change the dict included). `_PyDict_LookupIndex`
and `_PyDict_LookupIndexAndValue`: a failing hash is the result, reworded by `dict_unhashable_type`,
in the state `__hash__` left; otherwise the lookup under that hash, from that state, its failure
included, the index (and the value) it found. The threadsafe variants are that lookup. The method
lookup: a failing lookup answers -1 with `*method` cleared and the lookup's exception set; a slot
with a value answers 1 and that value; anything else answers 0 with `*method` as it was. -/
def LookupIndexBody : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (key : K) (d : PyDict K V),
    (∀ e, P.hash key = .error e →
      dictLookupIndexAndValue P key d =
        (.error (dictUnhashableType P (P.hashEff key d).frozen key e), P.hashEff key d) ∧
      dictLookupIndex P key d =
        (.error (dictUnhashableType P (P.hashEff key d).frozen key e), P.hashEff key d)) ∧
    (∀ h, P.hash key = .ok h →
      dictLookupIndexAndValue P key d = dictLookup P key h (P.hashEff key d) ∧
      (∀ e s, dictLookup P key h (P.hashEff key d) = (.error e, s) →
        dictLookupIndex P key d = (.error e, s)) ∧
      (∀ ix v s, dictLookup P key h (P.hashEff key d) = (.ok (ix, v), s) →
        dictLookupIndex P key d = (.ok ix, s))) ∧
    (∀ h, dictLookupThreadsafe P key h d = dictLookup P key h d ∧
      dictLookupThreadsafeStackref P key h d = dictLookup P key h d) ∧
    (∀ h method,
      (∀ e s, dictLookup P key h d = (.error e, s) →
        dictGetMethodStackRef P key h method d = (.ok (-1, none), s) ∧
        dictGetMethodStackRefErr P key h d = some e) ∧
      (∀ ix v s, dictLookup P key h d = (.ok (ix, some v), s) → 0 ≤ ix →
        dictGetMethodStackRef P key h method d = (.ok (1, some v), s)) ∧
      (∀ ix s, dictLookup P key h d = (.ok (ix, none), s) →
        dictGetMethodStackRef P key h method d = (.ok (0, method), s)))

theorem lookupIndexBody_proven : LookupIndexBody := by
  intro K V _ P key d
  refine ⟨fun e he => ?_, fun h hh => ?_, fun h => ⟨rfl, ?_⟩, fun h method => ⟨?_, ?_, ?_⟩⟩
  · simp [dictLookupIndexAndValue, dictLookupIndex, hashKey, he]
  · have hv : dictLookupIndexAndValue P key d = dictLookup P key h (P.hashEff key d) := by
      simp [dictLookupIndexAndValue, hashKey, hh]
    refine ⟨hv, fun e s hl => ?_, fun ix v s hl => ?_⟩
    · simp [dictLookupIndex, hv, hl]
    · simp [dictLookupIndex, hv, hl]
  · simp only [dictLookupThreadsafeStackref]
    rcases dictLookup P key h d with ⟨r, s⟩
    rcases r with e | ⟨ix, v⟩
    · rfl
    · cases v <;> rfl
  · intro e s hl
    simp [dictGetMethodStackRef, dictGetMethodStackRefErr, dictLookupThreadsafe, hl]
  · intro ix v s hl hix
    simp [dictGetMethodStackRef, dictLookupThreadsafe, hl, hix]
  · intro ix s hl
    simp [dictGetMethodStackRef, dictLookupThreadsafe, hl]

/-- `LOAD_GLOBAL` on exact dicts and the builtins a new function takes, for every key protocol on
each dict. `_PyDict_LoadGlobalStackRef`: a failing hash is the result, neither dict touched; a
failing lookup in globals is the result, builtins untouched; a value in globals answers globals and
builtins is never probed (so its `__eq__` never runs); otherwise the builtins lookup decides: its
failure, its value, or NULL with no exception (`NameError`), globals as its own lookup left it.
`_PyDict_LoadBuiltinsFromGlobals`: a non-dict is `SystemError`, untouched; a failing lookup of
`__builtins__` is the result; a miss answers the current builtins; a module answers its dict, any
other value itself. Checked on 3.15.2: `types.FunctionType(code, {'__builtins__': m})` takes `m`'s
dict for a module `m`, the object itself for `{}` or `5`, and `builtins.__dict__` without the key. -/
def LoadGlobalBody : Prop :=
  ∀ (K V : Type) [DecidableEq K] (PG PB : Proto K (PyDict K V)) (key : K) (g b : PyDict K V),
    (∀ e, loadGlobalStackRef PG PB (.error e) key g b = (.error e, g, b)) ∧
    (∀ h,
      (∀ e g', dictLookup PG key h g = (.error e, g') →
        loadGlobalStackRef PG PB (.ok h) key g b = (.error e, g', b)) ∧
      (∀ ix v g', dictLookup PG key h g = (.ok (ix, some v), g') → ix ≠ DKIX_EMPTY →
        loadGlobalStackRef PG PB (.ok h) key g b = (.ok (.globals v), g', b)) ∧
      (∀ ix v g', dictLookup PG key h g = (.ok (ix, v), g') → (ix = DKIX_EMPTY ∨ v = none) →
        (∀ e b', dictLookup PB key h b = (.error e, b') →
          loadGlobalStackRef PG PB (.ok h) key g b = (.error e, g', b')) ∧
        (∀ jx y b', dictLookup PB key h b = (.ok (jx, some y), b') →
          loadGlobalStackRef PG PB (.ok h) key g b = (.ok (.builtins y), g', b')) ∧
        (∀ jx b', dictLookup PB key h b = (.ok (jx, none), b') →
          loadGlobalStackRef PG PB (.ok h) key g b = (.ok .missing, g', b')))) ∧
    (∀ (hash : Int) (modDict : V → Option V),
      loadBuiltinsFromGlobals PG false key hash modDict g = (.error badInternalCall, g) ∧
      (∀ e s, dictLookup PG key hash g = (.error e, s) →
        loadBuiltinsFromGlobals PG true key hash modDict g = (.error e, s)) ∧
      (∀ ix s, dictLookup PG key hash g = (.ok (ix, none), s) →
        loadBuiltinsFromGlobals PG true key hash modDict g = (.ok .current, s)) ∧
      (∀ ix v s, dictLookup PG key hash g = (.ok (ix, some v), s) →
        loadBuiltinsFromGlobals PG true key hash modDict g =
          (.ok (.obj (match modDict v with | some m => m | none => v)), s)))

theorem loadGlobalBody_proven : LoadGlobalBody := by
  intro K V _ PG PB key g b
  refine ⟨fun e => rfl, fun h => ⟨fun e g' hl => ?_, fun ix v g' hl hix => ?_,
    fun ix v g' hl hm => ⟨fun e b' hb => ?_, fun jx y b' hb => ?_, fun jx b' hb => ?_⟩⟩,
    fun hash modDict => ⟨rfl, fun e s hl => ?_, fun ix s hl => ?_, fun ix v s hl => ?_⟩⟩
  · simp [loadGlobalStackRef, dictLookupThreadsafeStackref, hl]
  · simp [loadGlobalStackRef, dictLookupThreadsafeStackref, hl, hix]
  all_goals first
    | (rcases hm with hm | hm
       · subst hm
         cases v <;> simp [loadGlobalStackRef, dictLookupThreadsafeStackref, hl, hb]
       · subst hm
         simp [loadGlobalStackRef, dictLookupThreadsafeStackref, hl, hb])
    | (simp [loadBuiltinsFromGlobals, dictLookupThreadsafeStackref, hl]; done)
    | (simp [loadBuiltinsFromGlobals, dictLookupThreadsafeStackref, hl]
       cases modDict v <;> rfl)
    | (simp only [loadBuiltinsFromGlobals, dictLookupThreadsafeStackref, hl, Bool.not_true,
        Bool.false_eq_true, if_false]
       cases modDict v <;> rfl)

/-- `d[key] = value` and `del d[key]` through `_PyDict_StoreSubscript` (:3797-3803), for an honest
key protocol and a well-formed dict: a value is stored as the association list's `assocSet`, or
`MemoryError` with nothing changed when the table cannot grow; no value deletes the key as
`assocDel`, or raises `KeyError(key)` with nothing changed when it is absent. -/
def StoreSubscriptRefines : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (hf : K → Int) (eqv : K → K → Bool),
    Honest P hf eqv → ∀ (d : PyDict K V), DictInv hf eqv P.isStr d → ∀ (key : K),
      (∀ v : V, (TooBig d.used ∧ dictAssSub P key (some v) d = (.error memoryError, d)) ∨
        ∃ d', dictAssSub P key (some v) d = (.ok (), d') ∧ DictInv hf eqv P.isStr d' ∧
          dictAssoc d' = assocSet eqv (dictAssoc d) key v) ∧
      (((dictAssoc d).any (fun p => eqv p.1 key) = false ∧
          dictAssSub P key none d = (.error (keyErr P key), d)) ∨
        ((dictAssoc d).any (fun p => eqv p.1 key) = true ∧
          ∃ d', dictAssSub P key none d = (.ok (), d') ∧ DictInv hf eqv P.isStr d' ∧
            dictAssoc d' = assocDel eqv (dictAssoc d) key))

theorem storeSubscriptRefines_proven : StoreSubscriptRefines := by
  intro K V _ P hf eqv H d hd key
  exact ⟨fun v => dictSetItem_spec H d hd key v, dictDelItem_spec H d hd key⟩

/-- `_PyDict_StoreSubscript` (:3797-3803) branch by branch, for every key protocol, so a `__hash__` or
`__eq__` that raises or changes the dict included; `d1` is the dict as `__hash__` left it. A failing
`__hash__` gives its exception, rewritten by `dict_unhashable_type` (:2442-2460) only when it is an
exact `TypeError`, in `d1` and nothing else done (`PyDict_DelItem` :2929-2933,
`setitem_take2_lock_held` :2751-2757). With a hash, `del d[key]` runs `_Py_dict_lookup` (:2958): its
failure (a stored key's `__eq__` raising) is the result in the state the lookup left; a miss or a
slot with no value is `KeyError(key)` there (:2959-2963); a hit hands the slot to `delitem_common`
on that state (:2965-2967). `d[key] = v` on the empty keys inserts by `insert_to_emptydict` with no
lookup (:2739-2741); otherwise, unless the table is split and the key an exact `str` (:2009-2018),
it runs `insertdict`'s lookup (:2020): its failure is the result in the state the lookup left
(:2021-2022), and its answer goes to the tail of `insertdict` on that state (:2025-2043).
Checked on 3.15.2: `d[[]] = 1` and `del d[[]]` raise `TypeError: cannot use 'list' as a dict key
(unhashable type: 'list')` with `d` still `{}`; a `__hash__` raising `ValueError` passes through
unchanged; a key whose `__eq__` raises `RuntimeError` against a stored key of equal hash makes both
`d[k] = 2` and `del d[k]` raise it, `d` keeping its one item; on an instance `__dict__` (split) a
non-`str` key with such an `__eq__` raises it on `d[k] = 2` too. -/
def StoreSubscriptFailure : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (d : PyDict K V) (key : K),
    let d1 := P.hashEff key d
    (∀ e w, P.hash key = .error e →
      dictAssSub P key w d = (.error (dictUnhashableType P d1.frozen key e), d1)) ∧
    (∀ h, P.hash key = .ok h →
      (∀ v, d1.body.isEmptyKeys = true → dictAssSub P key (some v) d = insertToEmptyDict P key h v d1) ∧
      (∀ e s, dictLookup P key h d1 = (.error e, s) →
        dictAssSub P key none d = (.error e, s) ∧
        (∀ v : V, d1.body.isEmptyKeys = false → (d1.body.isSplit = false ∨ P.isStr key = false) →
          dictAssSub P key (some v) d = (.error e, s))) ∧
      (∀ ix old s, dictLookup P key h d1 = (.ok (ix, old), s) →
        ((ix = DKIX_EMPTY ∨ old = none) → dictAssSub P key none d = (.error (keyErr P key), s)) ∧
        (ix ≠ DKIX_EMPTY → old.isSome → dictAssSub P key none d = delitemCommon h ix.toNat s) ∧
        (∀ v : V, d1.body.isEmptyKeys = false → (d1.body.isSplit = false ∨ P.isStr key = false) →
          dictAssSub P key (some v) d = insertAfterLookup P key h v ix old s)))

theorem storeSubscriptFailure_proven : StoreSubscriptFailure := by
  intro K V _ P d key
  dsimp only
  refine ⟨fun e w he => ?_, fun h hh => ⟨fun v hE => ?_, fun e s hl => ⟨?_, fun v hne hs => ?_⟩,
    fun ix old s hl => ⟨fun hc => ?_, fun hne hso => ?_, fun v hne hs => ?_⟩⟩⟩
  · cases w <;> simp [dictAssSub, dictSetItem, dictDelItem, he]
  · simp [dictAssSub, dictSetItem, hh, hE]
  · simp [dictAssSub, dictDelItem, dictDelItemKnownHash, hh, hl]
  · simp only [dictAssSub, dictSetItem, hh, hne, Bool.false_eq_true, if_false, insertDict, hl]
    cases hb : (P.hashEff key d).body with
    | combined ks => rfl
    | split ks vs =>
      rw [hb] at hs
      rcases hs with hs | hs
      · simp [Body.isSplit] at hs
      · simp [hs]
  · rcases hc with rfl | rfl
    · cases old <;> simp [dictAssSub, dictDelItem, dictDelItemKnownHash, hh, hl]
    · simp [dictAssSub, dictDelItem, dictDelItemKnownHash, hh, hl]
  · cases old with
    | none => simp at hso
    | some w =>
      have e1 : (ix == DKIX_EMPTY) = false := by simpa using hne
      simp [dictAssSub, dictDelItem, dictDelItemKnownHash, hh, hl, e1]
  · simp only [dictAssSub, dictSetItem, hh, hne, Bool.false_eq_true, if_false, insertDict, hl]
    cases hb : (P.hashEff key d).body with
    | combined ks => rfl
    | split ks vs =>
      rw [hb] at hs
      rcases hs with hs | hs
      · simp [Body.isSplit] at hs
      · simp [hs]

/-- A stored key whose `__eq__` raises: `1` stands for it, `0` for an exact `str` name, both with
the hash 5. -/
def raiseEqProto : Proto Nat (PyDict Nat Nat) :=
  { hash := fun _ => .ok 5
    isStr := fun k => k == 0
    isStrLike := fun k => k == 0
    strEq := fun a b => a == b
    reprStr := fun _ => ""
    repr := fun _ => .ok ""
    typeName := fun _ => ""
    eq := fun a b s => if a == 1 then (.error (.valueError "eq"), s) else (.ok (a == b), s) }

/-- What `Python/specialize.c:680` (`specialize_dict_access_hint`) assumes of `_PyDict_LookupIndex`
on an instance dict that is not split, with an exact `str` attribute name: it answers an index or
`DKIX_EMPTY` and never fails: a failure (`DKIX_ERROR`, -3, `Include/internal/pycore_dict.h:191`)
fails the test `index != (uint16_t)index` (:681) as any index outside `uint16_t` does, so it is
recorded as `SPEC_FAIL_OUT_OF_RANGE` (:682-685) and the specializer gives up with the exception
still set, which the next C call that checks reports as `SystemError`. The other
callers (:420, :1366, :1409) first require a unicode table, on which the lookup runs no `__eq__`. -/
def LookupIndexNoFail : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (key : K) (d : PyDict K V),
    P.isStr key = true → (∀ e, P.hash key ≠ .error e) →
      ∀ e s, e ≠ .modelFuel → dictLookupIndex P key d ≠ (.error e, s)

/-- `d = C().__dict__; d[E()] = 0`, then the specializer looks up the attribute name `'x'` with
`hash(E()) == hash('x')`: `E.__eq__` raises. The reproducer in
`bugs/dictset-specializer-lookupindex-error-leaks.yaml`. -/
theorem lookupIndexNoFail_refuted : ¬LookupIndexNoFail := by
  intro h
  let d := (dictSetItem raiseEqProto 1 0 ({ ident := 1, nextId := 2 } : PyDict Nat Nat)).2
  have hr : (dictLookupIndex raiseEqProto 0 d).1 = .error (.valueError "eq") := by decide +kernel
  exact h Nat Nat raiseEqProto 0 d rfl (fun _ he => by simp [raiseEqProto] at he) (.valueError "eq")
    (dictLookupIndex raiseEqProto 0 d).2 (fun he => PyExc.noConfusion he) (by rw [← hr])

end PyLean.DictSet
