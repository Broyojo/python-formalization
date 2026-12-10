import PyLean.DictSet.Api315
import PyLean.DictSet.Ctor315

/-!
How a new dict object is made (CPython 3.15.2, `Objects/dictobject.c`): `new_dict_impl` (:906-933)
and its three callers `new_dict` (:936-946), `new_dict_untracked` (:950-960) and
`new_frozendict_untracked` (:964-969); `PyDict_New` (:1053-1057); `dict_new_presized` (:2307-2333)
with `_PyDict_NewPresized` (:2336-2339); and `_PyDict_FromItems` (:2342-2377), which `BUILD_MAP`
(`Python/ceval.c:965`) and `_PyStack_AsDict` (`Objects/call.c:993`) call, storing each pair by
`setitem_lock_held` (:2819-2825). The object's allocation is `alloc` (its address, or the
`MemoryError` `PyObject_GC_New` sets); the keys object's is `keysAlloc` (`new_keys_object`, which
fails only when memory does).
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-- `new_dict_impl` (:906-933): NULL from the allocator is the failure (the keys are released,
:911-917); otherwise the object gets the keys, the values and `ma_used`, and a frozendict
`ma_hash = -1` (:919-925). Tracking by the GC (:927-929) is not visible here. `nextId` is the
model's allocator of keys identities. -/
def newDictImpl (alloc : Py Nat) (body : Body K V) (used nextId : Nat) (frozen : Bool) :
    Py (PyDict K V) :=
  match alloc with
  | .error e => .error e
  | .ok id =>
    let d : PyDict K V := { ident := id, used, body, nextId, frozen }
    .ok (if frozen then { d with fhash := -1 } else d)

/-- `new_dict` (:936-946): a dict from the free list or `PyObject_GC_New`, tracked. -/
def newDict (alloc : Py Nat) (body : Body K V) (used nextId : Nat) : Py (PyDict K V) :=
  newDictImpl alloc body used nextId false

/-- `new_dict_untracked` (:950-960): the same, not tracked. -/
def newDictUntracked (alloc : Py Nat) (body : Body K V) (used nextId : Nat) : Py (PyDict K V) :=
  newDictImpl alloc body used nextId false

/-- `new_frozendict_untracked` (:964-969): a frozendict from `PyObject_GC_New`. -/
def newFrozendictUntracked (alloc : Py Nat) (body : Body K V) (used nextId : Nat) :
    Py (PyDict K V) :=
  newDictImpl alloc body used nextId true

/-- `PyDict_New` (:1053-1057): `new_dict(Py_EMPTY_KEYS, NULL, 0, 0)`. -/
def pyDictNew (alloc : Py Nat) : Py (PyDict K V) :=
  newDict alloc (.combined emptyKeys) 0 1

/-- `log2_max_presize` (:2309). -/
def log2MaxPresize : Nat := 17

/-- `dict_new_presized` (:2307-2333), with `_PyDict_NewPresized` (:2336-2339), which passes
`unicode = false`. Up to `USABLE_FRACTION(PyDict_MINSIZE)` items (a negative `minused` included) is
`PyDict_New()` (:2314-2316); above `USABLE_FRACTION(1 << 17)` the table has `2**17` slots, not more
and no `MemoryError` (:2317-2323); otherwise `estimate_log2_keysize(minused)` (:2325); then
`new_keys_object` (:2328-2330) and `new_dict` (:2332). -/
def dictNewPresized315 (alloc : Py Nat) (keysAlloc : Py Unit) (minused : Int) (unicode : Bool) :
    Py (PyDict K V) :=
  if minused ≤ (usableFraction PyDict_MINSIZE : Int) then pyDictNew alloc
  else
    let log2 :=
      if minused > (usableFraction (2 ^ log2MaxPresize) : Int) then log2MaxPresize
      else estimateLog2Keysize minused.toNat
    match keysAlloc with
    | .error e => .error e
    | .ok () => newDict alloc (.combined (newKeysObject 1 log2 unicode)) 0 2

/-- `_PyDict_NewPresized` (:2336-2339): `dict_new_presized(minused, false)`, a table for keys of any
type. -/
def pyDictNewPresized315 (alloc : Py Nat) (keysAlloc : Py Unit) (minused : Int) : Py (PyDict K V) :=
  dictNewPresized315 alloc keysAlloc minused false

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `setitem_lock_held` (:2819-2825): `setitem_take2_lock_held` with new references to the key and
the value. -/
def setitemLockHeld (key : K) (value : V) : DM K V Unit := fun mp => dictSetItem P key value mp

/-- The store loop of `_PyDict_FromItems` (:2363-2374): each pair in turn, the first failure the
result (and the dict dropped). -/
def fromItemsLoop : List (K × V) → DM K V Unit
  | [] => fun d => (.ok (), d)
  | (k, v) :: rest => fun d =>
    match setitemLockHeld P k v d with
    | (.ok _, d') => fromItemsLoop rest d'
    | (.error e, d') => (.error e, d')

/-- `_PyDict_FromItems` (:2342-2377): `unicode` is whether every key is an exact `str` (the loop at
:2349-2355 stops at the first that is not), then `dict_new_presized(length, unicode)` (:2357-2360),
then the store loop. -/
def dictFromItems315 (alloc : Py Nat) (keysAlloc : Py Unit) (items : List (K × V)) :
    Py (PyDict K V) :=
  let unicode := items.all fun i => P.isStr i.1
  match dictNewPresized315 alloc keysAlloc items.length unicode with
  | .error e => .error e
  | .ok d =>
    match fromItemsLoop P items d with
    | (.ok _, d') => .ok d'
    | (.error e, _) => .error e

end

/-! ## Lemmas -/

theorem wf_newKeys [DecidableEq K] (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool) (id log2 : Nat)
    (u : Bool) (h : log2 < 64) : WF hf eqv isStr (newKeysObject id log2 u : Keys K V) where
  toChain := chain_new _ _ _
  hashes := by intro ix e h; simp [Keys.entry, newKeysObject] at h
  uniq := by intro i1 e1 i2 e2 h; simp [Keys.entry, newKeysObject] at h
  strs := by intro ix e _ h; simp [Keys.entry, newKeysObject] at h
  notSplit := by cases u <;> simp [newKeysObject]
  load := by simp [Keys.filled, newKeysObject, List.countP_replicate, DKIX_EMPTY, Keys.size]
  nent := by simp [newKeysObject, Keys.nentries, Keys.size]
  usableNN := by simp [newKeysObject]
  small := by simpa [newKeysObject] using h

theorem dictInv_newKeys [DecidableEq K] (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool) (id id2 n log2 : Nat)
    (u : Bool) (h : log2 < 64) :
    DictInv hf eqv isStr
      ({ ident := id, used := 0, body := .combined (newKeysObject id2 log2 u), nextId := n } :
        PyDict K V) :=
  ⟨⟨_, rfl, wf_newKeys hf eqv isStr id2 log2 u h, by simp [liveEntries, newKeysObject]⟩⟩

theorem fromItemsLoop_spec [DecidableEq K] {P : Proto K (PyDict K V)} {hf : K → Int}
    {eqv : K → K → Bool} (H : Honest P hf eqv) :
    ∀ (items : List (K × V)) (d : PyDict K V), DictInv hf eqv P.isStr d →
      (∃ s, fromItemsLoop P items d = (.error memoryError, s)) ∨
      ∃ d', fromItemsLoop P items d = (.ok (), d') ∧ DictInv hf eqv P.isStr d' ∧
        dictAssoc d' = items.foldl (fun l p => assocSet eqv l p.1 p.2) (dictAssoc d)
  | [], d, hd => Or.inr ⟨d, rfl, hd, rfl⟩
  | (k, v) :: rest, d, hd => by
    rcases dictSetItem_spec H d hd k v with ⟨_, he⟩ | ⟨d1, h1, hd1, ha1⟩
    · left
      exact ⟨d, by simp [fromItemsLoop, setitemLockHeld, he]⟩
    · rcases fromItemsLoop_spec H rest d1 hd1 with ⟨s, hs⟩ | ⟨d2, h2, hd2, ha2⟩
      · left
        exact ⟨s, by simp [fromItemsLoop, setitemLockHeld, h1, hs]⟩
      · right
        refine ⟨d2, by simp [fromItemsLoop, setitemLockHeld, h1, h2], hd2, ?_⟩
        rw [ha2, ha1]
        rfl

/-! ## The properties -/

/-- The constructors, for every allocation outcome. Each of `new_dict`, `new_dict_untracked` and
`new_frozendict_untracked` fails exactly when the allocation does, with its exception; otherwise the
object holds the keys, values and `ma_used` it was given, a dict not frozen and a frozendict frozen
with `ma_hash` -1. `PyDict_New()` and `dict.__new__` (`dict_new`, `dict_new_untracked`) fail with the
allocation, and otherwise give a well-formed empty dict, not frozen: `Py_EMPTY_KEYS`, no items.
`dict_new_presized(minused, unicode)` is `PyDict_New()` for `minused <= 5`; above that it fails with
the keys allocation or the object allocation, and otherwise is a well-formed empty dict whose table
has `2**17` slots when `minused` exceeds `USABLE_FRACTION(2**17)`, and otherwise room for `minused`
items (`USABLE_FRACTION` of its size is at least `minused`) in the smallest such table of at least 8
slots, unicode exactly when asked. Checked on 3.15.2: `ctypes.pythonapi._PyDict_NewPresized(n)` is `{}`
with `sys.getsizeof` 64 for `n <= 5`, 352 for 6 to 10 (16 slots), and for `n = 10**9` the size of
a `2**17`-slot table. -/
def NewDictBody : Prop :=
  ∀ (K V : Type) [DecidableEq K] (alloc : Py Nat) (body : Body K V) (used nextId : Nat),
    (∀ e, alloc = .error e →
      newDict alloc body used nextId = .error e ∧ newDictUntracked alloc body used nextId = .error e ∧
      newFrozendictUntracked alloc body used nextId = .error e ∧
      (pyDictNew alloc : Py (PyDict K V)) = .error e ∧ (dictNew315 alloc : Py (PyDict K V)) = .error e) ∧
    (∀ id, alloc = .ok id →
      newDict alloc body used nextId = .ok { ident := id, used, body, nextId } ∧
      newDictUntracked alloc body used nextId = .ok { ident := id, used, body, nextId } ∧
      newFrozendictUntracked alloc body used nextId =
        .ok { ident := id, used, body, nextId, frozen := true, fhash := -1 } ∧
      ∀ (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool),
        (∀ d : PyDict K V, pyDictNew alloc = .ok d ∨ dictNew315 alloc = .ok d →
          d.ident = id ∧ d.frozen = false ∧ d.body.isEmptyKeys = true ∧ DictInv hf eqv isStr d ∧
            dictAssoc d = [])) ∧
    (∀ (keysAlloc : Py Unit) (minused : Int) (unicode : Bool),
      (minused ≤ 5 → (dictNewPresized315 alloc keysAlloc minused unicode : Py (PyDict K V)) =
        pyDictNew alloc) ∧
      (5 < minused →
        (∀ e, keysAlloc = .error e →
          (dictNewPresized315 alloc keysAlloc minused unicode : Py (PyDict K V)) = .error e) ∧
        (∀ e, keysAlloc = .ok () → alloc = .error e →
          (dictNewPresized315 alloc keysAlloc minused unicode : Py (PyDict K V)) = .error e) ∧
        (∀ id, keysAlloc = .ok () → alloc = .ok id → ∃ k : Keys K V,
          dictNewPresized315 alloc keysAlloc minused unicode =
            .ok { ident := id, used := 0, body := .combined k, nextId := 2 } ∧
          (∀ (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool),
            DictInv hf eqv isStr ({ ident := id, used := 0, body := .combined k, nextId := 2 } :
              PyDict K V)) ∧
          k.entries = [] ∧ (k.kind = .unicode ↔ unicode = true) ∧
          (minused > 87381 → k.log2Size = 17) ∧
          (minused ≤ 87381 → minused ≤ k.usable ∧ 3 ≤ k.log2Size ∧
            (3 < k.log2Size → usableFraction (2 ^ (k.log2Size - 1)) < minused)))))

theorem newDictBody_proven : NewDictBody := by
  intro K V _ alloc body used nextId
  refine ⟨fun e he => ?_, fun id hid => ?_, fun keysAlloc minused unicode => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · subst he
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · subst hid
    refine ⟨rfl, rfl, rfl, fun hf eqv isStr d hd => ?_⟩
    have : d = ({ ident := id, used := 0, body := .combined emptyKeys, nextId := 1 } : PyDict K V) ∨
        d = ({ ident := id, used := 0, body := .combined emptyKeys } : PyDict K V) := by
      rcases hd with h | h
      · left
        simp only [pyDictNew, newDict, newDictImpl, Bool.false_eq_true, ite_false,
          Except.ok.injEq] at h
        exact h.symm
      · right
        simp only [dictNew315, dictNewUntracked315, anydictNewUntracked, Except.ok.injEq] at h
        exact h.symm
    rcases this with rfl | rfl
    · exact ⟨rfl, rfl, rfl, dictInv_new hf eqv isStr id 1, by simp [dictAssoc, Keys.items,
        liveEntries, emptyKeys]⟩
    · exact ⟨rfl, rfl, rfl, dictInv_new hf eqv isStr id 1, by simp [dictAssoc, Keys.items,
        liveEntries, emptyKeys]⟩
  · have : minused ≤ (usableFraction PyDict_MINSIZE : Int) := by
      simp [usableFraction, PyDict_MINSIZE]; omega
    simp [dictNewPresized315, this]
  · have hn : ¬ minused ≤ (usableFraction PyDict_MINSIZE : Int) := by
      simp [usableFraction, PyDict_MINSIZE]; omega
    have hU : (usableFraction (2 ^ log2MaxPresize) : Int) = 87381 := by
      simp [usableFraction, log2MaxPresize]
    refine ⟨fun e he => ?_, fun e hk he => ?_, fun id hk hid => ?_⟩
    · simp [dictNewPresized315, hn, he]
    · simp [dictNewPresized315, hn, hk, newDict, newDictImpl, he]
    · let log2 := if minused > (usableFraction (2 ^ log2MaxPresize) : Int) then log2MaxPresize
        else estimateLog2Keysize minused.toNat
      have hlog : log2 < 64 := by
        simp only [log2]
        split
        · simp [log2MaxPresize]
        · rename_i hle
          rw [hU] at hle
          have hs := estimateSmallest_proven minused.toNat
          simp only at hs
          obtain ⟨_, h3, h4, h5⟩ := hs
          refine Nat.lt_of_not_le fun hc => ?_
          have h63 : 3 < estimateLog2Keysize minused.toNat := by omega
          have := h5 h63
          have hp : 2 ^ 63 ≤ 2 ^ (estimateLog2Keysize minused.toNat - 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          simp only [usableFraction, Nat.shiftLeft_eq] at this
          omega
      refine ⟨newKeysObject 1 log2 unicode, ?_, fun hf eqv isStr =>
        dictInv_newKeys hf eqv isStr id 1 2 log2 unicode hlog, rfl, ?_, fun hb => ?_, fun hb => ?_⟩
      · simp [dictNewPresized315, hn, hk, newDict, newDictImpl, hid, log2]
      · cases unicode <;> simp [newKeysObject]
      · have : minused > (usableFraction (2 ^ log2MaxPresize) : Int) := by rw [hU]; exact hb
        simp only [newKeysObject, log2, if_pos this]
        rfl
      · have : ¬ minused > (usableFraction (2 ^ log2MaxPresize) : Int) := by rw [hU]; omega
        have hs := estimateSmallest_proven minused.toNat
        simp only at hs
        obtain ⟨_, h3, h4, h5⟩ := hs
        simp only [newKeysObject, log2, this, ite_false]
        refine ⟨by omega, h3, fun h => by have := h5 h; omega⟩

/-- `dict.__new__(type, *args, **kwds)`, for every type and every allocation outcome:
`dict_new_untracked(type)` and `dict_new(type, args, kwds)` fail exactly when
`_PyType_AllocNoTrack(type, 0)` does, with its exception; otherwise the object is an instance of
`type` itself (a subclass `Sub` gives a `Sub`, not an exact dict) that is a well-formed empty dict,
not frozen, on `Py_EMPTY_KEYS`. The arguments are ignored: any `args` and `kwds` give the same
object. On `PyDict_Type` this is `dictNew315`, the allocation `dict_vectorcall` makes. Checked on
3.15.2: `type(dict.__new__(Sub, [(1, 2)], a=3)) is Sub` and the object is `{}` (`Sub.__init__` is
not run); `dict.__new__(dict, 5)` is `{}`. -/
def DictNewTypedSpec : Prop :=
  ∀ (K V T A B : Type) [DecidableEq K] (allocNoTrack : T → Py Nat) (type : T),
    (∀ e, allocNoTrack type = .error e →
      (dictNewUntrackedT allocNoTrack type : Py (DictInst T K V)) = .error e ∧
      ∀ (a : A) (b : B), (dictNewT allocNoTrack type a b : Py (DictInst T K V)) = .error e) ∧
    (∀ id, allocNoTrack type = .ok id →
      (dictNewUntrackedT allocNoTrack type : Py (DictInst T K V)) =
        .ok { tp := type, d := { ident := id, used := 0, body := .combined emptyKeys } } ∧
      (∀ (a : A) (b : B), (dictNewT allocNoTrack type a b : Py (DictInst T K V)) =
        .ok { tp := type, d := { ident := id, used := 0, body := .combined emptyKeys } }) ∧
      ∀ (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool),
        DictInv hf eqv isStr ({ ident := id, used := 0, body := .combined emptyKeys } : PyDict K V) ∧
        dictAssoc ({ ident := id, used := 0, body := .combined emptyKeys } : PyDict K V) = []) ∧
    (∀ (a a' : A) (b b' : B),
      (dictNewT allocNoTrack type a b : Py (DictInst T K V)) = dictNewT allocNoTrack type a' b') ∧
    (dictNew315 (allocNoTrack type) : Py (PyDict K V)) =
      (dictNewT allocNoTrack type () () : Py (DictInst T K V)).map DictInst.d

theorem dictNewTypedSpec_proven : DictNewTypedSpec := by
  intro K V T A B _ allocNoTrack type
  refine ⟨fun e he => ⟨?_, fun a b => ?_⟩, fun id hid => ⟨?_, fun a b => ?_, fun hf eqv isStr => ?_⟩,
    fun a a' b b' => rfl, ?_⟩
  · simp [dictNewUntrackedT, anydictNewUntrackedT, he]
  · simp [dictNewT, dictNewUntrackedT, anydictNewUntrackedT, he]
  · simp [dictNewUntrackedT, anydictNewUntrackedT, hid]
  · simp [dictNewT, dictNewUntrackedT, anydictNewUntrackedT, hid]
  · exact ⟨dictInv_new hf eqv isStr id 1, by simp [dictAssoc, Keys.items, liveEntries, emptyKeys]⟩
  · cases h : allocNoTrack type <;>
      simp [dictNew315, dictNewUntracked315, anydictNewUntracked, dictNewT, dictNewUntrackedT,
        anydictNewUntrackedT, h, Except.map]

/-- `_PyDict_NewPresized(minused)`, for every allocation outcome: `dict_new_presized` with `unicode`
false. Up to 5 items (`USABLE_FRACTION(8)`, a negative count included) it is `PyDict_New()`; above
that it fails with the keys allocation, then with the object's, and otherwise is the empty dict on a
new keys object of kind `DICT_KEYS_GENERAL` (never a unicode table, whatever keys will be stored)
of `2**17` slots when `minused > 87381` (`USABLE_FRACTION(2**17)`) and otherwise
`estimate_log2_keysize(minused)`, well formed, with room for `minused` items when
`minused <= 87381`. Checked on 3.15.2: `sys.getsizeof(ctypes.pythonapi._PyDict_NewPresized(6))` is
352, the size of a 16-slot general table (a unicode one is smaller); the difftest compares
`__sizeof__` of the result for counts at every boundary. -/
def NewPresizedSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (alloc : Py Nat) (keysAlloc : Py Unit) (minused : Int),
    (minused ≤ 5 → (pyDictNewPresized315 alloc keysAlloc minused : Py (PyDict K V)) = pyDictNew alloc) ∧
    (5 < minused →
      (∀ e, keysAlloc = .error e →
        (pyDictNewPresized315 alloc keysAlloc minused : Py (PyDict K V)) = .error e) ∧
      (∀ e, keysAlloc = .ok () → alloc = .error e →
        (pyDictNewPresized315 alloc keysAlloc minused : Py (PyDict K V)) = .error e) ∧
      (∀ id, keysAlloc = .ok () → alloc = .ok id →
        let log2 := if minused > 87381 then 17 else estimateLog2Keysize minused.toNat
        let k : Keys K V := newKeysObject 1 log2 false
        let d : PyDict K V := { ident := id, used := 0, body := .combined k, nextId := 2 }
        pyDictNewPresized315 alloc keysAlloc minused = .ok d ∧ k.kind = .general ∧
        (∀ (hf : K → Int) (eqv : K → K → Bool) (isStr : K → Bool), DictInv hf eqv isStr d) ∧
        (minused ≤ 87381 → minused ≤ k.usable)))

theorem newPresizedSpec_proven : NewPresizedSpec := by
  intro K V _ alloc keysAlloc minused
  have nb := (newDictBody_proven K V alloc (.combined emptyKeys) 0 1).2.2 keysAlloc minused false
  refine ⟨fun hm => nb.1 hm, fun hm => ⟨fun e he => (nb.2 hm).1 e he,
    fun e hk he => (nb.2 hm).2.1 e hk he, fun id hk hid => ?_⟩⟩
  have hU : (usableFraction (2 ^ log2MaxPresize) : Int) = 87381 := by
    simp [usableFraction, log2MaxPresize]
  have hn : ¬ minused ≤ (usableFraction PyDict_MINSIZE : Int) := by
    simp [usableFraction, PyDict_MINSIZE]; omega
  have heq : pyDictNewPresized315 alloc keysAlloc minused =
      .ok ({ ident := id, used := 0, body := .combined (newKeysObject 1
        (if minused > 87381 then 17 else estimateLog2Keysize minused.toNat) false), nextId := 2 } :
        PyDict K V) := by
    simp only [pyDictNewPresized315, dictNewPresized315, hn, ite_false, hk, newDict,
      newDictImpl, hid, Bool.false_eq_true]
    rw [hU]
    rfl
  obtain ⟨k, h1, h2, -, -, -, h5⟩ := (nb.2 hm).2.2 id hk hid
  have hk' : k = newKeysObject 1 (if minused > 87381 then 17 else estimateLog2Keysize minused.toNat)
      false := by
    have := h1.symm.trans heq
    simp only [Except.ok.injEq, PyDict.mk.injEq, Body.combined.injEq, true_and, and_true] at this
    exact this
  subst hk'
  dsimp only
  refine ⟨heq, by simp [newKeysObject], h2, fun hle => (h5 hle).1⟩

/-- `{k0: v0, k1: v1, ...}` (`BUILD_MAP`, through `_PyDict_FromItems`), for every key protocol: the
allocation's failure is the result before any key is hashed; otherwise the pairs are stored in order
by `setitem_lock_held` into a dict presized for their number, unicode when every key is an exact
`str`, and the first failing store (a `__hash__` or `__eq__` that raises, `MemoryError`) is the
result, the dict dropped. For an honest protocol, the display is the empty dict updated by each pair
in turn, a later pair of an equal key replacing the value in the first key's place (the list
`foldl assocSet []`), well formed, or `MemoryError`. Checked on 3.15.2: `{1: 'a', 1.0: 'b', True:
'c'}` is `{1: 'c'}`; a display whose second key is a list raises `TypeError: cannot use 'list' as a
dict key (unhashable type: 'list')` after the first key's `__hash__` ran. -/
def FromItemsSpec : Prop :=
  ∀ (K V : Type) [DecidableEq K] (P : Proto K (PyDict K V)) (alloc : Py Nat) (keysAlloc : Py Unit)
    (items : List (K × V)),
    let unicode := items.all fun i => P.isStr i.1
    (∀ e, (dictNewPresized315 alloc keysAlloc items.length unicode : Py (PyDict K V)) = .error e →
      dictFromItems315 P alloc keysAlloc items = .error e) ∧
    (∀ d, dictNewPresized315 alloc keysAlloc items.length unicode = .ok d →
      (∀ e s, fromItemsLoop P items d = (.error e, s) → dictFromItems315 P alloc keysAlloc items = .error e) ∧
      (∀ d', fromItemsLoop P items d = (.ok (), d') → dictFromItems315 P alloc keysAlloc items = .ok d')) ∧
    (∀ k v rest d, fromItemsLoop P ((k, v) :: rest) d =
      match dictSetItem P k v d with
      | (.ok _, d') => fromItemsLoop P rest d'
      | (.error e, d') => (.error e, d')) ∧
    (∀ hf eqv, Honest P hf eqv → ∀ id, alloc = .ok id → keysAlloc = .ok () →
      dictFromItems315 P alloc keysAlloc items = .error memoryError ∨
      ∃ d, dictFromItems315 P alloc keysAlloc items = .ok d ∧ DictInv hf eqv P.isStr d ∧
        dictAssoc d = items.foldl (fun l p => assocSet eqv l p.1 p.2) [])

theorem fromItemsSpec_proven : FromItemsSpec := by
  intro K V _ P alloc keysAlloc items
  dsimp only
  refine ⟨fun e he => by simp [dictFromItems315, he], fun d hd => ⟨fun e s hl => ?_,
    fun d' hl => ?_⟩, fun k v rest d => rfl, fun hf eqv H id hid hk => ?_⟩
  · simp [dictFromItems315, hd, hl]
  · simp [dictFromItems315, hd, hl]
  · have nb := newDictBody_proven K V alloc (.combined emptyKeys) 0 1
    have hstart : ∃ d0 : PyDict K V, dictNewPresized315 alloc keysAlloc items.length
        (items.all fun i => P.isStr i.1) = .ok d0 ∧ DictInv hf eqv P.isStr d0 ∧ dictAssoc d0 = [] := by
      by_cases hm : (items.length : Int) ≤ 5
      · rw [(nb.2.2 keysAlloc items.length _).1 hm]
        have hnew : (pyDictNew alloc : Py (PyDict K V)) =
            .ok { ident := id, used := 0, body := .combined emptyKeys, nextId := 1 } := by
          simp [pyDictNew, newDict, newDictImpl, hid]
        refine ⟨_, hnew, ?_⟩
        have := (nb.2.1 id hid).2.2.2 hf eqv P.isStr
          ({ ident := id, used := 0, body := .combined emptyKeys, nextId := 1 } : PyDict K V)
          (Or.inl hnew)
        exact ⟨this.2.2.2.1, this.2.2.2.2⟩
      · obtain ⟨k, h1, h2, h3, -⟩ := ((nb.2.2 keysAlloc items.length
          (items.all fun i => P.isStr i.1)).2 (by omega)).2.2 id hk hid
        refine ⟨_, h1, h2 hf eqv P.isStr, by simp [dictAssoc, Keys.items, liveEntries, h3]⟩
    obtain ⟨d0, h0, hd0, ha0⟩ := hstart
    rcases fromItemsLoop_spec H items d0 hd0 with ⟨s, hs⟩ | ⟨d', h1, hd', ha'⟩
    · left
      simp [dictFromItems315, h0, hs]
    · right
      refine ⟨d', by simp [dictFromItems315, h0, h1], hd', by rw [ha', ha0]⟩

end PyLean.DictSet
