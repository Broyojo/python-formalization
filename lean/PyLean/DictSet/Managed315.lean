import PyLean.DictSet.Managed
import PyLean.DictSet.NewDict315
import PyLean.DictSet.KeysLookup315

/-!
Instance dictionaries in CPython 3.15.2 (`Objects/dictobject.c`, GIL build), with every allocation
outcome and error return: `clone_combined_dict_keys` (:987-1050), `_PyDict_NewKeysForClass`
(:7231-7259), `_PyObject_InitInlineValues` (:7261-7295), `make_dict_from_instance_attributes`
(:7297-7311), `_PyObject_MaterializeManagedDict_LockHeld` (:7313-7332),
`_PyObject_MaterializeManagedDict` (:7334-7358), `_PyDict_SetItem_LockHeld` (:7360-7388),
`store_instance_attr_lock_held` (:7390-7489), `store_instance_attr_dict` (:7491-7505),
`_PyObject_StoreInstanceAttribute` (:7507-7555), `_PyObject_TryGetInstanceAttribute` (:7589-7667),
`_PyObject_IsInstanceDictEmpty` (:7669-7701), `clear_inline_values` (:7728-7737),
`set_dict_inline_values` (:7739-7750), `_PyObject_SetManagedDict` (:7827-7907),
`detach_dict_from_object` (:7909-7939), `PyObject_ClearManagedDict` (:7942-7984),
`_PyDict_DetachFromObject` (:7986-7992), `ensure_managed_dict` (:7994-8024),
`ensure_nonmanaged_dict` (:8026-8055), `PyObject_GenericGetDict` (:8057-8074) and
`_PyObjectDict_SetItem` (:8076-8094).

The state is `ObjSt` of `Managed.lean`: the class's cached keys (`CACHED_KEYS(tp)`), the instance's
inline values and `_PyObject_ManagedDictPointer(obj)->dict`, and the identity the next dict object
gets. A dict whose `ma_values` is the instance's inline array holds them in its own `Body.split`,
`embedded = true`; `Inst.values` is the inline array as C sees it.

Allocations are parameters: `alloc : Py Unit` is `PyObject_GC_New` for a dict object (its failure is
the `MemoryError` it set), `malloc` is `PyMem_Malloc` as in `newValues315`. Scope: the GIL build
(the `Py_GIL_DISABLED` branches are not this build), reference counts, and the free list are not
modelled; `_PyDict_NotifyEvent` in the inline store sends an event only to watchers registered
through the C API (`Watch315.lean`), whose callbacks are not run here.
-/

namespace PyLean.DictSet

open PyLean

variable {K V : Type}

/-! ## Allocation helpers -/

/-- A dict object for the instance: `PyObject_GC_New` (`alloc`), whose address is the next identity. -/
def allocId (alloc : Py Unit) (id : Nat) : Py Nat :=
  match alloc with
  | .error e => .error e
  | .ok () => .ok id

/-- `copy_values` (:4414-4430): `new_values(values->capacity)` (NULL is the answer), then `size`, the
insertion order and every slot copied; the copy is not embedded (`new_values` set that). -/
def copyValues315 (malloc : Nat → Option (RawValuesBlock V)) (v : Values V) : Option (Values V) :=
  match newValues315 malloc v.capacity with
  | none => none
  | some nv => some { nv with order := v.order, values := v.values }

/-- `new_dict_with_shared_keys` (:970-984): `new_values(shared_keys_usable_size(keys))`, NULL raising
`MemoryError`; every slot set to NULL; then `new_dict(keys, values, 0, 1)`, which frees the values if
the object cannot be allocated. -/
def newDictWithSharedKeys315 (malloc : Nat → Option (RawValuesBlock V)) (alloc : Py Unit) (id : Nat)
    (keys : Keys K Unit) : Py (PyDict K V) :=
  let size := sharedKeysUsableSize keys
  match newValues315 malloc size with
  | none => .error memoryError
  | some values =>
    let values := { values with values := values.values.map fun _ => none }
    newDict (allocId alloc id) (.split keys values) 0 2

/-! ## `clone_combined_dict_keys` -/

/-- `clone_combined_dict_keys` (:987-1050): `PyMem_Malloc(_PyDict_KeysSize(orig->ma_keys))`, NULL
raising `MemoryError` (:998-1003); then a `memcpy` of the keys object (:1005) and `dk_version = 0`
(:1009); the loop at :1029-1037 only takes references. `id` is the new keys object's identity. -/
def cloneCombinedDictKeys315 (malloc : Nat → Bool) (id : Nat) (k : Keys K V) : Py (Keys K V) :=
  let keysSize := k.bytes
  if !malloc keysSize then .error memoryError
  else .ok { k with ident := id, version := 0 }

/-! ## The class's shared keys and a new instance -/

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- The empty shared keys `_PyDict_NewKeysForClass` makes (:7234-7243): `new_keys_object(6, 1)`,
`dk_usable = SHARED_KEYS_MAX_SIZE`, `dk_kind = DICT_KEYS_SPLIT`. -/
def newClassKeys0 : Keys K Unit :=
  { (newKeysObject 1 NEXT_LOG2_SHARED_KEYS_MAX_SIZE true : Keys K Unit) with
    usable := SHARED_KEYS_MAX_SIZE, kind := .split }

/-- The loop of `_PyDict_NewKeysForClass` (:7247-7255) over the `__static_attributes__` tuple, on
`keys` (`none` is NULL). An attribute that is an exact `str` with its hash cached
(`unicode_get_hash(key) != -1`; `cached`) goes to `insert_split_key`, and `DKIX_EMPTY` (full) ends
the loop. With NULL keys, `insert_split_key` reads through NULL (`unicodekeys_lookup_unicode`,
:1926): `crash`. -/
def newKeysForClassLoop (cached : K → Option Int) : List K → Option (Keys K Unit) → Py (Option (Keys K Unit))
  | [], keys => .ok keys
  | key :: rest, keys =>
    if P.isStr key then
      match cached key with
      | some hash =>
        match keys with
        | none => .error (crash "insert_split_key(NULL)")
        | some k =>
          match insertSplitKey P k key hash with
          | .error e => .error e
          | .ok (ix, k') =>
            if ix == DKIX_EMPTY then .ok (some k') else newKeysForClassLoop cached rest (some k')
      | none => newKeysForClassLoop cached rest keys
    else newKeysForClassLoop cached rest keys

/-- `_PyDict_NewKeysForClass` (:7231-7259). `keysAlloc` is whether `new_keys_object` succeeds; on
failure the error is cleared (`PyErr_Clear`) and `keys` is NULL (:7235-7237). `attrs` is the tuple
`PyDict_GetItem(tp_dict, "__static_attributes__")` gives when there is a `tp_dict`, the item is
present and `PyTuple_Check` holds; `none` covers the other three cases, which skip the loop. The
answer is the keys, `none` being NULL with no exception set. -/
def dictNewKeysForClass315 (keysAlloc : Bool) (cached : K → Option Int) (attrs : Option (List K)) :
    Py (Option (Keys K Unit)) :=
  let keys : Option (Keys K Unit) := if keysAlloc then some (newClassKeys0 (K := K)) else none
  match attrs with
  | none => .ok keys
  | some items => newKeysForClassLoop P cached items keys

end

/-- `_PyObject_InitInlineValues` (:7261-7295), GIL branch (:7280-7282): the shared keys give up one
usable slot while more than one is left; the inline array gets `capacity = (uint8_t)size` for
`size = shared_keys_usable_size(keys)` (asserted below 256), `size = 0`, `embedded = 1`, `valid = 1`,
the `size` slots NULL; and the managed dict pointer is NULL. The answer is the keys afterwards and
the instance. -/
def initInlineValues315 (keys : Keys K Unit) : Keys K Unit × Inst K V :=
  let keys' := if keys.usable > 1 then { keys with usable := keys.usable - 1 } else keys
  let size := sharedKeysUsableSize keys'
  (keys', { inlineV := { values := List.replicate (size % 256) none, order := [], embedded := true,
                          valid := true }
            dict := none })

/-! ## Materializing `__dict__` -/

/-- `make_dict_from_instance_attributes` (:7297-7311): count the non-NULL slots `values[i]` for
`i < shared_keys_usable_size(keys)` (:7300-7306), then `new_dict(keys, values, used, 0)` (:7308), whose
values are the instance's own (no copy). -/
def makeDictFromInstanceAttributes315 (alloc : Py Unit) (id : Nat) (keys : Keys K Unit)
    (values : Values V) : Py (PyDict K V) :=
  let size := sharedKeysUsableSize keys
  let used := ((List.range size).filter fun i => (values.get i).isSome).length
  newDict (allocId alloc id) (.split keys values) used 2

/-- Store `dict` (NULL on failure) in the managed dict pointer, the identity used on success. -/
def publishDict (r : Py (PyDict K V)) : IM K V (PyDict K V) := fun s =>
  match r with
  | .ok d => (.ok d, { s with inst := { s.inst with dict := some d }, nextDict := s.nextDict + 1 })
  | .error e => (.error e, { s with inst := { s.inst with dict := none } })

/-- `_PyObject_MaterializeManagedDict_LockHeld` (:7313-7332): from the inline values while they are
valid, else `PyDict_New()`; the result, NULL included, is stored in the managed dict pointer. -/
def materializeManagedDictLockHeld315 (alloc : Py Unit) : IM K V (PyDict K V) := fun s =>
  let values := s.inst.values
  let r : Py (PyDict K V) :=
    if values.valid then makeDictFromInstanceAttributes315 alloc s.nextDict s.keys values
    else pyDictNew (allocId alloc s.nextDict)
  publishDict r s

/-- `_PyObject_MaterializeManagedDict` (:7334-7358), GIL build: the dict already there, else the
lock-held materialization. -/
def materializeManagedDict315 (alloc : Py Unit) : IM K V (PyDict K V) := fun s =>
  match s.inst.dict with
  | some d => (.ok d, s)
  | none => materializeManagedDictLockHeld315 alloc s

/-- `ensure_managed_dict` (:7994-8024), GIL build. `inl` is `Py_TPFLAGS_INLINE_VALUES` of the type.
With no dict: inline values that are valid are materialized; otherwise
`new_dict_with_shared_keys(CACHED_KEYS(tp))` is stored, NULL included. -/
def ensureManagedDict315 (inl : Bool) (malloc : Nat → Option (RawValuesBlock V)) (alloc : Py Unit) :
    IM K V (PyDict K V) := fun s =>
  match s.inst.dict with
  | some d => (.ok d, s)
  | none =>
    if inl && s.inst.values.valid then materializeManagedDict315 alloc s
    else publishDict (newDictWithSharedKeys315 malloc alloc s.nextDict s.keys) s

/-- `ensure_nonmanaged_dict` (:8026-8055), GIL build, on the `__dict__` slot `*dictptr` (`slot`): its
dict, or a new one stored there (NULL included): `new_dict_with_shared_keys(cached)` for a heap type
with cached keys (`cached`), else `PyDict_New()`. The answer and the slot afterwards. -/
def ensureNonmanagedDict315 (malloc : Nat → Option (RawValuesBlock V)) (alloc : Py Unit) (id : Nat)
    (cached : Option (Keys K Unit)) (slot : Option (PyDict K V)) :
    Py (PyDict K V) × Option (PyDict K V) :=
  match slot with
  | some d => (.ok d, some d)
  | none =>
    let r : Py (PyDict K V) :=
      match cached with
      | some k => newDictWithSharedKeys315 malloc alloc id k
      | none => pyDictNew (allocId alloc id)
    match r with
    | .ok d => (.ok d, some d)
    | .error e => (.error e, none)

/-- Where an object keeps `__dict__`, for `PyObject_GenericGetDict` and `_PyObject_IsInstanceDictEmpty`:
a managed dict (`Py_TPFLAGS_MANAGED_DICT`, with or without inline values), a `__dict__` slot at
`tp_dictoffset` (`_PyObject_ComputedDictPointer`), or none (`tp_dictoffset == 0`, so the pointer is
NULL). -/
inductive DictHome where
  | managed (inl : Bool)
  | slot
  | none
  deriving DecidableEq, Repr

/-- `PyObject_GenericGetDict` (:8057-8074): `ensure_managed_dict` for a type with a managed dict;
otherwise `AttributeError("This object has no __dict__")` when `_PyObject_ComputedDictPointer` is
NULL (`tp_dictoffset == 0`), else `ensure_nonmanaged_dict` on the slot, the new dict taking the next
identity. NULL passes through. The answer, the state and the slot afterwards. -/
def genericGetDict315 (home : DictHome) (malloc : Nat → Option (RawValuesBlock V)) (alloc : Py Unit)
    (cached : Option (Keys K Unit)) (s : ObjSt K V) (slot : Option (PyDict K V)) :
    Py (PyDict K V) × ObjSt K V × Option (PyDict K V) :=
  match home with
  | .managed inl =>
    match ensureManagedDict315 inl malloc alloc s with
    | (r, s') => (r, s', slot)
  | .none => (.error (attributeError "This object has no __dict__"), s, slot)
  | .slot =>
    match ensureNonmanagedDict315 malloc alloc s.nextDict cached slot with
    | (.ok d, slot') =>
      (.ok d, (if slot.isSome then s else { s with nextDict := s.nextDict + 1 }), slot')
    | (.error e, slot') => (.error e, s, slot')

/-! ## Storing attributes -/

/-- The inline array after the store of :7469-7487: the slot written (`values->values[ix] = value`);
a value into a NULL slot appended to the insertion order (`_PyDictValues_AddToInsertionOrder`); a
deletion removed from it (`delete_index_from_values`). -/
def storedValues (values : Values V) (ix : Nat) (old value : Option V) : Values V :=
  let v1 := values.set ix value
  match old with
  | none => v1.addToOrder ix
  | some _ => match value with
    | none => v1.deleteIndex ix
    | some _ => v1

/-- The attached dict's `ma_used` after the store (`STORE_USED`, :7471-7484): one more for a value
into a NULL slot, one less for a deletion. -/
def usedAfter (old value : Option V) (used : Nat) : Nat :=
  match old with
  | none => used + 1
  | some _ => match value with
    | none => used - 1
    | some _ => used

/-- The instance with inline array `v2`, which an attached dict on a split table (the inline dict,
`dict->ma_values == values`, asserted at :7477, :7483) shares, its `ma_used` updated by `du`. -/
def Inst.withValues (i : Inst K V) (v2 : Values V) (du : Nat → Nat) : Inst K V :=
  { i with inlineV := v2, dict := i.dict.map fun d =>
      match d.body with
      | .split k _ => { d with body := .split k v2, used := du d.used }
      | .combined _ => d }

section
variable [DecidableEq K] (P : Proto K (PyDict K V))

/-- `_PyDict_SetItem_LockHeld` (:7360-7388). `isAny` is `PyAnyDict_Check(dict)`, `dict.frozen`
`PyFrozenDict_Check`; `PyDict_Check` is both, the first test. `value = none` deletes: hash
(`_PyObject_HashFast`, a failure reworded by `dict_unhashable_type`), then
`_PyDict_DelItem_KnownHash_LockHeld`; a value is stored by `setitem_lock_held`. -/
def dictSetItemLockHeld315 (isAny : Bool) (name : K) (value : Option V) : DM K V Unit := fun mp =>
  if !(isAny && !mp.frozen) then
    if isAny && mp.frozen then
      match value with
      | none => (.error (frozendictNoSupport "deletion"), mp)
      | some _ => (.error (frozendictNoSupport "assignment"), mp)
    else (.error badInternalCallT, mp)
  else
    match value with
    | none =>
      match hashKey P name mp with
      | (.error e, mp') => (.error e, mp')
      | (.ok hash, mp') => dictDelItemKnownHashChecked P true name hash mp'
    | some v => setitemLockHeld P name v mp

/-- The longest prefix of `l` whose UTF-8 encoding fits in `n` bytes. -/
def cutUtf8 : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs => if c.utf8Size ≤ n then c :: cutUtf8 (n - c.utf8Size) cs else []

/-- `'%.100s'` of a `tp_name` in `PyErr_Format`: `unicode_fromformat_write_utf8`
(Objects/unicodeobject.c:2623-2661) reads at most 100 bytes and drops a UTF-8 sequence cut at byte
100, so the name shown is the longest prefix of whole characters whose UTF-8 fits in 100 bytes
(`tp_name` has no NUL or surrogate). On 3.15.2, `del C().x` (inline values, no `x`) for a plain class
named `'é'*60` (120 bytes) names `'é'*50`, and one named `'A'*99+'é'` names `'A'*99`. -/
def tpName100 (ty : String) : String := String.ofList (cutUtf8 100 ty.toList)

theorem tpName100_bytes :
    tpName100 "éééééééééééééééééééééééééééééééééééééééééééééééééééééééééééé" = "éééééééééééééééééééééééééééééééééééééééééééééééééé" ∧ tpName100 "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAé" = "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" := by
  constructor <;> decide +kernel

/-- The `AttributeError` of :7454-7459: `"'%.100s' object has no attribute '%U'"`, the type name cut
to 100 UTF-8 bytes (`tpName100`); `'%U'` of the exact `str` name is its `repr` for a name with no quote or
backslash (`KeyOps` has no other text of a key). `_PyObject_SetAttributeErrorContext` then sets the
exception's `name` and `obj` (`Objects/object.c:1283-1308`): it is a fresh `AttributeError` with
neither set, and storing a member cannot fail, so the exception is this one; `PyExc` has no fields
for them. -/
def noAttrError (tpName : String) (name : K) : PyExc :=
  attributeError s!"'{tpName100 tpName}' object has no attribute {P.reprStr name}"

/-- The tail of `store_instance_attr_lock_held` (:7453-7488), when the name has index `ix` in the
shared keys. `values` is the inline array, the attached dict's own when it is the inline one.
Deleting a NULL slot is `AttributeError`; otherwise the slot is written, a value into a NULL slot is
added to the insertion order and counted in the dict's `ma_used`, and a deletion is removed from the
order and uncounted. -/
def storeAtIndex315 (tpName : String) (name : K) (value : Option V) (ix : Nat) : IM K V Unit := fun s =>
  let values := s.inst.values
  let old := values.get ix
  match old, value with
  | none, none => (.error (noAttrError P tpName name), s)
  | _, _ =>
    (.ok (), { s with inst := s.inst.withValues (storedValues values ix old value) (usedAfter old value) })

/-- `store_instance_attr_lock_held` (:7390-7489), GIL build. An exact `str` name is hashed
(`unicode_get_hash`, else `PyUnicode_Type.tp_hash`, which cannot fail: `hashUnicodeKey`) and put in
the shared keys (`insert_split_key`, which may add it); any other name, or full keys, gives
`DKIX_EMPTY`. Then with `DKIX_EMPTY`: with no dict, one is made from the inline values but published
only if `_PyDict_SetItem_LockHeld` on it succeeds (:7432-7444, its failure or the allocation's being
the answer); with a dict, the store goes to it. Otherwise the slot at the index. The unpublished dict
of a failed store is dropped with whatever the store did to it: no reference to it exists for a
`__hash__` or `__eq__` to reach, and a failing `_PyDict_SetItem_LockHeld` fails before it writes a
value. Scope: the name's `__hash__` and `__eq__` (`P`) may raise, but act on that dict only; a
callback that re-enters the instance itself (for example materializing `obj.__dict__` before :7442
publishes this dict) is not expressible here (open entry `dict-store-instance-attr-reentry`). -/
def storeInstanceAttr315 (cached : K → Option Int) (alloc : Py Unit) (tpName : String) (name : K)
    (value : Option V) : IM K V Unit := fun s =>
  let r : Py (Int × ObjSt K V) :=
    if P.isStr name then
      match hashUnicodeKey P (cached name) name with
      | .error e => .error e
      | .ok hash =>
        match insertSplitKey P s.keys name hash with
        | .error e => .error e
        | .ok (ix, keys') => .ok (ix, { s with keys := keys' })
    else .ok (DKIX_EMPTY, s)
  match r with
  | .error e => (.error e, s)
  | .ok (ix, s) =>
    if ix == DKIX_EMPTY then
      match s.inst.dict with
      | none =>
        match makeDictFromInstanceAttributes315 alloc s.nextDict s.keys s.inst.values with
        | .error e => (.error e, s)
        | .ok d =>
          match dictSetItemLockHeld315 P true name value d with
          | (.error e, _) => (.error e, s)
          | (.ok (), d') => (.ok (), { (syncDict true d' s) with nextDict := s.nextDict + 1 })
      | some d => onInstDict (dictSetItemLockHeld315 P true name value) d s
    else storeAtIndex315 P tpName name value ix.toNat s

/-- `store_instance_attr_dict` (:7491-7505): the inline store when `dict->ma_values` is the inline
array, else `_PyDict_SetItem_LockHeld` on the dict. -/
def storeInstanceAttrDict315 (cached : K → Option Int) (alloc : Py Unit) (tpName : String)
    (d : PyDict K V) (name : K) (value : Option V) : IM K V Unit :=
  if isInlineDict d then storeInstanceAttr315 P cached alloc tpName name value
  else onInstDict (dictSetItemLockHeld315 P true name value) d

/-- `_PyObject_StoreInstanceAttribute` (:7507-7555), GIL build (:7552-7553). Inline values that are no
longer valid send the store to the dict: the attached one, or `PyObject_GenericGetDict(obj)`
(`ensure_managed_dict`, which makes one on the shared keys; NULL is -1). Valid ones take the inline
store. -/
def storeInstanceAttribute315 (cached : K → Option Int) (malloc : Nat → Option (RawValuesBlock V))
    (alloc : Py Unit) (tpName : String) (name : K) (value : Option V) : IM K V Unit := fun s =>
  if !s.inst.values.valid then
    match s.inst.dict with
    | none =>
      match ensureManagedDict315 true malloc alloc s with
      | (.error e, s') => (.error e, s')
      | (.ok d, s') => storeInstanceAttrDict315 P cached alloc tpName d name value s'
    | some d => storeInstanceAttrDict315 P cached alloc tpName d name value s
  else storeInstanceAttr315 P cached alloc tpName name value s

/-- `_PyObject_TryGetInstanceAttribute` (:7589-7667), GIL build (:7662-7665), on an exact `str` name
(asserted): `none` ("look in the dict", `false`) when the inline values are not valid; else
`_PyDictKeys_StringLookupSplit`; `DKIX_EMPTY` gives `some none` (absent); an index gives the slot
there. `DKIX_ERROR` (hashing failed, which an exact `str` does not) would index the array at -3:
`crash`. -/
def tryGetInstanceAttribute315 (cached : K → Option Int) (s : ObjSt K V) (name : K) :
    Py (Option (Option V)) :=
  let values := s.inst.values
  if !values.valid then .ok none
  else
    match dictKeysStringLookupSplit315 P s.keys (cached name) name with
    | .error e => .error e
    | .ok ix =>
      if ix == DKIX_EMPTY then .ok (some none)
      else if ix < 0 then .error (crash "values->values[DKIX_ERROR]")
      else .ok (some (values.get ix.toNat))

/-- `_PyObjectDict_SetItem` (:8076-8094): `ensure_nonmanaged_dict` on the slot (NULL is -1), then
`_PyDict_SetItem_LockHeld` on the dict in it. The answer and the slot afterwards. -/
def objectDictSetItem315 (malloc : Nat → Option (RawValuesBlock V)) (alloc : Py Unit) (id : Nat)
    (cached : Option (Keys K Unit)) (slot : Option (PyDict K V)) (key : K) (value : Option V) :
    Py Unit × Option (PyDict K V) :=
  match ensureNonmanagedDict315 malloc alloc id cached slot with
  | (.error e, slot') => (.error e, slot')
  | (.ok d, _) =>
    match dictSetItemLockHeld315 P true key value d with
    | (r, d') => (r, some d')

end

/-- `_PyObject_IsInstanceDictEmpty` (:7669-7701). No `__dict__` at all is empty. Valid inline values
are empty when none of the first `dk_nentries` slots is filled; otherwise the dict (managed, or in the
slot): none is empty, else `ma_used == 0`. -/
def isInstanceDictEmpty315 (home : DictHome) (s : ObjSt K V) (slot : Option (PyDict K V)) : Bool :=
  match home with
  | .none => true
  | .managed inl =>
    if inl && s.inst.values.valid then
      (List.range s.keys.nentries).all fun i => (s.inst.values.get i).isNone
    else
      match s.inst.dict with
      | none => true
      | some d => d.used == 0
  | .slot =>
    match slot with
    | none => true
    | some d => d.used == 0

/-! ## Replacing and clearing `__dict__` -/

/-- `clear_inline_values` (:7728-7737): valid values become invalid with every slot NULL; invalid
ones are left alone. -/
def clearInlineValues315 (v : Values V) : Values V :=
  if v.valid then { v with valid := false, values := v.values.map fun _ => none } else v

/-- `set_dict_inline_values` (:7739-7750): the new dict (NULL included) goes in the managed dict
pointer, then the inline values are cleared. -/
def setDictInlineValues315 (s : ObjSt K V) (new : Option (PyDict K V)) : ObjSt K V :=
  { s with inst := { inlineV := clearInlineValues315 s.inst.inlineV, dict := new } }

/-- `detach_dict_from_object` (:7909-7939): a dict not on the inline values is left alone (0);
otherwise `copy_values` (NULL: `MemoryError`, -1, nothing changed), the dict takes the copy, and the
inline values are invalidated and cleared (`invalidate_and_clear_inline_values`, :2131-2139). The
answer, the state and the dict afterwards. -/
def detachDictFromObject315 (malloc : Nat → Option (RawValuesBlock V)) (s : ObjSt K V)
    (d : PyDict K V) : Py Unit × ObjSt K V × PyDict K V :=
  if !isInlineDict d then (.ok (), s, d)
  else
    match d.body with
    | .split k v =>
      match copyValues315 malloc v with
      | none => (.error memoryError, s, d)
      | some v' =>
        let d' := { d with body := .split k v' }
        (.ok (), { s with inst := { s.inst with inlineV := invalidateInline v, dict := some d' } }, d')
    | .combined _ => (.ok (), s, d)

/-- `_PyDict_DetachFromObject` (:7986-7992): `detach_dict_from_object`. -/
def dictDetachFromObject315 (malloc : Nat → Option (RawValuesBlock V)) (s : ObjSt K V)
    (d : PyDict K V) : Py Unit × ObjSt K V × PyDict K V :=
  detachDictFromObject315 malloc s d

/-- `_PyObject_SetManagedDict` (:7827-7907), GIL build: `o.__dict__ = new` and `del o.__dict__`
(`new = none`). With inline values (`inl`): no dict yet is `set_dict_inline_values`; a dict is
detached first, and only then replaced, a failed detach being -1 with nothing replaced. Without
inline values the pointer is replaced. The answer and the state; the old dict afterwards is the
third component. -/
def setManagedDict315 (inl : Bool) (malloc : Nat → Option (RawValuesBlock V)) (s : ObjSt K V)
    (new : Option (PyDict K V)) : Py Unit × ObjSt K V × Option (PyDict K V) :=
  if inl then
    match s.inst.dict with
    | none => (.ok (), setDictInlineValues315 s new, none)
    | some d =>
      match dictDetachFromObject315 malloc s d with
      | (.ok (), s', d') => (.ok (), { s' with inst := { s'.inst with dict := new } }, some d')
      | (.error e, s', d') => (.error e, s', some d')
  else (.ok (), { s with inst := { s.inst with dict := new } }, s.inst.dict)

/-- `PyObject_ClearManagedDict` (:7942-7984), run when the object is freed or cleared. With inline
values: no dict clears them and returns; a dict on them is detached, and if that fails
(`MemoryError`) the error goes to `PyErr_FormatUnraisable` and the dict is emptied (`Py_EMPTY_KEYS`,
no values, `ma_used = 0`) and the inline values cleared. Then the pointer is cleared. The state, the
old dict afterwards, and the unraisable exception. -/
def clearManagedDict315 (inl : Bool) (malloc : Nat → Option (RawValuesBlock V)) (s : ObjSt K V) :
    ObjSt K V × Option (PyDict K V) × Option PyExc :=
  let clearPtr (s : ObjSt K V) : ObjSt K V := { s with inst := { s.inst with dict := none } }
  if inl then
    match s.inst.dict with
    | none =>
      ({ s with inst := { s.inst with inlineV := clearInlineValues315 s.inst.inlineV } }, none, none)
    | some d =>
      if isInlineDict d then
        match detachDictFromObject315 malloc s d with
        | (.ok (), s', d') => (clearPtr s', some d', none)
        | (.error e, s', _) =>
          let d' : PyDict K V := { d with body := .combined emptyKeys, used := 0 }
          (clearPtr { s' with inst := { s'.inst with inlineV := clearInlineValues315 s'.inst.values } },
            some d', some e)
      else (clearPtr s, some d, none)
  else (clearPtr s, s.inst.dict, none)

end PyLean.DictSet
