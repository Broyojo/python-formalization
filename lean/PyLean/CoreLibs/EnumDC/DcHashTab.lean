import PyLean.CoreLibs.EnumDC.EnumMember
import PyLean.DictSet.SetModel

/-!
The hash tables of `make_dataclass`'s local containers (CPython 3.15.2): `seen = set()`, `annotations = {}`,
`defaults = {}` (Lib/dataclasses.py:1684-1686), the dict built by the comprehension of `annotate_method`
(:1733-1736), and the `frozenset(kwlist)` behind `keyword.iskeyword` (Lib/keyword.py:64). Each table is held with its
layout: the slots of a set (`Objects/setobject.c`), the index array and the entries of a dict
(`Objects/dictobject.c`), so a lookup visits exactly the slots CPython visits, in its order, and compares an entry
exactly as CPython's compare function for that container does:
- a `set` (`set_compare_entry_lock_held`, :138-166): the stored hash first, then identity, then the `str` shortcut
  (`unicode_eq`, both exact `str`), then `stored == key` (`PyObject_RichCompareBool`, Python code, fallible);
- a `frozenset` (`set_compare_frozenset`, :172-193): identity first, then the stored hash, then `stored == key`;
- a dict with a unicode table and an exact `str` key (`compare_unicode_unicode`, Objects/dictobject.c:1161-1173):
  identity, or the stored hash and `unicode_eq`; with a key that is not an exact `str`
  (`compare_unicode_generic`, :1126-1152): the stored hash, then `stored == key`, no identity test; a general table
  (`compare_generic`, :1182-1207): identity first, then the stored hash, then `stored == key`.

Shared vocabulary of `DictSet` is reused: `toU64` (`(size_t)hash`), the probe recurrences `probeStep`
(dictobject.c) and `setProbeStep` (setobject.c), `linearProbes` and `LINEAR_PROBES`.

Scope, stated once for the file:
- These tables are local to `make_dataclass` (or are the module's own `frozenset`), and only ever grow: no deletion,
  so a set has no dummy and a dict index no `DKIX_DUMMY`, and a dict is never split. No code can reach them (frame and
  closure-cell introspection and `gc.get_referrers` are out of scope), so the re-checks after `stored == key`
  (`table != so->table || entry->key != startkey` in setobject.c, `dk == mp->ma_keys && ep->me_key == startkey` in
  dictobject.c, and the restart loops they feed) always find the table unchanged; they are omitted.
- Allocation failure (`PyMem_NEW`/`PyMem_Malloc` returning NULL, and the `MemoryError` of `log2_newsize >= 64` in
  `dictresize`) is out of scope.
- The stored hash of an entry is the value `hash()` gave when it was stored; for an exact `str` it is its cached hash,
  which `unicode_get_hash` reads (`hash()` of an exact `str` is its cached hash).
- A probe loop that has not ended after the number of steps that visits every slot (`probe_reaches_all`) is
  `modelFuel`; a table always keeps an empty slot, so this is never reached.
-/

namespace PyLean.CoreLibs.EnumDC

open PyLean

variable {σ O : Type}

/-- What the tables run on their keys. -/
structure HOps (σ O : Type) where
  /-- `PyObject_Hash` (`_PyObject_HashFast`): Python code for a key that is not an exact `str`. -/
  hash : O → PyS σ Int
  /-- `PyObject_RichCompareBool(a, b, Py_EQ)` for two objects that are not the same: Python code, fallible. -/
  eqB : O → O → PyS σ Bool
  /-- `a is b`. -/
  same : O → O → Bool
  /-- The text of an exact `str` (`PyUnicode_CheckExact`). -/
  strOf : O → Option (List Char)
  /-- `%T` of an object. -/
  typeFQ : O → List Char
  /-- `PyErr_ExceptionMatches(PyExc_TypeError)`: the exception is a `TypeError` or of a subclass. -/
  catchesTE : PyExc → Bool
  /-- `PySet_Check(key)` (Include/setobject.h:36-38: `Py_TYPE(key)` is `set` or a subclass, the real type, not
  `__class__`) and then the object's own table in this state, which `frozenset_hash_impl` reads. -/
  setOf : σ → O → Option (DictSet.SetObj O)

/-- `PyUnicode_CheckExact(a) && PyUnicode_CheckExact(b) && unicode_eq(a, b)`. -/
def HOps.uniEq (H : HOps σ O) (a b : O) : Bool :=
  match H.strOf a, H.strOf b with
  | some x, some y => x == y
  | _, _ => false

/-- `_PyObject_HashFast(k)` as a dict or a set calls it: `hash(k)`, an exception of exactly the class `TypeError`
replaced by `TypeError("cannot use '<%T of k>' as a <what> (<str of it>)")` (`dict_unhashable_type`,
Objects/dictobject.c:2442-2461, `what` = `dict key`; `set_unhashable_type`, Objects/setobject.c:346-359, `what` =
`set element`); any other exception goes out as it is. -/
def hashIn (H : HOps σ O) (what : String) (k : O) : PyS σ Int :=
  tryCatch (H.hash k) fun e =>
    if e.className == "TypeError" then
      throw (.typeError (String.ofList ("cannot use '".toList ++ H.typeFQ k ++ s!"' as a {what} (".toList ++
        e.message.toList ++ ")".toList)))
    else throw e

/-! ### Sets, Objects/setobject.c -/

/-- A set's table: `mask`, the slots (empty, or a key with its stored hash) and `fill` (the number of keys: no
dummies, so `fill == used`). `mask == 7` is exactly `so->table == so->smalltable`. -/
structure STab (O : Type) where
  mask : Nat := 7
  slots : List (Option (O × Int)) := List.replicate 8 none
  fill : Nat := 0

/-- The entry at `&table[i]`. -/
def STab.at (t : STab O) (i : Nat) : Option (O × Int) := t.slots.getD i none

/-- The steps of `set_do_lookup`, `set_add_entry_takeref` and `set_insert_clean` that visit every slot. -/
def STab.fuel (t : STab O) : Nat := t.mask + 15

/-- The compare functions' results (`SET_LOOKKEY_EMPTY`, `_FOUND`, `_NO_MATCH`). -/
inductive SLook where
  | empty
  | found
  | noMatch
  deriving DecidableEq

/-- `set_compare_entry_lock_held` (Objects/setobject.c:138-166): an empty slot (`hash == 0 && key == NULL`); the
stored hash compared first; then identity, the `str` shortcut, `stored == key`. -/
def setCmpLocked (H : HOps σ O) (key : O) (h : Int) (e : Option (O × Int)) : PyS σ SLook :=
  match e with
  | none => pure .empty
  | some (sk, eh) =>
    if eh = h then
      if H.same sk key then pure .found
      else if H.uniEq sk key then pure .found
      else do
        let cmp ← H.eqB sk key
        if cmp then pure .found else pure .noMatch
    else pure .noMatch

/-- `set_compare_frozenset` (:172-193): identity first, then the stored hash and `stored == key`. -/
def setCmpFrozen (H : HOps σ O) (key : O) (h : Int) (e : Option (O × Int)) : PyS σ SLook :=
  match e with
  | none => pure .empty
  | some (sk, eh) =>
    if H.same sk key then pure .found
    else if eh = h then do
      let cmp ← H.eqB sk key
      if cmp then pure .found else pure .noMatch
    else pure .noMatch

/-- The inner `do { ... entry++; } while (probes--)` of the set probe loops: the step at `i`, then, while `p` probes
are left, at `i + 1`, ... A step's `some` ends the search. -/
def setBlock {β : Type} (step : Nat → PyS σ (Option β)) : Nat → Nat → PyS σ (Option β)
  | i, 0 => step i
  | i, p + 1 => do
    match ← step i with
    | some r => pure (some r)
    | none => setBlock step (i + 1) p

/-- The outer `while (1)` of the set probe loops (`set_do_lookup`, :221-248; `set_add_entry_takeref`, :271-306): a
block of `linearProbes i mask` further entries from `i`, then `perturb >>= PERTURB_SHIFT; i = (i * 5 + 1 + perturb) &
mask`. -/
def setProbe {β : Type} (step : Nat → PyS σ (Option β)) (mask : Nat) : Nat → Nat → Nat → PyS σ β
  | 0, _, _ => throw .modelFuel
  | f + 1, i, perturb => do
    match ← setBlock step i (DictSet.linearProbes i mask) with
    | some r => pure r
    | none =>
      let n := DictSet.setProbeStep mask i perturb
      setProbe step mask f n.1 n.2

/-- `set_do_lookup` (:221-248) with a compare function: `SET_LOOKKEY_EMPTY` is "not found", `SET_LOOKKEY_FOUND`
found, `SET_LOOKKEY_NO_MATCH` the next entry; `perturb = hash`, `i = (size_t)hash & mask`. -/
def setDoLookup (cmp : Option (O × Int) → PyS σ SLook) (t : STab O) (h : Int) : PyS σ Bool :=
  setProbe (fun i => do
      match ← cmp (t.at i) with
      | .empty => pure (some false)
      | .found => pure (some true)
      | .noMatch => pure none)
    t.mask t.fuel (DictSet.toU64 h &&& t.mask) (DictSet.toU64 h)

/-- The hash of a membership test, as `_PySet_Contains` (:2549-2562) and `frozenset___contains___impl` (:2609-2619)
both compute it: `_PyObject_HashFast(key)`; when it fails, a key that is not a `set` (`!PySet_Check(key)`, the real
type) or an exception that is not a `TypeError` (`!PyErr_ExceptionMatches(PyExc_TypeError)`, subclasses included) goes
to `set_unhashable_type` (:346-359: an exception of exactly the class `TypeError` replaced by `TypeError("cannot use
'<%T of key>' as a set element (<str of it>)")`, any other one raised again as it is); otherwise the exception is
cleared and the hash is `frozenset_hash_impl(key)` (:972-1012, `DictSet.frozensetHashImpl`) over the key's table as
the failed `__hash__` left it: no copy, no Python code, no failure. -/
def setKeyHash (H : HOps σ O) (k : O) : PyS σ Int :=
  tryCatch (H.hash k) fun e => do
    let s ← get
    match H.setOf s k with
    | some so =>
      if H.catchesTE e then pure (DictSet.frozensetHashImpl so)
      else if e.className == "TypeError" then
        throw (.typeError (String.ofList ("cannot use '".toList ++ H.typeFQ k ++ "' as a set element (".toList ++
          e.message.toList ++ ")".toList)))
      else throw e
    | none =>
      if e.className == "TypeError" then
        throw (.typeError (String.ofList ("cannot use '".toList ++ H.typeFQ k ++ "' as a set element (".toList ++
          e.message.toList ++ ")".toList)))
      else throw e

/-- `k in s` (`CONTAINS_OP` on a set: `_PySet_Contains`, :2545-2564, then `set_contains_entry` and `set_lookkey`,
:414-430, with `set_compare_entry_lock_held`): the hash of `setKeyHash` (a `set` key retried with
`frozenset_hash_impl`), then the lookup. -/
def setContains (H : HOps σ O) (t : STab O) (k : O) : PyS σ Bool := do
  let h ← setKeyHash H k
  setDoLookup (setCmpLocked H k h) t h

/-- `frozenset.__contains__(k)` (`frozenset___contains___impl`, :2606-2626): the hash of `setKeyHash` (the same
retry for a `set` key), then `set_do_lookup` with `set_compare_frozenset`. -/
def frozenContains (H : HOps σ O) (t : STab O) (k : O) : PyS σ Bool := do
  let h ← setKeyHash H k
  setDoLookup (setCmpFrozen H k h) t h

/-- The `newsize` loop of `set_table_resize` (:494-498): `newsize <<= 1` while `newsize <= minused`, from
`PySet_MINSIZE`; `minused + 1` doublings always suffice. -/
def setGrow : Nat → Nat → Nat → Nat
  | 0, n, _ => n
  | f + 1, n, m => if n ≤ m then setGrow f (n * 2) m else n

/-- Is slot `i` NULL (`entry->key == NULL`)? -/
def slotNull (slots : List (Option (O × Int))) (i : Nat) : Option Nat :=
  match slots.getD i none with
  | none => some i
  | some _ => none

/-- The walk of `set_insert_clean` (:384-406): the first NULL among `table[i]` and, when `i + LINEAR_PROBES <= mask`,
the next `LINEAR_PROBES` entries; then `perturb >>= PERTURB_SHIFT; i = (i * 5 + 1 + perturb) & mask`. -/
def setCleanWalk (slots : List (Option (O × Int))) (mask : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, i, perturb =>
    match (List.range' i (DictSet.linearProbes i mask + 1)).findSome? (slotNull slots) with
    | some j => some j
    | none =>
      let n := DictSet.setProbeStep mask i perturb
      setCleanWalk slots mask f n.1 n.2

/-- `set_insert_clean(table, mask, key, hash)` (:384-406): the key and its hash stored at the first NULL of the walk
from `i = hash & mask`. -/
def setInsertClean (slots : List (Option (O × Int))) (mask : Nat) (key : O) (h : Int) (fuel : Nat) :
    Option (List (Option (O × Int))) :=
  (setCleanWalk slots mask fuel (DictSet.toU64 h &&& mask) (DictSet.toU64 h)).map fun j => slots.set j (some (key, h))

/-- `set_table_resize(so, minused)` (:484-563) of a table without dummies: the smallest power of two above `minused`
(at least 8); the small table kept as it is when it would stay the small table (`fill == used`, "No dummies, so no
point doing anything"); otherwise a new zeroed table of that size and every key, in the order of the old table's
slots, put back with `set_insert_clean` and its stored hash. -/
def setTableResize (t : STab O) (minused : Nat) : Option (STab O) :=
  let newsize := setGrow (minused + 1) DictSet.PySet_MINSIZE minused
  if newsize = DictSet.PySet_MINSIZE ∧ t.mask = 7 then some t
  else
    let newmask := newsize - 1
    let r := (t.slots.filterMap id).foldl
      (fun acc e => acc.bind fun sl => setInsertClean sl newmask e.1 e.2 (newmask + 15))
      (some (List.replicate newsize none))
    r.map fun sl => { t with mask := newmask, slots := sl }

/-- What a step of `set_add_entry_takeref` ends with: an empty slot found (`found_unused`) or the key present
(`found_active`). -/
inductive SAdd where
  | unused (i : Nat)
  | active

/-- One entry of `set_add_entry_takeref` (:274-300): an empty slot ends the walk; an entry of the same stored hash is
the key when it is the key itself, an equal exact `str`, or `stored == key` is true (an exception from it goes out:
`comparison_error`); otherwise the next entry (a table without dummies never takes the `freeslot` branch). -/
def setAddStep (H : HOps σ O) (t : STab O) (key : O) (h : Int) (i : Nat) : PyS σ (Option SAdd) :=
  match t.at i with
  | none => pure (some (.unused i))
  | some (sk, eh) =>
    if eh = h then
      if H.same sk key then pure (some .active)
      else if H.uniEq sk key then pure (some .active)
      else do
        let cmp ← H.eqB sk key
        if cmp then pure (some .active) else pure none
    else pure none

/-- `set_add_entry` (:253-343): the walk; `found_active` leaves the table; `found_unused` stores the key and its hash
there, `fill++`, and resizes to `used > 50000 ? used * 2 : used * 4` unless `fill * 5 < mask * 3`. -/
def setAddEntry (H : HOps σ O) (t : STab O) (key : O) (h : Int) : PyS σ (STab O) := do
  match ← setProbe (setAddStep H t key h) t.mask t.fuel (DictSet.toU64 h &&& t.mask) (DictSet.toU64 h) with
  | .active => pure t
  | .unused i =>
    let t1 : STab O := { t with fill := t.fill + 1, slots := t.slots.set i (some (key, h)) }
    if t1.fill * 5 < t.mask * 3 then pure t1
    else
      match setTableResize t1 (if t1.fill > 50000 then t1.fill * 2 else t1.fill * 4) with
      | some t2 => pure t2
      | none => throw .modelFuel

/-- `set_add_entry` of a key no compare on its walk can match (every entry of the same stored hash is another object,
not an equal exact `str`, and compares unequal without running code): the walk ends at its first empty slot, which is
`set_insert_clean`'s walk (the same blocks), then `found_unused` as in `setAddEntry`. -/
def setInsertNew (t : STab O) (key : O) (h : Int) : Option (STab O) := do
  let i ← setCleanWalk t.slots t.mask t.fuel (DictSet.toU64 h &&& t.mask) (DictSet.toU64 h)
  let t1 : STab O := { t with fill := t.fill + 1, slots := t.slots.set i (some (key, h)) }
  if t1.fill * 5 < t.mask * 3 then some t1
  else setTableResize t1 (if t1.fill > 50000 then t1.fill * 2 else t1.fill * 4)

/-- `s.add(k)` (`set_add_impl`, :2536-2542, `set_add_key`, :601-610): the hash, then `set_add_entry`; a failing
hash is `set_unhashable_type` whatever the key, with no retry for a `set` key (unlike the membership tests). -/
def tabSetAdd (H : HOps σ O) (t : STab O) (k : O) : PyS σ (STab O) := do
  let h ← hashIn H "set element" k
  setAddEntry H t k h

/-! ### Dicts, Objects/dictobject.c -/

/-- A combined dict keys object: `dk_log2_size`, `dk_kind` (unicode or general), the index array (`none` is
`DKIX_EMPTY`), the entries (key, stored hash, value) in insertion order, and `dk_usable`. -/
structure DTab (O : Type) where
  log2 : Nat
  unicode : Bool
  idx : List (Option Nat)
  ents : List (O × Int × O)
  usable : Nat

/-- A local dict: `none` while its keys are `Py_EMPTY_KEYS` (a new `{}`), else its table. -/
abbrev HDict (O : Type) := Option (DTab O)

def DTab.mask (t : DTab O) : Nat := 2 ^ t.log2 - 1

/-- The items of a dict, in iteration order (the entries: nothing is deleted). -/
def HDict.items (d : HDict O) : List (O × O) :=
  match d with
  | none => []
  | some t => t.ents.map fun e => (e.1, e.2.2)

/-- `_Py_bit_length(x)`. -/
def bitLenF : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, x => if x = 0 then 0 else bitLenF f (x / 2) + 1

/-- `calculate_log2_keysize(minsize)` (:585-604): `_Py_bit_length(max(minsize, PyDict_MINSIZE) - 1)`. -/
def calcLog2Keysize (minsize : Nat) : Nat :=
  let x := max minsize 8 - 1
  bitLenF x x

/-- `new_keys_object(log2_size, unicode)` (:794-845): every index `DKIX_EMPTY`, no entry,
`dk_usable = USABLE_FRACTION(1 << log2_size)` (`((n) << 1) / 3`). -/
def dictNewKeys (log2 : Nat) (unicode : Bool) : DTab O :=
  { log2 := log2, unicode := unicode, idx := List.replicate (2 ^ log2) none, ents := [],
    usable := (2 ^ log2 * 2) / 3 }

/-- `find_empty_slot` (:1846-1859) and the inner loop of `build_indices_*` (:2101-2129): from `i = hash & mask`, the
first `DKIX_EMPTY` index along `perturb >>= PERTURB_SHIFT; i = (i*5 + perturb + 1) & mask`. -/
def dictFindEmpty (idx : List (Option Nat)) (mask : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | f + 1, i, perturb =>
    match idx.getD i none with
    | none => some i
    | some _ =>
      let n := DictSet.probeStep mask i perturb
      dictFindEmpty idx mask f n.1 n.2

/-- `build_indices_generic`/`build_indices_unicode` (:2101-2129): for each entry in order, its index stored at the
first empty slot of its stored hash. -/
def dictBuildIndices (log2 : Nat) (ents : List (O × Int × O)) : Option (List (Option Nat)) :=
  let mask := 2 ^ log2 - 1
  (ents.zipIdx).foldl (fun acc e => acc.bind fun idx =>
      (dictFindEmpty idx mask (2 ^ log2 + 14) (DictSet.toU64 e.1.2.1 &&& mask) (DictSet.toU64 e.1.2.1)).map
        fun i => idx.set i (some e.2))
    (some (List.replicate (2 ^ log2) none))

/-- `dictresize(mp, log2_newsize, unicode)` (:2156-2305) of a combined table without deletions: `unicode` dropped for
a general table; a new keys object; the entries copied in order (a unicode table going general takes each key's cached
hash, the stored one); the indices built; `dk_usable` less the entries. -/
def dictResize (t : DTab O) (log2 : Nat) (unicode : Bool) : Option (DTab O) :=
  let u := unicode && t.unicode
  let nk : DTab O := dictNewKeys log2 u
  (dictBuildIndices log2 t.ents).map fun idx =>
    { nk with idx := idx, ents := t.ents, usable := nk.usable - t.ents.length }

/-- `insertion_resize(mp, unicode)` (:1862-1865): `dictresize(mp, calculate_log2_keysize(GROWTH_RATE(mp)), unicode)`,
`GROWTH_RATE(d) = d->ma_used * 3`. -/
def dictInsertionResize (t : DTab O) (unicode : Bool) : Option (DTab O) :=
  dictResize t (calcLog2Keysize (t.ents.length * 3)) unicode

/-- `insert_combined_dict` (:1868-1909): a unicode table given a key that is not an exact `str` is resized to a
general one first; a table with no usable entry is resized; then the first empty index of the hash gets the new
entry's index, the entry is appended, `dk_usable--`. -/
def dictInsertCombined (H : HOps σ O) (t : DTab O) (h : Int) (key value : O) : Option (DTab O) := do
  let t1 ← if t.unicode && (H.strOf key).isNone then dictInsertionResize t false else pure t
  let t2 ← if t1.usable = 0 then dictInsertionResize t1 true else pure t1
  let pos ← dictFindEmpty t2.idx t2.mask (2 ^ t2.log2 + 14) (DictSet.toU64 h &&& t2.mask) (DictSet.toU64 h)
  pure { t2 with idx := t2.idx.set pos (some t2.ents.length), ents := t2.ents ++ [(key, h, value)],
                 usable := t2.usable - 1 }

/-- `insert_to_emptydict` (:2054-2096): a new keys object of size 8, unicode exactly when the key is an exact `str`;
index `hash & 7` holds entry 0. -/
def dictInsertEmpty (H : HOps σ O) (key : O) (h : Int) (value : O) : DTab O :=
  let nk : DTab O := dictNewKeys 3 (H.strOf key).isSome
  { nk with idx := nk.idx.set (DictSet.toU64 h &&& 7) (some 0), ents := [(key, h, value)], usable := nk.usable - 1 }

/-- The `check_lookup` of `_Py_dict_lookup` (:1328-1391) for entry `ix`: `compare_unicode_unicode` (:1161-1173) for
an exact `str` key in a unicode table, `compare_unicode_generic` (:1126-1152) for another key in a unicode table,
`compare_generic` (:1182-1207) in a general table. -/
def dictCheck (H : HOps σ O) (t : DTab O) (key : O) (h : Int) (ix : Nat) : PyS σ Bool :=
  match t.ents[ix]? with
  | none => throw .modelFuel
  | some (sk, eh, _) =>
    if t.unicode then
      if (H.strOf key).isSome then pure (H.same sk key || (decide (eh = h) && H.uniEq sk key))
      else if eh = h then H.eqB sk key
      else pure false
    else if H.same sk key then pure true
    else if eh = h then H.eqB sk key
    else pure false

/-- `do_lookup` (:1082-1124): from `i = hash & mask`, an index `>= 0` is checked (found when the check is true), an
empty index ends the search with "not found"; then `perturb >>= PERTURB_SHIFT; i = mask & (i*5 + perturb + 1)` (the
loop body appears twice in the source, unrolled; each copy is one step here). -/
def dictDoLookup (H : HOps σ O) (t : DTab O) (key : O) (h : Int) : Nat → Nat → Nat → PyS σ (Option Nat)
  | 0, _, _ => throw .modelFuel
  | f + 1, i, perturb =>
    match t.idx.getD i none with
    | none => pure none
    | some ix => do
      if ← dictCheck H t key h ix then pure (some ix)
      else
        let n := DictSet.probeStep t.mask i perturb
        dictDoLookup H t key h f n.1 n.2

/-- `_Py_dict_lookup(mp, key, hash)` (:1328-1391) on a combined table. -/
def dictLookup (H : HOps σ O) (t : DTab O) (key : O) (h : Int) : PyS σ (Option Nat) :=
  dictDoLookup H t key h (2 ^ t.log2 + 14) (DictSet.toU64 h &&& t.mask) (DictSet.toU64 h)

/-- `d[k] = v` (`STORE_SUBSCR`/`MAP_ADD`: `_PyDict_SetItem_Take2`, `setitem_take2_lock_held`, :2749-2760): the hash;
`insert_to_emptydict` for `Py_EMPTY_KEYS`; else `insertdict` (:2001-2051): the lookup, the value replaced in the entry
found (its key object and stored hash kept, `replace_value`) or `insert_combined_dict`. -/
def dictSetItem (H : HOps σ O) (d : HDict O) (key value : O) : PyS σ (HDict O) := do
  let h ← hashIn H "dict key" key
  match d with
  | none => pure (some (dictInsertEmpty H key h value))
  | some t =>
    match ← dictLookup H t key h with
    | some ix => pure (some { t with ents := t.ents.modify ix fun e => (e.1, e.2.1, value) })
    | none =>
      match dictInsertCombined H t h key value with
      | some t' => pure (some t')
      | none => throw .modelFuel

end PyLean.CoreLibs.EnumDC
