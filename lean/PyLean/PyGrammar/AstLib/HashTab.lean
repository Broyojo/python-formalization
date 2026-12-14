import PyLean.PyGrammar.Lexer.TokPy
import PyLean.CoreLibs.EnumDC.DcHashTab

/-!
# The hash tables behind `==` on a `dict` or a `set` (CPython 3.15.2)

`dict_equal` (`Objects/dictobject.c:4622-4681`) looks every key of one dict up in the other, and
`set_issubset` (`Objects/setobject.c:2404-2436`) every element of one set in the other, through the
other's hash table: an entry is compared (by Python code) only when its stored hash equals the probe
hash, and only the entries the probe sequence visits before an empty slot are seen.

The tables and their probe sequences are the reviewed ones of `CoreLibs/EnumDC/DcHashTab.lean`,
reused here: a table is rebuilt from the object's insertion history with `setInsertNew` (the walk of
`set_add_entry` that ends at an empty slot, then the resize of `set_add_entry`) and with
`dictInsertEmpty`/`dictInsertCombined` (`insert_to_emptydict`, `insert_combined_dict`, with the
resizes of `insertion_resize`). The lookups themselves are copied from that file into `Except Exn`,
because their comparisons run the heap's rich-comparison protocol, whose exceptions are `Exn`.

Scope, stated once for the file:
* A table only ever grew: nothing was deleted from it (a dict or set built by a literal, a
  comprehension, `dict()`/`set()` of an iterable, item assignment or `add`). Its table is the one
  that inserting its elements, in the given order, into an empty table builds. For a dict the order is
  its entry (iteration) order; for a set it is the order its elements were added (`Heap.setIns`),
  which its iteration order need not be. A presized dict (a `{k: v, ...}` display builds its table
  at its final size) has another index array, but the probe sequence of a hash meets the entries of
  that hash in entry order in both, so the same comparisons run.
* The stored hash of an entry is `hash()` of its key, a function of the object.
* Comparisons do not change the tables, so the re-checks after `stored == key`
  (`dk == mp->ma_keys && ep->me_key == startkey`, `table != so->table || entry->key != startkey`)
  always pass and the restarts they feed never run.
-/

namespace PyLean.PyGrammar.AstLib

open PyLean PyLean.PyGrammar.Lexer.TokPy

/-- A model limit, never a Python outcome: the fuel ran out. -/
def fuelExn : Exn := { mro := ["<model fuel exhausted>"], msg := "" }

open PyLean.CoreLibs.EnumDC (STab DTab HDict HOps SLook setInsertNew dictInsertEmpty dictInsertCombined)

/-! ## Building the tables -/

/-- What the dict insertions read of a key: only whether it is an exact `str` (`strOf`, which
picks a unicode or a general table). The other operations of `HOps` are never called by
`dictInsertEmpty` and `dictInsertCombined`. -/
def buildOps (text : Nat → Option (List Nat)) : HOps Unit Nat where
  hash _ := pure 0
  eqB _ _ := pure false
  same a b := a == b
  strOf r := (text r).map (·.map Char.ofNat)
  typeFQ _ := []
  catchesTE _ := false
  setOf _ _ := none

/-- The table of a set whose elements were added, in the order `xs`, to an empty set
(`mask = PySet_MINSIZE - 1`), no add finding an equal element. -/
def setTable (hash : Nat → Int) (xs : List Nat) : Option (STab Nat) :=
  xs.foldl (fun acc x => acc.bind fun t => setInsertNew t x (hash x)) (some {})

/-- The keys object of a dict whose items were inserted, in the order `kvs`, into an empty dict
(`Py_EMPTY_KEYS`), no insertion finding an equal key. -/
def dictTable (text : Nat → Option (List Nat)) (hash : Nat → Int) (kvs : List (Nat × Nat)) :
    Option (HDict Nat) :=
  kvs.foldl (fun acc kv => acc.bind fun d =>
      match d with
      | none => some (some (dictInsertEmpty (buildOps text) kv.1 (hash kv.1) kv.2))
      | some t => (dictInsertCombined (buildOps text) t (hash kv.1) kv.1 kv.2).map some)
    (some none)

/-- `unicode_eq` of two exact `str`s (`PyUnicode_CheckExact` both). -/
def strEq (text : Nat → Option (List Nat)) (a b : Nat) : Bool :=
  match text a, text b with
  | some x, some y => x == y
  | _, _ => false

/-! ## Set lookup (`Objects/setobject.c`) -/

/-- `set_compare_entry_lock_held(so, table, entry, key, hash)`, `Objects/setobject.c:138-166`:
an empty slot; else, only when the stored hash equals `hash`, the stored key is `key`, or both
are exact `str`s with the same text, or `PyObject_RichCompareBool(startkey, key, Py_EQ)` (`eqB
startkey key`, Python code, fallible: `SET_LOOKKEY_ERROR`) is true. -/
def setCmpE (text : Nat → Option (List Nat)) (eqB : Nat → Nat → Except Exn Bool) (key : Nat)
    (hk : Int) : Option (Nat × Int) → Except Exn SLook
  | none => .ok .empty
  | some (sk, eh) =>
    if eh = hk then
      if sk == key then .ok .found
      else if strEq text sk key then .ok .found
      else
        match eqB sk key with
        | .error e => .error e
        | .ok true => .ok .found
        | .ok false => .ok .noMatch
    else .ok .noMatch

/-- The inner `do { ... entry++; } while (probes--)` of `set_do_lookup`. -/
def setBlockE (step : Nat → Except Exn (Option Bool)) : Nat → Nat → Except Exn (Option Bool)
  | i, 0 => step i
  | i, p + 1 =>
    match step i with
    | .error e => .error e
    | .ok (some r) => .ok (some r)
    | .ok none => setBlockE step (i + 1) p

/-- The outer `while (1)` of `set_do_lookup`, `Objects/setobject.c:221-248`: a block of
`linearProbes i mask` further entries from `i`, then `perturb >>= PERTURB_SHIFT;
i = (i * 5 + 1 + perturb) & mask`. -/
def setProbeE (step : Nat → Except Exn (Option Bool)) (mask : Nat) : Nat → Nat → Nat → Except Exn Bool
  | 0, _, _ => .error fuelExn
  | f + 1, i, perturb =>
    match setBlockE step i (DictSet.linearProbes i mask) with
    | .error e => .error e
    | .ok (some r) => .ok r
    | .ok none =>
      let n := DictSet.setProbeStep mask i perturb
      setProbeE step mask f n.1 n.2

/-- `set_contains_entry(so, key, hash)` (`Objects/setobject.c:566-574`) on a `set` (not an exact
`frozenset`): `set_lookkey` (`:414-434`) with `set_compare_entry_lock_held`, `set_do_lookup` from
`i = hash & mask`, `perturb = hash`: an empty slot is "not found". -/
def setContainsE (text : Nat → Option (List Nat)) (eqB : Nat → Nat → Except Exn Bool)
    (t : STab Nat) (key : Nat) (hk : Int) : Except Exn Bool :=
  setProbeE (fun i =>
      match setCmpE text eqB key hk (t.at i) with
      | .error e => .error e
      | .ok .empty => .ok (some false)
      | .ok .found => .ok (some true)
      | .ok .noMatch => .ok none)
    t.mask t.fuel (DictSet.toU64 hk &&& t.mask) (DictSet.toU64 hk)

/-! ## Dict lookup (`Objects/dictobject.c`) -/

/-- The `check_lookup` of `_Py_dict_lookup` for entry `ix`: in a unicode table,
`compare_unicode_unicode` (`Objects/dictobject.c:1161-1173`: identity, or the stored hash and
`unicode_eq`) for an exact `str` key and `compare_unicode_generic` (`:1126-1152`: only on an equal
stored hash, `PyObject_RichCompareBool(startkey, key, Py_EQ)`) for another key; in a general table
`compare_generic` (`:1182-1207`: identity first, then, only on an equal stored hash,
`PyObject_RichCompareBool(startkey, key, Py_EQ)`). The stored key is the left operand. -/
def dictCheckE (text : Nat → Option (List Nat)) (eqB : Nat → Nat → Except Exn Bool)
    (t : DTab Nat) (key : Nat) (hk : Int) (ix : Nat) : Except Exn Bool :=
  match t.ents[ix]? with
  | none => .error fuelExn
  | some (sk, eh, _) =>
    if t.unicode then
      if (text key).isSome then .ok (sk == key || (decide (eh = hk) && strEq text sk key))
      else if eh = hk then eqB sk key
      else .ok false
    else if sk == key then .ok true
    else if eh = hk then eqB sk key
    else .ok false

/-- `do_lookup`, `Objects/dictobject.c:1082-1123`: from `i = hash & mask`, an index `>= 0` is
checked (found when the check is true, an exception goes out), an empty index ends with "not
found"; then `perturb >>= PERTURB_SHIFT; i = mask & (i*5 + perturb + 1)` (the loop body is written
twice in the source; each copy is one step here). -/
def dictDoLookupE (text : Nat → Option (List Nat)) (eqB : Nat → Nat → Except Exn Bool)
    (t : DTab Nat) (key : Nat) (hk : Int) : Nat → Nat → Nat → Except Exn (Option Nat)
  | 0, _, _ => .error fuelExn
  | f + 1, i, perturb =>
    match t.idx.getD i none with
    | none => .ok none
    | some ix =>
      match dictCheckE text eqB t key hk ix with
      | .error e => .error e
      | .ok true => .ok (some ix)
      | .ok false =>
        let n := DictSet.probeStep t.mask i perturb
        dictDoLookupE text eqB t key hk f n.1 n.2

/-- `_Py_dict_lookup(mp, key, hash, &value)`, `Objects/dictobject.c:1328-1391`, on a combined
table: the value of the entry found, `none` when not found (also for `Py_EMPTY_KEYS`, whose every
index is empty). -/
def dictLookupE (text : Nat → Option (List Nat)) (eqB : Nat → Nat → Except Exn Bool)
    (d : HDict Nat) (key : Nat) (hk : Int) : Except Exn (Option Nat) :=
  match d with
  | none => .ok none
  | some t =>
    match dictDoLookupE text eqB t key hk (2 ^ t.log2 + 14) (DictSet.toU64 hk &&& t.mask)
        (DictSet.toU64 hk) with
    | .error e => .error e
    | .ok none => .ok none
    | .ok (some ix) =>
      match t.ents[ix]? with
      | none => .error fuelExn
      | some (_, _, v) => .ok (some v)

end PyLean.PyGrammar.AstLib
