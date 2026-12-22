/-!
# `PyDictKeysObject`: the index table of a combined dict (CPython 3.15.2)

`Objects/dictobject.c`. A combined dict keeps its entries in insertion order in `dk_entries`
and finds them through `dk_indices`, an open-addressing table of `2 ** dk_log2_size` slots,
each `DKIX_EMPTY` (-1), `DKIX_DUMMY` (-2, a deleted entry) or an index into `dk_entries`. A
key of hash `h` is looked for at slot `h & mask`, then along the perturbed probe sequence
`perturb >>= 5; i = (i*5 + perturb + 1) & mask` (`:1082-1123`), so keys of equal hash share
one sequence, which can visit a slot more than once before `perturb` reaches 0 (`h = 97` in
8 slots visits slot 1 twice).

This file is the pure part: the table, the probe step, and the table operations of
`insert_to_emptydict`, `insert_combined_dict`, `dictresize`, `delitem_common` and
`dict_new_presized`. The entries themselves (keys and values) stay in the dict's payload in
entry order; `live` says which entry indices still hold a key (`me_key != NULL`), so the
`j`-th live entry is the `j`-th payload pair. The lookup, which runs `__eq__`, is
`dictProbe` in `Protocol.lean`.

`ver` names the keys object: `dictresize`, `clone_combined_dict_keys` and
`insert_to_emptydict` install a new one (`dk == mp->ma_keys` fails after them), and each
dict numbers its keys objects upwards, so the model never reuses one. C can (a freed keys
object of 8 slots goes to a freelist, `new_keys_object`, `:819-821`, and the next one may get
the same address); that reuse is not modelled. Split tables (`ma_values != NULL`, the instance
dicts that share their class's keys) are not modelled: every dict is combined.
-/

namespace PyLean.TypeObj

/-- `PyDictKeysObject` of a combined table, as lookups observe it. -/
structure DictKeys where
  /-- `dk_log2_size`; 0 only for `Py_EMPTY_KEYS`. -/
  log2 : Nat := 0
  /-- `dk_kind != DICT_KEYS_GENERAL`: every key is an exact `str`. -/
  unicode : Bool := true
  /-- `dk_indices`, `2 ** log2` slots: -1 `DKIX_EMPTY`, -2 `DKIX_DUMMY`, or an entry index. -/
  indices : List Int := [-1]
  /-- One flag per entry `0 .. dk_nentries - 1`: the entry still holds its key. -/
  live : List Bool := []
  /-- `dk_usable`. -/
  usable : Int := 0
  /-- Which keys object this is (see the module docstring). -/
  ver : Nat := 0
  deriving Repr, Inhabited, DecidableEq

namespace DictKeys

/-- `DK_SIZE(dk)`. -/
def size (t : DictKeys) : Nat := 2 ^ t.log2

/-- `ma_used`: the live entries. -/
def used (t : DictKeys) : Nat := t.live.count true

/-- `dk_nentries`. -/
def nentries (t : DictKeys) : Nat := t.live.length

/-- `mp->ma_keys == Py_EMPTY_KEYS`. -/
def isEmptyKeys (t : DictKeys) : Bool := t.log2 == 0

/-- The index stored in slot `i`. -/
def slot (t : DictKeys) (i : Nat) : Int := t.indices.getD i (-1)

/-- The position in the dict's payload of entry `ix`: the live entries before it. -/
def livePos (t : DictKeys) (ix : Nat) : Nat := (t.live.take ix).count true

/-- The entry index of the `j`-th live entry. -/
def entryOfPos (t : DictKeys) (j : Nat) : Option Nat :=
  ((List.range t.live.length).filter fun ix => t.live.getD ix false)[j]?

end DictKeys

/-- `Py_EMPTY_KEYS` (`empty_keys_struct`, `Objects/dictobject.c:636`): size 1, its one slot
`DKIX_EMPTY`, `DICT_KEYS_UNICODE`, no usable entry. `ver` is the dict's count. -/
def emptyKeys (ver : Nat) : DictKeys := { ver := ver }

/-- `USABLE_FRACTION(n)`, `Objects/dictobject.c:581`. -/
def usableFraction (n : Nat) : Nat := (n * 2) / 3

/-- `_Py_bit_length(x)`, `Include/internal/pycore_bitutils.h:146`. -/
def bitLength (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-- `calculate_log2_keysize(minsize)`, `Objects/dictobject.c:585-605`, `SIZEOF_LONG ==
SIZEOF_SIZE_T` branch: `_Py_bit_length(max(minsize, PyDict_MINSIZE) - 1)`. -/
def calculateLog2Keysize (minsize : Nat) : Nat := bitLength (max minsize 8 - 1)

/-- `estimate_log2_keysize(n)`, `:612-615`. -/
def estimateLog2Keysize (n : Nat) : Nat := calculateLog2Keysize ((n * 3 + 1) / 2)

/-- `(size_t)hash`. -/
def hashBits (h : Int) : Nat := (h % 2 ^ 64).toNat

/-- One step of the probe sequence: `perturb >>= PERTURB_SHIFT; i = mask & (i*5 + perturb + 1)`
(`:1103-1104`, the same in `lookdict_index`, `find_empty_slot` and `build_indices_*`). The sum
wraps at `2 ** 64` in C, which the mask makes invisible (`log2 < 64`). -/
def probeNext (log2 i perturb : Nat) : Nat × Nat :=
  let p := perturb >>> 5
  ((i * 5 + p + 1) % 2 ^ log2, p)

/-- The first slot along the probe sequence from slot `i` whose index satisfies `stop`: the loops
of `find_empty_slot` (`:1846-1859`, `stop` is `ix < 0`), `build_indices_generic` (`:2101-2113`,
`stop` is `DKIX_EMPTY`) and `lookdict_index` (`:1061-1079`). `none` only when `fuel` runs out,
which a table that keeps a `DKIX_EMPTY` slot never makes it do. -/
def findSlot (t : DictKeys) (stop : Int → Bool) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, i, perturb =>
    if stop (t.slot i) then some i
    else
      let (i', p') := probeNext t.log2 i perturb
      findSlot t stop fuel i' p'

/-- The first `n` slots of the probe sequence from slot `i` with `perturb`. -/
def probeSlots (log2 : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, i, perturb =>
    let (i', p') := probeNext log2 i perturb
    i :: probeSlots log2 n i' p'

/-- The slot and perturb after `n` probe steps. -/
def probeIter (log2 : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, i, perturb => (i, perturb)
  | n + 1, i, perturb =>
    let (i', p') := probeNext log2 i perturb
    probeIter log2 n i' p'

theorem probeSlots_length (log2 : Nat) : ∀ (n i p : Nat), (probeSlots log2 n i p).length = n := by
  intro n
  induction n with
  | zero => intro i p; rfl
  | succ n ih => intro i p; simp [probeSlots, ih]

/-- A bound for `findSlot` on a table: after at most 13 shifts `perturb` is 0, and
`i -> 5i + 1 mod 2^k` then visits every slot. -/
def slotFuel (t : DictKeys) : Nat := t.size + 70

/-- `new_keys_object(log2_size, unicode)`, `:794-847`: all slots `DKIX_EMPTY`, no entry,
`dk_usable = USABLE_FRACTION(size)`. -/
def newKeysObject (log2 : Nat) (unicode : Bool) (ver : Nat) : DictKeys :=
  { log2 := log2, unicode := unicode, indices := List.replicate (2 ^ log2) (-1), live := [],
    usable := usableFraction (2 ^ log2), ver := ver }

/-- `build_indices_generic`/`build_indices_unicode`, `:2101-2129`: entry `ix` (with hash `h`) goes
to the first `DKIX_EMPTY` slot of its probe sequence. -/
def buildIndices (t : DictKeys) : List Nat → Nat → DictKeys
  | [], _ => t
  | h :: hs, ix =>
    let i := (findSlot t (· == -1) (slotFuel t) (h % t.size) h).getD 0
    buildIndices { t with indices := t.indices.set i (ix : Int) } hs (ix + 1)

/-- `dictresize(mp, log2_newsize, unicode)`, `:2156-2305`, after its `log2_newsize >=
SIZEOF_SIZE_T*8` refusal: a new keys object (`unicode` only if the old one is, `:2173-2175`),
the live entries copied in order (`hs` their hashes), the indices rebuilt, `dk_usable` less the
entries (`:2301-2302`). -/
def DictKeys.resize (t : DictKeys) (log2new : Nat) (unicode : Bool) (hs : List Nat) : DictKeys :=
  let nk := buildIndices (newKeysObject log2new (unicode && t.unicode) (t.ver + 1)) hs 0
  { nk with live := List.replicate hs.length true, usable := nk.usable - hs.length }

/-- `insertion_resize(mp, unicode)`'s new size, `:1862-1865`: `calculate_log2_keysize(GROWTH_RATE(mp))`,
`GROWTH_RATE(d) = d->ma_used*3` (`:628`). -/
def growthLog2 (used : Nat) : Nat := calculateLog2Keysize (used * 3)

/-- The two resizes at the top of `insert_combined_dict`, `:1868-1884`: a `str`-only table
becomes general for a key that is not an exact `str` (gh-140551), and a table with no usable
entry grows. `hs` are the hashes of the live entries in order. -/
def DictKeys.prepareInsert (t : DictKeys) (hs : List Nat) (isStr : Bool) : DictKeys :=
  let t := if t.unicode && !isStr then t.resize (growthLog2 hs.length) false hs else t
  if t.usable ≤ 0 then t.resize (growthLog2 hs.length) true hs else t

/-- The rest of `insert_combined_dict`, `:1886-1906`: `find_empty_slot` (the first slot that is
`DKIX_EMPTY` or `DKIX_DUMMY`), the new entry at `dk_nentries`, one less usable. -/
def DictKeys.placeNew (t : DictKeys) (h : Nat) : DictKeys :=
  let i := (findSlot t (· < 0) (slotFuel t) (h % t.size) h).getD 0
  let ix : Int := t.live.length
  { t with indices := t.indices.set i ix
           live := t.live ++ [true]
           usable := t.usable - 1 }

/-- `insert_combined_dict` for a key not in the table. -/
def DictKeys.insertCombined (t : DictKeys) (hs : List Nat) (h : Nat) (isStr : Bool) : DictKeys :=
  (t.prepareInsert hs isStr).placeNew h

/-- `insert_to_emptydict`, `:2054-2095`: a new table of `PyDict_MINSIZE` slots, `str`-only if the
key is an exact `str`, the entry at slot `hash & 7`. -/
def DictKeys.insertToEmpty (t : DictKeys) (h : Nat) (isStr : Bool) : DictKeys :=
  let nk := newKeysObject 3 isStr (t.ver + 1)
  { nk with indices := nk.indices.set (h % 8) 0, live := [true], usable := nk.usable - 1 }

/-- `setitem_take2_lock_held_known_hash`, `:2734-2746`, for a key not in the dict:
`insert_to_emptydict` on `Py_EMPTY_KEYS`, else `insertdict`'s `insert_combined_dict`. -/
def DictKeys.insertNew (t : DictKeys) (hs : List Nat) (h : Nat) (isStr : Bool) : DictKeys :=
  if t.isEmptyKeys then t.insertToEmpty h isStr else t.insertCombined hs h isStr

/-- The table a dict has after `PyDict_New()` and one `PyDict_SetItem` per entry, in order, with
no deletion: the layout the model gives a dict it built from a list of entries. The pairs are
the hashes and whether the key is an exact `str`. -/
def freshTable (ks : List (Nat × Bool)) : DictKeys :=
  (ks.foldl (fun (acc : DictKeys × List Nat) (k : Nat × Bool) =>
    (acc.1.insertNew acc.2 k.1 k.2, acc.2 ++ [k.1])) (emptyKeys 0, [])).1

/-- `lookdict_index(k, hash, index)`, `:1061-1079`: the slot that holds entry `ix`, found along
the probe sequence of its hash; `none` for `DKIX_EMPTY` first. -/
def lookdictIndex (t : DictKeys) (h ix : Nat) : Option Nat :=
  match findSlot t (fun x => x == (ix : Int) || x == -1) (slotFuel t) (h % t.size) h with
  | some i => if t.slot i == (ix : Int) then some i else none
  | none => none

/-- `delitem_common`, `:2883-2923`, on a combined table: the slot of entry `ix` becomes
`DKIX_DUMMY` and the entry loses its key; `dk_usable` and `dk_nentries` stay. `none` when
`lookdict_index` fails (C asserts it cannot). -/
def DictKeys.delete (t : DictKeys) (h ix : Nat) : Option DictKeys :=
  match lookdictIndex t h ix with
  | some i => some { t with indices := t.indices.set i (-2), live := t.live.set ix false }
  | none => none

/-- `dict_new_presized(minused, unicode)`, `:2308-2333`: `PyDict_New()` (`Py_EMPTY_KEYS`) up to
`USABLE_FRACTION(PyDict_MINSIZE)` = 5 entries, else `estimate_log2_keysize(minused)` capped at
`2 ** 17` slots. -/
def presizedTable (minused : Nat) (unicode : Bool) : DictKeys :=
  if minused ≤ usableFraction 8 then emptyKeys 0
  else if minused > usableFraction (2 ^ 17) then newKeysObject 17 unicode 1
  else newKeysObject (estimateLog2Keysize minused) unicode 1

end PyLean.TypeObj
