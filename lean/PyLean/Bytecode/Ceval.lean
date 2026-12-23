import PyLean.Bytecode.ObjModel
import PyLean.TypeObj.ExcCore
import PyLean.UnicodeObj.Repr

/-!
Helpers of `Python/ceval.c` that the instruction bodies call, CPython 3.15.2:
the exception table (`get_exception_handler`), argument binding
(`initialize_locals`), frame creation, `do_raise`, unpacking, name lookup and the
error formatters. Line numbers refer to `Python/ceval.c` unless stated otherwise; on 3.15
the exception table search and `do_raise` live in `Python/ceval.h`.
-/

namespace PyLean.Bytecode

/-! ## The dict primitives that argument binding and namespaces need -/

/-- `_Py_HashSecret`-free stand-in for `unicode_hash`: only equality of hashes of
equal strings is observable from the interpreter (the difftest never prints a
str hash, which is randomized in CPython anyway). -/
def hashStr (s : String) : Int :=
  Int.ofNat (s.foldl (fun h c => (h * 1000003 + c.toNat) % 2305843009213693951) 7)

/-- `lookdict`: first entry with an equal stored hash for which `eq` holds. -/
def dictFind (eq : Val → RM Bool) (d : DictObj) (h : Int) : RM (Option Nat) :=
  let rec go : Nat → Nat → RM (Option Nat)
    | 0, _ => pure none
    | n + 1, i => do
      match d.entries[i]? with
      | none => pure none
      | some e =>
        if e.hash == h then
          if ← eq e.key then pure (some i) else go n (i + 1)
        else go n (i + 1)
  go d.entries.size 0

def getDict : Val → RM DictObj
  | .ref a => do
    match ← getObj a with
    | .dict d => pure d
    | _ => fault "expected a dict"
  | _ => fault "expected a dict"

def putDict (v : Val) (d : DictObj) : RM Unit :=
  match v with
  | .ref a => setObj a (.dict d)
  | _ => fault "expected a dict"

/-! ## The index table

`PyDictKeysObject` as the GIL build of CPython 3.15.2 keeps it (`Objects/dictobject.c`): `dk_indices`
of `2 ^ dk_log2_size` slots walked by the perturbed probe sequence, `DKIX_DUMMY` left by a deletion,
`dk_usable`, `insertion_resize` with `GROWTH_RATE`, and the unicode/general kind. -/

/-- `(size_t)hash`: the hash as an unsigned 64-bit word (`size_t perturb = hash`, `:1087`). -/
def sizeT (h : Int) : Nat := (h % 18446744073709551616).toNat

/-- `PERTURB_SHIFT` (`:329`). -/
def PERTURB_SHIFT : Nat := 5

/-- One probe step, `perturb >>= PERTURB_SHIFT; i = mask & (i*5 + perturb + 1)` (`:1103-1104`, and
the same two lines in `lookdict_index`, `find_empty_slot` and `build_indices_*`): the next slot and
the next `perturb`. C computes `i*5 + perturb + 1` in `size_t`, i.e. modulo `2^64`, and masks it with
`2^k - 1`, `k < 64`, which is the same as masking the exact sum. -/
def probeNext (mask i perturb : Nat) : Nat × Nat :=
  ((i * 5 + (perturb >>> PERTURB_SHIFT) + 1) &&& mask, perturb >>> PERTURB_SHIFT)

/-- `DK_MASK(dk)`. -/
def DictObj.mask (d : DictObj) : Nat := 2 ^ d.log2Size - 1

/-- `dictkeys_get_index(dk, i)` (`:517-539`). -/
def DictObj.ixAt (d : DictObj) (i : Nat) : DictIx := d.indices.getD i .empty

/-- `PyUnicode_CheckExact`: the model's exact `str` is the `.str` immediate (a `str` subclass instance
is an `.inst`). -/
def isExactStr : Val → Bool
  | .str _ => true
  | _ => false

/-- `USABLE_FRACTION(n)` (`:581`). -/
def usableFraction (n : Nat) : Nat := (n <<< 1) / 3

/-- `calculate_log2_keysize(minsize)` (`:585-604`, the `SIZEOF_LONG == SIZEOF_SIZE_T` branch):
`_Py_bit_length(max(minsize, PyDict_MINSIZE) - 1)`. -/
def calculateLog2Keysize (minsize : Nat) : Nat := Nat.log2 (max minsize 8 - 1) + 1

/-- `estimate_log2_keysize(n)` (`:611-615`). -/
def estimateLog2Keysize (n : Nat) : Nat := calculateLog2Keysize ((n * 3 + 1) / 2)

/-- The probe loop that ends at the first slot `stop` accepts, from slot `i` with `perturb`: the
loops of `find_empty_slot` (`:1846-1859`), `build_indices_generic`/`_unicode` (`:2101-2129`) and
`lookdict_index` (`:1061-1079`). `n` is fuel: a table always has a `DKIX_EMPTY` slot (`dk_usable`
starts at `USABLE_FRACTION(size) < size` and every slot that is not empty took one), which the
sequence reaches within 13 steps (until `perturb` is 0) plus one full period of `i*5 + 1`, so fuel
`size + 64` does not run out on any table the model builds. -/
def probeFind (stop : DictIx → Bool) (ixs : Array DictIx) (mask : Nat) : Nat → Nat → Nat → Nat
  | 0, i, _ => i
  | n + 1, i, p =>
    if stop (ixs.getD i .empty) then i
    else probeFind stop ixs mask n (probeNext mask i p).1 (probeNext mask i p).2

/-- `build_indices_generic` / `build_indices_unicode` (`:2101-2129`): each entry in order goes into
the first `DKIX_EMPTY` slot of its probe sequence. -/
def buildIndices (mask fuel : Nat) (ixs : Array DictIx) : List DictEntry → Array DictIx
  | [] => ixs
  | e :: es =>
    let u := sizeT e.hash
    buildIndices mask fuel
      (ixs.setIfInBounds (probeFind (· == .empty) ixs mask fuel (u &&& mask) u) (.entry e.stamp)) es

/-- `dictresize(mp, log2_newsize, unicode)` (`:2156-2305`) of a combined table: a new keys object
(`new_keys_object`, `:2184`, identity `ident`) of `2 ^ log2New` empty slots, general unless both
`unicode` and the old table are unicode (`:2173-2175`), the live entries copied in order and indexed
again (`build_indices_*`) at `dk_entries` positions `0, 1, ...` (`slots`), `dk_usable =
USABLE_FRACTION(size) - ma_used`; the old table, allocated before and freed after (`:2297`), is
`prevKeys`. The `log2_newsize >= 64`
`MemoryError` (`:2164-2167`) needs `ma_used * 3 > 2^63`, more entries than a 64-bit address space
holds, and is not modelled. -/
def DictObj.resize (d : DictObj) (log2New : Nat) (unicode : Bool) (ident : Nat) : DictObj :=
  let size := 2 ^ log2New
  { d with keys := ident, log2Size := log2New, unicode := unicode && d.unicode,
           indices := buildIndices (size - 1) (size + 64) (Array.replicate size .empty) d.entries.toList,
           usable := usableFraction size - d.entries.size, prevKeys := d.keys,
           slots := d.entries.map (·.stamp) }

/-- `insertion_resize(mp, unicode)` (`:1862-1865`):
`dictresize(mp, calculate_log2_keysize(GROWTH_RATE(mp)), unicode)`, `GROWTH_RATE(d) = d->ma_used*3`
(`:628`). -/
def DictObj.insertionResize (d : DictObj) (unicode : Bool) (ident : Nat) : DictObj :=
  d.resize (calculateLog2Keysize (d.entries.size * 3)) unicode ident

/-- `insert_combined_dict(mp, hash, key, value)` (`:1868-1909`) after a lookup that found nothing,
then `ma_used + 1` (`insertdict`, `STORE_USED`, `:2036`): a non-str key in a unicode table first converts it
to a general one by `insertion_resize(mp, 0)` (`:1873-1877`, also the `Py_EMPTY_KEYS` left by a
comparison that cleared the dict, gh-140551); with `dk_usable <= 0`, `insertion_resize(mp, 1)`
(`:1879-1884`); then `find_empty_slot` (`:1889`; on the GIL build `is_unusable_slot` is `ix >= 0`,
`:1833-1840`, so a `DKIX_DUMMY` slot is reused) gets the entry, which is appended, and `dk_usable`
drops by one (`:1890-1906`). `ver` is the fresh `dk_version`, the new entry's stamp and the identity
of a keys object made here. -/
def DictObj.append (d : DictObj) (h : Int) (k v : Val) (ver : Nat) : DictObj :=
  let d1 := if d.unicode && !isExactStr k then d.insertionResize false ver else d
  let d2 := if d1.usable == 0 then d1.insertionResize true ver else d1
  let u := sizeT h
  let i := probeFind (fun x => x == .empty || x == .dummy) d2.indices d2.mask (d2.indices.size + 64)
    (u &&& d2.mask) u
  { d2 with entries := d2.entries.push { hash := h, key := k, value := v, stamp := ver }, version := ver,
            indices := d2.indices.setIfInBounds i (.entry ver), usable := d2.usable - 1,
            slots := d2.slots.push ver }

theorem DictObj.resize_entries (d : DictObj) (l : Nat) (u : Bool) (ident : Nat) :
    (d.resize l u ident).entries = d.entries := rfl

/-- `insert_combined_dict` appends the new entry after the live ones, whatever it resized. -/
theorem DictObj.append_entries (d : DictObj) (h : Int) (k v : Val) (ver : Nat) :
    (d.append h k v ver).entries = d.entries.push { hash := h, key := k, value := v, stamp := ver } := by
  unfold DictObj.append DictObj.insertionResize
  dsimp only
  split <;> split <;> rfl

/-- `insert_to_emptydict(mp, key, hash, value)` (`:2054-2095`), for `mp->ma_keys == Py_EMPTY_KEYS`:
a new `PyDict_LOG_MINSIZE` table (`:2061`), unicode exactly when the key is an exact str (`:2060`),
the entry in slot `hash & (PyDict_MINSIZE-1)` (`:2072-2073`), `dk_usable` one less than
`USABLE_FRACTION(8)` (`:2086`), the entry at `dk_entries[0]`; nothing is freed (`Py_EMPTY_KEYS` is
static). -/
def DictObj.insertToEmpty (d : DictObj) (h : Int) (k v : Val) (ver : Nat) : DictObj :=
  { d with entries := d.entries.push { hash := h, key := k, value := v, stamp := ver }, version := ver,
           keys := ver, log2Size := 3, unicode := isExactStr k,
           indices := (Array.replicate 8 .empty).setIfInBounds (sizeT h &&& 7) (.entry ver),
           usable := usableFraction 8 - 1, prevKeys := 0, slots := #[ver] }

/-- `delitem_common(mp, hash, ix, old_value)` (`:2883-2923`) on a combined table, for the entry at
position `i`: `lookdict_index(mp->ma_keys, hash, ix)` finds its index slot (`:2890`), which becomes
`DKIX_DUMMY` (`:2904`); the entry's key and value are cleared (`:2905-2916`, in the model it leaves
the array); `dk_usable` is not given back. -/
def DictObj.removeAt (d : DictObj) (i : Nat) (ver : Nat) : DictObj :=
  match d.entries[i]? with
  | none => { d with entries := d.entries.eraseIdxIfInBounds i, version := ver }
  | some e =>
    let u := sizeT e.hash
    let p := probeFind (fun x => x == .entry e.stamp || x == .empty) d.indices d.mask
      (d.indices.size + 64) (u &&& d.mask) u
    { d with entries := d.entries.eraseIdxIfInBounds i, version := ver,
             indices := if d.ixAt p == .entry e.stamp then d.indices.setIfInBounds p .dummy else d.indices }

/-- The re-check `compare_generic` makes after a comparison (`Objects/dictobject.c:1198`), second half:
`ep->me_key == startkey`, i.e. the entry the comparison started from still holds the key compared.
An entry is named by its stamp (`DictEntry.stamp`), so this is the position of the entry with `e`'s
stamp and key in the dict as the comparison left it, `none` when that entry was deleted
(`delitem_common` clears it, `:2908`, `:2914`; deleting the key and inserting it again gives a new
entry, so a new stamp). -/
def dictSlotOf (d : DictObj) (e : DictEntry) : Option Nat :=
  d.entries.findIdx? (fun e' => e'.stamp == e.stamp && e'.key == e.key)

/-- `Py_Is(a, b)` (`Include/object.h:185`), pointer equality, the same test as `Uop.pyIs`: heap
objects are one object exactly when they have the same address, differing values never are, equal
singletons always are, and for two equal ints, floats, strs or bytes the runtime's `sameImmediate`
oracle answers. -/
def keyIs (rt : Rt) : Val → Val → Bool
  | .ref a, .ref b => a == b
  | l, r =>
    if l != r then false
    else match l with
      | .none | .notImpl | .ellipsis | .bool _ | .cls _ | .builtin _ | .methDescr .. | .code _ => true
      | _ => rt.sameImmediate l r

/-- Whether `mp->ma_keys`, now the keys object `d'.keys`, which is not `dk`, sits at `dk`'s address,
so that `compare_generic`'s pointer test `dk == mp->ma_keys` (`Objects/dictobject.c:1198`) passes
against another table. C guarantees two objects live at the same time distinct addresses, so it can
happen only when `dk` was freed before `d'.keys` was allocated. `dk` was the table at the start of
the pass, so if the dict no longer has it, it was freed, by `dict.clear()` (`clear_lock_held`,
`:3104-3106`) or a resize (`:2297`). It cannot be the address when:
* `dk` is `Py_EMPTY_KEYS` (`0`) or `ma_keys` now is: that one is static and never freed or reused;
* `d'.keys` is the table a resize of `dk` made (`d'.prevKeys = dk`): allocated while `dk` was live.
Every other keys object the dict can have now was allocated after `dk` was freed, and whether it
got `dk`'s block is the allocator's choice `rt.keysReuse` (with an 8-slot unicode table freed onto the
`dictkeys` freelist, the next such table pops that very block, `:819-821`, `:858-859`). -/
def keysAddrReused (rt : Rt) (dk : Nat) (d' : DictObj) : Bool :=
  dk != 0 && d'.keys != 0 && d'.prevKeys != dk && rt.keysReuse dk d'.keys

/-- The outcome of `compare_generic`'s re-check after the comparison: the check passes and `ep` is
now the entry at position `j` of the dict as the comparison left it (`holds j`), it fails
(`changed`, `DKIX_KEY_CHANGED`), or the model stops (`fault`). -/
inductive Recheck where
  | holds (j : Nat)
  | changed
  | fault (msg : String)
  deriving DecidableEq, Inhabited

/-- The re-check `if (dk == mp->ma_keys && ep->me_key == startkey)` of `compare_generic`
(`Objects/dictobject.c:1198`, and `compare_unicode_generic`'s `:1142`), for the entry `e` that the
pass read from the table `d` (keys identity `dk`) before the comparison, and the dict `d'` as the
comparison left it. `ep` is the address `&dk_entries[ix]` computed from `dk` before the comparison
(`:1185`, `:1129`, `ep0` from `do_lookup`'s `:1085`), and `ep->me_key` is read only after the pointer test
passes (`&&`).
* `ma_keys` is still `dk`: `ep` is `e`'s own slot, which holds `startkey` until it is deleted
  (`dictSlotOf`: found again at its position now, or `changed`).
* another keys object at `dk`'s address (`keysAddrReused`): the test passes, and `ep` reads the new
  table at `dk`'s offsets. With the same `dk_log2_size` (so the same `dk_log2_index_bytes`,
  `:803-816`) and kind (so the same entry size), that is the entry slot with the same C index `ix`
  (`slots`) in the new table: a slot past `dk_nentries` is zeroed by `new_keys_object` (`:845`) and
  a deleted one cleared, so their `me_key` is `NULL`, not `startkey`, and the test fails; a live entry
  passes when its key is `startkey` itself (`keyIs`), and `ep` then is that entry. With another
  size or kind the offset is not that entry's (it can fall in the index array or in another field),
  which the model does not follow: it stops.
* any other keys object: the pointers differ, `changed`. -/
def dictRecheck (rt : Rt) (d : DictObj) (dk : Nat) (e : DictEntry) (d' : DictObj) : Recheck :=
  if d'.keys == dk then
    match dictSlotOf d' e with
    | some j' => .holds j'
    | none => .changed
  else if keysAddrReused rt dk d' then
    if d'.log2Size == d.log2Size && d'.unicode == d.unicode then
      match d.slots.findIdx? (· == e.stamp) with
      | none => .fault "an entry has no dk_entries slot"
      | some ix =>
        match d'.slots[ix]? with
        | none => .changed
        | some s' =>
          match d'.entries.findIdx? (·.stamp == s') with
          | none => .changed
          | some j' =>
            match d'.entries[j']? with
            | some e' => if keyIs rt e'.key e.key then .holds j' else .changed
            | none => .changed
    else .fault "a keys object of another size or kind at the freed table's address"
  else .changed

/-- One pass of `do_lookup` (`Objects/dictobject.c:1081-1123`) over the keys object `dk` with mask
`mask`, from slot `i` with `perturb`, reading the dict through `rd` at each slot (C reads `dk`'s
indices and entries as they are; after any comparison `dk` is still `ma_keys` or the pass ends). The
slot (`dictkeys_get_index`, `:1091`):
* `DKIX_EMPTY`: not found (`:1100-1101`, `some none`);
* `DKIX_DUMMY`: the next probe slot (`:1103-1104`);
* an entry `ep` (`ix >= 0`), checked by `check_lookup` (`:1092-1098`):
  - a unicode table and an exact str key, `compare_unicode_unicode` (`:1161-1173`, `:1168-1169`): found when the
    stored key is the key or an equal str with the same hash; no code runs;
  - a general table, `compare_generic` (`:1182-1207`): found at once when the stored key is the key
    itself (`:1187-1189`);
  - otherwise (`compare_generic`, or `compare_unicode_generic`, `:1126-1151`, for a non-str key in a
    unicode table, which has no identity test) only an entry with the same hash is compared
    (`:1190`, `:1134`), by `PyObject_RichCompareBool(startkey, key, Py_EQ)` with the stored key on
    the left (`eq`, which may run any code; `:1193`, `:1137`); its error is the result (`:1195-1197`,
    `:1094-1095`); then `dk == mp->ma_keys && ep->me_key == startkey` (`:1198`, `:1142`,
    `dictRecheck`, which reads the allocator's choice from the runtime): when it fails (the keys
    object was replaced by a resize or `dict.clear()` and the new one is not at `dk`'s address, or
    the entry no longer holds the key) the pass answers `none`, which is `DKIX_KEY_CHANGED`
    (`:1201-1203`, returned by `do_lookup` at `:1094-1095`), whatever the comparison said; when it
    passes, true is found (at the position of the entry `ep` now is, in the dict as it now is) and
    false goes on to the next probe slot, with `dk` now naming whatever keys object is at that
    address (C keeps the pointer; the mask and `ep0` stay, which is the new table's when its size and
    kind are the old one's, the only case `dictRecheck` lets pass);
  - an entry with another hash: the next probe slot.
The next slot follows the index walk (`probeNext`), not the entries, so it can be the slot just
compared again (hash 224 in an 8-slot table: slot 0, then `7 & (0 + 7 + 1) = 0`). `n` is fuel, which
running out is model fuel, never a Python outcome. -/
def dictProbe (rd : RM DictObj) (eq : Val → RM Bool) (key : Val) (h : Int) (dk mask : Nat) :
    Nat → Nat → Nat → RM (Option (Option Nat))
  | 0, _, _ => throw .fuel
  | n + 1, i, perturb => do
    let d ← rd
    match d.ixAt i with
    | .empty => pure (some none)
    | .dummy => dictProbe rd eq key h dk mask n (probeNext mask i perturb).1 (probeNext mask i perturb).2
    | .entry s =>
      match d.entries.findIdx? (·.stamp == s) with
      | none => fault "an index slot names no entry"
      | some j =>
        match d.entries[j]? with
        | none => fault "an index slot names no entry"
        | some e =>
          if d.unicode && isExactStr key then
            if e.key == key || (e.hash == h && e.key == key) then pure (some (some j))
            else dictProbe rd eq key h dk mask n (probeNext mask i perturb).1 (probeNext mask i perturb).2
          else if !d.unicode && e.key == key then pure (some (some j))
          else if e.hash == h then
            let c ← eq e.key
            let d' ← rd
            match dictRecheck (← get) d dk e d' with
            | .holds j' =>
              if c then pure (some (some j'))
              else dictProbe rd eq key h d'.keys mask n (probeNext mask i perturb).1 (probeNext mask i perturb).2
            | .changed => pure none
            | .fault m => fault m
          else dictProbe rd eq key h dk mask n (probeNext mask i perturb).1 (probeNext mask i perturb).2

/-- Fuel of one probe pass: more than the steps a pass can take (see `probeFind`); comparisons may
insert entries during the pass, but only into empty slots of the same table, and a resize ends it. -/
def DictObj.probeFuel (d : DictObj) : Nat := d.indices.size + 64

/-- `_Py_dict_lookup` (`Objects/dictobject.c:1328-1391`) on a combined table: `dk = mp->ma_keys`
(`:1336`), then one `do_lookup` pass from slot `hash & mask` with `perturb = hash`
(`:1086-1088`); a pass that ends in `DKIX_KEY_CHANGED` goes back to `start` (`:1360-1362`,
`:1379-1381`) with the dict as it now is. The answer is the found entry's position in the dict as the
lookup left it, or `none` for `DKIX_EMPTY`. C has no bound on restarts (a comparison that deletes and
re-inserts the key every time loops forever); the model bounds them by fuel, never a Python outcome. -/
def dictFindLive (rd : RM DictObj) (eq : Val → RM Bool) (key : Val) (h : Int) : Nat → RM (Option Nat)
  | 0 => throw .fuel
  | fuel + 1 => do
    let d ← rd
    match ← dictProbe rd eq key h d.keys d.mask d.probeFuel (sizeT h &&& d.mask) (sizeT h) with
    | some r => pure r
    | none => dictFindLive rd eq key h fuel

def dictRestartFuel : Nat := 64

/-- Fuel of one set probe pass (`setProbeLive`) beyond the entries present when it starts: room for
insertions made by comparisons during the pass. -/
def dictProbeFuel : Nat := 100000

def strKeyEq (name : String) (k : Val) : RM Bool := pure (k == .str name)

/-- `PyDict_GetItemRef` for a str key, on an exact dict. -/
def dictGetStr (dv : Val) (name : String) : RM (Option Val) := do
  let d ← getDict dv
  match ← dictFind (strKeyEq name) d (hashStr name) with
  | some i => pure (d.entries[i]?.map (·.value))
  | none => pure none

/-- `insertdict` after its lookup (`Objects/dictobject.c:2025-2048`): a found entry gets the new value
(`replace_value`, `:1967-1992`, the table unchanged), otherwise `insert_combined_dict` appends one
(`DictObj.append`) and `dk_version` changes. -/
def dictInsertAt (dv : Val) (d : DictObj) (idx : Option Nat) (h : Int) (k v : Val) : RM Unit := do
  match idx with
  | some i =>
    putDict dv { d with entries := d.entries.modify i fun e => { e with value := v } }
  | none =>
    let ver ← freshVersion
    putDict dv (d.append h k v ver)

/-- `delitem_common` (`DictObj.removeAt`). -/
def dictRemoveAt (dv : Val) (d : DictObj) (i : Nat) : RM Unit := do
  let ver ← freshVersion
  putDict dv (d.removeAt i ver)

/-- `PyDict_SetItem` for a str key. -/
def dictSetStr (dv : Val) (name : String) (v : Val) : RM Unit := do
  let d ← getDict dv
  let h := hashStr name
  let idx ← dictFind (strKeyEq name) d h
  dictInsertAt dv d idx h (.str name) v

/-- `PyDict_Pop(d, name, NULL)`: `false` when the key is absent. -/
def dictPopStr (dv : Val) (name : String) : RM Bool := do
  let d ← getDict dv
  match ← dictFind (strKeyEq name) d (hashStr name) with
  | some i => dictRemoveAt dv d i; pure true
  | none => pure false

/-- `PyDict_New`: `Py_EMPTY_KEYS`. -/
def mkDict : RM Val := do
  let ver ← freshVersion
  alloc (.dict { version := ver })

/-- The dict `dict_new_presized(minused, unicode)` (`Objects/dictobject.c:2307-2333`) makes: for
`minused <= USABLE_FRACTION(PyDict_MINSIZE)` `PyDict_New()` (`:2315-2317`, `Py_EMPTY_KEYS`), else a
new empty table of `2 ^ estimate_log2_keysize(minused)` slots, at most `2 ^ 17` (`:2322-2327`),
unicode as asked (`new_keys_object(log2_newsize, unicode)`, `:2329`). -/
def presizedDict (minused : Nat) (unicode : Bool) (ver : Nat) : DictObj :=
  if minused ≤ usableFraction 8 then { version := ver }
  else
    let log2 := if minused > usableFraction (2 ^ 17) then 17 else estimateLog2Keysize minused
    { version := ver, keys := ver, log2Size := log2, unicode := unicode,
      indices := Array.replicate (2 ^ log2) .empty, usable := usableFraction (2 ^ log2) }

/-- `PyDict_CheckExact`. -/
def isExactDict : Val → RM Bool
  | .ref a => do
    match ← getObj a with
    | .dict _ => pure true
    | _ => pure false
  | _ => pure false

/-- `PyFrozenDict_CheckExact` (`Include/cpython/dictobject.h:38`). -/
def isExactFrozenDict : Val → RM Bool
  | .ref a => do
    match ← getObj a with
    | .frozenDict _ => pure true
    | _ => pure false
  | _ => pure false

/-- `PyDict_GetItemRef` (`Objects/dictobject.c:2564-2581`, which accepts any `PyAnyDict_Check`
object) for a str key on an exact frozendict: the same lookup as on a dict, nothing called. -/
def frozenGetStr (dv : Val) (name : String) : RM (Option Val) := do
  match dv with
  | .ref a =>
    match ← getObj a with
    | .frozenDict d =>
      match ← dictFind (strKeyEq name) d (hashStr name) with
      | some i => pure (d.entries[i]?.map (·.value))
      | none => pure none
    | _ => fault "expected a frozendict"
  | _ => fault "expected a frozendict"

/-- `PyList_CheckExact`. -/
def isExactList : Val → RM Bool
  | .ref a => do
    match ← getObj a with
    | .list _ => pure true
    | _ => pure false
  | _ => pure false

/-- `PyTuple_CheckExact`. -/
def isExactTuple : Val → RM Bool
  | .ref a => do
    match ← getObj a with
    | .tuple _ => pure true
    | _ => pure false
  | _ => pure false

/-! ## Exception table -/

/-- `parse_varint` (`Include/internal/pycore_code.h`): the value and the next
position. The 6-bit groups are big-endian, bit 6 means "more". -/
def parseVarint (t : Array Nat) (p : Nat) : Nat × Nat :=
  let rec go : Nat → Nat → Nat → Nat × Nat
    | 0, q, val => (val, q + 1)
    | n + 1, q, val =>
      if (t.getD q 0) &&& 64 != 0 then
        go n (q + 1) ((val <<< 6) ||| (t.getD (q + 1) 0 &&& 63))
      else (val, q + 1)
  go t.size p (t.getD p 0 &&& 63)

/-- `scan_back_to_entry_start`, `Python/ceval.h:440-444`. -/
def scanBack (t : Array Nat) : Nat → Nat → Nat
  | 0, p => p
  | n + 1, p => if (t.getD p 128) &&& 128 == 0 then scanBack t n (p - 1) else p

/-- `skip_to_next_entry`, `Python/ceval.h:446-452`. -/
def skipToNext (t : Array Nat) (e : Nat) : Nat → Nat → Nat
  | 0, p => p
  | n + 1, p => if p < e && (t.getD p 128) &&& 128 == 0 then skipToNext t e n (p + 1) else p

/-- `#define MAX_LINEAR_SEARCH 40`, `Python/ceval.h:455`. -/
def maxLinearSearch : Nat := 40

/-- The linear scan of `get_exception_handler`, `Python/ceval.h:457-505`:
`some (handler, level, lasti)`. -/
def scanTable (t : Array Nat) (e index : Nat) : Nat → Nat → Option (Nat × Nat × Bool)
  | 0, _ => none
  | n + 1, scan =>
    if scan < e then
      let (startOffset, scan) := parseVarint t scan
      if startOffset > index then none
      else
        let (size, scan) := parseVarint t scan
        if startOffset + size > index then
          let (handler, scan) := parseVarint t scan
          let (depthAndLasti, _) := parseVarint t scan
          some (handler, depthAndLasti >>> 1, depthAndLasti &&& 1 != 0)
        else scanTable t e index n (skipToNext t e t.size scan)
    else none

/-- The binary search of `get_exception_handler`, `Python/ceval.h:457-505`. -/
def bisectTable (t : Array Nat) (index : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, s, e => (s, e)
  | n + 1, s, e =>
    let mid := scanBack t t.size (s + (e - s) / 2)
    let (offset, _) := parseVarint t mid
    let (s, e) := if offset > index then (s, mid) else (mid, e)
    if e - s > maxLinearSearch then bisectTable t index n s e else (s, e)

/-- `get_exception_handler`, `Python/ceval.h:457-505`. -/
def getExceptionHandler (t : Array Nat) (index : Nat) : Option (Nat × Nat × Bool) :=
  let s := 0
  let e := t.size
  if e - s > maxLinearSearch then
    let (offset, _) := parseVarint t s
    if offset > index then none
    else
      let (s, e) := bisectTable t index t.size s e
      scanTable t e index t.size s
  else scanTable t e index t.size s

/-! ## Function objects -/

def getFunc : Val → RM FuncObj
  | .ref a => do
    match ← getObj a with
    | .func f => pure f
    | _ => fault "expected a function"
  | _ => fault "expected a function"

def isFunction : Val → RM Bool
  | .ref a => do
    match ← getObj a with
    | .func _ => pure true
    | _ => pure false
  | _ => pure false

def getCodeR (P : Program) (i : Nat) : RM Code := fun rt =>
  match P[i]? with
  | some c => .ok c rt
  | none => .error (.fault "no code object") rt

def coOptimized : Nat := 0x1
def coVarargs : Nat := 0x4
def coVarkeywords : Nat := 0x8
def coGenerator : Nat := 0x20
def coCoroutine : Nat := 0x80
def coIterableCoroutine : Nat := 0x100
def coAsyncGenerator : Nat := 0x200

def flagSet (flags bit : Nat) : Bool := flags &&& bit != 0

/-- `_PyFrame_Initialize` (`Include/internal/pycore_frame.h`). -/
def frameInitialize (c : Code) (codeIdx : Nat) (func : FuncObj) (funcv locals : Val) : Frame :=
  { code := codeIdx, funcobj := funcv, globals := func.globals, builtins := func.builtins,
    locals := locals, instrPtr := 0, returnOffset := 0,
    fast := Array.replicate c.nlocalsplus .null, stack := [], owner := .thread }

/-- `PyObject_Repr(raw)` of a name in `co_localsplusnames` (`missing_arguments`, line 1600): the
names are exact `str`s (`_PyCode_Validate` and the compiler only store those), so this is
`unicode_repr` (`Objects/unicodeobject.c:12707-12795`), `UnicodeObj.unicodeRepr` on the code points.
Its quote and escapes show for names that `code.replace` can set and for identifiers the
tokenizer accepts but `str.isprintable` refuses, such as `a\u200d` (ZWJ is `XID_Continue`). The
`MemoryError` of `PyObject_Repr` is not modelled. -/
def reprName (s : String) : String :=
  String.ofList ((UnicodeObj.unicodeRepr (s.toList.map Char.toNat)).map Char.ofNat)

def joinStrs (sep : String) : List String → String
  | [] => ""
  | [a] => a
  | a :: r => a ++ sep ++ joinStrs sep r

/-- `format_missing`, lines 1513-1574: one name as it is; two as "A and B" (`"%U and %U"`, :1530-1532);
three or more as the first `len - 2` joined by ", " (`PyList_SetSlice` cuts the last two off,
:1542, then `PyUnicode_Join`, :1553) followed by ", A, and B" (:1536-1538). Then the `TypeError`
"Q() missing N required KIND argument(s): NAMES" (:1563-1569), the plural for `len != 1`. The
caller always passes at least one name (`assert(len >= 1)`, :1522). The `NULL` returns are
`MemoryError`s of the string builders, not modelled. -/
def formatMissing {α : Type} (kind : String) (names : List String) (qualname : String) : RM α :=
  let len := names.length
  let nameStr :=
    match len with
    | 1 => names.getD 0 ""
    | 2 => s!"{names.getD 0 ""} and {names.getD 1 ""}"
    | _ =>
      let tail := s!", {names.getD (len - 2) ""}, and {names.getD (len - 1) ""}"
      joinStrs ", " (names.take (len - 2)) ++ tail
  typeError s!"{qualname}() missing {len} required {kind} argument{if len == 1 then "" else "s"}: {nameStr}"

/-- `missing_arguments`, lines 1576-1613. `defcount = none` is C's `-1`: then the kind is
"keyword-only" and the range `co_argcount .. co_argcount + co_kwonlyargcount` (:1594-1596), else
"positional" and `0 .. co_argcount - defcount` (:1590-1592); each empty slot of `localsplus` in the
range, in order, gives `repr` of its name (:1598-1607). `end = co_argcount - defcount` cannot be
negative here: the caller has a missing name below it. The `missing` count of the C signature only
sizes the list (`assert(j == missing)`, :1610), so it is not an argument here. -/
def missingArguments {α : Type} (co : Code) (defcount : Option Nat) (fast : Array Val)
    (qualname : String) : RM α :=
  let (kind, start, stop) :=
    match defcount with
    | some d => ("positional", 0, co.argcount - d)
    | none => ("keyword-only", co.argcount, co.argcount + co.kwonlyargcount)
  let names := ((List.range' start (stop - start)).filter fun i => fast.getD i .null == .null).map
    fun i => reprName (co.localsplusnames.getD i "")
  formatMissing kind names qualname

/-- `too_many_positional`, lines 1616-1671. -/
def tooManyPositional {α : Type} (co : Code) (gvn : Nat) (defaults : Val) (fast : Array Val)
    (qualname : String) : RM α := do
  let kwonlyGiven := ((List.range' co.argcount co.kwonlyargcount).filter
    fun i => fast.getD i .null != .null).length
  let defcount := (← tupleItems defaults).size
  -- `atleast = co_argcount - defcount` is a `Py_ssize_t`: negative when `__defaults__` was replaced
  -- by a longer tuple
  let (plural, sig) :=
    if defcount != 0 then (true, s!"from {(co.argcount : Int) - defcount} to {co.argcount}")
    else (co.argcount != 1, s!"{co.argcount}")
  let kwonlySig :=
    if kwonlyGiven != 0 then
      s!" positional argument{if gvn != 1 then "s" else ""} (and {kwonlyGiven} keyword-only argument{if kwonlyGiven != 1 then "s" else ""})"
    else ""
  typeError s!"{qualname}() takes {sig} positional argument{if plural then "s" else ""} but {gvn}{kwonlySig} {if gvn == 1 && kwonlyGiven == 0 then "was" else "were"} given"

/-- What the keyword binding of `initialize_locals` asks of the object model when a keyword is
not an exact `str`, which only a `**` mapping can pass (`_PyStack_UnpackDict` keeps every key
whose type has `Py_TPFLAGS_UNICODE_SUBCLASS`): Python code may run in each. -/
structure KwHooks where
  /-- `PyObject_RichCompareBool(a, b, Py_EQ)` (`Objects/object.c`). -/
  eq : Val → Val → RM Bool
  /-- The text of `PyObject_Str(o)`, for `'%S'`. -/
  str : Val → RM String
  /-- `PyDict_SetItem(d, k, v)` on the fresh `**kwargs` dict: hashing and comparing with the keys
  already there may run Python code (a `str` subclass key's `__hash__`/`__eq__`). -/
  setItem : Val → Val → Val → RM Unit
  /-- `PyDict_GetItemRef(d, k)` on `__kwdefaults__`, `none` when absent: a stored key that is not
  a `str` and has the same hash gets its `__eq__` run (`compare_generic`). -/
  dictGet : Val → Val → RM (Option Val)

/-- `PyUnicode_Check(keyword)` and its `str` data: an exact `str`, or an instance of a `str`
subclass, whose `str` payload is `base`. The same test as `kwKeyName` in `Uops3.lean`. -/
def kwText (rt : Rt) : Val → Option String
  | .str s => some s
  | .ref a =>
    match rt.heap[a]? with
    | some (.inst i) =>
      match i.base with
      | .str s => some s
      | _ => none
    | _ => none
  | _ => none

/-- A call into Python code from C gives `py_recursion_remaining` back as it found it: each frame
it enters takes a unit and returns it when it leaves, raising or not. -/
def keepRecursion {α : Type} (m : RM α) : RM α := fun rt =>
  match m rt with
  | .ok a rt' => .ok a { rt' with pyRecursionRemaining := rt.pyRecursionRemaining }
  | .error e rt' => .error e { rt' with pyRecursionRemaining := rt.pyRecursionRemaining }


/-- `positional_only_passed_as_keyword`, lines 1674-1735, for one positional-only name `n`: every
keyword equal to it, in keyword order. An exact `str` keyword is compared by text (the pointer
test of line 1689 for an interned name, else `PyObject_RichCompareBool` of two exact `str`); any
other keyword object goes through `PyObject_RichCompareBool(posonly_name, kwname, Py_EQ)`
(line 1697), which for a `str` subclass overriding `__eq__` runs its reflected `__eq__` first, and
whose error (`cmp < 0`, `goto fail`, lines 1704-1706) is the result. -/
def posonlyHits (hk : KwHooks) (n : String) : List Val → RM (List Val)
  | [] => pure []
  | kw :: rest => do
    let hit ← match kw with
      | .str s => pure (s == n)
      | _ => hk.eq (.str n) kw
    let tl ← posonlyHits hk n rest
    pure (if hit then kw :: tl else tl)

/-- The outer loop of `positional_only_passed_as_keyword` (line 1684), positional-only name by
name. -/
def posonlyConflicts (hk : KwHooks) (kwnames : List Val) : List String → RM (List Val)
  | [] => pure []
  | n :: ns => do
    let a ← posonlyHits hk n kwnames
    let b ← posonlyConflicts hk kwnames ns
    pure (a ++ b)

/-- `positional_only_passed_as_keyword`, lines 1674-1735: the conflicting keyword objects joined
with `", "` (`PyUnicode_Join`, which reads each one's `str` data) into the `TypeError`. -/
def posonlyPassedAsKeyword (hk : KwHooks) (co : Code) (kwnames : List Val) (qualname : String) :
    RM Unit := do
  let conflicts ← posonlyConflicts hk kwnames
    ((List.range co.posonlyargcount).map fun k => co.localsplusnames.getD k "")
  if !conflicts.isEmpty then
    let rt ← get
    typeError s!"{qualname}() got some positional-only arguments passed as keyword arguments: '{joinStrs ", " (conflicts.map fun c => (kwText rt c).getD "")}'"

/-- Index of `name` among the parameters that may be passed by keyword, the first of
`co_varnames[co_posonlyargcount:total_args]` with that text: for an exact `str` keyword the pointer
loop (lines 1822-1827) and the `PyObject_RichCompareBool` loop (lines 1830-1839) find the same
one, the names being interned. -/
def kwSlot (co : Code) (name : String) : Option Nat :=
  let total := co.argcount + co.kwonlyargcount
  (List.range' co.posonlyargcount (total - co.posonlyargcount)).find?
    fun j => co.localsplusnames.getD j "" == name

/-- The slow loop, lines 1830-1839, for a keyword object that is not an exact `str` (so no
pointer in the first loop is it): `PyObject_RichCompareBool(keyword, varname, Py_EQ)` in order
(line 1832), the first true one is the slot (`kw_found`), and an error is `kw_fail`
(lines 1836-1838). -/
def kwSlotSlow (hk : KwHooks) (co : Code) (keyword : Val) : List Nat → RM (Option Nat)
  | [] => pure none
  | j :: js => do
    if ← hk.eq keyword (.str (co.localsplusnames.getD j "")) then pure (some j)
    else kwSlotSlow hk co keyword js

/-- Lines 1819-1839: the slot a keyword names, if any. -/
def findKwSlot (hk : KwHooks) (co : Code) (keyword : Val) : RM (Option Nat) :=
  match keyword with
  | .str s => pure (kwSlot co s)
  | _ => kwSlotSlow hk co keyword
      (List.range' co.posonlyargcount (co.argcount + co.kwonlyargcount - co.posonlyargcount))

/-- `'%S'` of a keyword (`PyObject_Str`): the text of an exact `str`, else the hook. -/
def fmtKw (hk : KwHooks) : Val → RM String
  | .str s => pure s
  | k => hk.str k

/-- `possible_keywords` (lines 1853-1861): the names that may be passed by keyword. -/
def possibleKeywords (co : Code) : List String :=
  let total := co.argcount + co.kwonlyargcount
  (List.range' co.posonlyargcount (total - co.posonlyargcount)).map fun j => co.localsplusnames.getD j ""

/-- The unexpected keyword `TypeError` of lines 1851-1876: `_Py_CalculateSuggestions` over
`possible_keywords` when `total_args > co_posonlyargcount` (the same `Python/suggestions.c`
model as `TypeObj.calcSuggestion`), on the keyword's `str` data, then
`"%U() got an unexpected keyword argument '%S'"` with `". Did you mean '%S'?"` when it found one.
`PyUnicode_AsUTF8AndSize` cannot fail on a `String` (no surrogates), and the `PyList_New` failure
is not modelled. -/
def kwSuggestion (co : Code) (keyword : String) : Option String :=
  if co.argcount + co.kwonlyargcount > co.posonlyargcount then
    PyLean.TypeObj.calcSuggestion (possibleKeywords co) keyword
  else none

def unexpectedKeyword {α : Type} (hk : KwHooks) (co : Code) (qualname : String) (keyword : Val) :
    RM α := do
  let txt := (kwText (← get) keyword).getD ""
  let shown ← fmtKw hk keyword
  match kwSuggestion co txt with
  | some sug => typeError s!"{qualname}() got an unexpected keyword argument '{shown}'. Did you mean '{sug}'?"
  | none => typeError s!"{qualname}() got an unexpected keyword argument '{shown}'"

/-- The keyword loop of `initialize_locals`, lines 1803-1903, over the keywords in `kwnames`
order; `kwnames` is all of them, for `positional_only_passed_as_keyword`. A keyword that is not a
`str` is the "keywords must be strings" `TypeError` (lines 1812-1817). One that names a parameter
fills its local, or raises "got multiple values" if it is set (`kw_found`, lines 1894-1901); one
that names none goes into `**kwargs` (`PyDict_SetItem` with the keyword object, line 1882, through
`KwHooks.setItem` for every keyword, since comparing with the keys already there may run a
`str` subclass key's `__eq__`), or,
with no `**kwargs`, raises the positional-only error when there are positional-only parameters
and a keyword names one, else the unexpected keyword error. An error in a comparison is the
result (`kw_fail`). `func->func_qualname` is read from the function object where each message is
made, since a comparison may have run Python code that assigned `__qualname__`; the one
`positional_only_passed_as_keyword` gets is read before its comparisons (a borrowed pointer, line
1846). -/
def bindKeywords (hk : KwHooks) (co : Code) (funcv : Val) (kwdict : Val) (kwnames : List Val) :
    List (Val × Val) → Array Val → RM (Array Val)
  | [], fast => pure fast
  | (keyword, value) :: rest, fast => do
    if (kwText (← get) keyword).isNone then
      typeError s!"{(← getFunc funcv).qualname}() keywords must be strings"
    match ← findKwSlot hk co keyword with
    | some j =>
      if fast.getD j .null != .null then
        typeError s!"{(← getFunc funcv).qualname}() got multiple values for argument '{← fmtKw hk keyword}'"
      bindKeywords hk co funcv kwdict kwnames rest (fast.setIfInBounds j value)
    | none =>
      if kwdict == .null then
        if co.posonlyargcount != 0 then
          posonlyPassedAsKeyword hk co kwnames (← getFunc funcv).qualname
        unexpectedKeyword hk co (← getFunc funcv).qualname keyword
      hk.setItem kwdict keyword value
      bindKeywords hk co funcv kwdict kwnames rest fast

/-- The keyword-only defaults loop of `initialize_locals`, lines 1944-1960: an unset slot
takes `__kwdefaults__[varname]` (`func->func_kwdefaults` read again each time, since a key's
`__eq__` may assign it), else counts as missing; an error of the lookup is the result
(`goto fail_post_args`, :1951-1953). -/
def kwonlyFill (hk : KwHooks) (co : Code) (funcv : Val) :
    List Nat → Array Val → Nat → RM (Array Val × Nat)
  | [], fast, missing => pure (fast, missing)
  | i :: is, fast, missing => do
    if fast.getD i .null != .null then kwonlyFill hk co funcv is fast missing
    else
      let kd := (← getFunc funcv).kwdefaults
      if kd != .null then
        match ← hk.dictGet kd (.str (co.localsplusnames.getD i "")) with
        | some d => kwonlyFill hk co funcv is (fast.setIfInBounds i d) missing
        | none => kwonlyFill hk co funcv is fast (missing + 1)
      else kwonlyFill hk co funcv is fast (missing + 1)

/-- Lines 1912-1940 of `initialize_locals`, with `func` the function object as the keyword loop
left it. `m = co_argcount - defcount` is a `Py_ssize_t`, negative when `__defaults__` was
replaced by a tuple longer than the parameters; then no positional is missing, `i = n - m`
skips the first defaults, and the last `co_argcount - n` fill the unfilled slots from `n` on. -/
def defaultsFill (co : Code) (func : FuncObj) (argcount n : Nat) (fast : Array Val) :
    RM (Array Val) := do
  if argcount < co.argcount then
    let defs ← tupleItems func.defaults
    let defcount := defs.size
    let m : Int := (co.argcount : Int) - defcount
    let missing := ((List.range' argcount (m.toNat - argcount)).filter
      fun i => fast.getD i .null == .null).length
    if missing != 0 then
      missingArguments co (some defcount) fast func.qualname
    let i0 : Nat := if (n : Int) > m then ((n : Int) - m).toNat else 0
    pure <| (List.range' i0 (defcount - i0)).foldl
      (fun f (i : Nat) => if f.getD (m + (i : Int)).toNat .null == .null
        then f.setIfInBounds (m + (i : Int)).toNat (defs.getD i .null) else f) fast
  else pure fast

/-- Lines 1942-1966 of `initialize_locals`: the keyword-only defaults loop, then
`missing_arguments` with `func_qualname` read when it is called. -/
def kwonlyStage (hk : KwHooks) (co : Code) (funcv : Val) (fast : Array Val) : RM (Array Val) := do
  if co.kwonlyargcount > 0 then
    let (fast, missing) ← kwonlyFill hk co funcv
      (List.range' co.argcount (co.argcount + co.kwonlyargcount - co.argcount)) fast 0
    if missing != 0 then
      missingArguments co none fast (← getFunc funcv).qualname
    pure fast
  else pure fast

/-- `initialize_locals`, lines 1738-1984. `args` are the positional arguments,
`kwargs` the keyword objects and values in `kwnames` order. `co` is the code object read when the
call began (the frame holds it); `func_defaults`, `func_kwdefaults` and `func_qualname` are read
from the function object `funcv` after the keyword loop, which may have run Python code. -/
def initializeLocals (hk : KwHooks) (co : Code) (funcv : Val) (fast0 : Array Val)
    (args : List Val) (kwargs : List (Val × Val)) : RM (Array Val) := do
  let totalArgs := co.argcount + co.kwonlyargcount
  let argcount := args.length
  let hasVarargs := flagSet co.flags coVarargs
  let hasVarkw := flagSet co.flags coVarkeywords
  -- lines 1747-1760
  let (kwdict, fast) ← if hasVarkw then do
      let kd ← mkDict
      let i := if hasVarargs then totalArgs + 1 else totalArgs
      pure (kd, fast0.setIfInBounds i kd)
    else pure (Val.null, fast0)
  -- lines 1763-1773
  let n := if argcount > co.argcount then co.argcount else argcount
  let fast := (List.range n).foldl (fun f j => f.setIfInBounds j (args.getD j .null)) fast
  -- lines 1775-1800
  let fast ← if hasVarargs then do
      let u ← mkTuple (args.drop n)
      pure (fast.setIfInBounds totalArgs u)
    else pure fast
  -- lines 1802-1903
  let fast ← bindKeywords hk co funcv kwdict (kwargs.map (·.1)) kwargs fast
  let func ← getFunc funcv
  -- lines 1905-1910
  if argcount > co.argcount && !hasVarargs then
    tooManyPositional co argcount func.defaults fast func.qualname
  let fast ← defaultsFill co func argcount n fast
  kwonlyStage hk co funcv fast

/-- `_PyEvalFramePushAndInit`, lines 2033-2068. `args` holds the positional
arguments followed by the values of `kwnames`. -/
def framePushAndInit (P : Program) (hk : KwHooks) (funcv locals : Val) (args : List Val)
    (kwnames : List Val) : RM Frame := do
  let func ← getFunc funcv
  let co ← getCodeR P func.code
  let f := frameInitialize co func.code func funcv locals
  let npos := args.length - kwnames.length
  let fast ← initializeLocals hk co funcv f.fast (args.take npos) (kwnames.zip (args.drop npos))
  pure { f with fast := fast }

/-- `PyFunction_New`-time `locals`: `code_flags & CO_OPTIMIZED ? NULL : globals`
(`Python/bytecodes.c:4402`). -/
def localsFor (co : Code) (func : FuncObj) : Val :=
  if flagSet co.flags coOptimized then .null else func.globals

/-! ## Name errors -/

/-- `%.Ns` of `PyUnicode_FromFormat`, `unicode_fromformat_write_utf8`,
`Objects/unicodeobject.c:2623-2661`: it reads at most `n` bytes, stopping early at a NUL
(`:2634-2636`), and when it stops at the limit an incomplete UTF-8 sequence at the cut is dropped
(`pconsumed`, `:2637-2644`). On valid UTF-8 the result is the longest prefix of whole characters
before the first NUL whose encoding fits in `n` bytes. The same cut as `TypeObj.truncUtf8`. -/
def truncUtf8 : Nat → List Char → List Char
  | _, [] => []
  | n, c :: cs =>
    if c = '\x00' then [] else if c.utf8Size ≤ n then c :: truncUtf8 (n - c.utf8Size) cs else []

/-- `%.200s` of a C string: the UTF-8 of a `str` (`PyUnicode_AsUTF8`, for a name) or a type's
`tp_name`. A `String` holds no surrogate, so the UTF-8 is valid and nothing is replaced. -/
def trunc200 (s : String) : String := String.ofList (truncUtf8 200 s.toList)

/-- `%.100s`, as `trunc200`. -/
def trunc100 (s : String) : String := String.ofList (truncUtf8 100 s.toList)

/-- `_PyEval_FormatExcCheckArg`, `Python/ceval.c:3449-3475`: raise `cls` with the formatted
message, and when `cls` is `NameError` itself (`exc == PyExc_NameError`, so not its subclass
`UnboundLocalError`) set the new exception's `name` to `obj` (the whole name, NUL included), to
offer suggestions later. Scope: names are `String`s, which hold no lone surrogate, so the
`PyUnicode_AsUTF8` failure (`:3457-3459`, which leaves its `UnicodeEncodeError` as the result:
probe, a `co_varnames` entry `'a\ud800b'`) is outside the model's inputs. -/
def formatExcCheckArg {α : Type} (cls msg obj : String) : RM α := do
  let v ← newExc (.cls cls) [.str msg]
  if cls == "NameError" then setExcData v { ← excData v with name := .str obj }
  raiseVal v

/-- `%s` with no precision of a C string, `unicode_fromformat_write_utf8`
(`Objects/unicodeobject.c:2623-2649`): `strlen` stops at the first NUL, so a name with an embedded
NUL is cut there. The UTF-8 of a `String` is valid, so the "replace" decoding changes nothing. -/
def cstrS (s : String) : String := String.ofList (s.toList.takeWhile (· ≠ '\x00'))

def nameErrorMsg (n : String) : String := s!"name '{trunc200 n}' is not defined"
/-- `UNBOUNDLOCAL_ERROR_MSG`, `Python/ceval_macros.h:399-400`, formatted with `'%s'` of
`PyUnicode_AsUTF8(name)` (`Python/ceval.c:3457-3461`): cut at the first NUL. -/
def unboundLocalMsg (n : String) : String :=
  s!"cannot access local variable '{cstrS n}' where it is not associated with a value"
/-- `UNBOUNDFREE_ERROR_MSG`, `Python/ceval_macros.h:401-403`, cut at the first NUL as above. -/
def unboundFreeMsg (n : String) : String :=
  s!"cannot access free variable '{cstrS n}' where it is not associated with a value in enclosing scope"

/-- `PyUnstable_Code_GetFirstFree`. -/
def firstFree (c : Code) : Nat := c.nlocalsplus - c.nfreevars

/-- `_PyEval_FormatExcUnbound`, lines 3477-3492: the name is `co_localsplusnames[oparg]` (:3484); below
`PyUnstable_Code_GetFirstFree(co)` (`co_nlocalsplus - co_nfreevars`) it is a local or cell variable and
the error is `UnboundLocalError(UNBOUNDLOCAL_ERROR_MSG)`, else a free variable and
`NameError(UNBOUNDFREE_ERROR_MSG)` with `.name` set (:3485-3491; the messages are
`Python/ceval_macros.h:399-403`, `'%s'` with no precision, so cut only at a NUL). The "don't stomp existing exception" return (:3481-3482)
never fires from its callers, `DELETE_DEREF`, `LOAD_FROM_DICT_OR_DEREF` and `LOAD_DEREF`
(`Python/bytecodes.c:2380-2431`), which call it with no exception set. -/
def formatExcUnbound {α : Type} (co : Code) (oparg : Nat) : RM α :=
  let name := co.localsplusnames.getD oparg ""
  if oparg < firstFree co then formatExcCheckArg "UnboundLocalError" (unboundLocalMsg name) name
  else formatExcCheckArg "NameError" (unboundFreeMsg name) name

/-! ## `except` type checks -/

def catchMsg : String :=
  "catching classes that do not inherit from BaseException is not allowed"

/-- `_PyEval_CheckExceptTypeValid`, `Python/ceval.c:3340-3363`: `PyTuple_Check`, so a `tuple` subclass
instance is checked item by item (:3343-3353); anything else must itself be an exception class
(:3355-3361). The message is `CANNOT_CATCH_MSG` (:3334-3335). -/
def checkExceptTypeValid (right : Val) : RM Unit := do
  match ← tupleCheckItems? right with
  | some items => checkExcClasses items.toList
  | none =>
    if !(← isExcClass right) then typeError catchMsg
where
  /-- The loop of lines 3345-3352: the items in order, the first that is not an exception class
  (`PyExceptionClass_Check`) raising. -/
  checkExcClasses : List Val → RM Unit
    | [] => pure ()
    | e :: es => do
      if !(← isExcClass e) then typeError catchMsg else checkExcClasses es

/-- `_PyEval_CheckExceptStarTypeValid`, lines 3365-3400: `_PyEval_CheckExceptTypeValid` first (:3368-3370);
then `PyObject_IsSubclass(exc, BaseExceptionGroup)` item by item, stopping at the first true one
(:3375-3386; on exception classes it is `PyType_IsSubtype` and cannot fail), or on `right` itself
(:3388-3392); a subclass gives `CANNOT_EXCEPT_STAR_EG` (:3337-3338, :3394-3398). -/
def checkExceptStarTypeValid (right : Val) : RM Unit := do
  checkExceptTypeValid right
  let isSub ← match ← tupleCheckItems? right with
    | some items => items.toList.anyM fun e => isSubtype e (.cls "BaseExceptionGroup")
    | none => isSubtype right (.cls "BaseExceptionGroup")
  if isSub then
    typeError "catching ExceptionGroup with except* is not allowed. Use except instead."

/-! ## `raise` -/

section
variable (om : ObjModel) (ctx : Ctx)

/-- `_PyObject_CallNoArgs` on an exception class, with the checks of `do_raise`. -/
def callExcClass (e : Val) : RM Val := do
  let value ← om.call ctx e [] []
  if !(← isExcInstance value) then
    let tn ← typeOf value
    let r1 ← om.repr ctx e
    let r2 ← om.repr ctx tn
    match r1, r2 with
    | .str a, .str b =>
      typeError s!"calling {a} should have returned an instance of BaseException, not {b}"
    | _, _ => fault "repr returned non-str"
  pure value

/-- `do_raise`, `Python/ceval.h:516-614`. `true` is "re-raise": the C function returns 1
and the caller goes to `exception_unwind` directly. The exception is carried by
the thrown `Err`. -/
def doRaise (exc cause : Val) : RM Unit := do
  if exc == .null then
    let ev ← topmostExc
    if ev == .none || ev == .null then
      runtimeError "No active exception to reraise"
    throw (.unwind ev)
  let value ← if ← isExcClass exc then callExcClass om ctx exc
    else if ← isExcInstance exc then pure exc
    else typeError "exceptions must derive from BaseException"
  if cause != .null then
    let fixed ← if ← isExcClass cause then callExcClass om ctx cause
      else if ← isExcInstance cause then pure cause
      else if cause == .none then pure .null
      else typeError "exception causes must derive from BaseException"
    setCause value fixed
  raiseVal value

/-- `PyIter_Next`: `StopIteration` is swallowed. -/
def iterNextOpt (it : Val) : RM (Option Val) :=
  tryExc (om.iterNext ctx it) fun e => do
    if ← givenMatches e 8 (.cls "StopIteration") then pure none else throw (.exc e)

/-- `PySequence_List(it)`, draining. `fuel` is the iteration bound. -/
def drain (it : Val) : Nat → List Val → RM (List Val)
  | 0, _ => throw .fuel
  | n + 1, acc => do
    match ← iterNextOpt om ctx it with
    | some v => drain it n (v :: acc)
    | none => pure acc.reverse

/-- `_PyEval_UnpackIterableStackRef`, lines 2357-2459. The result is in the order
of `*--sp`: first the value that ends up deepest. `argcntafter = none` is `-1`. -/
def unpackIterable (v : Val) (argcnt : Nat) (argcntafter : Option Nat) : RM (List Val) := do
  let it ← tryExc (om.getIter ctx v) fun e => do
    -- `&&` short-circuits in C: the slots are read only after a `TypeError`
    if ← givenMatches e 8 (.cls "TypeError") then
      if !(← om.isIterable v) then
        typeError s!"cannot unpack non-iterable {trunc200 (← tpName v)} object"
      else throw (.exc e)
    else throw (.exc e)
  let rec first : Nat → Nat → List Val → RM (List Val)
    | 0, _, acc => pure acc.reverse
    | n + 1, i, acc => do
      match ← iterNextOpt om ctx it with
      | some w => first n (i + 1) (w :: acc)
      | none =>
        match argcntafter with
        | none => valueError s!"not enough values to unpack (expected {argcnt}, got {i})"
        | some after =>
          valueError s!"not enough values to unpack (expected at least {argcnt + after}, got {i})"
  let head ← first argcnt 0 []
  match argcntafter with
  | none =>
    match ← iterNextOpt om ctx it with
    | none => pure head
    | some _ =>
      let ll? ← match v with
        | .ref a =>
          match ← getObj a with
          | .list items | .tuple items => pure (some items.size)
          | .dict d => pure (some d.entries.size)
          | _ => pure none
        | _ => pure none
      match ll? with
      | some ll =>
        if ll > argcnt then
          valueError s!"too many values to unpack (expected {argcnt}, got {ll})"
        else valueError s!"too many values to unpack (expected {argcnt})"
      | none => valueError s!"too many values to unpack (expected {argcnt})"
  | some after =>
    -- `PySequence_List(it)`, `Objects/abstract.c:2081-2101`: `PyList_New(0)` then
    -- `_PyList_Extend(result, it)`, which is the object model's `listExtend`
    let lv ← mkList []
    om.listExtend ctx lv it
    let l ← match lv with
      | .ref a => do
        match ← getObj a with
        | .list items => pure items.toList
        | _ => fault "PySequence_List: not a list"
      | _ => fault "PySequence_List: not a list"
    let ll := l.length
    if ll < after then
      valueError s!"not enough values to unpack (expected at least {argcnt + after}, got {argcnt + ll})"
    -- `Py_SET_SIZE(l, ll - argcntafter)` (`:2449`): the same list, cut
    match lv with
    | .ref a => setObj a (.list (l.take (ll - after)).toArray)
    | _ => pure ()
    pure (head ++ [lv] ++ l.drop (ll - after))

/-- `PyObject_RichCompareBool(a, b, Py_EQ)`: identity implies equality. -/
def eqBool (a b : Val) : RM Bool := do
  if a == b then pure true
  else om.isTrue ctx (← om.richCompare ctx a b 2)

/-- `%T` of `PyErr_Format` (`_PyType_GetFullyQualifiedName`, `Objects/typeobject.c`): the qualified
name, without the module for `builtins` and `__main__`. The model's classes all live in `__main__`,
so this is the class's `__qualname__`, and the name of a builtin type. -/
def typeQualName (v : Val) : RM String := do
  match ← typeOf v with
  | .ref a =>
    match ← getObj a with
    | .cls c => pure c.qualname
    | _ => fault "not a type"
  | t => typeNameOf t

/-- The body of `dict_unhashable_type` (`Objects/dictobject.c:2441-2460`) and of its twin
`set_unhashable_type` (`Objects/setobject.c:345-359`), on the raised exception `e`: unless `e` is
exactly a `TypeError` (`Py_IS_TYPE`, a subclass is not) it is re-raised as it is; otherwise
`TypeError("cannot use '%T' as a WHAT (%S)")` with the key's qualified type name and `str(e)`. -/
def unhashableType {α : Type} (what : String) (key e : Val) : RM α := do
  if (← typeOf e) == .cls "TypeError" then
    match ← om.str ctx e with
    | .str m => typeError s!"cannot use '{← typeQualName key}' as a {what} ({m})"
    | _ => throw (.exc e)
  else throw (.exc e)

/-- `_PyObject_HashFast(key)` (`Include/internal/pycore_object.h:840-850`, `PyObject_Hash` with the
cached hash of an exact str, which runs no code either way), and on failure `unhashableType`. -/
def hashFor (what : String) (key : Val) : RM Int :=
  tryExc (om.hash ctx key) fun e => unhashableType om ctx what key e

/-- `PyDict_GetItemRef`: `none` is "absent". The lookup is `dictFindLive` with
`compare_generic`'s `PyObject_RichCompareBool(startkey, key, Py_EQ)` (the stored key first), and
the value is read from the dict as the lookup left it (`_Py_dict_lookup`,
`Objects/dictobject.c:1382-1387`). -/
def dictGet (dv key : Val) : RM (Option Val) := do
  let h ← hashFor om ctx "dict key" key
  match ← dictFindLive (getDict dv) (fun k => eqBool om ctx k key) key h dictRestartFuel with
  | some i => pure ((← getDict dv).entries[i]?.map (·.value))
  | none => pure none

/-- `setitem_take2_lock_held_known_hash` (`Objects/dictobject.c:2733-2746`) on the dict `dv`: into
`Py_EMPTY_KEYS`, `insert_to_emptydict` (`:2741-2743`), with no lookup; otherwise `insertdict`
(`:2745`, `:2001-2049`): the live lookup (`:2020`, whose error is the result, `:2021-2022`, `:2045-2048`),
then the value replaced or an entry appended in the dict as the lookup left it (`dictInsertAt`). -/
def dictInsertKnownHash (dv key v : Val) (h : Int) : RM Unit := do
  let d ← getDict dv
  if d.keys == 0 then
    let ver ← freshVersion
    putDict dv (d.insertToEmpty h key v ver)
  else
    let idx ← dictFindLive (getDict dv) (fun k => eqBool om ctx k key) key h dictRestartFuel
    dictInsertAt dv (← getDict dv) idx h key v

/-- `PyDict_SetItem` (`setitem_take2_lock_held`, `:2748-2760`): the hash, then the known-hash
insertion. -/
def dictSet (dv key v : Val) : RM Unit := do
  let h ← hashFor om ctx "dict key" key
  dictInsertKnownHash om ctx dv key v h

/-- `PyDict_Contains`. -/
def dictContains (dv key : Val) : RM Bool := do
  return (← dictGet om ctx dv key).isSome

/-- The keyword hooks of the machine's object model: `PyObject_RichCompareBool` is identity,
else `PyObject_RichCompare` then `PyObject_IsTrue` (a `bool` result read as it is); the dict
operations are `PyDict_SetItem` and `PyDict_GetItemRef` with the generic comparison. -/
def kwHooksOf : KwHooks where
  eq a b := keepRecursion do
    if a == b then pure true else om.isTrue ctx (← om.richCompare ctx a b 2)
  str o := keepRecursion do
    let v ← om.str ctx o
    match kwText (← get) v with
    | some t => pure t
    | none => fault "str() did not return a str"
  setItem d k v := keepRecursion (dictSet om ctx d k v)
  dictGet d k := keepRecursion (dictGet om ctx d k)

/-- `_PySet_AddTakeRef` on a set address. -/
def setAdd (sv key : Val) : RM Unit := do
  let h ← hashFor om ctx "set element" key
  match sv with
  | .ref a =>
    match ← getObj a with
    | .set fr items =>
      let found ← items.toList.anyM fun kv =>
        if kv.1 == h then eqBool om ctx kv.2 key else pure false
      if !found then
        match ← getObj a with
        | .set fr' items' => setObj a (.set fr' (items'.push (h, key)))
        | _ => setObj a (.set fr items)
    | _ => fault "expected a set"
  | _ => fault "expected a set"

/-- `frozenset_hash_impl` over the stored hashes. -/
def frozensetHash (items : Array (Int × Val)) : Int :=
  items.toList.foldl (fun h kv => (h + kv.1) % 2305843009213693951) 7

/-- The entries of a set object (`.set`), or of the set storage of an instance of a set subclass. -/
def setEntries (v : Val) : RM (Array (Int × Val)) := do
  match v with
  | .ref a =>
    match ← getObj a with
    | .set _ items => pure items
    | .inst i =>
      match i.base with
      | .ref b =>
        match ← getObj b with
        | .set _ items => pure items
        | _ => fault "expected a set"
      | _ => fault "expected a set"
    | _ => fault "expected a set"
  | _ => fault "expected a set"

/-- `PySet_Check(key)` (`Include/setobject.h`): an exact `set` or an instance of a subclass of `set`;
not a `frozenset`. -/
def isSetOrSub (v : Val) : RM Bool := do
  match v with
  | .ref a =>
    match ← getObj a with
    | .set false _ => pure true
    | .inst i =>
      match i.base with
      | .ref b =>
        match ← getObj b with
        | .set false _ => pure true
        | _ => pure false
      | _ => pure false
    | _ => pure false
  | _ => pure false

/-- One pass of `set_do_lookup` (`Objects/setobject.c:221-251`) with `set_compare_entry_lock_held`
(`:136-165`), for a `set`: the entries are read afresh at each step; only an entry with the same
hash is looked at (`:144`), found when it holds the key itself (`:147-148`; the exact-str shortcut
of `:149-152` is equality of two `.str` immediates, which this also covers, or a comparison that
runs no code); otherwise `PyObject_RichCompareBool(startkey, key, Py_EQ)` with the stored key first
(`:155`), whose error propagates (`:157-158`), and then, before its answer counts, the check that
the entry still holds `startkey` (`:159-160`, `SET_LOOKKEY_CHANGED`, a restart: `none`). The entry is found again by its key, since the model's array closes up on a
deletion where C leaves a dummy in place. Scope: no table identity, so a resize during the
comparison does not restart; among equal hashes the order is insertion order, which is C's until a
deleted slot is reused by a later insertion (`set_add_entry`'s `freeslot`) or the perturbed probe
sequence meets a slot twice (a large hash can bring an entry back and compare it again). -/
def setProbeLive (sv key : Val) (h : Int) : Nat → Nat → RM (Option Bool)
  | 0, _ => fault "set probe out of fuel"
  | n + 1, i => do
    let items ← setEntries sv
    match items[i]? with
    | none => pure (some false)
    | some (eh, ek) =>
      if eh == h then
        if ek == key then return some true
        let c ← eqBool om ctx ek key
        let items' ← setEntries sv
        match items'.findIdx? (fun kv => kv.2 == ek) with
        | some j => if c then pure (some true) else setProbeLive sv key h n (j + 1)
        | none => pure none
      else setProbeLive sv key h n (i + 1)

/-- `set_do_lookup` with `set_compare_frozenset` (`Objects/setobject.c:171-192`), for a frozenset,
which nothing can change: an entry holding the key itself is found (`:180-182`); one with the same
hash is compared, stored key first (`:184-189`), an error propagating; no restart check. Scope: C
tests identity before the hash, so it also finds the key itself stored under a hash that has changed
since, when that entry lies on the probe sequence of the new hash; the model has no table layout and
looks only at entries with the same hash, so it does not find that entry (unlike dicts, whose index table `dictProbe` walks). -/
def frozenProbe (items : List (Int × Val)) (key : Val) (h : Int) : RM Bool :=
  match items with
  | [] => pure false
  | (eh, ek) :: rest => do
    if eh == h then
      if ek == key then return true
      if ← eqBool om ctx ek key then return true
    frozenProbe rest key h

/-- The first stored key of a set's entries that `set_compare_entry_lock_held` matches (same hash,
then the key itself or `PyObject_RichCompareBool(startkey, key, Py_EQ)`), over a snapshot of the
entries, for the set methods that remove one. -/
def setFindFirst (items : List (Int × Val)) (key : Val) (h : Int) : RM (Option Val) :=
  match items with
  | [] => pure none
  | (eh, ek) :: rest => do
    if eh == h then
      if ek == key then return some ek
      if ← eqBool om ctx ek key then return some ek
    setFindFirst rest key h

/-- `set_lookkey` (`Objects/setobject.c:413-434`): an exact frozenset (`PyFrozenSet_CheckExact`)
is one `set_do_lookup` with `set_compare_frozenset`; anything else repeats `set_do_lookup` with
`set_compare_entry_lock_held` while it answers `SET_LOOKKEY_CHANGED` (bounded by fuel, never a
Python outcome). -/
def setLookkey (sv key : Val) (h : Int) : RM Bool := do
  let frozen ← match sv with
    | .ref a => do
      match ← getObj a with
      | .set true _ => pure true
      | _ => pure false
    | _ => pure false
  if frozen then frozenProbe om ctx (← setEntries sv).toList key h
  else
    let rec go : Nat → RM Bool
      | 0 => fault "set lookup restarted too often"
      | fuel + 1 => do
        match ← setProbeLive om ctx sv key h ((← setEntries sv).size + dictProbeFuel) 0 with
        | some r => pure r
        | none => go fuel
    go dictRestartFuel

/-- `_PySet_Contains` (`Objects/setobject.c:2544-2564`): `_PyObject_HashFast(key)`; when it fails,
a key that is a `set` or an instance of a `set` subclass (`PySet_Check`) with a `TypeError` (or a
subclass, `PyErr_ExceptionMatches`) pending is looked up with `frozenset_hash_impl(key)` (the error
cleared, `:2550-2559`); any other failure goes through `set_unhashable_type(key)` (`:2551-2552`).
Then `set_contains_entry` (`:565-574`), which is `set_lookkey`. -/
def setContains (sv key : Val) : RM Bool := do
  let h ← tryExc (om.hash ctx key) fun e => do
    if ← isSetOrSub key then
      if ← givenMatches e 8 (.cls "TypeError") then
        return frozensetHash (← setEntries key)
    unhashableType om ctx "set element" key e
  setLookkey om ctx sv key h

/-- `PyMapping_GetOptionalItem(o, key)`: `KeyError` means absent. -/
def getOptionalItem (o k : Val) : RM (Option Val) :=
  tryExc (some <$> om.getItem ctx o k) fun e => do
    if ← givenMatches e 8 (.cls "KeyError") then pure none else throw (.exc e)

/-- The items of an exact tuple (`PyTuple_CheckExact`): a tuple subclass instance is not one. -/
def exactTupleItems? : Val → RM (Option (Array Val))
  | .ref a => do
    match ← getObj a with
    | .tuple items => pure (some items)
    | _ => pure none
  | _ => pure none

/-- `_PyEval_ExceptionGroupMatch`, `Python/ceval.c:2263-2348`: `(match, rest)`. `None` gives
`(None, None)` (`:2266-2270`); a full match by `PyErr_GivenExceptionMatches` gives the group
itself, or a naked exception wrapped by `_PyExc_CreateExceptionGroup` (`:2273-2305`, the wrapping
and traceback are the `egWrap` oracle); a group that does not match is split by calling its
`split` attribute with the match type (`PyObject_CallMethod`, `:2313-2317`, which can run any
Python code a subclass defines), whose result must be an exact tuple (`:2321-2327`) of at least two
items (`:2330-2337`), the first two of which are taken as they are (`:2339-2340`); anything else
gives `(None, exc_value)` (`:2344-2346`). -/
def exceptionGroupMatch (excValue matchType : Val) : RM (Val × Val) := do
  if excValue == .none then return (.none, .none)
  if ← givenMatches excValue 8 matchType then
    let isEg ← isSubtype (← typeOf excValue) (.cls "BaseExceptionGroup")
    if isEg then return (excValue, .none)
    let wrapped ← om.egWrap ctx excValue
    return (wrapped, .none)
  if ← isSubtype (← typeOf excValue) (.cls "BaseExceptionGroup") then
    let split ← om.getAttr ctx excValue "split"
    let pair ← om.call ctx split [matchType] []
    match ← exactTupleItems? pair with
    | none =>
      typeError s!"{trunc200 (← tpName excValue)}.split must return a tuple, not {trunc200 (← tpName pair)}"
    | some items =>
      match items.toList with
      | m :: r :: _ => return (m, r)
      | _ =>
        typeError s!"{trunc200 (← tpName excValue)}.split must return a 2-tuple, got tuple of size {items.size}"
  else return (.none, excValue)

end

end PyLean.Bytecode
